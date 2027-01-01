/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base053.Basic
public import Library.Base053.Shared
public import Library.Base053.StabApi
public import Library.Base018.Main
public import Library.Base008.Main
public import Library.Base016.MainOpt
public import Library.Base016.Glue
public import Library.Base049.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace RankApi

section LinAlg

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

/-- The vectors fixed by every element of a subgroup `H`, as a submodule. -/
def fixSub (cs : CoxeterSystem M W) (H : Subgroup W) : Submodule ℝ (B →₀ ℝ) where
  carrier := {v | ∀ w ∈ H, F16.CoxeterSystem.geometricRepresentation cs w v = v}
  add_mem' := by
    intro a b ha hb w hw
    rw [map_add, ha w hw, hb w hw]
  zero_mem' := by
    intro w _
    exact map_zero _
  smul_mem' := by
    intro c a ha w hw
    rw [map_smul, ha w hw]

theorem mem_fixSub (cs : CoxeterSystem M W) (H : Subgroup W) (v : B →₀ ℝ) :
    v ∈ fixSub cs H ↔ ∀ w ∈ H, F16.CoxeterSystem.geometricRepresentation cs w v = v := Iff.rfl

/-- The stabiliser of a vector, as a subgroup. -/
def vecStab (cs : CoxeterSystem M W) (v : B →₀ ℝ) : Subgroup W where
  carrier := {w | F16.CoxeterSystem.geometricRepresentation cs w v = v}
  one_mem' := F16.Glue.geometricRepresentation_one_apply cs v
  mul_mem' := by
    intro a b ha hb
    change F16.CoxeterSystem.geometricRepresentation cs a v = v at ha
    change F16.CoxeterSystem.geometricRepresentation cs b v = v at hb
    change F16.CoxeterSystem.geometricRepresentation cs (a * b) v = v
    rw [F16.Glue.geometricRepresentation_mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    change F16.CoxeterSystem.geometricRepresentation cs a v = v at ha
    change F16.CoxeterSystem.geometricRepresentation cs a⁻¹ v = v
    conv_lhs => rw [← ha]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs a v

/-- The reflection formula for a conjugate of a simple reflection:
`σ(z s_k z⁻¹) v = v - 2 B(σ(z) α_k, v) σ(z) α_k`. -/
theorem conj_simple_apply (cs : CoxeterSystem M W) (z : W) (k : B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (z * cs.simple k * z⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k)) v) •
        F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_simple_apply]
  set u := F16.CoxeterSystem.geometricRepresentation cs z⁻¹ v with hu
  have hv : v = F16.CoxeterSystem.geometricRepresentation cs z u := by
    rw [hu, F16.Glue.geometricRepresentation_apply_inv_apply]
  rw [map_sub, map_smul]
  have hB : CoxeterMatrix.geometricForm M (simpleRoot k) u =
      CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k)) v := by
    rw [hv, F16.Glue.geometricForm_geometricRepresentation]
  rw [hB, ← hv]

theorem root_ne_zero (cs : CoxeterSystem M W) (z : W) (k : B) :
    F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k) ≠ 0 := by
  intro h
  have := F16.Glue.geometricForm_root_self cs z k
  rw [h] at this
  simp at this

/-- The fixed space of `z W_K z⁻¹` is cut out by `B(σ(z) α_k, ·) = 0`, `k ∈ K`. -/
theorem mem_fixSub_conj_parabolic (cs : CoxeterSystem M W) (z : W) (K : Set B) (v : B →₀ ℝ) :
    v ∈ fixSub cs ((F16.parabolic cs K).map (MulAut.conj z).toMonoidHom) ↔
      ∀ k ∈ K, CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k)) v = 0 := by
  constructor
  · intro h k hk
    have hmem : z * cs.simple k * z⁻¹ ∈
        (F16.parabolic cs K).map (MulAut.conj z).toMonoidHom := by
      refine ⟨cs.simple k, Subgroup.subset_closure ⟨k, hk, rfl⟩, ?_⟩
      simp [MulAut.conj_apply]
    have h1 := h _ hmem
    rw [conj_simple_apply] at h1
    have h2 := sub_eq_self.mp h1
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 (root_ne_zero cs z k)
  · intro h
    have hle : (F16.parabolic cs K).map (MulAut.conj z).toMonoidHom ≤ vecStab cs v := by
      rw [Subgroup.map_le_iff_le_comap]
      unfold F16.parabolic
      rw [Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      change F16.CoxeterSystem.geometricRepresentation cs (z * cs.simple k * z⁻¹) v = v
      rw [conj_simple_apply, h k hk]
      simp
    intro w hw
    exact hle hw

end LinAlg

section Dim

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem form_nondeg (cs : CoxeterSystem M W) : (CoxeterMatrix.geometricForm M).Nondegenerate := by
  have sep : ∀ x : B →₀ ℝ, (∀ y, CoxeterMatrix.geometricForm M x y = 0) → x = 0 := by
    intro x hx
    by_contra hne
    have h := F8.geometricForm_pos cs x hne
    have h0 : CoxeterMatrix.geometricForm M x x = 0 := hx x
    exact absurd h (by rw [show F8.CoxeterMatrix.geometricForm M x x = 0 from h0]; exact lt_irrefl _)
  refine ⟨sep, fun y hy => sep y (fun x => ?_)⟩
  rw [F16.Glue.geometricForm_comm]
  exact hy x

theorem finrank_fixSub_conj_parabolic (cs : CoxeterSystem M W) (z : W) (K : Finset B) :
    Module.finrank ℝ (fixSub cs ((F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom)) =
      Fintype.card B - K.card := by
  let f : K → (B →₀ ℝ) := fun k => F16.CoxeterSystem.geometricRepresentation cs z (simpleRoot k.1)
  have hli : LinearIndependent ℝ f := by
    have h0 : LinearIndependent ℝ (fun i : B => (Finsupp.single i (1 : ℝ) : B →₀ ℝ)) := by
      have := (Finsupp.basisSingleOne (R := ℝ) (ι := B)).linearIndependent
      simpa using this
    have h1 : LinearIndependent ℝ (fun k : K => (simpleRoot k.1 : B →₀ ℝ)) :=
      h0.comp (fun k : K => k.1) Subtype.val_injective
    exact h1.map' (F16.CoxeterSystem.geometricRepresentation cs z)
      (LinearMap.ker_eq_bot.2 (F16.Glue.geometricRepresentation_apply_injective cs z))
  have heq : fixSub cs ((F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom) =
      (CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ (Set.range f)) := by
    ext v
    rw [mem_fixSub_conj_parabolic, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h n hn
      induction hn using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact h k.1 k.2
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    · intro h k hk
      exact h (f ⟨k, hk⟩) (Submodule.subset_span ⟨_, rfl⟩)
  rw [heq, LinearMap.BilinForm.finrank_orthogonal (form_nondeg cs), Module.finrank_finsupp_self,
    finrank_span_eq_card hli, Fintype.card_coe]

end Dim

namespace IndepAux

section Lin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] in
/-- Expansion of the canonical form in its first argument along the simple roots. -/
theorem formX_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

omit [DecidableEq B] in

theorem prodX_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v =
      v - ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = ε),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot l) v) • simpleRoot l :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) ε v

/-- Coordinates of `σ(c_ε) v`: only the coordinates of colour `ε` move. -/
theorem prodX_coord (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) (m : B) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v m =
      if χ.colour m = ε then v m - 2 * CoxeterMatrix.geometricForm M (simpleRoot m) v else v m := by
  rw [prodX_apply, Finsupp.sub_apply, Finset.sum_apply']
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

theorem prodX_coord_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) {m : B}
    (hm : χ.colour m ≠ ε) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v m = v m := by
  rw [prodX_coord, ite_eq_right hm]

/-- `σ(c_ε) α_l = -α_l` for `l` of colour `ε`. -/
theorem prodX_simple_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) {l : B}
    (hl : χ.colour l = ε) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (simpleRoot l) = -simpleRoot l := by
  ext m
  rw [prodX_coord]
  split_ifs with hm
  · by_cases hml : m = l
    · subst hml
      rw [F16.Glue.geometricForm_simpleRoot_self]
      simp [simpleRoot]
      norm_num
    · rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hml (hm.trans hl.symm)]
      simp [simpleRoot, Ne.symm hml]
  · have hml : l ≠ m := fun h => hm (h ▸ hl)
    simp [simpleRoot, hml]

omit [DecidableEq B] in
/-- `c_ε` is an involution on `V`. -/
theorem prodX_invol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply]
  have h : χ.prod ε * χ.prod ε = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) ε
  rw [h, F16.Glue.geometricRepresentation_one_apply]

omit [Fintype B] in
theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (l : B) :
    simpleRoot l ∈ positiveRoots cs := by
  refine ⟨F16.Glue.simpleRoot_mem_roots cs l, fun m => ?_⟩
  simp only [simpleRoot, Finsupp.single_apply]
  split_ifs <;> norm_num

omit [Fintype B] in
theorem neg_simpleRoot_ne_simpleRoot (l i : B) : -simpleRoot l ≠ simpleRoot i := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v l) h
  simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply] at this
  split_ifs at this <;> norm_num at this

omit [Fintype B] [DecidableEq B] in
theorem simpleRoot_injective : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  intro i j h
  exact Finsupp.single_left_injective one_ne_zero h

/-- A positive root that is not a simple root of colour `ε` stays positive under `c_ε`. -/
theorem prodX_pos (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (a : B →₀ ℝ)
    (ha : a ∈ positiveRoots cs) (hne : ∀ l, χ.colour l = ε → a ≠ simpleRoot l) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) a ∈ positiveRoots cs := by
  obtain ⟨hroot, hnn⟩ := ha
  have hroot' : F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) a ∈ roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs _ hroot
  refine ⟨hroot', ?_⟩
  by_cases hm : ∃ m, χ.colour m ≠ ε ∧ 0 < a m
  · obtain ⟨m, hmc, hmpos⟩ := hm
    rcases (F8.root_nonneg_or_nonpos cs _ hroot').1 with h | h
    · exact h
    · exfalso
      have h1 := h m
      rw [prodX_coord_other cs χ ε a hmc] at h1
      linarith
  · exfalso
    push Not at hm
    have hz : ∀ m, χ.colour m ≠ ε → a m = 0 := fun m hm' => le_antisymm (hm m hm') (hnn m)
    have ha0 : a ≠ 0 := F16.Glue.root_ne_zero cs hroot
    obtain ⟨l0, hl0⟩ : ∃ l0, a l0 ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (Finsupp.ext h)
    have hl0pos : 0 < a l0 := lt_of_le_of_ne (hnn l0) (Ne.symm hl0)
    have hl0c : χ.colour l0 = ε := by
      by_contra hc
      exact hl0 (hz l0 hc)
    have hB : CoxeterMatrix.geometricForm M (simpleRoot l0) a = a l0 := by
      rw [F16.Glue.geometricForm_comm, formX_eq_sum]
      rw [Finset.sum_eq_single l0]
      · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
      · intro k hk hkl
        have hkc : χ.colour k = ε := by
          by_contra hc
          exact (Finsupp.mem_support_iff.mp hk) (hz k hc)
        rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkl (hkc.trans hl0c.symm), mul_zero]
      · intro h
        exact absurd (Finsupp.mem_support_iff.mpr hl0) h
    have hs := F16.Glue.geometricRepresentation_mem_roots cs (cs.simple l0) hroot
    rw [F16.Glue.geometricRepresentation_simple_apply, hB] at hs
    rcases (F8.root_nonneg_or_nonpos cs _ hs).1 with h | h
    · have h1 := h l0
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at h1
      linarith
    · have hrest : ∀ k, k ≠ l0 → a k = 0 := by
        intro k hk
        have h1 := h k
        simp only [Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply,
          smul_eq_mul, Ne.symm hk, ite_false, mul_zero, sub_zero] at h1
        exact le_antisymm h1 (hnn k)
      have haeq : a = a l0 • simpleRoot l0 := by
        ext k
        by_cases hk : k = l0
        · subst hk
          simp [simpleRoot]
        · simp [simpleRoot, Ne.symm hk, hrest k hk]
      rcases F8.Roots.eq_one_or_eq_neg_one_of_eq_smul cs hroot
          (F16.Glue.simpleRoot_mem_roots cs l0) haeq with h1 | h1
      · exact hne l0 hl0c (by rw [haeq, h1, one_smul])
      · linarith

/-- The vector `v` with the negative parts of its coordinates of the colour other than `ε` removed. -/
noncomputable def ppart {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm (fun m => if χ.colour m = ε then v m else max (v m) 0)

omit [DecidableEq B] in
theorem ppart_apply {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) (m : B) :
    ppart χ ε v m = if χ.colour m = ε then v m else max (v m) 0 := by
  simp [ppart]

/-- `σ(c_ε)` on the positive part, the identity on the rest. -/
noncomputable def plMap (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (ppart χ ε v) + (v - ppart χ ε v)

theorem plMap_coord_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ)
    {m : B} (hm : χ.colour m ≠ ε) : plMap cs χ ε v m = v m := by
  simp only [plMap, Finsupp.add_apply, Finsupp.sub_apply]
  rw [prodX_coord_other cs χ ε _ hm]
  ring

omit [DecidableEq B] in
theorem plMap_of_nonneg (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ)
    (hv : ∀ m, χ.colour m ≠ ε → 0 ≤ v m) :
    plMap cs χ ε v = F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) v := by
  have hp : ppart χ ε v = v := by
    ext m
    rw [ppart_apply]
    split_ifs with h
    · rfl
    · exact max_eq_left (hv m h)
  rw [plMap, hp, sub_self, add_zero]

theorem plMap_neg_simple_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) {l : B}
    (hl : χ.colour l ≠ ε) : plMap cs χ ε (-simpleRoot l) = -simpleRoot l := by
  have hp : ppart χ ε (-simpleRoot l) = 0 := by
    ext m
    rw [ppart_apply]
    split_ifs with h
    · have hml : l ≠ m := fun h' => hl (h' ▸ h)
      simp [simpleRoot, hml]
    · simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> norm_num
  rw [plMap, hp, map_zero, zero_add, sub_zero]

theorem plMap_invol (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) (v : B →₀ ℝ) :
    plMap cs χ ε (plMap cs χ ε v) = v := by
  have hpu : ppart χ ε (plMap cs χ ε v) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (ppart χ ε v) := by
    ext m
    rw [ppart_apply]
    by_cases h : χ.colour m = ε
    · rw [ite_eq_left h]
      simp only [plMap, Finsupp.add_apply, Finsupp.sub_apply]
      rw [ppart_apply, ite_eq_left h]
      ring
    · rw [ite_eq_right h, plMap_coord_other cs χ ε v h, prodX_coord_other cs χ ε _ h, ppart_apply, ite_eq_right h]
  have hdef : plMap cs χ ε (plMap cs χ ε v) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod ε) (ppart χ ε (plMap cs χ ε v)) +
        (plMap cs χ ε v - ppart χ ε (plMap cs χ ε v)) := rfl
  rw [hdef, hpu, prodX_invol]
  simp only [plMap]
  abel

theorem plMap_injective (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) :
    Function.Injective (plMap cs χ ε) :=
  Function.LeftInverse.injective (plMap_invol cs χ ε)

omit [DecidableEq B] in
theorem ppart_sum {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ε : Bool) {ι : Type*}
    (s : Finset ι) (g : ι → B →₀ ℝ) (lam : ι → ℝ) (hlam : ∀ x ∈ s, 0 ≤ lam x)
    (hsc : ∀ m, χ.colour m ≠ ε → (∀ x ∈ s, 0 ≤ g x m) ∨ (∀ x ∈ s, g x m ≤ 0)) :
    ppart χ ε (∑ x ∈ s, lam x • g x) = ∑ x ∈ s, lam x • ppart χ ε (g x) := by
  ext m
  rw [ppart_apply, Finset.sum_apply', Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul, ppart_apply]
  by_cases h : χ.colour m = ε
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rcases hsc m h with hpos | hneg
    · rw [max_eq_left (Finset.sum_nonneg fun x hx => mul_nonneg (hlam x hx) (hpos x hx))]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [max_eq_left (hpos x hx)]
    · rw [max_eq_right (Finset.sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (hlam x hx) (hneg x hx))]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [max_eq_right (hneg x hx), mul_zero]

omit [DecidableEq B] in
/-- `τ~_ε` is additive and positively homogeneous on a family that is sign-coherent at the coordinates
of the other colour. -/
theorem plMap_sum (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ε : Bool) {ι : Type*}
    (s : Finset ι) (g : ι → B →₀ ℝ) (lam : ι → ℝ) (hlam : ∀ x ∈ s, 0 ≤ lam x)
    (hsc : ∀ m, χ.colour m ≠ ε → (∀ x ∈ s, 0 ≤ g x m) ∨ (∀ x ∈ s, g x m ≤ 0)) :
    plMap cs χ ε (∑ x ∈ s, lam x • g x) = ∑ x ∈ s, lam x • plMap cs χ ε (g x) := by
  simp only [plMap]
  rw [ppart_sum χ ε s g lam hlam hsc, map_sum]
  simp only [map_smul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Lin

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem not_neg_black_of_pos {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ positiveRoots cs) : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
  rintro ⟨i, _, rfl⟩
  have h1 := ha.2 i
  norm_num [simpleRoot] at h1

/-- `R = τ_+ τ_-`. -/
theorem rpl_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) (ha : a ∈ aPos cs) :
    plMap cs χ true (plMap cs χ false a) = Rphi χ a := by
  rcases (F16.mem_aPos cs a).1 ha with hpos | ⟨l, rfl⟩
  · by_cases hw : ∃ i, χ.colour i = false ∧ a = simpleRoot i
    · obtain ⟨l, hl, rfl⟩ := hw
      rw [Rphi, ite_eq_left ⟨l, hl, rfl⟩,
        plMap_of_nonneg cs χ false _ (fun m _ => (simpleRoot_mem_positiveRoots cs l).2 m),
        prodX_simple_self cs χ false hl,
        plMap_neg_simple_other cs χ true (by simp [hl])]
    · rw [Rphi, ite_eq_right hw, ite_eq_right (not_neg_black_of_pos χ hpos)]
      have h2 := prodX_pos cs χ false a hpos (fun l hl h => hw ⟨l, hl, h⟩)
      rw [plMap_of_nonneg cs χ false a (fun m _ => hpos.2 m),
        plMap_of_nonneg cs χ true _ (fun m _ => h2.2 m),
        F16.Glue.geometricRepresentation_mul_apply]
  · have hw : ¬ ∃ i, χ.colour i = false ∧ -simpleRoot l = simpleRoot i := by
      rintro ⟨i, _, h⟩
      exact neg_simpleRoot_ne_simpleRoot l i h
    cases hc : χ.colour l
    · have hb : ¬ ∃ i, χ.colour i = true ∧ -simpleRoot l = -simpleRoot i := by
        rintro ⟨i, hi, h⟩
        have h' := simpleRoot_injective (neg_injective h)
        subst h'
        rw [hc] at hi
        exact Bool.false_ne_true hi
      rw [Rphi, ite_eq_right hw, ite_eq_right hb, F16.Glue.geometricRepresentation_mul_apply]
      have h1 : plMap cs χ false (-simpleRoot l) = simpleRoot l := by
        rw [plMap_of_nonneg cs χ false _ (fun m hm => ?_), map_neg, prodX_simple_self cs χ false hc,
          neg_neg]
        have hml : l ≠ m := fun h => hm (h ▸ hc)
        simp [simpleRoot, hml]
      rw [h1, map_neg, prodX_simple_self cs χ false hc, neg_neg,
        plMap_of_nonneg cs χ true _ (fun m _ => (simpleRoot_mem_positiveRoots cs l).2 m)]
    · rw [Rphi, ite_eq_right hw, ite_eq_left ⟨l, hc, rfl⟩, neg_neg,
        plMap_neg_simple_other cs χ false (by simp [hc]),
        plMap_of_nonneg cs χ true _ (fun m hm => ?_), map_neg, prodX_simple_self cs χ true hc, neg_neg]
      have hml : l ≠ m := fun h => hm (h ▸ hc)
      simp [simpleRoot, hml]

/-- `R` maps `Φ_{≥-1}` into itself. -/
theorem Rphi_mem_aPos (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a ∈ aPos cs := by
  rw [F16.mem_aPos] at ha ⊢
  rcases ha with hpos | ⟨l, rfl⟩
  · by_cases hw : ∃ i, χ.colour i = false ∧ a = simpleRoot i
    · rw [Rphi, ite_eq_left hw]
      obtain ⟨l, _, rfl⟩ := hw
      exact Or.inr ⟨l, rfl⟩
    · rw [Rphi, ite_eq_right hw, ite_eq_right (not_neg_black_of_pos χ hpos), F16.Glue.geometricRepresentation_mul_apply]
      have h2 := prodX_pos cs χ false a hpos (fun l hl h => hw ⟨l, hl, h⟩)
      by_cases hb2 : ∃ l, χ.colour l = true ∧
          F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a = simpleRoot l
      · obtain ⟨l, hl, hl2⟩ := hb2
        rw [hl2, prodX_simple_self cs χ true hl]
        exact Or.inr ⟨l, rfl⟩
      · exact Or.inl (prodX_pos cs χ true _ h2 (fun l hl h => hb2 ⟨l, hl, h⟩))
  · have hw : ¬ ∃ i, χ.colour i = false ∧ -simpleRoot l = simpleRoot i := by
      rintro ⟨i, _, h⟩
      exact neg_simpleRoot_ne_simpleRoot l i h
    cases hc : χ.colour l
    · have hb : ¬ ∃ i, χ.colour i = true ∧ -simpleRoot l = -simpleRoot i := by
        rintro ⟨i, hi, h⟩
        have h' := simpleRoot_injective (neg_injective h)
        subst h'
        rw [hc] at hi
        exact Bool.false_ne_true hi
      rw [Rphi, ite_eq_right hw, ite_eq_right hb, F16.Glue.geometricRepresentation_mul_apply, map_neg,
        prodX_simple_self cs χ false hc, neg_neg]
      refine Or.inl (prodX_pos cs χ true _ (simpleRoot_mem_positiveRoots cs l) (fun m hm h => ?_))
      have h' := simpleRoot_injective h
      subst h'
      rw [hc] at hm
      exact Bool.false_ne_true hm
    · rw [Rphi, ite_eq_right hw, ite_eq_left ⟨l, hc, rfl⟩, neg_neg]
      exact Or.inl (simpleRoot_mem_positiveRoots cs l)

/-- `R` is injective on `Φ_{≥-1}` (each `τ~_ε` is an involution). -/
theorem Rphi_injOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) (h : Rphi χ a = Rphi χ b) : a = b := by
  rw [← rpl_eq cs χ a ha, ← rpl_eq cs χ b hb] at h
  exact plMap_injective cs χ false (plMap_injective cs χ true h)

theorem Rphi_iter_mem_aPos (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : (Rphi χ)^[k] a ∈ aPos cs := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Rphi_mem_aPos cs χ ih

theorem Rphi_iter_injOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) {a b : B →₀ ℝ}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : (Rphi χ)^[k] a = (Rphi χ)^[k] b) : a = b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (Rphi_injOn cs χ (Rphi_iter_mem_aPos cs χ k ha) (Rphi_iter_mem_aPos cs χ k hb) h)

/-- `R` permutes the finite set `Φ_{≥-1}`, so a positive power of it is the identity there. -/
theorem Rphi_period (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∃ P : ℕ, 0 < P ∧ ∀ a ∈ aPos cs, (Rphi χ)^[P] a = a := by
  classical
  let φ : aPos cs → aPos cs := fun x => ⟨Rphi χ x.1, Rphi_mem_aPos cs χ x.2⟩
  have hinj : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    exact Rphi_injOn cs χ x.2 y.2 (congrArg Subtype.val h)
  let e : Equiv.Perm (aPos cs) := Equiv.ofBijective φ hinj.bijective_of_finite
  refine ⟨orderOf e, orderOf_pos e, fun a ha => ?_⟩
  have hpow : ∀ n : ℕ, ∀ x : aPos cs, ((e ^ n) x : B →₀ ℝ) = (Rphi χ)^[n] x.1 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih x]
      rfl
  have h1 := hpow (orderOf e) ⟨a, ha⟩
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h1
  exact h1.symm

open Classical in
/-- `R` is periodic on `Φ_{≥-1}`. -/
theorem gammaC_image_Rphi (cs : CoxeterSystem M W) (χ : Bicolouring cs) {f : Finset (B →₀ ℝ)}
    (hf : f ∈ gammaC χ) : f.image (Rphi χ) ∈ gammaC χ := by
  obtain ⟨P, hP, hper⟩ := Rphi_period cs χ
  rw [F16.CpfApi.mem_gammaC_iff] at hf ⊢
  obtain ⟨hsub, hcomp⟩ := hf
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Rphi_mem_aPos cs χ (hsub ha)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    obtain ⟨k, i, hk1, hk2⟩ := hcomp a ha b hb hab
    have hP1 : P - 1 + 1 = P := Nat.sub_add_cancel hP
    cases k with
    | zero =>
      refine ⟨P - 1, i, ?_, ?_⟩
      · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hP1, hper a (hsub ha)]
        exact hk1
      · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, hP1, hper b (hsub hb)]
        exact hk2
    | succ k =>
      refine ⟨k, i, ?_, ?_⟩
      · rw [← Function.iterate_succ_apply]
        exact hk1
      · rw [← Function.iterate_succ_apply]
        exact hk2

open Classical in
theorem gammaC_image_iter (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ)
    {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) : f.image ((Rphi χ)^[k]) ∈ gammaC χ := by
  induction k with
  | zero =>
    have h : f.image ((Rphi χ)^[0]) = f := by
      rw [Function.iterate_zero]
      exact Finset.image_id
    rw [h]
    exact hf
  | succ k ih =>
    have h : f.image ((Rphi χ)^[k + 1]) = (f.image ((Rphi χ)^[k])).image (Rphi χ) := by
      rw [Finset.image_image]
      congr 1
      funext x
      exact Function.iterate_succ_apply' _ _ _
    rw [h]
    exact gammaC_image_Rphi cs χ ih

/-- at each coordinate its elements are all `≥ 0` or all
`≤ 0` (a negative simple root `-α_m` in the face forces the `m`-coordinate of the others to vanish). -/
theorem face_signCoh (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hC : ∀ (i : B) (β : B →₀ ℝ), β ∈ aPos cs → β ≠ -simpleRoot i → Compat χ (-simpleRoot i) β →
      β i = 0)
    {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (m : B) :
    (∀ b ∈ f, 0 ≤ b m) ∨ (∀ b ∈ f, b m ≤ 0) := by
  rw [F16.CpfApi.mem_gammaC_iff] at hf
  obtain ⟨hsub, hcomp⟩ := hf
  by_cases h : -simpleRoot m ∈ f
  · right
    intro b hb
    by_cases hbm : b = -simpleRoot m
    · subst hbm
      simp [simpleRoot]
    · rw [hC m b (hsub hb) hbm (hcomp _ h b hb (Ne.symm hbm))]
  · left
    intro b hb
    rcases (F16.mem_aPos cs b).1 (hsub hb) with hpos | ⟨l, rfl⟩
    · exact hpos.2 m
    · have hlm : l ≠ m := fun h' => h (h' ▸ hb)
      simp [simpleRoot, hlm]

open Classical in
/-- One step of the transport: -/
theorem rpl_family (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hC : ∀ (i : B) (β : B →₀ ℝ), β ∈ aPos cs → β ≠ -simpleRoot i → Compat χ (-simpleRoot i) β →
      β i = 0)
    {ι : Type*} (s : Finset ι) (g : ι → B →₀ ℝ) (lam : ι → ℝ) (hface : s.image g ∈ gammaC χ)
    (hlam : ∀ x ∈ s, 0 ≤ lam x) :
    plMap cs χ true (plMap cs χ false (∑ x ∈ s, lam x • g x)) = ∑ x ∈ s, lam x • Rphi χ (g x) := by
  have hsub : ∀ x ∈ s, g x ∈ aPos cs := fun x hx =>
    ((F16.CpfApi.mem_gammaC_iff χ _).1 hface).1 (Finset.mem_image_of_mem g hx)
  have hsc1 : ∀ m, χ.colour m ≠ false → (∀ x ∈ s, 0 ≤ g x m) ∨ (∀ x ∈ s, g x m ≤ 0) := by
    intro m _
    rcases face_signCoh cs χ hC hface m with h | h
    · exact Or.inl fun x hx => h _ (Finset.mem_image_of_mem g hx)
    · exact Or.inr fun x hx => h _ (Finset.mem_image_of_mem g hx)
  rw [plMap_sum cs χ false s g lam hlam hsc1]
  have hface2 : (s.image g).image (Rphi χ) ∈ gammaC χ := gammaC_image_Rphi cs χ hface
  have hrw : ∀ m, χ.colour m ≠ true → ∀ x ∈ s, plMap cs χ false (g x) m = Rphi χ (g x) m := by
    intro m hm x hx
    rw [← rpl_eq cs χ (g x) (hsub x hx), plMap_coord_other cs χ true _ hm]
  have hsc2 : ∀ m, χ.colour m ≠ true →
      (∀ x ∈ s, 0 ≤ plMap cs χ false (g x) m) ∨ (∀ x ∈ s, plMap cs χ false (g x) m ≤ 0) := by
    intro m hm
    rcases face_signCoh cs χ hC hface2 m with h | h
    · refine Or.inl fun x hx => ?_
      rw [hrw m hm x hx]
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem g hx))
    · refine Or.inr fun x hx => ?_
      rw [hrw m hm x hx]
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem g hx))
  rw [plMap_sum cs χ true s (fun x => plMap cs χ false (g x)) lam hlam hsc2]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [rpl_eq cs χ (g x) (hsub x hx)]

open Classical in
/-- The transport along `R^k`: -/
theorem rpl_family_iter (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hC : ∀ (i : B) (β : B →₀ ℝ), β ∈ aPos cs → β ≠ -simpleRoot i → Compat χ (-simpleRoot i) β →
      β i = 0)
    {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (hlam : ∀ x ∈ s, 0 ≤ lam x) (k : ℕ) :
    ∀ g : ι → B →₀ ℝ, s.image g ∈ gammaC χ →
      (fun v => plMap cs χ true (plMap cs χ false v))^[k] (∑ x ∈ s, lam x • g x) =
        ∑ x ∈ s, lam x • (Rphi χ)^[k] (g x) := by
  induction k with
  | zero => intro g _; rfl
  | succ k ih =>
    intro g hface
    rw [Function.iterate_succ_apply]
    have h1 := rpl_family cs χ hC s g lam hface hlam
    rw [h1]
    have hface' : s.image (fun x => Rphi χ (g x)) ∈ gammaC χ := by
      have h2 := gammaC_image_Rphi cs χ hface
      rw [Finset.image_image] at h2
      exact h2
    rw [ih (fun x => Rphi χ (g x)) hface']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Function.iterate_succ_apply]

open Classical in

theorem face_roots_indep_of_c10 (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hC : ∀ (i : B) (β : B →₀ ℝ), β ∈ aPos cs → β ≠ -simpleRoot i → Compat χ (-simpleRoot i) β →
      β i = 0)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) : LinearIndependent ℝ (fun a : f => (a : B →₀ ℝ)) := by
  have hfsub := (F16.CpfApi.mem_gammaC_iff χ f).1 hf
  have key : ∀ (s : Finset f) (g : f → ℝ), ∑ x ∈ s, g x • (x : B →₀ ℝ) = 0 →
      ∀ x0 ∈ s, ¬ (0 < g x0) := by
    intro s g hsum x0 hx0 hpos
    have hface : s.image (fun x : f => (x : B →₀ ℝ)) ∈ gammaC χ := by
      refine (F16.gammaC_isComplex cs χ).2 f hf _ (fun y hy => ?_)
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
      exact x.2
    let lam : f → ℝ := fun x => max (g x) 0
    let mu : f → ℝ := fun x => max (-g x) 0
    have hgm : ∀ x, g x = lam x - mu x := by
      intro x
      simp only [lam, mu]
      rcases le_total 0 (g x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
    have hrel : ∑ x ∈ s, lam x • (x : B →₀ ℝ) = ∑ x ∈ s, mu x • (x : B →₀ ℝ) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp_rw [← sub_smul, ← hgm]
      exact hsum
    obtain ⟨k, i, hki⟩ : ∃ (k : ℕ) (i : B), (Rphi χ)^[k] (x0 : B →₀ ℝ) = -simpleRoot i := by
      by_cases hy : ∃ y ∈ f, y ≠ (x0 : B →₀ ℝ)
      · obtain ⟨y, hy, hyne⟩ := hy
        obtain ⟨k, i, h1, _⟩ := hfsub.2 x0 x0.2 y hy (Ne.symm hyne)
        exact ⟨k, i, h1⟩
      · exfalso
        push Not at hy
        have hs : ∑ x ∈ s, g x • (x : B →₀ ℝ) = g x0 • (x0 : B →₀ ℝ) := by
          rw [Finset.sum_eq_single x0]
          · intro x _ hx
            exact absurd (Subtype.ext (hy x x.2)) hx
          · intro h
            exact absurd hx0 h
        rw [hs] at hsum
        rcases smul_eq_zero.1 hsum with h | h
        · linarith
        · rcases (F16.mem_aPos cs _).1 (hfsub.1 x0.2) with hp | ⟨l, hl⟩
          · exact F16.Glue.root_ne_zero cs hp.1 h
          · rw [hl] at h
            exact F16.Glue.simpleRoot_ne_zero l (neg_eq_zero.1 h)
    have hT1 := rpl_family_iter cs χ hC s lam (fun x _ => le_max_right _ _) k
      (fun x : f => (x : B →₀ ℝ)) hface
    have hT2 := rpl_family_iter cs χ hC s mu (fun x _ => le_max_right _ _) k
      (fun x : f => (x : B →₀ ℝ)) hface
    rw [hrel, hT2] at hT1
    have hcoord := congrArg (fun v : B →₀ ℝ => v i) hT1
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at hcoord
    have hzero : ∀ x ∈ s, x ≠ x0 → ((Rphi χ)^[k] (x : B →₀ ℝ)) i = 0 := by
      intro x hx hxne
      have hF := gammaC_image_iter cs χ k hface
      rw [F16.CpfApi.mem_gammaC_iff] at hF
      have hxa : (x : B →₀ ℝ) ∈ aPos cs := hfsub.1 x.2
      have hx0a : (x0 : B →₀ ℝ) ∈ aPos cs := hfsub.1 x0.2
      have hmem0 : -simpleRoot i ∈ (s.image (fun x : f => (x : B →₀ ℝ))).image ((Rphi χ)^[k]) := by
        rw [← hki]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx0)
      have hmem : (Rphi χ)^[k] (x : B →₀ ℝ) ∈
          (s.image (fun x : f => (x : B →₀ ℝ))).image ((Rphi χ)^[k]) :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
      have hne : (Rphi χ)^[k] (x : B →₀ ℝ) ≠ -simpleRoot i := by
        rw [← hki]
        intro h
        exact hxne (Subtype.ext (Rphi_iter_injOn cs χ k hxa hx0a h))
      exact hC i _ (hF.1 hmem) hne (hF.2 _ hmem0 _ hmem (Ne.symm hne))
    rw [Finset.sum_eq_single x0 (fun x hx hxne => by rw [hzero x hx hxne, mul_zero])
        (fun h => absurd hx0 h),
      Finset.sum_eq_single x0 (fun x hx hxne => by rw [hzero x hx hxne, mul_zero])
        (fun h => absurd hx0 h), hki] at hcoord
    have h1 : lam x0 = g x0 := max_eq_left hpos.le
    have h2 : mu x0 = 0 := max_eq_right (by linarith)
    rw [h1, h2] at hcoord
    simp [simpleRoot] at hcoord
    linarith
  rw [linearIndependent_iff']
  intro s g hsum x0 hx0
  rcases lt_trichotomy (g x0) 0 with h | h | h
  · exfalso
    refine key s (fun x => -g x) ?_ x0 hx0 (by linarith)
    simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_zero]
  · exact h
  · exact absurd h (key s g hsum x0 hx0)

end Rot

end IndepAux

section Reduction

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in

theorem mem_stabF_iff_pts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : Finset (CPFVtx B))
    (ht : t ∈ cpf cs χ) (w : W) :
    w ∈ stabF cs t ↔ ∀ x ∈ t.image CPFVtx.pt,
      F16.CoxeterSystem.geometricRepresentation cs w x = x := by
  rw [F18.mem_stabF_iff cs χ t ht w]
  constructor
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact congrArg CPFVtx.pt (h v hv)
  · intro h v hv
    have := h v.pt (Finset.mem_image_of_mem _ hv)
    change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs w v.pt) = v
    rw [this]

/-- Fomin-Zelevinsky's existence of the
compatibility degree, which rests on the periodicity of the bipartite rotation and the role of `w₀`):  Both open sub-lemmas now rest on it
alone: -/
theorem compat_c10 (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (i : B) (β : B →₀ ℝ), β ∈ aPos cs → β ≠ -simpleRoot i → Compat χ (-simpleRoot i) β →
      β i = 0 := by
  intro i β hβ _ hc
  have hneg : -simpleRoot i ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  exact ((F49.compat_c1 cs χ).2 (-simpleRoot i) hneg β hβ 0 i rfl).1 hc

/-- the roots of a compatible set are linearly independent.** The
elements of a face `f` of the cluster complex `Γ` are linearly independent vectors. The library's route: -/
theorem face_roots_indep (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (hf : f ∈ gammaC χ) : LinearIndependent ℝ (fun a : f => (a : B →₀ ℝ)) := by

  -- proved above; its axioms are exactly the three).
  have hC : ∀ (i : B) (β : B →₀ ℝ), β ∈ aPos cs → β ≠ -simpleRoot i → Compat χ (-simpleRoot i) β →
      β i = 0 :=
    compat_c10 cs χ
  exact IndepAux.face_roots_indep_of_c10 cs χ hC f hf

open Classical in
/-- **(a)**, from (a'): the points `σ(u) x_a = σ(u) (1 - c)⁻¹ a` of the vertices of a face are linearly
independent (the image of `f` under the injective linear map `σ(u) (1 - c)⁻¹`), and the vertices differ in
their roots, so the span has dimension `|t|`. -/
theorem face_points_rank (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : Finset (CPFVtx B))
    (ht : t ∈ cpf cs χ) :
    Module.finrank ℝ (Submodule.span ℝ (↑(t.image CPFVtx.pt) : Set (B →₀ ℝ))) = t.card := by
  obtain ⟨f, hf, u, h⟩ := (F16.CpfApi.mem_cpf_iff cs χ t).1 ht
  have hli0 := face_roots_indep cs χ f hf
  obtain ⟨hbij, hspec⟩ := F16.one_sub_cox_bijective cs χ
  let T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  let e : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) := LinearEquiv.ofBijective T hbij
  have hxv : ∀ a, xv χ a = e.symm a := by
    intro a
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    have h1 := hspec a
    show xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (xv χ a) = a
    exact h1
  let Φ : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    (F16.CoxeterSystem.geometricRepresentation cs u) ∘ₗ e.symm.toLinearMap
  have hΦ : Function.Injective Φ :=
    (F16.Glue.geometricRepresentation_apply_injective cs u).comp e.symm.injective
  have hli : LinearIndependent ℝ (fun a : f => Φ (a : B →₀ ℝ)) :=
    hli0.map' Φ (LinearMap.ker_eq_bot.2 hΦ)
  have hset : (↑(t.image CPFVtx.pt) : Set (B →₀ ℝ)) = Set.range (fun a : f => Φ (a : B →₀ ℝ)) := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (h v).1 hv
      exact ⟨⟨a, ha⟩, by simp [Φ, hxv]⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      refine ⟨⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩, (h _).2 ⟨a, ha, rfl⟩, ?_⟩
      simp [Φ, hxv]
  have ht2 : t = f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) := by
    ext v
    rw [Finset.mem_image]
    exact h v
  have hcard : t.card = f.card := by
    rw [ht2, Finset.card_image_of_injective]
    intro a b hab
    exact congrArg CPFVtx.root hab
  rw [hset, finrank_span_eq_card hli, Fintype.card_coe, hcard]

section EOrder

theorem eo_xv_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) {x a : B →₀ ℝ}
    (h : x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) :
    x = xv χ a := by
  obtain ⟨hbij, hspec⟩ := F16.one_sub_cox_bijective cs χ
  apply hbij.1
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  rw [h, hspec a]

theorem eo_xv_sub (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (F16.one_sub_cox_bijective cs χ).2 a

/-- `c x_a = x_a - a`. -/
theorem eo_cox_xv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = xv χ a - a := by
  calc F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)
      = xv χ a - (xv χ a -
          F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)) :=
        (sub_sub_cancel _ _).symm
    _ = xv χ a - a := by rw [eo_xv_sub cs χ a]

/-- `B(a, a) = 2 B(a, x_a)` for every vector `a` (`a = x_a - c x_a`, `c` preserves `B`). -/
theorem eo_form_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M a a = 2 * F16.CoxeterMatrix.geometricForm M a (xv χ a) := by
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod true * χ.prod false)
    (xv χ a) (xv χ a)
  rw [eo_cox_xv cs χ a] at hinv
  have hsymm := F16.Glue.geometricForm_comm (M := M) (xv χ a) a
  simp only [map_sub, LinearMap.sub_apply] at hinv
  linarith

/-- `2 B(a, x_a) = 1` for every root `a`. -/
theorem eo_two_form_xv (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ F16.roots cs) : 2 * F16.CoxeterMatrix.geometricForm M a (xv χ a) = 1 := by
  rw [← eo_form_self cs χ a]
  obtain ⟨w, i, rfl⟩ := ha
  exact F16.Glue.geometricForm_root_self cs w i

/-- An identity behind Serre duality: `B(g y, x - g x) = -B(x, y - g y)` for every `g` (`g` preserves `B`). -/
theorem eo_serre_aux (cs : CoxeterSystem M W) (g : W) (x y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g y)
        (x - F16.CoxeterSystem.geometricRepresentation cs g x) =
      -F16.CoxeterMatrix.geometricForm M x (y - F16.CoxeterSystem.geometricRepresentation cs g y) := by
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs g y x
  have h1 := F16.Glue.geometricForm_comm (M := M) (F16.CoxeterSystem.geometricRepresentation cs g y) x
  have h2 := F16.Glue.geometricForm_comm (M := M) y x
  simp only [map_sub]
  linarith

/-- **Serre duality** `B(c x_b, a) = -B(x_a, b)`. -/
theorem eo_serre (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) a =
      -F16.CoxeterMatrix.geometricForm M (xv χ a) b := by
  have h := eo_serre_aux cs (χ.prod true * χ.prod false) (xv χ a) (xv χ b)
  rwa [eo_xv_sub cs χ a, eo_xv_sub cs χ b] at h

theorem eo_rootRefl_apply (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ F16.roots cs)
    (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs a) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M a v) • a := by
  obtain ⟨w, i, hwi⟩ := ha
  have hex : ∃ t, F16.IsRootReflection cs a t := ⟨w * cs.simple i * w⁻¹, w, i, hwi, rfl⟩
  obtain ⟨w', i', hw', ht'⟩ := Classical.epsilon_spec hex
  show F16.CoxeterSystem.geometricRepresentation cs (Classical.epsilon (F16.IsRootReflection cs a)) v = _
  rw [ht', F16.Glue.geometricRepresentation_conj_apply, hw']

/-- `v - t_{a_1} ⋯ t_{a_k} v ∈ span {a_1, …, a_k}` for roots `a_j`. -/
theorem eo_sub_prod_mem_span (cs : CoxeterSystem M W) :
    ∀ (L : List (B →₀ ℝ)), (∀ a ∈ L, a ∈ F16.roots cs) → ∀ v : B →₀ ℝ,
      v - F16.CoxeterSystem.geometricRepresentation cs ((L.map (F16.rootRefl cs)).prod) v ∈
        Submodule.span ℝ {a | a ∈ L}
  | [], _, v => by simp
  | a :: L, hL, v => by
    have ha : a ∈ F16.roots cs := hL a (by simp)
    have ih := eo_sub_prod_mem_span cs L (fun b hb => hL b (by simp [hb])) v
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      eo_rootRefl_apply cs ha]
    have e : v - (F16.CoxeterSystem.geometricRepresentation cs ((L.map (F16.rootRefl cs)).prod) v -
        (2 * F16.CoxeterMatrix.geometricForm M a
          (F16.CoxeterSystem.geometricRepresentation cs ((L.map (F16.rootRefl cs)).prod) v)) • a) =
        (v - F16.CoxeterSystem.geometricRepresentation cs ((L.map (F16.rootRefl cs)).prod) v) +
          (2 * F16.CoxeterMatrix.geometricForm M a
            (F16.CoxeterSystem.geometricRepresentation cs ((L.map (F16.rootRefl cs)).prod) v)) • a := by
      abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.span_mono ?_ ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · intro b hb
      exact List.mem_cons_of_mem _ hb
    · show a ∈ a :: L
      simp

/-- A product of reflections of roots `B`-orthogonal to `y` fixes `y`. -/
theorem eo_prod_fix (cs : CoxeterSystem M W) :
    ∀ (L : List (B →₀ ℝ)), (∀ a ∈ L, a ∈ F16.roots cs) → ∀ y : B →₀ ℝ,
      (∀ a ∈ L, F16.CoxeterMatrix.geometricForm M a y = 0) →
      F16.CoxeterSystem.geometricRepresentation cs ((L.map (F16.rootRefl cs)).prod) y = y
  | [], _, y, _ => by simp
  | a :: L, hL, y, hy => by
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      eo_prod_fix cs L (fun b hb => hL b (by simp [hb])) y (fun b hb => hy b (by simp [hb])),
      eo_rootRefl_apply cs (hL a (by simp)), hy a (by simp)]
    simp

/-- **The E-order identity**: for an E-ordered list of roots, `t_{a_k} ⋯ t_{a_1} x_b = c x_b` for every `b` of the list
(`t_{a_p}` fixes `x_b` for `p` before `b`, `t_b x_b = x_b - b = c x_b`, and `t_{a_q}` fixes `c x_b` for `q` after `b`, by
Serre duality). -/
theorem eo_prod_rev_xv (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (L : List (B →₀ ℝ)), (∀ a ∈ L, a ∈ F16.roots cs) →
      L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0) →
      ∀ b ∈ L, F16.CoxeterSystem.geometricRepresentation cs ((L.reverse.map (F16.rootRefl cs)).prod)
          (xv χ b) =
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)
  | [], _, _, b, hb => by simp at hb
  | a :: L, hL, hP, b, hb => by
    rw [List.pairwise_cons] at hP
    have ha : a ∈ F16.roots cs := hL a (by simp)
    have hL' : ∀ b ∈ L, b ∈ F16.roots cs := fun b hb => hL b (by simp [hb])
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [F16.Glue.geometricRepresentation_mul_apply, eo_rootRefl_apply cs ha]
    by_cases hbL : b ∈ L
    · rw [hP.1 b hbL, mul_zero, zero_smul, sub_zero]
      exact eo_prod_rev_xv cs χ L hL' hP.2 b hbL
    · have hba : b = a := by simpa [hbL] using hb
      rw [hba, eo_two_form_xv cs χ ha, one_smul, ← eo_cox_xv cs χ a]
      apply eo_prod_fix cs L.reverse (fun b' hb' => hL' b' (List.mem_reverse.1 hb'))
      intro b' hb'
      rw [F16.Glue.geometricForm_comm, eo_serre, F16.Glue.geometricForm_comm,
        hP.1 b' (List.mem_reverse.1 hb'), neg_zero]

/-- **(b) for a face with an E-order.**  If the roots of `f` have an E-order `L`, then every vector fixed by the
pointwise fixer of the points `σ(u) x_a` (`a ∈ f`) lies in their span: the fixer contains `u g₀ u⁻¹`,
`g₀ = (t_{a_k} ⋯ t_{a_1})⁻¹ c`, and `Fix(g₀) ⊆ span {x_a : a ∈ f}`. -/
theorem eo_flat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (u : W)
    (L : List (B →₀ ℝ)) (hLf : ∀ a, a ∈ L ↔ a ∈ f) (hroot : ∀ a ∈ f, a ∈ F16.roots cs)
    (hP : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0)) (v : B →₀ ℝ)
    (hv : ∀ w : W, (∀ x ∈ f.image (fun a => F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)),
        F16.CoxeterSystem.geometricRepresentation cs w x = x) →
      F16.CoxeterSystem.geometricRepresentation cs w v = v) :
    v ∈ Submodule.span ℝ
      (↑(f.image (fun a => F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))) : Set (B →₀ ℝ)) := by
  classical
  have hLr : ∀ a ∈ L, a ∈ F16.roots cs := fun a ha => hroot a ((hLf a).1 ha)
  have hPx := eo_prod_rev_xv cs χ L hLr hP
  set P : W := (L.reverse.map (F16.rootRefl cs)).prod with hPdef
  set c : W := χ.prod true * χ.prod false with hcdef
  -- `g₀ = P⁻¹ c` fixes every `x_b`, `b ∈ f`
  have hg0 : ∀ b ∈ f, F16.CoxeterSystem.geometricRepresentation cs (P⁻¹ * c) (xv χ b) = xv χ b := by
    intro b hb
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hPx b ((hLf b).2 hb),
      F16.Glue.geometricRepresentation_inv_apply_apply]
  -- so `u g₀ u⁻¹` fixes the points, and fixes `v`
  have hfix := hv (u * (P⁻¹ * c) * u⁻¹) (by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply, hg0 b hb])
  set v' := F16.CoxeterSystem.geometricRepresentation cs u⁻¹ v with hv'
  have hv'fix : F16.CoxeterSystem.geometricRepresentation cs (P⁻¹ * c) v' = v' := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply] at hfix
    have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs u⁻¹) hfix
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply] at h2
  -- `c v' = P v'`
  have hcP : F16.CoxeterSystem.geometricRepresentation cs c v' =
      F16.CoxeterSystem.geometricRepresentation cs P v' := by
    have h3 := congrArg (F16.CoxeterSystem.geometricRepresentation cs P) hv'fix
    rw [F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_apply_inv_apply] at h3
    exact h3
  -- `(1 - c) v' ∈ span f`
  have hspan : v' - F16.CoxeterSystem.geometricRepresentation cs c v' ∈
      Submodule.span ℝ (f : Set (B →₀ ℝ)) := by
    rw [hcP]
    have h4 := eo_sub_prod_mem_span cs L.reverse (fun a ha => hLr a (List.mem_reverse.1 ha)) v'
    refine Submodule.span_mono ?_ h4
    intro a ha
    exact (hLf a).1 (List.mem_reverse.1 ha)
  -- `v' ∈ span {x_a : a ∈ f}` (`1 - c` is injective and maps `x_a` to `a`)
  obtain ⟨hbij, hspec⟩ := F16.one_sub_cox_bijective cs χ
  let T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - F16.CoxeterSystem.geometricRepresentation cs c
  have hTx : ∀ a, T (xv χ a) = a := by
    intro a
    simp only [T, LinearMap.sub_apply, LinearMap.id_apply]
    exact hspec a
  have himg : (Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ)))).map T =
      Submodule.span ℝ (f : Set (B →₀ ℝ)) := by
    rw [Submodule.map_span, Set.image_image]
    congr 1
    ext a
    simp [hTx]
  have hTv : T v' ∈ (Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ)))).map T := by
    rw [himg]
    simpa only [T, LinearMap.sub_apply, LinearMap.id_apply] using hspan
  obtain ⟨y, hy, hyT⟩ := Submodule.mem_map.1 hTv
  have hyv : y = v' := hbij.1 hyT
  -- `v = σ(u) v'`
  have hv_eq : v = F16.CoxeterSystem.geometricRepresentation cs u v' := by
    rw [hv', F16.Glue.geometricRepresentation_apply_inv_apply]
  have hset : (↑(f.image (fun a => F16.CoxeterSystem.geometricRepresentation cs u (xv χ a))) :
      Set (B →₀ ℝ)) =
      (F16.CoxeterSystem.geometricRepresentation cs u) '' (xv χ '' (f : Set (B →₀ ℝ))) := by
    rw [Finset.coe_image, Set.image_image]
  rw [hset, ← Submodule.map_span, hv_eq]
  exact Submodule.mem_map_of_mem (hyv ▸ hy)

/-- **(for (a'); not used by (b))** The roots of an E-ordered list are linearly independent: a root `a` is not in the
span of the later roots `b` (`B(a, x_b) = 0` for them, `2 B(a, x_a) = 1`, and `b ↦ x_b` is linear), i.e. the matrix
`2 B(a_p, x_{a_q})` is lower unitriangular. -/
theorem eo_linearIndepOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (L : List (B →₀ ℝ)), (∀ a ∈ L, a ∈ F16.roots cs) →
      L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0) →
      LinearIndepOn ℝ id {a | a ∈ L}
  | [], _, _ => by simp
  | a :: L, hL, hP => by
    rw [List.pairwise_cons] at hP
    have ha : a ∈ F16.roots cs := hL a (by simp)
    have ih := eo_linearIndepOn cs χ L (fun b hb => hL b (by simp [hb])) hP.2
    have hset : {x | x ∈ a :: L} = insert a {x | x ∈ L} := by
      ext x
      simp
    rw [hset]
    refine ih.id_insert ?_
    intro hmem
    -- the functional `v ↦ B(a, x_v)` vanishes on the span of `L` but not at `a`
    obtain ⟨hbij, hspec⟩ := F16.one_sub_cox_bijective cs χ
    let e : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) := LinearEquiv.ofBijective
      ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) hbij
    have hxv : ∀ b, xv χ b = e.symm b := by
      intro b
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      show xv χ b - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) = b
      exact hspec b
    let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ := (F16.CoxeterMatrix.geometricForm M a) ∘ₗ e.symm.toLinearMap
    have hφ : ∀ b, φ b = F16.CoxeterMatrix.geometricForm M a (xv χ b) := by
      intro b
      rw [hxv b]
      rfl
    have hφL : Submodule.span ℝ {x | x ∈ L} ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      intro b hb
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ b]
      exact hP.1 b hb
    have h0 : φ a = 0 := hφL hmem
    have h2 := eo_two_form_xv cs χ ha
    rw [hφ a] at h0
    rw [h0] at h2
    norm_num at h2

/-- **(for (a'); not used by (b))** If the roots of `f` have an E-order, they are linearly independent (the
conclusion of `face_roots_indep` for that `f`). -/
theorem eo_linearIndependent (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (L : List (B →₀ ℝ)) (hLf : ∀ a, a ∈ L ↔ a ∈ f) (hroot : ∀ a ∈ f, a ∈ F16.roots cs)
    (hP : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0)) :
    LinearIndependent ℝ (fun a : f => (a : B →₀ ℝ)) := by
  have h := eo_linearIndepOn cs χ L (fun a ha => hroot a ((hLf a).1 ha)) hP
  have hset : {a | a ∈ L} = (f : Set (B →₀ ℝ)) := by
    ext a
    simp [hLf a]
  rw [hset] at h
  exact h

/-- A product of commuting simple reflections of one colour acts by `v ↦ v - Σ_{i ∈ S} 2 B(α_i, v) α_i`. -/
theorem eo_noncommProd_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (bb : Bool) (v : B →₀ ℝ)
    (S : Finset B) (hS : ∀ i ∈ S, χ.colour i = bb)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) v) • F16.simpleRoot i := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, F16.Glue.geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have hS' : ∀ i ∈ S, χ.colour i = bb := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h0 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a)
        (∑ i ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) v) • F16.simpleRoot i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have hcol : χ.colour a = χ.colour i :=
        (hS a (Finset.mem_insert_self a S)).trans (hS i (Finset.mem_insert_of_mem hi)).symm
      rw [map_smul, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hai hcol, smul_zero]
    have h1 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a)
        (v - ∑ i ∈ S, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) v) • F16.simpleRoot i) =
          F16.CoxeterMatrix.geometricForm M (F16.simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, F16.Glue.geometricRepresentation_mul_apply,
      ih hS', F16.Glue.geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

/-- `σ(c_bb) v = v - Σ_{colour i = bb} 2 B(α_i, v) α_i` for the class product `c_bb = χ.prod bb`. -/
theorem eo_prod_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (bb : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod bb) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = bb),
        (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) v) • F16.simpleRoot i := by
  unfold F16.Bicolouring.prod
  exact eo_noncommProd_apply cs χ bb v _ (fun i hi => (Finset.mem_filter.mp hi).2) _

/-- The coordinates of `α_i`. -/
theorem eo_simpleRoot_apply (i j : B) : (F16.simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 := by
  rw [F16.simpleRoot, Finsupp.single_apply]

/-- Coordinates of a class product: `(c_bb v)_j = v_j - 2 B(α_j, v)` for `j` of colour `bb`, else `v_j`. -/
theorem eo_prod_coord (cs : CoxeterSystem M W) (χ : Bicolouring cs) (bb : Bool) (v : B →₀ ℝ) (j : B) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod bb) v) j =
      if χ.colour j = bb then v j - 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) v else v j := by
  rw [eo_prod_apply cs χ bb v, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, eo_simpleRoot_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> ring

/-- `(c v)_j = v_j - 2 B(α_j, v)` for a white node `j`. -/
theorem eo_cox_coord_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B} (hj : χ.colour j = false)
    (v : B →₀ ℝ) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) j =
      v j - 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) v := by
  rw [F16.Glue.geometricRepresentation_mul_apply, eo_prod_coord cs χ true, eo_prod_coord cs χ false]
  simp [hj]

/-- `(c v)_j = v_j - 2 B(α_j, c_w v)` for a black node `j`. -/
theorem eo_cox_coord_black (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B} (hj : χ.colour j = true)
    (v : B →₀ ℝ) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) j =
      v j - 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, eo_prod_coord cs χ true, eo_prod_coord cs χ false]
  simp [hj]

/-- `c_bb α_j = -α_j` for `j` of colour `bb`. -/
theorem eo_prod_simpleRoot (cs : CoxeterSystem M W) (χ : Bicolouring cs) {bb : Bool} {j : B}
    (hj : χ.colour j = bb) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod bb) (F16.simpleRoot j) = -F16.simpleRoot j := by
  rw [eo_prod_apply, Finset.sum_eq_single j]
  · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro i hi hij
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij ((Finset.mem_filter.1 hi).2.trans hj.symm),
      mul_zero, zero_smul]
  · intro hj'
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hj'

/-- `2 B(α_j, x_y) = y_j` for a white node `j`. -/
theorem eo_two_form_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B} (hj : χ.colour j = false)
    (y : B →₀ ℝ) : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (xv χ y) = y j := by
  have h := DFunLike.congr_fun (eo_xv_sub cs χ y) j
  rw [Finsupp.sub_apply, eo_cox_coord_white cs χ hj] at h
  linarith

/-- `2 B(y, x_{-α_j}) = -y_j` for a black node `j`. -/
theorem eo_two_form_neg_black (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B} (hj : χ.colour j = true)
    (y : B →₀ ℝ) : 2 * F16.CoxeterMatrix.geometricForm M y (xv χ (-F16.simpleRoot j)) = -y j := by
  have hs := eo_serre cs χ (-F16.simpleRoot j) y
  rw [F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true) (χ.prod false) (xv χ y)] at hs
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod true)
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ y)) (F16.simpleRoot j)
  rw [eo_prod_simpleRoot cs χ hj] at hinv
  rw [hinv] at hs
  have hcoord := DFunLike.congr_fun (eo_xv_sub cs χ y) j
  rw [Finsupp.sub_apply, eo_cox_coord_black cs χ hj] at hcoord
  have hc1 := F16.Glue.geometricForm_comm (M := M) y (xv χ (-F16.simpleRoot j))
  have hc2 := F16.Glue.geometricForm_comm (M := M)
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ y)) (F16.simpleRoot j)
  linarith

/-- `2 B(y, x_{α_l}) = -(c y)_l` for a white node `l`. -/
theorem eo_two_form_simple_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) {l : B}
    (hl : χ.colour l = false) (y : B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm M y (xv χ (F16.simpleRoot l)) =
      -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y) l := by
  have hs := eo_serre cs χ (F16.simpleRoot l) y
  have hc1 := F16.Glue.geometricForm_comm (M := M) y (xv χ (F16.simpleRoot l))
  have hc2 := F16.Glue.geometricForm_comm (M := M)
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ y)) (F16.simpleRoot l)
  have hlin : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ y) -
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ y)) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y := by
    rw [← map_sub, eo_xv_sub cs χ y]
  have hcoord := DFunLike.congr_fun hlin l
  rw [Finsupp.sub_apply, eo_cox_coord_white cs χ hl
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ y))] at hcoord
  linarith

/-- `x_{c^m b} = c^m x_b`. -/
theorem eo_xv_pow (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (b : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) b) =
      F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (xv χ b) := by
  symm
  apply eo_xv_eq cs χ
  rw [← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false)
      ((χ.prod true * χ.prod false) ^ m) (xv χ b), ← pow_succ', pow_succ,
    F16.Glue.geometricRepresentation_mul_apply cs ((χ.prod true * χ.prod false) ^ m)
      (χ.prod true * χ.prod false) (xv χ b), ← map_sub, eo_xv_sub cs χ b]

/-- `c^m` preserves `B(a, x_b)`. -/
theorem eo_form_xv_pow (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (a b : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) a)
        (xv χ (F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) b)) =
      F16.CoxeterMatrix.geometricForm M a (xv χ b) := by
  rw [eo_xv_pow cs χ m b, F16.Glue.geometricForm_geometricRepresentation]

theorem eo_Rphi_cox (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (h1 : ¬ ∃ i, χ.colour i = false ∧ a = F16.simpleRoot i)
    (h2 : ¬ ∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i) :
    F16.Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  rw [F16.Rphi, ite_eq_right h1, ite_eq_right h2]

theorem eo_Rphi_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) {l : B} (hl : χ.colour l = false) :
    F16.Rphi χ (F16.simpleRoot l) = -F16.simpleRoot l := by
  rw [F16.Rphi, ite_eq_left ⟨l, hl, rfl⟩]

/-- Before any white simple root or black negative simple root, `R^m = c^m`. -/
theorem eo_iter_cox (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B →₀ ℝ) (n : ℕ)
    (hreg : ∀ m < n, (¬ ∃ i, χ.colour i = false ∧ (F16.Rphi χ)^[m] b = F16.simpleRoot i) ∧
      (¬ ∃ i, χ.colour i = true ∧ (F16.Rphi χ)^[m] b = -F16.simpleRoot i)) :
    ∀ m ≤ n, (F16.Rphi χ)^[m] b =
      F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) b := by
  intro m hm
  induction m with
  | zero => rw [Function.iterate_zero_apply, pow_zero, F16.Glue.geometricRepresentation_one_apply]
  | succ m ih =>
    have h := hreg m (by omega)
    rw [ih (by omega)] at h
    rw [Function.iterate_succ_apply', ih (by omega), eo_Rphi_cox cs χ h.1 h.2, pow_succ',
      F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false)
        ((χ.prod true * χ.prod false) ^ m) b]

theorem eo_peel (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (hcard : 1 < f.card)
    (hcomp : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → F16.Compat χ a b)
    (hC1 : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → ∀ (k : ℕ) (i : B), (F16.Rphi χ)^[k] a = -F16.simpleRoot i →
      ((F16.Rphi χ)^[k] b) i = 0) :
    ∃ p ∈ f, (∀ b ∈ f, b ≠ p → F16.CoxeterMatrix.geometricForm M b (xv χ p) = 0) ∨
      (∀ b ∈ f, b ≠ p → F16.CoxeterMatrix.geometricForm M p (xv χ b) = 0) := by
  classical
  obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.1 hcard
  obtain ⟨k0, i0, hk0, -⟩ := hcomp a0 ha0 b0 hb0 hab0
  have hex : ∃ k, ∃ a ∈ f, ∃ i, (F16.Rphi χ)^[k] a = -F16.simpleRoot i := ⟨k0, a0, ha0, i0, hk0⟩
  obtain ⟨a, ha, i, hai⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ∀ b ∈ f, ∀ i', (F16.Rphi χ)^[m] b ≠ -F16.simpleRoot i' :=
    fun m hm b hb i' h => Nat.find_min hex hm ⟨b, hb, i', h⟩
  have hwh : ∀ m, m + 1 < Nat.find hex → ∀ b ∈ f,
      ¬ ∃ l, χ.colour l = false ∧ (F16.Rphi χ)^[m] b = F16.simpleRoot l := by
    rintro m hm b hb ⟨l, hl, hbl⟩
    apply hmin (m + 1) hm b hb l
    rw [Function.iterate_succ_apply', hbl, eo_Rphi_white cs χ hl]
  generalize hk : Nat.find hex = k at hai hmin hwh
  by_cases hw : ∃ m, m + 1 = k ∧ ∃ p ∈ f, ∃ l, χ.colour l = false ∧ (F16.Rphi χ)^[m] p = F16.simpleRoot l
  · -- a white simple root at time `k - 1` is a sink
    obtain ⟨m, hmk, p, hp, l, hl, hpl⟩ := hw
    have hcox : ∀ b ∈ f, (F16.Rphi χ)^[m] b =
        F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) b := fun b hb =>
      eo_iter_cox cs χ b m (fun m' hm' => ⟨hwh m' (by omega) b hb,
        fun ⟨i', _, h⟩ => hmin m' (by omega) b hb i' h⟩) m le_rfl
    refine ⟨p, hp, Or.inl (fun b hb hbp => ?_)⟩
    have hRp : (F16.Rphi χ)^[k] p = -F16.simpleRoot l := by
      rw [← hmk, Function.iterate_succ_apply', hpl, eo_Rphi_white cs χ hl]
    have hz := hC1 p hp b hb (Ne.symm hbp) k l hRp
    have hcl : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        ((F16.Rphi χ)^[m] b)) l = 0 := by
      by_cases hbw : ∃ l', χ.colour l' = false ∧ (F16.Rphi χ)^[m] b = F16.simpleRoot l'
      · obtain ⟨l', hl', hbl'⟩ := hbw
        have hll' : l' ≠ l := by
          rintro rfl
          apply hbp
          apply F16.Glue.geometricRepresentation_apply_injective cs ((χ.prod true * χ.prod false) ^ m)
          rw [← hcox b hb, ← hcox p hp, hbl', hpl]
        rw [hbl', eo_cox_coord_white cs χ hl, eo_simpleRoot_apply, ite_eq_right hll',
          F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hll') (hl.trans hl'.symm)]
        ring
      · have hbn : ¬ ∃ i', χ.colour i' = true ∧ (F16.Rphi χ)^[m] b = -F16.simpleRoot i' :=
          fun ⟨i', _, h⟩ => hmin m (by omega) b hb i' h
        have hRb : (F16.Rphi χ)^[k] b = F16.Rphi χ ((F16.Rphi χ)^[m] b) := by
          rw [← hmk, Function.iterate_succ_apply']
        rw [← eo_Rphi_cox cs χ hbw hbn, ← hRb]
        exact hz
    have h4 := eo_two_form_simple_white cs χ hl ((F16.Rphi χ)^[m] b)
    rw [hcl, ← hpl, hcox b hb, hcox p hp, eo_form_xv_pow] at h4
    linarith
  · -- otherwise `R^k = c^k` on the face; the root at `-α_i` is a sink (`i` black) or a source (`i` white)
    have hcox : ∀ b ∈ f, (F16.Rphi χ)^[k] b =
        F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) b := by
      intro b hb
      refine eo_iter_cox cs χ b k (fun m' hm' => ⟨?_, fun ⟨i', _, h⟩ => hmin m' hm' b hb i' h⟩) k le_rfl
      rintro ⟨l, hl, hbl⟩
      rcases Nat.lt_or_ge (m' + 1) k with h1 | h1
      · exact hwh m' h1 b hb ⟨l, hl, hbl⟩
      · exact hw ⟨m', by omega, b, hb, l, hl, hbl⟩
    cases hcol : χ.colour i
    · -- `i` white: `a` is a source
      refine ⟨a, ha, Or.inr (fun b hb hba => ?_)⟩
      have hz := hC1 a ha b hb (Ne.symm hba) k i hai
      have h2 := eo_two_form_white cs χ hcol ((F16.Rphi χ)^[k] b)
      have h5 := eo_form_xv_pow cs χ k a b
      rw [← hcox a ha, ← hcox b hb, hai, map_neg, LinearMap.neg_apply] at h5
      rw [hz] at h2
      linarith
    · -- `i` black: `a` is a sink
      refine ⟨a, ha, Or.inl (fun b hb hba => ?_)⟩
      have hz := hC1 a ha b hb (Ne.symm hba) k i hai
      have h3 := eo_two_form_neg_black cs χ hcol ((F16.Rphi χ)^[k] b)
      rw [hz, ← hai, hcox b hb, hcox a ha, eo_form_xv_pow] at h3
      linarith

/-- A list of at most one root is an E-order. -/
theorem eo_small (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (hcard : f.card ≤ 1) :
    ∃ L : List (B →₀ ℝ), (∀ a, a ∈ L ↔ a ∈ f) ∧
      L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0) := by
  refine ⟨f.toList, fun a => Finset.mem_toList, ?_⟩
  have key : ∀ l : List (B →₀ ℝ), l.length ≤ 1 →
      l.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0) := by
    intro l hl
    match l, hl with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
    | _ :: _ :: _, h2 => simp at h2
  exact key _ (by rw [Finset.length_toList]; exact hcard)

/-- peel a sink (append it) or a source (prepend it) and recurse (`eo_peel`). -/
theorem eo_exists (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (n : ℕ) (f : Finset (B →₀ ℝ)), f.card ≤ n →
      (∀ a ∈ f, ∀ b ∈ f, a ≠ b → F16.Compat χ a b) →
      (∀ a ∈ f, ∀ b ∈ f, a ≠ b → ∀ (k : ℕ) (i : B), (F16.Rphi χ)^[k] a = -F16.simpleRoot i →
        ((F16.Rphi χ)^[k] b) i = 0) →
      ∃ L : List (B →₀ ℝ), (∀ a, a ∈ L ↔ a ∈ f) ∧
        L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0) := by
  intro n
  induction n with
  | zero =>
    intro f hf _ _
    exact eo_small cs χ f (by omega)
  | succ n ih =>
    intro f hf hcomp hC1
    by_cases hcard : f.card ≤ 1
    · exact eo_small cs χ f hcard
    · obtain ⟨p, hp, hpeel⟩ := eo_peel cs χ f (by omega) hcomp hC1
      have hf' : (f.erase p).card ≤ n := by
        rw [Finset.card_erase_of_mem hp]
        omega
      obtain ⟨L, hL, hP⟩ := ih (f.erase p) hf'
        (fun a ha b hb hab => hcomp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
        (fun a ha b hb hab => hC1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
      have hmem : ∀ a, a ∈ f ↔ a = p ∨ a ∈ L := by
        intro a
        rw [hL, Finset.mem_erase]
        constructor
        · intro h
          by_cases hap : a = p
          · exact Or.inl hap
          · exact Or.inr ⟨hap, h⟩
        · rintro (rfl | ⟨-, h⟩)
          · exact hp
          · exact h
      rcases hpeel with hsink | hsource
      · refine ⟨L ++ [p], fun a => ?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton, hmem a]
          exact or_comm
        · rw [List.pairwise_append]
          refine ⟨hP, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          subst hb
          have ha' := (hL a).1 ha
          exact hsink a (Finset.mem_of_mem_erase ha') (Finset.ne_of_mem_erase ha')
      · refine ⟨p :: L, fun a => ?_, ?_⟩
        · rw [List.mem_cons, hmem a]
        · rw [List.pairwise_cons]
          refine ⟨fun b hb => ?_, hP⟩
          have hb' := (hL b).1 hb
          exact hsource b (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb')

end EOrder

open Classical in
/-- a vector fixed by the
pointwise fixer of the points lies in their span. -/
theorem face_points_flat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : Finset (CPFVtx B))
    (ht : t ∈ cpf cs χ) (v : B →₀ ℝ)
    (hv : ∀ w : W, (∀ x ∈ t.image CPFVtx.pt, F16.CoxeterSystem.geometricRepresentation cs w x = x) →
      F16.CoxeterSystem.geometricRepresentation cs w v = v) :
    v ∈ Submodule.span ℝ (↑(t.image CPFVtx.pt) : Set (B →₀ ℝ)) := by
  obtain ⟨f, hf, u, h⟩ := (F16.CpfApi.mem_cpf_iff cs χ t).1 ht
  have hX : t.image CPFVtx.pt =
      f.image (fun a => F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)) := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (h w).1 hw
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (h _).2 ⟨a, ha, rfl⟩, rfl⟩
  have hroot : ∀ a ∈ f, a ∈ F16.roots cs := by
    intro a ha
    have hpos := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1 ha
    rcases (F16.CpfApi.mem_aPos cs a).1 hpos with hp | ⟨i, rfl⟩
    · exact (show a ∈ F16.roots cs ∧ F16.IsNonneg a from hp).1
    · exact show ∃ (w : W) (j : B), F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot j) =
          -F16.simpleRoot i from ⟨cs.simple i, i, F16.Glue.geometricRepresentation_simple_simpleRoot cs i⟩

  have hcomp : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → F16.Compat χ a b := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).2
  have hC1 : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → ∀ (k : ℕ) (i : B), (F16.Rphi χ)^[k] a = -F16.simpleRoot i →
      ((F16.Rphi χ)^[k] b) i = 0 := by
    by_cases hcard : f.card ≤ 1
    · -- the empty face and the vertices: no pair
      intro a ha b hb hab
      exact absurd (Finset.card_le_one.1 hcard a ha b hb) hab
    ·

      intro a ha b hb hab k i hk
      have hsub := (F16.CpfApi.mem_gammaC_iff χ f).1 hf
      have hfk := (F16.CpfApi.mem_gammaC_iff χ _).1 (IndepAux.gammaC_image_iter cs χ k hf)
      have hne : (F16.Rphi χ)^[k] a ≠ (F16.Rphi χ)^[k] b := fun h =>
        hab (IndepAux.Rphi_iter_injOn cs χ k (hsub.1 ha) (hsub.1 hb) h)
      have hcab := hfk.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hne
      rw [hk] at hcab hne
      exact compat_c10 cs χ i _ (IndepAux.Rphi_iter_mem_aPos cs χ k (hsub.1 hb)) (Ne.symm hne) hcab
  obtain ⟨L, hLf, hP⟩ := eo_exists cs χ f.card f le_rfl hcomp hC1
  rw [hX] at hv ⊢
  exact eo_flat cs χ f u L hLf hroot hP v hv

open Classical in

theorem fixSub_stabF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : Finset (CPFVtx B))
    (ht : t ∈ cpf cs χ) :
    fixSub cs (stabF cs t) = Submodule.span ℝ (↑(t.image CPFVtx.pt) : Set (B →₀ ℝ)) := by
  apply le_antisymm
  · intro v hv
    exact face_points_flat cs χ t ht v (fun w hw => hv w ((mem_stabF_iff_pts cs χ t ht w).2 hw))
  · rw [Submodule.span_le]
    intro x hx w hw
    exact (mem_stabF_iff_pts cs χ t ht w).1 hw x hx

end Reduction

/-- for a finite
irreducible `W` and every face `t` of `CPF(W)`, `Stab_W(t) = z W_K z⁻¹` with `|K| + |t| = |B|`. -/
theorem stab_face_rank {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (t : Finset (CPFVtx B))
    (ht : t ∈ cpf cs χ) :
    ∃ (z : W) (K : Finset B), stabF cs t = (F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom ∧
      K.card + t.card = Fintype.card B := by
  classical
  obtain ⟨z, K, hK⟩ := StabApi.stab_face cs χ t ht
  refine ⟨z, K, hK, ?_⟩
  have h1 := finrank_fixSub_conj_parabolic cs z K
  rw [← hK, fixSub_stabF cs χ t ht, face_points_rank cs χ t ht] at h1
  have h2 : K.card ≤ Fintype.card B := Finset.card_le_univ K
  omega

end RankApi

end F61
