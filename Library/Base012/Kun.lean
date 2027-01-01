/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Basic
public import Library.Base012.Glue
public import Library.Base002.JoinChain
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12.Kun

open F1 F12

attribute [local instance high] Finset.decidableDforallFinset

set_option linter.unusedSectionVars false

section Faces

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem card_jf (s : Finset V) (t : Finset V') : (joinFace s t).card = s.card + t.card :=
  F2.JoinChain.card_joinFace s t

theorem jf_eq_iff {s s₁ : Finset V} {t t₁ : Finset V'} :
    joinFace s t = joinFace s₁ t₁ ↔ s = s₁ ∧ t = t₁ :=
  ⟨fun h => F2.JoinChain.joinFace_inj h, fun h => by rw [h.1, h.2]⟩

theorem jf_joinL_joinR (u : Finset (V ⊕ₗ V')) : joinFace (F2.joinL u) (F2.joinR u) = u :=
  F2.JoinChain.joinFace_joinL_joinR u

theorem joinL_jf (s : Finset V) (t : Finset V') : F2.joinL (joinFace s t) = s :=
  F2.JoinChain.joinL_joinFace s t

theorem joinR_jf (s : Finset V) (t : Finset V') : F2.joinR (joinFace s t) = t :=
  F2.JoinChain.joinR_joinFace s t

theorem mem_join' (K : Finset (Finset V)) (L : Finset (Finset V')) (u : Finset (V ⊕ₗ V')) :
    u ∈ join K L ↔ F2.joinL u ∈ K ∧ F2.joinR u ∈ L :=
  F2.JoinChain.mem_join K L u

theorem card_joinL_add' (u : Finset (V ⊕ₗ V')) : (F2.joinL u).card + (F2.joinR u).card = u.card :=
  F2.JoinChain.card_joinL_add u

theorem sum_jf (s : Finset V) (t : Finset V') (f : V ⊕ₗ V' → ℤ) :
    ∑ x ∈ joinFace s t, f x = ∑ v ∈ s, f (toLex (Sum.inl v)) + ∑ w ∈ t, f (toLex (Sum.inr w)) :=
  F2.JoinChain.sum_joinFace s t f

theorem erase_inl [DecidableEq (V ⊕ₗ V')] (s : Finset V) (t : Finset V') (a : V) :
    (joinFace s t).erase (toLex (Sum.inl a)) = joinFace (s.erase a) t := by
  apply F2.JoinChain.joinFace_ext
  · intro v
    rw [Finset.mem_erase]
    have h1 := F2.JoinChain.inl_mem_joinFace s t v
    have h2 := F2.JoinChain.inl_mem_joinFace (s.erase a) t v
    simp only [F2.joinFace] at h1 h2
    simp only [joinFace]
    rw [h1, h2, Finset.mem_erase]
    simp
  · intro w
    rw [Finset.mem_erase]
    have h1 := F2.JoinChain.inr_mem_joinFace s t w
    have h2 := F2.JoinChain.inr_mem_joinFace (s.erase a) t w
    simp only [F2.joinFace] at h1 h2
    simp only [joinFace]
    rw [h1, h2]
    simp

theorem erase_inr [DecidableEq (V ⊕ₗ V')] (s : Finset V) (t : Finset V') (b : V') :
    (joinFace s t).erase (toLex (Sum.inr b)) = joinFace s (t.erase b) := by
  apply F2.JoinChain.joinFace_ext
  · intro v
    rw [Finset.mem_erase]
    have h1 := F2.JoinChain.inl_mem_joinFace s t v
    have h2 := F2.JoinChain.inl_mem_joinFace s (t.erase b) v
    simp only [F2.joinFace] at h1 h2
    simp only [joinFace]
    rw [h1, h2]
    simp
  · intro w
    rw [Finset.mem_erase]
    have h1 := F2.JoinChain.inr_mem_joinFace s t w
    have h2 := F2.JoinChain.inr_mem_joinFace s (t.erase b) w
    simp only [F2.joinFace] at h1 h2
    simp only [joinFace]
    rw [h1, h2, Finset.mem_erase]
    simp

/-- the coefficient of `[u']` in `∂[u]`. -/
def bdc {W : Type} [LinearOrder W] (u u' : Finset W) : ℤ :=
  ∑ v ∈ u, if u.erase v = u' then sign u v else 0

theorem bdc_jf (s s' : Finset V) (t t' : Finset V') :
    bdc (joinFace s t) (joinFace s' t') =
      (if t = t' then bdc s s' else 0) + (if s = s' then (-1 : ℤ) ^ s.card * bdc t t' else 0) := by
  unfold bdc
  rw [sum_jf]
  congr 1
  · simp_rw [erase_inl, jf_eq_iff]
    have hs : ∀ v, sign (joinFace s t) (toLex (Sum.inl v)) = sign s v :=
      fun v => F2.JoinChain.sign_joinFace_inl s t v
    simp_rw [hs]
    by_cases ht : t = t'
    · simp [ht]
    · simp [ht]
  · simp_rw [erase_inr, jf_eq_iff]
    have hs : ∀ w, sign (joinFace s t) (toLex (Sum.inr w)) = (-1 : ℤ) ^ s.card * sign t w :=
      fun w => F2.JoinChain.sign_joinFace_inr s t w
    simp_rw [hs]
    by_cases hs' : s = s'
    · simp [hs', Finset.mul_sum]
    · simp [hs']

omit [LinearOrder V] in
theorem card_le_dim {K : Finset (Finset V)} {s : Finset V} (hs : s ∈ K) :
    (s.card : ℤ) ≤ dim K + 1 := by
  have := Finset.le_sup (f := Finset.card) hs
  unfold dim
  omega

omit [LinearOrder V] in
theorem faces_succ_empty {K : Finset (Finset V)} {p : ℤ} (hp : dim K = p) :
    faces K (p + 1) = ∅ := by
  apply Finset.filter_eq_empty_iff.2
  intro s hs h
  have := card_le_dim hs
  omega

variable {K : Finset (Finset V)} {L : Finset (Finset V')} {p q : ℤ}

theorem jf_mem_faces {a b m : ℤ} {s t} (hs : s ∈ faces K a) (ht : t ∈ faces L b) (hm : a + b + 1 = m) :
    joinFace s t ∈ faces (join K L) m := by
  simp only [faces, Finset.mem_filter] at hs ht ⊢
  refine ⟨(mem_join' K L _).2 ?_, ?_⟩
  · rw [joinL_jf, joinR_jf]; exact ⟨hs.1, ht.1⟩
  · rw [card_jf]; push_cast; omega

theorem joinL_mem_faces (hp : dim K = p) (hq : dim L = q) {u} (hu : u ∈ faces (join K L) (p + q + 1)) :
    F2.joinL u ∈ faces K p := by
  simp only [faces, Finset.mem_filter] at hu ⊢
  have h := (mem_join' K L u).1 hu.1
  have h1 := card_le_dim h.1
  have h2 := card_le_dim h.2
  have h3 := card_joinL_add' u
  refine ⟨h.1, ?_⟩
  omega

theorem joinR_mem_faces (hp : dim K = p) (hq : dim L = q) {u} (hu : u ∈ faces (join K L) (p + q + 1)) :
    F2.joinR u ∈ faces L q := by
  simp only [faces, Finset.mem_filter] at hu ⊢
  have h := (mem_join' K L u).1 hu.1
  have h1 := card_le_dim h.1
  have h2 := card_le_dim h.2
  have h3 := card_joinL_add' u
  refine ⟨h.2, ?_⟩
  omega

theorem faces_join_succ_empty (hp : dim K = p) (hq : dim L = q) :
    faces (join K L) (p + q + 1 + 1) = ∅ := by
  apply Finset.filter_eq_empty_iff.2
  intro u hu h
  have h' := (mem_join' K L u).1 hu
  have h1 := card_le_dim h'.1
  have h2 := card_le_dim h'.2
  have h3 := card_joinL_add' u
  omega

theorem faces_sub_cases (hp : dim K = p) (hq : dim L = q) (u : faces (join K L) (p + q + 1 - 1)) :
    (∃ s' : faces K (p - 1), ∃ t : faces L q, (u : Finset (V ⊕ₗ V')) = joinFace s' t) ∨
      (∃ s : faces K p, ∃ t' : faces L (q - 1), (u : Finset (V ⊕ₗ V')) = joinFace s t') := by
  obtain ⟨u, hu⟩ := u
  have hu' := hu
  simp only [faces, Finset.mem_filter] at hu'
  have h := (mem_join' K L u).1 hu'.1
  have h1 := card_le_dim h.1
  have h2 := card_le_dim h.2
  have h3 := card_joinL_add' u
  by_cases hc : ((F2.joinL u).card : ℤ) = p + 1
  · right
    refine ⟨⟨F2.joinL u, Finset.mem_filter.2 ⟨h.1, by omega⟩⟩,
      ⟨F2.joinR u, Finset.mem_filter.2 ⟨h.2, by omega⟩⟩, (jf_joinL_joinR u).symm⟩
  · left
    refine ⟨⟨F2.joinL u, Finset.mem_filter.2 ⟨h.1, by omega⟩⟩,
      ⟨F2.joinR u, Finset.mem_filter.2 ⟨h.2, by omega⟩⟩, (jf_joinL_joinR u).symm⟩

/-- the top faces of the join are the pairs of top faces. -/
def topEquiv (hp : dim K = p) (hq : dim L = q) :
    faces K p × faces L q ≃ faces (join K L) (p + q + 1) where
  toFun x := ⟨joinFace x.1 x.2, jf_mem_faces x.1.2 x.2.2 rfl⟩
  invFun u := (⟨F2.joinL u, joinL_mem_faces hp hq u.2⟩, ⟨F2.joinR u, joinR_mem_faces hp hq u.2⟩)
  left_inv x := Prod.ext (Subtype.ext (joinL_jf x.1.1 x.2.1)) (Subtype.ext (joinR_jf x.1.1 x.2.1))
  right_inv u := Subtype.ext (jf_joinL_joinR u.1)

end Faces

section Theta

open TensorProduct

variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- `(X → ℤ) ⊗ (Y → ℤ) ≅ (X × Y → ℤ)`. -/
noncomputable def theta : ((X → ℤ) ⊗[ℤ] (Y → ℤ)) ≃ₗ[ℤ] (X × Y → ℤ) :=
  (TensorProduct.congr (Finsupp.linearEquivFunOnFinite ℤ ℤ X).symm
    (Finsupp.linearEquivFunOnFinite ℤ ℤ Y).symm).trans
    ((finsuppTensorFinsupp' ℤ X Y).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (X × Y)))

variable {X Y}

theorem theta_tmul (a : X → ℤ) (b : Y → ℤ) (x : X) (y : Y) :
    theta X Y (a ⊗ₜ b) (x, y) = a x * b y := by
  show (Finsupp.linearEquivFunOnFinite ℤ ℤ (X × Y)) (finsuppTensorFinsupp' ℤ X Y
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ X).symm a ⊗ₜ (Finsupp.linearEquivFunOnFinite ℤ ℤ Y).symm b))
      (x, y) = a x * b y
  rw [Finsupp.linearEquivFunOnFinite_apply, finsuppTensorFinsupp'_apply_apply]
  rfl

theorem theta_rTensor {X' : Type} [Fintype X'] [DecidableEq X'] (A : Matrix X' X ℤ)
    (w : (X → ℤ) ⊗[ℤ] (Y → ℤ)) (x' : X') (y : Y) :
    theta X' Y (A.mulVecLin.rTensor (Y → ℤ) w) (x', y) = ∑ x, A x' x * theta X Y w (x, y) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, theta_tmul]
    simp only [theta_tmul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, ha, hb, mul_add, Finset.sum_add_distrib]

theorem theta_lTensor {Y' : Type} [Fintype Y'] [DecidableEq Y'] (B : Matrix Y' Y ℤ)
    (w : (X → ℤ) ⊗[ℤ] (Y → ℤ)) (x : X) (y' : Y') :
    theta X Y' (B.mulVecLin.lTensor (X → ℤ) w) (x, y') = ∑ y, B y' y * theta X Y w (x, y) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, theta_tmul]
    simp only [theta_tmul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, ha, hb, mul_add, Finset.sum_add_distrib]

end Theta

section Chi

open TensorProduct

variable {V V' : Type} [LinearOrder V] [LinearOrder V']
variable {K : Finset (Finset V)} {L : Finset (Finset V')} {p q : ℤ}

/-- the chain identification `C_p(K) ⊗ C_q(L) ≅ C_{p+q+1}(K * L)`. -/
noncomputable def chi (hp : dim K = p) (hq : dim L = q) :
    (Chains K p ⊗[ℤ] Chains L q) ≃ₗ[ℤ] Chains (join K L) (p + q + 1) :=
  (theta _ _).trans (LinearEquiv.funCongrLeft ℤ ℤ (topEquiv hp hq).symm)

theorem chi_apply (hp : dim K = p) (hq : dim L = q) (w : Chains K p ⊗[ℤ] Chains L q)
    (u : faces (join K L) (p + q + 1)) :
    chi hp hq w u = theta _ _ w ((topEquiv hp hq).symm u) := rfl

theorem chi_topEquiv (hp : dim K = p) (hq : dim L = q) (w : Chains K p ⊗[ℤ] Chains L q)
    (x : faces K p × faces L q) : chi hp hq w (topEquiv hp hq x) = theta _ _ w x := by
  rw [chi_apply, Equiv.symm_apply_apply]

theorem bd_join_A (hp : dim K = p) (hq : dim L = q) (c : Chains (join K L) (p + q + 1))
    (u : faces (join K L) (p + q + 1 - 1)) (s' : faces K (p - 1)) (t₀ : faces L q)
    (hu : (u : Finset (V ⊕ₗ V')) = joinFace (s' : Finset V) (t₀ : Finset V')) :
    bd (join K L) (p + q + 1) (p + q + 1 - 1) c u =
      ∑ s : faces K p, bdMatrix K p (p - 1) s' s * c (topEquiv hp hq (s, t₀)) := by
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [← (topEquiv hp hq).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have h1 := (Finset.mem_filter.1 s.2).2
  have h2 := (Finset.mem_filter.1 s'.2).2
  have hne : (s : Finset V) ≠ (s' : Finset V) := by
    intro h; rw [h] at h1; omega
  rw [Finset.sum_eq_single t₀]
  · congr 1
    show bdc (joinFace (s : Finset V) (t₀ : Finset V')) (u : Finset _) = bdc (s : Finset V) (s' : Finset V)
    rw [hu, bdc_jf, if_pos rfl, if_neg hne, add_zero]
  · intro t _ ht
    have : bdMatrix (join K L) (p + q + 1) (p + q + 1 - 1) u (topEquiv hp hq (s, t)) = 0 := by
      show bdc (joinFace (s : Finset V) (t : Finset V')) (u : Finset _) = 0
      rw [hu, bdc_jf, if_neg (fun h => ht (Subtype.ext h)), if_neg hne, add_zero]
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bd_join_B (hp : dim K = p) (hq : dim L = q) (c : Chains (join K L) (p + q + 1))
    (u : faces (join K L) (p + q + 1 - 1)) (s₀ : faces K p) (t' : faces L (q - 1))
    (hu : (u : Finset (V ⊕ₗ V')) = joinFace (s₀ : Finset V) (t' : Finset V')) :
    bd (join K L) (p + q + 1) (p + q + 1 - 1) c u =
      (-1 : ℤ) ^ (s₀ : Finset V).card *
        ∑ t : faces L q, bdMatrix L q (q - 1) t' t * c (topEquiv hp hq (s₀, t)) := by
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [← (topEquiv hp hq).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single s₀]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have h1 := (Finset.mem_filter.1 t.2).2
    have h2 := (Finset.mem_filter.1 t'.2).2
    have hne : (t : Finset V') ≠ (t' : Finset V') := by
      intro h; rw [h] at h1; omega
    show bdc (joinFace (s₀ : Finset V) (t : Finset V')) (u : Finset _) * _ = _
    rw [hu, bdc_jf, if_neg hne, if_pos rfl, zero_add, mul_assoc]
    rfl
  · intro s _ hs
    refine Finset.sum_eq_zero (fun t _ => ?_)
    have h1 := (Finset.mem_filter.1 t.2).2
    have h2 := (Finset.mem_filter.1 t'.2).2
    have hne : (t : Finset V') ≠ (t' : Finset V') := by
      intro h; rw [h] at h1; omega
    show bdc (joinFace (s : Finset V) (t : Finset V')) (u : Finset _) * _ = 0
    rw [hu, bdc_jf, if_neg hne, if_neg (fun h => hs (Subtype.ext h)), add_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem chi_mem_ker (hp : dim K = p) (hq : dim L = q) (w : Chains K p ⊗[ℤ] Chains L q) :
    chi hp hq w ∈ LinearMap.ker (bd (join K L) (p + q + 1) (p + q + 1 - 1)) ↔
      w ∈ LinearMap.ker ((bd K p (p - 1)).rTensor (Chains L q)) ⊓
        LinearMap.ker ((bd L q (q - 1)).lTensor (Chains K p)) := by
  have hA : ∀ (s' : faces K (p - 1)) (t₀ : faces L q),
      theta _ _ ((bd K p (p - 1)).rTensor (Chains L q) w) (s', t₀) =
        ∑ s, bdMatrix K p (p - 1) s' s * chi hp hq w (topEquiv hp hq (s, t₀)) := by
    intro s' t₀
    simp only [chi_topEquiv]
    exact theta_rTensor _ w s' t₀
  have hB : ∀ (s₀ : faces K p) (t' : faces L (q - 1)),
      theta _ _ ((bd L q (q - 1)).lTensor (Chains K p) w) (s₀, t') =
        ∑ t, bdMatrix L q (q - 1) t' t * chi hp hq w (topEquiv hp hq (s₀, t)) := by
    intro s₀ t'
    simp only [chi_topEquiv]
    exact theta_lTensor _ w s₀ t'
  constructor
  · intro h
    have h' : bd (join K L) (p + q + 1) (p + q + 1 - 1) (chi hp hq w) = 0 := h
    refine ⟨?_, ?_⟩
    · show (bd K p (p - 1)).rTensor (Chains L q) w = 0
      apply (theta _ _).injective
      funext x
      obtain ⟨s', t₀⟩ := x
      rw [hA, map_zero, Pi.zero_apply,
        ← bd_join_A hp hq _ ⟨joinFace (s' : Finset V) (t₀ : Finset V'),
          jf_mem_faces s'.2 t₀.2 (by ring)⟩ s' t₀ rfl, h', Pi.zero_apply]
    · show (bd L q (q - 1)).lTensor (Chains K p) w = 0
      apply (theta _ _).injective
      funext x
      obtain ⟨s₀, t'⟩ := x
      rw [hB, map_zero, Pi.zero_apply]
      have := bd_join_B hp hq (chi hp hq w) ⟨joinFace (s₀ : Finset V) (t' : Finset V'),
          jf_mem_faces s₀.2 t'.2 (by ring)⟩ s₀ t' rfl
      rw [h', Pi.zero_apply] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (by norm_num))
  · rintro ⟨h1, h2⟩
    have h1' : (bd K p (p - 1)).rTensor (Chains L q) w = 0 := h1
    have h2' : (bd L q (q - 1)).lTensor (Chains K p) w = 0 := h2
    show bd (join K L) (p + q + 1) (p + q + 1 - 1) (chi hp hq w) = 0
    funext u
    rcases faces_sub_cases hp hq u with ⟨s', t₀, hu⟩ | ⟨s₀, t', hu⟩
    · rw [bd_join_A hp hq _ u s' t₀ hu, ← hA, h1', map_zero]
      rfl
    · rw [bd_join_B hp hq _ u s₀ t' hu, ← hB, h2', map_zero, Pi.zero_apply, mul_zero]
      rfl

end Chi

section Alg

open TensorProduct LinearMap

variable {R : Type} [CommRing R] {M M' N N' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

theorem map_ker_injective (f : M →ₗ[R] M') (g : N →ₗ[R] N') [Module.Flat R N] [Module.Flat R (ker f)] :
    Function.Injective (TensorProduct.map (ker f).subtype (ker g).subtype) := by
  rw [← LinearMap.rTensor_comp_lTensor]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ (ker f).injective_subtype).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ (ker g).injective_subtype)

theorem ker_inf_ker (f : M →ₗ[R] M') (g : N →ₗ[R] N') [Module.Flat R N] [Module.Flat R N']
    [Module.Flat R (ker f)] :
    ker (f.rTensor N) ⊓ ker (g.lTensor M) =
      range (TensorProduct.map (ker f).subtype (ker g).subtype) := by
  apply le_antisymm
  · rintro x ⟨hx1, hx2⟩
    have hx1' : f.rTensor N x = 0 := hx1
    have hx2' : g.lTensor M x = 0 := hx2
    obtain ⟨x1, rfl⟩ :=
      ((Module.Flat.rTensor_exact N (LinearMap.exact_subtype_ker_map f)) x).1 hx1'
    have h3 : (g.lTensor (ker f)) x1 = 0 := by
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := N') _
        (ker f).injective_subtype
      rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
      exact hx2'
    obtain ⟨x2, rfl⟩ :=
      ((Module.Flat.lTensor_exact (ker f) (LinearMap.exact_subtype_ker_map g)) x1).1 h3
    refine ⟨x2, ?_⟩
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  · rintro x ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · show f.rTensor N _ = 0
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [LinearMap.mem_ker.1 a.2]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    · show g.lTensor M _ = 0
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [LinearMap.mem_ker.1 b.2]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

end Alg

section Iso

open TensorProduct LinearMap

/-- in the top degree (no faces above) homology is the cycle module. -/
noncomputable def topq {W : Type} [LinearOrder W] (Δ : Finset (Finset W)) (m : ℤ)
    (h : faces Δ (m + 1) = ∅) : homology Δ m ≃ₗ[ℤ] LinearMap.ker (bd Δ m (m - 1)) :=
  Submodule.quotEquivOfEqBot _ (by
    have hr : LinearMap.range (bd Δ (m + 1) m) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      refine LinearMap.ext fun x => ?_
      have hx : x = 0 := funext fun u => by
        obtain ⟨u, hu⟩ := u
        rw [h] at hu
        simp at hu
      rw [hx, map_zero]
      rfl
    rw [hr, Submodule.comap_bot, Submodule.ker_subtype])

theorem topq_symm_apply {W : Type} [LinearOrder W] (Δ : Finset (Finset W)) (m : ℤ)
    (h : faces Δ (m + 1) = ∅) (y : LinearMap.ker (bd Δ m (m - 1))) :
    (topq Δ m h).symm y = Submodule.Quotient.mk y := rfl

theorem incl_topq {W : Type} [LinearOrder W] {A B : Finset (Finset W)} {m : ℤ} (hA : IsComplex A)
    (hAB : A ⊆ B) (hA' : faces A (m + 1) = ∅) (hB' : faces B (m + 1) = ∅)
    (y : LinearMap.ker (bd A m (m - 1))) :
    ((topq B m hB' (inclHom A B m ((topq A m hA').symm y))) : Chains B m) = extZero A B m y := by
  unfold inclHom
  rw [dif_pos ⟨hA, hAB⟩]
  rfl

variable {V V' : Type} [LinearOrder V] [LinearOrder V']
variable {K : Finset (Finset V)} {L : Finset (Finset V')} {p q : ℤ}

/-- `Z_p(K) ⊗ Z_q(L) → C_{p+q+1}(K * L)`. -/
noncomputable def zeta (hp : dim K = p) (hq : dim L = q) :
    (LinearMap.ker (bd K p (p - 1)) ⊗[ℤ] LinearMap.ker (bd L q (q - 1))) →ₗ[ℤ]
      Chains (join K L) (p + q + 1) :=
  (chi hp hq).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.ker (bd K p (p - 1))).subtype (LinearMap.ker (bd L q (q - 1))).subtype

theorem zeta_injective (hp : dim K = p) (hq : dim L = q) : Function.Injective (zeta hp hq) :=
  (chi hp hq).injective.comp (map_ker_injective _ _)

theorem range_zeta (hp : dim K = p) (hq : dim L = q) :
    LinearMap.range (zeta hp hq) = LinearMap.ker (bd (join K L) (p + q + 1) (p + q + 1 - 1)) := by
  ext c
  constructor
  · rintro ⟨w, rfl⟩
    exact (chi_mem_ker hp hq _).2 (by rw [ker_inf_ker]; exact ⟨w, rfl⟩)
  · intro hc
    have h : (chi hp hq).symm c ∈ LinearMap.ker ((bd K p (p - 1)).rTensor (Chains L q)) ⊓
        LinearMap.ker ((bd L q (q - 1)).lTensor (Chains K p)) := by
      rw [← chi_mem_ker hp hq, LinearEquiv.apply_symm_apply]
      exact hc
    rw [ker_inf_ker] at h
    obtain ⟨w, hw⟩ := h
    refine ⟨w, ?_⟩
    show chi hp hq (TensorProduct.map _ _ w) = c
    rw [hw, LinearEquiv.apply_symm_apply]

/-- `Z_p(K) ⊗ Z_q(L) ≅ Z_{p+q+1}(K * L)`. -/
noncomputable def tau (hp : dim K = p) (hq : dim L = q) :
    (LinearMap.ker (bd K p (p - 1)) ⊗[ℤ] LinearMap.ker (bd L q (q - 1))) ≃ₗ[ℤ]
      LinearMap.ker (bd (join K L) (p + q + 1) (p + q + 1 - 1)) :=
  (LinearEquiv.ofInjective (zeta hp hq) (zeta_injective hp hq)).trans
    (LinearEquiv.ofEq _ _ (range_zeta hp hq))

theorem tau_coe (hp : dim K = p) (hq : dim L = q)
    (w : LinearMap.ker (bd K p (p - 1)) ⊗[ℤ] LinearMap.ker (bd L q (q - 1))) :
    (tau hp hq w : Chains (join K L) (p + q + 1)) = zeta hp hq w := rfl

/-- the top-degree Kunneth isomorphism `H_{p+q+1}(K * L) ≅ H_p(K) ⊗ H_q(L)`. -/
noncomputable def kunIso (hp : dim K = p) (hq : dim L = q) :
    homology (join K L) (p + q + 1) ≃ₗ[ℤ] TensorProduct ℤ (homology K p) (homology L q) :=
  (topq _ _ (faces_join_succ_empty hp hq)).trans ((tau hp hq).symm.trans
    (TensorProduct.congr (topq K p (faces_succ_empty hp)).symm (topq L q (faces_succ_empty hq)).symm))

theorem kunIso_apply (hp : dim K = p) (hq : dim L = q) (x : homology (join K L) (p + q + 1)) :
    kunIso hp hq x = TensorProduct.congr (topq K p (faces_succ_empty hp)).symm
      (topq L q (faces_succ_empty hq)).symm
        ((tau hp hq).symm (topq _ _ (faces_join_succ_empty hp hq) x)) := rfl

theorem join_mono {K' : Finset (Finset V)} {L' : Finset (Finset V')} (hK : K' ⊆ K) (hL : L' ⊆ L) :
    join K' L' ⊆ join K L := by
  intro u hu
  rw [mem_join'] at hu ⊢
  exact ⟨hK hu.1, hL hu.2⟩

theorem chi_extZero {K' : Finset (Finset V)} {L' : Finset (Finset V')} (hp : dim K = p)
    (hq : dim L = q) (hp' : dim K' = p) (hq' : dim L' = q) (a : Chains K' p) (b : Chains L' q) :
    chi hp hq (extZero K' K p a ⊗ₜ extZero L' L q b) =
      extZero (join K' L') (join K L) (p + q + 1) (chi hp' hq' (a ⊗ₜ b)) := by
  funext u
  obtain ⟨u, hu⟩ := u
  simp only [chi_apply, topEquiv, Equiv.coe_fn_symm_mk, theta_tmul, extZero, LinearMap.coe_mk,
    AddHom.coe_mk]
  by_cases hl : F2.joinL u ∈ faces K' p
  · by_cases hr : F2.joinR u ∈ faces L' q
    · have hu' : u ∈ faces (join K' L') (p + q + 1) := by
        rw [← jf_joinL_joinR u]; exact jf_mem_faces hl hr rfl
      simp [hl, hr, hu']
    · have hu' : u ∉ faces (join K' L') (p + q + 1) := fun h => hr (joinR_mem_faces hp' hq' h)
      simp [hr, hu']
  · have hu' : u ∉ faces (join K' L') (p + q + 1) := fun h => hl (joinL_mem_faces hp' hq' h)
    simp [hl, hu']

theorem kun_natural (hp : dim K = p) (hq : dim L = q) (K' : Finset (Finset V))
    (L' : Finset (Finset V')) (hK' : IsComplex K') (hL' : IsComplex L') (hKK : K' ⊆ K) (hLL : L' ⊆ L)
    (hp' : dim K' = p) (hq' : dim L' = q) (x : homology (join K' L') (p + q + 1)) :
    kunIso hp hq (inclHom (join K' L') (join K L) (p + q + 1) x) =
      TensorProduct.map (inclHom K' K p) (inclHom L' L q) (kunIso hp' hq' x) := by
  have hJ : IsComplex (join K' L') := F2.JoinChain.isComplex_join K' L' hK' hL'
  have hJJ : join K' L' ⊆ join K L := join_mono hKK hLL
  obtain ⟨w, rfl⟩ : ∃ w, (topq _ _ (faces_join_succ_empty hp' hq')).symm (tau hp' hq' w) = x :=
    ⟨(tau hp' hq').symm (topq _ _ (faces_join_succ_empty hp' hq') x), by simp⟩
  have he' : kunIso hp' hq' ((topq _ _ (faces_join_succ_empty hp' hq')).symm (tau hp' hq' w)) =
      TensorProduct.congr (topq K' p (faces_succ_empty hp')).symm
        (topq L' q (faces_succ_empty hq')).symm w := by
    rw [kunIso_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  rw [he']
  clear he'
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul z z' =>
    rw [TensorProduct.congr_tmul, TensorProduct.map_tmul]
    let ez := topq K p (faces_succ_empty hp) (inclHom K' K p ((topq K' p (faces_succ_empty hp')).symm z))
    let ez' := topq L q (faces_succ_empty hq)
      (inclHom L' L q ((topq L' q (faces_succ_empty hq')).symm z'))
    have hz : inclHom K' K p ((topq K' p (faces_succ_empty hp')).symm z) =
        (topq K p (faces_succ_empty hp)).symm ez := (LinearEquiv.symm_apply_apply _ _).symm
    have hz' : inclHom L' L q ((topq L' q (faces_succ_empty hq')).symm z') =
        (topq L q (faces_succ_empty hq)).symm ez' := (LinearEquiv.symm_apply_apply _ _).symm
    have key : topq _ _ (faces_join_succ_empty hp hq) (inclHom (join K' L') (join K L) (p + q + 1)
        ((topq _ _ (faces_join_succ_empty hp' hq')).symm (tau hp' hq' (z ⊗ₜ z')))) =
        tau hp hq (ez ⊗ₜ ez') := by
      apply Subtype.ext
      rw [incl_topq hJ hJJ, tau_coe, tau_coe]
      show extZero (join K' L') (join K L) (p + q + 1) (chi hp' hq' ((z : Chains K' p) ⊗ₜ (z' : Chains L' q))) =
        chi hp hq ((ez : Chains K p) ⊗ₜ (ez' : Chains L q))
      rw [show (ez : Chains K p) = extZero K' K p z from incl_topq hK' hKK _ _ z,
        show (ez' : Chains L q) = extZero L' L q z' from incl_topq hL' hLL _ _ z',
        chi_extZero hp hq hp' hq']
    rw [kunIso_apply, key, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, hz, hz']

end Iso

section KUN

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

/-- H~_{p+q+1}(K * L; ℤ) ≃ H~_p(K; ℤ) ⊗_ℤ H~_q(L; ℤ)` that is natural for inclusions: for all
subcomplexes `K' ⊆ K`, `L' ⊆ L` of the same dimensions `p`, `q` there is such an isomorphism `e'` for
`(K', L')` with `e ∘ (K' * L' ⊆ K * L)_* = ((K' ⊆ K)_* ⊗ (L' ⊆ L)_*) ∘ e'`. -/
theorem join_top_homology (K : Finset (Finset V)) (L : Finset (Finset V')) (p q : ℤ)
    (hK : IsComplex K) (hL : IsComplex L) (hp : dim K = p) (hq : dim L = q) :
    ∃ e : homology (join K L) (p + q + 1) ≃ₗ[ℤ] TensorProduct ℤ (homology K p) (homology L q),
      ∀ (K' : Finset (Finset V)) (L' : Finset (Finset V')), IsComplex K' → IsComplex L' →
        K' ⊆ K → L' ⊆ L → dim K' = p → dim L' = q →
        ∃ e' : homology (join K' L') (p + q + 1) ≃ₗ[ℤ]
            TensorProduct ℤ (homology K' p) (homology L' q),
          ∀ x : homology (join K' L') (p + q + 1),
            e (inclHom (join K' L') (join K L) (p + q + 1) x) =
              TensorProduct.map (inclHom K' K p) (inclHom L' L q) (e' x) := by
  exact ⟨kunIso hp hq, fun K' L' hK' hL' hKK hLL hp' hq' =>
    ⟨kunIso hp' hq', kun_natural hp hq K' L' hK' hL' hKK hLL hp' hq'⟩⟩

end KUN

end F12.Kun
