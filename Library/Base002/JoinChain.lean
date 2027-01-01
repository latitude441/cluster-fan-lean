/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2.JoinChain

open F1 F2

attribute [local instance high] Finset.decidableDforallFinset

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

set_option linter.unusedSectionVars false

/-- (suggested): the join product of chains, `(a ⊛ b) u = a (joinL u) * b (joinR u)`
(so `[s] ⊛ [t] = [s ⊔ t]`). -/
def joinChain (a : Finset V → ℤ) (b : Finset V' → ℤ) : Finset (V ⊕ₗ V') → ℤ :=
  fun u => a (joinL u) * b (joinR u)

/-- (suggested): the Koszul twist `(twist a) s = (-1)^|s| a s`. -/
def twist (a : Finset V → ℤ) : Finset V → ℤ :=
  fun s => (-1 : ℤ) ^ s.card * a s

/-! ## 1. Faces of the join: `joinFace`, `joinL`, `joinR` -/

theorem mem_joinFace (s : Finset V) (t : Finset V') (x : V ⊕ₗ V') :
    x ∈ joinFace s t ↔ ofLex x ∈ s.disjSum t := by
  simp [joinFace, Finset.mem_map_equiv]

theorem inl_mem_joinFace (s : Finset V) (t : Finset V') (v : V) :
    toLex (Sum.inl v : V ⊕ V') ∈ joinFace s t ↔ v ∈ s := by
  simp [mem_joinFace]

theorem inr_mem_joinFace (s : Finset V) (t : Finset V') (w : V') :
    toLex (Sum.inr w : V ⊕ V') ∈ joinFace s t ↔ w ∈ t := by
  simp [mem_joinFace]

theorem mem_joinL (u : Finset (V ⊕ₗ V')) (v : V) : v ∈ joinL u ↔ toLex (Sum.inl v : V ⊕ V') ∈ u := by
  simp [joinL, Finset.mem_map_equiv]

theorem mem_joinR (u : Finset (V ⊕ₗ V')) (w : V') : w ∈ joinR u ↔ toLex (Sum.inr w : V ⊕ V') ∈ u := by
  simp [joinR, Finset.mem_map_equiv]

theorem joinL_joinFace (s : Finset V) (t : Finset V') : joinL (joinFace s t) = s := by
  ext v; rw [mem_joinL, inl_mem_joinFace]

theorem joinR_joinFace (s : Finset V) (t : Finset V') : joinR (joinFace s t) = t := by
  ext w; rw [mem_joinR, inr_mem_joinFace]

theorem lex_cases (P : V ⊕ₗ V' → Prop) (hl : ∀ v : V, P (toLex (Sum.inl v)))
    (hr : ∀ w : V', P (toLex (Sum.inr w))) (x : V ⊕ₗ V') : P x := by
  obtain ⟨y, rfl⟩ : ∃ y : V ⊕ V', toLex y = x := ⟨ofLex x, rfl⟩
  rcases y with v | w
  · exact hl v
  · exact hr w

theorem joinFace_ext {u u' : Finset (V ⊕ₗ V')}
    (hl : ∀ v : V, toLex (Sum.inl v : V ⊕ V') ∈ u ↔ toLex (Sum.inl v : V ⊕ V') ∈ u')
    (hr : ∀ w : V', toLex (Sum.inr w : V ⊕ V') ∈ u ↔ toLex (Sum.inr w : V ⊕ V') ∈ u') : u = u' := by
  ext x
  exact lex_cases (fun x => x ∈ u ↔ x ∈ u') hl hr x

theorem joinFace_joinL_joinR (u : Finset (V ⊕ₗ V')) : joinFace (joinL u) (joinR u) = u :=
  joinFace_ext (fun v => by rw [inl_mem_joinFace, mem_joinL]) (fun w => by rw [inr_mem_joinFace, mem_joinR])

theorem joinFace_inj {s s₁ : Finset V} {t t₁ : Finset V'} (h : joinFace s t = joinFace s₁ t₁) :
    s = s₁ ∧ t = t₁ := by
  constructor
  · rw [← joinL_joinFace s t, h, joinL_joinFace]
  · rw [← joinR_joinFace s t, h, joinR_joinFace]

theorem card_joinFace (s : Finset V) (t : Finset V') : (joinFace s t).card = s.card + t.card := by
  simp [joinFace, Finset.card_disjSum]

theorem card_joinL_add (u : Finset (V ⊕ₗ V')) : (joinL u).card + (joinR u).card = u.card := by
  rw [← card_joinFace, joinFace_joinL_joinR]

theorem joinFace_empty : joinFace (∅ : Finset V) (∅ : Finset V') = ∅ := by
  simp [joinFace]

theorem mem_join (K : Finset (Finset V)) (L : Finset (Finset V')) (u : Finset (V ⊕ₗ V')) :
    u ∈ join K L ↔ joinL u ∈ K ∧ joinR u ∈ L := by
  constructor
  · intro hu
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_product] at hst
    rw [joinL_joinFace, joinR_joinFace]
    exact hst
  · intro h
    rw [← joinFace_joinL_joinR u]
    exact Finset.mem_image.2 ⟨(joinL u, joinR u), Finset.mem_product.2 h, rfl⟩

theorem joinFace_mem_join (K : Finset (Finset V)) (L : Finset (Finset V')) (s : Finset V)
    (t : Finset V') : joinFace s t ∈ join K L ↔ s ∈ K ∧ t ∈ L := by
  rw [mem_join, joinL_joinFace, joinR_joinFace]

theorem joinL_mono {u u' : Finset (V ⊕ₗ V')} (h : u ⊆ u') : joinL u ⊆ joinL u' := by
  intro v hv
  rw [mem_joinL] at hv ⊢
  exact h hv

theorem joinR_mono {u u' : Finset (V ⊕ₗ V')} (h : u ⊆ u') : joinR u ⊆ joinR u' := by
  intro w hw
  rw [mem_joinR] at hw ⊢
  exact h hw

/-- The join of two complexes is a complex (an internal copy). -/
theorem isComplex_join (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : IsComplex K)
    (hL : IsComplex L) : IsComplex (join K L) := by
  refine ⟨?_, ?_⟩
  · rw [← joinFace_empty, joinFace_mem_join]
    exact ⟨hK.1, hL.1⟩
  · intro u hu u' hu'
    rw [mem_join] at hu ⊢
    exact ⟨hK.2 _ hu.1 _ (joinL_mono hu'), hL.2 _ hu.2 _ (joinR_mono hu')⟩

theorem insert_inl_joinFace [DecidableEq (V ⊕ₗ V')] (s : Finset V) (t : Finset V') (v : V) :
    insert (toLex (Sum.inl v : V ⊕ V')) (joinFace s t) = joinFace (insert v s) t := by
  apply joinFace_ext
  · intro v'
    simp only [Finset.mem_insert, inl_mem_joinFace]
    constructor
    · rintro (h | h)
      · left; exact Sum.inl_injective (toLex.injective h)
      · right; exact h
    · rintro (rfl | h)
      · left; rfl
      · right; exact h
  · intro w'
    simp only [Finset.mem_insert, inr_mem_joinFace]
    constructor
    · rintro (h | h)
      · exact absurd (toLex.injective h) Sum.inr_ne_inl
      · exact h
    · intro h; right; exact h

theorem insert_inr_joinFace [DecidableEq (V ⊕ₗ V')] (s : Finset V) (t : Finset V') (w : V') :
    insert (toLex (Sum.inr w : V ⊕ V')) (joinFace s t) = joinFace s (insert w t) := by
  apply joinFace_ext
  · intro v'
    simp only [Finset.mem_insert, inl_mem_joinFace]
    constructor
    · rintro (h | h)
      · exact absurd (toLex.injective h) Sum.inl_ne_inr
      · exact h
    · intro h; right; exact h
  · intro w'
    simp only [Finset.mem_insert, inr_mem_joinFace]
    constructor
    · rintro (h | h)
      · left; exact Sum.inr_injective (toLex.injective h)
      · right; exact h
    · rintro (rfl | h)
      · left; rfl
      · right; exact h

theorem compl_joinFace [Fintype V] [Fintype V'] [DecidableEq (V ⊕ₗ V')] (s : Finset V) (t : Finset V') :
    (joinFace s t)ᶜ = joinFace sᶜ tᶜ := by
  apply joinFace_ext
  · intro v; simp [inl_mem_joinFace]
  · intro w; simp [inr_mem_joinFace]

theorem sum_joinFace (s : Finset V) (t : Finset V') (f : V ⊕ₗ V' → ℤ) :
    ∑ x ∈ joinFace s t, f x = ∑ v ∈ s, f (toLex (Sum.inl v)) + ∑ w ∈ t, f (toLex (Sum.inr w)) := by
  rw [joinFace, Finset.sum_map, Finset.sum_disjSum]
  rfl

theorem filter_lt_inl (s : Finset V) (t : Finset V') (v : V) :
    (joinFace s t).filter (fun x => x < toLex (Sum.inl v)) = joinFace (s.filter (fun u => u < v)) ∅ := by
  apply joinFace_ext
  · intro v'
    simp [Finset.mem_filter, inl_mem_joinFace]
  · intro w'
    simp [Finset.mem_filter, inr_mem_joinFace]

theorem filter_lt_inr (s : Finset V) (t : Finset V') (w : V') :
    (joinFace s t).filter (fun x => x < toLex (Sum.inr w)) = joinFace s (t.filter (fun u => u < w)) := by
  apply joinFace_ext
  · intro v'
    simp [Finset.mem_filter, inl_mem_joinFace]
  · intro w'
    simp [Finset.mem_filter, inr_mem_joinFace]

theorem sign_joinFace_inl (s : Finset V) (t : Finset V') (v : V) :
    sign (joinFace s t) (toLex (Sum.inl v)) = sign s v := by
  unfold sign
  rw [filter_lt_inl, card_joinFace, Finset.card_empty, add_zero]

theorem sign_joinFace_inr (s : Finset V) (t : Finset V') (w : V') :
    sign (joinFace s t) (toLex (Sum.inr w)) = (-1 : ℤ) ^ s.card * sign t w := by
  unfold sign
  rw [filter_lt_inr, card_joinFace, pow_add]

/-- The boundary of a chain of the join at a face `s ⊔ t` (the Koszul formula, pointwise). -/
theorem gbd_joinFace [Fintype V] [Fintype V'] (c : Finset (V ⊕ₗ V') → ℤ) (s : Finset V)
    (t : Finset V') :
    gbd c (joinFace s t) = gbd (fun s' => c (joinFace s' t)) s +
      (-1 : ℤ) ^ s.card * gbd (fun t' => c (joinFace s t')) t := by
  rw [Chain.gbd_apply, compl_joinFace, sum_joinFace, Chain.gbd_apply, Chain.gbd_apply, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [insert_inl_joinFace, sign_joinFace_inl]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [insert_inr_joinFace, sign_joinFace_inr]
    ring/-! ## 2. Bichains: coefficients at the faces `s ⊔ t` -/

/-- The coefficients of a chain of the join at the faces `s ⊔ t`. -/
def toBi : (Finset (V ⊕ₗ V') → ℤ) →ₗ[ℤ] (Finset V → Finset V' → ℤ) where
  toFun c s t := c (joinFace s t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The chain of the join with the given coefficients at the faces `s ⊔ t`. -/
def ofBi : (Finset V → Finset V' → ℤ) →ₗ[ℤ] (Finset (V ⊕ₗ V') → ℤ) where
  toFun e u := e (joinL u) (joinR u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toBi_apply (c : Finset (V ⊕ₗ V') → ℤ) (s : Finset V) (t : Finset V') :
    toBi c s t = c (joinFace s t) := rfl

theorem ofBi_apply (e : Finset V → Finset V' → ℤ) (u : Finset (V ⊕ₗ V')) :
    ofBi e u = e (joinL u) (joinR u) := rfl

theorem toBi_ofBi (e : Finset V → Finset V' → ℤ) : toBi (ofBi e) = e := by
  funext s t
  rw [toBi_apply, ofBi_apply, joinL_joinFace, joinR_joinFace]

theorem ofBi_toBi (c : Finset (V ⊕ₗ V') → ℤ) : ofBi (toBi c) = c := by
  funext u
  rw [ofBi_apply, toBi_apply, joinFace_joinL_joinR]

theorem toBi_injective : Function.Injective (toBi (V := V) (V' := V')) := by
  intro c c' h
  rw [← ofBi_toBi c, h, ofBi_toBi]

/-- `A ⊗ 1`: a linear map on the chains of `V` acting on the first variable. -/
def lact (A : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ)) :
    (Finset V → Finset V' → ℤ) →ₗ[ℤ] (Finset V → Finset V' → ℤ) where
  toFun e s t := A (fun s' => e s' t) s
  map_add' e₁ e₂ := by
    funext s t
    show A ((fun s' => e₁ s' t) + (fun s' => e₂ s' t)) s = _
    rw [map_add]
    rfl
  map_smul' r e := by
    funext s t
    show A (r • (fun s' => e s' t)) s = _
    rw [map_smul]
    rfl

/-- `1 ⊗ A`: a linear map on the chains of `V'` acting on the second variable. -/
def ract (A : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ)) :
    (Finset V → Finset V' → ℤ) →ₗ[ℤ] (Finset V → Finset V' → ℤ) where
  toFun e s t := A (e s) t
  map_add' e₁ e₂ := by
    funext s t
    show A (e₁ s + e₂ s) t = _
    rw [map_add]
    rfl
  map_smul' r e := by
    funext s t
    show A (r • e s) t = _
    rw [map_smul]
    rfl

/-- The Koszul sign `(-1)^|s|` on the first variable. -/
def tw : (Finset V → Finset V' → ℤ) →ₗ[ℤ] (Finset V → Finset V' → ℤ) where
  toFun e s t := (-1 : ℤ) ^ s.card * e s t
  map_add' e₁ e₂ := by
    funext s t
    simp [mul_add]
  map_smul' r e := by
    funext s t
    simp [mul_left_comm]

theorem lact_apply (A : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ)) (e : Finset V → Finset V' → ℤ)
    (s : Finset V) (t : Finset V') : lact A e s t = A (fun s' => e s' t) s := rfl

theorem ract_apply (A : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ)) (e : Finset V → Finset V' → ℤ)
    (s : Finset V) (t : Finset V') : ract A e s t = A (e s) t := rfl

theorem tw_apply (e : Finset V → Finset V' → ℤ) (s : Finset V) (t : Finset V') :
    tw e s t = (-1 : ℤ) ^ s.card * e s t := rfl

theorem tw_tw (e : Finset V → Finset V' → ℤ) : tw (tw e) = e := by
  funext s t
  rw [tw_apply, tw_apply, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem tw_ract (A : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ)) (e : Finset V → Finset V' → ℤ) :
    tw (ract A e) = ract A (tw e) := by
  funext s t
  rw [tw_apply, ract_apply, ract_apply]
  have : tw e s = (-1 : ℤ) ^ s.card • e s := by
    funext t'
    rfl
  rw [this, map_smul]
  rfl

theorem lact_lact (A A' : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ)) (e : Finset V → Finset V' → ℤ) :
    lact A (lact A' e) = lact (A ∘ₗ A') e := rfl

theorem ract_ract (A A' : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ)) (e : Finset V → Finset V' → ℤ) :
    ract A (ract A' e) = ract (A ∘ₗ A') e := rfl

/-- `A ⊗ 1` and `1 ⊗ A'` commute (`A'` is a linear map on the finite free module `Finset V' → ℤ`). -/
theorem lact_ract [Fintype V'] (A : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ))
    (A' : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ)) (e : Finset V → Finset V' → ℤ) :
    lact A (ract A' e) = ract A' (lact A e) := by
  funext s t
  rw [lact_apply, ract_apply]
  have h1 : (fun s' => ract A' e s' t) =
      ∑ t' : Finset V', (A' (fun j => if t' = j then 1 else 0) t) • (fun s' => e s' t') := by
    funext s'
    rw [ract_apply, LinearMap.pi_apply_eq_sum_univ A' (e s'), Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    simp [mul_comm]
  rw [h1, map_sum, LinearMap.pi_apply_eq_sum_univ A' (lact A e s),
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun t' _ => ?_)
  rw [map_smul]
  simp [lact_apply, mul_comm]

/-! ## 3. The boundary of bichains -/

section Bd

variable [Fintype V] [Fintype V']

/-- The boundary of the join in bichain form: `∂(s ⊔ t) = ∂s ⊔ t + (-1)^|s| s ⊔ ∂t`. -/
def bbd : (Finset V → Finset V' → ℤ) →ₗ[ℤ] (Finset V → Finset V' → ℤ) :=
  lact gbd + tw ∘ₗ ract gbd

theorem bbd_eq (e : Finset V → Finset V' → ℤ) : bbd e = lact gbd e + tw (ract gbd e) := rfl

theorem toBi_gbd (c : Finset (V ⊕ₗ V') → ℤ) : toBi (gbd c) = bbd (toBi c) := by
  funext s t
  rw [toBi_apply, gbd_joinFace]
  rfl

theorem bbd_bbd (e : Finset V → Finset V' → ℤ) : bbd (bbd e) = 0 := by
  rw [← toBi_ofBi e, ← toBi_gbd, ← toBi_gbd, Chain.gbd_gbd, map_zero]

end Bd

/-! ## 4. The Koszul twist on chains of one factor -/

theorem twist_apply (x : Finset V → ℤ) (s : Finset V) : twist x s = (-1 : ℤ) ^ s.card * x s := rfl

theorem gbd_twist [Fintype V] (x : Finset V → ℤ) : gbd (twist x) = - twist (gbd x) := by
  funext t
  rw [Pi.neg_apply, twist_apply, Chain.gbd_apply, Chain.gbd_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [twist_apply, Finset.card_insert_of_notMem (Finset.mem_compl.1 hv), pow_succ]
  ring

theorem lact_gbd_tw [Fintype V] (e : Finset V → Finset V' → ℤ) :
    lact gbd (tw e) = - tw (lact gbd e) := by
  funext s t
  rw [lact_apply, Pi.neg_apply, Pi.neg_apply, tw_apply, lact_apply]
  have : (fun s' => tw e s' t) = twist (fun s' => e s' t) := rfl
  rw [this, gbd_twist]
  rfl

theorem mem_sg {K : Finset (Finset V)} {k : ℤ} {x : Finset V → ℤ} :
    x ∈ supp K ⊓ gradeC V k ↔ ∀ s, x s ≠ 0 → s ∈ K ∧ (s.card : ℤ) = k + 1 := by
  rw [Submodule.mem_inf, Chain.mem_supp, Chain.mem_gradeC]
  constructor
  · rintro ⟨h1, h2⟩ s hs
    exact ⟨by_contra fun h => hs (h1 s h), by_contra fun h => hs (h2 s h)⟩
  · intro h
    exact ⟨fun s hs => by_contra fun h' => hs (h s h').1,
      fun s hs => by_contra fun h' => hs (h s h').2⟩

/-- A linear map raising the degree of homogeneous chains by one anticommutes with the twist. -/
theorem twist_anti (A : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ)) (k : ℤ) (x : Finset V → ℤ)
    (hx : x ∈ gradeC V k) (hAx : A x ∈ gradeC V (k + 1)) : A (twist x) = - twist (A x) := by
  rw [Chain.mem_gradeC] at hx hAx
  by_cases h0 : x = 0
  · subst h0
    have : twist (0 : Finset V → ℤ) = 0 := by funext s; simp [twist_apply]
    rw [this, map_zero, this, neg_zero]
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 h0
  have hk : (s₀.card : ℤ) = k + 1 := by_contra fun h => hs₀ (hx s₀ h)
  have htx : twist x = ((-1 : ℤ) ^ s₀.card) • x := by
    funext s
    rw [twist_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hs : x s = 0
    · rw [hs, mul_zero, mul_zero]
    · have : (s.card : ℤ) = k + 1 := by_contra fun h => hs (hx s h)
      have : s.card = s₀.card := by omega
      rw [this]
  have htA : twist (A x) = ((-1 : ℤ) ^ (s₀.card + 1)) • A x := by
    funext s
    rw [twist_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hs : A x s = 0
    · rw [hs, mul_zero, mul_zero]
    · have : (s.card : ℤ) = k + 1 + 1 := by_contra fun h => hs (hAx s h)
      have : s.card = s₀.card + 1 := by omega
      rw [this]
  rw [htx, map_smul, htA, pow_succ, mul_neg_one, neg_smul, neg_neg]

/-! ## 5. Supported homogeneous bichains -/

/-- `e` is a bichain of the join `K * L` of total degree `n`: supported on `K × L`, on pairs with
`|s| + |t| = n + 1`. -/
def InB (K : Finset (Finset V)) (L : Finset (Finset V')) (n : ℤ) (e : Finset V → Finset V' → ℤ) : Prop :=
  ∀ s t, e s t ≠ 0 → s ∈ K ∧ t ∈ L ∧ (s.card : ℤ) + t.card = n + 1

section InB

variable {K : Finset (Finset V)} {L : Finset (Finset V')}

theorem InB.add {n : ℤ} {e e' : Finset V → Finset V' → ℤ} (he : InB K L n e) (he' : InB K L n e') :
    InB K L n (e + e') := by
  intro s t h
  by_cases h1 : e s t = 0
  · rw [Pi.add_apply, Pi.add_apply, h1, zero_add] at h
    exact he' s t h
  · exact he s t h1

theorem InB.neg {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e) : InB K L n (-e) := by
  intro s t h
  exact he s t (fun h' => h (by rw [Pi.neg_apply, Pi.neg_apply, h', neg_zero]))

theorem InB.sub {n : ℤ} {e e' : Finset V → Finset V' → ℤ} (he : InB K L n e) (he' : InB K L n e') :
    InB K L n (e - e') := by
  rw [sub_eq_add_neg]
  exact he.add he'.neg

theorem InB.smul {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e) (m : ℤ) :
    InB K L n (m • e) := by
  intro s t h
  refine he s t (fun h' => h ?_)
  rw [Pi.smul_apply, Pi.smul_apply, h', smul_zero]

theorem InB.zero (n : ℤ) : InB K L n (0 : Finset V → Finset V' → ℤ) := by
  intro s t h
  exact absurd rfl h

theorem InB.sliceL {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e) (t : Finset V') :
    (fun s => e s t) ∈ supp K ⊓ gradeC V (n - t.card) := by
  rw [mem_sg]
  intro s hs
  obtain ⟨h1, -, h3⟩ := he s t hs
  exact ⟨h1, by omega⟩

theorem InB.sliceR {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e) (s : Finset V) :
    e s ∈ supp L ⊓ gradeC V' (n - s.card) := by
  rw [mem_sg]
  intro t ht
  obtain ⟨-, h2, h3⟩ := he s t ht
  exact ⟨h2, by omega⟩

theorem InB.twMap {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e) : InB K L n (tw e) := by
  intro s t h
  refine he s t (fun h' => h ?_)
  rw [tw_apply, h', mul_zero]

theorem InB.lactMap {n δ : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e)
    (A : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ))
    (hA : ∀ (k : ℤ) (x : Finset V → ℤ), x ∈ supp K ⊓ gradeC V k → A x ∈ supp K ⊓ gradeC V (k + δ)) :
    InB K L (n + δ) (lact A e) := by
  intro s t h
  by_cases ht : t ∈ L
  · have := (mem_sg.1 (hA _ _ (he.sliceL t))) s h
    exact ⟨this.1, ht, by omega⟩
  · exfalso
    have h0 : (fun s' => e s' t) = 0 := by
      funext s'
      by_contra h'
      exact ht (he s' t h').2.1
    apply h
    rw [lact_apply, h0, map_zero]
    rfl

theorem InB.ractMap {n δ : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e)
    (A : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ))
    (hA : ∀ (k : ℤ) (x : Finset V' → ℤ), x ∈ supp L ⊓ gradeC V' k → A x ∈ supp L ⊓ gradeC V' (k + δ)) :
    InB K L (n + δ) (ract A e) := by
  intro s t h
  by_cases hs : s ∈ K
  · have := (mem_sg.1 (hA _ _ (he.sliceR s))) t h
    exact ⟨hs, this.1, by omega⟩
  · exfalso
    have h0 : e s = 0 := by
      funext t'
      by_contra h'
      exact hs (he s t' h').1
    apply h
    rw [ract_apply, h0, map_zero]
    rfl

theorem gbd_sg [Fintype V] {K : Finset (Finset V)} (hK : IsComplex K) (k : ℤ) (x : Finset V → ℤ)
    (hx : x ∈ supp K ⊓ gradeC V k) : gbd x ∈ supp K ⊓ gradeC V (k + -1) := by
  refine ⟨Chain.gbd_supp K hK x hx.1, Chain.gbd_grade (k + -1) x ?_⟩
  rw [show k + -1 + 1 = k by ring]
  exact hx.2

theorem InB.bbdMap [Fintype V] [Fintype V'] (hK : IsComplex K) (hL : IsComplex L) {n : ℤ}
    {e : Finset V → Finset V' → ℤ} (he : InB K L n e) : InB K L (n - 1) (bbd e) := by
  rw [bbd_eq, sub_eq_add_neg]
  exact (he.lactMap gbd (gbd_sg hK)).add (he.ractMap gbd (gbd_sg hL)).twMap

/-- `A ⊗ 1` anticommutes with the twist when `A` raises the degree of homogeneous chains by one. -/
theorem InB.lactTw {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e)
    (A : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ))
    (hA : ∀ (k : ℤ) (x : Finset V → ℤ), x ∈ supp K ⊓ gradeC V k → A x ∈ supp K ⊓ gradeC V (k + 1)) :
    lact A (tw e) = - tw (lact A e) := by
  funext s t
  rw [lact_apply, Pi.neg_apply, Pi.neg_apply, tw_apply, lact_apply]
  have : (fun s' => tw e s' t) = twist (fun s' => e s' t) := rfl
  rw [this, twist_anti A (n - t.card) _ (he.sliceL t).2 (hA _ _ (he.sliceL t)).2]
  rfl

end InB/-! ## 6. The two homotopies `G = g ⊗ 1` and `H = twist ⊗ h` -/

section Homotopy

variable [Fintype V] [Fintype V'] {K : Finset (Finset V)} {L : Finset (Finset V')}

/-- `G = g ⊗ 1`: on bichains whose components all have `V`-degree `< a`, `∂G + G∂ = id`. -/
theorem homotopyG (hL : IsComplex L) {a : ℤ} {g : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ)}
    (hg : IsPartialContraction K a g) {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e)
    (hlow : ∀ s t, e s t ≠ 0 → (s.card : ℤ) ≤ a) :
    bbd (lact g e) + lact g (bbd e) = e := by
  have hA : lact gbd (lact g e) + lact g (lact gbd e) = e := by
    funext s t
    rw [Pi.add_apply, Pi.add_apply, lact_apply, lact_apply]
    change gbd (g (fun s' => e s' t)) s + g (gbd (fun s' => e s' t)) s = e s t
    by_cases hlt : n - (t.card : ℤ) < a
    · exact congrFun (hg.2 (n - t.card) (fun s' => e s' t) hlt (he.sliceL t)) s
    · have h0 : (fun s' => e s' t) = 0 := by
        funext s'
        by_contra h'
        have h1 := hlow s' t h'
        have h2 := (he s' t h').2.2
        omega
      simp only [h0, map_zero, Pi.zero_apply, add_zero]
      exact (congrFun h0 s).symm
  have hB : tw (ract gbd (lact g e)) + lact g (tw (ract gbd e)) = 0 := by
    rw [← lact_ract, (he.ractMap gbd (gbd_sg hL)).lactTw g hg.1, add_neg_cancel]
  calc bbd (lact g e) + lact g (bbd e)
      = (lact gbd (lact g e) + lact g (lact gbd e)) +
          (tw (ract gbd (lact g e)) + lact g (tw (ract gbd e))) := by
        rw [bbd_eq, bbd_eq, map_add]
        abel
    _ = e := by rw [hA, hB, add_zero]

/-- `H = twist ⊗ h`: on bichains whose components all have `V'`-degree `< b`, `∂H + H∂ = id`. -/
theorem homotopyH {b : ℤ} {h : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ)}
    (hh : IsPartialContraction L b h) {n : ℤ} {e : Finset V → Finset V' → ℤ} (he : InB K L n e)
    (hlow : ∀ s t, e s t ≠ 0 → (t.card : ℤ) ≤ b) :
    bbd (tw (ract h e)) + tw (ract h (bbd e)) = e := by
  have hA : ract gbd (ract h e) + ract h (ract gbd e) = e := by
    funext s t
    rw [Pi.add_apply, Pi.add_apply, ract_apply, ract_apply]
    change gbd (h (e s)) t + h (gbd (e s)) t = e s t
    by_cases hlt : n - (s.card : ℤ) < b
    · exact congrFun (hh.2 (n - s.card) (e s) hlt (he.sliceR s)) t
    · have h0 : e s = 0 := by
        funext t'
        by_contra h'
        have h1 := hlow s t' h'
        have h2 := (he s t' h').2.2
        omega
      simp only [h0, map_zero, Pi.zero_apply, add_zero]
  have h1 : lact gbd (tw (ract h e)) = - tw (ract h (lact gbd e)) := by
    rw [lact_gbd_tw, lact_ract]
  have h2 : tw (ract gbd (tw (ract h e))) = ract gbd (ract h e) := by
    rw [← tw_ract, tw_tw]
  have h3 : tw (ract h (tw (ract gbd e))) = ract h (ract gbd e) := by
    rw [← tw_ract, tw_tw]
  calc bbd (tw (ract h e)) + tw (ract h (bbd e))
      = (lact gbd (tw (ract h e)) + tw (ract h (lact gbd e))) +
          (tw (ract gbd (tw (ract h e))) + tw (ract h (tw (ract gbd e)))) := by
        rw [bbd_eq, bbd_eq, map_add, map_add]
        abel
    _ = e := by rw [h1, h2, h3, hA, neg_add_cancel, zero_add]

end Homotopy

/-! ## 7. Vanishing below `a + b + 1` -/

/-- Every nonzero component has at least `c` vertices in `V`. -/
def HighV (c : ℤ) (e : Finset V → Finset V' → ℤ) : Prop :=
  ∀ s t, e s t ≠ 0 → c ≤ (s.card : ℤ)

theorem HighV.sub {c : ℤ} {e e' : Finset V → Finset V' → ℤ} (h : HighV c e) (h' : HighV c e') :
    HighV c (e - e') := by
  intro s t hne
  by_cases h1 : e s t = 0
  · rw [Pi.sub_apply, Pi.sub_apply, h1, zero_sub] at hne
    exact h' s t (fun h0 => hne (by rw [h0, neg_zero]))
  · exact h s t h1

theorem HighV.bbd [Fintype V] [Fintype V'] {c : ℤ} {e : Finset V → Finset V' → ℤ} (h : HighV c e) :
    HighV (c - 1) (bbd e) := by
  intro s t hne
  rw [bbd_eq, Pi.add_apply, Pi.add_apply] at hne
  by_cases h1 : lact gbd e s t = 0
  · rw [h1, zero_add, tw_apply, ract_apply] at hne
    have : e s ≠ 0 := fun h0 => hne (by rw [h0, map_zero, Pi.zero_apply, mul_zero])
    obtain ⟨t', ht'⟩ := Function.ne_iff.1 this
    have := h s t' ht'
    omega
  · rw [lact_apply, Chain.gbd_apply] at h1
    obtain ⟨v, hv, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have := h _ _ (right_ne_zero_of_mul hne')
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)] at this
    push_cast at this
    omega

theorem HighV.lactG {K : Finset (Finset V)} {L : Finset (Finset V')} {c m : ℤ}
    {e : Finset V → Finset V' → ℤ} (h : HighV c e) (g : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ))
    (hg : ∀ (k : ℤ) (x : Finset V → ℤ), x ∈ supp K ⊓ gradeC V k → g x ∈ supp K ⊓ gradeC V (k + 1))
    (he : InB K L m e) : HighV (c + 1) (lact g e) := by
  intro s t hne
  rw [lact_apply] at hne
  have hx : (fun s' => e s' t) ≠ 0 := fun h0 => hne (by rw [h0, map_zero, Pi.zero_apply])
  obtain ⟨s', hs'⟩ := Function.ne_iff.1 hx
  have h1 := h s' t hs'
  have h2 := (he s' t hs').2.2
  have h3 := ((mem_sg.1 (hg _ _ (he.sliceL t))) s hne).2
  omega

/-- The vanishing argument on bichains (linear homotopies, no Künneth, no Tor). -/
theorem bi_vanish [Fintype V] [Fintype V'] {K : Finset (Finset V)} {L : Finset (Finset V')}
    (hK : IsComplex K) (hL : IsComplex L) {a b : ℤ} {g : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ)}
    {h : (Finset V' → ℤ) →ₗ[ℤ] (Finset V' → ℤ)} (hg : IsPartialContraction K a g)
    (hh : IsPartialContraction L b h) {n : ℤ} (hn : n < a + b + 1) {e : Finset V → Finset V' → ℤ}
    (he : InB K L n e) (hde : bbd e = 0) :
    ∃ y, InB K L (n + 1) y ∧ bbd y = e := by
  let e₁ : Finset V → Finset V' → ℤ := fun s t => if (s.card : ℤ) ≤ a then e s t else 0
  have he₁ : InB K L n e₁ := by
    intro s t hne
    by_cases h1 : (s.card : ℤ) ≤ a
    · exact he s t (by simpa [e₁, h1] using hne)
    · exact absurd (by simp [e₁, h1]) hne
  have hlow : ∀ s t, e₁ s t ≠ 0 → (s.card : ℤ) ≤ a := by
    intro s t hne
    by_contra h1
    exact hne (by simp [e₁, h1])
  have hhigh₂ : HighV (a + 1) (e - e₁) := by
    intro s t hne
    by_contra h1
    exact hne (by simp [e₁, show (s.card : ℤ) ≤ a by omega])
  have he₂ : InB K L n (e - e₁) := he.sub he₁
  have hG := homotopyG hL hg he₁ hlow
  have hy₁ : InB K L (n + 1) (lact g e₁) := he₁.lactMap g hg.1
  have hdy₁ : InB K L n (bbd (lact g e₁)) := by
    have := hy₁.bbdMap hK hL
    rwa [show n + 1 - 1 = n by ring] at this
  have hz'B : InB K L n (e - bbd (lact g e₁)) := he.sub hdy₁
  have hdz' : bbd (e - bbd (lact g e₁)) = 0 := by rw [map_sub, hde, bbd_bbd, sub_zero]
  have hz'eq : e - bbd (lact g e₁) = (e - e₁) - lact g (bbd (e - e₁)) := by
    rw [map_sub, hde, zero_sub, map_neg, sub_neg_eq_add, ← sub_eq_zero]
    have : e - bbd (lact g e₁) - (e - e₁ + lact g (bbd e₁)) =
        e₁ - (bbd (lact g e₁) + lact g (bbd e₁)) := by abel
    rw [this, hG, sub_self]
  have hhigh : HighV (a + 1) (e - bbd (lact g e₁)) := by
    rw [hz'eq]
    refine hhigh₂.sub ?_
    have := (hhigh₂.bbd).lactG g hg.1 (he₂.bbdMap hK hL)
    rwa [show a + 1 - 1 + 1 = a + 1 by ring] at this
  have hlowR : ∀ s t, (e - bbd (lact g e₁)) s t ≠ 0 → (t.card : ℤ) ≤ b := by
    intro s t hne
    have h1 := hhigh s t hne
    have h2 := (hz'B s t hne).2.2
    omega
  have hH := homotopyH hh hz'B hlowR
  rw [hdz', map_zero, map_zero, add_zero] at hH
  refine ⟨lact g e₁ + tw (ract h (e - bbd (lact g e₁))), hy₁.add (hz'B.ractMap h hh.1).twMap, ?_⟩
  rw [map_add, hH]
  abel

/-! ## 8. Transport between chains of the join and bichains -/

theorem inB_toBi {K : Finset (Finset V)} {L : Finset (Finset V')} {n : ℤ}
    {c : Finset (V ⊕ₗ V') → ℤ} (hc : c ∈ supp (join K L) ⊓ gradeC (V ⊕ₗ V') n) :
    InB K L n (toBi c) := by
  intro s t hne
  rw [toBi_apply] at hne
  have := (mem_sg.1 hc) _ hne
  rw [joinFace_mem_join, card_joinFace] at this
  push_cast at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem ofBi_mem {K : Finset (Finset V)} {L : Finset (Finset V')} {n : ℤ}
    {e : Finset V → Finset V' → ℤ} (he : InB K L n e) :
    ofBi e ∈ supp (join K L) ⊓ gradeC (V ⊕ₗ V') n := by
  rw [mem_sg]
  intro u hu
  rw [ofBi_apply] at hu
  obtain ⟨h1, h2, h3⟩ := he _ _ hu
  refine ⟨(mem_join K L u).2 ⟨h1, h2⟩, ?_⟩
  rw [← card_joinL_add u]
  push_cast
  exact h3

theorem joinVanish [Fintype V] [Fintype V'] (hcV : ContractProp V) (hcV' : ContractProp V') :
    JoinVanishProp V V' := by
  intro K L a b hK hL hKa hLb n hn
  obtain ⟨g, hg⟩ := hcV K a hK hKa
  obtain ⟨h, hh⟩ := hcV' L b hL hLb
  rw [(Bridge.bridgeFacts (V := V ⊕ₗ V')).vanish_iff (join K L) n (isComplex_join K L hK hL)]
  intro z hz hz0
  have hde : bbd (toBi z) = 0 := by rw [← toBi_gbd, hz0, map_zero]
  obtain ⟨y, hy, hdy⟩ := bi_vanish hK hL hg hh hn (inB_toBi hz) hde
  refine ⟨ofBi y, ofBi_mem hy, toBi_injective ?_⟩
  rw [toBi_gbd, toBi_ofBi, hdy]/-! ## 9. The Koszul formula and the top homology of a join -/

theorem toBi_joinChain (a : Finset V → ℤ) (b : Finset V' → ℤ) :
    toBi (joinChain a b) = fun s t => a s * b t := by
  funext s t
  rw [toBi_apply]
  simp only [joinChain, joinL_joinFace, joinR_joinFace]

/-- (suggested): the Koszul formula on global chains. -/
theorem gbd_joinChain [Fintype V] [Fintype V'] (a : Finset V → ℤ) (b : Finset V' → ℤ) :
    gbd (joinChain a b) = joinChain (gbd a) b + joinChain (twist a) (gbd b) := by
  apply toBi_injective
  rw [toBi_gbd, map_add, toBi_joinChain, toBi_joinChain, toBi_joinChain]
  funext s t
  rw [bbd_eq, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, lact_apply, tw_apply,
    ract_apply, twist_apply]
  have e1 : (fun s' => a s' * b t) = b t • a := by
    funext s'
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have e2 : (fun t' => a s * b t') = a s • b := by
    funext t'
    rw [Pi.smul_apply, smul_eq_mul]
  rw [e1, e2, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The top cycles of a join of bichains: multiples of `γK ⊗ γL`. -/
theorem bi_top [Fintype V] [Fintype V'] {K : Finset (Finset V)} {L : Finset (Finset V')} {p q : ℤ}
    (hKp : ∀ s ∈ K, (s.card : ℤ) ≤ p + 1) (hLq : ∀ t ∈ L, (t.card : ℤ) ≤ q + 1)
    {γK : Finset V → ℤ} (hγK0 : γK ≠ 0)
    (hallK : ∀ z ∈ supp K ⊓ gradeC V p, gbd z = 0 → ∃ c : ℤ, z = c • γK)
    {γL : Finset V' → ℤ} (hallL : ∀ z ∈ supp L ⊓ gradeC V' q, gbd z = 0 → ∃ c : ℤ, z = c • γL)
    {e : Finset V → Finset V' → ℤ} (he : InB K L (p + q + 1) e) (hde : bbd e = 0) :
    ∃ m : ℤ, e = m • (fun s t => γK s * γL t) := by
  have hst : ∀ s t, e s t ≠ 0 → (s.card : ℤ) = p + 1 ∧ (t.card : ℤ) = q + 1 := by
    intro s t hne
    obtain ⟨h1, h2, h3⟩ := he s t hne
    have := hKp s h1
    have := hLq t h2
    omega
  have hL0 : ∀ s t, lact gbd e s t ≠ 0 → (t.card : ℤ) = q + 1 := by
    intro s t hne
    rw [lact_apply, Chain.gbd_apply] at hne
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hst _ _ (right_ne_zero_of_mul hv)).2
  have hR0 : ∀ s t, ract gbd e s t ≠ 0 → (t.card : ℤ) = q := by
    intro s t hne
    rw [ract_apply, Chain.gbd_apply] at hne
    obtain ⟨w, hw, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have := (hst _ _ (right_ne_zero_of_mul hw')).2
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hw)] at this
    push_cast at this
    omega
  have hsplit : ∀ s t, lact gbd e s t + (-1 : ℤ) ^ s.card * ract gbd e s t = 0 := by
    intro s t
    have := congrFun (congrFun hde s) t
    rwa [bbd_eq] at this
  have hLz : ∀ s t, lact gbd e s t = 0 := by
    intro s t
    by_contra hne
    have h1 := hL0 s t hne
    have h2 : ract gbd e s t = 0 := by
      by_contra h'
      have := hR0 s t h'
      omega
    have := hsplit s t
    rw [h2, mul_zero, add_zero] at this
    exact hne this
  have hRz : ∀ s t, ract gbd e s t = 0 := by
    intro s t
    have := hsplit s t
    rw [hLz, zero_add] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact h
  -- every slice along `t` is a top cycle of `K`
  have hslice : ∀ t, ∃ c : ℤ, (fun s => e s t) = c • γK := by
    intro t
    apply hallK
    · rw [mem_sg]
      intro s hs
      exact ⟨(he s t hs).1, (hst s t hs).1⟩
    · funext s
      exact hLz s t
  choose c hc using hslice
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hγK0
  have hes₀ : e s₀ = (γK s₀) • c := by
    funext t
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    exact congrFun (hc t) s₀
  -- the coefficient chain `c` is a top cycle of `L`
  have hcmem : c ∈ supp L ⊓ gradeC V' q := by
    rw [mem_sg]
    intro t ht
    have : e s₀ t ≠ 0 := by
      rw [hes₀, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hs₀ ht
    exact ⟨(he s₀ t this).2.1, (hst s₀ t this).2⟩
  have hcbd : gbd c = 0 := by
    have h1 : gbd (e s₀) = 0 := by
      funext t
      exact hRz s₀ t
    rw [hes₀, map_smul] at h1
    funext t
    have := congrFun h1 t
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hs₀
  obtain ⟨m, hm⟩ := hallL c hcmem hcbd
  refine ⟨m, ?_⟩
  funext s t
  have h1 : e s t = c t * γK s := by
    have := congrFun (hc t) s
    rwa [Pi.smul_apply, smul_eq_mul] at this
  rw [h1, hm]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A homology group whose cycles are the multiples of one non-torsion cycle and which has no
boundaries is `ℤ`. -/
theorem gh_equiv_int {M : Type*} [AddCommGroup M] (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M)
    (E : Submodule ℤ M) (n : ℤ) (Γ : M) (hΓ : Γ ∈ E ⊓ G n ⊓ LinearMap.ker D)
    (hΓne : ∀ m : ℤ, m • Γ = 0 → m = 0)
    (hall : ∀ z ∈ E ⊓ G n ⊓ LinearMap.ker D, ∃ m : ℤ, z = m • Γ)
    (htop : ∀ y ∈ E ⊓ G (n + 1), D y = 0) : Nonempty (GH D G E n ≃ₗ[ℤ] ℤ) := by
  let φ : ℤ →ₗ[ℤ] GH D G E n :=
    (Submodule.mkQ _).comp (LinearMap.toSpanSingleton ℤ (↥(E ⊓ G n ⊓ LinearMap.ker D)) ⟨Γ, hΓ⟩)
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    have hm' := (Submodule.Quotient.mk_eq_zero _).1 hm
    rw [Submodule.mem_comap] at hm'
    obtain ⟨y, hy, hy'⟩ := hm'
    apply hΓne
    have : D y = m • Γ := by
      rw [hy']
      rfl
    rw [← this, htop y hy]
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨m, hm⟩ := hall z z.2
    refine ⟨m, ?_⟩
    show Submodule.Quotient.mk (m • (⟨Γ, hΓ⟩ : ↥(E ⊓ G n ⊓ LinearMap.ker D))) = _
    congr 1
    ext
    rw [hm]
    rfl
  exact ⟨(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

theorem joinTop [Fintype V] [Fintype V'] : JoinTopProp V V' := by
  intro K L p q hK hL hKp hLq hHK hHL
  obtain ⟨γK, hγK, hγK0, hγKne, hallK⟩ := (Bridge.bridgeFacts (V := V)).top_cyclic K p hK hKp hHK
  obtain ⟨γL, hγL, hγL0, hγLne, hallL⟩ := (Bridge.bridgeFacts (V := V')).top_cyclic L q hL hLq hHL
  obtain ⟨eH⟩ := (Bridge.bridgeFacts (V := V ⊕ₗ V')).homology_equiv (join K L) (p + q + 1)
    (isComplex_join K L hK hL)
  have hB : InB K L (p + q + 1) (fun s t => γK s * γL t) := by
    intro s t hne
    have h1 := (mem_sg.1 hγK) s (left_ne_zero_of_mul hne)
    have h2 := (mem_sg.1 hγL) t (right_ne_zero_of_mul hne)
    exact ⟨h1.1, h2.1, by omega⟩
  have hΓ : joinChain γK γL = ofBi (fun s t => γK s * γL t) := rfl
  have hΓmem : joinChain γK γL ∈
      supp (join K L) ⊓ gradeC (V ⊕ₗ V') (p + q + 1) ⊓ LinearMap.ker gbd := by
    refine Submodule.mem_inf.2 ⟨by rw [hΓ]; exact ofBi_mem hB, LinearMap.mem_ker.2 ?_⟩
    rw [gbd_joinChain, hγK0, hγL0]
    funext u
    simp [joinChain]
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hγKne
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hγLne
  have hΓne : ∀ m : ℤ, m • joinChain γK γL = 0 → m = 0 := by
    intro m hm
    have := congrFun hm (joinFace s₀ t₀)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, joinChain, joinL_joinFace,
      joinR_joinFace] at this
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hs₀ ht₀)
  have hall : ∀ z ∈ supp (join K L) ⊓ gradeC (V ⊕ₗ V') (p + q + 1) ⊓ LinearMap.ker gbd,
      ∃ m : ℤ, z = m • joinChain γK γL := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
    have hde : bbd (toBi z) = 0 := by rw [← toBi_gbd, LinearMap.mem_ker.1 hz2, map_zero]
    obtain ⟨m, hm⟩ := bi_top hKp hLq hγKne hallK hallL (inB_toBi hz1) hde
    refine ⟨m, ?_⟩
    rw [← ofBi_toBi z, hm, map_smul, hΓ]
  have htop : ∀ y ∈ supp (join K L) ⊓ gradeC (V ⊕ₗ V') (p + q + 1 + 1), gbd y = 0 := by
    intro y hy
    have : y = 0 := by
      funext u
      by_contra hne
      have h := (mem_sg.1 hy) u hne
      rw [mem_join] at h
      have h1 := hKp _ h.1.1
      have h2 := hLq _ h.1.2
      have h3 := card_joinL_add u
      have h4 := h.2
      omega
    rw [this, map_zero]
  obtain ⟨eG⟩ := gh_equiv_int gbd (gradeC (V ⊕ₗ V')) (supp (join K L)) (p + q + 1)
    (joinChain γK γL) hΓmem hΓne hall htop
  exact ⟨eH.trans eG⟩

/-! ## 10. The exports -/

/-- connectivity of joins over ℤ, from partial contractions of both factors. -/
theorem joinVanishProp_of [Fintype V] [Fintype V'] (hcV : ContractProp V) (hcV' : ContractProp V') :
    JoinVanishProp V V' := by
  exact joinVanish hcV hcV'

/-- the top homology of a join of two complexes with cyclic top homology. -/
theorem joinTopProp [Fintype V] [Fintype V'] : JoinTopProp V V' := by
  exact joinTop

end F2.JoinChain
