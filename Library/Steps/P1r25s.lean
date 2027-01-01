/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1r25
public import Library.Steps.P1c53b
public import Library.Steps.P1l21s

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1R25S

open F1 F16 FUSS P1OF

/-- The sign `ε_a` of Lemma 2.1, equation (5), written out: `-1` on `-α_i`, `i ∈ K` (colour `false`); on the labels
`(α_j)_k`, `j ∈ J` (colour `true`), `+1` for `k = 1` and `-1` for `k ≠ 1`; `+1` on every other label. It depends on the
colouring and on the label only, not on a face. -/
noncomputable def eps21 {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ) : ℝ :=
  letI := Classical.propDecidable
  if ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i then -1
  else if ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j then (if a.2 = 1 then 1 else -1)
  else 1

/-- The vertex map `(a, y) ↦ (H a, ε_a y)` of Remark 2.5, with the signs `eps21`. -/
noncomputable def vmap {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : FussVtx B :=
  ⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2, eps21 χ (v.root, v.colour) • v.pt⟩

open Classical in
/-- **Remark 2.5 with the signs of Lemma 2.1 and the stabiliser identity.** -/
def R25S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    -- (s1) the signs are ±1
    (∀ a, eps21 χ a = 1 ∨ eps21 χ a = -1) ∧
    -- (s2) they are 1 on the ordinary labels
    (∀ a ∈ labelsM cs m, (¬ ∃ i, a.1 = -simpleRoot i) → (¬ ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) →
      eps21 χ a = 1) ∧
    -- (s3) equation (5) of Lemma 2.1 holds with them
    (∀ f ∈ gammaP χ m, ∀ a ∈ f, lamL (P1T51B.swapC χ) (P1T51B.H χ m a) =
      eps21 χ a • CoxeterSystem.geometricRepresentation cs (P1R25.xiFace cs χ f) (lamL χ a)) ∧
    -- (s4) they are the only values with which equation (5) holds
    (∀ ε' : (B →₀ ℝ) × ℕ → ℝ,
      (∀ f ∈ gammaP χ m, ∀ a ∈ f, lamL (P1T51B.swapC χ) (P1T51B.H χ m a) =
        ε' a • CoxeterSystem.geometricRepresentation cs (P1R25.xiFace cs χ f) (lamL χ a)) →
      ∀ a ∈ labelsM cs m, ε' a = eps21 χ a) ∧
    -- (w1) `W_f` is the pointwise stabiliser of `X_f = span {λ(a) : a ∈ f}`
    (∀ (f : Finset ((B →₀ ℝ) × ℕ)) (w : W), w ∈ P1C53B.WF cs χ f ↔
      ∀ y ∈ Submodule.span ℝ (lamL χ '' (f : Set ((B →₀ ℝ) × ℕ))), CoxeterSystem.geometricRepresentation cs w y = y) ∧
    -- (w2) the stabiliser identity `W'_{Hf} = ξ_f W_f ξ_f`
    (∀ f ∈ gammaP χ m, P1C53B.WF cs (P1T51B.swapC χ) (f.image (P1T51B.H χ m)) =
      (P1C53B.WF cs χ f).image (fun w => P1R25.xiFace cs χ f * w * P1R25.xiFace cs χ f)) ∧
    -- (w3) `W_f` is the stabiliser of the point model: `[f, z] = [f, z']` iff `z W_f = z' W_f`
    (∀ (f : Finset ((B →₀ ℝ) × ℕ)) (z z' : W), pf χ f z = pf χ f z' ↔ z⁻¹ * z' ∈ P1C53B.WF cs χ f) ∧
    -- (c1) `H` carries faces to faces
    (∀ f ∈ gammaP χ m, f.image (P1T51B.H χ m) ∈ gammaP (P1T51B.swapC χ) m) ∧
    -- (c2) `[f, z] ↦ [H f, z ξ_f]'`
    (∀ (f : Finset ((B →₀ ℝ) × ℕ)) (z : W), f ∈ gammaP χ m →
      (pf χ f z).image (vmap χ m) = pf (P1T51B.swapC χ) (f.image (P1T51B.H χ m)) (z * P1R25.xiFace cs χ f)) ∧
    -- (c3) a bijection of the faces of the two point models
    Set.BijOn (Finset.image (vmap χ m)) (↑(cpfL cs χ m)) (↑(cpfL cs (P1T51B.swapC χ) m)) ∧
    -- (c4) preserving and reflecting inclusion
    (∀ S ∈ cpfL cs χ m, ∀ T ∈ cpfL cs χ m, (S ⊆ T ↔ S.image (vmap χ m) ⊆ T.image (vmap χ m))) ∧
    -- (c5) `W`-equivariant
    (∀ S ∈ cpfL cs χ m, ∀ w : W,
      (S.image (P1BLK.actVtx cs w)).image (vmap χ m) = (S.image (vmap χ m)).image (P1BLK.actVtx cs w)) ∧
    -- (c6) on positive faces `ξ_f = c_K`
    (∀ f ∈ gammaP χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) → P1R25.xiFace cs χ f = χ.prod false) ∧

    (∀ a, P1L41C.H χ m a = P1T51B.H χ m a) ∧ P1L41C.swapC χ = P1T51B.swapC χ ∧
    (∀ f, P1L41C.xiF χ f = P1R25.xiFace cs χ f)

def UNIT_P1R25S : Prop := R25S

end P1R25S

namespace P1R25SAux

open F1 F16 FUSS P1OF P1R25S

open private pointSign sign_cases xi_square face_label_transport xi_eq_on_positive mapVertex image_pf
  image_subset_iff image_bijOn image_act from Library.Steps.P1r25

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "κ" => P1T51B.swapC χ
local notation "ξ" => P1R25.xiFace cs χ

private theorem eps_eq : eps21 χ = pointSign χ := by
  classical
  funext a
  unfold eps21 pointSign
  by_cases h1 : ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i
  · rw [if_pos h1, if_pos (Or.inl h1)]
  · rw [if_neg h1]
    by_cases h2 : ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j
    · rw [if_pos h2]
      by_cases hk : a.2 = 1
      · rw [if_pos hk, if_neg]
        rintro (h | ⟨_, h⟩)
        exacts [h1 h, h hk]
      · rw [if_neg hk, if_pos (Or.inr ⟨h2, hk⟩)]
    · rw [if_neg h2, if_neg]
      rintro (h | ⟨h, _⟩)
      exacts [h1 h, h2 h]

private theorem vmap_eq (m : ℕ) : vmap χ m = mapVertex χ m := by
  funext v
  unfold vmap
  rw [eps_eq]
  rfl

private theorem eps_pm (a : (B →₀ ℝ) × ℕ) : eps21 χ a = 1 ∨ eps21 χ a = -1 := by
  rw [eps_eq]
  exact sign_cases χ a

private theorem eps_ne (a : (B →₀ ℝ) × ℕ) : eps21 χ a ≠ 0 := by
  rcases eps_pm χ a with h | h <;> rw [h] <;> norm_num

omit [DecidableEq B] [Finite W] in
private theorem eps_ord (a : (B →₀ ℝ) × ℕ) (h1 : ¬ ∃ i, a.1 = -simpleRoot i)
    (h2 : ¬ ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) : eps21 χ a = 1 := by
  classical
  unfold eps21
  rw [if_neg (fun ⟨i, _, h⟩ => h1 ⟨i, h⟩), if_neg h2]

omit [DecidableEq B] [Finite W] in
private theorem invol (f : Finset ((B →₀ ℝ) × ℕ)) (v : B →₀ ℝ) : σ (ξ f) (σ (ξ f) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, xi_square, Glue.geometricRepresentation_one_apply]

private theorem transport {m : ℕ} (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m)
    {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f) :
    lamL κ (P1T51B.H χ m a) = eps21 χ a • σ (ξ f) (lamL χ a) := by
  rw [eps_eq]
  exact face_label_transport χ hm hf ha

omit [DecidableEq B] in
private theorem lam_ne {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : lamL χ a ≠ 0 := by
  classical
  intro h0
  have hx : a.1 ∈ aPos cs := by
    unfold labelsM at ha
    exact (Finset.mem_product.mp (P1FCP.mem_filter_any.mp ha).1).1
  have hz : a.1 = 0 := by
    ext j
    have h := LD1Aux.lam_pair cs χ a.1 j
    change TWU.lamV χ a.1 = 0 at h0
    rw [h0, map_zero, mul_zero] at h
    have he : TWU.epsCol χ j ≠ 0 := by
      cases hj : χ.colour j <;> simp [TWU.epsCol, hj]
    simpa using (mul_eq_zero.mp h.symm).resolve_right he
  have hs : ∀ i : B, (simpleRoot i : B →₀ ℝ) ≠ 0 := fun i => by
    simp [simpleRoot, Finsupp.single_eq_zero]
  rcases (F16.mem_aPos cs _).mp hx with hp | ⟨i, hi⟩
  · obtain ⟨⟨w, i, hw⟩, _⟩ := hp
    rw [hz] at hw
    have h' := congrArg (σ w⁻¹) hw
    rw [← Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
      Glue.geometricRepresentation_one_apply, map_zero] at h'
    exact hs i h'
  · exact hs i (neg_eq_zero.mp (hi ▸ hz))

omit [DecidableEq B] in
private theorem singleton_face {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : {a} ∈ gammaP χ m := by
  classical
  unfold gammaP
  refine P1FCP.mem_filter_any.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha), ?_⟩
  intro x hx y hy hne
  exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hne

omit [DecidableEq B] in
private theorem mem_WF (ψ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (w : W) :
    w ∈ P1C53B.WF cs ψ f ↔ ∀ a ∈ f, σ w (lamL ψ a) = lamL ψ a := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  unfold P1C53B.WF
  rw [P1FCP.mem_filter_any]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [DecidableEq B] in
private theorem WF_span (f : Finset ((B →₀ ℝ) × ℕ)) (w : W) : w ∈ P1C53B.WF cs χ f ↔
    ∀ y ∈ Submodule.span ℝ (lamL χ '' (f : Set ((B →₀ ℝ) × ℕ))), σ w y = y := by
  rw [mem_WF]
  constructor
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact h a ha
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, hx]
  · exact fun h a ha => h _ (Submodule.subset_span ⟨a, ha, rfl⟩)

private theorem WF_conj {m : ℕ} (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) (w : W) :
    w ∈ P1C53B.WF cs κ (f.image (P1T51B.H χ m)) ↔ ξ f * w * ξ f ∈ P1C53B.WF cs χ f := by
  classical
  have key : ∀ a ∈ f, (σ w (lamL κ (P1T51B.H χ m a)) = lamL κ (P1T51B.H χ m a) ↔
      σ (ξ f * w * ξ f) (lamL χ a) = lamL χ a) := by
    intro a ha
    rw [transport χ hm hf ha, map_smul, (smul_right_injective _ (eps_ne χ a)).eq_iff,
      Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply]
    constructor
    · intro h
      rw [h, invol]
    · intro h
      have h' := congrArg (σ (ξ f)) h
      rwa [invol] at h'
  rw [mem_WF, mem_WF, Finset.forall_mem_image]
  exact ⟨fun h a ha => (key a ha).mp (h ha), fun h a ha => (key a ha).mpr (h a ha)⟩

open Classical in
private theorem WF_image {m : ℕ} (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) :
    P1C53B.WF cs κ (f.image (P1T51B.H χ m)) = (P1C53B.WF cs χ f).image (fun w => ξ f * w * ξ f) := by
  have hc : ∀ w : W, ξ f * (ξ f * w * ξ f) * ξ f = w := fun w => by
    have h2 : ξ f * ξ f = 1 := xi_square χ f
    rw [show ξ f * (ξ f * w * ξ f) * ξ f = (ξ f * ξ f) * w * (ξ f * ξ f) by simp only [mul_assoc], h2,
      one_mul, mul_one]
  ext w
  rw [WF_conj χ hm hf, Finset.mem_image]
  constructor
  · exact fun h => ⟨_, h, hc w⟩
  · rintro ⟨v, hv, rfl⟩
    rwa [hc]

omit [DecidableEq B] in
private theorem pf_eq_iff (f : Finset ((B →₀ ℝ) × ℕ)) (z z' : W) :
    pf χ f z = pf χ f z' ↔ z⁻¹ * z' ∈ P1C53B.WF cs χ f := by
  classical
  have key : ∀ a : (B →₀ ℝ) × ℕ, σ (z⁻¹ * z') (lamL χ a) = lamL χ a ↔ σ z (lamL χ a) = σ z' (lamL χ a) := by
    intro a
    rw [Glue.geometricRepresentation_mul_apply]
    constructor
    · intro h
      have h' := congrArg (σ z) h
      rw [← Glue.geometricRepresentation_mul_apply, mul_inv_cancel,
        Glue.geometricRepresentation_one_apply] at h'
      exact h'.symm
    · intro h
      rw [← h, ← Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
        Glue.geometricRepresentation_one_apply]
  rw [mem_WF]
  simp only [key]
  constructor
  · intro h a ha
    have hm : P1FCP.vtxL cs χ z a ∈ pf χ f z := by
      rw [P1FCP.pf_eq]
      exact P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩
    rw [h, P1FCP.pf_eq] at hm
    obtain ⟨b, _, e⟩ := P1FCP.mem_image_any.mp hm
    have hab : b = a := Prod.ext (congrArg FussVtx.root e) (congrArg FussVtx.colour e)
    subst hab
    exact (congrArg FussVtx.pt e).symm
  · intro h
    have he : ∀ a ∈ f, P1FCP.vtxL cs χ z a = P1FCP.vtxL cs χ z' a := fun a ha => by
      unfold P1FCP.vtxL
      rw [h a ha]
    rw [P1FCP.pf_eq, P1FCP.pf_eq]
    ext v
    simp only [P1FCP.mem_image_any]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (he a ha).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, he a ha⟩

open Classical in
private theorem xiF_eq (f : Finset ((B →₀ ℝ) × ℕ)) : P1L41C.xiF χ f = ξ f := by
  classical
  unfold P1L41C.xiF P1R25.xiFace
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, ne_eq]

private theorem r25s : P1R25S.R25S := by
  intro B W _ _ M _ _ cs χ m hm
  refine ⟨eps_pm χ, fun a _ h1 h2 => eps_ord χ a h1 h2, fun f hf a ha => transport χ hm hf ha, ?_,
    fun f w => WF_span χ f w, fun f hf => WF_image χ hm hf, fun f z z' => pf_eq_iff χ f z z', ?_⟩
  · intro ε' h a ha
    have hf := singleton_face χ ha
    have hs := Finset.mem_singleton_self a
    have h1 := h _ hf a hs
    rw [transport χ hm hf hs] at h1
    refine (smul_left_injective ℝ (?_ : CoxeterSystem.geometricRepresentation cs
      (P1R25.xiFace cs χ {a}) (lamL χ a) ≠ 0) h1).symm
    intro h0
    apply lam_ne χ ha
    have h2 := congrArg (CoxeterSystem.geometricRepresentation cs (P1R25.xiFace cs χ {a})) h0
    rwa [invol, map_zero] at h2
  · rw [vmap_eq χ m]
    refine ⟨fun f hf => ?_, fun f z hf => image_pf χ hm hf z, image_bijOn χ hm,
      fun S hS T hT => image_subset_iff χ hm hS hT, fun S _ w => image_act χ m S w,
      fun f _ hp => xi_eq_on_positive χ f hp, fun a => ?_, rfl, fun f => xiF_eq χ f⟩
    swap
    · unfold P1L41C.H P1T51B.H
      rfl
    exact (HXP1T51BAux.halfStep_face_iff χ hm ((HXP1T51BAux.face_iff χ).mp hf).1).mpr hf

end P1R25SAux

theorem P1R25S.unitProof_P1R25S : P1R25S.UNIT_P1R25S := by
  exact P1R25SAux.r25s
