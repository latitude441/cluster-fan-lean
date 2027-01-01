/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C152

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CC

open F1 F16 F18 RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the part used: `corr_J(w)` depends only on the conjugacy class of `w`. -/
def CorrConj : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (t w : Q.G), corrJ Q F (t * w * t⁻¹) = corrJ Q F w

end CC

namespace CCP

open F1 F16 F18 HXRF RHOP DIMC COR152Aux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def Xu (Q : CoxFactor) (u : Q.G) : Set (Q.B →₀ ℝ) := {x | grp Q u x = x ∨ grp Q u x = -x}

/-- conjugating by any `t` carries an odd branch component `C` of `Z` for `u` at `b` to the odd branch
component `t C` of `t Z` for `t u t⁻¹` at `t b`. -/
def PieceT : Prop :=
  ∀ (Q : CoxFactor) (t u : Q.G) (Z C : Set (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ),
    OddAt Q Z C u b → OddAt Q (grp Q t '' Z) (grp Q t '' C) (t * u * t⁻¹) (grp Q t b)

/-- if `α_i` is not orthogonal to `X(u)`, then `Z(s_i u s_i) = s_i Z(u)`. -/
def PieceO : Prop :=
  ∀ (Q : CoxFactor) (i : Q.B) (u : Q.G), simpleRoot i ∉ RP Q (Xu Q u) →
    Zs Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) = grp Q (Q.cs.simple i) '' Zs Q u

/-- if `α_i` is orthogonal to `X(u)`, then `X(s_i u s_i) = X(u)`. -/
def PieceX : Prop :=
  ∀ (Q : CoxFactor) (i : Q.B) (u : Q.G), simpleRoot i ∈ RP Q (Xu Q u) →
    Xu Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) = Xu Q u

/-- if `α_i` is orthogonal to `X(u)`, then `α_i ∈ Z(u)`. -/
def PieceS : Prop :=
  ∀ (Q : CoxFactor) (i : Q.B) (u : Q.G), simpleRoot i ∈ RP Q (Xu Q u) → simpleRoot i ∈ Zs Q u

/-- if `α_i ∈ Z`, then an odd branch component `C` of `Z` for `u` at `b` is one for
`s_i u s_i` at `b`. -/
def PieceD : Prop :=
  ∀ (Q : CoxFactor) (i : Q.B) (u : Q.G) (Z C : Set (Q.B →₀ ℝ)) (b : Q.B →₀ ℝ), simpleRoot i ∈ Z →
    OddAt Q Z C u b → OddAt Q Z C (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) b

theorem img_inv (Q : CoxFactor) (t : Q.G) (Z : Set (Q.B →₀ ℝ)) : grp Q t⁻¹ '' (grp Q t '' Z) = Z := by
  rw [Set.image_image]
  simp only [g_inv_g, Set.image_id']

theorem Zs_eq_of_Xu (Q : CoxFactor) (u u' : Q.G) (h : Xu Q u' = Xu Q u) : Zs Q u' = Zs Q u := by
  have h' : ({x | grp Q u' x = x ∨ grp Q u' x = -x} : Set (Q.B →₀ ℝ)) = {x | grp Q u x = x ∨ grp Q u x = -x} := h
  unfold Zs
  rw [h']

theorem ss_conj (Q : CoxFactor) (i : Q.B) (u : Q.G) :
    Q.cs.simple i * (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) * (Q.cs.simple i)⁻¹ = u := by
  rw [Q.cs.inv_simple]
  simp only [← mul_assoc, Q.cs.simple_mul_simple_self, one_mul]
  rw [mul_assoc, Q.cs.simple_mul_simple_self, mul_one]

theorem bw_simple (hT : PieceT) (hO : PieceO) (hX : PieceX) (hS : PieceS) (hD : PieceD)
    (Q : CoxFactor) (i : Q.B) (u : Q.G) :
    bw Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) = bw Q u := by
  by_cases h : simpleRoot i ∈ RP Q (Xu Q u)
  · have hZ : Zs Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) = Zs Q u := Zs_eq_of_Xu Q _ _ (hX Q i u h)
    have hα : simpleRoot i ∈ Zs Q u := hS Q i u h
    have hc : oddComps Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) = oddComps Q u := by
      ext C
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨b, ?_⟩
        have hb' : OddAt Q (Zs Q u) C (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) b := by rw [← hZ]; exact hb
        have := hD Q i _ (Zs Q u) C b hα hb'
        rwa [ss_conj] at this
      · rintro ⟨b, hb⟩
        refine ⟨b, ?_⟩
        show OddAt Q (Zs Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹)) C _ b
        rw [hZ]
        exact hD Q i u (Zs Q u) C b hα hb
    unfold bw
    rw [hc]
  · have hZ := hO Q i u h
    set s := Q.cs.simple i with hs
    have hc : oddComps Q (s * u * s⁻¹) = (fun C => grp Q s '' C) '' oddComps Q u := by
      ext C'
      constructor
      · rintro ⟨b', hb'⟩
        have hb2 : OddAt Q (grp Q s '' Zs Q u) C' (s * u * s⁻¹) b' := by rw [← hZ]; exact hb'
        have h3 := hT Q s⁻¹ _ _ _ _ hb2
        rw [img_inv] at h3
        have e : s⁻¹ * (s * u * s⁻¹) * s⁻¹⁻¹ = u := by group
        rw [e] at h3
        refine ⟨grp Q s⁻¹ '' C', ⟨_, h3⟩, ?_⟩
        show grp Q s '' (grp Q s⁻¹ '' C') = C'
        have := img_inv Q s⁻¹ C'
        rwa [inv_inv] at this
      · rintro ⟨C, ⟨b, hb⟩, rfl⟩
        refine ⟨grp Q s b, ?_⟩
        show OddAt Q (Zs Q (s * u * s⁻¹)) (grp Q s '' C) (s * u * s⁻¹) (grp Q s b)
        rw [hZ]
        exact hT Q s u _ _ _ hb
    have hinj : Function.Injective (fun C : Set (Q.B →₀ ℝ) => grp Q s '' C) := by
      intro C D hCD
      have := congrArg (fun E => grp Q s⁻¹ '' E) hCD
      simpa only [img_inv] using this
    unfold bw
    rw [hc, Set.ncard_image_of_injective _ hinj]

theorem bw_conj (hT : PieceT) (hO : PieceO) (hX : PieceX) (hS : PieceS) (hD : PieceD)
    (Q : CoxFactor) (t : Q.G) : ∀ u : Q.G, bw Q (t * u * t⁻¹) = bw Q u := by
  refine Q.cs.simple_induction_left (p := fun t => ∀ u : Q.G, bw Q (t * u * t⁻¹) = bw Q u) t ?_ ?_
  · intro u
    simp
  · intro w i ih u
    have e : Q.cs.simple i * w * u * (Q.cs.simple i * w)⁻¹ =
        Q.cs.simple i * (w * u * w⁻¹) * (Q.cs.simple i)⁻¹ := by group
    rw [e, bw_simple hT hO hX hS hD, ih]

/-- the five pieces imply `CC.CorrConj`. -/
theorem unit_of_pieces (hT : PieceT) (hO : PieceO) (hX : PieceX) (hS : PieceS) (hD : PieceD) : CC.CorrConj := by
  intro Q F t w
  unfold corrJ
  rw [bw_conj hT hO hX hS hD Q t w]

end CCP

namespace CCP

open F1 F16 F18 HXRF RHOP DIMC COR152Aux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem bf_comm (Q : CoxFactor) (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x :=
  F16.Glue.geometricForm_comm x y

theorem bf_g (Q : CoxFactor) (t : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q t x) (grp Q t y) = bf Q x y :=
  F16.Glue.geometricForm_geometricRepresentation Q.cs t x y

theorem g_simple (Q : CoxFactor) (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x - (2 * bf Q (simpleRoot i) x) • simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_apply Q.cs i x

theorem g_ss (Q : CoxFactor) (i : Q.B) (x : Q.B →₀ ℝ) : grp Q (Q.cs.simple i) (grp Q (Q.cs.simple i) x) = x := by
  rw [← g_mul, Q.cs.simple_mul_simple_self, g_one]

theorem bf_sub_r (Q : CoxFactor) (x y z : Q.B →₀ ℝ) : bf Q x (y - z) = bf Q x y - bf Q x z := by
  unfold bf; exact LinearMap.map_sub _ y z

theorem bf_smul_r (Q : CoxFactor) (x y : Q.B →₀ ℝ) (c : ℝ) : bf Q x (c • y) = c * bf Q x y := by
  unfold bf; rw [LinearMap.map_smul, smul_eq_mul]

theorem g_inj (Q : CoxFactor) (t : Q.G) : Function.Injective (grp Q t) := by
  intro x y h
  have := congrArg (grp Q t⁻¹) h
  rwa [g_inv_g, g_inv_g] at this

theorem g_fix_of_orth (Q : CoxFactor) (i : Q.B) (x : Q.B →₀ ℝ) (h : bf Q (simpleRoot i) x = 0) :
    grp Q (Q.cs.simple i) x = x := by
  rw [g_simple, h]; simp

end CCP

namespace CCP

open F1 F16 F18 HXRF RHOP DIMC COR152Aux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem pieceX : PieceX := by
  intro Q i u h
  have hfix : ∀ y ∈ Xu Q u, grp Q (Q.cs.simple i) y = y := fun y hy => g_fix_of_orth Q i y (h.2 y hy)
  ext x
  show (grp Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) x = x ∨ grp Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹) x = -x) ↔
    (grp Q u x = x ∨ grp Q u x = -x)
  simp only [g_conj]
  rw [Q.cs.inv_simple]
  constructor
  · intro hx
    have hu : grp Q u (grp Q (Q.cs.simple i) x) = grp Q (Q.cs.simple i) x ∨
        grp Q u (grp Q (Q.cs.simple i) x) = -(grp Q (Q.cs.simple i) x) := by
      rcases hx with hx | hx
      · left; have := congrArg (grp Q (Q.cs.simple i)) hx; rwa [g_ss] at this
      · right; have := congrArg (grp Q (Q.cs.simple i)) hx; rwa [g_ss, map_neg] at this
    have hyy := hfix _ hu
    rw [g_ss] at hyy
    rw [← hyy] at hu
    exact hu
  · intro hx
    have hxx := hfix x hx
    rw [hxx]
    rcases hx with hx | hx
    · left; rw [hx, hxx]
    · right; rw [hx, map_neg, hxx]

end CCP

namespace CCP

open F1 F16 F18 HXRF RHOP DIMC COR152Aux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem pieceD : PieceD := by
  intro Q i u Z C b hαZ hodd
  obtain ⟨hshape, v, hv1, hv2⟩ := hodd
  refine ⟨hshape, Q.cs.simple i * v * (Q.cs.simple i)⁻¹, ?_, ?_⟩
  · intro x hx
    rw [Q.cs.inv_simple, g_mul, g_mul]
    by_cases hαC : simpleRoot i ∈ C
    · have h0 : bf Q (simpleRoot i) x = 0 := hx _ hαC
      rw [g_fix_of_orth Q i x h0, hv1 x hx, g_fix_of_orth Q i x h0]
    · have horth : ∀ c ∈ C, bf Q c (simpleRoot i) = 0 := by
        intro c hc
        by_contra hne
        exact hαC (hshape.1.2.2.1 c hc _ hαZ ⟨fun e => hαC (e ▸ hc), hne⟩)
      have hx' : ∀ c ∈ C, bf Q c (grp Q (Q.cs.simple i) x) = 0 := by
        intro c hc
        rw [g_simple, bf_sub_r, bf_smul_r, hx c hc, horth c hc]; ring
      rw [hv1 _ hx', g_ss]
  · intro c hc
    rw [Q.cs.inv_simple, g_mul, g_mul, g_mul, g_mul]
    congr 1
    by_cases hαC : simpleRoot i ∈ C
    · rw [g_simple, map_sub, map_sub, map_smul, map_smul, hv2 c hc, hv2 _ hαC]
    · have h0 : bf Q (simpleRoot i) c = 0 := by
        rw [bf_comm]
        by_contra hne
        exact hαC (hshape.1.2.2.1 c hc _ hαZ ⟨fun e => hαC (e ▸ hc), hne⟩)
      rw [g_fix_of_orth Q i c h0, hv2 c hc]

end CCP

namespace CCP

open F1 F16 F18 HXRF RHOP DIMC COR152Aux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem img_inv' (Q : CoxFactor) (t : Q.G) (Z : Set (Q.B →₀ ℝ)) : grp Q t '' (grp Q t⁻¹ '' Z) = Z := by
  rw [Set.image_image]
  simp only [g_g_inv, Set.image_id']

theorem Jn_g (Q : CoxFactor) (t : Q.G) (x y : Q.B →₀ ℝ) : Jn Q (grp Q t x) (grp Q t y) ↔ Jn Q x y := by
  unfold Jn
  rw [bf_g, (g_inj Q t).ne_iff]

theorem compS_g (Q : CoxFactor) (t : Q.G) (Z C : Set (Q.B →₀ ℝ)) (h : IsCompS Q Z C) :
    IsCompS Q (grp Q t '' Z) (grp Q t '' C) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Set.image_mono h1, h2.image _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hj
    exact ⟨y, h3 x hx y hy ((Jn_g Q t x y).1 hj), rfl⟩
  · intro D hD hne hcl
    have hD0 : grp Q t⁻¹ '' D ⊆ C := by
      rintro _ ⟨d, hd, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hD hd
      rwa [g_inv_g]
    have hcl0 : ∀ x ∈ grp Q t⁻¹ '' D, ∀ y ∈ C, Jn Q x y → y ∈ grp Q t⁻¹ '' D := by
      rintro _ ⟨d, hd, rfl⟩ y hy hj
      refine ⟨grp Q t y, hcl d hd _ ⟨y, hy, rfl⟩ ?_, g_inv_g Q t y⟩
      have := (Jn_g Q t (grp Q t⁻¹ d) y).2 hj
      rwa [g_g_inv] at this
    have := h4 _ hD0 (hne.image _) hcl0
    rw [← this, img_inv']

theorem compS_g_iff (Q : CoxFactor) (t : Q.G) (Z C : Set (Q.B →₀ ℝ)) :
    IsCompS Q (grp Q t '' Z) C ↔ IsCompS Q Z (grp Q t⁻¹ '' C) := by
  constructor
  · intro h
    have := compS_g Q t⁻¹ _ _ h
    rwa [img_inv] at this
  · intro h
    have := compS_g Q t _ _ h
    rwa [img_inv'] at this

theorem pieceT : PieceT := by
  intro Q t u Z C b hodd
  obtain ⟨⟨hc, hb, h3, hodd'⟩, v, hv1, hv2⟩ := hodd
  refine ⟨⟨compS_g Q t Z C hc, ⟨b, hb, rfl⟩, ?_, ?_⟩, t * v * t⁻¹, ?_, ?_⟩
  · have e : {y | y ∈ grp Q t '' C ∧ Jn Q (grp Q t b) y} = grp Q t '' {y | y ∈ C ∧ Jn Q b y} := by
      ext y
      constructor
      · rintro ⟨⟨c, hc', rfl⟩, hj⟩
        exact ⟨c, ⟨hc', (Jn_g Q t b c).1 hj⟩, rfl⟩
      · rintro ⟨c, ⟨hc', hj⟩, rfl⟩
        exact ⟨⟨c, hc', rfl⟩, (Jn_g Q t b c).2 hj⟩
    rw [e, Set.ncard_image_of_injective _ (g_inj Q t)]
    exact h3
  · intro D hD
    have e : grp Q t '' C \ {grp Q t b} = grp Q t '' (C \ {b}) := by
      rw [Set.image_sdiff (g_inj Q t), Set.image_singleton]
    rw [e, compS_g_iff] at hD
    have := hodd' _ hD
    rwa [Set.ncard_image_of_injective _ (g_inj Q t⁻¹)] at this
  · intro x hx
    rw [g_mul, g_mul]
    have hx' : ∀ c ∈ C, bf Q c (grp Q t⁻¹ x) = 0 := by
      intro c hc'
      have := hx (grp Q t c) ⟨c, hc', rfl⟩
      rw [← bf_g Q t, g_g_inv]
      exact this
    rw [hv1 _ hx', g_g_inv]
  · rintro _ ⟨c, hc', rfl⟩
    rw [g_conj, g_conj, g_inv_g, hv2 c hc']

end CCP

namespace CCP

open F1 F16 F18 HXRF RHOP DIMC COR152Aux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- A positive root that vanishes off `i` is `α_i`. -/
theorem pos_eq_simple (Q : CoxFactor) (i : Q.B) (γ : Q.B →₀ ℝ) (hγ : IsPosRoot Q γ) (h0 : ∀ j, j ≠ i → γ j = 0) :
    γ = simpleRoot i :=
  F19.Glue.eq_simpleRoot_of_support Q.cs hγ.1 hγ.2 i h0

theorem simple_apply (Q : CoxFactor) (i j : Q.B) : (simpleRoot i : Q.B →₀ ℝ) j = if i = j then 1 else 0 := by
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem pieceS : PieceS := by
  intro Q i u h
  classical
  set R := RP Q (Xu Q u) with hR
  set φ : (Q.B →₀ ℝ) → ℝ := fun y => ∑ j ∈ Finset.univ.erase i, y j with hφ
  have hpos : simpleRoot i ∈ PS Q 1 R := by
    refine ⟨h, ?_⟩
    rw [inv_one, g_one]
    refine ⟨h.1, fun j => ?_⟩
    rw [simple_apply]
    split_ifs <;> norm_num
  refine ⟨hpos, ?_⟩
  intro hspan
  -- every element y of the cone has nonnegative coordinates, and φ y = 0 forces y = 0
  have key : ∀ y ∈ Submodule.span NNReal (PS Q 1 R \ {simpleRoot i}), (∀ j, 0 ≤ y j) ∧ (φ y = 0 → y = 0) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨hxR, hxp⟩, hne⟩ := hx
      rw [inv_one, g_one] at hxp
      refine ⟨hxp.2, fun h0 => ?_⟩
      exfalso
      apply hne
      apply pos_eq_simple Q i x hxp
      intro j hj
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hxp.2 k)).1 h0
      exact hs j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    | zero => exact ⟨fun j => le_refl _, fun _ => rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨fun j => ?_, fun h0 => ?_⟩
      · rw [Finsupp.add_apply]; exact add_nonneg (hx.1 j) (hy.1 j)
      · have hxn : 0 ≤ φ x := Finset.sum_nonneg (fun k _ => hx.1 k)
        have hyn : 0 ≤ φ y := Finset.sum_nonneg (fun k _ => hy.1 k)
        have hsum : φ (x + y) = φ x + φ y := by
          simp only [hφ, Finsupp.add_apply, Finset.sum_add_distrib]
        rw [hsum] at h0
        rw [hx.2 (by linarith), hy.2 (by linarith), add_zero]
    | smul a x _ hx =>
      refine ⟨fun j => ?_, fun h0 => ?_⟩
      · rw [Finsupp.smul_apply, NNReal.smul_def, smul_eq_mul]; exact mul_nonneg a.2 (hx.1 j)
      · have hsm : φ (a • x) = (a : ℝ) * φ x := by
          simp only [hφ, Finsupp.smul_apply, NNReal.smul_def, smul_eq_mul, Finset.mul_sum]
        rw [hsm] at h0
        rcases mul_eq_zero.1 h0 with ha | ha
        · have : a = 0 := by exact_mod_cast ha
          rw [this, zero_smul]
        · rw [hx.2 ha, smul_zero]
  have hz := (key _ hspan).2 (by
    simp only [hφ]
    apply Finset.sum_eq_zero
    intro j hj
    rw [simple_apply, if_neg (Ne.symm (Finset.ne_of_mem_erase hj))])
  exact F16.Glue.simpleRoot_ne_zero i hz

end CCP

namespace CCP

open F1 F16 F18 HXRF RHOP DIMC COR152Aux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem mem_img (Q : CoxFactor) (t : Q.G) (S : Set (Q.B →₀ ℝ)) (x : Q.B →₀ ℝ) :
    x ∈ grp Q t '' S ↔ grp Q t⁻¹ x ∈ S :=
  ⟨by rintro ⟨y, hy, rfl⟩; rwa [g_inv_g], fun h => ⟨_, h, g_g_inv Q t x⟩⟩

theorem g_roots (Q : CoxFactor) (t : Q.G) (x : Q.B →₀ ℝ) : grp Q t x ∈ roots Q.cs ↔ x ∈ roots Q.cs := by
  constructor
  · intro h
    have := F16.Glue.geometricRepresentation_mem_roots Q.cs t⁻¹ h
    change grp Q t⁻¹ (grp Q t x) ∈ roots Q.cs at this
    rwa [g_inv_g] at this
  · intro h
    exact F16.Glue.geometricRepresentation_mem_roots Q.cs t h

/-- `X(t u t⁻¹) = t X(u)`. -/
theorem Xu_conj (Q : CoxFactor) (t u : Q.G) : Xu Q (t * u * t⁻¹) = grp Q t '' Xu Q u := by
  ext x
  rw [mem_img]
  show (grp Q (t * u * t⁻¹) x = x ∨ grp Q (t * u * t⁻¹) x = -x) ↔
    (grp Q u (grp Q t⁻¹ x) = grp Q t⁻¹ x ∨ grp Q u (grp Q t⁻¹ x) = -(grp Q t⁻¹ x))
  rw [g_conj]
  constructor
  · rintro (h | h)
    · left; have := congrArg (grp Q t⁻¹) h; rwa [g_inv_g] at this
    · right; have := congrArg (grp Q t⁻¹) h; rwa [g_inv_g, map_neg] at this
  · rintro (h | h)
    · left; rw [h, g_g_inv]
    · right; rw [h, map_neg, g_g_inv]

/-- `R(t X) = t R(X)`. -/
theorem RP_img (Q : CoxFactor) (t : Q.G) (X : Set (Q.B →₀ ℝ)) : RP Q (grp Q t '' X) = grp Q t '' RP Q X := by
  ext g
  rw [mem_img]
  show (g ∈ roots Q.cs ∧ ∀ x ∈ grp Q t '' X, bf Q g x = 0) ↔
    (grp Q t⁻¹ g ∈ roots Q.cs ∧ ∀ x ∈ X, bf Q (grp Q t⁻¹ g) x = 0)
  have hb : ∀ x, bf Q (grp Q t⁻¹ g) x = bf Q g (grp Q t x) := by
    intro x
    rw [← bf_g Q t, g_g_inv]
  rw [g_roots, Set.forall_mem_image]
  simp only [hb]

theorem neg_simple_not_mem (Q : CoxFactor) (i : Q.B) (X : Set (Q.B →₀ ℝ)) (h : simpleRoot i ∉ RP Q X) :
    -simpleRoot i ∉ RP Q X := by
  intro hn
  apply h
  refine ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).1 hn.1, fun x hx => ?_⟩
  have := hn.2 x hx
  unfold bf at this ⊢
  rw [LinearMap.map_neg₂, neg_eq_zero] at this
  exact this

/-- `s_i` permutes the positive roots other than `α_i`. -/
theorem pos_swap (Q : CoxFactor) (i : Q.B) (γ : Q.B →₀ ℝ) (hγ : γ ∈ roots Q.cs) (h1 : γ ≠ simpleRoot i)
    (h2 : γ ≠ -simpleRoot i) : IsPosRoot Q (grp Q (Q.cs.simple i) γ) ↔ IsPosRoot Q γ := by
  constructor
  · intro hp
    have hne : grp Q (Q.cs.simple i) γ ≠ simpleRoot i := by
      intro e
      apply h2
      have := congrArg (grp Q (Q.cs.simple i)) e
      rw [g_ss] at this
      rw [this]
      exact F16.Glue.geometricRepresentation_simple_simpleRoot Q.cs i
    have := (F19.Glue.simple_apply_mem_positiveRoots Q.cs i hp hne).1
    change grp Q (Q.cs.simple i) (grp Q (Q.cs.simple i) γ) ∈ F19.positiveRoots Q.cs at this
    rw [g_ss] at this
    exact this
  · intro hp
    exact (F19.Glue.simple_apply_mem_positiveRoots Q.cs i hp h1).1

/-- if `α_i ∉ R = R(X)`, then the positive part of `s_i R` is `s_i` of the positive part of `R`. -/
theorem PS_img (Q : CoxFactor) (i : Q.B) (X : Set (Q.B →₀ ℝ)) (h : simpleRoot i ∉ RP Q X) :
    PS Q 1 (grp Q (Q.cs.simple i) '' RP Q X) = grp Q (Q.cs.simple i) '' PS Q 1 (RP Q X) := by
  ext y
  rw [mem_img]
  show (y ∈ grp Q (Q.cs.simple i) '' RP Q X ∧ IsPosRoot Q (grp Q 1⁻¹ y)) ↔
    (grp Q (Q.cs.simple i)⁻¹ y ∈ RP Q X ∧ IsPosRoot Q (grp Q 1⁻¹ (grp Q (Q.cs.simple i)⁻¹ y)))
  rw [mem_img, inv_one, g_one, g_one]
  constructor
  · rintro ⟨hy, hp⟩
    refine ⟨hy, ?_⟩
    rw [Q.cs.inv_simple] at hy ⊢
    have h1 : grp Q (Q.cs.simple i) y ≠ simpleRoot i := fun e => h (e ▸ hy)
    have h2 : grp Q (Q.cs.simple i) y ≠ -simpleRoot i := fun e => neg_simple_not_mem Q i X h (e ▸ hy)
    exact (pos_swap Q i _ hy.1 h1 h2).1 (by rw [g_ss]; exact hp)
  · rintro ⟨hy, hp⟩
    refine ⟨hy, ?_⟩
    rw [Q.cs.inv_simple] at hy hp
    have h1 : grp Q (Q.cs.simple i) y ≠ simpleRoot i := fun e => h (e ▸ hy)
    have h2 : grp Q (Q.cs.simple i) y ≠ -simpleRoot i := fun e => neg_simple_not_mem Q i X h (e ▸ hy)
    have := (pos_swap Q i _ hy.1 h1 h2).2 hp
    rwa [g_ss] at this

theorem span_g (Q : CoxFactor) (t : Q.G) (S : Set (Q.B →₀ ℝ)) (y : Q.B →₀ ℝ)
    (hy : y ∈ Submodule.span NNReal S) : grp Q t y ∈ Submodule.span NNReal (grp Q t '' S) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [NNReal.smul_def, map_smul, ← NNReal.smul_def]
    exact Submodule.smul_mem _ a hx

/-- `Smp (t P) = t Smp P`. -/
theorem Smp_img (Q : CoxFactor) (t : Q.G) (P : Set (Q.B →₀ ℝ)) : Smp Q (grp Q t '' P) = grp Q t '' Smp Q P := by
  have hsd : ∀ a, grp Q t '' P \ {grp Q t a} = grp Q t '' (P \ {a}) := by
    intro a
    rw [Set.image_sdiff (g_inj Q t), Set.image_singleton]
  ext a
  constructor
  · rintro ⟨⟨a0, ha0, rfl⟩, hns⟩
    refine ⟨a0, ⟨ha0, fun hsp => hns ?_⟩, rfl⟩
    rw [hsd]
    exact span_g Q t _ _ hsp
  · rintro ⟨a0, ⟨ha0, hns⟩, rfl⟩
    refine ⟨⟨a0, ha0, rfl⟩, fun hsp => hns ?_⟩
    rw [hsd] at hsp
    have := span_g Q t⁻¹ _ _ hsp
    rwa [g_inv_g, img_inv] at this

theorem pieceO : PieceO := by
  intro Q i u h
  show Smp Q (PS Q 1 (RP Q (Xu Q (Q.cs.simple i * u * (Q.cs.simple i)⁻¹)))) =
    grp Q (Q.cs.simple i) '' Smp Q (PS Q 1 (RP Q (Xu Q u)))
  rw [Xu_conj, RP_img, PS_img Q i _ h, Smp_img]

end CCP

open F1 F16 F18 RHOP in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem CC.unitProof_CC : CC.CorrConj := by
  exact CCP.unit_of_pieces CCP.pieceT CCP.pieceO CCP.pieceX CCP.pieceS CCP.pieceD
