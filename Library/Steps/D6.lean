/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D5
public import Library.Steps.G5
public import Library.Steps.G3a
public import Library.Steps.G3c1
public import Library.Steps.F4b
public import Library.Steps.W6

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace D6

open F26

/-- Lemma 11.6 (orientation of the simple roots at a face), for every finite Coxeter group `W`
(irreducible or not), every colouring `χ` and both orders of the pair `(J, J')` (`J` = the colour class `e`): -/
def UNIT_D6 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool), ∀ S ∈ F16.gammaC (Glue.toF16 χ),
      D5.Oriented (Glue.toF16 χ) e (G5.PiS χ e S)

end D6

namespace HXD6Aux

open F26

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the claim of Lemma 11.6 for the face `S`. -/
def Good6 (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Prop :=
  D5.Oriented (Glue.toF16 χ) e (G5.PiS χ e S)

/-- the induction hypothesis on the rank. -/
def IHrank6 (n : ℕ) : Prop :=
  ∀ (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e' : Bool) (S' : Finset (B' →₀ ℝ)),
      Fintype.card B' < n → S' ∈ F16.gammaC (Glue.toF16 χ') → Good6 χ' e' S'

/-- the indecomposable elements of a set `P` of vectors: `γ ∈ P` that is no combination with coefficients `≥ 0` of
elements of `P` other than `γ`. -/
def IndSet {V : Type} [AddCommGroup V] [Module ℝ V] (P : Set V) : Set V :=
  {γ | γ ∈ P ∧ ¬ ∃ (T : Finset V) (c : V → ℝ), (∀ β ∈ T, β ∈ P ∧ β ≠ γ ∧ 0 ≤ c β) ∧ γ = ∑ β ∈ T, c β • β}

/-- the positive roots of `Φ_S`. -/
def posP (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {β | β ∈ G3.PhiS χ e S ∧ β ∈ positiveRoots cs}

theorem PiS_eq (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    G5.PiS χ e S = IndSet (posP χ e S) := by
  ext γ
  simp only [G5.PiS, IndSet, posP, Set.mem_setOf_eq, and_assoc]

theorem ind_image {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (f : V →ₗ[ℝ] V') (hf : Function.Injective f) (P : Set V) :
    IndSet (f '' P) = f '' IndSet P := by
  classical
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hnd⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rintro ⟨T, c, hT, hsum⟩
    apply hnd
    refine ⟨T.image f, fun β => c (Function.invFun f β), ?_, ?_⟩
    · intro β hβ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hβ
      obtain ⟨h1, h2, h3⟩ := hT t ht
      refine ⟨⟨t, h1, rfl⟩, fun h => h2 (hf h), ?_⟩
      show 0 ≤ c (Function.invFun f (f t))
      rw [Function.leftInverse_invFun hf]; exact h3
    · rw [Finset.sum_image (fun a _ b _ h => hf h), hsum, map_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      show f (c t • t) = c (Function.invFun f (f t)) • f t
      rw [map_smul, Function.leftInverse_invFun hf]
  · rintro ⟨x, ⟨hx, hnd⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨T, c, hT, hsum⟩
    apply hnd
    have hT' : ∀ t ∈ T, ∃ p ∈ P, f p = t := fun t ht => (hT t ht).1
    have hinv : ∀ t ∈ T, f (Function.invFun f t) = t := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := hT' t ht
      rw [Function.leftInverse_invFun hf]
    refine ⟨T.image (Function.invFun f), fun β => c (f β), ?_, ?_⟩
    · intro β hβ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hβ
      obtain ⟨h1, h2, h3⟩ := hT t ht
      obtain ⟨p, hp, rfl⟩ := h1
      rw [Function.leftInverse_invFun hf]
      exact ⟨hp, fun h => h2 (by rw [h]), h3⟩
    · apply hf
      rw [Finset.sum_image (fun a ha b hb h => by rw [← hinv a ha, ← hinv b hb, h]), map_sum, hsum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      show c t • t = f (c (f (Function.invFun f t)) • Function.invFun f t)
      rw [map_smul, hinv t ht]

theorem simple_mem_pos (i : B) : F16.simpleRoot i ∈ positiveRoots cs :=
  ⟨F26.Glue.simpleRoot_mem_roots cs i, fun k => by
    classical
    unfold F16.simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num⟩

theorem simple_inj : Function.Injective (F16.simpleRoot : B → B →₀ ℝ) := fun a b h => by
  have := congrArg (fun v : B →₀ ℝ => v a) h
  simp only [F16.simpleRoot, Finsupp.single_apply] at this
  by_contra hab
  simp [hab] at this

theorem formP_simple_nonpos {k l : B} (h : k ≠ l) :
    E1.formP M (F16.simpleRoot k) (F16.simpleRoot l) ≤ 0 := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hm : M k l ≠ 1 := M.off_diagonal k l h
  have hc : 0 ≤ Real.cos (Real.pi / (M k l : ℝ)) := by
    rcases Nat.lt_or_ge (M k l) 2 with h2 | h2
    · have h0 : M k l = 0 := by omega
      simp [h0]
    · apply Real.cos_nonneg_of_mem_Icc
      have hpos : 0 ≤ Real.pi / (M k l : ℝ) := by positivity
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h2)
  linarith

theorem pi_empty_simple (χ : Bicolouring cs) (e : Bool) {x : B →₀ ℝ} (hx : x ∈ G5.PiS χ e ∅) :
    ∃ k, x = F16.simpleRoot k := by
  classical
  by_contra hne
  push_neg at hne
  rw [PiS_eq] at hx
  obtain ⟨hxm, hnd⟩ := hx
  apply hnd
  have hc : ∀ k' : B, (∑ k, if F16.simpleRoot k = F16.simpleRoot k' then x k else 0) = x k' := by
    intro k'; simp [simple_inj.eq_iff]
  refine ⟨Finset.univ.image F16.simpleRoot, fun β => ∑ k, if F16.simpleRoot k = β then x k else 0, ?_, ?_⟩
  · intro β hβ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hβ
    beta_reduce
    rw [hc]
    exact ⟨⟨⟨F26.Glue.simpleRoot_mem_roots cs k, fun b hb => (Finset.notMem_empty b hb).elim⟩,
      simple_mem_pos k⟩, (hne k).symm, hxm.2.2 k⟩
  · rw [Finset.sum_image (fun a _ b _ h => simple_inj h)]
    simp only [hc]
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [F16.simpleRoot]

theorem case2 (χ : Bicolouring cs) (e : Bool) : Good6 χ e ∅ := by
  intro x hx y hy hxy
  obtain ⟨k, rfl⟩ := pi_empty_simple χ e hx
  obtain ⟨l, rfl⟩ := pi_empty_simple χ e hy
  have hkl : k ≠ l := fun h => hxy (by rw [h])
  obtain ⟨-, -, hA, -, -, hb1, -, hb3, -, -, -, -, -, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hnp := formP_simple_nonpos (M := M) hkl
  have hnp' := formP_simple_nonpos (M := M) hkl.symm
  have hz : ∀ a b : B, a ≠ b → F16.simpleRoot b a = 0 := by
    intro a b hab
    simp [F16.simpleRoot, Finsupp.single_apply, hab]
  have hA1 := hA (F16.simpleRoot k) (F16.simpleRoot l)
  rcases Bool.eq_false_or_eq_true (decide ((Glue.toF16 χ).colour k = !e)) with hc | hc
  · have hck : (Glue.toF16 χ).colour k = !e := by simpa using hc
    have h0 : E1.Eform (Glue.toF16 χ) e (F16.simpleRoot k) (F16.simpleRoot l) = 0 := by
      rw [hb1 k _ hck]; exact hz k l hkl
    refine ⟨by rw [h0], ?_, Or.inl h0⟩
    linarith
  · have hck : ¬ (Glue.toF16 χ).colour k = !e := by simpa using hc
    have hck2 : (Glue.toF16 χ).colour k = e := by
      cases h1 : (Glue.toF16 χ).colour k <;> cases e <;> simp_all
    have h0 : E1.Eform (Glue.toF16 χ) e (F16.simpleRoot l) (F16.simpleRoot k) = 0 := by
      rw [hb3 k _ hck2]; exact hz k l hkl
    refine ⟨?_, by rw [h0], Or.inr h0⟩
    linarith

section Restr

variable {B' W' : Type} [Fintype B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'}
  {χ : Bicolouring cs} {i : B} {χ' : Bicolouring cs'} {ι : B' → B}

theorem posP_TT (hP : HXG3C1Aux.Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) :
    posP χ e (HXG3C1Aux.TT i ι S') = (Finsupp.lmapDomain ℝ ℝ ι) '' posP χ' e S' := by
  ext γ
  constructor
  · rintro ⟨hΦ, hpos⟩
    have hγi : γ i = 0 := by
      have := hΦ.2 (-F16.simpleRoot i) (Finset.mem_insert_self _ _)
      exact (HXG3C1Aux.pair_neg_simple χ e i γ).1 this
    obtain ⟨β', hβ', hβm⟩ := HXG3C1Aux.pos_lift hP hpos hγi
    refine ⟨β', ⟨?_, hβ'⟩, by simpa using hβm⟩
    rw [HXG3C1Aux.mem_Phi_iff hP e S' hβ', hβm]
    exact hΦ
  · rintro ⟨β', ⟨hΦ', hpos'⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have := (HXG3C1Aux.mem_Phi_iff hP e S' hpos').1 hΦ'
      simpa using this
    · simpa using HXG3C1Aux.pos_map hP hpos'

theorem pi_TT (hP : HXG3C1Aux.Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) {x : B →₀ ℝ}
    (hx : x ∈ G5.PiS χ e (HXG3C1Aux.TT i ι S')) : ∃ x' ∈ G5.PiS χ' e S', Finsupp.mapDomain ι x' = x := by
  rw [PiS_eq, posP_TT hP, ind_image _ (Finsupp.mapDomain_injective hP.inj)] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  exact ⟨x', by rw [PiS_eq]; exact hx', by simp⟩

end Restr

theorem case1 (n : ℕ) (IH : IHrank6 n) (hn : Fintype.card B = n) (χ : Bicolouring cs) (e : Bool)
    (S : Finset (B →₀ ℝ)) (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hneg : ∃ i, -F16.simpleRoot i ∈ S) :
    Good6 χ e S := by
  classical
  obtain ⟨i, hi⟩ := hneg
  let K : Set B := {k | k ≠ i}
  let cs' := F13.Para.paraSystem cs K
  have hcomm : ∀ k l : K, χ.colour k.1 = χ.colour l.1 → Commute (cs'.simple k) (cs'.simple l) := by
    intro k l hkl
    have hc := (χ.comm k.1 l.1 hkl).eq
    show cs'.simple k * cs'.simple l = cs'.simple l * cs'.simple k
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple, F13.Para.paraSystem_simple]
    exact hc
  let χ' : F26.Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
  have hP : HXG3C1Aux.Pres χ i χ' (Subtype.val : K → B) :=
    ⟨Subtype.val_injective, fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩,
      fun k l => rfl, fun k => rfl⟩
  have hcard := HXG3C1Aux.card_eq hP
  obtain ⟨S', hS'c, hTeq⟩ := (HXG3C1Aux.e4c_iff hP S).1 ⟨hS, hi⟩
  subst hTeq
  have hIHS : Good6 χ' e S' :=
    IH K (F13.parabolic cs K) (F13.restrictMatrix M K) cs' χ' e S' (by omega) hS'c
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := pi_TT hP e S' hx
  obtain ⟨y', hy', rfl⟩ := pi_TT hP e S' hy
  have hne : x' ≠ y' := fun h => hxy (by rw [h])
  have := hIHS x' hx' y' hy' hne
  rw [HXG3C1Aux.eform_map hP e x' y', HXG3C1Aux.eform_map hP e y' x'] at this
  exact this

section ReflL

open Classical

theorem rf_apply (cs' : CoxeterSystem M W) (a : B) (y : B →₀ ℝ) :
    D2.refl M (F16.simpleRoot a) y = y - E1.formP M y (F16.simpleRoot a) • F16.simpleRoot a :=
  HXD5Aux.refl_apply (cs := cs') (F26.Glue.simpleRoot_mem_roots cs' a) y

theorem rf_self (cs' : CoxeterSystem M W) (a : B) :
    D2.refl M (F16.simpleRoot a) (F16.simpleRoot a) = -F16.simpleRoot a := by
  rw [rf_apply cs', HXE1Aux.G_self (M := M), two_smul]; abel

theorem rf_inv (cs' : CoxeterSystem M W) (a : B) (y : B →₀ ℝ) :
    D2.refl M (F16.simpleRoot a) (D2.refl M (F16.simpleRoot a) y) = y := by
  rw [rf_apply cs' a (D2.refl M (F16.simpleRoot a) y), rf_apply cs' a y, HXF4BAux.formP_sub_smul,
    HXE1Aux.G_self (M := M)]
  module

theorem rf_comm (cs' : CoxeterSystem M W) (a b : B) (hab : E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0)
    (y : B →₀ ℝ) :
    D2.refl M (F16.simpleRoot a) (D2.refl M (F16.simpleRoot b) y) =
      D2.refl M (F16.simpleRoot b) (D2.refl M (F16.simpleRoot a) y) := by
  have hba : E1.formP M (F16.simpleRoot b) (F16.simpleRoot a) = 0 := by rw [HXE1Aux.fsymm]; exact hab
  rw [rf_apply cs' a, rf_apply cs' b, rf_apply cs' a, rf_apply cs' b, HXF4BAux.formP_sub_smul,
    HXF4BAux.formP_sub_smul, hab, hba]
  module

theorem rf_root (cs' : CoxeterSystem M W) (a : B) {z : B →₀ ℝ} (hz : z ∈ F16.roots cs') :
    D2.refl M (F16.simpleRoot a) z ∈ F16.roots cs' := by
  have h : D2.refl M (F16.simpleRoot a) z = F26.CoxeterSystem.geometricRepresentation cs' (cs'.simple a) z := by
    rw [rf_apply cs' a z, F26.Glue.geometricRepresentation_simple_apply]
    have hc := F26.Glue.geometricForm_comm (M := M) (F16.simpleRoot a) z
    unfold E1.formP
    exact congrArg (fun r => z - (2 * r) • F16.simpleRoot a) hc.symm
  rw [h]
  exact F26.Glue.geometricRepresentation_mem_roots cs' (cs'.simple a) hz

theorem rf_pos (cs' : CoxeterSystem M W) (a : B) {z : B →₀ ℝ} (hz : z ∈ positiveRoots cs')
    (hne : z ≠ F16.simpleRoot a) : D2.refl M (F16.simpleRoot a) z ∈ positiveRoots cs' := by
  have hroot := rf_root cs' a hz.1
  refine ⟨hroot, ?_⟩
  rcases (F26.Glue.root_nonneg_or_nonpos cs' _ hroot).1 with h | h
  · exact h
  · exfalso
    have hzk : ∀ k, k ≠ a → z k = 0 := by
      intro k hk
      have h1 := h k
      rw [rf_apply cs' a z] at h1
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, F16.simpleRoot, Finsupp.single_apply] at h1
      have h2 := hz.2 k
      simp [Ne.symm hk] at h1
      linarith
    have hz' : z = z a • F16.simpleRoot a := by
      ext k
      by_cases hk : k = a
      · subst hk; simp [F16.simpleRoot]
      · simp [F16.simpleRoot, Finsupp.single_apply, hk, hzk k hk]
    have hn := HXD5Aux.formP_root hz.1
    rw [hz'] at hn
    have h3 : E1.formP M (z a • F16.simpleRoot a) (z a • F16.simpleRoot a) = z a * z a * 2 := by
      simp only [← HXF4BAux.Gf_apply M, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [HXF4BAux.Gf_apply M, HXE1Aux.G_self (M := M)]; ring
    rw [h3] at hn
    have hza : 0 ≤ z a := hz.2 a
    have : z a = 1 := by nlinarith
    exact hne (by rw [hz', this, one_smul])

end ReflL

section ReflList

open Classical

/-- the product of the reflections in the simple roots of the list. -/
noncomputable def reflL (M : CoxeterMatrix B) : List B → (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)
  | [] => LinearMap.id
  | a :: l => (D2.refl M (F16.simpleRoot a)).comp (reflL M l)

theorem reflL_nil (y : B →₀ ℝ) : reflL M [] y = y := rfl

theorem reflL_cons (a : B) (l : List B) (y : B →₀ ℝ) :
    reflL M (a :: l) y = D2.refl M (F16.simpleRoot a) (reflL M l y) := rfl

variable (cs' : CoxeterSystem M W)

include cs'

theorem reflL_inj (L : List B) : Function.Injective (reflL M L) := by
  induction L with
  | nil => exact fun x y h => h
  | cons a l ih =>
    intro x y h
    rw [reflL_cons, reflL_cons] at h
    exact ih (Function.LeftInverse.injective (rf_inv cs' a) h)

theorem reflL_root (L : List B) {y : B →₀ ℝ} (hy : y ∈ F16.roots cs') : reflL M L y ∈ F16.roots cs' := by
  induction L with
  | nil => exact hy
  | cons a l ih => rw [reflL_cons]; exact rf_root cs' a ih

theorem reflL_fix (L : List B) (a : B) (h : ∀ b ∈ L, E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0) :
    reflL M L (F16.simpleRoot a) = F16.simpleRoot a := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    rw [reflL_cons, ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), rf_apply cs' b,
      h b (List.mem_cons_self), zero_smul, sub_zero]

theorem reflL_coord (L : List B) (y : B →₀ ℝ) (k : B) (hk : k ∉ L) : reflL M L y k = y k := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [reflL_cons, rf_apply cs' a]
    have hka : k ≠ a := fun h => hk (h ▸ List.mem_cons_self)
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, F16.simpleRoot, Finsupp.single_apply]
    simp only [Ne.symm hka, if_false, mul_zero, sub_zero]
    exact ih (fun h => hk (List.mem_cons_of_mem _ h))

theorem reflL_form (L : List B) (μ : B →₀ ℝ) (h : ∀ a ∈ L, E1.formP M (F16.simpleRoot a) μ = 0)
    (y : B →₀ ℝ) : E1.formP M (reflL M L y) μ = E1.formP M y μ := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [reflL_cons, rf_apply cs' a, HXF4BAux.formP_sub_smul, h a List.mem_cons_self, mul_zero, sub_zero]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem reflL_comm (a : B) (L : List B) (h : ∀ b ∈ L, E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0)
    (y : B →₀ ℝ) : D2.refl M (F16.simpleRoot a) (reflL M L y) = reflL M L (D2.refl M (F16.simpleRoot a) y) := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    rw [reflL_cons, reflL_cons, rf_comm cs' a b (h b List.mem_cons_self),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem reflL_invol (L : List B) (hnd : L.Nodup)
    (hort : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0) (y : B →₀ ℝ) :
    reflL M L (reflL M L y) = y := by
  induction L generalizing y with
  | nil => rfl
  | cons a l ih =>
    have hnd' := List.nodup_cons.1 hnd
    have hort' : ∀ x ∈ l, ∀ z ∈ l, x ≠ z → E1.formP M (F16.simpleRoot x) (F16.simpleRoot z) = 0 :=
      fun x hx z hz hxz => hort x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz) hxz
    have horta : ∀ b ∈ l, E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0 :=
      fun b hb => hort a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (fun h => hnd'.1 (h ▸ hb))
    rw [reflL_cons, reflL_cons, ← reflL_comm cs' a l horta, rf_inv cs' a]
    exact ih hnd'.2 hort' y

theorem reflL_neg (L : List B) (hnd : L.Nodup)
    (hort : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0) (a : B) (ha : a ∈ L) :
    reflL M L (F16.simpleRoot a) = -F16.simpleRoot a := by
  induction L with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    have hnd' := List.nodup_cons.1 hnd
    have hort' : ∀ x ∈ l, ∀ z ∈ l, x ≠ z → E1.formP M (F16.simpleRoot x) (F16.simpleRoot z) = 0 :=
      fun x hx z hz hxz => hort x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz) hxz
    by_cases hab : a = b
    · subst hab
      have hfix := reflL_fix cs' l a (fun c hc => hort a ha c (List.mem_cons_of_mem _ hc)
        (fun h => hnd'.1 (h ▸ hc)))
      rw [reflL_cons, hfix, rf_self cs']
    · have hal : a ∈ l := (List.mem_cons.1 ha).resolve_left hab
      rw [reflL_cons, ih hnd'.2 hort' hal, map_neg, rf_apply cs' b, hort a ha b List.mem_cons_self hab,
        zero_smul, sub_zero]

theorem reflL_pos (L : List B) (hnd : L.Nodup)
    (hort : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0)
    {ρ : B →₀ ℝ} (hρ : ρ ∈ positiveRoots cs') (hne : ∀ a ∈ L, ρ ≠ F16.simpleRoot a) :
    reflL M L ρ ∈ positiveRoots cs' := by
  induction L with
  | nil => exact hρ
  | cons a l ih =>
    have hnd' := List.nodup_cons.1 hnd
    have hort' : ∀ x ∈ l, ∀ z ∈ l, x ≠ z → E1.formP M (F16.simpleRoot x) (F16.simpleRoot z) = 0 :=
      fun x hx z hz hxz => hort x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz) hxz
    have h1 := ih hnd'.2 hort' (fun b hb => hne b (List.mem_cons_of_mem _ hb))
    rw [reflL_cons]
    refine rf_pos cs' a h1 ?_
    intro h
    have hfix := reflL_fix cs' l a (fun c hc => hort a List.mem_cons_self c (List.mem_cons_of_mem _ hc)
      (fun h' => hnd'.1 (h' ▸ hc)))
    apply hne a List.mem_cons_self
    apply reflL_inj cs' l
    rw [h, hfix]

end ReflList

section ClSec

open Classical

variable (χ : Bicolouring cs) (e : Bool)

/-- `c_K` (`K = J'` = the class `!e`) as a linear map. -/
noncomputable abbrev cl : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e))

theorem cl_cl (x : B →₀ ℝ) : cl χ e (cl χ e x) = x := by
  have := (F16.Glue.geometricRepresentation_mul_apply cs ((Glue.toF16 χ).prod (!e))
    ((Glue.toF16 χ).prod (!e)) x).symm
  rw [HXG3Aux.cK_sq, F16.Glue.geometricRepresentation_one_apply] at this
  exact this

theorem cl_inj : Function.Injective (cl χ e) := Function.LeftInverse.injective (cl_cl χ e)

theorem cl_root {γ : B →₀ ℝ} (h : γ ∈ roots cs) : cl χ e γ ∈ roots cs :=
  F26.Glue.geometricRepresentation_mem_roots cs _ h

theorem cl_simple (m : B) (hm : χ.colour m = !e) : cl χ e (F16.simpleRoot m) = -F16.simpleRoot m := by
  have := F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ (e := !e) hm
  rw [F26.Glue.prod_eq_F16] at this
  exact this

theorem cl_neg_simple (m : B) (hm : χ.colour m = !e) : cl χ e (-F16.simpleRoot m) = F16.simpleRoot m := by
  rw [map_neg, cl_simple χ e m hm, neg_neg]

theorem cl_coord_other (y : B →₀ ℝ) (l : B) (hl : χ.colour l = e) : cl χ e y l = y l :=
  HXE1Aux.cJ_coord_other (Glue.toF16 χ) (!e) y l (by rw [Bool.not_not]; exact hl)

theorem neg_simple_coord (k : B) : (-F16.simpleRoot k : B →₀ ℝ) k = -1 := by
  simp [F16.simpleRoot]

theorem cl_pos {ρ : B →₀ ℝ} (hρ : ρ ∈ positiveRoots cs) (hne : ∀ m, χ.colour m = !e → ρ ≠ F16.simpleRoot m) :
    cl χ e ρ ∈ positiveRoots cs := by
  have hρa : ρ ∈ F16.aPos cs := (F16.mem_aPos cs ρ).2 (Or.inl hρ)
  have h1 := HXE3AAux.tau_mem (Glue.toF16 χ) (!e) hρa
  have hcond : ¬ ∃ i, (Glue.toF16 χ).colour i ≠ !e ∧ ρ = -F16.simpleRoot i := by
    rintro ⟨i, -, hi⟩
    have h0 := hρ.2 i
    rw [hi, neg_simple_coord] at h0
    linarith
  have h2 : F49.tauC (Glue.toF16 χ) (!e) ρ = cl χ e ρ := by
    unfold F49.tauC; rw [if_neg hcond]
  rw [h2] at h1
  rcases (F16.mem_aPos cs _).1 h1 with hp | ⟨k, hk⟩
  · exact hp
  · exfalso
    by_cases hkc : χ.colour k = !e
    · apply hne k hkc
      have : ρ = cl χ e (cl χ e ρ) := (cl_cl χ e ρ).symm
      rw [this, hk, map_neg, cl_simple χ e k hkc, neg_neg]
    · have hkc' : χ.colour k = e := by cases h : χ.colour k <;> cases e <;> simp_all
      have h3 := cl_coord_other χ e ρ k hkc'
      rw [hk, neg_simple_coord] at h3
      have h4 := hρ.2 k
      linarith

end ClSec

section SetEq

open Classical

variable (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ))

/-- the indices `i ∈ J'` with `α_i ∈ Φ_S`, as a list. -/
noncomputable def Llist : List B :=
  (Finset.univ.filter (fun i => χ.colour i = !e ∧ F16.simpleRoot i ∈ G3.PhiS χ e S)).toList

theorem Llist_nodup : (Llist χ e S).Nodup := Finset.nodup_toList _

theorem mem_Llist {a : B} :
    a ∈ Llist χ e S ↔ χ.colour a = !e ∧ F16.simpleRoot a ∈ G3.PhiS χ e S := by
  unfold Llist
  rw [Finset.mem_toList, Finset.mem_filter]
  simp

theorem Llist_ort :
    ∀ a ∈ Llist χ e S, ∀ b ∈ Llist χ e S, a ≠ b → E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0 := by
  intro a ha b hb hab
  exact HXE1Aux.G_same (Glue.toF16 χ) hab (((mem_Llist χ e S).1 ha).1.trans ((mem_Llist χ e S).1 hb).1.symm)

theorem phiS_neg {γ : B →₀ ℝ} (h : γ ∈ G3.PhiS χ e S) : -γ ∈ G3.PhiS χ e S :=
  ⟨(F26.Glue.neg_mem_roots_iff cs γ).2 h.1, fun b hb => by rw [HXE1Aux.formP_neg, h.2 b hb, neg_zero]⟩

theorem alpha_phi' (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hneg : ∀ i, -F16.simpleRoot i ∉ S) {a : B}
    (ha : a ∈ Llist χ e S) : F16.simpleRoot a ∈ G3.PhiS χ (!e) (G3C.Fp χ e S) := by
  obtain ⟨hc, hP⟩ := (mem_Llist χ e S).1 ha
  rw [HXG3Aux.phi_fp χ e S hS hneg]
  have h1 : HXG3Aux.cK χ e (F16.simpleRoot a) = -F16.simpleRoot a := cl_simple χ e a hc
  rw [h1]
  exact phiS_neg χ e S hP

theorem tl_phi (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hneg : ∀ i, -F16.simpleRoot i ∉ S) {x : B →₀ ℝ}
    (hx : x ∈ G3.PhiS χ (!e) (G3C.Fp χ e S)) :
    reflL M (Llist χ e S) x ∈ G3.PhiS χ (!e) (G3C.Fp χ e S) := by
  refine ⟨reflL_root cs (Llist χ e S) hx.1, fun b hb => ?_⟩
  rw [reflL_form cs (Llist χ e S) _ (fun a ha => (alpha_phi' χ e S hS hneg ha).2 b hb) x]
  exact hx.2 b hb

theorem posP_eq (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hneg : ∀ i, -F16.simpleRoot i ∉ S) :
    posP χ e S = (cl χ e) '' ((reflL M (Llist χ e S)) '' posP χ (!e) (G3C.Fp χ e S)) := by
  have hnd := Llist_nodup χ e S
  have hort := Llist_ort χ e S
  ext γ
  constructor
  · rintro ⟨hΦ, hpos⟩
    have hcl : cl χ e γ ∈ G3.PhiS χ (!e) (G3C.Fp χ e S) := by
      rw [HXG3Aux.phi_fp χ e S hS hneg]
      have : HXG3Aux.cK χ e (cl χ e γ) = γ := cl_cl χ e γ
      rw [this]; exact hΦ
    have hδΦ := tl_phi χ e S hS hneg hcl
    have hδpos : reflL M (Llist χ e S) (cl χ e γ) ∈ positiveRoots cs := by
      by_cases hex : ∃ m, χ.colour m = !e ∧ γ = F16.simpleRoot m
      · obtain ⟨m, hm, rfl⟩ := hex
        have hmL : m ∈ Llist χ e S := (mem_Llist χ e S).2 ⟨hm, hΦ⟩
        rw [cl_simple χ e m hm, map_neg, reflL_neg cs (Llist χ e S) hnd hort m hmL, neg_neg]
        exact simple_mem_pos m
      · push_neg at hex
        have hcp := cl_pos χ e hpos hex
        refine reflL_pos cs (Llist χ e S) hnd hort hcp (fun a ha h => ?_)
        have haL := (mem_Llist χ e S).1 ha
        have : γ = -F16.simpleRoot a := by
          rw [← cl_cl χ e γ, h, cl_simple χ e a haL.1]
        have h0 := hpos.2 a
        rw [this, neg_simple_coord] at h0
        linarith
    refine ⟨cl χ e γ, ⟨reflL M (Llist χ e S) (cl χ e γ), ⟨hδΦ, hδpos⟩, ?_⟩, cl_cl χ e γ⟩
    exact reflL_invol cs (Llist χ e S) hnd hort _
  · rintro ⟨x, ⟨δ, ⟨hδΦ, hδpos⟩, rfl⟩, rfl⟩
    have htl := tl_phi χ e S hS hneg hδΦ
    have hΦ : cl χ e (reflL M (Llist χ e S) δ) ∈ G3.PhiS χ e S := by
      have := (HXG3Aux.phi_fp χ e S hS hneg _).1 htl
      exact this
    refine ⟨hΦ, ?_⟩
    by_cases hex : ∃ a ∈ Llist χ e S, δ = F16.simpleRoot a
    · obtain ⟨a, ha, rfl⟩ := hex
      have haL := (mem_Llist χ e S).1 ha
      rw [reflL_neg cs (Llist χ e S) hnd hort a ha, cl_neg_simple χ e a haL.1]
      exact simple_mem_pos a
    · push_neg at hex
      have htp := reflL_pos cs (Llist χ e S) hnd hort hδpos hex
      refine cl_pos χ e htp (fun m hm h => ?_)
      have hmphi : F16.simpleRoot m ∈ G3.PhiS χ (!e) (G3C.Fp χ e S) := by rw [← h]; exact htl
      have h2 := (HXG3Aux.phi_fp χ e S hS hneg _).1 hmphi
      have h3 : HXG3Aux.cK χ e (F16.simpleRoot m) = -F16.simpleRoot m := cl_simple χ e m hm
      rw [h3] at h2
      have h4 : F16.simpleRoot m ∈ G3.PhiS χ e S := by
        have := phiS_neg χ e S h2
        rwa [neg_neg] at this
      have hmL : m ∈ Llist χ e S := (mem_Llist χ e S).2 ⟨hm, h4⟩
      have h5 : δ = -F16.simpleRoot m := by
        rw [← reflL_invol cs (Llist χ e S) hnd hort δ, h, reflL_neg cs (Llist χ e S) hnd hort m hmL]
      have h0 := hδpos.2 m
      rw [h5, neg_simple_coord] at h0
      linarith

end SetEq

theorem fp_gamma (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ F16.gammaC (Glue.toF16 χ)) :
    G3C.Fp χ e S ∈ F16.gammaC (Glue.toF16 χ) := by
  classical
  have hTa : ∀ b ∈ S, b ∈ F16.aPos cs := fun b hb => (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1) hb
  have hTc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat (Glue.toF16 χ) a b := (Finset.mem_filter.1 hS).2
  have feq : ∀ b, W6.Flab' (Glue.toF16 χ) e b = F49.tauC (Glue.toF16 χ) e b :=
    HXW6Aux.flab'_eq (Glue.toF16 χ) e
  rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold G3C.Fp at hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    rw [feq]; exact HXE3AAux.tau_mem _ e (hTa b hb)
  · intro a ha b hb hab
    unfold G3C.Fp at ha hb
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hb
    rw [feq, feq] at hab ⊢
    have : a0 ≠ b0 := fun h => hab (by rw [h])
    exact (HXE3AAux.tau_compat _ e (hTa a0 ha0) (hTa b0 hb0)).2 (hTc a0 ha0 b0 hb0 this)

section Case3

open Classical

variable (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ))

theorem orient_swap {X : Set (B →₀ ℝ)} (h : D5.Oriented (Glue.toF16 χ) (!e) X) :
    D5.Oriented (Glue.toF16 χ) e X := by
  intro x hx y hy hxy
  obtain ⟨h1, h2, h3⟩ := h y hy x hx (Ne.symm hxy)
  rw [HXE1Aux.Eswap (Glue.toF16 χ) e x y, HXE1Aux.Eswap (Glue.toF16 χ) e y x]
  exact ⟨h1, h2, h3⟩

theorem reflSet_eq {X : Set (B →₀ ℝ)} (cs' : CoxeterSystem M W) (a : B) (ha : F16.simpleRoot a ∈ X) :
    D5.reflSet M (F16.simpleRoot a) X = (D2.refl M (F16.simpleRoot a)) '' X := by
  unfold D5.reflSet
  ext z
  constructor
  · rintro (rfl | ⟨x, ⟨hx, -⟩, rfl⟩)
    · exact ⟨F16.simpleRoot a, ha, rf_self cs' a⟩
    · exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hxa : x = F16.simpleRoot a
    · left; rw [hxa, rf_self cs']
    · right; exact ⟨x, ⟨hx, hxa⟩, rfl⟩

theorem pi_sub_roots {γ : B →₀ ℝ} (h : γ ∈ G5.PiS χ e S) : γ ∈ F16.roots cs := h.1.1

theorem iter (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hneg : ∀ i, -F16.simpleRoot i ∉ S)
    (IH' : D5.Oriented (Glue.toF16 χ) (!e) (G5.PiS χ (!e) (G3C.Fp χ e S))) :
    ∀ l : List B, l.Nodup → (∀ a ∈ l, a ∈ Llist χ e S) →
      D5.Oriented (Glue.toF16 χ) e (reflL M l '' G5.PiS χ (!e) (G3C.Fp χ e S)) ∧
      ∀ a ∈ Llist χ e S, a ∉ l →
        D5.IsSource (Glue.toF16 χ) e (reflL M l '' G5.PiS χ (!e) (G3C.Fp χ e S)) (F16.simpleRoot a) := by
  have hS' := fp_gamma χ e S hS
  have hF4 := F4B.unitProof_F4B B W M cs (Glue.toF16 χ) (!e)
  have hort := Llist_ort χ e S
  have hα : ∀ a ∈ Llist χ e S, F16.simpleRoot a ∈ G5.PiS χ (!e) (G3C.Fp χ e S) :=
    fun a ha => (hF4 _ hS' a (alpha_phi' χ e S hS hneg ha)).1
  intro l
  induction l with
  | nil =>
    intro _ _
    have hid : reflL M [] '' G5.PiS χ (!e) (G3C.Fp χ e S) = G5.PiS χ (!e) (G3C.Fp χ e S) := by
      ext z; simp [reflL]
    rw [hid]
    refine ⟨orient_swap χ e IH', fun a ha _ => ⟨hα a ha, fun y hy hya => ?_⟩⟩
    have hy0 := (hF4 _ hS' a (alpha_phi' χ e S hS hneg ha)).2 y hy hya
    obtain ⟨-, -, -, -, -, hb1, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
    rw [hb1 a y ((mem_Llist χ e S).1 ha).1]
    exact hy0
  | cons a l ih =>
    intro hnd hsub
    have hnd' := List.nodup_cons.1 hnd
    have haL : a ∈ Llist χ e S := hsub a List.mem_cons_self
    obtain ⟨hO, hSrc⟩ := ih hnd'.2 (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
    have horta : ∀ b ∈ l, E1.formP M (F16.simpleRoot a) (F16.simpleRoot b) = 0 :=
      fun b hb => hort a haL b (hsub b (List.mem_cons_of_mem _ hb)) (fun h => hnd'.1 (h ▸ hb))
    set X := reflL M l '' G5.PiS χ (!e) (G3C.Fp χ e S) with hX
    have hXr : X ⊆ F16.roots cs := by
      rintro _ ⟨y, hy, rfl⟩
      exact reflL_root cs l (pi_sub_roots χ (!e) _ hy)
    have haX : F16.simpleRoot a ∈ X := by
      refine ⟨F16.simpleRoot a, hα a haL, ?_⟩
      exact reflL_fix cs l a horta
    have hD5 := (D5.unitProof_D5 B W M cs (Glue.toF16 χ) e X (F16.simpleRoot a) hXr hO).1
      (hSrc a haL hnd'.1)
    obtain ⟨hO2, -, -, hSrc2⟩ := hD5
    have hset : reflL M (a :: l) '' G5.PiS χ (!e) (G3C.Fp χ e S) = D5.reflSet M (F16.simpleRoot a) X := by
      rw [reflSet_eq cs a haX, hX, Set.image_image]
      rfl
    rw [hset]
    refine ⟨hO2, fun b hb hbn => ?_⟩
    have hbl : b ∉ l := fun h => hbn (List.mem_cons_of_mem _ h)
    have hba : b ≠ a := fun h => hbn (h ▸ List.mem_cons_self)
    exact hSrc2 (F16.simpleRoot b) (hSrc b hb hbl)
      (fun h => hba (simple_inj h)) (hort a haL b hb (Ne.symm hba))

theorem case3 (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hneg : ∀ i, -F16.simpleRoot i ∉ S)
    (IH' : Good6 χ (!e) (G3C.Fp χ e S)) : Good6 χ e S := by
  have hit := (iter χ e S hS hneg IH' (Llist χ e S) (Llist_nodup χ e S) (fun a ha => ha)).1
  have hpi : G5.PiS χ e S = (cl χ e) '' ((reflL M (Llist χ e S)) '' G5.PiS χ (!e) (G3C.Fp χ e S)) := by
    rw [PiS_eq, PiS_eq, posP_eq χ e S hS hneg, ind_image _ (cl_inj χ e), ind_image _ (reflL_inj cs _)]
  rw [Good6, hpi]
  rintro _ ⟨x0, hx0, rfl⟩ _ ⟨y0, hy0, rfl⟩ hxy
  have hne : x0 ≠ y0 := fun h => hxy (by rw [h])
  obtain ⟨h1, h2, h3⟩ := hit x0 hx0 y0 hy0 hne
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd2, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have e1 := hd2 x0 y0
  have e2 := hd2 y0 x0
  refine ⟨?_, ?_, ?_⟩
  · show E1.Eform (Glue.toF16 χ) e (cl χ e x0) (cl χ e y0) ≤ 0
    rw [e1]; exact h2
  · show E1.Eform (Glue.toF16 χ) e (cl χ e y0) (cl χ e x0) ≤ 0
    rw [e2]; exact h1
  · show E1.Eform (Glue.toF16 χ) e (cl χ e x0) (cl χ e y0) = 0 ∨ E1.Eform (Glue.toF16 χ) e (cl χ e y0) (cl χ e x0) = 0
    rw [e1, e2]; exact h3.symm

end Case3

theorem keyD6 (n : ℕ) (IH : IHrank6 n) (hn : Fintype.card B = n) (χ : Bicolouring cs) :
    ∀ (k : ℕ) (e : Bool) (S : Finset (B →₀ ℝ)), S ∈ F16.gammaC (Glue.toF16 χ) →
      HXG3Aux.Reach χ e S k → Good6 χ e S := by
  intro k
  induction k with
  | zero =>
    intro e S h hr
    obtain ⟨i, hi⟩ := hr
    have : -F16.simpleRoot i ∈ S := by
      classical
      unfold HXG3Aux.altSet at hi
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hi
      simpa [W6.altSeq, ← hbe] using hb
    exact case1 n IH hn χ e S h ⟨i, this⟩
  | succ k ihk =>
    intro e S h hr
    by_cases hneg : ∃ i, -F16.simpleRoot i ∈ S
    · exact case1 n IH hn χ e S h hneg
    · push_neg at hneg
      have IH' : Good6 χ (!e) (G3C.Fp χ e S) :=
        ihk (!e) (G3C.Fp χ e S) (fp_gamma χ e S h) (HXG3Aux.reach_shift χ e S k hr)
      exact case3 χ e S h hneg IH'

theorem mainD6 : ∀ (n : ℕ), IHrank6 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro B' W' _ M' _ _ cs' χ' e' S' hlt hS'
    have IH : IHrank6 (Fintype.card B') := fun B'' W'' _ M'' _ _ cs'' χ'' e'' T'' hlt'' hT'' =>
      ihn _ hlt B'' W'' M'' cs'' χ'' e'' T'' hlt'' hT''
    by_cases hemp : S' = ∅
    · subst hemp; exact case2 χ' e'
    · classical
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have hbm : b ∈ F16.aPos cs' := (Finset.mem_powerset.1 (Finset.mem_filter.1 hS').1) hb
      obtain ⟨m, i, hmi⟩ := W6.unitProof_W6 B' W' M' cs' (F26.Glue.toF16 χ') e' b hbm
      exact keyD6 (Fintype.card B') IH rfl χ' m e' S' hS' ⟨i, Finset.mem_image.2 ⟨b, hb, hmi⟩⟩

end HXD6Aux

theorem D6.unitProof_D6 : D6.UNIT_D6 := by
  intro B W _ M _ _ cs χ e S hS
  exact HXD6Aux.mainD6 (Fintype.card B + 1) B W M cs χ e S (Nat.lt_succ_self _) hS
