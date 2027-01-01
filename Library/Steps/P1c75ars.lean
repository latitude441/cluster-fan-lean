/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.Steps.P1fc1p
public import Library.Steps.O3rb
public import Library.Steps.M5b
public import Library.StepsTwo.R2a1
public import Library.StepsL3s.Shend
public import Library.Steps.O2a
public import Library.Steps.Hxfussb
public import Library.Steps.O1b
public import Library.Steps.O4r
public import Library.Steps.P1m1
public import Library.Steps.P1m2
public import Library.Steps.P1m3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C75A

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The deletion `Σ - v`: the faces of `Σ` that do not contain `v`. -/
def del {V : Type*} [DecidableEq V] (Δ : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  Δ.filter fun s => v ∉ s

/-- Doubly Cohen--Macaulay over `ℤ`: Cohen--Macaulay, and every deletion of a vertex is Cohen--Macaulay of the same
dimension. -/
def IsDCM {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) : Prop :=
  IsCM Δ ∧ ∀ v : V, {v} ∈ Δ → IsCM (del Δ v) ∧ dim (del Δ v) = dim Δ

open Classical in
/-- **Corollary 7.5 (a) of the earlier paper on shellings**, over `ℤ`. -/
def C75A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      IsDCM (cpfL cs χ m) ∧ ∀ σ ∈ cpfL cs χ m, IsDCM (link (cpfL cs χ m) σ)

/-- Corollary 7.5 (a) of the earlier paper on shellings, over `ℤ`. -/
def UNIT_P1C75A : Prop := C75A

end P1C75A

namespace HXP1C75AAux

theorem _root_.HXP1C75AAux.dich_bridge : P1F4R.DICH = P1O2A.DICH := rfl

theorem thm52_bridge : P1F4R.THM52 = P1FCP.THM52 := rfl
theorem cor46_bridge : P1F4R.COR46 = P1F3R.COR46 := rfl
theorem l44_bridge : P1F4R.L44 = P1FCP.L44 := rfl
theorem root_image_bridge : @P1F4R.root_image = @P1O2A.root_image := rfl
theorem mem_Tset_bridge : @P1F4R.mem_Tset = @P1FCP.mem_Tset := rfl

open scoped NNReal

namespace P1MIN3

open F1 F16 F18 HXRF DIMC F16.Glue

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Copied

variable (Q : CoxFactor)

theorem bf_grp (w : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q w x) (grp Q w y) = bf Q x y :=
  geometricForm_geometricRepresentation Q.cs w x y

theorem not_both {r : Q.B →₀ ℝ} (h : IsPosRoot Q r) (h' : IsPosRoot Q (-r)) : False := by
  apply root_ne_zero Q.cs h.1
  ext i
  exact le_antisymm (by simpa using h'.2 i) (h.2 i)

theorem sign_root {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : IsPosRoot Q r ∨ IsPosRoot Q (-r) := by
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨(F8.neg_mem_roots_iff Q.cs _).2 hr, fun i => neg_nonneg.2 (h i)⟩

open HXFUSS (v0)

theorem v0_pos {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) : 0 < bf Q r (v0 Q) := by
  classical
  unfold HXFUSS.v0 bf
  rw [map_sum]
  have h (i : Q.B) : F16.CoxeterMatrix.geometricForm Q.M r (omegaV Q i) = r i := U09b2Aux.omega_pair Q i r
  simp only [h]
  apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hr.2 i)
  intro h0
  apply root_ne_zero Q.cs hr.1
  ext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hr.2 i)).1 h0.symm i (Finset.mem_univ i)

/-- The reflection of a positive root that `z` makes negative shortens `z`. -/
theorem shorter (z : Q.G) {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hz : ¬ IsPosRoot Q (grp Q z r)) :
    Q.cs.length (z * rootRefl Q.cs r) < Q.cs.length z := by
  obtain ⟨w, i, he, hw⟩ : ∃ w i, grp Q w (simpleRoot i) = r ∧ rootRefl Q.cs r = w * Q.cs.simple i * w⁻¹ := by
    obtain ⟨w₀, i₀, he₀⟩ := hr.1
    have hex : ∃ t : Q.G, IsRootReflection Q.cs r t := ⟨w₀ * Q.cs.simple i₀ * w₀⁻¹, w₀, i₀, he₀, rfl⟩
    obtain ⟨w, i, h1, h2⟩ := Classical.epsilon_spec hex
    exact ⟨w, i, h1, h2⟩
  have hroot := geometricRepresentation_mem_roots Q.cs z hr.1
  have hn : F8.IsNonpos (grp Q z r) :=
    ((F8.root_nonneg_or_nonpos Q.cs _ hroot).1).resolve_left fun h => hz ⟨hroot, h⟩
  rw [hw]
  exact LD4Aux.U04Aux.reflection_shortens Q z w i (he ▸ hr.2) (he ▸ hn)

theorem grp_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) := U09b2Aux.group_mul Q v w x

theorem refl_fix {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hx : bf Q r x = 0) : grp Q (rootRefl Q.cs r) x = x := by
  have h := F44.Vert.rootRefl_apply Q.cs hr.1 x
  change grp Q _ x = x - (2 * bf Q r x) • r at h
  rw [h, hx]
  simp

/-- Only `1` fixes `v_0`. -/
theorem fix_v0 {g : Q.G} (h : grp Q g (v0 Q) = v0 Q) : g = 1 := by
  have hs (i : Q.B) : 0 < bf Q (simpleRoot i) (HXFUSS.v0 Q) := v0_pos Q (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i)
  have hp := (F9.Glue.fix_iff_mem_parabolic Q.cs (fun i => (hs i).le) g).1 h
  have he : F9.wallIndices Q.M (HXFUSS.v0 Q) = (∅ : Set Q.B) := by
    ext j
    change bf Q (simpleRoot j) (HXFUSS.v0 Q) = 0 ↔ False
    exact ⟨fun h => (hs j).ne' h, False.elim⟩
  rw [he] at hp
  unfold F9.parabolic at hp
  rwa [Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hp

/-- Newness between the sheets: if `z` keeps the positive roots orthogonal to the set `X` positive, then `z` is the only element of least length among the `z'` that
agree with `z` on `X`. -/
theorem coset_min (X : Set (Q.B →₀ ℝ)) (z : Q.G) (hz : ∀ r ∈ RP Q X, IsPosRoot Q r → IsPosRoot Q (grp Q z r)) :
    ∀ z' : Q.G, (∀ x ∈ X, grp Q z' x = grp Q z x) → z' = z ∨ Q.cs.length z < Q.cs.length z' := by
  classical
  -- two elements that keep them positive and agree on `X` are equal
  have uniq (u : Q.G) (hu : ∀ r ∈ RP Q X, IsPosRoot Q r → IsPosRoot Q (grp Q u r)) (huz : ∀ x ∈ X, grp Q u x = grp Q z x) : u = z := by
    have hg (x) (hx : x ∈ X) : grp Q (z⁻¹ * u) x = x := by
      rw [grp_mul, huz x hx]
      exact geometricRepresentation_inv_apply_apply Q.cs z x
    have hinv (x) (hx : x ∈ X) : grp Q (z⁻¹ * u)⁻¹ x = x := by
      conv_lhs => rw [← hg x hx]
      exact geometricRepresentation_inv_apply_apply Q.cs _ x
    have hzg (r) : grp Q z (grp Q (z⁻¹ * u) r) = grp Q u r := by
      rw [← grp_mul]
      simp
    have pres (r) (hr : r ∈ RP Q X) (hp : IsPosRoot Q r) : grp Q (z⁻¹ * u) r ∈ RP Q X ∧ IsPosRoot Q (grp Q (z⁻¹ * u) r) := by
      have hm : grp Q (z⁻¹ * u) r ∈ RP Q X := by
        refine ⟨geometricRepresentation_mem_roots Q.cs _ hr.1, fun x hx => ?_⟩
        rw [← hg x hx, bf_grp]
        exact hr.2 x hx
      refine ⟨hm, (sign_root Q hm.1).resolve_right fun hn => ?_⟩
      have hm' : -grp Q (z⁻¹ * u) r ∈ RP Q X := ⟨hn.1, fun x hx => by
        have := hm.2 x hx
        unfold bf at this ⊢
        rw [map_neg, LinearMap.neg_apply, this, neg_zero]⟩
      have h1 := (hz _ hm' hn).2
      rw [map_neg, hzg] at h1
      have h2 := hu r hr hp
      apply root_ne_zero Q.cs h2.1
      ext i
      exact le_antisymm (by simpa using h1 i) (h2.2 i)
    have hE := (DSYS.unitProof_DSYS.2.2.2.2 Q X 1 (z⁻¹ * u)⁻¹ hinv).1 (HXFUSS.v0 Q) (fun a ha => ?_) (fun a ha => ?_)
    · -- `g` fixes the strictly dominant vector `v_0`, so it keeps all positive roots positive
      have hone := fix_v0 Q hE
      rw [inv_eq_one] at hone
      exact (inv_mul_eq_one.1 hone).symm
    · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
      exact (v0_pos Q hp).le
    · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
      have h := (pres a ha.1.1 hp).2
      have hb : bf Q a (grp Q (z⁻¹ * u)⁻¹ (HXFUSS.v0 Q)) = bf Q (grp Q (z⁻¹ * u) a) (HXFUSS.v0 Q) := by
        rw [← LD3AAux.pair_inv, inv_inv]
      rw [hb]
      exact (v0_pos Q h).le
  -- an element of least length that agrees with `z` on `X`
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {u : Q.G | ∀ x ∈ X, grp Q u x = grp Q z x} (fun u => Q.cs.length u) (Set.toFinite _) ⟨z, fun _ _ => rfl⟩
  have keep {u : Q.G} (hu : ∀ x ∈ X, grp Q u x = grp Q z x) (hmin : ∀ u', (∀ x ∈ X, grp Q u' x = grp Q z x) → Q.cs.length u ≤ Q.cs.length u') :
      u = z := by
    refine uniq u (fun r hr hp => ?_) hu
    by_contra hn
    have h := hmin (u * rootRefl Q.cs r) (fun x hx => by rw [grp_mul, refl_fix Q hp (hr.2 x hx)]; exact hu x hx)
    exact absurd (shorter Q u hp hn) (not_lt.2 h)
  have hzu : u = z := keep hu hmin
  subst hzu
  intro z' hz'
  rcases (hmin z' hz').lt_or_eq with h | h
  · exact Or.inr h
  · exact Or.inl (keep hz' fun u' hu' => h ▸ hmin u' hu')

end Copied

end P1MIN3

namespace P1MIN3

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section Own

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- Step (1): `[f, z] ⊆ [C, z']` iff `f ⊆ C` and `z'` agrees with `z` on `λ(f)`. -/
theorem pf_sub_iff2 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f C : Finset ((B →₀ ℝ) × ℕ)) (z z' : W) :
    pf χ f z ⊆ pf χ C z' ↔ f ⊆ C ∧ ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs z' (lamL χ a) =
      CoxeterSystem.geometricRepresentation cs z (lamL χ a) := by
  constructor
  · intro h
    have key : ∀ a ∈ f, a ∈ C ∧ CoxeterSystem.geometricRepresentation cs z' (lamL χ a) =
        CoxeterSystem.geometricRepresentation cs z (lamL χ a) := by
      intro a ha
      have hv : (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) ∈ pf χ C z' := by
        apply h
        unfold pf
        exact Finset.mem_image.2 ⟨a, ha, rfl⟩
      unfold pf at hv
      obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hv
      simp only [FussVtx.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      have hab : b = a := Prod.ext h1 h2
      subst hab
      exact ⟨hb, h3⟩
    exact ⟨fun a ha => (key a ha).1, fun a ha => (key a ha).2⟩
  · rintro ⟨hfC, hz⟩ v hv
    unfold pf at hv ⊢
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image.2 ⟨a, hfC ha, by rw [hz a ha]⟩

open Classical in
theorem lexLt_asymm (ρ : (B →₀ ℝ) × ℕ → ℕ) (C C' : Finset ((B →₀ ℝ) × ℕ)) (h : lexLt ρ C C') : ¬ lexLt ρ C' C := by
  unfold lexLt at h ⊢
  rw [List.lex_lt] at h ⊢
  exact lt_asymm h

open Classical in
theorem cl_sub_labels [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) : C ⊆ labelsM cs m := by
  have h := hC.1
  unfold gammaP at h
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 h).1

open Classical in
theorem lexLt_total [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C C' : Finset ((B →₀ ℝ) × ℕ)}
    (hC : C ⊆ labelsM cs m) (hC' : C' ⊆ labelsM cs m) (hne : C ≠ C') : lexLt ρ C C' ∨ lexLt ρ C' C := by
  unfold lexLt
  rw [List.lex_lt, List.lex_lt]
  rcases lt_trichotomy ((C.image ρ).sort (· ≤ ·)) ((C'.image ρ).sort (· ≤ ·)) with h | h | h
  · exact Or.inl h
  · exfalso
    apply hne
    have himg : C.image ρ = C'.image ρ := by
      have := congrArg List.toFinset h
      rwa [Finset.sort_toFinset, Finset.sort_toFinset] at this
    ext x
    constructor
    · intro hx
      have : ρ x ∈ C'.image ρ := himg ▸ Finset.mem_image_of_mem ρ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rwa [← hρ.1 (hC' hy) (hC hx) hyx]
    · intro hx
      have : ρ x ∈ C.image ρ := himg.symm ▸ Finset.mem_image_of_mem ρ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rwa [← hρ.1 (hC hy) (hC' hx) hyx]
  · exact Or.inr h

end Own

theorem s51_proved : P1F4R.S51 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
  have hCl := hL.1 i hi
  constructor
  · intro hnew
    refine ⟨⟨hCl, hf, fun C' hC' hfC' hne => ?_⟩, fun r hr => ?_⟩
    · rcases lexLt_total hρ (cl_sub_labels hCl) (cl_sub_labels hC') (Ne.symm hne) with h | h
      · exact h
      · exfalso
        obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 C' (zs i) hC'
        rcases lt_trichotomy j i with hji | hji | hji
        · apply hnew j hji
          rw [pf_sub_iff2]
          exact ⟨hCj ▸ hfC', fun a _ => by rw [hzj]⟩
        · rw [hji] at hCj
          exact hne hCj.symm
        · have h2 := (hL.2.2.2 i j hji hj).2 hzj.symm
          rw [hCj] at h2
          exact lexLt_asymm ρ _ _ h2 h
    · by_contra hneg
      have hr' : HXRF.IsPosRoot Q r := hr.1
      have hneg' : ¬ HXRF.IsPosRoot Q (HXRF.grp Q (zs i) r) := hneg
      have hshort : cs.length (zs i * rootRefl cs r) < cs.length (zs i) := shorter Q (zs i) hr' hneg'
      obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 (Cs i) (zs i * rootRefl cs r) hCl
      rcases lt_trichotomy j i with hji | hji | hji
      · apply hnew j hji
        rw [pf_sub_iff2]
        refine ⟨hCj ▸ hf, fun a ha => ?_⟩
        rw [hzj]
        show HXRF.grp Q (zs i * rootRefl cs r) (lamL χ a) = HXRF.grp Q (zs i) (lamL χ a)
        rw [grp_mul Q, refl_fix Q hr' (hr.2 a ha)]
      · rw [hji] at hzj
        rw [← hzj] at hshort
        exact lt_irrefl _ hshort
      · have h2 := (hL.2.2.2 i j hji hj).1
        rw [hzj] at h2
        omega
  · rintro ⟨hfirst, hpos⟩ j hj hsub
    rw [pf_sub_iff2] at hsub
    obtain ⟨hfCj, hagree⟩ := hsub
    have hjN : j < N := hj.trans hi
    rcases coset_min Q ((fun a => lamL χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ))) (zs i)
        (fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩) (zs j)
        (by rintro x ⟨a, ha, rfl⟩; exact hagree a ha) with he | hlt
    · have hlex := (hL.2.2.2 j i hj hi).2 he
      by_cases hCe : Cs j = Cs i
      · exact absurd (hL.2.2.1 j hjN i hi hCe he) (ne_of_lt hj)
      · exact lexLt_asymm ρ _ _ (hfirst.2.2 (Cs j) (hL.1 j hjN) hfCj hCe) hlex
    · have h2 := (hL.2.2.2 j i hj hi).1
      have h3 : cs.length (zs i) < cs.length (zs j) := hlt
      omega

end P1MIN3

theorem s51_bridge : @_root_.P1MIN3.s51_proved = @HXP1C75AAux.P1MIN3.s51_proved := rfl

namespace P1MIN4

open F1 F16 F18 HXRF DIMC FUSS P1OF

/-- every face of the paper's `m`-cluster complex lies in an `m`-cluster; -/
theorem lem43b_proved : P1FCP.LEM43B := by
  intro B W _ _ M _ _ cs hirr χ m hm f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  rw [P1F1.gammaP_eq_gammaM_swap] at hf
  have hf' : f ∈ gammaM Q.chi m := hf
  obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 hf'
  obtain ⟨C', hC', hC'card, hsub⟩ := HXFUSS.pure Q m hm _ true _ hface rfl
  have hcod : ∀ x ∈ C', HXFUSS.Cod Q m (HXFUSS.icode Q m x) x := fun x hx => HXFUSS.icode_cod Q m (hC'.1 x hx)
  have hci : ∀ x ∈ C', HXFUSS.code Q m (HXFUSS.icode Q m x) = x := fun x hx => HXFUSS.cod_code Q m (hcod x hx)
  have hinj : Set.InjOn (HXFUSS.icode Q m) ↑C' := by
    intro x hx y hy he
    rw [← hci x hx, ← hci y hy, he]
  have himg : (C'.image (HXFUSS.icode Q m)).image (HXFUSS.code Q m) = C' := by
    rw [Finset.image_image]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Function.comp_apply, hci y hy]
      exact hy
    · intro hx
      exact Finset.mem_image.2 ⟨x, hx, by rw [Function.comp_apply, hci x hx]⟩
  refine ⟨C'.image (HXFUSS.icode Q m), ⟨?_, ?_⟩, ?_⟩
  · rw [P1F1.gammaP_eq_gammaM_swap]
    show C'.image (HXFUSS.icode Q m) ∈ gammaM Q.chi m
    refine (HXFUSS.mem_gamma Q m hm).2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      refine (HXFUSS.mem_labels Q m hm).2 ?_
      rw [hci x hx]
      exact hcod x hx
    · rw [himg]
      exact hC'
  · rw [Finset.card_image_of_injOn hinj]
    exact hC'card
  · intro a ha
    have hca : HXFUSS.Cod Q m a (HXFUSS.code Q m a) := (HXFUSS.mem_labels Q m hm).1 (hlab a ha)
    have hx : HXFUSS.code Q m a ∈ C' := hsub (Finset.mem_image_of_mem _ ha)
    exact Finset.mem_image.2 ⟨_, hx, HXFUSS.cod_icode Q m hca⟩

end P1MIN4

namespace P1MIN5

open F1 F16 F18 HXRF DIMC FUSS P1OF

open Classical in
/-- The first cluster over a face has the stated wall roots, with positive wall pairings
at the labels outside the face. -/
theorem first_face_walls {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (C f : Finset ((B →₀ ℝ) × ℕ)) (hC : IsCl χ m C)
    (hfC : f ⊆ C) (hMin : P1F3R.MinOver χ m ρ C f) :
    (IsFirst χ m ρ C f ∧
      (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) = PiF cs χ f) ∧
    ∀ k ∈ C, k ∉ f → 0 < F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, HXFUSS.Cod Q m a (HXFUSS.code Q m a) := fun a ha => (HXFUSS.mem_labels Q m hm).1 ha
  -- step (1): clusters and coded faces
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) ∧
      Set.InjOn (HXFUSS.code Q m) ↑D ∧ (D.image (HXFUSS.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [P1F1.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (HXFUSS.code Q m) ↑D := by
      intro a ha b hb he
      exact HXFUSS.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [P1F1.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (HXFUSS.mem_gamma Q m hm).2 ⟨hl, hF⟩
  -- step (2): positions
  have hord : Q.chi.order = χ.order := by
    show orderOf ((P1F1.swapC χ).prod true * (P1F1.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [P1F1.swapC_prod, P1F1.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : HXFUSS.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := P1F1.swapC_prod χ e
      rw [h1, h2, h3, ih, Bool.not_not]
  have halt' : ∀ k : ℕ, (RSIDE.alt Q false k : W) = altProd (χ.prod true) (χ.prod false) k := fun k => halt k false
  have hgrp : ∀ (s : ℕ) (i : B), HXRF.grp Q (RSIDE.uw Q F16.Refl.S (s - 1)) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
    intro s i
    show CoxeterSystem.geometricRepresentation cs (RSIDE.alt Q false (s - 1)) (simpleRoot i) = _
    rw [halt']
  have hslAux : ∀ (s : ℕ) (i : B) (b : B →₀ ℝ), 1 ≤ s → s ≤ χ.order →
      (RSIDE.InSlice Q F16.Refl.S s i b ↔ (χ.colour i = decide (s % 2 = 1) ∧
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b)) := by
    intro s i b h1 h2
    unfold RSIDE.InSlice
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, -, hJ, hb⟩ | ⟨h0, -⟩)
      · omega
      · refine ⟨(_root_.P1MIN5.bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((_root_.P1MIN5.bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = HXFUSS.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := HXFUSS.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (HXFUSS.Fr true)).2.2.2.2
    have h2' : HXFUSS.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (HXFUSS.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {HXFUSS.slc Q true b} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → P1OF.pos χ m a = HXFUSS.pos Q true (HXFUSS.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => HXFUSS.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos HXFUSS.pos
      rw [if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi), if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi),
        if_neg (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_pos e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := HXFUSS.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_neg e1, if_pos e2, if_neg (by omega), HXFUSS.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  -- step (3): minimal over `f` in the paper's sense gives minimal in the coded sense
  have hMinT : ∀ D, IsCl χ m D → f ⊆ D → P1F3R.MinOver χ m ρ D f →
      ∀ x ∈ D.image (HXFUSS.code Q m), x ∉ f.image (HXFUSS.code Q m) → HXFUSS.Min Q m true (D.image (HXFUSS.code Q m)) x := by
    intro D hD hfD hMD x hx hxf l hl hlD hlt hF
    obtain ⟨hlabD, -, hinjD, -⟩ := hclD D hD
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have hkf : k ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
    obtain ⟨a, hcl⟩ : ∃ a, HXFUSS.Cod Q m a l := ⟨_, HXFUSS.icode_cod Q m hl⟩
    have hcl' : HXFUSS.code Q m a = l := HXFUSS.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (HXFUSS.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
    have hkL : k ∈ labelsM cs m := hlabD k hk
    have hpa := hposb a (by rw [hcl']; exact hcl)
    have hpk := hposb k (hcodL k hkL)
    have hρ' : ρ a < ρ k := hρ.2 a haL k hkL (by rw [hpa, hpk, hcl']; exact hlt)
    have haD : a ∉ D.erase k := fun h =>
      hlD (by rw [← hcl']; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h))
    have hmine : IsCl χ m (insert a (D.erase k)) := by
      refine hclI _ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact haL
        · exact hlabD b (Finset.mem_of_mem_erase hb)
      · have heq : (insert a (D.erase k)).image (HXFUSS.code Q m) =
            insert l ((D.image (HXFUSS.code Q m)).erase (HXFUSS.code Q m k)) := by
          rw [Finset.image_insert, hcl']
          congr 1
          ext y
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨b, ⟨hbk, hb⟩, rfl⟩
            exact ⟨fun h => hbk (hinjD hb hk h), b, hb, rfl⟩
          · rintro ⟨hyk, b, hb, rfl⟩
            exact ⟨b, ⟨fun h => hyk (by rw [h]), hb⟩, rfl⟩
        rw [heq]
        convert hF using 2
      · have hpos : 0 < D.card := Finset.card_pos.2 ⟨k, hk⟩
        have hDc := hD.2
        rw [Finset.card_insert_of_notMem haD, Finset.card_erase_of_mem hk]
        omega
    apply hMD k hk hkf a haL hρ'
    convert hmine
  -- step (4): the first cluster over `f`
  have hsame : ∀ D, IsCl χ m D → f ⊆ D → P1F3R.MinOver χ m ρ D f → D = C := by
    intro D hD hfD hMD
    obtain ⟨hlD, hFD, hiD, hcD⟩ := hclD D hD
    obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
    have he := HXFUSS.uniq Q m hm (m * HXFUSS.hh Q + 2) true _ _ (f.image (HXFUSS.code Q m)) hFD hcD hFC hcC
      (Finset.image_subset_image hfD) (Finset.image_subset_image hfC) (hMinT D hD hfD hMD) (hMinT C hC hfC hMin)
      (fun y hy _ => by have := HXFUSS.pos_le Q m (hFD.1 y hy); omega)
    have hsub : ∀ (E E' : Finset ((B →₀ ℝ) × ℕ)), (∀ a ∈ E, a ∈ labelsM cs m) → (∀ a ∈ E', a ∈ labelsM cs m) →
        E.image (HXFUSS.code Q m) = E'.image (HXFUSS.code Q m) → E ⊆ E' := by
      intro E E' hE hE' hEE a ha
      have hm' : HXFUSS.code Q m a ∈ E'.image (HXFUSS.code Q m) := by
        rw [← hEE]
        exact Finset.mem_image_of_mem _ ha
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hm'
      have := HXFUSS.cod_inj Q m (hcodL a (hE a ha)) (by rw [← hab]; exact hcodL b (hE' b hb))
      rw [this]
      exact hb
    exact Finset.Subset.antisymm (hsub D C hlD hlC he) (hsub C D hlC hlD he.symm)
  let lk : Finset ((B →₀ ℝ) × ℕ) → List ℕ := fun D => (D.image ρ).sort (· ≤ ·)
  have hleast : ∀ D, IsCl χ m D → f ⊆ D → (∀ D', IsCl χ m D' → f ⊆ D' → lk D ≤ lk D') → D = C := by
    intro D hD hfD hle
    apply hsame D hD hfD
    apply P1F3R.minimal_of_D χ m ρ hρ D f hD
    intro k hkD
    by_contra hkf
    unfold P1OF.Dset at hkD
    obtain ⟨hk, C', hC', hsub, hlex⟩ := Finset.mem_filter.1 hkD
    have hfC' : f ⊆ C' := fun a ha => hsub (by convert (Finset.mem_erase.2 ⟨fun h => hkf (h ▸ ha), hfD ha⟩ : a ∈ D.erase k) using 2)
    have h1 := hle C' hC' hfC'
    have h2 : lk C' < lk D := List.lex_lt.1 (by unfold P1OF.lexLt at hlex; exact hlex)
    exact absurd h1 (not_le.2 h2)
  have hne : ((gammaP χ m).filter (fun D => D.card = Fintype.card B ∧ f ⊆ D)).Nonempty :=
    ⟨C, Finset.mem_filter.2 ⟨hC.1, hC.2, hfC⟩⟩
  obtain ⟨A, hA, hAmin⟩ := Finset.exists_min_image _ lk hne
  obtain ⟨hA1, hA2, hA3⟩ := Finset.mem_filter.1 hA
  have hAC : A = C := hleast A ⟨hA1, hA2⟩ hA3 fun D' hD' hfD' => hAmin D' (Finset.mem_filter.2 ⟨hD'.1, hD'.2, hfD'⟩)
  have hfirst : IsFirst χ m ρ C f := by
    refine ⟨hC, hfC, fun D hD hfD hDC => ?_⟩
    have hle : lk C ≤ lk D := by
      rw [← hAC]
      exact hAmin D (Finset.mem_filter.2 ⟨hD.1, hD.2, hfD⟩)
    rcases lt_or_eq_of_le hle with hlt | heq
    · unfold P1OF.lexLt
      exact List.lex_lt.2 hlt
    · exfalso
      apply hDC
      apply hleast D hD hfD
      intro D' hD' hfD'
      rw [← heq, ← hAC]
      exact hAmin D' (Finset.mem_filter.2 ⟨hD'.1, hD'.2, hfD'⟩)
  -- step (5): the walls
  obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
    rw [HXFUSS.bf_expand Q r (HXRF.lam Q v), HXFUSS.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      apply LD1Aux.lam_pair
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [HXFUSS.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  have hpair : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → ∀ r : B →₀ ℝ,
      bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = bf Q r (lamL χ a) := by
    intro a hc r
    have hL (v : B →₀ ℝ) : bf Q r (HXFUSS.L Q true v) = bf Q r (TWU.lamV χ v) := by
      rw [HXFUSS.L, HXFUSS.bf_smul, hlam]
      simp [HXFUSS.sg]
    rcases hc with ⟨hp, h1, h2, he⟩ | ⟨i, hi, ha, he⟩ | ⟨j, hj, ha, he⟩
    · rw [he, HXFUSS.vec, if_pos ⟨h1, h2⟩]
      exact hL _
    · rw [he, ha]
      change bf Q r (if 1 ≤ 0 ∧ 0 ≤ m then HXFUSS.L Q true (simpleRoot i) else -HXFUSS.L Q true (simpleRoot i)) = bf Q r (TWU.lamV χ (-simpleRoot i))
      rw [if_neg (by omega), ← HXFUSS.L_neg, hL]
    · rw [he, ha]
      simp only [HXFUSS.vec, Nat.not_succ_le_self, and_false, if_false, lamL]
      rw [← HXFUSS.L_neg, hL]
  have hperpL (a) (hc : HXFUSS.Cod Q m a (HXFUSS.code Q m a)) (r : B →₀ ℝ) :
      (bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = 0 ↔ bf Q r (lamL χ a) = 0) := by
    rw [hpair a hc]
  have hwall := P1MIN2.l44_proved B W M cs hirr χ m hm C hC
  have hwuniq : ∀ k ∈ C, ∀ v : B →₀ ℝ, v ∈ positiveRoots cs →
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M v (lamL χ a) = 0) → v = wallR cs (lamL χ) C k := by
    intro k hk v hv hvo
    obtain ⟨hwp, hwo, hwk⟩ := hwall k hk
    generalize hw : wallR cs (lamL χ) C k = w at hwp hwo hwk ⊢
    have hu : v - (F16.CoxeterMatrix.geometricForm M v (lamL χ k) / F16.CoxeterMatrix.geometricForm M w (lamL χ k)) • w
        = 0 := by
      refine HXFUSS.perp_full Q m hFC hcC fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
      show F16.CoxeterMatrix.geometricForm M _ (lamL χ a) = 0
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hak : a = k
      · rw [hak, div_mul_cancel₀ _ hwk, sub_self]
      · rw [hvo a ha hak, hwo a ha hak, mul_zero, sub_zero]
    generalize ht : F16.CoxeterMatrix.geometricForm M v (lamL χ k) / F16.CoxeterMatrix.geometricForm M w (lamL χ k) = t
      at hu
    have hvt : v = t • w := sub_eq_zero.1 hu
    have hn1 := F73.RootApi.form_root_self cs hv.1
    have hn2 := F73.RootApi.form_root_self cs hwp.1
    rw [hvt] at hn1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hn2, mul_one] at hn1
    rcases mul_self_eq_one_iff.1 hn1 with h | h
    · rw [hvt, h, one_smul]
    · exfalso
      rw [hvt, h, neg_one_smul] at hv
      exact HXFUSS.not_both Q hwp hv
  have hdec : ∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
      x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k := by
    intro x hx
    obtain ⟨c, g, hcg, hxs⟩ := (HXFUSS.key_lemma Q m hm hFC hcC (Finset.image_subset_image hfC)
      (hMinT C hC hfC hMin)).2 x hx.1 (fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        exact (hperpL a (hcodL a (hlC a (hfC ha))) x).2 (hx.2 a ha))
    have hkf' : ∀ k ∈ C \ f, HXFUSS.code Q m k ∉ f.image (HXFUSS.code Q m) := by
      intro k hk h
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
      exact (Finset.mem_sdiff.1 hk).2 (hiC (hfC hb) (Finset.mem_sdiff.1 hk).1 hbe ▸ hb)
    have hgk : ∀ k ∈ C \ f, g (HXFUSS.code Q m k) = wallR cs (lamL χ) C k := by
      intro k hk
      obtain ⟨hkC, -⟩ := Finset.mem_sdiff.1 hk
      obtain ⟨-, hgp, hgo⟩ := hcg _ (Finset.mem_image_of_mem _ hkC) (hkf' k hk)
      refine hwuniq k hkC _ hgp fun a ha hak => ?_
      exact (hperpL a (hcodL a (hlC a ha)) _).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hkC h))
    have hS : (C.image (HXFUSS.code Q m)).filter (fun y => y ∉ f.image (HXFUSS.code Q m)) = (C \ f).image (HXFUSS.code Q m) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hy⟩
        exact ⟨k, ⟨hk, fun h => hy ⟨k, h, rfl⟩⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hkf⟩, rfl⟩
        refine ⟨⟨k, hk, rfl⟩, ?_⟩
        rintro ⟨b, hb, hbe⟩
        exact hkf (hiC (hfC hb) hk hbe ▸ hb)
    refine ⟨fun k => c (HXFUSS.code Q m k), fun k hk =>
      (hcg _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hk).1) (hkf' k hk)).1, ?_⟩
    rw [hxs, hS, Finset.sum_image (hiC.mono fun z hz => (Finset.mem_sdiff.1 hz).1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hgk k hk]
  have hsign : ∀ x ∈ PhiP cs χ f, ∀ a ∈ C, a ∉ f →
      0 ≤ bf Q x (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a) := by
    intro x hx a ha haf
    obtain ⟨c, hc, hxs⟩ := hdec x hx
    have hval : bf Q x (lamL χ a) = c a * bf Q (wallR cs (lamL χ) C a) (lamL χ a) := by
      rw [hxs, HXFUSS.bf_sum Q, Finset.sum_eq_single_of_mem a (Finset.mem_sdiff.2 ⟨ha, haf⟩)]
      · rw [HXFUSS.smul_bf Q]
      · intro b hb hba
        rw [HXFUSS.smul_bf Q]
        have h0 : bf Q (wallR cs (lamL χ) C b) (lamL χ a) = 0 :=
          (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a ha (Ne.symm hba)
        rw [h0, mul_zero]
    rw [hval, mul_assoc]
    exact mul_nonneg (hc a (Finset.mem_sdiff.2 ⟨ha, haf⟩)) (mul_self_nonneg _)
  have hsub1 : (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) ⊆ PiF cs χ f := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.1 hk
    obtain ⟨hwp, hwo, hwk⟩ := hwall k hkC
    have hPhi : wallR cs (lamL χ) C k ∈ PhiP cs χ f :=
      ⟨hwp, fun a ha => hwo a (hfC ha) fun h => hkf (h ▸ ha)⟩
    refine ⟨hPhi, ?_⟩
    rintro ⟨s, c, hs, hc, hsum⟩
    have hzero : ∀ x ∈ s, c x ≠ 0 → False := by
      intro x hx hcx
      obtain ⟨hxP, hxr⟩ := hs (Finset.mem_coe.2 hx)
      apply hxr
      rw [Set.mem_singleton_iff]
      refine hwuniq k hkC x hxP.1 fun a ha hak => ?_
      by_cases haf : a ∈ f
      · exact hxP.2 a haf
      · have h1 : bf Q (wallR cs (lamL χ) C k) (lamL χ a) = 0 := hwo a ha hak
        have hsum0 : ∑ y ∈ s, c y * (bf Q y (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a)) = 0 := by
          have h2 : bf Q (∑ y ∈ s, c y • y) (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a) = 0 := by
            rw [← hsum, h1, zero_mul]
          rw [← h2, HXFUSS.bf_sum Q, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [HXFUSS.smul_bf Q]
          ring
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
          mul_nonneg (hc y hy) (hsign y (hs (Finset.mem_coe.2 hy)).1 a ha haf)).1 hsum0 x hx
        rcases mul_eq_zero.1 hterm with h | h
        · exact absurd h hcx
        · rcases mul_eq_zero.1 h with h | h
          · exact h
          · exact absurd h (hwall a ha).2.2
    have hz : wallR cs (lamL χ) C k = 0 := by
      rw [hsum]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hcx : c x = 0
      · rw [hcx, zero_smul]
      · exact (hzero x hx hcx).elim
    exact F16.Glue.root_ne_zero cs hwp.1 hz
  have hsub2 : PiF cs χ f ⊆ (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) := by
    intro r hr
    by_contra hni
    obtain ⟨c, hc, hrs⟩ := hdec r hr.1
    have hwinj : Set.InjOn (wallR cs (lamL χ) C) ↑(C \ f) := by
      intro a ha b hb he
      by_contra hab
      exact (hwall a (Finset.mem_sdiff.1 ha).1).2.2
        (by rw [he]; exact (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a (Finset.mem_sdiff.1 ha).1 hab)
    apply hr.2
    refine ⟨(C \ f).image (wallR cs (lamL χ) C),
      fun v => ∑ k ∈ (C \ f).filter (fun k => wallR cs (lamL χ) C k = v), c k, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.1 hk
      refine ⟨⟨(hwall k hkC).1, fun a ha => (hwall k hkC).2.1 a (hfC ha) fun h => hkf (h ▸ ha)⟩, fun h => hni ?_⟩
      rw [Set.mem_singleton_iff] at h
      rw [← h]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk)
    · intro v _
      exact Finset.sum_nonneg fun k hk => hc k (Finset.mem_filter.1 hk).1
    · rw [Finset.sum_image hwinj, hrs]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : ∑ k' ∈ (C \ f).filter (fun k' => wallR cs (lamL χ) C k' = wallR cs (lamL χ) C k), c k' = c k :=
        Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨hk, rfl⟩)
          fun b hb hbk => absurd (hwinj (Finset.mem_filter.1 hb).1 hk (Finset.mem_filter.1 hb).2) hbk
      beta_reduce
      rw [h1]
  refine ⟨⟨hfirst, Set.Subset.antisymm hsub1 hsub2⟩, ?_⟩
  intro k hk hkf
  have hkcode : HXFUSS.code Q m k ∉ f.image (HXFUSS.code Q m) := by
    intro h
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp h
    exact hkf (hiC (hfC hb) hk he ▸ hb)
  have hmin := hMinT C hC hfC hMin _ (Finset.mem_image_of_mem _ hk) hkcode
  obtain ⟨hr, horth, hn⟩ := hwall k hk
  let r := wallR cs (lamL χ) C k
  have hval := hpair k (hcodL k (hlC k hk)) r
  change 0 < bf Q r (lamL χ k)
  rw [← hval]
  apply HXFUSS.sign Q m hm _ true _ _ r hFC (Finset.mem_image_of_mem _ hk) rfl hmin hr
  · intro y hy hyk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [hpair b (hcodL b (hlC b hb))]
    exact horth b hb fun e => hyk (e ▸ rfl)
  · rw [hval]
    exact hn

end P1MIN5

open F1 F16 FUSS P1OF

/-- The restriction-face description for the paper's order. -/
theorem thm52_proved : P1FCP.THM52 := by
  have h45 : P1F3R.LEM45 := by
    intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C f hC hfC hMin
    exact (P1MIN5.first_face_walls cs hirr χ m hm ρ hρ C f hC hfC hMin).1
  exact P1F4R.unitProof_THM52R (P1F3R.unitProof_COR46R h45) P1MIN3.s51_proved
    P1MIN2.l44_proved P1MIN1.pos_proved P1MIN1.dich_proved

/-- At a label outside the restriction face the positive wall root pairs positively with its vector. -/
theorem positiveWall {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) : P1FCP.SIGN cs χ m ρ (fun _ => 1) := by
  classical
  refine ⟨fun _ => Or.inl rfl, ?_⟩
  intro C hC
  let D := Dset χ m ρ C
  have hmin := P1F3R.minimal_of_D χ m ρ hρ C D hC (subset_refl _)
  have h := (P1MIN5.first_face_walls cs hirr χ m hm ρ hρ C D hC
    (P1F3R.Dset_sub' χ m ρ C) hmin).2
  simpa only [one_smul] using h

/-- Enumerate a finite set in the strict order of its distinct keys. -/
theorem enumerateByKey {α β : Type*} [LinearOrder β]
    (s : Finset α) (fallback : α) (key : α → β) (hinj : Set.InjOn key ↑s) :
    ∃ (N : ℕ) (p : ℕ → α), (∀ i < N, p i ∈ s) ∧
      (∀ a ∈ s, ∃ i < N, p i = a) ∧
      (∀ i < N, ∀ j < N, p i = p j → i = j) ∧
      ∀ i j, i < j → j < N → key (p i) < key (p j) := by
  classical
  let : LinearOrder ↥s := LinearOrder.lift' (fun a : s => key a.val)
    (fun a b h => Subtype.ext (hinj a.property b.property h))
  let N := Fintype.card ↥s
  let e : Fin N ≃o ↥s := Fintype.orderIsoFinOfCardEq _ rfl
  let p (i : ℕ) : α := if h : i < N then (e ⟨i, h⟩).val else fallback
  have hp (i : ℕ) (h : i < N) : p i = (e ⟨i, h⟩).val := by simp [p, h]
  refine ⟨N, p, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hp i hi]
    exact (e ⟨i, hi⟩).property
  · intro a ha
    obtain ⟨i, hi⟩ := e.surjective (⟨a, ha⟩ : s)
    exact ⟨i.val, i.isLt, (hp i i.isLt).trans (congrArg Subtype.val hi)⟩
  · intro i hi j hj heq
    rw [hp i hi, hp j hj] at heq
    exact congrArg Fin.val (e.injective (Subtype.ext heq))
  · intro i j hij hj
    rw [hp i (hij.trans hj), hp j hj]
    exact e.strictMono (show (⟨i, hij.trans hj⟩ : Fin N) < ⟨j, hj⟩ from hij)

theorem paperListExists {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) : P1FCP.LISTEX cs χ m ρ := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let pairs := ((gammaP χ m).filter fun C => C.card = Fintype.card B) ×ˢ
    (Finset.univ : Finset W)
  have mem_pairs (p : Finset ((B →₀ ℝ) × ℕ) × W) : p ∈ pairs ↔ IsCl χ m p.1 := by
    simp [pairs, IsCl]
  have sub_labels {C} (hc : IsCl χ m C) : C ⊆ labelsM cs m :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hc.1).1
  let ranks (C : Finset ((B →₀ ℝ) × ℕ)) := (C.image ρ).sort (· ≤ ·)
  let number (z : W) := ((Fintype.equivFin W) z).val
  let key (p : Finset ((B →₀ ℝ) × ℕ) × W) := cs.length p.2 :: number p.2 :: ranks p.1
  have hinj : Set.InjOn key ↑pairs := by
    intro p hp q hq h
    obtain ⟨hz, hr⟩ := List.cons.inj (List.cons.inj h).2
    apply Prod.ext
    · apply (Finset.image_eq_image_iff_of_injOn hρ.1
        (sub_labels ((mem_pairs p).mp hp)) (sub_labels ((mem_pairs q).mp hq))).mp
      simpa only [ranks, Finset.sort_toFinset] using congrArg List.toFinset hr
    · exact (Fintype.equivFin W).injective (Fin.ext hz)
  obtain ⟨N, p, hmem, hcov, huniq, hord⟩ := enumerateByKey pairs (∅, 1) key hinj
  refine ⟨N, fun i => (p i).1, fun i => (p i).2, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (mem_pairs (p i)).mp (hmem i hi)
  · intro C z hC
    obtain ⟨i, hi, heq⟩ := hcov (C, z) ((mem_pairs (C, z)).mpr hC)
    exact ⟨i, hi, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro i hi j hj hC hz
    exact huniq i hi j hj (Prod.ext hC hz)
  · intro i j hij hj
    have h := hord i j hij hj
    change List.Lex (· < ·) (cs.length (p i).2 :: number (p i).2 :: ranks (p i).1)
      (cs.length (p j).2 :: number (p j).2 :: ranks (p j).1) at h
    refine ⟨List.head_le_of_lt h, ?_⟩
    intro hz
    change (p i).2 = (p j).2 at hz
    rw [hz] at h
    exact List.lex_cons_iff.mp (List.lex_cons_iff.mp h)

/-- Refine the position of each label by its index in the finite label set. -/
theorem labelOrderExists {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    ∃ ρ, IsLabOrd cs χ m ρ := by
  classical
  let s := labelsM cs m
  let n := Fintype.card ↥s
  let index := Fintype.equivFin ↥s
  let tag (a : (B →₀ ℝ) × ℕ) := if h : a ∈ s then (index ⟨a, h⟩).val else 0
  let ρ (a : (B →₀ ℝ) × ℕ) := pos χ m a * n + tag a
  have small (a) (ha : a ∈ s) : tag a < n := by
    simpa only [tag, dif_pos ha] using (index ⟨a, ha⟩).isLt
  have inc (a) (ha : a ∈ s) (b) (hlt : pos χ m a < pos χ m b) : ρ a < ρ b := calc
    ρ a < pos χ m a * n + n := Nat.add_lt_add_left (small a ha) _
    _ = (pos χ m a + 1) * n := (Nat.succ_mul _ _).symm
    _ ≤ pos χ m b * n := Nat.mul_le_mul_right n hlt
    _ ≤ ρ b := Nat.le_add_right _ _
  refine ⟨ρ, ?_, fun a ha b _ h => inc a ha b h⟩
  intro a ha b hb h
  have hp : pos χ m a = pos χ m b := by
    rcases lt_trichotomy (pos χ m a) (pos χ m b) with hlt | heq | hgt
    · exact ((inc a ha b hlt).ne h).elim
    · exact heq
    · exact ((inc b hb a hgt).ne h.symm).elim
  change pos χ m a * n + tag a = pos χ m b * n + tag b at h
  rw [hp] at h
  have ht := Nat.add_left_cancel h
  simp only [tag, dif_pos (show a ∈ s from ha), dif_pos (show b ∈ s from hb)] at ht
  exact congrArg Subtype.val (index.injective (Fin.ext ht))

end HXP1C75AAux

namespace HXP1C75AAux

open F1 P1C75A

attribute [local instance high] Finset.decidableDforallFinset
variable {V : Type*} [LinearOrder V]

private theorem mem_link (Δ : Finset (Finset V)) (s t : Finset V) :
    t ∈ link Δ s ↔ t ∈ Δ ∧ Disjoint t s ∧ t ∪ s ∈ Δ := by
  simp [link]

omit [LinearOrder V] in
private theorem mem_faces (Δ : Finset (Finset V)) (n : ℤ) (s : Finset V) :
    s ∈ faces Δ n ↔ s ∈ Δ ∧ (s.card : ℤ) = n + 1 := by
  simp [faces]

private theorem isComplex_link (Δ : Finset (Finset V)) (s : Finset V) (hΔ : IsComplex Δ) (hs : s ∈ Δ) :
    IsComplex (link Δ s) := by
  refine ⟨?_, ?_⟩
  · rw [mem_link]
    exact ⟨hΔ.1, Finset.disjoint_empty_left s, by rw [Finset.empty_union]; exact hs⟩
  · intro t ht u hu
    rw [mem_link] at ht ⊢
    exact ⟨hΔ.2 t ht.1 u hu, Finset.disjoint_of_subset_left hu ht.2.1,
      hΔ.2 _ ht.2.2 _ (Finset.union_subset_union hu (subset_refl s))⟩

private theorem link_empty (Δ : Finset (Finset V)) : link Δ ∅ = Δ := by
  ext s; simp [link]

private theorem link_link (Δ : Finset (Finset V)) (s t : Finset V) (hΔ : IsComplex Δ) (ht : t ∈ link Δ s) :
    link (link Δ s) t = link Δ (s ∪ t) := by
  rw [mem_link] at ht
  obtain ⟨_, hts, _⟩ := ht
  have e : ∀ u : Finset V, u ∪ t ∪ s = u ∪ (s ∪ t) := fun u => by
    rw [Finset.union_assoc, Finset.union_comm t s]
  ext u
  simp only [mem_link]
  constructor
  · rintro ⟨⟨huΔ, hus, _⟩, hut, ⟨_, _, hutsΔ⟩⟩
    exact ⟨huΔ, Finset.disjoint_union_right.2 ⟨hus, hut⟩, (e u) ▸ hutsΔ⟩
  · rintro ⟨huΔ, hust, hustΔ⟩
    have hus : Disjoint u s := Finset.disjoint_of_subset_right Finset.subset_union_left hust
    have hut : Disjoint u t := Finset.disjoint_of_subset_right Finset.subset_union_right hust
    refine ⟨⟨huΔ, hus, hΔ.2 _ hustΔ _ ?_⟩, hut, ⟨hΔ.2 _ hustΔ _ ?_,
      Finset.disjoint_union_left.2 ⟨hus, hts⟩, (e u).symm ▸ hustΔ⟩⟩
    · exact Finset.union_subset_union (subset_refl u) Finset.subset_union_left
    · exact Finset.union_subset_union (subset_refl u) Finset.subset_union_right

private theorem exists_maximal (Δ : Finset (Finset V)) (s : Finset V) (hs : s ∈ Δ) :
    ∃ t ∈ Δ, s ⊆ t ∧ ∀ u ∈ Δ, t ⊆ u → u = t := by
  obtain ⟨t, ht, hmax⟩ :=
    Finset.exists_max_image (Δ.filter (fun u => s ⊆ u)) Finset.card
      ⟨s, Finset.mem_filter.2 ⟨hs, subset_refl s⟩⟩
  rw [Finset.mem_filter] at ht
  refine ⟨t, ht.1, ht.2, fun u hu htu => ?_⟩
  have hle := hmax u (Finset.mem_filter.2 ⟨hu, ht.2.trans htu⟩)
  exact (Finset.eq_of_subset_of_card_le htu hle).symm

private noncomputable def compVerts (Δ : Finset (Finset V)) (c : V) : Finset V :=
  open Classical in
  (Δ.biUnion id).filter (fun v => Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) c v)

/-- The connected component of `c` in `Δ`: the faces of `Δ` all of whose vertices lie in
`compVerts Δ c` (the induced subcomplex on the component's vertices; `{∅}` if `c` is no vertex). -/
private noncomputable def component (Δ : Finset (Finset V)) (c : V) : Finset (Finset V) :=
  induced Δ (compVerts Δ c)

section Aux

omit [LinearOrder V] in
private theorem card_le_dim {K : Finset (Finset V)} {t : Finset V} (ht : t ∈ K) :
    (t.card : ℤ) ≤ dim K + 1 := by
  have := Finset.le_sup (f := Finset.card) ht
  unfold dim
  omega

omit [LinearOrder V] in
private theorem exists_card_dim {K : Finset (Finset V)} (hK : K.Nonempty) :
    ∃ t ∈ K, (t.card : ℤ) = dim K + 1 := by
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup K hK Finset.card
  refine ⟨t, ht, ?_⟩
  unfold dim
  rw [he]
  omega

omit [LinearOrder V] in
private theorem dim_eq_of {K : Finset (Finset V)} {d : ℤ} {s : Finset V} (hs : s ∈ K)
    (hsd : (s.card : ℤ) = d + 1) (hle : ∀ t ∈ K, (t.card : ℤ) ≤ d + 1) : dim K = d := by
  obtain ⟨t, ht, he⟩ := exists_card_dim ⟨s, hs⟩
  have h1 := card_le_dim hs
  have h2 := hle t ht
  omega

private theorem mem_facets' {K : Finset (Finset V)} {s : Finset V} :
    s ∈ facets K ↔ s ∈ K ∧ ∀ t ∈ K, s ⊆ t → s = t := by
  simp only [facets, Finset.mem_filter]

private theorem facet_above {K : Finset (Finset V)} {s : Finset V} (hs : s ∈ K) :
    ∃ t ∈ facets K, s ⊆ t := by
  obtain ⟨t, ht, hst, hmax⟩ := exists_maximal K s hs
  exact ⟨t, mem_facets'.2 ⟨ht, fun u hu htu => (hmax u hu htu).symm⟩, hst⟩

/-- A face of the link of a vertex, with the vertex put back. -/
private theorem insert_of_mem_link {K : Finset (Finset V)} {v : V} {u : Finset V}
    (hu : u ∈ link K {v}) : insert v u ∈ K ∧ v ∉ u := by
  rw [mem_link] at hu
  obtain ⟨_, hd, hK⟩ := hu
  refine ⟨?_, Finset.disjoint_singleton_right.1 hd⟩
  rw [Finset.insert_eq, Finset.union_comm]
  exact hK

private theorem erase_mem_link {K : Finset (Finset V)} (hK : IsComplex K) {v : V} {t : Finset V}
    (ht : t ∈ K) (hv : v ∈ t) : t.erase v ∈ link K {v} := by
  rw [mem_link]
  refine ⟨hK.2 t ht _ (Finset.erase_subset v t), ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right]
    exact Finset.notMem_erase v t
  · rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hv]
    exact ht

private theorem card_erase_int {t : Finset V} {v : V} (hv : v ∈ t) :
    ((t.erase v).card : ℤ) + 1 = t.card := by
  exact_mod_cast Finset.card_erase_add_one hv

private theorem dim_link_le {K : Finset (Finset V)} (hK : IsComplex K) {v : V} (hv : {v} ∈ K) :
    dim (link K {v}) ≤ dim K - 1 := by
  obtain ⟨u, hu, hc⟩ := exists_card_dim ⟨∅, (isComplex_link K {v} hK hv).1⟩
  obtain ⟨h1, h2⟩ := insert_of_mem_link hu
  have h3 := card_le_dim h1
  rw [Finset.card_insert_of_notMem h2] at h3
  push_cast at h3
  omega

private theorem dim_link_of_pure {K : Finset (Finset V)} (hK : IsComplex K) (hp : IsPure K) {v : V}
    (hv : {v} ∈ K) : dim (link K {v}) = dim K - 1 := by
  obtain ⟨t, htf, hvt⟩ := facet_above hv
  have htK := (mem_facets'.1 htf).1
  have hct := hp t htf
  have hvt' : v ∈ t := Finset.singleton_subset_iff.1 hvt
  refine dim_eq_of (s := t.erase v) (erase_mem_link hK htK hvt') ?_ ?_
  · have := card_erase_int hvt'
    omega
  · intro u hu
    obtain ⟨h1, h2⟩ := insert_of_mem_link hu
    have h3 := card_le_dim h1
    rw [Finset.card_insert_of_notMem h2] at h3
    push_cast at h3
    omega

end Aux

section Comp

private theorem mem_compVerts' {Δ : Finset (Finset V)} {c v : V} :
    v ∈ compVerts Δ c ↔ v ∈ Δ.biUnion id ∧
      Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) c v := by
  simp only [compVerts, Finset.mem_filter]

private theorem mem_component' {Δ : Finset (Finset V)} {c : V} {ρ : Finset V} :
    ρ ∈ component Δ c ↔ ρ ∈ Δ ∧ ρ ⊆ compVerts Δ c := by
  simp only [component, induced, Finset.mem_filter]

private theorem self_mem_compVerts {Δ : Finset (Finset V)} {c : V} (hc : {c} ∈ Δ) : c ∈ compVerts Δ c :=
  mem_compVerts'.2 ⟨Finset.mem_biUnion.2 ⟨{c}, hc, Finset.mem_singleton_self c⟩,
    Relation.ReflTransGen.refl⟩

private theorem subset_compVerts {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {c u : V} {ρ : Finset V}
    (hρ : ρ ∈ Δ) (hu : u ∈ ρ) (huR : u ∈ compVerts Δ c) : ρ ⊆ compVerts Δ c := by
  intro w hw
  rw [mem_compVerts'] at huR ⊢
  refine ⟨Finset.mem_biUnion.2 ⟨ρ, hρ, hw⟩, huR.2.tail ?_⟩
  exact hΔ.2 ρ hρ _ (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw))

private theorem singleton_mem_link_of_edge {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {u w : V}
    (huw : u ≠ w) (he : ({u, w} : Finset V) ∈ Δ) : ({w} : Finset V) ∈ link Δ {u} := by
  rw [mem_link]
  refine ⟨hΔ.2 _ he _ (by simp), Finset.disjoint_singleton.2 huw.symm, ?_⟩
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact he

private theorem dim_link_edge {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) {u w : V}
    (he : ({u, w} : Finset V) ∈ Δ) : dim (link Δ {u}) = dim (link Δ {w}) := by
  rcases eq_or_ne u w with rfl | huw
  · rfl
  have hu : ({u} : Finset V) ∈ Δ := hΔ.2 _ he _ (by simp)
  have hw : ({w} : Finset V) ∈ Δ := hΔ.2 _ he _ (by simp)
  have he' : ({w, u} : Finset V) ∈ Δ := by rw [Finset.pair_comm]; exact he
  have hwu := singleton_mem_link_of_edge hΔ huw he
  have huw' := singleton_mem_link_of_edge hΔ huw.symm he'
  have h1 := dim_link_of_pure (isComplex_link Δ {u} hΔ hu) (hlk u hu) hwu
  have h2 := dim_link_of_pure (isComplex_link Δ {w} hΔ hw) (hlk w hw) huw'
  rw [link_link Δ {u} {w} hΔ hwu] at h1
  rw [link_link Δ {w} {u} hΔ huw', Finset.union_comm] at h2
  omega

private theorem dim_link_compVerts {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) {c v : V} (hv : v ∈ compVerts Δ c) :
    dim (link Δ {v}) = dim (link Δ {c}) := by
  have h := (mem_compVerts'.1 hv).2
  clear hv
  induction h with
  | refl => rfl
  | tail _ hbw ih => exact (dim_link_edge hΔ hlk hbw).symm.trans ih

/-- Every facet of a component (with pure vertex links) has `dim lk {c} + 2` vertices. -/
private theorem card_facet_component {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) {c : V} (hc : {c} ∈ Δ) {φ : Finset V}
    (hφ : φ ∈ facets (component Δ c)) : (φ.card : ℤ) = dim (link Δ {c}) + 2 := by
  obtain ⟨hφC, hφmax⟩ := mem_facets'.1 hφ
  obtain ⟨hφΔ, hφR⟩ := mem_component'.1 hφC
  have hcC : ({c} : Finset V) ∈ component Δ c :=
    mem_component'.2 ⟨hc, Finset.singleton_subset_iff.2 (self_mem_compVerts hc)⟩
  rcases φ.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exfalso
    have := hφmax {c} hcC (h ▸ Finset.empty_subset _)
    rw [h] at this
    exact Finset.singleton_ne_empty c this.symm
  have hvR := hφR hv
  have hv1 : ({v} : Finset V) ∈ Δ := hΔ.2 φ hφΔ _ (Finset.singleton_subset_iff.2 hv)
  have hel := erase_mem_link hΔ hφΔ hv
  have hfac : φ.erase v ∈ facets (link Δ {v}) := by
    refine mem_facets'.2 ⟨hel, fun ψ hψ hsub => ?_⟩
    obtain ⟨hins, hvψ⟩ := insert_of_mem_link hψ
    have hinsC : insert v ψ ∈ component Δ c :=
      mem_component'.2 ⟨hins, subset_compVerts hΔ hins (Finset.mem_insert_self v ψ) hvR⟩
    have hφsub : φ ⊆ insert v ψ := by
      rw [← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hsub
    have := hφmax _ hinsC hφsub
    rw [this, Finset.erase_insert hvψ]
  have h1 := hlk v hv1 _ hfac
  have h2 := card_erase_int hv
  have h3 := dim_link_compVerts hΔ hlk hvR
  omega

end Comp

/-! ## Internal: the connectivity lemma (Chains route) -/

section Conn

private theorem bd_apply_sum' (K : Finset (Finset V)) (m n : ℤ) (c : Chains K m) (t : faces K n) :
    bd K m n c t = ∑ s : faces K m, bdMatrix K m n t s * c s := by
  simp [bd, Matrix.mulVec, dotProduct]

/-- The vertex `x` as a `0`-chain. -/
private def pt (Δ : Finset (Finset V)) (x : V) : Chains Δ 0 :=
  fun s => if (s : Finset V) = {x} then 1 else 0

/-- The functional `ε_R(x) = Σ_{u ∈ R} x({u})` on `0`-chains. -/
private def epsR (Δ : Finset (Finset V)) (R : Finset V) (x : Chains Δ 0) : ℤ :=
  ∑ s : faces Δ 0, (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) * x s

omit [LinearOrder V] in
private theorem singleton_mem_faces {Δ : Finset (Finset V)} {x : V} (hx : {x} ∈ Δ) :
    ({x} : Finset V) ∈ faces Δ 0 := by
  rw [mem_faces]
  exact ⟨hx, by simp⟩

private theorem sum_pt {Δ : Finset (Finset V)} {x : V} (hx : {x} ∈ Δ) (f : faces Δ 0 → ℤ) :
    ∑ s : faces Δ 0, f s * pt Δ x s = f ⟨{x}, singleton_mem_faces hx⟩ := by
  rw [Finset.sum_eq_single ⟨{x}, singleton_mem_faces hx⟩]
  · simp [pt]
  · intro b _ hb
    have : (b : Finset V) ≠ {x} := fun h => hb (Subtype.ext h)
    simp [pt, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem bd_pt {Δ : Finset (Finset V)} {x : V} (hx : {x} ∈ Δ) (t : faces Δ (0 - 1)) :
    bd Δ 0 (0 - 1) (pt Δ x) t = 1 := by
  have ht : (t : Finset V) = ∅ := by
    have := (mem_faces Δ _ _).1 t.2
    rw [← Finset.card_eq_zero]
    omega
  rw [bd_apply_sum', sum_pt hx]
  simp only [bdMatrix, sign, ht, Finset.sum_singleton, Finset.erase_singleton, ite_true]
  rw [Finset.filter_false_of_mem (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact lt_irrefl x)]
  simp

private theorem epsR_pt {Δ : Finset (Finset V)} (R : Finset V) {x : V} (hx : {x} ∈ Δ) :
    epsR Δ R (pt Δ x) = if x ∈ R then 1 else 0 := by
  unfold epsR
  rw [sum_pt hx]
  simp

private theorem epsR_sub (Δ : Finset (Finset V)) (R : Finset V) (x y : Chains Δ 0) :
    epsR Δ R (x - y) = epsR Δ R x - epsR Δ R y := by
  unfold epsR
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Pi.sub_apply, mul_sub]

private theorem sum_sign_pair {e : Finset V} (he : e.card = 2) : ∑ w ∈ e, sign e w = 0 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  rw [Finset.sum_pair hab]
  rcases lt_or_gt_of_ne hab with h | h
  · simp [sign, Finset.filter_insert, Finset.filter_singleton, h, not_lt_of_gt h]
  · simp [sign, Finset.filter_insert, Finset.filter_singleton, h, not_lt_of_gt h]

/-- `ε_R` kills every boundary of a `1`-chain when no edge leaves `R`. -/
private theorem epsR_bd {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) (R : Finset V)
    (hR : ∀ ρ ∈ Δ, ∀ u ∈ ρ, u ∈ R → ρ ⊆ R) (m : ℤ) (hm : m = 1) (y : Chains Δ m) :
    epsR Δ R (bd Δ m 0 y) = 0 := by
  unfold epsR
  simp_rw [bd_apply_sum', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  have hrw : ∀ s : faces Δ 0, (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) *
      (bdMatrix Δ m 0 s e * y e) =
      ((if (s : Finset V) ⊆ R then (1 : ℤ) else 0) * bdMatrix Δ m 0 s e) * y e :=
    fun s => by ring
  simp_rw [hrw]
  rw [← Finset.sum_mul]
  suffices hz : ∑ s : faces Δ 0, (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) *
      bdMatrix Δ m 0 s e = 0 by rw [hz, zero_mul]
  obtain ⟨heΔ, hec⟩ := (mem_faces Δ _ _).1 e.2
  have hec2 : (e : Finset V).card = 2 := by omega
  have hmem : ∀ w ∈ (e : Finset V), (e : Finset V).erase w ∈ faces Δ 0 := by
    intro w hw
    rw [mem_faces]
    refine ⟨hΔ.2 _ heΔ _ (Finset.erase_subset w _), ?_⟩
    have := card_erase_int hw
    omega
  unfold bdMatrix
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ w ∈ (e : Finset V), (∑ s : faces Δ 0,
      (if (s : Finset V) ⊆ R then (1 : ℤ) else 0) *
        (if (e : Finset V).erase w = (s : Finset V) then sign (e : Finset V) w else 0)) =
      (if (e : Finset V).erase w ⊆ R then (1 : ℤ) else 0) * sign (e : Finset V) w := by
    intro w hw
    rw [Finset.sum_eq_single ⟨_, hmem w hw⟩]
    · simp
    · intro b _ hb
      have : (e : Finset V).erase w ≠ (b : Finset V) := fun h => hb (Subtype.ext h.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hinner]
  by_cases hsub : (e : Finset V) ⊆ R
  · have : ∀ w ∈ (e : Finset V), (if (e : Finset V).erase w ⊆ R then (1 : ℤ) else 0) *
        sign (e : Finset V) w = sign (e : Finset V) w := by
      intro w _
      rw [ite_eq_left ((Finset.erase_subset w _).trans hsub), one_mul]
    rw [Finset.sum_congr rfl this]
    exact sum_sign_pair hec2
  · refine Finset.sum_eq_zero (fun w hw => ?_)
    rw [ite_eq_right, zero_mul]
    intro hsR
    have hne : ((e : Finset V).erase w).Nonempty := by
      rw [← Finset.card_pos]
      have := card_erase_int hw
      omega
    obtain ⟨u, hu⟩ := hne
    exact hsub (hR _ heΔ u (Finset.mem_of_mem_erase hu) (hsR hu))

/-- if `H~_0(Δ) = 0`, every vertex lies in the component of every vertex. -/
private theorem mem_compVerts_of_H0 {Δ : Finset (Finset V)} (hΔ : IsComplex Δ)
    (h0 : Subsingleton (homology Δ 0)) {c v : V} (hc : {c} ∈ Δ) (hv : {v} ∈ Δ) :
    v ∈ compVerts Δ c := by
  by_contra hvR
  have hR : ∀ ρ ∈ Δ, ∀ u ∈ ρ, u ∈ compVerts Δ c → ρ ⊆ compVerts Δ c :=
    fun ρ hρ u hu huR => subset_compVerts hΔ hρ hu huR
  have hz : pt Δ v - pt Δ c ∈ LinearMap.ker (bd Δ 0 (0 - 1)) := by
    rw [LinearMap.mem_ker, map_sub]
    funext t
    rw [Pi.sub_apply, bd_pt hv, bd_pt hc]
    rfl
  have h := Subsingleton.elim
    (Submodule.Quotient.mk ⟨pt Δ v - pt Δ c, hz⟩ : homology Δ 0) 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 h
  have := epsR_bd hΔ (compVerts Δ c) hR (0 + 1) (by norm_num) y
  rw [hy] at this
  simp only [Submodule.coe_subtype] at this
  rw [epsR_sub, epsR_pt _ hv, epsR_pt _ hc, ite_eq_right hvR, ite_eq_left (self_mem_compVerts hc)] at this
  norm_num at this

end Conn

/-- the library's `component_isPure`. -/
private theorem component_isPure' (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) (c : V) (hc : {c} ∈ Δ) :
    IsPure (component Δ c) := by
  have hcC : ({c} : Finset V) ∈ component Δ c :=
    mem_component'.2 ⟨hc, Finset.singleton_subset_iff.2 (self_mem_compVerts hc)⟩
  obtain ⟨t, htf, -⟩ := facet_above hcC
  have hdim : dim (component Δ c) = dim (link Δ {c}) + 1 := by
    refine dim_eq_of (mem_facets'.1 htf).1 ?_ ?_
    · rw [card_facet_component hΔ hlk hc htf]; ring
    · intro u hu
      obtain ⟨φ, hφ, huφ⟩ := facet_above hu
      have := card_facet_component hΔ hlk hc hφ
      have := Finset.card_le_card huφ
      omega
  intro φ hφ
  rw [card_facet_component hΔ hlk hc hφ, hdim]
  ring

section CMPure

private theorem isCM_link {Δ : Finset (Finset V)} (h : IsCM Δ) {s : Finset V} (hs : s ∈ Δ) :
    IsCM (link Δ s) := by
  refine ⟨isComplex_link Δ s h.1 hs, fun t ht i hi => ?_⟩
  have hst : s ∪ t ∈ Δ := by
    rw [mem_link] at ht
    rw [Finset.union_comm]
    exact ht.2.2
  rw [link_link Δ s t h.1 ht] at hi ⊢
  exact h.2 _ hst i hi

private theorem pure_of_dim_le_zero {Δ : Finset (Finset V)} (h : dim Δ ≤ 0) : IsPure Δ := by
  intro s hs
  obtain ⟨hsΔ, hmax⟩ := mem_facets'.1 hs
  have h1 := card_le_dim hsΔ
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · obtain ⟨t, ht, htc⟩ := exists_card_dim ⟨∅, hsΔ⟩
    have := hmax t ht (Finset.empty_subset _)
    subst this
    simp only [Finset.card_empty, Nat.cast_zero] at htc ⊢
    omega
  · have := Finset.card_pos.2 ⟨v, hv⟩
    omega

private theorem isPure_of_isCM_aux (n : ℕ) :
    ∀ Δ : Finset (Finset V), IsCM Δ → dim Δ + 1 ≤ n → IsPure Δ := by
  induction n with
  | zero => intro Δ _ hn; exact pure_of_dim_le_zero (by push_cast at hn; omega)
  | succ n ih =>
    intro Δ h hn
    by_cases hd : dim Δ ≤ 0
    · exact pure_of_dim_le_zero hd
    rw [not_le] at hd
    have hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v}) := fun v hv =>
      ih _ (isCM_link h hv) (by have := dim_link_le h.1 hv; push_cast at hn; omega)
    obtain ⟨t, ht, htc⟩ := exists_card_dim ⟨∅, h.1.1⟩
    have htne : t.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨c, hct⟩ := htne
    have hc : ({c} : Finset V) ∈ Δ := h.1.2 t ht _ (Finset.singleton_subset_iff.2 hct)
    have h0 : Subsingleton (homology Δ 0) := by
      have := h.2 ∅ h.1.1 0 (by rw [link_empty]; omega)
      rwa [link_empty] at this
    have hcomp : component Δ c = Δ := by
      ext ρ
      rw [mem_component']
      refine ⟨fun hρ => hρ.1, fun hρ => ⟨hρ, fun w hw => ?_⟩⟩
      exact mem_compVerts_of_H0 h.1 h0 hc (h.1.2 ρ hρ _ (Finset.singleton_subset_iff.2 hw))
    have := component_isPure' Δ h.1 hlk c hc
    rwa [hcomp] at this

end CMPure

private theorem isPure_of_isCM {K : Finset (Finset V)} (hK : IsCM K) : IsPure K :=
  isPure_of_isCM_aux (dim K + 1).toNat K hK (Int.self_le_toNat _)

/-- In a pure complex, taking the link of a face lowers dimension by its cardinality. -/
private theorem dim_link_face {K : Finset (Finset V)} (hK : IsComplex K) (hp : IsPure K)
    {s : Finset V} (hs : s ∈ K) : dim (link K s) = dim K - s.card := by
  obtain ⟨F, hF, hsub⟩ := facet_above hs
  have hFK := (mem_facets'.mp hF).1
  have hsz := hp _ hF
  have hd : F \ s ∈ link K s := (mem_link _ _ _).2
    ⟨hK.2 _ hFK _ Finset.sdiff_subset, Finset.sdiff_disjoint,
     by rwa [Finset.sdiff_union_of_subset hsub]⟩
  apply dim_eq_of hd
  · have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · intro t ht
    obtain ⟨_, hdisj, hts⟩ := (mem_link _ _ _).1 ht
    have := card_le_dim hts
    rw [Finset.card_union_of_disjoint hdisj] at this
    omega

/-- Away from the deleted vertex, links commute with vertex deletion. -/
private theorem link_del (K : Finset (Finset V)) (s : Finset V) (v : V) (hv : v ∉ s) :
    link (del K v) s = del (link K s) v := by
  ext t
  simp only [link, del, Finset.mem_filter, Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨htK, hvt⟩, hd, hu, -⟩
    exact ⟨⟨htK, hd, hu⟩, hvt⟩
  · rintro ⟨⟨htK, hd, hu⟩, hvt⟩
    exact ⟨⟨htK, hvt⟩, hd, hu, hvt, hv⟩

theorem isDCM_link {K : Finset (Finset V)} (hK : IsDCM K) {s : Finset V} (hs : s ∈ K) :
    IsDCM (link K s) := by
  refine ⟨isCM_link hK.1 hs, ?_⟩
  intro v hv
  obtain ⟨hvK, hdisj, _⟩ := (mem_link K s {v}).1 hv
  have hvs := Finset.disjoint_singleton_left.mp hdisj
  have hsd : s ∈ del K v := Finset.mem_filter.mpr ⟨hs, hvs⟩
  obtain ⟨hcm, heq⟩ := hK.2 v hvK
  rw [← link_del K s v hvs]
  refine ⟨isCM_link hcm hsd, ?_⟩
  rw [dim_link_face hcm.1 (isPure_of_isCM hcm) hsd,
      dim_link_face hK.1.1 (isPure_of_isCM hK.1) hs, heq]

private theorem sign_insert_of_lt (s : Finset V) {a b : V} (ha : a ∉ s) (hab : a < b) :
    sign (insert a s) b = -sign s b := by
  have hn : a ∉ s.filter (fun u => u < b) := fun h => ha (Finset.mem_filter.1 h).1
  have hf : (insert a s).filter (fun u => u < b) = insert a (s.filter (fun u => u < b)) := by
    rw [Finset.filter_insert]
    simp [hab]
  unfold F1.sign
  rw [hf, Finset.card_insert_of_notMem hn, pow_succ, mul_neg_one]

private theorem sign_insert_of_not_lt (s : Finset V) {a b : V} (hab : ¬ a < b) :
    sign (insert a s) b = sign s b := by
  have hf : (insert a s).filter (fun u => u < b) = s.filter (fun u => u < b) := by
    rw [Finset.filter_insert]
    simp [hab]
  unfold F1.sign
  rw [hf]

private theorem sign_erase_of_lt (s : Finset V) {a b : V} (ha : a ∈ s) (hab : a < b) :
    sign (s.erase a) b = -sign s b := by
  have h := sign_insert_of_lt (s.erase a) (Finset.notMem_erase a s) hab
  rw [Finset.insert_erase ha] at h
  rw [h, neg_neg]

private theorem sign_erase_of_not_lt (s : Finset V) {a b : V} (ha : a ∈ s) (hab : ¬ a < b) :
    sign (s.erase a) b = sign s b := by
  have h := sign_insert_of_not_lt (s.erase a) hab
  rw [Finset.insert_erase ha] at h
  rw [h]

private theorem sign_erase_swap (s : Finset V) (v w : V) (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    sign s v * sign (s.erase v) w = -(sign s w * sign (s.erase w) v) := by
  rcases lt_or_gt_of_ne hvw with h | h
  · rw [sign_erase_of_lt s hv h, sign_erase_of_not_lt s hw (not_lt.2 h.le)]
    ring
  · rw [sign_erase_of_not_lt s hv (not_lt.2 h.le), sign_erase_of_lt s hw h]
    ring

private theorem sign_mul_self (s : Finset V) (v : V) : sign s v * sign s v = 1 := by
  unfold F1.sign
  rw [← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

private theorem sum_erase_antisymm (S : Finset V) (f : V → V → ℤ)
    (h : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = -f w v) :
    ∑ v ∈ S, ∑ w ∈ S.erase v, f v w = 0 := by
  let g : V → V → ℤ := fun v w => if v = w then 0 else f v w
  have h1 : ∀ v ∈ S, ∑ w ∈ S.erase v, f v w = ∑ w ∈ S, g v w := by
    intro v hv
    rw [← Finset.add_sum_erase S (g v) hv]
    have hz : g v v = 0 := ite_eq_left rfl
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro w hw
    exact (ite_eq_right (Finset.ne_of_mem_erase hw).symm).symm
  have h2 : ∀ v ∈ S, ∀ w ∈ S, g v w = -g w v := by
    intro v hv w hw
    by_cases e : v = w
    · subst e
      simp [g]
    · show (if v = w then 0 else f v w) = -(if w = v then 0 else f w v)
      rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
      exact h v hv w hw e
  rw [Finset.sum_congr rfl h1]
  have h3 : ∑ v ∈ S, ∑ w ∈ S, g v w = -∑ v ∈ S, ∑ w ∈ S, g v w := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    exact h2 w hw v hv
  linarith

private def bm (r u : Finset V) : ℤ :=
  ∑ w ∈ u, if u.erase w = r then sign u w else 0

/-- the inner sum of `bdMatrix * bdMatrix` vanishes on a down-closed family. -/
private theorem inner_zero (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (k : ℤ)
    (r : faces K k) (s : faces K (k + 1 + 1)) :
    ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s = 0 := by
  let g : Finset V → ℤ := fun u => bm (r : Finset V) u * bm u (s : Finset V)
  have h1 : ∑ t : faces K (k + 1), bdMatrix K (k + 1) k r t * bdMatrix K (k + 1 + 1) (k + 1) t s =
      ∑ u ∈ faces K (k + 1), g u :=
    Finset.sum_coe_sort (faces K (k + 1)) g
  rw [h1]
  have hsK := s.2
  simp only [faces, Finset.mem_filter] at hsK
  -- every `s.erase v` with `v ∈ s` is a `(k+1)`-face of `K`
  have hmem : ∀ v ∈ (s : Finset V), (s : Finset V).erase v ∈ faces K (k + 1) := by
    intro v hv
    simp only [faces, Finset.mem_filter]
    refine ⟨hK _ hsK.1 _ (Finset.erase_subset v _), ?_⟩
    have hc := Finset.card_erase_of_mem hv
    have h1 : 0 < (s : Finset V).card := Finset.card_pos.2 ⟨v, hv⟩
    rw [hc]
    omega
  have h2 : ∑ u ∈ faces K (k + 1), g u =
      ∑ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v := by
    have e1 : ∀ u ∈ faces K (k + 1), g u =
        ∑ v ∈ (s : Finset V), if (s : Finset V).erase v = u then
          bm (r : Finset V) u * sign (s : Finset V) v else 0 := by
      intro u _
      simp only [g, bm, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (hmem v hv)]
  rw [h2]
  let f : V → V → ℤ := fun v w => sign (s : Finset V) v *
    (if ((s : Finset V).erase v).erase w = (r : Finset V) then sign ((s : Finset V).erase v) w else 0)
  have h3 : ∀ v ∈ (s : Finset V), bm (r : Finset V) ((s : Finset V).erase v) * sign (s : Finset V) v =
      ∑ w ∈ (s : Finset V).erase v, f v w := by
    intro v _
    simp only [bm, f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [Finset.sum_congr rfl h3]
  refine sum_erase_antisymm (s : Finset V) f ?_
  intro v hv w hw hvw
  simp only [f]
  rw [Finset.erase_right_comm (a := v) (b := w)]
  by_cases hP : ((s : Finset V).erase w).erase v = (r : Finset V)
  · rw [ite_eq_left hP, ite_eq_left hP]
    exact sign_erase_swap (s : Finset V) v w hv hw hvw
  · rw [ite_eq_right hP, ite_eq_right hP]
    ring

private theorem boundary_boundary (K : Finset (Finset V)) (hc : IsComplex K)
    (i : ℤ) (x : Chains K (i+1)) : bd K i (i-1) (bd K (i+1) i x) = 0 := by
  have hprod : bdMatrix K i (i-1) * bdMatrix K (i+1) i = 0 := by
    ext t s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    generalize hk : i - 1 = k at t ⊢
    obtain rfl : i = k + 1 := by omega
    exact inner_zero K hc.2 k t s
  change (bdMatrix K i (i-1)).mulVec ((bdMatrix K (i+1) i).mulVec x) = 0
  rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]

private theorem erase_of_incidence {K : Finset (Finset V)} {m n : ℤ}
    {s : faces K m} {t : faces K n} (h : bdMatrix K m n t s ≠ 0) :
    ∃ v ∈ s.val, s.val.erase v = t.val := by
  classical
  by_contra! hall
  apply h
  exact Finset.sum_eq_zero fun v hv => ite_eq_right (hall v hv)

private theorem incidence_erase {K : Finset (Finset V)} {m n : ℤ}
    {s : faces K m} {t : faces K n} {v : V} (hv : v ∈ s.val) (he : s.val.erase v = t.val) :
    bdMatrix K m n t s = sign s.val v := by
  unfold bdMatrix
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [ite_eq_left he]
  · intro w hw hne
    apply ite_eq_right
    intro eq
    exact Finset.notMem_erase v s.val ((eq.trans he.symm) ▸ (Finset.mem_erase.mpr ⟨hne.symm, hv⟩))

/-- At a face missing p, its cone is the only contributing coface if every
contributing coface contains p. -/
private theorem boundary_pivot {K : Finset (Finset V)} {m n : ℤ}
    (x : Chains K m) (s : faces K n) (u : faces K m) (p : V)
    (hp : p ∉ s.val) (he : insert p s.val = u.val)
    (hsup : ∀ a : faces K m, bdMatrix K m n s a ≠ 0 → x a ≠ 0 → p ∈ a.val) :
    bd K m n x s = sign u.val p * x u := by
  rw [bd_apply_sum', Finset.sum_eq_single u]
  · rw [incidence_erase (v := p) (by rw [← he]; exact Finset.mem_insert_self _ _)
        (by rw [← he, Finset.erase_insert hp])]
  · intro a _ hau
    by_contra h
    obtain ⟨hm, hx⟩ := mul_ne_zero_iff.mp h
    obtain ⟨v, hv, hvdel⟩ := erase_of_incidence hm
    have hpa := hsup a hm hx
    have hvp : p = v := by
      by_contra hne
      exact hp (hvdel ▸ Finset.mem_erase.mpr ⟨hne, hpa⟩)
    subst v
    exact hau (Subtype.ext (by rw [← he, ← hvdel, Finset.insert_erase hpa]))
  · simp

private def Supported {K : Finset (Finset V)} {i : ℤ} (c : Chains K i)
    (S : Finset (Finset V)) : Prop :=
  ∀ s : faces K i, c s ≠ 0 → s.val ∈ S

private theorem boundary_supported {K S : Finset (Finset V)} {i j : ℤ}
    (hc : ∀ s ∈ S, ∀ t, t ⊆ s → t ∈ S) {c : Chains K i} (hs : Supported c S) :
    Supported (bd K i j c) S := by
  intro t ht
  by_contra h
  apply ht
  rw [bd_apply_sum']
  apply Finset.sum_eq_zero
  intro u _
  by_contra hprod
  obtain ⟨hm, hu⟩ := mul_ne_zero_iff.mp hprod
  obtain ⟨v, hv, he⟩ := erase_of_incidence hm
  exact h (hc u.val (hs u hu) t.val (he ▸ Finset.erase_subset v u.val))

/-- Remove one Boolean interval from the support of a cycle. The filling
pairs each new face missing p with the face obtained by adjoining p. -/
private theorem clear_interval {K P S : Finset (Finset V)} (hc : IsComplex K)
    (hPK : P ⊆ K)
    (downP : ∀ u ∈ P, ∀ t, t ⊆ u → t ∈ P)
    (downS : ∀ u ∈ S, ∀ t, t ⊆ u → t ∈ S)
    (I A : Finset V) (hY : ∀ t, t ∈ P \ S ↔ I ⊆ t ∧ t ⊆ A)
    (i : ℤ) (hi : A ⊆ I → i < (A.card : ℤ) - 1)
    (z : Chains K i) (hz : bd K i (i-1) z = 0) (hsupp : Supported z P) :
    ∃ d : Chains K (i+1), Supported (z - bd K (i+1) i d) S := by
  classical
  by_cases htop : A ⊆ I
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    intro t ht
    by_contra h
    obtain ⟨hI, hA⟩ := (hY _).1 (Finset.mem_sdiff.mpr ⟨hsupp t ht, h⟩)
    have he : t.val = A := Finset.Subset.antisymm hA (htop.trans hI)
    have hcard := (mem_faces _ _ _).1 t.2 |>.2
    rw [he] at hcard
    have := hi htop
    omega
  obtain ⟨p, hpA, hpI⟩ := Finset.not_subset.mp htop
  let d : Chains K (i+1) := fun u =>
    if h : p ∈ u.val ∧ u.val ∈ P \ S ∧ u.val.erase p ∈ faces K i then
      sign u.val p * z ⟨u.val.erase p, h.2.2⟩ else 0
  refine ⟨d, ?_⟩
  let w := z - bd K (i+1) i d
  have hwcycle : bd K i (i-1) w = 0 := by
    simp only [w, map_sub, hz, boundary_boundary K hc, sub_zero]
  have hd (u : faces K (i+1)) (hu : d u ≠ 0) :
      p ∈ u.val ∧ u.val ∈ P \ S ∧ u.val.erase p ∈ faces K i := by
    by_contra h
    exact hu (dite_eq_right h)
  have hdb : Supported (bd K (i+1) i d) P :=
    boundary_supported downP fun u hu => (Finset.mem_sdiff.mp (hd u hu).2.1).1
  have hwP : Supported w P := by
    intro t h
    by_contra ht
    have hz0 := not_not.mp (mt (hsupp t) ht)
    have hb0 := not_not.mp (mt (hdb t) ht)
    exact h (by simp [w, hz0, hb0])
  have hlow (t : faces K i) (ht : t.val ∈ P \ S) (hp : p ∉ t.val) : w t = 0 := by
    obtain ⟨hI,hA⟩ := (hY _).1 ht
    have hiY : insert p t.val ∈ P \ S := (hY _).2
      ⟨hI.trans (Finset.subset_insert _ _), Finset.insert_subset hpA hA⟩
    let u : faces K (i+1) := ⟨insert p t.val, (mem_faces _ _ _).2
      ⟨hPK (Finset.mem_sdiff.mp hiY).1, by
        have := ((mem_faces _ _ _).1 t.2).2
        rw [Finset.card_insert_of_notMem hp]
        omega⟩⟩
    have herase : u.val.erase p = t.val := Finset.erase_insert hp
    have hdpoint : d u = sign u.val p * z t := by
      have hh : p ∈ u.val ∧ u.val ∈ P \ S ∧ u.val.erase p ∈ faces K i :=
        ⟨Finset.mem_insert_self _ _, hiY, herase ▸ t.2⟩
      simp only [d, dite_eq_left hh]
      congr 2
      exact Subtype.ext herase
    change z t - bd K (i+1) i d t = 0
    rw [boundary_pivot d t u p hp rfl (fun a _ ha => (hd a ha).1), hdpoint,
        ← mul_assoc, sign_mul_self, one_mul, sub_self]
  intro t ht
  change w t ≠ 0 at ht
  by_contra htS
  have htY := Finset.mem_sdiff.mpr ⟨hwP t ht, htS⟩
  have hpt : p ∈ t.val := by by_contra h; exact ht (hlow t htY h)
  obtain ⟨hI,hA⟩ := (hY _).1 htY
  have herY : t.val.erase p ∈ P \ S := (hY _).2
    ⟨fun a ha => Finset.mem_erase.mpr ⟨fun he => hpI (he ▸ ha), hI ha⟩,
      (Finset.erase_subset _ _).trans hA⟩
  let r : faces K (i-1) := ⟨t.val.erase p, (mem_faces _ _ _).2
    ⟨hPK (Finset.mem_sdiff.mp herY).1, by
      have := ((mem_faces _ _ _).1 t.2).2
      have := card_erase_int hpt
      omega⟩⟩
  have hb := boundary_pivot w r t p (Finset.notMem_erase _ _) (Finset.insert_erase hpt) (by
    intro a hm ha
    obtain ⟨v, _, he⟩ := erase_of_incidence hm
    have haS : a.val ∉ S := fun hh => (Finset.mem_sdiff.mp herY).2
      (downS _ hh r.val (he ▸ Finset.erase_subset v a.val))
    by_contra hpa
    exact ha (hlow a (Finset.mem_sdiff.mpr ⟨hwP a ha, haS⟩) hpa))
  rw [hwcycle, Pi.zero_apply] at hb
  exact ht ((mul_eq_zero.mp hb.symm).resolve_left fun h => by
    have := sign_mul_self t.val p
    simp [h] at this)

private theorem shell_filtration {K : Finset (Finset V)} (hc : IsComplex K)
    (S : ℕ → Finset (Finset V)) (N : ℕ) (hfinal : S N = K) (h0 : S 0 = ∅)
    (hsub : ∀ j, S j ⊆ K) (hdown : ∀ j, ∀ u ∈ S j, ∀ t, t ⊆ u → t ∈ S j)
    (i : ℤ) (hstep : ∀ j < N, S (j+1) \ S j = ∅ ∨ ∃ I A : Finset V,
      (∀ t, t ∈ S (j+1) \ S j ↔ I ⊆ t ∧ t ⊆ A) ∧ (A ⊆ I → i < (A.card : ℤ)-1)) :
    Subsingleton (homology K i) := by
  classical
  have fill : ∀ j ≤ N, ∀ z : Chains K i, bd K i (i-1) z = 0 → Supported z (S j) →
      ∃ y : Chains K (i+1), bd K (i+1) i y = z := by
    intro j
    induction j with
    | zero =>
      intro _ z _ hs
      refine ⟨0, ?_⟩
      rw [map_zero]
      funext t
      by_contra h
      have := hs t (Ne.symm h)
      rw [h0] at this
      exact Finset.notMem_empty _ this
    | succ j ih =>
      intro hj z hz hsup
      rcases hstep j (by omega) with hempty | ⟨I,A,hY,hi⟩
      · apply ih (by omega) z hz
        intro t ht
        by_contra hh
        exact Finset.notMem_empty t.val (hempty ▸ Finset.mem_sdiff.mpr ⟨hsup t ht,hh⟩)
      · obtain ⟨d, hd⟩ := clear_interval hc (hsub _) (hdown _) (hdown _) I A hY i hi z hz hsup
        obtain ⟨y, hy⟩ := ih (by omega) _ (by rw [map_sub, hz, boundary_boundary _ hc, sub_zero]) hd
        exact ⟨y + d, by rw [map_add, hy, sub_add_cancel]⟩
  have vanish (a : homology K i) : a = 0 := by
    induction a using Submodule.Quotient.induction_on with
    | _ z =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply fill N le_rfl z.val z.property
      intro s _
      rw [hfinal]
      exact ((mem_faces _ _ _).1 s.2).1
  exact ⟨fun a b => (vanish a).trans (vanish b).symm⟩

open SHL (IsShelling Shellable)

private theorem complex_of_shelling {K : Finset (Finset V)} {N F} (h : IsShelling K N F) : IsComplex K := by
  refine ⟨(h.2.1 _).2 ⟨0, h.1, Finset.empty_subset _⟩, ?_⟩
  intro s hs t ht
  obtain ⟨i, hi, hsub⟩ := (h.2.1 _).1 hs
  exact (h.2.1 _).2 ⟨i, hi, ht.trans hsub⟩

private noncomputable def restriction (F : ℕ → Finset V) (j : ℕ) : Finset V := by
  classical
  exact (F j).filter (fun x => ∃ k ∈ Finset.range j, (F j).erase x ⊆ F k)

private theorem fresh_iff {K : Finset (Finset V)} {N F} (h : IsShelling K N F)
    {j : ℕ} (hj : j < N) {t : Finset V} (ht : t ⊆ F j) :
    (¬ ∃ k < j, t ⊆ F k) ↔ restriction F j ⊆ t := by
  classical
  constructor
  · intro hf x hx
    obtain ⟨_, k, hk, he⟩ := Finset.mem_filter.mp hx
    by_contra hxt
    apply hf
    refine ⟨k, Finset.mem_range.mp hk, ?_⟩
    intro y hy
    exact he (Finset.mem_erase.mpr ⟨fun eq => hxt (eq ▸ hy), ht hy⟩)
  · rintro hR ⟨i, hi, hti⟩
    obtain ⟨_, k, hk, hijk, x, hx, he⟩ := h.2.2.2 i j hi hj
    have hxr : x ∈ restriction F j := Finset.mem_filter.mpr ⟨hx, k, Finset.mem_range.mpr hk,
      by rw [← he]; exact Finset.inter_subset_left⟩
    have hxt := hR hxr
    have hmem : x ∈ F k ∩ F j := Finset.mem_inter.mpr ⟨hijk (Finset.mem_inter.mpr ⟨hti hxt, ht hxt⟩), hx⟩
    exact Finset.notMem_erase x (F j) (he ▸ hmem)

theorem isCM_of_shellable (K : Finset (Finset V))
    (hK : Shellable K) : IsCM K := by
  classical
  obtain ⟨N, F, h⟩ := hK
  have cx := complex_of_shelling h
  refine ⟨cx, ?_⟩
  intro s hs n hn
  let L := link K s
  let S (j : ℕ) := L.filter (fun t => ∃ i < j, t ∪ s ⊆ F i)
  have memS (j : ℕ) (t : Finset V) : t ∈ S j ↔ t ∈ L ∧ ∃ i < j, t ∪ s ⊆ F i := Finset.mem_filter
  have down {t u : Finset V} (ht : t ∈ L) (hu : u ⊆ t) : u ∈ L := by
    obtain ⟨ht, hd, hts⟩ := (mem_link K s t).1 ht
    exact (mem_link K s u).2 ⟨cx.2 _ ht _ hu, hd.mono_left hu,
      cx.2 _ hts _ (Finset.union_subset_union hu Finset.Subset.rfl)⟩
  have fresh (j) (t : Finset V) : t ∈ S (j+1) \ S j ↔
      t ∈ L ∧ t ∪ s ⊆ F j ∧ ¬ ∃ i < j, t ∪ s ⊆ F i := by
    rw [Finset.mem_sdiff, memS, memS]
    constructor
    · rintro ⟨⟨ht, i, hi, hf⟩, ho⟩
      have he : i = j := by
        by_contra hne
        exact ho ⟨ht, i, by omega, hf⟩
      exact ⟨ht, he ▸ hf, fun hex => ho ⟨ht, hex⟩⟩
    · rintro ⟨ht, hf, ho⟩
      exact ⟨⟨ht, j, by omega, hf⟩, fun hh => ho hh.2⟩
  refine shell_filtration (isComplex_link K s cx hs) S N ?_ ?_ ?_ ?_ n ?_
  · ext t
    rw [memS]
    exact ⟨And.left, fun ht => ⟨ht, (h.2.1 _).1 ((mem_link K s t).1 ht).2.2⟩⟩
  · ext t
    simp [memS]
  · exact fun j t ht => ((memS _ _).1 ht).1
  · intro j t ht u hu
    obtain ⟨ht, i, hi, hf⟩ := (memS _ _).1 ht
    exact (memS _ _).2 ⟨down ht hu, i, hi,
      (Finset.union_subset_union hu Finset.Subset.rfl).trans hf⟩
  · intro j hj
    by_cases hsj : s ⊆ F j
    · let A := F j \ s
      let I := restriction F j \ s
      have hf : F j ∈ K := (h.2.1 _).2 ⟨j, hj, Finset.Subset.rfl⟩
      refine Or.inr ⟨I, A, ?_, ?_⟩
      · intro t
        rw [fresh]
        constructor
        · rintro ⟨ht, hts, hold⟩
          have hr := (fresh_iff h hj hts).1 hold
          refine ⟨?_, Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hts, ((mem_link K s t).1 ht).2.1⟩⟩
          intro x hx
          exact (Finset.mem_union.mp (hr (Finset.mem_sdiff.mp hx).1)).resolve_right (Finset.mem_sdiff.mp hx).2
        · rintro ⟨hI, ht⟩
          obtain ⟨htF, hdt⟩ := Finset.subset_sdiff.mp ht
          have hts := Finset.union_subset htF hsj
          refine ⟨(mem_link K s t).2 ⟨cx.2 _ hf _ htF, hdt, cx.2 _ hf _ hts⟩, hts,
            (fresh_iff h hj hts).2 ?_⟩
          intro x hx
          by_cases hxs : x ∈ s
          · exact Finset.mem_union_right _ hxs
          · exact Finset.mem_union_left _ (hI (Finset.mem_sdiff.mpr ⟨hx,hxs⟩))
      · intro _
        have bound : L.sup Finset.card ≤ A.card := by
          apply Finset.sup_le
          intro t ht
          obtain ⟨_, hd, hu⟩ := (mem_link K s t).1 ht
          obtain ⟨i, hi, hfi⟩ := (h.2.1 _).1 hu
          have hc := Finset.card_le_card hfi
          rw [Finset.card_union_of_disjoint hd] at hc
          have ha := Finset.card_sdiff_add_card_eq_card hsj
          have hcj := h.2.2.1 j hj
          have hci := h.2.2.1 i hi
          change t.card ≤ (F j \ s).card
          omega
        change n < dim L at hn
        unfold dim at hn
        omega
    · have hempty : S (j+1) \ S j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun t ht => hsj (Finset.subset_union_right.trans ((fresh _ _).1 ht).2.1)
      exact Or.inl hempty

-- Restrict the interval shelling to the facets avoiding the prescribed vertex

open LFR2A1 (costar IvData enum)

section Costars

private theorem interval_shellable {K : Finset (Finset V)} {m N : ℕ} {F R : ℕ → Finset V}
    (hK : IsComplex K) (h : IvData K m N F R) : Shellable K ∧ (m : ℤ) = dim K + 1 := by
  classical
  obtain ⟨hr,cover⟩ := h
  have facet (i) (hi : i < N) := ((hr i hi).2.2 (F i) (Finset.Subset.rfl)).2 (hr i hi).2.1
  obtain ⟨a, ha, _⟩ := cover ∅ hK.1
  have hm : K.sup Finset.card = m := by
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      obtain ⟨i, hi, hf⟩ := cover s hs
      exact (Finset.card_le_card hf).trans (hr i hi).1.le
    · rw [← (hr a ha).1]
      exact Finset.le_sup (f := Finset.card) (facet a ha).1
  have hd : (m : ℤ) = dim K + 1 := by simp [dim, hm]
  refine ⟨⟨N, F, by omega, fun s => ⟨cover s, ?_⟩, ?_, ?_⟩, hd⟩
  · rintro ⟨i, hi, h⟩
    exact hK.2 _ (facet i hi).1 _ h
  · intro i hi
    rw [(hr i hi).1, hd]
  · intro i j hij hj
    have fresh := (facet j hj).2
    refine ⟨fun he => fresh i hij (by rw [he]), ?_⟩
    let S := F i ∩ F j
    have hS : S ⊆ F j := Finset.inter_subset_right
    have miss : ¬ R j ⊆ S := fun h => (((hr j hj).2.2 S hS).2 h).2 i hij Finset.inter_subset_left
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp miss
    have hxj := (hr j hj).2.1 hx
    have he := Finset.erase_subset x (F j)
    have old : ∃ k < j, (F j).erase x ⊆ F k := by
      by_contra! hn
      exact Finset.notMem_erase x (F j) ((((hr j hj).2.2 _ he).1
        ⟨hK.2 _ (facet j hj).1 _ he, hn⟩) hx)
    obtain ⟨k, hk, hsub⟩ := old
    have hxk : x ∉ F k := fun h => fresh k hk (by
      rw [← Finset.insert_erase hxj]
      exact Finset.insert_subset h hsub)
    refine ⟨k, hk, ?_, x, hxj, ?_⟩
    · intro y hy
      exact hsub (Finset.mem_erase.mpr ⟨fun h => hxs (h ▸ hy), hS hy⟩)
    · ext y
      rw [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun h => ⟨fun e => hxk (e ▸ h.1), h.2⟩,
        fun h => ⟨hsub (Finset.mem_erase.mpr h), h.2⟩⟩

private lemma enum_mem {s : Finset ℕ} {a : ℕ} (ha : a < s.card) : enum s a ∈ s := by
  rw [enum, dite_eq_left ha]
  exact Finset.orderEmbOfFin_mem s rfl _

private lemma enum_lt {s : Finset ℕ} {a b : ℕ} (hab : a < b) (hb : b < s.card) : enum s a < enum s b := by
  have ha : a < s.card := lt_trans hab hb
  rw [enum, dite_eq_left ha, enum, dite_eq_left hb]
  exact (s.orderEmbOfFin rfl).strictMono (show (⟨a, ha⟩ : Fin s.card) < ⟨b, hb⟩ from hab)

private lemma lt_of_enum_lt {s : Finset ℕ} {a b : ℕ} (ha : a < s.card) (h : enum s a < enum s b) : a < b := by
  by_contra hba
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hba) with hlt | heq
  · exact absurd h (not_lt.2 (le_of_lt (enum_lt hlt ha)))
  · subst heq; exact lt_irrefl _ h

private lemma exists_enum {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : ∃ a < s.card, enum s a = i := by
  have hr : i ∈ Set.range ⇑(s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 hi
  obtain ⟨⟨a, ha⟩, hai⟩ := hr
  exact ⟨a, ha, by rw [enum, dite_eq_left ha]; exact hai⟩

variable {K : Finset (Finset V)} {m N : ℕ} {Fc τ : ℕ → Finset V}

/-- Every face lies in the interval of the first facet that contains it. -/
private lemma first_interval (h : IvData K m N Fc τ) {S : Finset V} (hS : S ∈ K) :
    ∃ i < N, τ i ⊆ S ∧ S ⊆ Fc i ∧ ∀ j < i, ¬ S ⊆ Fc j := by
  classical
  have hex : ∃ i, i < N ∧ S ⊆ Fc i := by
    obtain ⟨i, hi, hSi⟩ := h.2 S hS
    exact ⟨i, hi, hSi⟩
  have hi0 : Nat.find hex < N ∧ S ⊆ Fc (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ S ⊆ Fc j := by
    intro j hj hSj
    exact Nat.find_min hex hj ⟨lt_trans hj hi0.1, hSj⟩
  exact ⟨Nat.find hex, hi0.1, ((h.1 _ hi0.1).2.2 S hi0.2).1 ⟨hS, hmin⟩, hi0.2, hmin⟩

omit [LinearOrder V] in
private lemma mem_of_interval (h : IvData K m N Fc τ) {i : ℕ} (hi : i < N) {S : Finset V}
    (h1 : τ i ⊆ S) (h2 : S ⊆ Fc i) : S ∈ K ∧ ∀ j < i, ¬ S ⊆ Fc j :=
  ((h.1 i hi).2.2 S h2).2 h1

private lemma mem_costar_iff (h : IvData K m N Fc τ) {σ : Finset V}
    (h112 : ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) (S : Finset V) :
    S ∈ costar K σ ↔ ∃ i < N, ¬ σ ⊆ Fc i ∧ τ i ⊆ S ∧ S ⊆ Fc i := by
  constructor
  · intro hS
    rw [costar, Finset.mem_filter] at hS
    obtain ⟨i, hi, h1, h2, -⟩ := first_interval h hS.1
    exact ⟨i, hi, fun hσ => hS.2 ((h112 i hi hσ).trans h1), h1, h2⟩
  · rintro ⟨i, hi, hσ, h1, h2⟩
    rw [costar, Finset.mem_filter]
    exact ⟨(mem_of_interval h hi h1 h2).1, fun hσS => hσ (hσS.trans h2)⟩

theorem prescribed_costar {K : Finset (Finset V)} {m N : ℕ} {Fc τ : ℕ → Finset V}
    (hK : IsComplex K) (hsh : IvData K m N Fc τ) {σ : Finset V} (hσ : σ.Nonempty)
    (h112 : ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) :
    IsCM K ∧ IsCM (costar K σ) ∧ dim (costar K σ) = dim K := by
  classical
  -- the retained indices
  set s : Finset ℕ := (Finset.range N).filter (fun i => ¬ σ ⊆ Fc i) with hs
  have mem_s : ∀ i, i ∈ s ↔ i < N ∧ ¬ σ ⊆ Fc i := by
    intro i; rw [hs, Finset.mem_filter, Finset.mem_range]
  have hσne : ¬ σ ⊆ ∅ := by
    intro h0; exact hσ.ne_empty (Finset.subset_empty.1 h0)
  -- the costar is a complex
  have hcc : IsComplex (costar K σ) := by
    refine ⟨?_, ?_⟩
    · rw [costar, Finset.mem_filter]; exact ⟨hK.1, hσne⟩
    · intro S hS t hts
      rw [costar, Finset.mem_filter] at hS ⊢
      exact ⟨hK.2 S hS.1 t hts, fun hσt => hS.2 (hσt.trans hts)⟩
  -- the retained shelling
  have hiv : IvData (costar K σ) m s.card (fun a => Fc (enum s a)) (fun a => τ (enum s a)) := by
    refine ⟨?_, ?_⟩
    · intro a ha
      have hi := (mem_s _).1 (enum_mem ha)
      refine ⟨(hsh.1 _ hi.1).1, (hsh.1 _ hi.1).2.1, ?_⟩
      intro S hSF
      constructor
      · rintro ⟨hS, hb⟩
        have hS' := hS
        rw [costar, Finset.mem_filter] at hS'
        apply ((hsh.1 _ hi.1).2.2 S hSF).1
        refine ⟨hS'.1, ?_⟩
        intro j hj hSj
        obtain ⟨i0, hi0, h1, h2, hmin⟩ := first_interval hsh hS'.1
        have hi0j : i0 ≤ j := by
          by_contra hc; exact hmin j (lt_of_not_ge hc) hSj
        have hret : ¬ σ ⊆ Fc i0 := fun hσ0 => hS'.2 ((h112 i0 hi0 hσ0).trans h1)
        obtain ⟨b, hb', hbi⟩ := exists_enum ((mem_s i0).2 ⟨hi0, hret⟩)
        have hlt : enum s b < enum s a := by rw [hbi]; exact lt_of_le_of_lt hi0j hj
        exact hb b (lt_of_enum_lt hb' hlt) (show S ⊆ Fc (enum s b) by rw [hbi]; exact h2)
      · intro h1
        obtain ⟨hSK, hmin⟩ := mem_of_interval hsh hi.1 h1 hSF
        refine ⟨?_, ?_⟩
        · rw [costar, Finset.mem_filter]
          exact ⟨hSK, fun hσS => hi.2 (hσS.trans hSF)⟩
        · intro b hb
          exact hmin _ (enum_lt hb ha)
    · intro S hS
      obtain ⟨i, hi, hσi, h1, h2⟩ := (mem_costar_iff hsh h112 S).1 hS
      obtain ⟨a, ha, hai⟩ := exists_enum ((mem_s i).2 ⟨hi, hσi⟩)
      exact ⟨a, ha, show S ⊆ Fc (enum s a) by rw [hai]; exact h2⟩
  have hA := interval_shellable hcc hiv
  have hAK := interval_shellable hK hsh
  exact ⟨isCM_of_shellable _ hAK.1, isCM_of_shellable _ hA.1, by linarith [hA.2, hAK.2]⟩

/-- It suffices to prescribe each vertex in the restriction faces of one shelling. -/
theorem of_prescribed_vertex_shellings (K : Finset (Finset V)) (hK : IsComplex K)
    (m : ℕ) (prescribe : ∀ v : V, {v} ∈ K → ∃ N : ℕ, ∃ F R : ℕ → Finset V,
      IvData K m N F R ∧ ∀ i < N, v ∈ F i → v ∈ R i) :
    IsDCM K ∧ ∀ s ∈ K, IsDCM (link K s) := by
  classical
  have atVertex (v : V) (hv : {v} ∈ K) :
      IsCM K ∧ IsCM (del K v) ∧ dim (del K v) = dim K := by
    obtain ⟨N,F,R,h,hvR⟩ := prescribe v hv
    have p := prescribed_costar hK h (Finset.singleton_nonempty v) (by simpa using hvR)
    have hd : costar K {v} = del K v := by ext t; simp [costar, del]
    rwa [hd] at p
  have cm : IsCM K := by
    by_cases hv : ∃ v : V, {v} ∈ K
    · obtain ⟨v,hv⟩ := hv
      exact (atVertex v hv).1
    · have hfaces (t : Finset V) : t ∈ K ↔ t = ∅ := by
        refine ⟨fun ht => ?_, fun he => he ▸ hK.1⟩
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hvt
        exact hv ⟨v,hK.2 t ht {v} (Finset.singleton_subset_iff.mpr hvt)⟩
      apply isCM_of_shellable
      refine ⟨1, fun _ => ∅, by decide, ?_, ?_, ?_⟩
      · intro t
        simp [hfaces]
      · have he : K = {∅} := by ext t; simp [hfaces]
        simp [he, dim]
      · intro i j hij hj
        omega
  have hD : IsDCM K := ⟨cm,fun v hv => (atVertex v hv).2⟩
  exact ⟨hD, fun _ hs => isDCM_link hD hs⟩

end Costars
section Parking

open FUSS P1OF F16
attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
private theorem gammaP_sub [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    {f C : Finset ((B →₀ ℝ) × ℕ)} (hC : C ∈ gammaP χ m) (hf : f ⊆ C) : f ∈ gammaP χ m := by
  unfold gammaP at hC ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
  exact ⟨hf.trans hC.1, fun a ha b hb hab => hC.2 a (hf ha) b (hf hb) hab⟩

open Classical in
private theorem sub_pf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W)
    (S : Finset (FussVtx B)) (hS : S ⊆ pf χ C z) : ∃ f, f ⊆ C ∧ pf χ f z = S := by
  refine ⟨C.filter fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) ∈ S,
    fun a ha => (Finset.mem_filter.mp ha).1, ?_⟩
  ext v
  unfold pf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  · intro hv
    have hv' := hS hv
    unfold pf at hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv'
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hv⟩, rfl⟩

private theorem mem_filter_any {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

private theorem mem_image_any {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {y : β} :
    y ∈ @Finset.image α β inst f s ↔ ∃ x ∈ s, f x = y := @Finset.mem_image α β inst f s y

private theorem mem_univ_any {α : Type*} {inst : Fintype α} (x : α) : x ∈ @Finset.univ α inst := @Finset.mem_univ α inst x

open Classical in
theorem cpfL_isComplex [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) : IsComplex (cpfL cs χ m) := by
  constructor
  · unfold cpfL
    refine mem_image_any.mpr ⟨(∅, 1), Finset.mem_product.mpr ⟨?_, mem_univ_any _⟩, ?_⟩
    · unfold gammaP
      exact mem_filter_any.mpr ⟨Finset.empty_mem_powerset _, fun a ha => by simp at ha⟩
    · show pf χ ∅ 1 = ∅
      unfold pf
      exact Finset.image_empty _
  · intro s hs t hts
    unfold cpfL at hs ⊢
    obtain ⟨p, hp, rfl⟩ := mem_image_any.mp hs
    obtain ⟨hp1, -⟩ := Finset.mem_product.mp hp
    obtain ⟨f, hfC, hfe⟩ := sub_pf χ p.1 p.2 t hts
    exact mem_image_any.mpr ⟨(f, p.2), Finset.mem_product.mpr ⟨gammaP_sub χ m hp1 hfC, mem_univ_any _⟩, hfe⟩

private theorem homology_neg_one_subsingleton (K : Finset (Finset V))
    (hK : IsComplex K) (hv : ∃ v : V, ({v} : Finset V) ∈ K) : Subsingleton (homology K (-1)) := by
  obtain ⟨v, hv⟩ := hv
  have h0 : (∅ : Finset V) ∈ faces K (-1) := by
    simp only [faces, Finset.mem_filter, Finset.card_empty]
    exact ⟨hK.1, by norm_num⟩
  have h1 : ({v} : Finset V) ∈ faces K (-1 + 1) := by
    simp only [faces, Finset.mem_filter, Finset.card_singleton]
    exact ⟨hv, by norm_num⟩
  have hsurj : ∀ c : Chains K (-1), c ∈ LinearMap.range (bd K (-1 + 1) (-1)) := by
    intro c
    refine ⟨fun s => if (s : Finset V) = {v} then c ⟨∅, h0⟩ else 0, ?_⟩
    funext t
    have ht : (t : Finset V) = ∅ := by
      have h := t.2
      simp only [faces, Finset.mem_filter] at h
      exact Finset.card_eq_zero.1 (by omega)
    have hct : c t = c ⟨∅, h0⟩ := congrArg c (Subtype.ext ht)
    rw [hct]
    simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨{v}, h1⟩]
    · simp [bdMatrix, ht, sign, Finset.filter_singleton]
    · intro s _ hs
      have : (s : Finset V) ≠ {v} := fun h => hs (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun a b => ?_⟩
  have hz : ∀ x : homology K (-1), x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact hsurj _
  rw [hz a, hz b]
private theorem cm_of_card_le_one (K : Finset (Finset V)) (hK : IsComplex K)
    (hcard : ∀ t ∈ K, t.card ≤ 1) : IsCM K := by
  refine ⟨hK, ?_⟩
  intro s hs i hi
  let L := link K s
  have hL : IsComplex L := isComplex_link K s hK hs
  have hbound : L.sup Finset.card ≤ 1 :=
    Finset.sup_le fun t ht => hcard t ((mem_link K s t).1 ht).1
  change i < dim L at hi
  unfold dim at hi
  by_cases hlow : i < -1
  · have : IsEmpty (faces L i) := ⟨fun ⟨t,ht⟩ => by
      have := ((mem_faces _ _ _).1 ht).2
      omega⟩
    change Subsingleton (homology L i)
    infer_instance
  · obtain rfl : i = -1 := by omega
    obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup L ⟨∅,hL.1⟩ Finset.card
    have hc : t.card = 1 := by omega
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
    exact homology_neg_one_subsingleton L hL ⟨v,ht⟩

private theorem dcm_of_discrete (K : Finset (Finset V)) (hK : IsComplex K)
    (hcard : ∀ t ∈ K, t.card ≤ 1) (a b : V) (ha : {a} ∈ K) (hb : {b} ∈ K) (hne : a ≠ b) :
    IsDCM K := by
  refine ⟨cm_of_card_le_one K hK hcard, ?_⟩
  intro v hv
  have hdel : IsComplex (del K v) := by
    refine ⟨Finset.mem_filter.mpr ⟨hK.1, by simp⟩, ?_⟩
    intro t ht u hu
    obtain ⟨ht,hv⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hK.2 _ ht _ hu, fun h => hv (hu h)⟩
  have hc : ∀ t ∈ del K v, t.card ≤ 1 := fun t ht => hcard t (Finset.mem_filter.mp ht).1
  refine ⟨cm_of_card_le_one _ hdel hc, ?_⟩
  have ex : ∃ u : V, {u} ∈ del K v := by
    by_cases hva : v = a
    · exact ⟨b,Finset.mem_filter.mpr ⟨hb,by simpa [hva] using hne⟩⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha,by simpa using hva⟩⟩
  obtain ⟨u,hu⟩ := ex
  have hd := Finset.le_sup (f := Finset.card) hu
  have hk := Finset.le_sup (f := Finset.card) ha
  have := Finset.sup_le hc
  have := Finset.sup_le hcard
  simp only [Finset.card_singleton] at hd hk
  unfold dim
  omega

private theorem rep_nonzero (cs : CoxeterSystem M W) (z : W) (x : B →₀ ℝ) (hx : x ≠ 0) :
    CoxeterSystem.geometricRepresentation cs z x ≠ 0 := by
  intro hz
  have hi : CoxeterSystem.geometricRepresentation cs z⁻¹
      (CoxeterSystem.geometricRepresentation cs z x) = x := by
    show (CoxeterSystem.geometricRepresentation cs z⁻¹ * CoxeterSystem.geometricRepresentation cs z) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hz, map_zero] at hi
  exact hx hi.symm

private theorem label_ne_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ)
    {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : a.1 ≠ 0 := by
  classical
  have root_ne (i : B) : simpleRoot i ≠ 0 := by simp [simpleRoot]
  unfold labelsM at ha
  have hb := (Finset.mem_product.mp (mem_filter_any.mp ha).1).1
  unfold aPos at hb
  obtain h | h := Finset.mem_union.mp hb
  · obtain ⟨⟨w,i⟩,_,he⟩ := mem_image_any.mp (mem_filter_any.mp h).1
    exact he ▸ rep_nonzero cs w _ (root_ne i)
  · obtain ⟨i,_,he⟩ := mem_image_any.mp h
    exact he ▸ neg_ne_zero.mpr (root_ne i)

private theorem rot_nonzero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) (ha : a.1 ≠ 0) (n : ℕ) : ((rotP χ m)^[n] a).1 ≠ 0 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold rotP
    split
    · exact ih
    · change RP χ _ ≠ 0
      unfold RP
      split
      · exact neg_ne_zero.mpr ih
      · split
        · exact neg_ne_zero.mpr ih
        · exact rep_nonzero cs _ _ ih

private theorem rank_one_card [Fintype B] [Subsingleton B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) : ∀ S ∈ cpfL cs χ m, S.card ≤ 1 := by
  classical
  intro S hS
  obtain ⟨⟨f,z⟩,hp,rfl⟩ := mem_image_any.mp hS
  have hf : f ∈ gammaP χ m := (Finset.mem_product.mp hp).1
  unfold gammaP at hf
  obtain ⟨hl, hcmp⟩ := mem_filter_any.mp hf
  have hcard : f.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hne
    obtain ⟨n,i,_,hzero⟩ := hcmp a ha b hb hne
    have hnon := rot_nonzero χ m b (label_ne_zero cs m (Finset.mem_powerset.mp hl hb)) n
    apply hnon
    ext j
    rw [Subsingleton.elim j i]
    exact hzero
  change (pf χ f z).card ≤ 1
  exact Finset.card_image_le.trans hcard

private theorem simple_labels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ)
    (hm : 1 ≤ m) (i : B) : (simpleRoot i, 1) ∈ labelsM cs m ∧ (-simpleRoot i, 1) ∈ labelsM cs m := by
  classical
  have hi : IsNonneg (simpleRoot i) := by
    intro j
    simp only [simpleRoot, Finsupp.single_apply]
    split <;> norm_num
  have ha : simpleRoot i ∈ aPos cs := by
    unfold aPos
    apply Finset.mem_union_left
    apply mem_filter_any.mpr
    refine ⟨mem_image_any.mpr ⟨(1,i),mem_univ_any _,?_⟩, hi⟩
    simp
  have hb : -simpleRoot i ∈ aPos cs := by
    unfold aPos
    exact Finset.mem_union_right _ (mem_image_any.mpr ⟨i, mem_univ_any _, rfl⟩)
  exact ⟨mem_filter_any.mpr ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩,Or.inr rfl⟩,
    mem_filter_any.mpr ⟨Finset.mem_product.mpr ⟨hb,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩,Or.inr rfl⟩⟩

noncomputable def point (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ) :
    FussVtx B := ⟨a.1,a.2,lamL χ a⟩

private theorem singleton_face [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) :
    {point cs χ a} ∈ cpfL cs χ m := by
  classical
  have hmem : {a} ∈ gammaP χ m := by
    unfold gammaP
    refine mem_filter_any.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ha), ?_⟩
    intro b hb c hc hbc
    exact False.elim (hbc ((Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hc).symm))
  unfold cpfL
  refine mem_image_any.mpr ⟨({a},1),Finset.mem_product.mpr ⟨hmem,mem_univ_any _⟩,?_⟩
  change pf χ {a} 1 = {point cs χ a}
  simp [pf,point]

theorem rank_one [Fintype B] [DecidableEq B] [Finite W] [Subsingleton B] (cs : CoxeterSystem M W)
    (i : B) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) : IsDCM (cpfL cs χ m) := by
  obtain ⟨hpos,hneg⟩ := simple_labels cs m hm i
  apply dcm_of_discrete _ (cpfL_isComplex cs χ m) (rank_one_card cs χ m)
    _ _ (singleton_face cs χ m hpos) (singleton_face cs χ m hneg)
  intro he
  have h := congrArg (fun v : FussVtx B => v.root i) he
  norm_num [point,simpleRoot] at h

open P1FCP (tk)

private theorem geo_inv (cs : CoxeterSystem M W) (k : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs k⁻¹ (CoxeterSystem.geometricRepresentation cs k x) = x := by
  show (CoxeterSystem.geometricRepresentation cs k⁻¹ * CoxeterSystem.geometricRepresentation cs k) x = x
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

private theorem tk_inj (cs : CoxeterSystem M W) (k : W) : Function.Injective (tk cs k) := by
  intro v w h
  cases v
  cases w
  simp only [tk, FussVtx.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := congrArg (CoxeterSystem.geometricRepresentation cs k⁻¹) h3
  rw [geo_inv, geo_inv] at h4
  rw [h1, h2, h4]

open Classical in
private theorem pf_mul (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (k z : W) :
    pf χ f (k * z) = (pf χ f z).image (tk cs k) := by
  unfold pf
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  simp only [Function.comp_apply, tk]
  rw [map_mul]
  rfl

open Classical in
/-- `CPF^(m)(W)` is invariant under the left translations. -/
private theorem cpfL_tk [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (k : W)
    (S : Finset (FussVtx B)) : S ∈ cpfL cs χ m ↔ S.image (tk cs k) ∈ cpfL cs χ m := by
  simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, z, hf, rfl⟩
    exact ⟨f, k * z, hf, pf_mul cs χ f k z⟩
  · rintro ⟨f, z, hf, hS⟩
    refine ⟨f, k⁻¹ * z, hf, ?_⟩
    apply Finset.image_injective (tk_inj cs k)
    show (pf χ f (k⁻¹ * z)).image (tk cs k) = S.image (tk cs k)
    rw [← pf_mul, mul_inv_cancel_left, hS]

open Classical in
private theorem cpfL_tk_surj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (k : W)
    (S : Finset (FussVtx B)) (hS : S ∈ cpfL cs χ m) : ∃ S' : Finset (FussVtx B), S = S'.image (tk cs k) := by
  simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists] at hS
  obtain ⟨f, z, _, rfl⟩ := hS
  refine ⟨pf χ f (k⁻¹ * z), ?_⟩
  rw [← pf_mul, mul_inv_cancel_left]

/-- Interval-shelling data are carried by an injective map that preserves the complex. -/
private theorem ivData_map {V : Type*} [LinearOrder V] (φ : V → V) (hφ : Function.Injective φ) (K : Finset (Finset V))
    (hK1 : ∀ S : Finset V, S ∈ K ↔ S.image φ ∈ K) (hK2 : ∀ S ∈ K, ∃ S' : Finset V, S = S'.image φ) (n N : ℕ) (Fc τ : ℕ → Finset V)
    (h : IvData K n N Fc τ) :
    IvData K n N (fun i => (Fc i).image φ) (fun i => (τ i).image φ) := by
  refine ⟨fun i hi => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hφ]
    exact (h.1 i hi).1
  · exact Finset.image_subset_image (h.1 i hi).2.1
  · intro S hS
    dsimp only at hS ⊢
    obtain ⟨S', hS'⟩ : ∃ S' : Finset V, S' ⊆ Fc i ∧ S'.image φ = S := by
      refine ⟨(Fc i).filter fun a => φ a ∈ S, Finset.filter_subset _ _, ?_⟩
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.mp ha).2
      · intro hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hS hv)
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hv⟩, rfl⟩
    obtain ⟨hsub, rfl⟩ := hS'
    rw [← hK1]
    have key := (h.1 i hi).2.2 S' hsub
    constructor
    · rintro ⟨h1, h2⟩
      exact (Finset.image_subset_image_iff hφ).2
        (key.1 ⟨h1, fun j hj hj' => h2 j hj (Finset.image_subset_image hj')⟩)
    · intro h3
      obtain ⟨h1, h2⟩ := key.2 ((Finset.image_subset_image_iff hφ).1 h3)
      exact ⟨h1, fun j hj hj' => h2 j hj ((Finset.image_subset_image_iff hφ).1 hj')⟩
  · intro S hS
    obtain ⟨S', rfl⟩ := hK2 S hS
    obtain ⟨i, hi, hsub⟩ := h.2 S' ((hK1 S').2 hS)
    exact ⟨i, hi, Finset.image_subset_image hsub⟩

theorem prescribed_on_identity_sheet [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (h : ∀ a ∈ labelsM cs m, ∃ N : ℕ, ∃ F R : ℕ → Finset (FussVtx B),
      IvData (cpfL cs χ m) (Fintype.card B) N F R ∧
      ∀ i < N, point cs χ a ∈ F i → point cs χ a ∈ R i) :
    IsDCM (cpfL cs χ m) ∧ ∀ s ∈ cpfL cs χ m, IsDCM (link (cpfL cs χ m) s) := by
  classical
  apply of_prescribed_vertex_shellings _ (cpfL_isComplex cs χ m) (Fintype.card B)
  intro v hv
  obtain ⟨⟨f,z⟩,hf,he⟩ := mem_image_any.mp hv
  have hv' : v ∈ pf χ f z := he.symm ▸ Finset.mem_singleton_self v
  obtain ⟨a,ha,rfl⟩ := mem_image_any.mp hv'
  have hgamma : f ∈ gammaP χ m := (Finset.mem_product.mp hf).1
  have hlab := Finset.mem_powerset.mp (mem_filter_any.mp hgamma).1 ha
  obtain ⟨N,F,R,hshell,hvR⟩ := h a hlab
  refine ⟨N, fun i => (F i).image (tk cs z), fun i => (R i).image (tk cs z),
    ivData_map _ (tk_inj cs z) _ (cpfL_tk cs χ m z) (cpfL_tk_surj cs χ m z) _ _ _ _ hshell, ?_⟩
  intro i hi
  change tk cs z (point cs χ a) ∈ (F i).image (tk cs z) →
    tk cs z (point cs χ a) ∈ (R i).image (tk cs z)
  intro hmem
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hmem
  exact Finset.mem_image_of_mem _ (hvR i hi ((tk_inj cs z he) ▸ hw))

end Parking

end HXP1C75AAux

theorem P1C75A.unitProof_P1C75A : P1C75A.UNIT_P1C75A := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  by_cases hsmall : Subsingleton B
  · let _ : LinearOrder (FUSS.FussVtx B) := FUSS.FussVtx.linearOrder B
    have : Subsingleton B := hsmall
    obtain ⟨i⟩ := hirr.1
    have h := HXP1C75AAux.rank_one cs i χ m hm
    exact ⟨h, fun _ hs => HXP1C75AAux.isDCM_link h hs⟩
  · apply HXP1C75AAux.prescribed_on_identity_sheet cs χ m
    -- Apply Theorem 7.3 to the singleton on the identity sheet.
    intro a ha
    obtain ⟨ρ, hρ⟩ := HXP1C75AAux.labelOrderExists cs χ m
    have hlist := HXP1C75AAux.paperListExists cs χ m ρ hρ
    have hsign := HXP1C75AAux.positiveWall cs hirr χ m hm ρ hρ
    obtain ⟨k, _, shell, _⟩ := (P1FCP.unitProof_FC1P HXP1C75AAux.thm52_proved
      HXP1C75AAux.P1MIN4.lem43b_proved P1MIN2.l44_proved
      M cs hirr χ m hm ρ hρ (fun _ => 1) hsign hlist {HXP1C75AAux.point cs χ a}
      (HXP1C75AAux.singleton_face cs χ m ha) (Finset.singleton_nonempty _)).2
    obtain ⟨N, Cs, zs, horder⟩ := hlist
    obtain ⟨hinterval, hvertex⟩ := shell N Cs zs horder
    exact ⟨N, _, _, hinterval, by simpa only [Finset.singleton_subset_iff] using hvertex⟩
