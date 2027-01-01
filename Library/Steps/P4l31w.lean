/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4l41d
public import Library.Steps.P4l31e
public import Library.Steps.P4sgbc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L31W

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `Z(w)`: the roots orthogonal to every vector fixed by `w` or by `-w`. -/
def Zw (Q : CoxFactor) (w : Q.G) : Set (Q.B →₀ ℝ) := RP Q {x | grp Q w x = x ∨ grp Q w x = -x}

/-- `C` has a branch node: some node of `C` has exactly three neighbours in `C` (joined to it: distinct and not orthogonal). -/
def CompBranch (Q : CoxFactor) (C : Set (Q.B →₀ ℝ)) : Prop :=
  ∃ b ∈ C, {y | y ∈ C ∧ Jn Q b y}.ncard = 3

/-- **Lemma 3.1, the clauses (a) direct sum, (b) span and rank, (c) one branch component and the `D_(2k)` component.** -/
def UNIT_P4L31W : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    LinearMap.ker (grp Q (w * w) - LinearMap.id) =
      LinearMap.ker (grp Q w - LinearMap.id) ⊔ LinearMap.ker (grp Q w + LinearMap.id) ∧
    Disjoint (LinearMap.ker (grp Q w - LinearMap.id)) (LinearMap.ker (grp Q w + LinearMap.id)) ∧
    Submodule.span ℝ (Zw Q w) = P4L41D.Mov Q (w * w) ∧
    (Module.finrank ℝ (Submodule.span ℝ (Zw Q w)) : ℤ) = 2 * ((nonreal Q w / 2 : ℕ) : ℤ) ∧
    (Module.finrank ℝ (Submodule.span ℝ (Zw Q w)) : ℤ) = (PRINTBR.reflLen Q.cs (w * w) : ℤ) ∧
    (∀ C₁ C₂ : Set (Q.B →₀ ℝ), IsCompS Q (Zs Q w) C₁ → IsCompS Q (Zs Q w) C₂ →
      CompBranch Q C₁ → CompBranch Q C₂ → C₁ = C₂) ∧
    (∀ C : Set (Q.B →₀ ℝ), IsCompS Q (Zs Q w) C →
      (∃ k : ℕ, 2 ≤ k ∧ ∃ e : Fin (2 * k) ≃ C, ∀ a b : Fin (2 * k), bf Q (e a) (e b) = P4L31E.DGram (2 * k) a b) →
      ((fun g => grp Q w g) '' {g | g ∈ Zw Q w ∧ g ∈ Submodule.span ℝ C} = {g | g ∈ Zw Q w ∧ g ∈ Submodule.span ℝ C}) ∧
      (∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧ ∀ c ∈ C, grp Q (w * w) c = grp Q v c))

end P4L31W

namespace HXP4L31WAux

open F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP P4L31W
open P4L41AAux (memA memB g_inv_g g_g_inv)
open HXDKITAux (grp_mul grp_one bf_grp)

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem square_kernel (Q : CoxFactor) (w : Q.G) :
    LinearMap.ker (grp Q (w * w) - LinearMap.id) =
      LinearMap.ker (grp Q w - LinearMap.id) ⊔
        LinearMap.ker (grp Q w + LinearMap.id) := by
  ext x
  rw [memA, Submodule.mem_sup]
  constructor
  · intro hx
    have hxx : grp Q w (grp Q w x) = x := (grp_mul Q w w x).symm.trans hx
    let a := (1 / 2 : ℝ) • (x + grp Q w x)
    let b := (1 / 2 : ℝ) • (x - grp Q w x)
    refine ⟨a, (memA Q w a).2 ?_, b, (memB Q w b).2 ?_, ?_⟩
    · dsimp only [a]
      rw [map_smul, map_add, hxx, add_comm]
    · dsimp only [b]
      rw [map_smul, map_sub, hxx, ← smul_neg, neg_sub]
    · dsimp only [a, b]
      rw [← smul_add, show (x + grp Q w x) + (x - grp Q w x) = x + x by abel,
        ← two_smul ℝ x, smul_smul]
      norm_num
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha' := (memA Q w a).1 ha
    have hb' := (memB Q w b).1 hb
    rw [grp_mul, map_add, ha', hb', map_add, ha', map_neg, hb', neg_neg]

private theorem eigenspaces_disjoint (Q : CoxFactor) (w : Q.G) :
    Disjoint (LinearMap.ker (grp Q w - LinearMap.id))
      (LinearMap.ker (grp Q w + LinearMap.id)) := by
  refine Submodule.disjoint_def.2 fun x hx hy => ?_
  have h : x = -x := ((memA Q w x).1 hx).symm.trans ((memB Q w x).1 hy)
  have hz : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel x
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem residual_span (Q : CoxFactor) (w : Q.G) :
    Submodule.span ℝ (Zw Q w) = P4L41D.Mov Q (w * w) := by
  have hz : Zw Q w = roots Q.cs ∩ (P4L41D.Mov Q (w * w) : Set (Q.B →₀ ℝ)) :=
    (P4L41D.unitProof_P4L41D Q w).1
  let F := CoxeterMatrix.geometricForm Q.M
  let K := LinearMap.ker (grp Q (w * w) - LinearMap.id)
  let U := Submodule.span ℝ (Zw Q w)
  have hW := (W2.unitProof_W2 Q.B Q.G Q.M Q.cs).2
  have hclosure := (hW (K : Set (Q.B →₀ ℝ)) (w * w)).1
    (fun x hx => (memA Q (w * w) x).1 hx)
  have hfix : F.orthogonal U ≤ K := by
    intro x hx
    apply (memA Q (w * w) x).2
    refine ((hW ({x} : Set (Q.B →₀ ℝ)) (w * w)).2 ?_) x (Set.mem_singleton x)
    refine Subgroup.closure_mono ?_ hclosure
    rintro t ⟨r, hr, ht, hrt⟩
    have hrZ : r ∈ Zw Q w := by
      rw [hz]
      exact ⟨hr, (HXP4L41DAux.mem_mov_iff Q (w * w) r).2 fun y hy =>
        (mul_eq_zero.mp (hrt y ((memA Q (w * w) y).2 hy))).resolve_left (by norm_num)⟩
    refine ⟨r, hr, ht, ?_⟩
    intro y hy
    have he : y = x := Set.mem_singleton_iff.mp hy
    subst y
    have horth := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) r (Submodule.subset_span hrZ)
    change 2 * F r x = 0
    rw [horth, mul_zero]
  have hrefl : F.IsRefl := fun x y h => (F16.Glue.geometricForm_comm (M := Q.M) y x).trans h
  change U = F.orthogonal K
  apply le_antisymm
  · exact Submodule.span_le.mpr fun r hr => (hz.le hr).2
  · calc
      F.orthogonal K ≤ F.orthogonal (F.orthogonal U) :=
        LinearMap.BilinForm.orthogonal_le hfix
      _ = U := LinearMap.BilinForm.orthogonal_orthogonal (P4L41AAux.nondeg Q) hrefl U

private theorem residual_simple_span (Q : CoxFactor) (w : Q.G) :
    Submodule.span ℝ (Zs Q w) = Submodule.span ℝ (Zw Q w) := by
  classical
  obtain ⟨g, I, hsimple, hexpand⟩ :=
    HXDSYSAux.simple_system Q {x | grp Q w x = x ∨ grp Q w x = -x} 1
  have hZ : Zs Q w = (fun i => grp Q g (simpleRoot i)) '' (↑I : Set Q.B) := hsimple
  have hpos (r : Q.B →₀ ℝ) (hr : r ∈ Zw Q w) (hp : IsPosRoot Q r) :
      r ∈ Submodule.span ℝ (Zs Q w) := by
    have hp' : r ∈ PS Q 1 (Zw Q w) := ⟨hr, by simpa only [inv_one, grp_one] using hp⟩
    obtain ⟨c, _, hc⟩ := hexpand r hp'
    rw [hc]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hZ.symm ▸ ⟨i, hi, rfl⟩))
  apply le_antisymm
  · exact Submodule.span_mono fun r hr => hr.1.1
  · apply Submodule.span_le.mpr
    intro r hr
    rcases (F73.Bridge.root_nonneg_or_nonpos Q.cs hr.1).1 with hp | hn
    · exact hpos r hr ⟨hr.1, hp⟩
    · have hnZ : -r ∈ Zw Q w := by
        refine ⟨(F16.Glue.neg_mem_roots_iff Q.cs r).2 hr.1, fun x hx => ?_⟩
        have h : CoxeterMatrix.geometricForm Q.M r x = 0 := hr.2 x hx
        change CoxeterMatrix.geometricForm Q.M (-r) x = 0
        rw [map_neg, LinearMap.neg_apply, h, neg_zero]
      have hnp : IsPosRoot Q (-r) := ⟨hnZ.1, fun i => by
        simpa only [Finsupp.neg_apply] using neg_nonneg.mpr (hn i)⟩
      have hm := hpos (-r) hnZ hnp
      change r ∈ Submodule.span ℝ (Zs Q w)
      simpa only [neg_neg] using (Submodule.span ℝ (Zs Q w)).neg_mem hm

private theorem local_of_square_fixed (Q : CoxFactor) (w t : Q.G)
    (ht : ∀ x, grp Q (w * w) x = x → grp Q t x = x) :
    HXDZSMAux.LocalAt Q (Zs Q w) t := by
  intro x hx
  let F := CoxeterMatrix.geometricForm Q.M
  have horth : x ∈ F.orthogonal (Submodule.span ℝ (Zs Q w)) := by
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy => ?_
    have hs := HXDZSMAux.span_pair_zero
      (a := x) (fun c hc => (F16.Glue.geometricForm_comm (M := Q.M) x c).trans (hx c hc)) hy
    exact (F16.Glue.geometricForm_comm (M := Q.M) y x).trans hs
  have hrefl : F.IsRefl := fun a b h => (F16.Glue.geometricForm_comm (M := Q.M) b a).trans h
  rw [residual_simple_span, residual_span, P4L41D.Mov] at horth
  change x ∈ F.orthogonal (F.orthogonal (LinearMap.ker (grp Q (w * w) - LinearMap.id))) at horth
  rw [LinearMap.BilinForm.orthogonal_orthogonal (P4L41AAux.nondeg Q) hrefl] at horth
  exact ht x ((memA Q (w * w) x).1 horth)

private theorem unique_branch (Q : CoxFactor) (w : Q.G)
    (C₁ C₂ : Set (Q.B →₀ ℝ)) (hC₁ : IsCompS Q (Zs Q w) C₁)
    (hC₂ : IsCompS Q (Zs Q w) C₂) (hb₁ : CompBranch Q C₁) (hb₂ : CompBranch Q C₂) :
    C₁ = C₂ := by
  obtain ⟨g, I, hsimple, _⟩ :=
    HXDSYSAux.simple_system Q {x | grp Q w x = x ∨ grp Q w x = -x} 1
  let f := fun i : Q.B => grp Q g (simpleRoot i)
  have hZ : Zs Q w = f '' (↑I : Set Q.B) := hsimple
  have branch_index (C : Set (Q.B →₀ ℝ)) (hC : C ⊆ Zs Q w) (h : CompBranch Q C) :
      ∃ i : Q.B, f i ∈ C ∧ Br Q i := by
    obtain ⟨b, hb, hn⟩ := h
    have hbZ := hZ.le (hC hb)
    obtain ⟨i, _, rfl⟩ := hbZ
    refine ⟨i, hb, HXDKITAux.br_of_le Q i ?_⟩
    let N := {j | j ≠ i ∧ bf Q (simpleRoot i) (simpleRoot j) ≠ 0}
    have hsub : {y | y ∈ C ∧ Jn Q (f i) y} ⊆ f '' N := by
      rintro y ⟨hy, hjoin⟩
      obtain ⟨j, _, rfl⟩ := hZ.le (hC hy)
      refine ⟨j, ⟨fun e => hjoin.1 (congrArg f e.symm), ?_⟩, rfl⟩
      exact fun he => hjoin.2 ((bf_grp Q g (simpleRoot i) (simpleRoot j)).trans he)
    rw [← hn, ← Set.ncard_image_of_injective N (HXDKITAux.f_inj Q g)]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨i, hi, hbi⟩ := branch_index C₁ hC₁.1 hb₁
  obtain ⟨j, hj, hbj⟩ := branch_index C₂ hC₂.1 hb₂
  have he := (HXDKITAux.partT Q).2.2.1 i j hbi hbj
  exact HXRHOPAux.comp_eq Q _ C₁ C₂ (f i) hC₁ hC₂ hi (he.symm ▸ hj)

private theorem image_mul (Q : CoxFactor) (a b : Q.G) (S : Set (Q.B →₀ ℝ)) :
    grp Q (a * b) '' S = grp Q a '' (grp Q b '' S) := by
  rw [Set.image_image]
  exact congrArg (fun f : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) => f '' S) (funext (grp_mul Q a b))

private theorem root_image (Q : CoxFactor) (w : Q.G) : grp Q w '' Zw Q w = Zw Q w := by
  obtain ⟨hstab, _, _, _, hroot, _⟩ := P4L41A.unitProof_P4L41A Q w
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hrRoot, hrU⟩ := (hroot r).1 hr
    exact (hroot _).2 ⟨F16.Glue.geometricRepresentation_mem_roots Q.cs w hrRoot, hstab _ hrU⟩
  · have hi : Function.Injective (grp Q w) :=
      F16.Glue.geometricRepresentation_apply_injective Q.cs w
    exact (Set.ncard_image_of_injective (Zw Q w) hi).ge
  · exact (F73.RootApi.roots_finite Q.cs).subset fun _ hr => hr.1

private theorem w_simple_transport (Q : CoxFactor) (w : Q.G) :
    Smp Q (PS Q w (Zw Q w)) = grp Q w '' Zs Q w := by
  let f := grp Q w
  let P := PS Q 1 (Zw Q w)
  have hi : Function.Injective f := F16.Glue.geometricRepresentation_apply_injective Q.cs w
  have hZ : f '' Zw Q w = Zw Q w := root_image Q w
  have hp : PS Q w (Zw Q w) = f '' P := by
    ext r
    obtain ⟨a, rfl⟩ : ∃ a, f a = r := ⟨grp Q w⁻¹ r, g_g_inv Q w r⟩
    change (f a ∈ Zw Q w ∧ IsPosRoot Q (grp Q w⁻¹ (f a))) ↔ f a ∈ f '' P
    rw [hi.mem_set_image, show grp Q w⁻¹ (f a) = a from g_inv_g Q w a]
    change (f a ∈ Zw Q w ∧ IsPosRoot Q a) ↔
      a ∈ Zw Q w ∧ IsPosRoot Q (grp Q (1 : Q.G)⁻¹ a)
    rw [inv_one, grp_one]
    exact and_congr ((show f a ∈ Zw Q w ↔ f a ∈ f '' Zw Q w by rw [hZ]).trans
      hi.mem_set_image) Iff.rfl
  rw [hp]
  change Smp Q (f '' P) = f '' Smp Q P
  ext r
  obtain ⟨a, rfl⟩ : ∃ a, f a = r := ⟨grp Q w⁻¹ r, g_g_inv Q w r⟩
  change (f a ∈ f '' P ∧ f a ∉ Submodule.span NNReal (f '' P \ {f a})) ↔
    f a ∈ f '' Smp Q P
  rw [hi.mem_set_image, hi.mem_set_image]
  have hd : f '' (P \ {a}) = f '' P \ {f a} := by rw [Set.image_sdiff hi, Set.image_singleton]
  have hm := Submodule.map_span (R := NNReal) (f.restrictScalars NNReal) (P \ {a})
  change (Submodule.span NNReal (P \ {a})).map (f.restrictScalars NNReal) =
    Submodule.span NNReal (f '' (P \ {a})) at hm
  rw [← hd, ← hm]
  change (a ∈ P ∧ f a ∉ f '' (↑(Submodule.span NNReal (P \ {a})) : Set (Q.B →₀ ℝ))) ↔
    a ∈ P ∧ a ∉ Submodule.span NNReal (P \ {a})
  rw [hi.mem_set_image]
  rfl

/-- Transport the simple system through successive ambient walls using the pointwise stabilizer. -/
private theorem chamber_lift (Q : CoxFactor) (X : Set (Q.B →₀ ℝ)) (z : Q.G) :
    ∃ t : Q.G, (∀ x ∈ X, grp Q t x = x) ∧
      Smp Q (PS Q z (RP Q X)) = grp Q t '' Smp Q (PS Q 1 (RP Q X)) := by
  classical
  apply Q.cs.simple_induction_right (p := fun y =>
    ∃ t : Q.G, (∀ x ∈ X, grp Q t x = x) ∧
      Smp Q (PS Q y (RP Q X)) = grp Q t '' Smp Q (PS Q 1 (RP Q X)))
  · refine ⟨1, fun x _ => grp_one Q x, ?_⟩
    rw [show (⇑(grp Q 1)) = id from funext (grp_one Q), Set.image_id]
  · intro y i ih
    obtain ⟨t, ht, hsys⟩ := ih
    let A := {a | a ∈ PS Q y (RP Q X) ∧ IsNegRoot Q (grp Q (y * Q.cs.simple i)⁻¹ a)}
    let r := grp Q y (simpleRoot i)
    have only_wall (a : Q.B →₀ ℝ) (ha : a ∈ A) : a = r := by
      by_contra hne
      have ha' : grp Q y⁻¹ a ≠ simpleRoot i := by
        intro he
        apply hne
        change a = grp Q y (simpleRoot i)
        rw [← he, g_g_inv]
      have hpos := U09pAux.simple_positive_away Q i ha.1.2 ha'
      have hneg := ha.2
      change IsNegRoot Q (grp Q (y * Q.cs.simple i)⁻¹ a) at hneg
      rw [mul_inv_rev, Q.cs.inv_simple, grp_mul] at hneg
      exact F16.Glue.root_ne_zero Q.cs hneg.1 (by
        ext j
        exact le_antisymm (hneg.2 j) (hpos.2 j))
    have hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → bf Q a b = 0 := by
      intro a ha b hb hab
      exact (hab ((only_wall a ha).trans (only_wall b hb).symm)).elim
    have hnext := (HXDSYSAux.orthogonal_change Q X y (y * Q.cs.simple i) A rfl hpair).2
    by_cases hA : A.Nonempty
    · obtain ⟨a, ha⟩ := hA
      have hr : r ∈ A := only_wall a ha ▸ ha
      have hAs : A = {r} := Set.Subset.antisymm
        (fun b hb => Set.mem_singleton_iff.mpr (only_wall b hb)) (Set.singleton_subset_iff.mpr hr)
      let s := y * Q.cs.simple i * y⁻¹
      have hs (x : Q.B →₀ ℝ) : grp Q s x = x - (2 * bf Q r x) • r :=
        HXDZSMAux.conjugate_reflection y i x
      have hact : sA Q A = ⇑(grp Q s) := by
        funext x
        rw [hs, hAs]
        simp [sA]
      refine ⟨s * t, ?_, ?_⟩
      · intro x hx
        rw [grp_mul, ht x hx, hs, hr.1.1.2 x hx, mul_zero, zero_smul, sub_zero]
      · rw [hnext, hact, hsys]
        exact (image_mul Q s t _).symm
    · have hAe := Set.not_nonempty_iff_eq_empty.mp hA
      have hact : sA Q A = id := by
        funext x
        simp [hAe, sA]
      exact ⟨t, ht, by rw [hnext, hact, Set.image_id, hsys]⟩

private theorem transport_branch (Q : CoxFactor) (u : Q.G) {S C : Set (Q.B →₀ ℝ)}
    (hS : grp Q u '' S = S) (hC : IsCompS Q S C) (hb : CompBranch Q C) :
    IsCompS Q S (grp Q u '' C) ∧ CompBranch Q (grp Q u '' C) := by
  let f := grp Q u
  have hinj : Function.Injective f := F16.Glue.geometricRepresentation_apply_injective Q.cs u
  have hj (a b : Q.B →₀ ℝ) : Jn Q (f a) (f b) ↔ Jn Q a b := by
    change (f a ≠ f b ∧ bf Q (f a) (f b) ≠ 0) ↔ (a ≠ b ∧ bf Q a b ≠ 0)
    rw [hinj.ne_iff, bf_grp]
  have hComp : IsCompS Q (f '' S) (f '' C) := by
    refine ⟨Set.image_mono hC.1, hC.2.1.image f, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact ⟨y, hC.2.2.1 x hx y hy ((hj x y).1 hxy), rfl⟩
    · intro D hD hDn hclosed
      have hsub : f ⁻¹' D ⊆ C := fun x hx => hinj.mem_set_image.mp (hD hx)
      have hn : (f ⁻¹' D).Nonempty := by
        obtain ⟨y, hy⟩ := hDn
        refine ⟨grp Q u⁻¹ y, ?_⟩
        change f (grp Q u⁻¹ y) ∈ D
        rwa [show f (grp Q u⁻¹ y) = y from g_g_inv Q u y]
      have he := hC.2.2.2 (f ⁻¹' D) hsub hn (by
        intro x hx y hy hxy
        exact hclosed (f x) hx (f y) ⟨y, hy, rfl⟩ ((hj x y).2 hxy))
      refine Set.Subset.antisymm hD ?_
      rintro _ ⟨x, hx, rfl⟩
      change x ∈ f ⁻¹' D
      rwa [he]
  refine ⟨hS ▸ hComp, ?_⟩
  obtain ⟨b, hbC, hcard⟩ := hb
  refine ⟨f b, ⟨b, hbC, rfl⟩, ?_⟩
  have hset : {y | y ∈ f '' C ∧ Jn Q (f b) y} = f '' {y | y ∈ C ∧ Jn Q b y} := by
    ext y
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hba⟩
      exact ⟨a, ⟨ha, (hj b a).1 hba⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hba⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (hj b a).2 hba⟩
  rw [hset, Set.ncard_image_of_injective _ hinj, hcard]

private theorem component_clauses (Q : CoxFactor) (w : Q.G) (C : Set (Q.B →₀ ℝ))
    (hC : IsCompS Q (Zs Q w) C)
    (hType : ∃ k : ℕ, 2 ≤ k ∧ ∃ e : Fin (2 * k) ≃ C,
      ∀ a b : Fin (2 * k), bf Q (e a) (e b) = P4L31E.DGram (2 * k) a b) :
    ((fun g => grp Q w g) '' {g | g ∈ Zw Q w ∧ g ∈ Submodule.span ℝ C} =
      {g | g ∈ Zw Q w ∧ g ∈ Submodule.span ℝ C}) ∧
      (∃ v : Q.G, (∀ x, (∀ c ∈ C, bf Q c x = 0) → grp Q v x = x) ∧
        ∀ c ∈ C, grp Q (w * w) c = grp Q v c) := by
  let X : Set (Q.B →₀ ℝ) := {x | grp Q w x = x ∨ grp Q w x = -x}
  obtain ⟨g, I, hsimple, _⟩ := HXDSYSAux.simple_system Q X 1
  have hZ : Zs Q w = (fun i => grp Q g (simpleRoot i)) '' (↑I : Set Q.B) := hsimple
  have hsq := local_of_square_fixed Q w (w * w) (fun _ hx => hx)
  obtain ⟨v, hv, hva⟩ := HXDZSMAux.restrict_to_component g I hZ hC (w * w) hsq
  refine ⟨?_, ⟨v, hv, fun c hc => (hva c (Submodule.subset_span hc)).1⟩⟩
  obtain ⟨k, hk, e, he⟩ := hType
  have hn : 4 ≤ 2 * k := by omega
  have ho : Odd (2 * k - 3) := ⟨k - 2, by omega⟩
  obtain ⟨b, hb⟩ := HXP4SGBCAux.exists_oddShape_of_dGram hn ho hC e he
  have branch : CompBranch Q C := ⟨b, hb.2.1, hb.2.2.1⟩
  obtain ⟨t, ht, hts⟩ := chamber_lift Q X w
  have htZw : grp Q t '' Zs Q w = grp Q w '' Zs Q w :=
    hts.symm.trans (w_simple_transport Q w)
  let u := t⁻¹ * w
  have hu : grp Q u '' Zs Q w = Zs Q w := by
    change grp Q (t⁻¹ * w) '' Zs Q w = Zs Q w
    rw [image_mul, ← htZw, ← image_mul, inv_mul_cancel,
      show (⇑(grp Q 1)) = id from funext (grp_one Q), Set.image_id]
  obtain ⟨huC, huB⟩ := transport_branch Q u hu hC branch
  have hCu := unique_branch Q w _ _ huC hC huB branch
  have htFixed : ∀ x, grp Q (w * w) x = x → grp Q t x = x := by
    intro x hx
    have hm := (memA Q (w * w) x).2 hx
    rw [square_kernel] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
    rw [map_add, ht a (Or.inl ((memA Q w a).1 ha)), ht b (Or.inr ((memB Q w b).1 hb))]
  obtain ⟨r, _, hr⟩ :=
    HXDZSMAux.restrict_to_component g I hZ hC t (local_of_square_fixed Q w t htFixed)
  have htSpan (x : Q.B →₀ ℝ) (hx : x ∈ Submodule.span ℝ C) :
      grp Q t x ∈ Submodule.span ℝ C := (hr x hx).1.symm ▸ (hr x hx).2
  have hwSpan : Submodule.span ℝ C ≤ (Submodule.span ℝ C).comap (grp Q w) := by
    refine Submodule.span_le.mpr fun c hc => ?_
    have huc : grp Q u c ∈ C := hCu.le ⟨c, hc, rfl⟩
    change grp Q w c ∈ Submodule.span ℝ C
    rw [← show t * u = w by simp [u], grp_mul]
    exact htSpan _ (Submodule.subset_span huc)
  have hroot := root_image Q w
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨a, ⟨ha, haC⟩, rfl⟩
    exact ⟨hroot.le ⟨a, ha, rfl⟩, hwSpan haC⟩
  · exact (Set.ncard_image_of_injective _
      (F16.Glue.geometricRepresentation_apply_injective Q.cs w)).ge
  · exact (F73.RootApi.roots_finite Q.cs).subset fun _ hx => hx.1.1

end HXP4L31WAux

theorem P4L31W.unitProof_P4L31W : P4L31W.UNIT_P4L31W := by
  intro Q w
  let _ : Group Q.G := Q.instGroup
  have hKer := HXP4L31WAux.square_kernel Q w
  have hSpan := HXP4L31WAux.residual_span Q w
  have hU : P4L41D.Mov Q (w * w) = P4L41A.Uw Q w := by
    unfold P4L41D.Mov P4L41A.Uw
    rw [hKer]
  obtain ⟨_, _, hDim, hLength, _, _⟩ := P4L41A.unitProof_P4L41A Q w
  refine ⟨hKer, HXP4L31WAux.eigenspaces_disjoint Q w, hSpan, ?_, ?_,
    HXP4L31WAux.unique_branch Q w, HXP4L31WAux.component_clauses Q w⟩
  · rw [hSpan, hU]
    exact hDim
  · rw [hSpan, hU]
    exact hLength
