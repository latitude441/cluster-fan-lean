/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base001.Basic
public import Library.Steps.Latfu

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4P51NI

open F1 LLLATL

open Classical in
/-- `X^g`: the faces of `X` all of whose vertices are fixed by `g`. -/
noncomputable def fixedSub {V : Type} [LinearOrder V] {X : Finset (Finset V)} (g : SimplicialInvolution X) : Finset (Finset V) :=
  X.filter (fun s => ∀ x ∈ s, g.perm x = x)

/-- **Proposition 5.1 of the earlier paper on fixed complexes and reflection traces**, whole, with the hypothesis that a face mapped to itself is fixed pointwise. -/
def UNIT_P4P51NI : Prop :=
  ∀ {V : Type} [LinearOrder V] (X : Finset (Finset V)) (g : SimplicialInvolution X) (a z : ℤ) (N : ℕ),
    IsComplex X →
    (∀ s ∈ X, s.map g.perm.toEmbedding = s → ∀ x ∈ s, g.perm x = x) →
    (∀ i, i ≠ a → Subsingleton (homology X i)) → Module.Free ℤ (homology X a) → Module.Finite ℤ (homology X a) →
    (∀ i, i ≠ z → Subsingleton (homology (fixedSub g) i)) → Nonempty (homology (fixedSub g) z ≃ₗ[ℤ] (Fin N → ℤ)) →
    EquivariantlyIsomorphic (homologyAction g a)
      (productAction (signedCopies (decide (Even (a - z))) N)
        (regularCopies ((Module.finrank ℤ (homology X a) - N) / 2)))

end P4P51NI

namespace HXP4P51NIAux

open F1 LLLATL HXLATFUAux.Lattice

noncomputable section

-- The proofs of this section need the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] Submodule.module Submodule.Quotient.module
attribute [local instance 1200] Pi.module

open private restrictAction quotientAction tateD_eq_zero_iff rel_iff_diff PairSequence.H
  SubdivisionPair.absolute SubdivisionPair.absolute_homology SubdivisionPair.identityAction
  SubdivisionPair.identity_hom SubdivisionPair.sequence from Library.Steps.Latfu

private def applySign {M : Type*} [Neg M] (b : Bool) (x : M) : M :=
  if b then x else -x

private theorem map_applySign {M L : Type*} [AddCommGroup M] [AddCommGroup L]
    [Module ℤ M] [Module ℤ L] (f : M →ₗ[ℤ] L) (b : Bool) (x : M) :
    f (applySign b x) = applySign b (f x) := by
  cases b <;> simp [applySign]

private abbrev positiveAt (i : ℕ) : Bool := decide (Even i)

private theorem positiveAt_succ (i : ℕ) : positiveAt (i+1) = !positiveAt i := by
  by_cases h : Even i <;> simp [positiveAt, Nat.even_add_one, h]

private def parityTwist {M : Type} [AddCommGroup M] [Module ℤ M]
    (b : Bool) (t : InvolutionModule M) : InvolutionModule M where
  act := applySign b t.act
  twice x := by
    cases b <;> simpa [applySign] using t.twice x

private theorem parityTwist_apply {M : Type} [AddCommGroup M] [Module ℤ M]
    (b : Bool) (t : InvolutionModule M) (x : M) :
    (parityTwist b t).act x = applySign b (t.act x) := by
  cases b <;> rfl

private theorem tateD_twist {M : Type} [AddCommGroup M] [Module ℤ M]
    (b : Bool) (t : InvolutionModule M) (p : Bool) (x : M) :
    tateD (parityTwist b t) p x = tateD t (if b then p else !p) x := by
  cases b <;> cases p <;>
    simp [tateD, parityTwist, applySign, sub_eq_add_neg]

private theorem twist_acyclic {M : Type} [AddCommGroup M] [Module ℤ M]
    (b : Bool) (t : InvolutionModule M) (ht : TateAcyclic t) :
    TateAcyclic (parityTwist b t) := by
  intro p x hx
  rw [tateD_twist] at hx
  obtain ⟨y, hy⟩ := ht _ _ hx
  refine ⟨y, ?_⟩
  rw [tateD_twist]
  cases b <;> cases p <;> exact hy

private theorem twist_tate_card {M : Type} [AddCommGroup M] [Module ℤ M]
    (b : Bool) (t : InvolutionModule M) (p : Bool) :
    Nat.card (Tate (parityTwist b t) p) = Nat.card (Tate t (if b then p else !p)) := by
  let q := if b then p else !p
  let e : TateRep (parityTwist b t) p ≃ TateRep t q :=
    Equiv.subtypeEquivRight fun x => by
      rw [← tateD_eq_zero_iff, ← tateD_eq_zero_iff, tateD_twist]
  have h (x y : TateRep (parityTwist b t) p) :
      TateRel (parityTwist b t) p x y ↔ TateRel t q (e x) (e y) := by
    rw [rel_iff_diff, rel_iff_diff]
    have hp : (if b then !p else !(!p)) = !q := by
      cases b <;> cases p <;> rfl
    exact exists_congr fun w => by rw [tateD_twist, hp]; rfl
  apply Nat.card_congr
  refine ⟨Quot.map e (fun {_ _} hxy => (h _ _).mp hxy),
    Quot.map e.symm (fun {x y} hxy => (h _ _).mpr (by simpa only [e.apply_symm_apply] using hxy)),
    ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ x => exact congrArg (Quot.mk _) (e.symm_apply_apply x)
  · intro x
    induction x using Quot.ind with
    | _ x => exact congrArg (Quot.mk _) (e.apply_symm_apply x)

private abbrev ChainProduct (C : InvolutiveChains) := (i : ℕ) → C.group i

/-- The two-periodic totalization has involution `(-1)^i g + d` on the chain product. -/
private def foldedAction (C : InvolutiveChains) : InvolutionModule (ChainProduct C) where
  act := LinearMap.pi fun i =>
    (parityTwist (positiveAt i) (C.act i)).act.comp (LinearMap.proj i) +
      (C.d i).comp (LinearMap.proj (i+1))
  twice x := by
    funext i
    change (parityTwist (positiveAt i) (C.act i)).act
        ((parityTwist (positiveAt i) (C.act i)).act (x i) + C.d i (x (i+1))) +
        C.d i ((parityTwist (positiveAt (i+1)) (C.act (i+1))).act (x (i+1)) +
          C.d (i+1) (x (i+2))) = x i
    rw [positiveAt_succ]
    cases positiveAt i <;>
      simp [parityTwist_apply, applySign, C.d_act, C.d_squared, (C.act i).twice (x i)]

private theorem folded_apply (C : InvolutiveChains) (x : ChainProduct C) (i : ℕ) :
    (foldedAction C).act x i =
      (parityTwist (positiveAt i) (C.act i)).act (x i) + C.d i (x (i+1)) := rfl

private theorem folded_tateD (C : InvolutiveChains) (p : Bool) (x : ChainProduct C) (i : ℕ) :
    tateD (foldedAction C) p x i =
      tateD (parityTwist (positiveAt i) (C.act i)) p (x i) -
        applySign p (C.d i (x (i+1))) := by
  cases p
  · change x i + (foldedAction C).act x i =
      x i + (parityTwist (positiveAt i) (C.act i)).act (x i) - (-C.d i (x (i+1)))
    rw [folded_apply]
    abel
  · change x i - (foldedAction C).act x i =
      x i - (parityTwist (positiveAt i) (C.act i)).act (x i) - C.d i (x (i+1))
    rw [folded_apply]
    abel

private theorem tateD_sub_boundary (C : InvolutiveChains) (p : Bool) (x y : ChainProduct C) :
    tateD (foldedAction C) p (x - tateD (foldedAction C) (!p) y) =
      tateD (foldedAction C) p x := by
  have hh := tateD_tateD (t := foldedAction C) (!p) y
  rw [Bool.not_not] at hh
  rw [map_sub, hh, sub_zero]

private theorem cycle_from_zero (C : InvolutiveChains) (p : Bool) (x : ChainProduct C) (i : ℕ)
    (hxi : x i = 0) (hDi : tateD (foldedAction C) p x i = 0) :
    C.d i (x (i+1)) = 0 := by
  rw [folded_tateD, hxi, map_zero, zero_sub, neg_eq_zero] at hDi
  cases p <;> simpa [applySign] using hDi

private def correction (C : InvolutiveChains) (p : Bool) (i : ℕ) (w : C.group (i+1)) :
    ChainProduct C :=
  Pi.single (i+1) (-applySign p w)

private theorem correction_through (C : InvolutiveChains) (p : Bool) (i : ℕ)
    (w : C.group (i+1)) {j : ℕ} (hj : j ≤ i) :
    correction C p i w j = 0 :=
  Pi.single_eq_of_ne (by omega) _

private theorem correction_hit (C : InvolutiveChains) (p : Bool) (i : ℕ)
    (w : C.group (i+1)) :
    tateD (foldedAction C) p (correction C p i w) i = C.d i w := by
  rw [folded_tateD, correction_through C p i w le_rfl, map_zero, zero_sub]
  have h : correction C p i w (i+1) = -applySign p w := Pi.single_eq_same _ _
  rw [h]
  cases p <;> simp [applySign]

private theorem correction_below (C : InvolutiveChains) (p : Bool) (i : ℕ)
    (w : C.group (i+1)) {j : ℕ} (hj : j < i) :
    tateD (foldedAction C) p (correction C p i w) j = 0 := by
  rw [folded_tateD, correction_through C p i w (by omega),
    correction_through C p i w (by omega), map_zero, map_zero]
  cases p <;> simp [applySign]

private theorem boundary_of_vanishing (C : InvolutiveChains) (i : ℕ)
    (h : Subsingleton (C.kerD i ⧸ C.bdInKer i)) (x : C.kerD i) :
    ∃ y, C.d (i+1) y = x.val :=
  (Submodule.Quotient.mk_eq_zero _).mp (h.elim _ 0)

/-- Remove low coordinates successively using exactness of the simplicial differential. -/
private theorem clearBelow (C : InvolutiveChains) (p : Bool) (x : ChainProduct C) (l k : ℕ)
    (hx : ∀ i < l+1, x i = 0)
    (hD : ∀ i < l+k+1, tateD (foldedAction C) p x i = 0)
    (hh : ∀ i, l ≤ i → i < l+k → Subsingleton (C.kerD i ⧸ C.bdInKer i)) :
    ∃ y : ChainProduct C, (∀ i ≤ l+1, y i = 0) ∧
      ∀ i < l+k+1, (x - tateD (foldedAction C) (!p) y) i = 0 := by
  induction k with
  | zero => exact ⟨0, fun _ _ => rfl, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨y, hy, hxy⟩ := ih (fun i hi => hD i (by omega)) (fun i hi lt => hh i hi (by omega))
    let u := x - tateD (foldedAction C) (!p) y
    have hu : C.d (l+k) (u (l+k+1)) = 0 :=
      cycle_from_zero C p u (l+k) (hxy _ (by omega))
        (by rw [show tateD (foldedAction C) p u = _ from tateD_sub_boundary C p x y]
            exact hD _ (by omega))
    obtain ⟨w, hw⟩ := boundary_of_vanishing C (l+k) (hh _ (by omega) (by omega)) ⟨_, hu⟩
    let v := correction C (!p) (l+k+1) w
    have hv : tateD (foldedAction C) (!p) v (l+k+1) = u (l+k+1) :=
      (correction_hit C (!p) (l+k+1) w).trans hw
    refine ⟨y+v, ?_, ?_⟩
    · intro i hi
      change y i + v i = 0
      change y i + correction C (!p) (l+k+1) w i = 0
      rw [hy i hi, correction_through C (!p) (l+k+1) w (j := i) (by omega), add_zero]
    · intro i hi
      rw [map_add, show x - (tateD (foldedAction C) (!p) y +
        tateD (foldedAction C) (!p) v) = u - tateD (foldedAction C) (!p) v by dsimp [u]; abel]
      change (x - tateD (foldedAction C) (!p) y) i -
        tateD (foldedAction C) (!p) (correction C (!p) (l+k+1) w) i = 0
      by_cases h : i < l+k+1
      · rw [hxy i h, correction_below C (!p) (l+k+1) w h, sub_zero]
      · have he : i = l+k+1 := by omega
        subst i
        change u (l+k+1) - tateD (foldedAction C) (!p) v (l+k+1) = 0
        rw [hv, sub_self]

private def upperCycles (C : InvolutiveChains) (n : ℕ) : Submodule ℤ (ChainProduct C) := by
  let lo : ChainProduct C →ₗ[ℤ] ∀ i : Fin (n+1), C.group i.val :=
    LinearMap.pi fun i => LinearMap.proj i.val
  let d : ChainProduct C →ₗ[ℤ] C.group n := (C.d n).comp (LinearMap.proj (n+1))
  refine (lo.ker ⊓ d.ker).copy {x | (∀ i < n+1, x i = 0) ∧ C.d n (x (n+1)) = 0} ?_
  ext x
  change ((∀ i < n+1, x i = 0) ∧ C.d n (x (n+1)) = 0) ↔ x ∈ lo.ker ⊓ d.ker
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  exact ⟨fun ⟨h, hd⟩ => ⟨funext fun i => h i.val i.isLt, hd⟩,
    fun ⟨h, hd⟩ => ⟨fun i hi => congrFun h ⟨i, hi⟩, hd⟩⟩

private theorem upperCycles_stable (C : InvolutiveChains) (n : ℕ) :
    ∀ x ∈ upperCycles C n, (foldedAction C).act x ∈ upperCycles C n := by
  rintro x ⟨hlo, hcyc⟩
  constructor
  · intro i hi
    rw [folded_apply, hlo i hi, map_zero, zero_add]
    by_cases he : i = n
    · subst i
      exact hcyc
    · rw [hlo (i+1) (by omega), map_zero]
  · rw [folded_apply, map_add, parityTwist_apply, map_applySign, C.d_act, hcyc,
      map_zero, C.d_squared]
    cases positiveAt (n+1) <;> simp [applySign]

private abbrev upperAction (C : InvolutiveChains) (n : ℕ) :
    InvolutionModule (upperCycles C n) :=
  restrictAction (t := foldedAction C) (upperCycles C n) (upperCycles_stable C n)

private abbrev lowerAction (C : InvolutiveChains) (n : ℕ) :
    InvolutionModule (ChainProduct C ⧸ upperCycles C n) :=
  quotientAction (t := foldedAction C) (upperCycles C n) (upperCycles_stable C n)

private def upperSequence (C : InvolutiveChains) (n : ℕ) :
    TateSES (upperAction C n) (foldedAction C) (lowerAction C n) where
  incl := (upperCycles C n).subtype
  proj := (upperCycles C n).mkQ
  incl_act _ := rfl
  proj_act _ := rfl
  injective := Subtype.val_injective
  surjective := (upperCycles C n).mkQ_surjective
  exactAt z := (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.property⟩

private theorem lower_acyclic (C : InvolutiveChains) (n : ℕ)
    (hzero : Subsingleton (C.group 0))
    (hlo : ∀ i < n, Subsingleton (C.kerD i ⧸ C.bdInKer i)) :
    TateAcyclic (lowerAction C n) := by
  let S := upperSequence C n
  intro p q hq
  obtain ⟨x, rfl⟩ := S.surjective q
  have hx : tateD (foldedAction C) p x ∈ upperCycles C n :=
    (Submodule.Quotient.mk_eq_zero _).mp (by
      change S.proj (tateD (foldedAction C) p x) = 0
      rw [tateD_natural _ S.proj_act, hq])
  obtain ⟨y, _, hy⟩ := clearBelow C p x 0 n
    (fun i hi => by
      have he : i = 0 := by omega
      subst i
      exact hzero.elim _ _)
    (fun i hi => hx.1 i (by omega)) (fun i _ hi => hlo i (by omega))
  have hz : x - tateD (foldedAction C) (!p) y ∈ upperCycles C n := by
    refine ⟨fun i hi => hy i (by omega), cycle_from_zero C p _ n (hy n (by omega)) ?_⟩
    rw [tateD_sub_boundary]
    exact hx.1 n (by omega)
  have hqz : S.proj (x - tateD (foldedAction C) (!p) y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hz
  rw [map_sub, tateD_natural _ S.proj_act] at hqz
  exact ⟨S.proj y, (sub_eq_zero.mp hqz).symm⟩

private def evaluateCycle (C : InvolutiveChains) (n : ℕ) : upperCycles C n →ₗ[ℤ] C.kerD n where
  toFun x := ⟨x.val (n+1), x.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev classAt (C : InvolutiveChains) (n : ℕ) : upperCycles C n →ₗ[ℤ] PairSequence.H C n :=
  (C.bdInKer n).mkQ.comp (evaluateCycle C n)

private theorem classAt_act (C : InvolutiveChains) (n : ℕ) (x : upperCycles C n) :
    classAt C n ((upperAction C n).act x) =
      (parityTwist (positiveAt (n+1)) (C.homAct n)).act (classAt C n x) := by
  let w : C.kerD n := ⟨C.d (n+1) (x.val (n+2)), C.d_squared n _⟩
  have hw : (C.bdInKer n).mkQ w = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.val (n+2), rfl⟩
  have h : evaluateCycle C n ((upperAction C n).act x) =
      applySign (positiveAt (n+1)) ((C.kerAct n).act (evaluateCycle C n x)) + w := by
    apply Subtype.ext
    change (foldedAction C).act x.val (n+1) = _
    rw [folded_apply, parityTwist_apply]
    cases positiveAt (n+1) <;> rfl
  change (C.bdInKer n).mkQ (evaluateCycle C n ((upperAction C n).act x)) = _
  rw [h, map_add, map_applySign, hw, add_zero, parityTwist_apply]
  rfl

private theorem classAt_surjective (C : InvolutiveChains) (n : ℕ) :
    Function.Surjective (classAt C n) := by
  intro u
  obtain ⟨z, rfl⟩ := (C.bdInKer n).mkQ_surjective u
  have hz : Pi.single (n+1) z.val ∈ upperCycles C n := by
    refine ⟨fun i hi => Pi.single_eq_of_ne (by omega) _, ?_⟩
    rw [Pi.single_eq_same]
    exact z.property
  refine ⟨⟨_, hz⟩, congrArg (C.bdInKer n).mkQ (Subtype.ext ?_)⟩
  exact Pi.single_eq_same _ _

private abbrev kernelAction (C : InvolutiveChains) (n : ℕ) :
    InvolutionModule (LinearMap.ker (classAt C n)) :=
  restrictAction (t := upperAction C n) (LinearMap.ker (classAt C n)) (by
    intro x hx
    change classAt C n ((upperAction C n).act x) = 0
    rw [classAt_act, show classAt C n x = 0 from hx, map_zero])

private def classSequence (C : InvolutiveChains) (n : ℕ) :
    TateSES (kernelAction C n) (upperAction C n) (parityTwist (positiveAt (n+1)) (C.homAct n)) where
  incl := (LinearMap.ker (classAt C n)).subtype
  proj := classAt C n
  incl_act _ := rfl
  proj_act := classAt_act C n
  injective := Subtype.val_injective
  surjective := classAt_surjective C n
  exactAt x := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.property⟩

private theorem kernel_acyclic (C : InvolutiveChains) (n B : ℕ)
    (hhi : ∀ i, n < i → Subsingleton (PairSequence.H C i))
    (hB : ∀ i, B ≤ i → Subsingleton (C.group i)) :
    TateAcyclic (kernelAction C n) := by
  let f := (upperSequence C n).incl.comp (classSequence C n).incl
  have hf (v : LinearMap.ker (classAt C n)) :
      f ((kernelAction C n).act v) = (foldedAction C).act (f v) := rfl
  intro p x hx
  let v := f x
  have hDv : tateD (foldedAction C) p v = 0 := by
    change tateD (foldedAction C) p (f x) = 0
    rw [← tateD_natural (a := kernelAction C n) (b := foldedAction C) f hf, hx, map_zero]
  have hxLow : ∀ i < n+1, v i = 0 := x.val.property.1
  obtain ⟨w, hw⟩ : ∃ w, C.d (n+1) w = v (n+1) :=
    (Submodule.Quotient.mk_eq_zero _).mp (show classAt C n x.val = 0 from x.property)
  let y := correction C (!p) (n+1) w
  let u := v - tateD (foldedAction C) (!p) y
  have hu : ∀ i < n+2, u i = 0 := by
    intro i hi
    change v i - tateD (foldedAction C) (!p) y i = 0
    by_cases h : i < n+1
    · rw [hxLow i h, correction_below C (!p) (n+1) w h, sub_zero]
    · have he : i = n+1 := by omega
      subst i
      change v (n+1) - tateD (foldedAction C) (!p) (correction C (!p) (n+1) w) (n+1) = 0
      rw [correction_hit C (!p) (n+1) w, hw, sub_self]
  have hDu : tateD (foldedAction C) p u = 0 := (tateD_sub_boundary C p v y).trans hDv
  obtain ⟨r, hr, hres⟩ := clearBelow C p u (n+1) B hu
    (fun i _ => congrFun hDu i) (fun i hi _ => hhi i (by omega))
  have hres' : u - tateD (foldedAction C) (!p) r = 0 := by
    funext i
    by_cases hi : i < n+1+B+1
    · exact hres i hi
    · exact (hB i (by omega)).elim _ _
  have hy0 (i : ℕ) (hi : i ≤ n+1) : (y+r) i = 0 := by
    change correction C (!p) (n+1) w i + r i = 0
    rw [correction_through C (!p) (n+1) w hi, hr i (by omega), zero_add]
  let z : upperCycles C n := ⟨y+r,
    fun i hi => hy0 i (by omega), by rw [hy0 (n+1) le_rfl, map_zero]⟩
  have hz : evaluateCycle C n z = 0 := Subtype.ext (hy0 _ le_rfl)
  let s : LinearMap.ker (classAt C n) := ⟨z, by
    change (C.bdInKer n).mkQ (evaluateCycle C n z) = 0
    rw [hz, map_zero]⟩
  refine ⟨s, ?_⟩
  apply (upperSequence C n).injective.comp (classSequence C n).injective
  change f (tateD (kernelAction C n) (!p) s) = v
  rw [tateD_natural (a := kernelAction C n) (b := foldedAction C) f hf]
  change tateD (foldedAction C) (!p) (y+r) = v
  rw [map_add, ← sub_eq_zero.mp hres']
  dsimp only [u]
  abel

private theorem folded_homology_card (C : InvolutiveChains) (n B : ℕ)
    (hzero : Subsingleton (C.group 0))
    (hh : ∀ i, i ≠ n → Subsingleton (PairSequence.H C i))
    (hB : ∀ i, B ≤ i → Subsingleton (C.group i)) (p : Bool) :
    Nat.card (Tate (foldedAction C) p) =
      Nat.card (Tate (C.homAct n) (if positiveAt (n+1) then p else !p)) := by
  obtain ⟨e⟩ := tate_inclusion (upperSequence C n)
    (lower_acyclic C n (by exact hzero) (fun i hi => hh i (by omega))) p
  obtain ⟨f⟩ := tate_projection (classSequence C n)
    (kernel_acyclic C n B (fun i hi => hh i (by omega)) hB) p
  exact (Nat.card_congr (e.symm.trans f)).trans (twist_tate_card _ _ _)

private theorem folded_acyclic_of_terms (C : InvolutiveChains) (B : ℕ)
    (ht : ∀ i, TateAcyclic (C.act i))
    (hB : ∀ i, B ≤ i → Subsingleton (C.group i)) :
    TateAcyclic (foldedAction C) := by
  intro p x hx
  have eliminate (n : ℕ) (z : ChainProduct C) (hz : tateD (foldedAction C) p z = 0)
      (hzero : ∀ i, n ≤ i → z i = 0) : ∃ y, tateD (foldedAction C) (!p) y = z := by
    induction n generalizing z with
    | zero =>
      exact ⟨0, by rw [map_zero]; exact funext fun i => (hzero i (Nat.zero_le i)).symm⟩
    | succ n ih =>
      have hc : tateD (parityTwist (positiveAt n) (C.act n)) p (z n) = 0 := by
        have he := congrFun hz n
        rw [folded_tateD, hzero (n+1) le_rfl, map_zero] at he
        cases p <;> simpa [applySign] using he
      obtain ⟨w, hw⟩ := twist_acyclic (positiveAt n) (C.act n) (ht n) p _ hc
      let y : ChainProduct C := Pi.single n w
      have hy : tateD (foldedAction C) (!p) y n = z n := by
        rw [folded_tateD, show y n = w from Pi.single_eq_same _ _,
          show y (n+1) = 0 from Pi.single_eq_of_ne (by omega) _, map_zero]
        cases p <;> simpa [applySign] using hw
      have hy' (i : ℕ) (hi : n < i) : tateD (foldedAction C) (!p) y i = 0 := by
        rw [folded_tateD, show y i = 0 from Pi.single_eq_of_ne (by omega) _,
          show y (i+1) = 0 from Pi.single_eq_of_ne (by omega) _,
          map_zero, map_zero]
        cases p <;> simp [applySign]
      obtain ⟨u, hu⟩ := ih (z - tateD (foldedAction C) (!p) y)
        ((tateD_sub_boundary C p z y).trans hz) (by
          intro i hi
          change z i - tateD (foldedAction C) (!p) y i = 0
          rcases eq_or_lt_of_le hi with rfl | hlt
          · rw [hy, sub_self]
          · rw [hzero i (by omega), hy' i hlt, sub_zero])
      exact ⟨u+y, by rw [map_add, hu]; abel⟩
  exact eliminate B x hx (fun i hi => (hB i hi).elim _ _)

private def foldSequence {A T Q : InvolutiveChains} (S : PairSequence.Split A T Q) :
    TateSES (foldedAction A) (foldedAction T) (foldedAction Q) where
  incl := LinearMap.piMap (fun i => (S.row i).incl)
  proj := LinearMap.piMap (fun i => (S.row i).proj)
  incl_act x := by
    funext i
    change (S.row i).incl ((foldedAction A).act x i) =
      (foldedAction T).act (fun j => (S.row j).incl (x j)) i
    rw [folded_apply, folded_apply, map_add, parityTwist_apply, parityTwist_apply,
      map_applySign, (S.row i).incl_act, S.incl_comm]
  proj_act x := by
    funext i
    change (S.row i).proj ((foldedAction T).act x i) =
      (foldedAction Q).act (fun j => (S.row j).proj (x j)) i
    rw [folded_apply, folded_apply, map_add, parityTwist_apply, parityTwist_apply,
      map_applySign, (S.row i).proj_act, S.proj_comm]
  injective := fun x y h => funext fun i => (S.row i).injective (congrFun h i)
  surjective := fun x => ⟨fun i => S.lift i (x i), funext fun i => S.proj_lift i (x i)⟩
  exactAt x := by
    constructor
    · intro h
      have hall (i : ℕ) : ∃ y, (S.row i).incl y = x i :=
        ((S.row i).exactAt _).mp (congrFun h i)
      choose y hy using hall
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun i => ((S.row i).exactAt _).mpr ⟨y i, rfl⟩

private theorem fixedPresentation {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (g : SimplicialInvolution X) (hX : IsComplex X)
    (hni : ∀ s ∈ X, s.map g.perm.toEmbedding = s → ∀ x ∈ s, g.perm x = x) :
    PresentsFixedComplex g (P4P51NI.fixedSub g) := by
  classical
  have hmem (s : Finset V) :
      s ∈ P4P51NI.fixedSub g ↔ s ∈ X ∧ ∀ x ∈ s, g.perm x = x := Finset.mem_filter
  have hs (s : Finset V) (hf : ∀ x ∈ s, g.perm x = x) :
      s.map g.perm.toEmbedding = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      change g.perm v ∈ s
      rwa [hf v hv]
    · intro hx
      exact Finset.mem_map.mpr ⟨x, hx, hf x hx⟩
  constructor
  · refine ⟨(hmem _).mpr ⟨hX.1, by simp⟩, ?_⟩
    intro s hs t ht
    obtain ⟨hXs, hfix⟩ := (hmem _).mp hs
    exact (hmem _).mpr ⟨hX.2 s hXs t ht, fun x hx => hfix x (ht hx)⟩
  · refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }⟩
    · rintro ⟨s, hsK, hne⟩
      obtain ⟨hXs, hp⟩ := (hmem s).mp hsK
      exact ⟨s, hXs, hne, hs s hp⟩
    · rintro ⟨s, hXs, hne, hstable⟩
      exact ⟨s, (hmem s).mpr ⟨hXs, hni s hXs hstable⟩, hne⟩
    · exact fun _ => Subtype.ext rfl
    · exact fun _ => Subtype.ext rfl
    · exact Iff.rfl

private theorem empty_chain_group {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    {i : ℤ} (h : ∀ _f : faces K i, False) : Subsingleton (Chains K i) :=
  ⟨fun _ _ => funext fun f => (h f).elim⟩

private theorem below_augmentation {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (i : ℤ) (hi : i < -1) : Subsingleton (homology K i) := by
  have h : Subsingleton (Chains K i) := empty_chain_group fun f => by
    have hf := (Finset.mem_filter.mp f.property).2
    omega
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := (boundariesInCycles K i).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (boundariesInCycles K i).mkQ_surjective y
  exact congrArg (boundariesInCycles K i).mkQ (Subtype.ext (h.elim u.val v.val))

private theorem compareTate {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (g : SimplicialInvolution X) (hX : IsComplex X) (a z : ℤ)
    (ha : -1 ≤ a) (hz : -1 ≤ z)
    (hK : PresentsFixedComplex g (P4P51NI.fixedSub g))
    (hHX : ∀ i, i ≠ a → Subsingleton (homology X i))
    (hHK : ∀ i, i ≠ z → Subsingleton (homology (P4P51NI.fixedSub g) i)) (p : Bool) :
    Nat.card (Tate (homologyAction g a) p) =
      Nat.card (Tate (trivialAction (homology (P4P51NI.fixedSub g) z))
        (if Even (a-z) then p else !p)) := by
  classical
  let : LinearOrder (Finset V) := LinearOrder.lift' (fun s => embeddingToCardinal s)
    embeddingToCardinal.injective
  let A := SubdivisionPair.absolute (SubdivisionPair.identityAction (fixedSubdivision g))
    (fixedSubdivision_isComplex g)
  let T := SubdivisionPair.absolute (subdivisionAction g) (subdivision_isComplex X)
  let Q := relativeChains g
  let B := X.sup Finset.card + 2
  let m := (a+1).toNat
  let d := (z+1).toNat
  have hma : (m : ℤ) - 1 = a := by dsimp [m]; omega
  have hdz : (d : ℤ) - 1 = z := by dsimp [d]; omega
  have alignT (i : ℕ) :
      EquivariantlyIsomorphic (T.homAct i) (homologyAction g ((i:ℤ)-1)) := by
    obtain ⟨e, he⟩ := SubdivisionPair.absolute_homology (subdivisionAction g)
      (subdivision_isComplex X) i _ rfl
    obtain ⟨f, hf⟩ := Carrier.subdivision_equivariant g hX ((i:ℤ)-1)
    refine ⟨e.trans f.symm, fun x => f.injective ?_⟩
    change f (f.symm (e ((T.homAct i).act x))) =
      f ((homologyAction g ((i:ℤ)-1)).act (f.symm (e x)))
    rw [f.apply_symm_apply, hf, f.apply_symm_apply, he]
  have alignA (i : ℕ) : EquivariantlyIsomorphic (A.homAct i)
      (trivialAction (homology (P4P51NI.fixedSub g) ((i:ℤ)-1))) := by
    obtain ⟨e, he⟩ := SubdivisionPair.absolute_homology
      (SubdivisionPair.identityAction (fixedSubdivision g)) (fixedSubdivision_isComplex g) i _ rfl
    obtain ⟨f⟩ := Carrier.fixed_subdivision_homology g hK ((i:ℤ)-1)
    refine ⟨e.trans f.symm, fun x => ?_⟩
    change f.symm (e ((A.homAct i).act x)) = f.symm (e x)
    rw [he, SubdivisionPair.identity_hom]
  have Tbottom : Subsingleton (T.group 0) := empty_chain_group fun s => by
    have hs := (Finset.mem_filter.mp s.property).2
    omega
  have Abottom : Subsingleton (A.group 0) := empty_chain_group fun s => by
    have hs := (Finset.mem_filter.mp s.property).2
    omega
  have Tbound (i : ℕ) (hi : B ≤ i) : Subsingleton (T.group i) := by
    apply empty_chain_group
    intro s
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp s.property
    have hh := subdivision_card_bound hs
    dsimp [B] at hi
    omega
  have Abound (i : ℕ) (hi : B ≤ i) : Subsingleton (A.group i) := by
    apply empty_chain_group
    intro s
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp s.property
    have hh := subdivision_card_bound ((mem_fixedSubdivision g s.val).mp hs).1
    dsimp [B] at hi
    omega
  have Qbound (i : ℕ) (hi : B ≤ i) : Subsingleton (Q.group i) := by
    change Subsingleton (movingChains (subdivisionAction g) ((i:ℤ)-2))
    exact ⟨fun u v => Subtype.ext ((Tbound i hi).elim u.val v.val)⟩
  have hhT (i : ℕ) (hi : i ≠ m) : Subsingleton (PairSequence.H T i) := by
    obtain ⟨e, _⟩ := alignT i
    let : Subsingleton (homology X ((i:ℤ)-1)) := hHX ((i:ℤ)-1) (by omega)
    exact e.injective.subsingleton
  have hhA (i : ℕ) (hi : i ≠ d) : Subsingleton (PairSequence.H A i) := by
    obtain ⟨e, _⟩ := alignA i
    let : Subsingleton (homology (P4P51NI.fixedSub g) ((i:ℤ)-1)) := hHK ((i:ℤ)-1) (by omega)
    exact e.injective.subsingleton
  let r := if positiveAt (m+1) then p else !p
  have hr : (if positiveAt (m+1) then r else !r) = p := by
    by_cases h : Even (m+1) <;> simp [r, positiveAt, h]
  have hm' : ((m+1 : ℕ) : ℤ) = a+2 := by push_cast; omega
  have hd' : ((d+1 : ℕ) : ℤ) = z+2 := by push_cast; omega
  have hp : Even (a-z) ↔ (Even (m+1) ↔ Even (d+1)) := by
    have hme : Even (m+1) ↔ Even (a+2) := by rw [← Int.even_natCast, hm']
    have hde : Even (d+1) ↔ Even (z+2) := by rw [← Int.even_natCast, hd']
    rw [hme, hde]
    simp only [even_iff_two_dvd]
    omega
  have hs : (if positiveAt (d+1) then r else !r) = (if Even (a-z) then p else !p) := by
    by_cases hm : Even (m+1) <;> by_cases hd : Even (d+1) <;>
      simp [r, positiveAt, hm, hd, hp]
  have hT := folded_homology_card T m B Tbottom hhT Tbound r
  have hA := folded_homology_card A d B Abottom hhA Abound r
  rw [hr] at hT
  rw [hs] at hA
  have hQ : TateAcyclic (foldedAction Q) :=
    folded_acyclic_of_terms Q B (fun i => moving_acyclic (subdivisionAction g) ((i:ℤ)-2)) Qbound
  obtain ⟨e⟩ := tate_inclusion (foldSequence (SubdivisionPair.sequence g)) hQ r
  obtain ⟨f⟩ := tate_congr (alignT m) p
  obtain ⟨k⟩ := tate_congr (alignA d) (if Even (a-z) then p else !p)
  have h := (Nat.card_congr f).symm.trans
    (hT.symm.trans ((Nat.card_congr e).symm.trans (hA.trans (Nat.card_congr k))))
  exact (congrArg (fun i : ℤ => Nat.card (Tate (homologyAction g i) p)) hma).symm.trans
    (h.trans (congrArg (fun i : ℤ => Nat.card
      (Tate (trivialAction (homology (P4P51NI.fixedSub g) i))
        (if Even (a-z) then p else !p))) hdz))

private theorem tateCard_of_fixed {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (g : SimplicialInvolution X) (hX : IsComplex X) (a z : ℤ) (N : ℕ)
    (hni : ∀ s ∈ X, s.map g.perm.toEmbedding = s → ∀ x ∈ s, g.perm x = x)
    (hHX : ∀ i, i ≠ a → Subsingleton (homology X i))
    (hHK : ∀ i, i ≠ z → Subsingleton (homology (P4P51NI.fixedSub g) i))
    (hN : Nonempty (homology (P4P51NI.fixedSub g) z ≃ₗ[ℤ] (Fin N → ℤ))) (p : Bool) :
    Nat.card (Tate (homologyAction g a) p) = 2 ^ (if p = decide (Even (a-z)) then N else 0) := by
  classical
  let K := P4P51NI.fixedSub g
  let a' := max a (-1)
  let z' := max z (-1)
  have hX' (i : ℤ) (hi : i ≠ a') : Subsingleton (homology X i) := by
    by_cases h : i < -1
    · exact below_augmentation X i h
    · apply hHX i
      dsimp [a'] at hi
      omega
  have hK' (i : ℤ) (hi : i ≠ z') : Subsingleton (homology K i) := by
    by_cases h : i < -1
    · exact below_augmentation K i h
    · apply hHK i
      dsimp [z'] at hi
      omega
  have zero_rank (h : (2 : ℕ)^N = 1) : N = 0 :=
    Nat.pow_right_injective (a := 2) (by decide) (h.trans (by simp))
  have zero_fixed (hz : z < -1) : N = 0 := by
    have h := tate_acyclic_iff_card.mp
      (acyclic_of_subsingleton (trivialAction (homology K z)) (below_augmentation K z hz)) true
    exact zero_rank ((trivial_tate_card hN true).symm.trans h)
  have fixed_card (q : Bool) : Nat.card (Tate (trivialAction (homology K z')) q) =
      2 ^ (if q then N else 0) := by
    by_cases hz : -1 ≤ z
    · have he : z' = z := max_eq_left hz
      rw [he]
      exact trivial_tate_card hN q
    · have hsub := hHK z' (by dsimp [z']; omega)
      rw [zero_fixed (by omega)]
      simpa using (tate_acyclic_iff_card.mp (acyclic_of_subsingleton (trivialAction _) hsub) q)
  have compare (q : Bool) := (compareTate g hX a' z' (le_max_right _ _) (le_max_right _ _)
    (fixedPresentation g hX hni) hX' hK' q).trans
      (fixed_card (if Even (a'-z') then q else !q))
  by_cases ha : -1 ≤ a
  · have hae : a' = a := max_eq_left ha
    by_cases hz : -1 ≤ z
    · have hze : z' = z := max_eq_left hz
      have h := compare p
      rw [hae, hze] at h
      refine h.trans ?_
      cases p <;> by_cases hEven : Even (a-z) <;> simp [hEven]
    · have hn := zero_fixed (by omega)
      have h := compare p
      rw [hae, hn] at h
      rw [hn]
      simpa using h
  · have hsub := hHX a' (by dsimp [a']; omega)
    let b := decide (Even (a'-z'))
    have hc := compare b
    have hbool : (if Even (a'-z') then b else !b) = true := by
      by_cases h : Even (a'-z') <;> simp [b, h]
    rw [hbool] at hc
    have hcard := tate_acyclic_iff_card.mp
      (acyclic_of_subsingleton (homologyAction g a') hsub) b
    have hn := zero_rank (hc.symm.trans hcard)
    simpa [hn] using (tate_acyclic_iff_card.mp
      (acyclic_of_subsingleton (homologyAction g a) (below_augmentation X a (by omega))) p)

end

end HXP4P51NIAux

theorem P4P51NI.unitProof_P4P51NI : P4P51NI.UNIT_P4P51NI := by
  intro V _ X g a z N hX hni hA hFree hFinite hZ hN
  classical
  let : Module.Free ℤ (F1.homology X a) := hFree
  let : Module.Finite ℤ (F1.homology X a) := hFinite
  obtain ⟨_, _, _, h⟩ := HXLATFUAux.integralInvolutionClassification _ (LLLATL.homologyAction g a)
  exact HXLATFUAux.Lattice.decompose_of_tate h
    (HXP4P51NIAux.tateCard_of_fixed g hX a z N hni hA hZ hN)
