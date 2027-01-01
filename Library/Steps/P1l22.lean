/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t51brs
public import Library.Base013.Para
public import Library.Steps.P1l22j

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L22

open F16 P1OF

def resCol16 {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (K : Set B) : Bicolouring (F13.Para.paraSystem cs K) where
  colour k := χ.colour k.1
  comm k l hkl := Subtype.ext (by
    simpa only [Subgroup.coe_mul, F13.Para.paraSystem_simple] using (χ.comm k.1 l.1 hkl).eq)

/-- A label of the parabolic system on the nodes `K`, carried to a label of `W`: its root extended by `0` off `K`, the same colour. -/
noncomputable def linkEmb {B : Type} (K : Set B) (a : (K →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  (Finsupp.mapDomain Subtype.val a.1, a.2)

open Classical in
/-- **Lemma 2.2**, second sentence: the link of `-α_i` in `Δ^(m)` is the generalized cluster complex of `W_{I∖{i}}`. -/
def LINK22 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ (i : B) (f : Finset ((B →₀ ℝ) × ℕ)),
      (-simpleRoot i, 1) ∉ f →
      (insert (-simpleRoot i, 1) f ∈ gammaP χ m ↔
        ∃ g ∈ gammaP (resCol16 χ {k | k ≠ i}) m, f = g.image (linkEmb {k | k ≠ i}))

/-- the link clause of Lemma 2.2. -/
def UNIT_P1L22 : Prop := LINK22

end P1L22

namespace HXP1L22Aux

open F16 P1OF

open Classical in
theorem insert_neg_of_supported_face {B W : Type} [Fintype B] [DecidableEq B]
    {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hir : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (i : B)
    (f : Finset ((B →₀ ℝ) × ℕ)) (hout : (-simpleRoot i, 1) ∉ f)
    (hsupp : ∀ a ∈ f, a.1 i = 0) (hf : f ∈ gammaP χ m) :
    insert (-simpleRoot i, 1) f ∈ gammaP χ m := by
  obtain ⟨hlabels, hpairs⟩ := (HXP1T51BAux.face_iff χ).mp hf
  have hlink : f ∈ P1L22J.linkNeg χ m i :=
    ((P1L22J.unitProof_P1L22J.1 B W M cs hir χ m hm i).2 f).mpr
      ⟨fun a ha => ⟨hlabels ha, hsupp a ha, fun e => hout (e ▸ ha)⟩,
       fun a ha b hb hne _ => hpairs a ha b hb hne⟩
  exact (Finset.mem_filter.mp hlink).2.2

end HXP1L22Aux

open F16 FUSS P1OF P1L22 in
theorem P1L22.unitProof_P1L22 : P1L22.UNIT_P1L22 := by
  intro B W _ _ M _ _ cs hir χ m hm i f hout
  classical
  let K : Set B := {k | k ≠ i}
  let s := F13.Para.paraSystem cs K
  let ψ : Bicolouring s := resCol16 χ K
  let emb := linkEmb K
  let n : (B →₀ ℝ) × ℕ := (-simpleRoot i, 1)
  change n ∉ f at hout
  change insert n f ∈ gammaP χ m ↔ ∃ g ∈ gammaP ψ m, f = g.image emb
  have hrange (j : B) : j ≠ i ↔ ∃ k : K, (k : B) = j := by
    constructor
    · intro hj
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.property
  have hmat (k l : K) : F13.restrictMatrix M K k l = M k.val l.val := rfl
  obtain ⟨vertex, pair⟩ := P1L43A.unitProof_P1L43A B W M cs hir χ m hm i
    K (F13.parabolic cs K) (F13.restrictMatrix M K) s ψ Subtype.val
    Subtype.val_injective hrange hmat (fun _ => rfl)
  have hinj : Function.Injective emb :=
    HXP1L43AAux.lift_injective (e := (Subtype.val : K → B)) Subtype.val_injective
  constructor
  · intro hf
    obtain ⟨hlabels, hpairs⟩ := (HXP1T51BAux.face_iff χ).mp hf
    let g := (labelsM s m).filter fun a => emb a ∈ f
    have memg (a : (K →₀ ℝ) × ℕ) : a ∈ g ↔ a ∈ labelsM s m ∧ emb a ∈ f :=
      Finset.mem_filter
    refine ⟨g, (HXP1T51BAux.face_iff ψ).mpr ⟨fun a ha => ((memg a).mp ha).1, ?_⟩, ?_⟩
    · intro a ha b hb hne
      obtain ⟨ha', hfa⟩ := (memg a).mp ha
      obtain ⟨hb', hfb⟩ := (memg b).mp hb
      exact (pair a ha' b hb' hne).mp
        (hpairs (emb a) (Finset.mem_insert_of_mem hfa) (emb b)
          (Finset.mem_insert_of_mem hfb) (hinj.ne hne))
    · apply Finset.ext
      intro x
      constructor
      · intro hx
        have hxf : x ∈ insert n f := Finset.mem_insert_of_mem hx
        have hne : x ≠ n := fun e => hout (e ▸ hx)
        obtain ⟨a, ha, he⟩ := (vertex x (hlabels hxf) hne).mp
          (hpairs n (Finset.mem_insert_self _ _) x hxf hne.symm)
        have he' : x = emb a := he
        exact Finset.mem_image.mpr ⟨a, (memg a).mpr ⟨ha, he' ▸ hx⟩, he'.symm⟩
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact ((memg a).mp ha).2
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hlabels, hpairs⟩ := (HXP1T51BAux.face_iff ψ).mp hg
    apply HXP1L22Aux.insert_neg_of_supported_face cs hir χ m hm i _ hout
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      change (Finsupp.mapDomain (Subtype.val : K → B) a.1) i = 0
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      exact k.property hk
    · apply (HXP1T51BAux.face_iff χ).mpr
      constructor
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have hroot := ((HXP1L43AAux.label_iff s m a).mp (hlabels ha)).1
        exact (HXP1L43AAux.lift_label_iff cs s Subtype.val Subtype.val_injective
          hmat m a hroot).mpr (hlabels ha)
      · intro x hx y hy hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        have hab : a ≠ b := fun e => hne (congrArg emb e)
        exact (pair a (hlabels ha) b (hlabels hb) hab).mpr (hpairs a ha b hb hab)
