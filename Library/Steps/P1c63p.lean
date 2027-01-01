/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t51brs
public import Library.Steps.Jshr
public import Library.Steps.P1c75ars
public import Library.Steps.P1c75f
public import Library.Steps.P1c75b
public import Library.Base013.Para
public import Library.Base061.RankApi
public import Library.Steps.P1l42

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C63P

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- Corollary 6.3 (1) and (2) of the earlier paper on shellings for the positive complex, every finite Coxeter system. -/
def C63POS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (P1C75A.IsDCM (P1T51B.cpfPos cs χ m) ∧
        ∀ σ ∈ P1T51B.cpfPos cs χ m, P1C75A.IsDCM (link (P1T51B.cpfPos cs χ m) σ)) ∧
      (∀ (K : Type) [Field K], P1C75F.IsDCMK K (P1T51B.cpfPos cs χ m) ∧
        ∀ σ ∈ P1T51B.cpfPos cs χ m, P1C75F.IsDCMK K (link (P1T51B.cpfPos cs χ m) σ)) ∧
      ∀ σ ∈ P1T51B.cpfPos cs χ m, σ.Nonempty →
        ∀ c : Chains (P1T51B.cpfPos cs χ m) ((Fintype.card B : ℤ) - 1),
          (∀ t : faces (P1T51B.cpfPos cs χ m) ((Fintype.card B : ℤ) - 1 - 1),
              (t : Finset (FussVtx B)) ∉ LFR2A1.costar (P1T51B.cpfPos cs χ m) σ →
                bd (P1T51B.cpfPos cs χ m) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) c t = 0) →
          ∃ z : Chains (P1T51B.cpfPos cs χ m) ((Fintype.card B : ℤ) - 1),
            bd (P1T51B.cpfPos cs χ m) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) z = 0 ∧
            ∃ (d : Chains (P1T51B.cpfPos cs χ m) (Fintype.card B : ℤ))
              (e : Chains (P1T51B.cpfPos cs χ m) ((Fintype.card B : ℤ) - 1)),
              (∀ s : faces (P1T51B.cpfPos cs χ m) ((Fintype.card B : ℤ) - 1),
                (s : Finset (FussVtx B)) ∉ LFR2A1.costar (P1T51B.cpfPos cs χ m) σ → e s = 0) ∧
              c = z + bd (P1T51B.cpfPos cs χ m) (Fintype.card B : ℤ) ((Fintype.card B : ℤ) - 1) d + e

/-- Corollary 6.3 (1), (2) of the earlier paper on shellings for the positive complex. -/
def UNIT_P1C63P : Prop := C63POS

end P1C63P

namespace HXP1C63PAux

open F1 F16 FUSS P1OF P1T51B
open LFR2A1 (IvData costar)

attribute [local instance] FUSS.FussVtx.linearOrder

section Parking

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)
local notation "Λ" => (B →₀ ℝ) × ℕ

omit [DecidableEq B] in
theorem positiveComplex (m : ℕ) : IsComplex (cpfPos cs χ m) := by
  classical
  constructor
  · apply (HXP1T51BAux.mem_cpfPos_iff χ).2
    refine ⟨∅, 1, (HXP1T51BAux.face_iff χ).2 ⟨Finset.empty_subset _, ?_⟩, ?_, ?_⟩
    · simp
    · simp
    · simp [pf]
  · intro S hS U hUS
    obtain ⟨f, z, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hS
    obtain ⟨g, hg, rfl⟩ := P1FCP.sub_pf χ f z U hUS
    exact (HXP1T51BAux.mem_cpfPos_iff χ).2
      ⟨g, z, P1FCP.gammaP_sub χ m hf hg, fun a ha => hp a (hg ha), rfl⟩

/-- Order the positive facets by the positions of their half-step images in a full listing. -/
theorem positiveOrderOfFull {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    {L : ℕ} {G : ℕ → Finset Λ} {z : ℕ → W}
    (hFull : IsPaperList cs (swapC χ) m ρ L G z) :
    ∃ N C w, IsPosList cs χ m ρ N C w := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let A := ((gammaP χ m).filter fun C => C.card = Fintype.card B ∧
    ∀ a ∈ C, a.1 ∈ positiveRoots cs) ×ˢ (Finset.univ : Finset W)
  have memA (q : Finset Λ × W) :
      q ∈ A ↔ IsCl χ m q.1 ∧ ∀ a ∈ q.1, a.1 ∈ positiveRoots cs := by
    simp only [A, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, IsCl, and_assoc]
  have position (q : Finset Λ × W) (hq : q ∈ A) :
      ∃ i, i < L ∧ G i = q.1.image (H χ m) ∧ z i = q.2 * χ.prod false := by
    have hc := ((memA q).1 hq).1
    exact hFull.2.1 _ _ ((HXP1T51BAux.halfStep_cluster_iff χ hm
      (HXP1T51BAux.P1MIN3.cl_sub_labels hc)).2 hc)
  let index (q : Finset Λ × W) := if hq : q ∈ A then (position q hq).choose else 0
  have atIndex (q : Finset Λ × W) (hq : q ∈ A) :
      index q < L ∧ G (index q) = q.1.image (H χ m) ∧ z (index q) = q.2 * χ.prod false := by
    simpa only [index, dite_eq_left hq] using (position q hq).choose_spec
  have inj : Set.InjOn index ↑A := by
    intro q hq t ht h
    obtain ⟨_, hG, hz⟩ := atIndex q hq
    rw [h] at hG hz
    obtain ⟨_, hG', hz'⟩ := atIndex t ht
    apply Prod.ext
    · exact (Finset.image_eq_image_iff_of_injOn (HXP1T51BAux.halfStep_injOn χ hm)
        (HXP1T51BAux.P1MIN3.cl_sub_labels ((memA _).1 hq).1)
        (HXP1T51BAux.P1MIN3.cl_sub_labels ((memA _).1 ht).1)).1 (hG.symm.trans hG')
    · exact mul_right_cancel (hz.symm.trans hz')
  obtain ⟨N, q, hmem, cover, uniq, inc⟩ := HXP1C75AAux.enumerateByKey A (∅, 1) index inj
  refine ⟨N, fun i => (q i).1, fun i => (q i).2, fun i hi => (memA _).1 (hmem i hi), ?_, ?_, ?_⟩
  · intro C w hC hp
    obtain ⟨i, hi, he⟩ := cover (C, w) ((memA _).2 ⟨hC, hp⟩)
    exact ⟨i, hi, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro i hi j hj hC hw
    exact uniq i hi j hj (Prod.ext hC hw)
  · intro i j hij hj
    obtain ⟨_, hGi, hzi⟩ := atIndex _ (hmem i (hij.trans hj))
    obtain ⟨hjL, hGj, hzj⟩ := atIndex _ (hmem j hj)
    have ho := hFull.2.2.2 _ _ (inc i j hij hj) hjL
    rw [hGi, hGj, hzi, hzj] at ho
    refine ⟨ho.1, fun h => ?_⟩
    convert ho.2 (congrArg (fun u => u * χ.prod false) h) using 2

omit [DecidableEq B] in
/-- Translating a positive face preserves positivity of every label. -/
theorem positiveTranslate (m : ℕ) (k : W) (S : Finset (FussVtx B)) :
    S ∈ cpfPos cs χ m ↔ S.image (P1FCP.tk cs k) ∈ cpfPos cs χ m := by
  classical
  rw [HXP1T51BAux.mem_cpfPos_iff χ, HXP1T51BAux.mem_cpfPos_iff χ]
  constructor
  · rintro ⟨f, z, hf, hp, rfl⟩
    exact ⟨f, k * z, hf, hp, P1FCP.pf_mul cs χ f k z⟩
  · rintro ⟨f, z, hf, hp, he⟩
    refine ⟨f, k⁻¹ * z, hf, hp, Finset.image_injective (P1FCP.tk_inj cs k) ?_⟩
    rwa [← P1FCP.pf_mul, mul_inv_cancel_left]

/-- Prescribe a positive face by applying the closed-chamber wall criterion after the half-step. -/
theorem irreduciblePrescription (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (FussVtx B)} (hS : S ∈ cpfPos cs χ m) :
    ∃ N F R, IvData (cpfPos cs χ m) (Fintype.card B) N F R ∧
      ∀ i < N, S ⊆ F i → S ⊆ R i := by
  classical
  obtain ⟨ρ, hρ⟩ := HXP1C75AAux.labelOrderExists cs (swapC χ) m
  obtain ⟨L, G, z, hFull⟩ := HXP1C75AAux.paperListExists cs (swapC χ) m ρ hρ
  obtain ⟨N, C, w, hL⟩ := positiveOrderOfFull χ hm hFull
  obtain ⟨fac, cover⟩ := P1T51B.unitProof_P1T51B B W M cs hirr χ m hm ρ hρ N C w hL
  let R (i : ℕ) := if hi : i < N then ((fac i hi).2).choose else ∅
  have shell : IvData (cpfPos cs χ m) (Fintype.card B) N (fun i => pf χ (C i) (w i)) R := by
    refine ⟨fun i hi => ⟨(fac i hi).1, ?_⟩, cover⟩
    simpa only [R, dite_eq_left hi] using ((fac i hi).2).choose_spec
  obtain ⟨f, u, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hS
  let τ := pf (swapC χ) (f.image (H χ m)) (u * χ.prod false)
  let v := P1FCP.vSig (fun _ => 1) τ
  obtain ⟨k, hk⟩ := F24.Glue.exists_mem_closedChamber cs v
  have hsign := HXP1C75AAux.positiveWall cs hirr (swapC χ) m hm ρ hρ
  have translated := P1FCP.ivData_map (P1FCP.tk cs k⁻¹) (P1FCP.tk_inj cs k⁻¹)
    (cpfPos cs χ m) (positiveTranslate χ m k⁻¹) (by
      intro U hU
      obtain ⟨g, y, hg, _, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hU
      exact ⟨pf χ g (k * y), by rw [← P1FCP.pf_mul, inv_mul_cancel_left]⟩)
    (Fintype.card B) N _ R shell
  refine ⟨N, _, _, translated, ?_⟩
  intro i hi hsub
  obtain ⟨hC, _⟩ := hL.1 i hi
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hfL := ((HXP1T51BAux.face_iff χ).1 hf).1
  obtain ⟨g, hg, he⟩ := P1FCP.sub_pf χ (C i) (w i) (R i) (shell.1 i hi).2.1
  have fresh := (((shell.1 i hi).2.2 (R i) (shell.1 i hi).2.1).2 (Finset.Subset.refl _)).2
  rw [← he] at fresh
  have hc' := (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hT := (HXP1T51BAux.restriction_criterion (swapC χ) hirr hm hρ hc'
    (Finset.image_subset_image hg) (w i * χ.prod false)).1
    ((HXP1T51BAux.positive_new_iff χ hirr hm hρ hL hi hg).1 fresh)
  change pf χ f u ⊆ (pf χ (C i) (w i)).image _ at hsub
  rw [← P1FCP.pf_mul] at hsub
  have hτ := (HXP1T51BAux.transported_subset χ hm hfL hCL hp u (k⁻¹ * w i)).1 hsub
  have hch : ∀ j, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot j)
      (CoxeterSystem.geometricRepresentation cs k v) := (F24.Glue.mem_closedChamber_iff M _).1 hk
  have hc := P1FCP.core cs hirr (swapC χ) m hm ρ (fun _ => 1) P1MIN2.l44_proved hsign
    τ k⁻¹ (by rw [inv_inv]; exact hch)
    _ hc' ((k⁻¹ * w i) * χ.prod false) hτ
  simp only [inv_inv, mul_assoc, mul_inv_cancel_left] at hc
  change pf χ f u ⊆ (R i).image _
  rw [← he, ← P1FCP.pf_mul]
  apply (HXP1T51BAux.transported_subset χ hm hfL (hg.trans hCL) hp u _).2
  rw [mul_assoc]
  exact hc.trans ((P1FCP.pf_sub_iff (swapC χ) _ _ _).2 hT)

end Parking

private abbrev PrescribesFaces {V : Type} [LinearOrder V] (K : Finset (Finset V)) (n : ℕ) : Prop :=
  ∀ s ∈ K, ∃ N F R, IvData K n N F R ∧ ∀ i < N, s ⊆ F i → s ⊆ R i

private theorem prescribeAlong {V A : Type} [LinearOrder V] [LinearOrder A]
    {K : Finset (Finset V)} {n : ℕ} (φ : V → A) (U : Finset V)
    (within : ∀ s ∈ K, s ⊆ U) (inj : Set.InjOn φ ↑U) (pres : PrescribesFaces K n) :
    PrescribesFaces (K.image (Finset.image φ)) n := by
  classical
  intro q hq
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨N, F, R, sh, hp⟩ := pres s hs
  have sub {a b : Finset V} (ha : a ⊆ U) (hb : b ⊆ U) : a.image φ ⊆ b.image φ ↔ a ⊆ b :=
    Finset.image_subset_image_iff_of_injOn inj ha hb
  have facet (i) (hi : i < N) : F i ⊆ U := within _ ((sh.1 i hi).2.2 _ Finset.Subset.rfl |>.2 (sh.1 i hi).2.1).1
  have mem {t : Finset V} (ht : t ⊆ U) : t.image φ ∈ K.image (Finset.image φ) ↔ t ∈ K := by
    refine ⟨?_, fun h => Finset.mem_image_of_mem _ h⟩
    rintro h
    obtain ⟨b, hb, eq⟩ := Finset.mem_image.mp h
    exact (Finset.Subset.antisymm ((sub (within _ hb) ht).1 eq.le)
      ((sub ht (within _ hb)).1 eq.ge)) ▸ hb
  refine ⟨N, fun i => (F i).image φ, fun i => (R i).image φ, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨hcard, hR, hinterval⟩ := sh.1 i hi
    have hF := facet i hi
    refine ⟨(Finset.card_image_of_injOn (inj.mono (show (↑(F i) : Set V) ⊆ ↑U from hF))).trans hcard,
      Finset.image_subset_image hR, ?_⟩
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.mp hq
    have htU := ht.trans hF
    have earlier : (∀ j < i, ¬ t.image φ ⊆ (F j).image φ) ↔ ∀ j < i, ¬ t ⊆ F j :=
      forall_congr' fun j => forall_congr' fun hj => not_congr (sub htU (facet j (hj.trans hi)))
    rw [mem htU, earlier, sub (hR.trans hF) htU]
    exact hinterval t ht
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨i, hi, hf⟩ := sh.2 t ht
    exact ⟨i, hi, Finset.image_subset_image hf⟩
  · intro i hi h
    exact Finset.image_subset_image (hp i hi ((sub (within _ hs) (facet i hi)).1 h))

private theorem prescribeProduct {V W A : Type} [LinearOrder V] [LinearOrder W] [LinearOrder A]
    {K : Finset (Finset V)} {L : Finset (Finset W)} {X : Finset (Finset A)} {n r : ℕ}
    (f : V → A) (g : W → A) (hf : Function.Injective f) (hg : Function.Injective g)
    (apart : ∀ x ∈ K.biUnion id, ∀ y ∈ L.biUnion id, f x ≠ g y)
    (faces : ∀ t, t ∈ X ↔ ∃ a ∈ K, ∃ b ∈ L, t = a.image f ∪ b.image g)
    (pK : PrescribesFaces K n) (pL : PrescribesFaces L r) : PrescribesFaces X (n + r) := by
  classical
  let φ (t : V ⊕ₗ W) := Sum.elim f g (ofLex t)
  have tags {a : Finset V} {b : Finset W} {t : V ⊕ₗ W} (h : t ∈ F2.joinFace a b) :
      (∃ x ∈ a, toLex (Sum.inl x) = t) ∨ ∃ y ∈ b, toLex (Sum.inr y) = t := by
    obtain ⟨z, rfl⟩ := toLex.surjective t
    cases z with
    | inl x => exact Or.inl ⟨x, by simpa [F2.joinFace] using h, rfl⟩
    | inr y => exact Or.inr ⟨y, by simpa [F2.joinFace] using h, rfl⟩
  have unionMap (a : Finset V) (b : Finset W) :
      (F2.joinFace a b).image φ = a.image f ∪ b.image g := by
    ext t
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases tags hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨toLex (Sum.inl x), by simpa [F2.joinFace] using hx, rfl⟩
      · exact ⟨toLex (Sum.inr y), by simpa [F2.joinFace] using hy, rfl⟩
  have eq : X = (F2.join K L).image (Finset.image φ) := by
    ext t
    rw [faces t]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨_, HXJSHRAux.joinedMember.mpr ⟨ha, hb⟩, unionMap a b⟩
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,b,rfl⟩ := HXJSHRAux.splitFace q
      obtain ⟨ha,hb⟩ := HXJSHRAux.joinedMember.mp hq
      exact ⟨a, ha, b, hb, unionMap a b⟩
  rw [eq]
  apply prescribeAlong φ (F2.joinFace (K.biUnion id) (L.biUnion id))
  · intro q hq
    obtain ⟨a,b,rfl⟩ := HXJSHRAux.splitFace q
    have h := HXJSHRAux.joinedMember.mp hq
    exact HXJSHRAux.joinedSubset.mpr ⟨Finset.subset_biUnion_of_mem id h.1, Finset.subset_biUnion_of_mem id h.2⟩
  · intro u hu v hv e
    rcases tags hu with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;>
      rcases tags hv with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · rw [hf (show f x = f y from e)]
    · exact (apart x hx y hy e).elim
    · exact (apart y hy x hx e.symm).elim
    · rw [hg (show g x = g y from e)]
  · intro q hq
    obtain ⟨a,b,rfl⟩ := HXJSHRAux.splitFace q
    obtain ⟨ha,hb⟩ := HXJSHRAux.joinedMember.mp hq
    obtain ⟨N, F, R, sF, hF⟩ := pK a ha
    obtain ⟨P, G, D, sG, hG⟩ := pL b hb
    exact ⟨N * P, _, _, JSHR.unitProof_JSHR.1 _ _ K L n r N P F R G D sF sG,
      JSHR.unitProof_JSHR.2 _ _ K L n r N P F R G D sF sG a b hF hG⟩

noncomputable section Components

open Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B}
local notation "E[" S "]" => F13.Para.embed S
local notation "C[" N "," S "]" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix N S)
local notation "rep[" c "]" => F16.CoxeterSystem.geometricRepresentation c
local notation "form[" N "]" => F16.CoxeterMatrix.geometricForm N

private abbrev Agrees (cs : CoxeterSystem M W) (S : Set B) (w : W)
    (u : (F13.restrictMatrix M S).Group) : Prop :=
  ∀ x, rep[cs] w (E[S] x) = E[S] (rep[C[M,S]] u x)

private theorem outsidePairing (S : Set B) {i : B} (hi : ∀ j : S, M i j = 2) (x : S →₀ ℝ) :
    form[M] (simpleRoot i) (E[S] x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single j a =>
    rw [F13.Para.embed_single, simpleRoot, F16.Glue.geometricForm_single_single, hi j]
    simp

private theorem differentPairing {S T : Set B} (h : ∀ i : S, ∀ j : T, M i j = 2)
    (x : S →₀ ℝ) (y : T →₀ ℝ) : form[M] (E[S] x) (E[T] y) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single i a =>
    have hs : Finsupp.single i.val a = a • simpleRoot i.val := by simp [simpleRoot]
    rw [F13.Para.embed_single, hs, map_smul, LinearMap.smul_apply, outsidePairing T (h i), smul_zero]

private theorem coordinateSymmetry (S : Set B) {i : B} (hi : ∀ j : S, M i j = 2)
    (cs : CoxeterSystem M W) (x : S →₀ ℝ) :
    rep[cs] (cs.simple i) (E[S] x) = E[S] x := by
  rw [F16.Glue.geometricRepresentation_simple_apply, outsidePairing S hi]
  simp

private theorem projectAction (cs : CoxeterSystem M W) (S : Set B)
    (hS : ∀ i ∉ S, ∀ j : S, M i j = 2) (w : W) :
    ∃ u, Agrees cs S w u := by
  induction w using cs.simple_induction_left with
  | one => exact ⟨1, by intro x; simp⟩
  | mul_simple_left w i ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hi : i ∈ S
    · refine ⟨C[M,S].simple ⟨i, hi⟩ * u, fun x => ?_⟩
      simp only [map_mul, Module.End.mul_apply, hu]
      exact F13.Para.simple_embed cs S ⟨i, hi⟩ _
    · exact ⟨u, fun x => by
        rw [map_mul, Module.End.mul_apply, hu, coordinateSymmetry S (hS i hi)]⟩

private theorem liftActsTrivially (cs : CoxeterSystem M W) {S T : Set B}
    (h : ∀ i : S, ∀ j : T, M i j = 2) (u : (F13.restrictMatrix M S).Group) :
    ∀ y : T →₀ ℝ, rep[cs] (F13.Para.psi cs S u) (E[T] y) = E[T] y := by
  induction u using C[M,S].simple_induction_left with
  | one => intro y; simp
  | mul_simple_left u i ih =>
    intro y
    rw [map_mul, map_mul, Module.End.mul_apply, ih, F13.Para.psi_simple]
    exact coordinateSymmetry T (h i) cs y

private theorem jointAction (cs : CoxeterSystem M W) {S T : Set B}
    (h : ∀ i : S, ∀ j : T, M i j = 2)
    (u : (F13.restrictMatrix M S).Group) (v : (F13.restrictMatrix M T).Group) :
    ∃ w, Agrees cs S w u ∧ Agrees cs T w v := by
  refine ⟨F13.Para.psi cs S u * F13.Para.psi cs T v, fun x => ?_, fun y => ?_⟩
  · rw [map_mul, Module.End.mul_apply, liftActsTrivially cs (S := T) (T := S)
      (fun j i => (M.symmetric _ _).trans (h i j))]
    exact F13.Para.psi_embed cs S u x
  · rw [map_mul, Module.End.mul_apply]
    have hv : Agrees cs T (F13.Para.psi cs T v) v := F13.Para.psi_embed cs T v
    rw [hv]
    exact liftActsTrivially cs h u _

local notation "lab[" S "]" => Prod.map (E[S]) (id : ℕ → ℕ)
local notation "vtx[" S "]" => (fun v : FussVtx S =>
  FussVtx.mk (E[S] (FussVtx.root v)) (FussVtx.colour v) (E[S] (FussVtx.pt v)))

private theorem onCoordinate (S : Set B) (x : S →₀ ℝ) (i : S) :
    E[S] x i.val = x i := Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i

private theorem offCoordinate (S : Set B) (x : S →₀ ℝ) {i : B} (hi : i ∉ S) :
    E[S] x i = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, rfl⟩; exact hi j.2)

private theorem differentRoots {S T : Set B} (h : Disjoint S T) {x : S →₀ ℝ} (hx : x ≠ 0)
    (y : T →₀ ℝ) : E[S] x ≠ E[T] y := by
  intro he
  apply hx
  ext i
  rw [← onCoordinate S x i, he, offCoordinate T y (Set.disjoint_left.mp h i.2)]
  rfl

private theorem liftPositive (cs : CoxeterSystem M W) (S : Set B) {x : S →₀ ℝ}
    (hx : x ∈ positiveRoots C[M,S]) : E[S] x ∈ positiveRoots cs := by
  obtain ⟨⟨u, i, he⟩, hn⟩ := hx
  refine ⟨⟨F13.Para.psi cs S u, i.val, ?_⟩, fun j => ?_⟩
  · have hr : E[S] (simpleRoot i) = simpleRoot i.val := F13.Para.embed_single S i 1
    rw [← hr]
    exact (show Agrees cs S (F13.Para.psi cs S u) u from F13.Para.psi_embed cs S u)
      (simpleRoot i) |>.trans (congrArg (E[S]) he)
  · by_cases hj : j ∈ S
    · exact (onCoordinate S x ⟨j, hj⟩).symm ▸ hn ⟨j, hj⟩
    · rw [offCoordinate S x hj]

private theorem rootFromPart (cs : CoxeterSystem M W) (S : Set B)
    (hS : ∀ i ∉ S, ∀ j : S, M i j = 2) (w : W) (i : S)
    (hn : IsNonneg (rep[cs] w (simpleRoot i.val))) :
    ∃ x ∈ positiveRoots C[M,S], E[S] x = rep[cs] w (simpleRoot i.val) := by
  obtain ⟨u, hu⟩ := projectAction cs S hS w
  have he := (hu (simpleRoot i)).symm
  have hr : E[S] (simpleRoot i) = simpleRoot i.val := F13.Para.embed_single S i 1
  rw [hr] at he
  refine ⟨_, ⟨⟨u, i, rfl⟩, fun j => ?_⟩, he⟩
  rw [← onCoordinate S _ j, he]
  exact hn j.val

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W)
variable (S : Set B) [Fintype S] (hS : ∀ i ∉ S, ∀ j : S, M i j = 2)
variable (χ : Bicolouring cs) (χS : Bicolouring C[M,S]) (hχ : ∀ i : S, χS.colour i = χ.colour i)

omit [Finite W] in
include hS hχ in
private theorem colourAction (ε : Bool) (x : S →₀ ℝ) :
    rep[cs] (χ.prod ε) (E[S] x) = E[S] (rep[C[M,S]] (χS.prod ε) x) := by
  ext i
  rw [F61.RankApi.IndepAux.prodX_coord]
  by_cases hi : i ∈ S
  · let j : S := ⟨i, hi⟩
    have hr : E[S] (simpleRoot j) = simpleRoot i := F13.Para.embed_single S j 1
    have hf : form[M] (simpleRoot i) (E[S] x) =
        form[F13.restrictMatrix M S] (simpleRoot j) x := by
      rw [← hr]
      exact F13.Para.form_embed M S _ _
    rw [onCoordinate S x j, onCoordinate S _ j, F61.RankApi.IndepAux.prodX_coord C[M,S] χS ε x j, hχ, hf]
  · rw [offCoordinate S x hi, offCoordinate S _ hi, outsidePairing S (hS i hi)]
    simp

include hS hχ in
private theorem frameOnPart [Finite (F13.restrictMatrix M S).Group] (x : S →₀ ℝ) :
    TWU.lamV χ (E[S] x) = E[S] (TWU.lamV χS x) := by
  have colour := colourAction cs S hS χ χS hχ
  have xv : F16.xv χ (E[S] x) = E[S] (F16.xv χS x) := by
    apply (F16.one_sub_cox_bijective cs χ).1.1
    rw [LinearMap.sub_apply, LinearMap.id_apply, (F16.one_sub_cox_bijective cs χ).2,
      LinearMap.sub_apply, LinearMap.id_apply, map_mul, Module.End.mul_apply, colour, colour,
      ← Module.End.mul_apply, ← map_mul, ← map_sub, (F16.one_sub_cox_bijective C[M,S] χS).2]
  rw [LD1Aux.lam_eq_cw_xv cs χ, LD1Aux.lam_eq_cw_xv C[M,S] χS, xv, colour]

private abbrev InRange {B W : Type} [Group W] {M : CoxeterMatrix B}
    (c : CoxeterSystem M W) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : Prop :=
  a.1 ∈ positiveRoots c ∧ 1 ≤ a.2 ∧ a.2 ≤ m

private abbrev LabelFace {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
    {c : CoxeterSystem M W} (χ : Bicolouring c) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  (∀ a ∈ f, InRange c m a) ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatP χ m a b

private theorem faceByLabels (m : ℕ) (Q : Finset (FussVtx B)) :
    Q ∈ cpfPos cs χ m ↔ ∃ f w, LabelFace χ m f ∧ pf χ f w = Q := by
  rw [HXP1T51BAux.mem_cpfPos_iff χ]
  constructor
  · rintro ⟨f, w, hf, hpos, rfl⟩
    obtain ⟨hr, hpair⟩ := (HXP1T51BAux.face_iff χ).1 hf
    refine ⟨f, w, ⟨?_, hpair⟩, rfl⟩
    intro a ha
    obtain ⟨h1, h2, _⟩ := (HXP1T51BAux.Half.label_iff m a.1 a.2).1 (hr ha)
    exact ⟨hpos a ha, h1, h2⟩
  · rintro ⟨f, w, ⟨hr, hpair⟩, rfl⟩
    refine ⟨f, w, (HXP1T51BAux.face_iff χ).2 ⟨?_, hpair⟩, fun a ha => (hr a ha).1, rfl⟩
    intro a ha
    exact (HXP1T51BAux.Half.label_iff m a.1 a.2).2
      ⟨(hr a ha).2.1, (hr a ha).2.2, Or.inl (hr a ha).1⟩

include hS hχ in
private theorem eulerInside [Finite (F13.restrictMatrix M S).Group] (x y : S →₀ ℝ) :
    P1L42.E χ (E[S] x) (E[S] y) = P1L42.E χS x y := by
  unfold P1L42.E
  rw [frameOnPart cs S hS χ χS hχ, colourAction cs S hS χ χS hχ]
  exact F13.Para.form_embed M S _ _

include hS hχ in
private theorem compatibilityInside [Finite (F13.restrictMatrix M S).Group]
    {m : ℕ} (hm : 1 ≤ m) {a b : (S →₀ ℝ) × ℕ} (ha : InRange C[M,S] m a) (hb : InRange C[M,S] m b) :
    CompatP χ m (lab[S] a) (lab[S] b) ↔ CompatP χS m a b := by
  rcases a with ⟨x,k⟩
  rcases b with ⟨y,l⟩
  have eq := HXP1L42Aux.compat_iff_test χ m hm (liftPositive cs S ha.1) (liftPositive cs S hb.1)
    ha.2.1 ha.2.2 hb.2.1 hb.2.2
  have eq' := HXP1L42Aux.compat_iff_test χS m hm ha.1 hb.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2
  refine eq.trans (Iff.trans ?_ eq'.symm)
  change (if k < l then _ else if l < k then _ else E[S] x ≠ E[S] y ∧ _ ∧ _) ↔
    (if k < l then _ else if l < k then _ else x ≠ y ∧ _ ∧ _)
  simp only [eulerInside cs S hS χ χS hχ, (F13.Para.embed_injective S).ne_iff]

include hS hχ in
private theorem embeddedFace [Finite (F13.restrictMatrix M S).Group]
    (w : W) (u : (F13.restrictMatrix M S).Group) (hw : Agrees cs S w u)
    (f : Finset ((S →₀ ℝ) × ℕ)) :
    pf χ (f.image (lab[S])) w = (pf χS f u).image (vtx[S]) := by
  unfold pf
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro a _
  change FussVtx.mk (E[S] a.1) a.2 (rep[cs] w (TWU.lamV χ (E[S] a.1))) = _
  rw [frameOnPart cs S hS χ χS hχ, hw]
  rfl

variable (T : Set B) [Fintype T] (hT : ∀ i ∉ T, ∀ j : T, M i j = 2)
variable (χT : Bicolouring C[M,T]) (hχT : ∀ j : T, χT.colour j = χ.colour j)
variable [Finite (F13.restrictMatrix M S).Group] [Finite (F13.restrictMatrix M T).Group]

omit [Fintype S] [Finite (F13.restrictMatrix M S).Group] in
include hT hχT in
private theorem eulerAcross (h : ∀ i : S, ∀ j : T, M i j = 2) (x : S →₀ ℝ) (y : T →₀ ℝ) :
    P1L42.E χ (E[S] x) (E[T] y) = 0 := by
  unfold P1L42.E
  rw [frameOnPart cs T hT χ χT hχT, colourAction cs T hT χ χT hχT]
  exact differentPairing h _ _

include hS hT hχ hχT in
private theorem compatibilityAcross (hd : Disjoint S T) {m : ℕ} (hm : 1 ≤ m)
    {a : (S →₀ ℝ) × ℕ} {b : (T →₀ ℝ) × ℕ} (ha : InRange C[M,S] m a) (hb : InRange C[M,T] m b) :
    CompatP χ m (lab[S] a) (lab[T] b) := by
  rcases a with ⟨x,k⟩
  rcases b with ⟨y,l⟩
  apply (HXP1L42Aux.compat_iff_test χ m hm (liftPositive cs S ha.1) (liftPositive cs T hb.1)
    ha.2.1 ha.2.2 hb.2.1 hb.2.2).2
  have exy := eulerAcross cs S χ T hT χT hχT (fun i => hT i (Set.disjoint_left.mp hd i.2)) x y
  have eyx := eulerAcross cs T χ S hS χS hχ (fun j => hS j (Set.disjoint_left.mp hd.symm j.2)) y x
  have hxy := differentRoots hd (F16.Glue.root_ne_zero C[M,S] ha.1.1) y
  change if k < l then _ else if l < k then _ else E[S] x ≠ E[T] y ∧ _ ∧ _
  simp [exy, eyx, hxy]

omit [Fintype B] [Finite W] in
private theorem colourOnPart (U : Set B) :
    ∃ η : Bicolouring C[M,U], ∀ i : U, η.colour i = χ.colour i := by
  refine ⟨⟨fun i => χ.colour i, ?_⟩, fun _ => rfl⟩
  intro i j hij
  apply F13.Para.psi_injective cs U
  rw [map_mul, map_mul, F13.Para.psi_simple, F13.Para.psi_simple]
  exact χ.comm i j hij

include hS hχ in
private theorem restrictPositiveLabels {m : ℕ} (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)}
    (hf : LabelFace χ m f) :
    ∃ g, LabelFace χS m g ∧ ∀ a, a ∈ g ↔ InRange C[M,S] m a ∧ lab[S] a ∈ f := by
  let g := (labelsM C[M,S] m).filter fun a => a.1 ∈ positiveRoots C[M,S] ∧ lab[S] a ∈ f
  have mem (a) : a ∈ g ↔ InRange C[M,S] m a ∧ lab[S] a ∈ f := by
    change _ ↔ (_ ∧ _ ∧ _) ∧ _
    simp only [g, Finset.mem_filter, HXP1T51BAux.Half.label_iff (cs := C[M,S]) m a.1 a.2]
    tauto
  refine ⟨g, ⟨fun a ha => ((mem a).1 ha).1, ?_⟩, mem⟩
  intro a ha b hb hne
  obtain ⟨hra, hfa⟩ := (mem a).1 ha
  obtain ⟨hrb, hfb⟩ := (mem b).1 hb
  apply (compatibilityInside cs S hS χ χS hχ hm hra hrb).1
  apply hf.2 _ hfa _ hfb
  intro e
  exact hne (Prod.ext (F13.Para.embed_injective S (congrArg Prod.fst e))
    (show (lab[S] a).2 = (lab[S] b).2 from congrArg Prod.snd e))

include hS hT hχ hχT in
private theorem assemblePositiveLabels (hd : Disjoint S T) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset ((S →₀ ℝ) × ℕ)} {g : Finset ((T →₀ ℝ) × ℕ)}
    (hf : LabelFace χS m f) (hg : LabelFace χT m g) :
    LabelFace χ m (f.image (lab[S]) ∪ g.image (lab[T])) := by
  have parts (a) : a ∈ f.image (lab[S]) ∪ g.image (lab[T]) ↔
      (∃ x ∈ f, lab[S] x = a) ∨ ∃ y ∈ g, lab[T] y = a := by
    simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro a ha
    rcases (parts a).1 ha with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨liftPositive cs S (hf.1 x hx).1, (hf.1 x hx).2⟩
    · exact ⟨liftPositive cs T (hg.1 y hy).1, (hg.1 y hy).2⟩
  · intro a ha b hb hne
    rcases (parts a).1 ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases (parts b).1 hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (compatibilityInside cs S hS χ χS hχ hm (hf.1 x hx) (hf.1 y hy)).2
        (hf.2 x hx y hy (fun e => hne (congrArg (lab[S]) e)))
    · exact compatibilityAcross cs S hS χ χS hχ T hT χT hχT hd hm (hf.1 x hx) (hg.1 y hy)
    · exact compatibilityAcross cs T hT χ χT hχT S hS χS hχ hd.symm hm (hg.1 x hx) (hf.1 y hy)
    · exact (compatibilityInside cs T hT χ χT hχT hm (hg.1 x hx) (hg.1 y hy)).2
        (hg.2 x hx y hy (fun e => hne (congrArg (lab[T]) e)))

include hS hT hχ hχT in
/-- The two components can choose their parking representatives independently. -/
private theorem parkingProduct (hd : Disjoint S T) (allNodes : ∀ i, i ∈ S ∨ i ∈ T)
    {m : ℕ} (hm : 1 ≤ m) (A : Finset (FussVtx B)) :
    A ∈ cpfPos cs χ m ↔ ∃ X ∈ cpfPos C[M,S] χS m, ∃ Y ∈ cpfPos C[M,T] χT m,
      A = X.image (vtx[S]) ∪ Y.image (vtx[T]) := by
  have pfUnion (f g : Finset ((B →₀ ℝ) × ℕ)) (w : W) :
      pf χ (f ∪ g) w = pf χ f w ∪ pf χ g w := Finset.image_union ..
  constructor
  · intro hA
    obtain ⟨f, w, hf, rfl⟩ := (faceByLabels cs χ m A).1 hA
    obtain ⟨g, hg, mg⟩ := restrictPositiveLabels cs S hS χ χS hχ hm hf
    obtain ⟨l, hl, ml⟩ := restrictPositiveLabels cs T hT χ χT hχT hm hf
    have split : f = g.image (lab[S]) ∪ l.image (lab[T]) := by
      ext a
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · intro ha
        obtain ⟨⟨⟨z, i, eq⟩, hn⟩, hk⟩ := hf.1 a ha
        rw [← eq] at hn
        rcases allNodes i with hi | hi
        · obtain ⟨x, hx, he⟩ := rootFromPart cs S hS z ⟨i, hi⟩ hn
          have e : lab[S] (x, a.2) = a := Prod.ext (he.trans eq) rfl
          exact Or.inl ⟨(x, a.2), (mg _).2 ⟨⟨hx, hk⟩, e.symm ▸ ha⟩, e⟩
        · obtain ⟨x, hx, he⟩ := rootFromPart cs T hT z ⟨i, hi⟩ hn
          have e : lab[T] (x, a.2) = a := Prod.ext (he.trans eq) rfl
          exact Or.inr ⟨(x, a.2), (ml _).2 ⟨⟨hx, hk⟩, e.symm ▸ ha⟩, e⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ((mg x).1 hx).2
        · exact ((ml y).1 hy).2
    obtain ⟨u, hu⟩ := projectAction cs S hS w
    obtain ⟨v, hv⟩ := projectAction cs T hT w
    refine ⟨_, (faceByLabels C[M,S] χS m _).2 ⟨g, u, hg, rfl⟩,
      _, (faceByLabels C[M,T] χT m _).2 ⟨l, v, hl, rfl⟩, ?_⟩
    rw [split, pfUnion, embeddedFace cs S hS χ χS hχ w u hu, embeddedFace cs T hT χ χT hχT w v hv]
  · rintro ⟨X, hX, Y, hY, rfl⟩
    obtain ⟨f, u, hf, rfl⟩ := (faceByLabels C[M,S] χS m X).1 hX
    obtain ⟨g, v, hg, rfl⟩ := (faceByLabels C[M,T] χT m Y).1 hY
    obtain ⟨w, hu, hv⟩ := jointAction cs (S := S) (T := T)
      (fun i => hT i (Set.disjoint_left.mp hd i.2)) u v
    apply (faceByLabels cs χ m _).2
    refine ⟨_, w, assemblePositiveLabels cs S hS χ χS hχ T hT χT hχT hd hm hf hg, ?_⟩
    rw [pfUnion, embeddedFace cs S hS χ χS hχ w u hu, embeddedFace cs T hT χ χT hχT w v hv]

private theorem vertexRoot {m : ℕ} {v : FussVtx B} (hv : v ∈ (cpfPos cs χ m).biUnion id) :
    v.root ∈ positiveRoots cs := by
  obtain ⟨Q, hQ, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨f, w, hf, rfl⟩ := (faceByLabels cs χ m Q).1 hQ
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp (show v ∈ pf χ f w from hv)
  exact (hf.1 a ha).1

include hS hT hχ hχT in
private theorem componentPrescription (hd : Disjoint S T) (allNodes : ∀ i, i ∈ S ∨ i ∈ T)
    {m : ℕ} (hm : 1 ≤ m)
    (left : PrescribesFaces (cpfPos C[M,S] χS m) (Fintype.card S))
    (right : PrescribesFaces (cpfPos C[M,T] χT m) (Fintype.card T)) :
    PrescribesFaces (cpfPos cs χ m) (Fintype.card S + Fintype.card T) := by
  have inj (U : Set B) : Function.Injective (vtx[U]) := by
    rintro ⟨a,k,b⟩ ⟨a',k',b'⟩ he
    obtain ⟨h1,h2,h3⟩ := FussVtx.mk.inj he
    simp only [FussVtx.mk.injEq]
    exact ⟨F13.Para.embed_injective U h1, h2, F13.Para.embed_injective U h3⟩
  apply prescribeProduct (vtx[S]) (vtx[T]) (inj S) (inj T) ?_
    (parkingProduct cs S hS χ χS hχ T hT χT hχT hd allNodes hm) left right
  intro x hx y _ eq
  exact differentRoots hd (F16.Glue.root_ne_zero C[M,S] (vertexRoot C[M,S] χS hx).1) y.root
    (congrArg FussVtx.root eq)

private theorem prescriptionOfRank (n : ℕ) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), Fintype.card B ≤ n → Nonempty B →
      ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → PrescribesFaces (cpfPos cs χ m) (Fintype.card B) := by
  induction n with
  | zero =>
    intro B W _ _ M _ _ cs hr hB
    have := Fintype.card_pos_iff.mpr hB
    omega
  | succ n ih =>
    intro B W _ _ M _ _ cs hr hB χ m hm
    classical
    by_cases hconn : IsIrreducible M
    · exact fun _ h => irreduciblePrescription χ hconn hm h
    obtain ⟨b⟩ := hB
    let S : Set B := {i | (coxeterGraph M).Reachable b i}
    let T : Set B := Sᶜ
    have hb : b ∈ S := SimpleGraph.Reachable.refl b
    have someOutside : ∃ j, j ∉ S := by
      by_contra! all
      apply hconn
      let _ : Nonempty B := ⟨b⟩
      exact ⟨⟨b⟩, ⟨fun i j => (all i).symm.trans (all j)⟩⟩
    obtain ⟨j, hj⟩ := someOutside
    have cut {i k : B} (hi : i ∈ S) (hk : k ∉ S) : M i k = 2 := by
      by_contra ne
      apply hk
      apply SimpleGraph.Reachable.trans hi
      apply SimpleGraph.Adj.reachable
      rw [coxeterGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun e => hk (e ▸ hi), Or.inl ne⟩
    have hS : ∀ i ∉ S, ∀ k : S, M i k = 2 := fun i hi k => (M.symmetric _ _).trans (cut k.2 hi)
    have hT : ∀ i ∉ T, ∀ k : T, M i k = 2 := fun i hi k => cut (not_not.mp hi) k.2
    let _ : Finite (F13.restrictMatrix M S).Group := Finite.of_injective _ (F13.Para.psi_injective cs S)
    let _ : Finite (F13.restrictMatrix M T).Group := Finite.of_injective _ (F13.Para.psi_injective cs T)
    obtain ⟨χS, eqS⟩ := colourOnPart cs χ S
    obtain ⟨χT, eqT⟩ := colourOnPart cs χ T
    have rS := Fintype.card_subtype_lt (p := fun i => i ∈ S) (x := j) hj
    have rT := Fintype.card_subtype_lt (p := fun i => i ∈ T) (x := b) (show b ∉ T from fun h => h hb)
    have ltS : Fintype.card S < Fintype.card B := by simpa only [← Nat.card_eq_fintype_card] using rS
    have ltT : Fintype.card T < Fintype.card B := by simpa only [← Nat.card_eq_fintype_card] using rT
    have ranks : Fintype.card S + Fintype.card T = Fintype.card B := by
      change Fintype.card {i // i ∈ S} + Fintype.card {i // ¬ i ∈ S} = _
      rw [Fintype.card_subtype_compl]
      omega
    rw [← ranks]
    apply componentPrescription cs S hS χ χS eqS T hT χT eqT disjoint_compl_right (fun i => Classical.em (i ∈ S)) hm
    · exact ih _ _ _ C[M,S] (Nat.le_of_lt_succ (lt_of_lt_of_le ltS hr)) ⟨⟨b, hb⟩⟩ χS m hm
    · exact ih _ _ _ C[M,T] (Nat.le_of_lt_succ (lt_of_lt_of_le ltT hr)) ⟨⟨j, hj⟩⟩ χT m hm

/-- A nonempty parking face supplies a simple root in the orbit of one of its labels. -/
theorem prescribeNonempty [DecidableEq B] {m : ℕ} (hm : 1 ≤ m) {s : Finset (FussVtx B)}
    (hs : s ∈ cpfPos cs χ m) (hne : s.Nonempty) :
    ∃ N F R, IvData (cpfPos cs χ m) (Fintype.card B) N F R ∧
      ∀ i < N, s ⊆ F i → s ⊆ R i := by
  obtain ⟨v,hv⟩ := hne
  have h := vertexRoot cs χ (Finset.mem_biUnion.mpr ⟨s, hs, hv⟩)
  obtain ⟨_, i, _⟩ := h.1
  exact prescriptionOfRank (Fintype.card B) B W M cs le_rfl ⟨i⟩ χ m hm s hs

end Components

theorem relativeCycle {V : Type} [LinearOrder V] {X : Finset (Finset V)} (hX : IsComplex X)
    {n N : ℕ} {F R : ℕ → Finset V} (hi : IvData X n N F R)
    {σ : Finset V} (hne : σ.Nonempty) (hp : ∀ i < N, σ ⊆ F i → σ ⊆ R i)
    (c : Chains X ((n : ℤ) - 1))
    (hc : ∀ t : faces X ((n : ℤ) - 1 - 1), (t : Finset V) ∉ costar X σ →
      bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1) c t = 0) :
    ∃ z : Chains X ((n : ℤ) - 1), bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1) z = 0 ∧
      ∃ (d : Chains X (n : ℤ)) (e : Chains X ((n : ℤ) - 1)),
        (∀ t : faces X ((n : ℤ) - 1), (t : Finset V) ∉ costar X σ → e t = 0) ∧
        c = z + bd X (n : ℤ) ((n : ℤ) - 1) d + e := by
  classical
  let A := costar X σ
  let k : ℤ := (n : ℤ) - 1
  obtain ⟨_, cm, dimA⟩ := HXP1C75AAux.prescribed_costar hX hi hne hp
  have dimX := (HXSHCMAux.interval_shellable V X n hX ⟨N, F, R, hi⟩).2
  have he : link A ∅ = A := by ext t; simp [link]
  have van := cm.2 ∅ cm.1.1
  change ∀ i < dim (link A ∅), Subsingleton (homology (link A ∅) i) at van
  rw [he] at van
  have hv := van (k - 1) (by dsimp [A, k]; omega)
  have hAX : A ⊆ X := Finset.filter_subset _ _
  let b := F6.extZero X A (k - 1) (bd X k (k - 1) c)
  have hb : F6.extZero A X (k - 1) b = bd X k (k - 1) c := by
    funext t
    by_cases ht : (t : Finset V) ∈ A
    · have htA : (t : Finset V) ∈ faces A (k - 1) :=
        Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp t.2).2⟩
      simp [F6.extZero, b, htA, t.property]
    · have htA : (t : Finset V) ∉ faces A (k - 1) := fun h => ht (Finset.mem_filter.mp h).1
      simp only [F6.extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right htA]
      exact (hc t ht).symm
  have closed : bd A (k - 1) (k - 1 - 1) b = 0 := by
    apply (F6.RelChain.sesFacts (V := V)).ext_injective A X hAX (k - 1 - 1)
    rw [map_zero, ← F6.bd_extZero cm.1.2 hAX, hb]
    exact F6.RelChain.bdBd X hX.2 _ _ _ c
  let y : LinearMap.ker (bd A (k - 1) (k - 1 - 1)) := ⟨b, closed⟩
  have hy : (Submodule.Quotient.mk y : homology A (k - 1)) = 0 := hv.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hy
  have fill : b ∈ LinearMap.range (bd A (k - 1 + 1) (k - 1)) := hy
  rw [sub_add_cancel] at fill
  obtain ⟨a, ha⟩ := fill
  let e := F6.extZero A X k a
  refine ⟨c - e, ?_, 0, e, ?_, by simp⟩
  · change bd X k (k - 1) (c - F6.extZero A X k a) = 0
    rw [map_sub, F6.bd_extZero cm.1.2 hAX, ha, hb, sub_self]
  · intro t ht
    have htA : (t : Finset V) ∉ faces A k := fun h => ht (Finset.mem_filter.mp h).1
    simp [e, F6.extZero, htA]

end HXP1C63PAux

theorem P1C63P.unitProof_P1C63P : P1C63P.UNIT_P1C63P := by
  classical
  intro B W _ _ M _ _ cs χ m hm
  let _ := FUSS.FussVtx.linearOrder B
  have hX := HXP1C63PAux.positiveComplex χ m
  have hz := HXP1C75AAux.of_prescribed_vertex_shellings _ hX (Fintype.card B) (by
    intro v hv
    obtain ⟨N,F,R,sh,hp⟩ := HXP1C63PAux.prescribeNonempty cs χ hm hv (Finset.singleton_nonempty v)
    exact ⟨N,F,R,sh, by simpa only [Finset.singleton_subset_iff] using hp⟩)
  refine ⟨hz, fun K _ => HXP1C75FAux.field_and_links K hz.1, ?_⟩
  intro s hs hne c hc
  obtain ⟨N,F,R,sh,hp⟩ := HXP1C63PAux.prescribeNonempty cs χ hm hs hne
  exact HXP1C63PAux.relativeCycle hX sh hne hp c hc
