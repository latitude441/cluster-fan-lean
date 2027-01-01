/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1hom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1EQC

open Polynomial F1 F16 FUSS P1OF

open Classical in
/-- The number of faces `v G_T` (`v ∈ G`) of the Coxeter complex of `G = W_D` of type `T` fixed by the left multiplication by `x`. -/
noncomputable def cxFix {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs)
    (D C T : Finset ((B →₀ ℝ) × ℕ)) (x : W) : ℕ :=
  Set.ncard {c : Set W | (∃ v ∈ P1C53B.WF cs κ D, c = (fun g => v * g) '' (P1BLK.stdPar cs κ C T : Set W)) ∧ (fun y => x * y) '' c = c}

open Classical in
/-- The `f`-to-`h` weight of the faces of the Coxeter complex of `G = W_D` fixed by `x`: the class function `Des(G; q)(x)` with the shift by `|D|` taken out. -/
noncomputable def coxW {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs)
    (D C : Finset ((B →₀ ℝ) × ℕ)) (x : W) : ℚ[X] :=
  ∑ T ∈ (C \ D).powerset,
    ((cxFix cs κ D C T x : ℕ) : ℚ[X]) * ((X : ℚ[X]) ^ ((C \ D) \ T).card * (1 - X) ^ T.card)

open Classical in
/-- The induced class function `Ind_G^W (coxW)(u) = (1 / |G|) ∑_{g ∈ W, g⁻¹ u g ∈ G} coxW (g⁻¹ u g)`, `G = W_D`, valued in `ℚ[q]`. -/
noncomputable def indCox {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs)
    (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W) : ℚ[X] :=
  letI : Fintype W := Fintype.ofFinite W
  Polynomial.C (1 / ((P1C53B.WF cs κ D).card : ℚ)) *
    ∑ g : W, if g⁻¹ * u * g ∈ P1C53B.WF cs κ D then coxW cs κ D C (g⁻¹ * u * g) else 0

open Classical in
/-- The faces over one cluster `C` of the family: all blocks `B(C, vG)`, `v ∈ W`, as a set: `{[f, v] : D ⊆ f ⊆ C, v ∈ W}`. -/
noncomputable def blocksOf {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs)
    (D C : Finset ((B →₀ ℝ) × ℕ)) : Finset (Finset (FussVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  (Finset.univ : Finset W).biUnion fun v => P1BLK.parkBlock cs κ D C v

open Classical in
/-- **The orbit of the blocks of one cluster**: for every cluster `C` of the family and every `u ∈ W`, the `f`-to-`h` weight of the faces of all the blocks `B(C, vG)`, `v ∈ W`,
fixed by `u` is `q^|D|` times the induced class function `Ind_(W_D)^W Des(W_D; q)` at `u`. -/
noncomputable def EQC {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C → ∀ u : W,
    ∑ S ∈ (blocksOf cs κ (Dset κ m ρ C) C).filter (fun S => S.image (P1BLK.actVtx cs u) = S), (X : ℚ[X]) ^ S.card * (1 - X) ^ (Fintype.card B - S.card) =
      (X : ℚ[X]) ^ (Dset κ m ρ C).card * indCox cs κ (Dset κ m ρ C) C u

noncomputable def PROPEQC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      EQC cs χ m ρ (IsCl χ m) ∧ EQC cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

noncomputable def UNIT_P1EQC : Prop := PROPEQC

end P1EQC

namespace HXP1EQCAux

open Polynomial F1 F16 FUSS P1OF
open Classical

private theorem coset_average {W I : Type} [Group W] [Fintype W] [DecidableEq I]
    (G : Finset W) (hG : G.Nonempty) (block : W → I)
    (hcoset : ∀ v z, block v = block z ↔ v⁻¹ * z ∈ G) (weight : I → ℚ[X]) :
    (∑ b ∈ Finset.univ.image block, weight b) =
      Polynomial.C (1 / (G.card : ℚ)) * ∑ v : W, weight (block v) := by
  classical
  let blocks := (Finset.univ : Finset W).image block
  have hfiber (v : W) :
      Finset.univ.filter (fun z => block z = block v) = G.image (fun t => v * t) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [eq_comm (a := block z), hcoset v z]
    constructor
    · intro hz
      refine ⟨v⁻¹ * z, hz, ?_⟩
      group
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
  have hsum :
      (∑ v : W, weight (block v)) = (G.card : ℚ[X]) * ∑ b ∈ blocks, weight b := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ b ∈ blocks, ∑ v ∈ Finset.univ.filter (fun v => block v = b), weight b :=
        (Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := blocks)
          (g := block) (fun v _ => Finset.mem_image_of_mem block (Finset.mem_univ v)) weight).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
        have hmul : Function.Injective (fun t : W => v * t) :=
          fun _ _ h => mul_left_cancel h
        rw [Finset.sum_const, hfiber v, Finset.card_image_of_injective _ hmul, nsmul_eq_mul]
  have hcard : (G.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hG).ne'
  have hinv : Polynomial.C (1 / (G.card : ℚ)) * (G.card : ℚ[X]) = 1 := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, one_div_mul_cancel hcard, Polynomial.C_1]
  rw [hsum, ← mul_assoc, hinv, one_mul]

section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (κ : Bicolouring cs)

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)

private theorem fixed_block_weight (C D : Finset Λ) (v u : W)
    (hD : D ⊆ C) (hcard : C.card = Fintype.card B)
    (hG : (↑(P1C53B.WF cs κ D) : Set W) = ↑(P1BLK.stdPar cs κ C (C \ D)))
    (hx : v⁻¹ * u * v ∈ P1C53B.WF cs κ D) (φ : Face → Set W)
    (horder : ∀ S ∈ P1BLK.parkBlock cs κ D C v, ∀ S' ∈ P1BLK.parkBlock cs κ D C v,
      S ⊆ S' ↔ φ S' ⊆ φ S)
    (hcoord : ∀ f z, D ⊆ f → f ⊆ C → z ∈ P1C53B.WF cs κ D →
      φ (pf κ f (v * z)) = (fun g => z * g) '' (P1BLK.stdPar cs κ C (C \ f) : Set W)) :
    (∑ S ∈ (P1BLK.parkBlock cs κ D C v).filter (fun S => S.image (P1BLK.actVtx cs u) = S),
      (X : ℚ[X]) ^ S.card * (1 - X) ^ (Fintype.card B - S.card)) =
      (X : ℚ[X]) ^ D.card * P1EQC.coxW cs κ D C (v⁻¹ * u * v) := by
  classical
  let G := P1C53B.WF cs κ D
  let F := C \ D
  let x := v⁻¹ * u * v
  let fixed (S : Face) := S.image (P1BLK.actVtx cs u) = S
  let facesOfType (T : Finset Λ) := (G.image (fun z => pf κ (C \ T) (v * z))).filter fixed
  have mem_faces {T : Finset Λ} {S : Face} :
      S ∈ facesOfType T ↔ ∃ z ∈ G, pf κ (C \ T) (v * z) = S ∧ fixed S := by
    simp only [facesOfType, Finset.mem_filter, Finset.mem_image]
    tauto
  have in_block {f : Finset Λ} {z : W} (hDf : D ⊆ f) (hf : f ⊆ C) (hz : z ∈ G) :
      pf κ f (v * z) ∈ P1BLK.parkBlock cs κ D C v := by
    unfold P1BLK.parkBlock
    exact P1FCP.mem_image_any.mpr ⟨(f, z), Finset.mem_product.mpr
      ⟨P1FCP.mem_filter_any.mpr ⟨Finset.mem_powerset.mpr hf, hDf⟩, hz⟩, rfl⟩
  have hφinj {S S' : Face} (hS : S ∈ P1BLK.parkBlock cs κ D C v)
      (hS' : S' ∈ P1BLK.parkBlock cs κ D C v) (he : φ S = φ S') : S = S' :=
    Finset.Subset.antisymm ((horder S hS S' hS').2 (le_of_eq he.symm))
      ((horder S' hS' S hS).2 (le_of_eq he))
  have hcomp {T : Finset Λ} (hT : T ⊆ F) : D ⊆ C \ T :=
    fun a ha => Finset.mem_sdiff.mpr ⟨hD ha, fun ht => (Finset.mem_sdiff.mp (hT ht)).2 ha⟩
  have mem_G (z : W) : z ∈ G ↔ z ∈ P1BLK.stdPar cs κ C F := by
    change z ∈ (↑(P1C53B.WF cs κ D) : Set W) ↔ z ∈ (↑(P1BLK.stdPar cs κ C F) : Set W)
    rw [hG]
  have fixed_iff {f : Finset Λ} {z : W} (hDf : D ⊆ f) (hf : f ⊆ C) (hz : z ∈ G) :
      (fun y => x * y) '' (φ (pf κ f (v * z))) = φ (pf κ f (v * z)) ↔ fixed (pf κ f (v * z)) := by
    have hxz : x * z ∈ G := (mem_G _).2
      ((P1BLK.stdPar cs κ C F).mul_mem ((mem_G _).1 hx) ((mem_G _).1 hz))
    have hleft : (pf κ f (v * z)).image (P1BLK.actVtx cs u) = pf κ f (v * (x * z)) := by
      calc
        _ = pf κ f (u * (v * z)) := by
          rw [P1FCP.pf_mul cs κ f u (v * z)]
          ext a
          simp only [P1FCP.mem_image_any, P1BLK.actVtx, P1FCP.tk]
        _ = _ := by
          congr 1
          dsimp [x]
          group
    have hmove : φ (pf κ f (v * (x * z))) = (fun y => x * y) '' (φ (pf κ f (v * z))) := by
      rw [hcoord f (x * z) hDf hf hxz, hcoord f z hDf hf hz, Set.image_image]
      simp only [mul_assoc]
    change _ ↔ (pf κ f (v * z)).image (P1BLK.actVtx cs u) = pf κ f (v * z)
    rw [hleft, ← hmove]
    exact ⟨hφinj (in_block hDf hf hxz) (in_block hDf hf hz), congrArg φ⟩
  have hcount {T : Finset Λ} (hT : T ⊆ F) :
      (facesOfType T).card = P1EQC.cxFix cs κ D C T x := by
    have hTC : T ⊆ C := hT.trans Finset.sdiff_subset
    have hfC : C \ T ⊆ C := Finset.sdiff_subset
    have hcoord' (z : W) (hz : z ∈ G) :
        φ (pf κ (C \ T) (v * z)) = (fun g => z * g) '' (P1BLK.stdPar cs κ C T : Set W) := by
      rw [hcoord _ z (hcomp hT) hfC hz, Finset.sdiff_sdiff_eq_self hTC]
    unfold P1EQC.cxFix
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun S _ => φ S) ?_ ?_ ?_
    · intro S hS
      obtain ⟨z, hz, rfl, hfix⟩ := mem_faces.mp (Finset.mem_coe.mp hS)
      exact ⟨⟨z, hz, hcoord' z hz⟩, (fixed_iff (hcomp hT) hfC hz).2 hfix⟩
    · intro S S' hS hS' he
      obtain ⟨z, hz, rfl, _⟩ := mem_faces.mp (Finset.mem_coe.mp hS)
      obtain ⟨z', hz', rfl, _⟩ := mem_faces.mp (Finset.mem_coe.mp hS')
      exact hφinj (in_block (hcomp hT) hfC hz) (in_block (hcomp hT) hfC hz') he
    · rintro c ⟨⟨z, hz, rfl⟩, hfix⟩
      refine ⟨pf κ (C \ T) (v * z), Finset.mem_coe.mpr (mem_faces.mpr ⟨z, hz, rfl, ?_⟩),
        hcoord' z hz⟩
      apply (fixed_iff (hcomp hT) hfC hz).1
      simpa only [hcoord' z hz] using hfix
  have hfilter : (P1BLK.parkBlock cs κ D C v).filter fixed = F.powerset.biUnion facesOfType := by
    ext S
    constructor
    · intro hS
      obtain ⟨hb, hfix⟩ := Finset.mem_filter.mp hS
      unfold P1BLK.parkBlock at hb
      obtain ⟨⟨f, z⟩, hfz, rfl⟩ := P1FCP.mem_image_any.mp hb
      obtain ⟨hf, hz⟩ := Finset.mem_product.mp hfz
      obtain ⟨hfC, hDf⟩ := P1FCP.mem_filter_any.mp hf
      have ht : C \ f ⊆ F := Finset.sdiff_subset_sdiff_right C hDf
      refine Finset.mem_biUnion.mpr ⟨C \ f, Finset.mem_powerset.mpr ht,
        mem_faces.mpr ⟨z, hz, ?_, hfix⟩⟩
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hfC)]
    · intro hS
      obtain ⟨T, hT, hS⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨z, hz, rfl, hfix⟩ := mem_faces.mp hS
      exact Finset.mem_filter.mpr ⟨in_block (hcomp (Finset.mem_powerset.mp hT)) Finset.sdiff_subset hz, hfix⟩
  have hdis : (↑F.powerset : Set (Finset Λ)).PairwiseDisjoint facesOfType := by
    intro T hT T' hT' hne
    apply Finset.disjoint_left.mpr
    intro S hS hS'
    obtain ⟨z, _, he, _⟩ := mem_faces.mp hS
    obtain ⟨z', _, he', _⟩ := mem_faces.mp hS'
    have hpf := he.trans he'.symm
    have hlabels : C \ T = C \ T' := Finset.Subset.antisymm
      ((HXP1T51BAux.P1MIN3.pf_sub_iff2 κ _ _ _ _).mp (le_of_eq hpf)).1
      ((HXP1T51BAux.P1MIN3.pf_sub_iff2 κ _ _ _ _).mp (le_of_eq hpf.symm)).1
    have htC : T ⊆ C := (Finset.mem_powerset.mp (Finset.mem_coe.mp hT)).trans Finset.sdiff_subset
    have htC' : T' ⊆ C := (Finset.mem_powerset.mp (Finset.mem_coe.mp hT')).trans Finset.sdiff_subset
    exact hne (by
      simpa only [Finset.sdiff_sdiff_eq_self htC, Finset.sdiff_sdiff_eq_self htC']
        using congrArg (fun f => C \ f) hlabels)
  change (∑ S ∈ (P1BLK.parkBlock cs κ D C v).filter fixed,
    (X : ℚ[X]) ^ S.card * (1 - X) ^ (Fintype.card B - S.card)) =
      X ^ D.card * P1EQC.coxW cs κ D C x
  rw [hfilter, Finset.sum_biUnion hdis, P1EQC.coxW, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have ht : T ⊆ F := Finset.mem_powerset.mp hT
  have htC : T ⊆ C := ht.trans Finset.sdiff_subset
  have hdsub : (C \ T) \ D = F \ T := by
    ext a
    simp only [F, Finset.mem_sdiff]
    tauto
  let w : ℚ[X] := X ^ D.card * (X ^ (F \ T).card * (1 - X) ^ T.card)
  calc
    _ = ∑ _ ∈ facesOfType T, w := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨z, _, rfl, _⟩ := mem_faces.mp hS
      have hshift := Finset.card_sdiff_add_card_eq_card (hcomp ht)
      rw [hdsub] at hshift
      have hcodim := Finset.card_sdiff_add_card_eq_card htC
      have hp : (C \ T).card = D.card + (F \ T).card := by omega
      have he : Fintype.card B - (C \ T).card = T.card := by omega
      rw [P1FCP.pf_card, he, hp, pow_add]
      exact mul_assoc _ _ _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcount ht]
      dsimp only [w, F]
      ring

private theorem family_weight (hirr : IsIrreducible M) (m : ℕ) (hm : 1 ≤ m)
    (ρ : Λ → ℕ) (hρ : IsLabOrd cs κ m ρ) {Fam : Finset Λ → Prop}
    (hFam : ∀ C, Fam C → IsCl κ m C) : P1EQC.EQC cs κ m ρ Fam := by
  classical
  intro C hFamC u
  have hC := hFam C hFamC
  let D := Dset κ m ρ C
  let G := P1C53B.WF cs κ D
  let : Fintype W := Fintype.ofFinite W
  let block := P1BLK.parkBlock cs κ D C
  let blocks := (Finset.univ : Finset W).image block
  let fixed (b : Finset Face) := b.filter (fun S => S.image (P1BLK.actVtx cs u) = S)
  let weight (S : Face) : ℚ[X] := X ^ S.card * (1 - X) ^ (Fintype.card B - S.card)
  let blockWeight (b : Finset Face) := ∑ S ∈ fixed b, weight S
  have hD : D ⊆ C := fun _ h => (P1FCP.mem_filter_any.mp h).1
  have hG := P1BLK.unitProof_P1BLK.1 B W M cs hirr κ m hm ρ hρ C D hC (Finset.Subset.refl D) hD
  have hGnonempty : G.Nonempty := by
    refine ⟨1, ?_⟩
    change (1 : W) ∈ (↑(P1C53B.WF cs κ D) : Set W)
    rw [hG]
    exact (P1BLK.stdPar cs κ C (C \ D)).one_mem
  obtain ⟨_, _, hpart, hcoset, hact, _, hcox, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hirr κ m hm ρ hρ
  have hunion : fixed (P1EQC.blocksOf cs κ D C) = blocks.biUnion fixed := by
    ext S
    simp only [fixed, blocks, P1EQC.blocksOf, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    change ((∃ v : W, S ∈ block v) ∧ _) ↔ _
    aesop
  have hdis : (↑blocks : Set (Finset Face)).PairwiseDisjoint fixed := by
    intro b hb b' hb' hne
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    apply Finset.disjoint_left.mpr
    intro S hS hS'
    exact hne (hpart C C v v' S hC hC (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS').1).2
  have hweight (v : W) :
      blockWeight (block v) = (X : ℚ[X]) ^ D.card *
        (if v⁻¹ * u * v ∈ G then P1EQC.coxW cs κ D C (v⁻¹ * u * v) else 0) := by
    by_cases hx : v⁻¹ * u * v ∈ G
    · rw [ite_eq_left hx]
      obtain ⟨φ, _, _, horder, _, hcoord⟩ := hcox C v hC
      exact fixed_block_weight κ C D v u hD hC.2 hG hx φ horder hcoord
    · rw [ite_eq_right hx, mul_zero]
      apply Finset.sum_eq_zero
      intro S hS
      obtain ⟨hS, hfix⟩ := Finset.mem_filter.mp hS
      have hS' : S ∈ P1BLK.parkBlock cs κ D C (u * v) := by
        rw [hact C v u hC]
        refine P1FCP.mem_image_any.mpr ⟨S, hS, ?_⟩
        refine Eq.trans ?_ hfix
        ext a
        simp only [P1FCP.mem_image_any]
      have he := (hpart C C v (u * v) S hC hC hS hS').2
      exact (hx (by simpa only [mul_assoc] using (hcoset C v (u * v) hC).1 he)).elim
  change (∑ S ∈ fixed (P1EQC.blocksOf cs κ D C), weight S) = _
  calc
    _ = ∑ b ∈ blocks, blockWeight b := by
      rw [hunion, Finset.sum_biUnion hdis]
    _ = Polynomial.C (1 / (G.card : ℚ)) * ∑ v : W, blockWeight (block v) :=
      coset_average G hGnonempty block (fun v z => hcoset C v z hC) blockWeight
    _ = _ := by
      simp only [hweight, ← Finset.mul_sum, P1EQC.indCox]
      exact mul_left_comm _ _ _

end

end HXP1EQCAux

theorem P1EQC.unitProof_P1EQC : P1EQC.UNIT_P1EQC := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  refine ⟨HXP1EQCAux.family_weight χ hirr m hm ρ hρ (fun _ h => h), ?_⟩
  apply HXP1EQCAux.family_weight (P1T51B.swapC χ) hirr m hm ρ' hρ'
  rintro C ⟨A, ⟨hA, _⟩, rfl⟩
  have h := (HXP1T51BAux.halfStep_cluster_iff χ hm (HXP1T51BAux.P1MIN3.cl_sub_labels hA)).2 hA
  convert h using 2
