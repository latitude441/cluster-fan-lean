/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1hom
public import Library.Steps.P1blc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP43

open F1 F16 FUSS P1OF

/-- Corollary 4.3 for one family `(κ, ρ, Fam)` with its `t`: in every basis of the top cycles there are `t^n` vectors, and the
matrix of every `w` has trace `det(w) t^{dim Fix(w)}`. -/
def TRC {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (t : ℤ) : Prop :=
  ∀ (k : ℕ) (β : Fin k → Finset (FussVtx B) → ℚ),
    (∀ i, P1HOM.IsTopCyc cs κ m ρ Fam (β i)) → LinearIndependent ℚ β →
    (∀ z, P1HOM.IsTopCyc cs κ m ρ Fam z → z ∈ Submodule.span ℚ (Set.range β)) →
      (k : ℤ) = t ^ Fintype.card B ∧
      ∀ (w : W) (A : Matrix (Fin k) (Fin k) ℚ), (∀ j, P1HOM.actCh cs w (β j) = ∑ i, A i j • β i) →
        A.trace = (-1 : ℚ) ^ cs.length w * (t : ℚ) ^
          Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))

/-- **Corollary 4.3** (the ordinary character), both parking complexes, relative to the cited `HKZ`. -/
def UNIT_CAP43 : Prop :=
  P1FLM.HKZ →
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      TRC cs χ m ρ (IsCl χ m) ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∧
      TRC cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)

end CAP43

namespace HXCAP43Aux

open F1 F16 FUSS P1OF P1HOM
open F16.Glue (geometricRepresentation_one_apply geometricRepresentation_mul_apply)

set_option maxHeartbeats 4000000

private noncomputable abbrev geometricAction {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : MulAction W (B →₀ ℝ) where
  smul g x := CoxeterSystem.geometricRepresentation cs g x
  one_smul := geometricRepresentation_one_apply cs
  mul_smul := geometricRepresentation_mul_apply cs

private theorem fixedSpace_zpowers {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) :
    P1BLC.fixGam cs (Subgroup.zpowers w) =
      LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id) := by
  let := geometricAction cs
  ext x
  change x ∈ (⨅ g : Subgroup.zpowers w,
      LinearMap.ker (CoxeterSystem.geometricRepresentation cs g.val - LinearMap.id)) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  refine ⟨fun h => h ⟨w, Subgroup.mem_zpowers w⟩, ?_⟩
  intro hw g
  have hw' : w ∈ MulAction.stabilizer W x := MulAction.mem_stabilizer_iff.mpr hw
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hw') g.property)

section BlockVectors

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (κ : Bicolouring cs)

local notation "Labels" => Finset ((B →₀ ℝ) × ℕ)
local notation "Chain" => Finset (FussVtx B) → ℚ
local notation "Block" => Finset (Finset (FussVtx B))

private theorem quotient_eq_iff (D : Labels) (u v : W) :
    (QuotientGroup.mk u : W ⧸ Subgroup.closure (↑(P1C53B.WF cs κ D) : Set W)) =
      QuotientGroup.mk v ↔ u⁻¹ * v ∈ P1C53B.WF cs κ D := by
  classical
  let := geometricAction cs
  have hWF (g : W) : g ∈ P1C53B.WF cs κ D ↔ ∀ a ∈ D, g • lamL κ a = lamL κ a := by
    simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
    rfl
  rw [QuotientGroup.eq]
  refine ⟨fun hg => (hWF _).2 ?_, fun hg => Subgroup.subset_closure hg⟩
  intro a ha
  have hle : Subgroup.closure (↑(P1C53B.WF cs κ D) : Set W) ≤
      MulAction.stabilizer W (lamL κ a) :=
    (Subgroup.closure_le _).mpr fun g hg => MulAction.mem_stabilizer_iff.mpr ((hWF g).1 hg a ha)
  exact MulAction.mem_stabilizer_iff.mp (hle hg)

private theorem leadingChain_eq (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Labels) (u v : W)
    (he : (QuotientGroup.mk u :
      W ⧸ Subgroup.closure (↑(P1C53B.WF cs κ (Dset κ m ρ C)) : Set W)) = QuotientGroup.mk v) :
    aB cs κ m ρ C u = aB cs κ m ρ C v := by
  classical
  let D := Dset κ m ρ C
  let G := Subgroup.closure (↑(P1C53B.WF cs κ D) : Set W)
  have mem_translate (x z : W) :
      z ∈ (P1C53B.WF cs κ D).image (fun g => x * g) ↔
        (QuotientGroup.mk x : W ⧸ G) = QuotientGroup.mk z := by
    rw [quotient_eq_iff cs κ D]
    constructor
    · rintro hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      simpa using hg
    · intro hz
      exact Finset.mem_image.mpr ⟨x⁻¹ * z, hz, by simp⟩
  have htranslate : (P1C53B.WF cs κ D).image (fun g => u * g) =
      (P1C53B.WF cs κ D).image (fun g => v * g) := by
    ext z
    rw [mem_translate, mem_translate, he]
  funext S
  unfold aB
  rw [htranslate]

private theorem correctedChain_isTopCycle {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}
    {family : Labels → Prop} {C : Labels} {u : W} {c : Chain}
    (hC : family C) (hc : IsMinCorr cs κ m ρ family C u c)
    (hbd : bdCh cs κ m ρ (aB cs κ m ρ C u + c) = 0) :
    IsTopCyc cs κ m ρ family (aB cs κ m ρ C u + c) := by
  classical
  refine ⟨?_, hbd⟩
  intro S hS
  by_cases h : c S = 0
  · by_contra! hn
    apply hS
    change aB cs κ m ρ C u S + c S = 0
    rw [h, add_zero]
    unfold aB
    exact Finset.sum_eq_zero fun z _ => by simp [hn C z hC]
  · obtain ⟨C', z, hC', _, hSz⟩ := hc.1.1 S h
    exact ⟨C', z, hC', hSz⟩

omit [Fintype B] [Finite W] in
open Classical in
private theorem fixedBlocks_ncard {I : Type} (G : I → Subgroup W)
    (φ : (Σ i : I, W ⧸ G i) → Block) (S : Set Block)
    (hinj : Function.Injective φ) (hrange : Set.range φ = S)
    (hact : ∀ (g : W) (x : Σ i : I, W ⧸ G i),
      φ ⟨x.1, g • x.2⟩ = (φ x).image (fun T => T.image (P1BLK.actVtx cs g)))
    (w : W) :
    ({x : Σ i : I, W ⧸ G i | Sigma.mk x.1 (w • x.2) = x} : Set _).ncard =
      ({T | T ∈ S ∧ P1BLC.FixedBy cs (Subgroup.zpowers w) T} : Set Block).ncard := by
  classical
  let X := {x : Σ i : I, W ⧸ G i | Sigma.mk x.1 (w • x.2) = x}
  have hfixed (x : Σ i : I, W ⧸ G i) :
      P1BLC.FixedBy cs (Subgroup.zpowers w) (φ x) ↔ x ∈ X := by
    constructor
    · intro h
      exact hinj ((hact w x).trans (h w (Subgroup.mem_zpowers w)))
    · intro hx g hg
      have hw : w • x.2 = x.2 :=
        sigma_mk_injective (α := I) (β := fun i => W ⧸ G i) (i := x.1)
          ((show Sigma.mk x.1 (w • x.2) = x from hx).trans (Sigma.eta x).symm)
      have hw' : w ∈ MulAction.stabilizer W x.2 := MulAction.mem_stabilizer_iff.mpr hw
      have he : g • x.2 = x.2 :=
        MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hw') hg)
      rw [← hact g x, he, Sigma.eta]
  have himage : φ '' X = {T | T ∈ S ∧ P1BLC.FixedBy cs (Subgroup.zpowers w) T} := by
    ext T
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hrange ▸ Set.mem_range_self x, (hfixed x).2 hx⟩
    · rintro ⟨hT, h⟩
      rw [← hrange] at hT
      obtain ⟨x, rfl⟩ := hT
      exact ⟨x, (hfixed x).1 h, rfl⟩
  exact (Set.ncard_image_of_injective X hinj).symm.trans (congrArg Set.ncard himage)

end BlockVectors

section Trace

variable {I J V : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddCommGroup V] [Module ℚ V]

private theorem trace_in_two_bases (a : Module.Basis I ℚ V) (b : Module.Basis J ℚ V)
    (T : V →ₗ[ℚ] V) :
    (LinearMap.toMatrix a a T).trace = (LinearMap.toMatrix b b T).trace := by
  classical
  calc
    _ = (LinearMap.toMatrix b a LinearMap.id * LinearMap.toMatrix a b T).trace := by
      rw [← LinearMap.toMatrix_comp a b a, LinearMap.id_comp]
    _ = (LinearMap.toMatrix a b T * LinearMap.toMatrix b a LinearMap.id).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by rw [← LinearMap.toMatrix_comp b a b, LinearMap.comp_id]

private theorem trace_signed_action (b : Module.Basis J ℚ V) (T : V →ₗ[ℚ] V)
    (p : J → J) (s : ℚ) (hT : ∀ i, T (b i) = s • b (p i)) :
    (LinearMap.toMatrix b b T).trace = s * (({i | p i = i} : Set J).ncard : ℚ) := by
  classical
  have hset : (↑(Finset.univ.filter fun i => p i = i) : Set J) = {i | p i = i} := by
    ext i
    simp
  calc
    _ = ∑ i, if p i = i then s else 0 := by
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hT]
      by_cases hi : p i = i <;> simp [hi]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hset, Set.ncard_coe_finset,
        mul_comm]

private theorem trace_of_common_span {k : ℕ} (a : Fin k → V) (b : J → V)
    (ha : LinearIndependent ℚ a) (hb : LinearIndependent ℚ b)
    (hspan : Submodule.span ℚ (Set.range b) = Submodule.span ℚ (Set.range a))
    (L : V →ₗ[ℚ] V) (A : Matrix (Fin k) (Fin k) ℚ)
    (hA : ∀ j, L (a j) = ∑ i, A i j • a i) (p : J → J) (s : ℚ)
    (hLb : ∀ i, L (b i) = s • b (p i)) :
    A.trace = s * (({i | p i = i} : Set J).ncard : ℚ) := by
  classical
  let U := Submodule.span ℚ (Set.range a)
  let aBasis : Module.Basis (Fin k) ℚ U := Module.Basis.span ha
  let bBasis : Module.Basis J ℚ U :=
    (Module.Basis.span hb).map (LinearEquiv.ofEq _ _ hspan)
  have haBasis (i : Fin k) : ((aBasis i : U) : V) = a i :=
    Module.Basis.coe_span_apply ha i
  have hbBasis (i : J) : ((bBasis i : U) : V) = b i := by
    simp only [bBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
      Module.Basis.coe_span_apply]
  let T := Matrix.toLin aBasis aBasis A
  have hT : U.subtype.comp T = L.comp U.subtype := by
    refine aBasis.ext fun j => ?_
    change U.subtype (Matrix.toLin aBasis aBasis A (aBasis j)) = L ((aBasis j : U) : V)
    rw [Matrix.toLin_self, map_sum]
    simp only [map_smul]
    change (∑ i, A i j • ((aBasis i : U) : V)) = L ((aBasis j : U) : V)
    simpa only [haBasis] using (hA j).symm
  have hTb (i : J) : T (bBasis i) = s • bBasis (p i) := by
    apply Subtype.ext
    change (T (bBasis i) : V) = s • ((bBasis (p i) : U) : V)
    have he : (T (bBasis i) : V) = L ((bBasis i : U) : V) :=
      congrArg (fun f : U →ₗ[ℚ] V => f (bBasis i)) hT
    rw [he]
    simpa only [hbBasis] using hLb i
  calc
    A.trace = (LinearMap.toMatrix aBasis aBasis T).trace := by simp [T]
    _ = (LinearMap.toMatrix bBasis bBasis T).trace := trace_in_two_bases aBasis bBasis T
    _ = _ := trace_signed_action bBasis T p s hTb

end Trace

private theorem block_vectors {B W I : Type} [Fintype B] [Group W] [Finite W] [Finite I]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (family : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (C : I → Finset ((B →₀ ℝ) × ℕ)) (hC : Function.Injective C)
    (hfam : ∀ D, family D ↔ D ∈ Set.range C) (hbasis : BAS73 cs κ m ρ family) :
    let G (i : I) := Subgroup.closure (↑(P1C53B.WF cs κ (Dset κ m ρ (C i))) : Set W)
    let J := Σ i : I, W ⧸ G i
    ∃ b : J → Finset (FussVtx B) → ℚ, LinearIndependent ℚ b ∧
      (∀ i, IsTopCyc cs κ m ρ family (b i)) ∧
      (∀ z, IsTopCyc cs κ m ρ family z → z ∈ Submodule.span ℚ (Set.range b)) ∧
      (∀ (w : W) (x : J), actCh cs w (b x) = (-1 : ℚ) ^ cs.length w • b ⟨x.1, w • x.2⟩) := by
  classical
  intro G J
  let Labels := Finset ((B →₀ ℝ) × ℕ)
  let Chain := Finset (FussVtx B) → ℚ
  let := Fintype.ofFinite J
  have hmem (i : I) : family (C i) := (hfam _).2 (Set.mem_range_self i)
  obtain ⟨huniq, _, hbeta⟩ := hbasis
  let c (D : Labels) (u : W) : Chain :=
    if h : family D then (huniq D u h).choose else 0
  have hc (D : Labels) (u : W) (h : family D) : IsMinCorr cs κ m ρ family D u (c D u) := by
    simpa only [c, dite_eq_left h] using (huniq D u h).choose_spec.1
  obtain ⟨hbd, hact, hind, hspan⟩ := hbeta c hc
  let v (D : Labels) (u : W) : Chain := aB cs κ m ρ D u + c D u
  let b (x : J) : Chain := v (C x.1) x.2.out
  have hv (i : I) (u v' : W)
      (he : (QuotientGroup.mk u : W ⧸ G i) = QuotientGroup.mk v') :
      v (C i) u = v (C i) v' := by
    have ha := leadingChain_eq cs κ m ρ (C i) u v' he
    have hcorr (z : Chain) :
        IsCorr cs κ m ρ family (C i) u z ↔ IsCorr cs κ m ρ family (C i) v' z := by
      simp only [IsCorr, ha]
    have hmin : IsMinCorr cs κ m ρ family (C i) u (c (C i) v') :=
      ⟨(hcorr _).2 (hc _ _ (hmem i)).1,
        fun z hz => (hc _ _ (hmem i)).2 z ((hcorr z).1 hz)⟩
    obtain ⟨d, _, hd⟩ := huniq (C i) u (hmem i)
    change aB cs κ m ρ (C i) u + c (C i) u = aB cs κ m ρ (C i) v' + c (C i) v'
    rw [ha, hd _ (hc (C i) u (hmem i)), hd _ hmin]
  have hb_mk (i : I) (u : W) :
      b ⟨i, QuotientGroup.mk u⟩ = v (C i) u :=
    hv i _ _ (QuotientGroup.out_eq' (QuotientGroup.mk u : W ⧸ G i))
  have hb_act (w : W) (x : J) :
      actCh cs w (b x) = (-1 : ℚ) ^ cs.length w • b ⟨x.1, w • x.2⟩ := by
    rw [show actCh cs w (b x) = (-1 : ℚ) ^ cs.length w • v (C x.1) (w * x.2.out)
      from hact (C x.1) x.2.out w (hmem x.1)]
    congr 1
    apply hv x.1
    exact (MulAction.Quotient.mk_smul_out (G x.1) w x.2).trans
      (QuotientGroup.out_eq' (w • x.2)).symm
  have hb_cyc (x : J) : IsTopCyc cs κ m ρ family (b x) :=
    correctedChain_isTopCycle cs κ (hmem x.1) (hc _ _ (hmem x.1)) (hbd _ _ (hmem x.1))
  have hdistinct (x y : J) :
      (C x.1 = C y.1 ∧ x.2.out⁻¹ * y.2.out ∈ P1C53B.WF cs κ (Dset κ m ρ (C x.1))) →
        x = y := by
    rcases x with ⟨i, q⟩
    rcases y with ⟨j, r⟩
    rintro ⟨he, hr⟩
    obtain rfl : i = j := hC he
    apply congrArg (Sigma.mk i)
    simpa only [QuotientGroup.out_eq'] using
      (quotient_eq_iff cs κ (Dset κ m ρ (C i)) q.out r.out).2 hr
  have hb_ind : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro f hf x
    let r (x : J) : Labels × W := (C x.1, x.2.out)
    have hr : Function.Injective r := by
      intro i j h
      have h₂ := congrArg Prod.snd h
      change i.2.out = j.2.out at h₂
      apply hdistinct i j
      exact ⟨congrArg Prod.fst h, by rw [← h₂]; simpa using
        (quotient_eq_iff cs κ (Dset κ m ρ (C i.1)) i.2.out i.2.out).1 rfl⟩
    let f' := Function.extend r f (fun _ => 0)
    have hf' (i : J) : f' (r i) = f i := hr.extend_apply f _ i
    have hzero : ∑ p ∈ Finset.univ.image r, f' p • v p.1 p.2 = 0 := by
      rw [Finset.sum_image (fun i _ j _ h => hr h)]
      simpa only [hf'] using hf
    have hcoeff := hind (Finset.univ.image r) f'
      (fun p hp => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact hmem i.1)
      (fun p hp q hq hne he => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
        exact hne (congrArg r (hdistinct i j he)))
      hzero (r x) (Finset.mem_image_of_mem r (Finset.mem_univ x))
    exact (hf' x).symm.trans hcoeff
  have hb_span (z : Chain) (hz : IsTopCyc cs κ m ρ family z) :
      z ∈ Submodule.span ℚ (Set.range b) := by
    obtain ⟨s, f, hs, rfl⟩ := hspan z hz
    apply Submodule.sum_mem
    intro p hp
    obtain ⟨i, hi⟩ := (hfam _).1 (hs p hp)
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨i, QuotientGroup.mk p.2⟩, by rw [hb_mk, hi]⟩
  exact ⟨b, hb_ind, hb_cyc, hb_span, hb_act⟩

open Classical in
private theorem family_character {B W I : Type} [Fintype B] [Group W] [Finite W] [Finite I]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (family : Finset ((B →₀ ℝ) × ℕ) → Prop) (t : ℤ)
    (C : I → Finset ((B →₀ ℝ) × ℕ)) (hC : Function.Injective C)
    (hfam : ∀ D, family D ↔ D ∈ Set.range C) (hbasis : BAS73 cs κ m ρ family)
    (S : Set (Finset (Finset (FussVtx B))))
    (φ : (Σ i : I, W ⧸ Subgroup.closure (↑(P1C53B.WF cs κ (Dset κ m ρ (C i))) : Set W)) →
      Finset (Finset (FussVtx B)))
    (hφ : Function.Injective φ) (hS : Set.range φ = S)
    (hφact : ∀ (w : W)
      (x : Σ i : I, W ⧸ Subgroup.closure (↑(P1C53B.WF cs κ (Dset κ m ρ (C i))) : Set W)),
        φ ⟨x.1, w • x.2⟩ = (φ x).image (fun U => U.image (P1BLK.actVtx cs w)))
    (hcard : (S.ncard : ℤ) = t ^ Fintype.card B)
    (hfixed : ∀ Γ : Subgroup W,
      (({T | T ∈ S ∧ P1BLC.FixedBy cs Γ T} : Set _).ncard : ℤ) =
        t ^ Module.finrank ℝ (P1BLC.fixGam cs Γ)) :
    CAP43.TRC cs κ m ρ family t := by
  classical
  let Chain := Finset (FussVtx B) → ℚ
  let G (i : I) := Subgroup.closure (↑(P1C53B.WF cs κ (Dset κ m ρ (C i))) : Set W)
  let J := Σ i : I, W ⧸ G i
  let := Fintype.ofFinite J
  let shift (w : W) (x : J) : J := ⟨x.1, w • x.2⟩
  obtain ⟨b, hb_ind, hb_cyc, hb_span, hb_act⟩ :=
    block_vectors cs κ m ρ family C hC hfam hbasis
  intro k β hβ hβind hβspan
  let U := Submodule.span ℚ (Set.range β)
  have hspan_eq : Submodule.span ℚ (Set.range b) = U := by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hβspan _ (hb_cyc i)
    · exact Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hb_span _ (hβ i)
  have hrank : k = Fintype.card J := by
    calc
      k = Module.finrank ℚ (Submodule.span ℚ (Set.range β)) := by
        simpa only [Fintype.card_fin] using (finrank_span_eq_card hβind).symm
      _ = Module.finrank ℚ (Submodule.span ℚ (Set.range b)) :=
        congrArg (fun X : Submodule ℚ Chain => Module.finrank ℚ X) hspan_eq.symm
      _ = Fintype.card J := finrank_span_eq_card hb_ind
  have hsize : k = S.ncard := by
    rw [hrank, ← hS, Set.ncard_range_of_injective hφ, Nat.card_eq_fintype_card]
  refine ⟨by rw [hsize]; exact hcard, ?_⟩
  intro w A hA
  let L : Chain →ₗ[ℚ] Chain :=
    { toFun := actCh cs w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hTrace : A.trace = (-1 : ℚ) ^ cs.length w * (({i | shift w i = i} : Set J).ncard : ℚ) :=
    trace_of_common_span β b hβind hb_ind hspan_eq L A hA (shift w) _ (hb_act w)
  have hn : (({i | shift w i = i} : Set J).ncard : ℤ) =
      t ^ Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w -
        LinearMap.id)) := by
    change (({i : J | Sigma.mk i.1 (w • i.2) = i} : Set J).ncard : ℤ) = _
    rw [fixedBlocks_ncard cs G φ S hφ hS hφact w, ← fixedSpace_zpowers cs w]
    exact hfixed (Subgroup.zpowers w)
  rw [hTrace]
  congr 1
  simpa using congrArg (fun n : ℤ => (n : ℚ)) hn

end HXCAP43Aux

open F1 F16 FUSS P1OF HXCAP43Aux in
theorem CAP43.unitProof_CAP43 : CAP43.UNIT_CAP43 := by
  classical
  intro hkz B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  let := Fintype.ofFinite W
  have basis : P1HOM.THM73 := P1HOM.unitProof_P1HOM.1
  obtain ⟨basisF, basisP⟩ := basis B W M cs hirr χ m hm ρ hρ ρ' hρ'
  have counts : P1BLC.PARK58 := (P1BLC.unitProof_P1BLC.1 hkz).2.2
  obtain ⟨⟨φF, hiF, hrF, haF⟩, ⟨φP, hiP, hrP, haP⟩, nF, nP, nFix⟩ :=
    counts B W M cs hirr χ m hm ρ hρ ρ' hρ'
  let Full := {C : Finset ((B →₀ ℝ) × ℕ) // IsCl χ m C}
  let Positive := {C : Finset ((B →₀ ℝ) × ℕ) //
    IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs}
  let : Finite Full := Finite.of_injective
    (fun C : Full => (⟨C.1, C.2.1⟩ : ↥(gammaP χ m)))
    (fun _ _ h => Subtype.ext (congrArg (fun D : ↥(gammaP χ m) => D.1) h))
  let : Finite Positive := Finite.of_injective
    (fun C : Positive => (⟨C.1, C.2.1⟩ : Full))
    (fun _ _ h => Subtype.ext (congrArg (fun D : Full => D.1) h))
  let HC (C : Positive) := C.1.image (P1T51B.H χ m)
  have hHC : Function.Injective HC := by
    intro C D h
    have hC := HXP1T51BAux.P1MIN3.cl_sub_labels C.2.1
    have hD := HXP1T51BAux.P1MIN3.cl_sub_labels D.2.1
    apply Subtype.ext
    exact le_antisymm ((HXP1T51BAux.halfStep_image_subset χ hm hC hD).1 h.le)
      ((HXP1T51BAux.halfStep_image_subset χ hm hD hC).1 h.ge)
  have hFull (D : Finset ((B →₀ ℝ) × ℕ)) :
      IsCl χ m D ↔ D ∈ Set.range (fun C : Full => C.1) :=
    ⟨fun h => ⟨⟨D, h⟩, rfl⟩, by rintro ⟨C, rfl⟩; exact C.2⟩
  have hPositive (D : Finset ((B →₀ ℝ) × ℕ)) :
      P1HOM.Fam χ m D ↔ D ∈ Set.range HC := by
    constructor
    · rintro ⟨C, hC, rfl⟩
      refine ⟨⟨C, hC⟩, ?_⟩
      ext a
      simp only [HC, P1FCP.mem_image_any]
    · rintro ⟨C, rfl⟩
      refine ⟨C.1, C.2, ?_⟩
      ext a
      simp only [HC, P1FCP.mem_image_any]
  exact ⟨family_character cs χ m ρ (IsCl χ m) _ (fun C : Full => C.1) Subtype.val_injective
      hFull basisF _ φF hiF hrF haF nF (fun Γ => (nFix Γ).1),
    family_character cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) _ HC hHC hPositive
      basisP _ φP hiP hrP haP nP (fun Γ => (nFix Γ).2)⟩
