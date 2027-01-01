/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t51brs
public import Library.StepsL3s.Shend
public import Library.Steps.P1shle

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C43

open F1 F16 FUSS P1OF SHL

attribute [local instance] FUSS.FussVtx.linearOrder

/-- an injective rank `σ` on `W` with `ℓ(z) < ℓ(z') → σ z < σ z'`. -/
def IsSheetOrd {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (σ : W → ℕ) : Prop :=
  Function.Injective σ ∧ ∀ z z' : W, cs.length z < cs.length z' → σ z < σ z'

/-- `(C, z) < (C', z')` iff
`C = C'` or `C` comes before `C'` in LEX, `σ z ≤ σ z'`, and the pairs differ. -/
def ProdLt {B W : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (σ : W → ℕ) (p q : Finset ((B →₀ ℝ) × ℕ) × W) : Prop :=
  (p.1 = q.1 ∨ lexLt ρ p.1 q.1) ∧ σ p.2 ≤ σ q.2 ∧ p ≠ q

/-- for `i < N` the pairs `(Cs i, zs i)` run through all
pairs (an `m`-cluster, an element of `W`), each once, and no later pair is strictly below an earlier one. -/
def IsProdList {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (σ : W → ℕ) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ))
    (zs : ℕ → W) : Prop :=
  (∀ i < N, IsCl χ m (Cs i)) ∧
  (∀ C z, IsCl χ m C → ∃ i < N, Cs i = C ∧ zs i = z) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → zs i = zs j → i = j) ∧
  ∀ i j, i < j → j < N → ¬ ProdLt ρ σ (Cs j, zs j) (Cs i, zs i)

/-- the pairs `(Cs i, ws i)` run through all pairs (an `m`-cluster of positive labels,
an element of `W`), each once, and no later pair is strictly below an earlier one in the product of LEX of the exchanged
colouring (label order `ρ'`) on `HC` and the sheet key `σ(w c_K)`. -/
def IsPosProdList {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (σ : W → ℕ) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ))
    (ws : ℕ → W) : Prop :=
  (∀ i < N, IsCl χ m (Cs i) ∧ ∀ a ∈ Cs i, a.1 ∈ positiveRoots cs) ∧
  (∀ C w, IsCl χ m C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) → ∃ i < N, Cs i = C ∧ ws i = w) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → ws i = ws j → i = j) ∧
  ∀ i j, i < j → j < N →
    ¬ ProdLt ρ' (fun w => σ (w * χ.prod false)) ((Cs j).image (P1T51B.H χ m), ws j) ((Cs i).image (P1T51B.H χ m), ws i)

open Classical in
/-- **Corollary 4.3, the full parking complex.** -/
def C43F : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ σ : W → ℕ, IsSheetOrd cs σ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsProdList cs χ m ρ σ N Cs zs →
        IsShelling (cpfL cs χ m) N (fun i => pf χ (Cs i) (zs i)) ∧
        (∀ i < N, (pf χ (Cs i) (zs i)).card = Fintype.card B ∧
            ∀ S, S ⊆ pf χ (Cs i) (zs i) →
              ((S ∈ cpfL cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (zs j)) ↔
                pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i) ⊆ S))

open Classical in
/-- **Corollary 4.3, the positive part** (sheet key `ℓ(w c_K)`, LEX of the exchanged colouring on `HC`, restriction faces
`[T^+(C, w), w]`). -/
def C43P : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ,
      IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∀ σ : W → ℕ, IsSheetOrd cs σ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W), IsPosProdList cs χ m ρ' σ N Cs ws →
        IsShelling (P1T51B.cpfPos cs χ m) N (fun i => pf χ (Cs i) (ws i)) ∧
        (∀ i < N, (pf χ (Cs i) (ws i)).card = Fintype.card B ∧
            ∀ S, S ⊆ pf χ (Cs i) (ws i) →
              ((S ∈ P1T51B.cpfPos cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (ws j)) ↔
                pf χ ((Cs i).filter fun a => P1T51B.H χ m a ∈
                    Tset cs (P1T51B.swapC χ) m ρ' ((Cs i).image (P1T51B.H χ m)) (ws i * χ.prod false)) (ws i) ⊆ S))

open Classical in
/-- **Corollary 4.3, last sentence**: for every nonempty initial segment `Γ` of the `m`-clusters in LEX, the facets `[C, z]`,
`C ∈ Γ`, `z ∈ W`, generate a `W`-invariant shellable subcomplex of dimension `n - 1`. -/
def C43S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ Γ : Finset (Finset ((B →₀ ℝ) × ℕ)), Γ.Nonempty → (∀ C ∈ Γ, IsCl χ m C) →
        (∀ C ∈ Γ, ∀ C', IsCl χ m C' → lexLt ρ C' C → C' ∈ Γ) →
        letI : Fintype W := Fintype.ofFinite W
        let K : Finset (Finset (FussVtx B)) := (Γ ×ˢ (Finset.univ : Finset W)).biUnion fun p => (pf χ p.1 p.2).powerset
        (∀ S ∈ K, ∀ w : W,
            S.image (fun x : FussVtx B =>
              (⟨x.root, x.colour, CoxeterSystem.geometricRepresentation cs w x.pt⟩ : FussVtx B)) ∈ K) ∧
          Shellable K ∧ dim K + 1 = (Fintype.card B : ℤ)

/-- Corollary 4.3 (the three sentences). -/
def UNIT_P1C43 : Prop := C43F ∧ C43P ∧ C43S

end P1C43

namespace HXP1C43Aux

open F1 F16 FUSS P1OF P1C43 P1T51B SHL

attribute [local instance] FUSS.FussVtx.linearOrder

set_option maxHeartbeats 800000

private theorem shelling_of_intervals {V : Type} [LinearOrder V]
    {K : Finset (Finset V)} {n N : ℕ} {Fc R : ℕ → Finset V} (hK : IsComplex K)
    (hrows : ∀ i < N, (Fc i).card = n ∧ R i ⊆ Fc i ∧ ∀ S, S ⊆ Fc i →
      ((S ∈ K ∧ ∀ j < i, ¬ S ⊆ Fc j) ↔ R i ⊆ S))
    (hcover : ∀ S ∈ K, ∃ i < N, S ⊆ Fc i) :
    IsShelling K N Fc := by
  have facet (i : ℕ) (hi : i < N) :=
    ((hrows i hi).2.2 (Fc i) (Finset.Subset.rfl)).2 (hrows i hi).2.1
  have cover (S : Finset V) : S ∈ K ↔ ∃ i < N, S ⊆ Fc i :=
    ⟨hcover S, fun ⟨i, hi, hS⟩ => hK.2 _ (facet i hi).1 _ hS⟩
  have hd := (HXSHCMAux.interval_shellable V K n hK ⟨N, Fc, R, hrows, hcover⟩).2
  have card (i : ℕ) (hi : i < N) : ((Fc i).card : ℤ) = dim K + 1 := by
    rw [(hrows i hi).1, hd]
  have distinct (i j : ℕ) (hij : i < j) (hj : j < N) : Fc i ≠ Fc j :=
    fun e => (facet j hj).2 i hij (by rw [e])
  apply (P1SHLE.unitProof_P1SHLE V K N Fc hK cover card distinct).2
  intro i hi
  obtain ⟨_, hRi, row⟩ := hrows i hi
  refine ⟨R i, hRi, ((row _ hRi).2 Finset.Subset.rfl).2, ?_⟩
  exact fun S hS hnew => (row S hS).1 ⟨hK.2 _ (facet i hi).1 _ hS, hnew⟩

section Frame

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Λ" => (B →₀ ℝ) × ℕ

/-- A face containing the restriction labels has a least cluster and a shortest sheet. -/
private theorem least_coordinates (χ : Bicolouring cs) (hirr : IsIrreducible M)
    {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C D f : Finset Λ} (hC : IsCl χ m C) (hD : IsCl χ m D) (hf : f ⊆ C)
    {z u : W} (hT : Tset cs χ m ρ C z ⊆ f) (hsub : pf χ f z ⊆ pf χ D u) :
    (C = D ∨ lexLt ρ C D) ∧ (u = z ∨ cs.length z < cs.length u) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
  obtain ⟨hfirst, hpos⟩ := (HXP1T51BAux.restriction_criterion χ hirr hm hρ hC hf z).2 hT
  obtain ⟨hfD, hagree⟩ := (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f D z u).1 hsub
  refine ⟨?_, HXFUSS.coset_min Q ((lamL χ) '' (↑f : Set Λ)) z ?_ u ?_⟩
  · by_cases e : C = D
    · exact Or.inl e
    · exact Or.inr (hfirst.2.2 D hD hfD (Ne.symm e))
  · exact fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩
  · rintro x ⟨a, ha, rfl⟩
    exact hagree a ha

/-- If the restriction labels are absent, changing one coordinate gives an earlier containing facet. -/
private theorem smaller_coordinate (χ : Bicolouring cs) (hirr : IsIrreducible M)
    {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C A f : Finset Λ} (hC : IsCl χ m C) (hf : f ⊆ C)
    (hA : IsFirst χ m ρ A f) (z : W) (hT : ¬ Tset cs χ m ρ C z ⊆ f) :
    lexLt ρ A C ∨ ∃ u, cs.length u < cs.length z ∧ pf χ f z ⊆ pf χ C u := by
  classical
  by_cases e : C = A
  · right
    let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
    have hneg : ¬ ∀ r ∈ PhiP cs χ f,
        CoxeterSystem.geometricRepresentation cs z r ∈ positiveRoots cs :=
      fun hpos => hT ((HXP1T51BAux.restriction_criterion χ hirr hm hρ hC hf z).1
        ⟨e.symm ▸ hA, hpos⟩)
    push Not at hneg
    obtain ⟨r, hr, hn⟩ := hneg
    refine ⟨z * rootRefl cs r, HXFUSS.shorter Q z hr.1 hn, ?_⟩
    apply (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ _ _ _ _).2
    refine ⟨hf, fun a ha => ?_⟩
    change HXRF.grp Q (z * rootRefl cs r) (lamL χ a) = HXRF.grp Q z (lamL χ a)
    rw [HXFUSS.grp_mul Q, HXFUSS.refl_fix Q hr.1 (hr.2 a ha)]
  · exact Or.inl (hA.2.2 C hC hf e)

/-- The restriction labels detect first occurrence in any product-order listing in the current frame. -/
private theorem frame_new_iff (χ : Bicolouring cs) (hirr : IsIrreducible M)
    {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {σ : W → ℕ} (hσ : IsSheetOrd cs σ)
    {N : ℕ} {Cs : ℕ → Finset Λ} {zs : ℕ → W}
    (hCs : ∀ j < N, IsCl χ m (Cs j))
    (horder : ∀ i j, i < j → j < N → ¬ ProdLt ρ σ (Cs j, zs j) (Cs i, zs i))
    {i : ℕ} (hi : i < N) {f : Finset Λ} (hf : f ⊆ Cs i)
    (hfirst : ∃ j < N, IsFirst χ m ρ (Cs j) f ∧ zs j = zs i)
    (hsheets : ∀ u, ∃ j < N, Cs j = Cs i ∧ zs j = u)
    (huniq : ∀ j < N, Cs j = Cs i → zs j = zs i → j = i) :
    (∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j)) ↔ Tset cs χ m ρ (Cs i) (zs i) ⊆ f := by
  classical
  have precedes (j : ℕ) (hj : j < N) (h : ProdLt ρ σ (Cs j, zs j) (Cs i, zs i)) : j < i := by
    rcases lt_trichotomy j i with hji | e | hij
    · exact hji
    · subst j
      exact (h.2.2 rfl).elim
    · exact (horder i j hij hj h).elim
  constructor
  · intro hnew
    by_contra hT
    obtain ⟨j, hj, hA, hz⟩ := hfirst
    rcases smaller_coordinate χ hirr hm hρ (hCs i hi) hf hA (zs i) hT with hlex | ⟨u, hu, hsub⟩
    · have hne : (Cs j, zs j) ≠ (Cs i, zs i) := by
        intro e
        have hc : Cs j = Cs i := congrArg Prod.fst e
        rw [hc] at hlex
        exact HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlex hlex
      have hji := precedes j hj ⟨Or.inr hlex, by rw [hz], hne⟩
      apply hnew j hji
      rw [hz]
      exact (P1FCP.pf_sub_iff χ _ _ _).2 hA.2.1
    · obtain ⟨k, hk, hCk, hzk⟩ := hsheets u
      have hsu := hσ.2 u (zs i) hu
      have hki := precedes k hk ⟨Or.inl hCk, by rw [hzk]; exact hsu.le, fun e =>
        (ne_of_lt hu) (congrArg cs.length (hzk.symm.trans (congrArg Prod.snd e)))⟩
      apply hnew k hki
      rwa [hCk, hzk]
  · intro hT j hji hsub
    have hj := hji.trans hi
    obtain ⟨hCl, hz⟩ := least_coordinates χ hirr hm hρ (hCs i hi) (hCs j hj) hf hT hsub
    have hne : (Cs i, zs i) ≠ (Cs j, zs j) := fun e =>
      (ne_of_lt hji) (huniq j hj (congrArg Prod.fst e.symm) (congrArg Prod.snd e.symm))
    apply horder j i hji hi ⟨hCl, ?_, hne⟩
    rcases hz with e | hs
    · rw [e]
    · exact (hσ.2 _ _ hs).le

end Frame

theorem full_product_shelling : C43F := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ σ hσ N Cs zs hL
  let R (i : ℕ) := pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i)
  have rows (i : ℕ) (hi : i < N) : (pf χ (Cs i) (zs i)).card = Fintype.card B ∧
      R i ⊆ pf χ (Cs i) (zs i) ∧ ∀ S, S ⊆ pf χ (Cs i) (zs i) →
      ((S ∈ cpfL cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (zs j)) ↔ R i ⊆ S) := by
    have hC := hL.1 i hi
    refine ⟨(P1FCP.pf_card χ _ _).trans hC.2, (P1FCP.pf_sub_iff χ _ _ _).2
      (P1FCP.Tset_sub cs χ m ρ _ _), ?_⟩
    intro S hS
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ _ _ S hS
    have hfΓ := P1FCP.gammaP_sub χ m hC.1 hf
    have hmem : pf χ f (zs i) ∈ cpfL cs χ m := by
      simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
      exact ⟨f, zs i, hfΓ, rfl⟩
    have first : ∃ j < N, IsFirst χ m ρ (Cs j) f ∧ zs j = zs i := by
      obtain ⟨A, hA⟩ := HXP1T51BAux.first_cluster χ hirr hm hρ hfΓ
      obtain ⟨j, hj, hc, hz⟩ := hL.2.1 A (zs i) hA.1
      exact ⟨j, hj, hc.symm ▸ hA, hz⟩
    have hnew := frame_new_iff χ hirr hm hρ hσ hL.1 hL.2.2.2 hi hf first
      (fun u => hL.2.1 (Cs i) u hC) (fun j hj => hL.2.2.1 j hj i hi)
    exact ⟨fun h => (P1FCP.pf_sub_iff χ _ _ _).2 (hnew.1 h.2),
      fun h => ⟨hmem, hnew.2 ((P1FCP.pf_sub_iff χ _ _ _).1 h)⟩⟩
  have cover (S : Finset (FussVtx B)) (hS : S ∈ cpfL cs χ m) :
      ∃ i < N, S ⊆ pf χ (Cs i) (zs i) := by
    unfold cpfL at hS
    obtain ⟨⟨f, z⟩, h, rfl⟩ := P1FCP.mem_image_any.mp hS
    obtain ⟨C, hC⟩ := HXP1T51BAux.first_cluster χ hirr hm hρ (Finset.mem_product.mp h).1
    obtain ⟨i, hi, hc, hz⟩ := hL.2.1 C z hC.1
    refine ⟨i, hi, ?_⟩
    rw [hc, hz]
    exact (P1FCP.pf_sub_iff χ _ _ _).2 hC.2.1
  exact ⟨shelling_of_intervals (P1FCP.cpfL_isComplex cs χ m) rows cover,
    fun i hi => ⟨(rows i hi).1, (rows i hi).2.2⟩⟩

theorem positive_product_shelling : C43P := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ σ hσ N Cs ws hL
  let Ds (i : ℕ) := (Cs i).image (H χ m)
  let zs (i : ℕ) := ws i * χ.prod false
  let T (i : ℕ) := Tset cs (swapC χ) m ρ (Ds i) (zs i)
  let R (i : ℕ) := (Cs i).filter fun a => H χ m a ∈ T i
  have labels (i : ℕ) (hi : i < N) :=
    HXP1T51BAux.P1MIN3.cl_sub_labels (hL.1 i hi).1
  have cl (i : ℕ) (hi : i < N) : IsCl (swapC χ) m (Ds i) :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm (labels i hi)).2 (hL.1 i hi).1
  have order (i j : ℕ) (hij : i < j) (hj : j < N) : ¬ ProdLt ρ σ (Ds j, zs j) (Ds i, zs i) := by
    intro h
    have h' : ProdLt ρ (fun w : W => σ (w * χ.prod false)) (Ds j, ws j) (Ds i, ws i) := by
      refine ⟨h.1, h.2.1, fun e => ?_⟩
      have he := congrArg (fun p : Finset ((B →₀ ℝ) × ℕ) × W =>
        (p.1, p.2 * χ.prod false)) e
      exact h.2.2 he
    apply hL.2.2.2 i j hij hj
    unfold Ds at h'
    convert h' using 4
  have unique (i j : ℕ) (hi : i < N) (hj : j < N) (hD : Ds j = Ds i) (hz : zs j = zs i) : j = i := by
    apply hL.2.2.1 j hj i hi
    · refine le_antisymm ((HXP1T51BAux.halfStep_image_subset χ hm (labels j hj) (labels i hi)).1 ?_)
        ((HXP1T51BAux.halfStep_image_subset χ hm (labels i hi) (labels j hj)).1 ?_)
      · change Ds j ⊆ Ds i
        rw [hD]
      · change Ds i ⊆ Ds j
        rw [hD]
    · exact mul_right_cancel hz
  have rows (i : ℕ) (hi : i < N) : (pf χ (Cs i) (ws i)).card = Fintype.card B ∧
      pf χ (R i) (ws i) ⊆ pf χ (Cs i) (ws i) ∧ ∀ S, S ⊆ pf χ (Cs i) (ws i) →
      ((S ∈ cpfPos cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (ws j)) ↔ pf χ (R i) (ws i) ⊆ S) := by
    obtain ⟨hC, hp⟩ := hL.1 i hi
    refine ⟨(P1FCP.pf_card χ _ _).trans hC.2, (P1FCP.pf_sub_iff χ _ _ _).2 (Finset.filter_subset _ _), ?_⟩
    intro S hS
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ _ _ S hS
    have hfΓ := P1FCP.gammaP_sub χ m hC.1 hf
    have hpf : ∀ a ∈ f, a.1 ∈ positiveRoots cs := fun a ha => hp a (hf ha)
    have hmem := (HXP1T51BAux.mem_cpfPos_iff χ (m := m)).2 ⟨f, ws i, hfΓ, hpf, rfl⟩
    have first : ∃ j < N, IsFirst (swapC χ) m ρ (Ds j) (f.image (H χ m)) ∧ zs j = zs i := by
      obtain ⟨A, hA, hpA, _, hfirst⟩ := HXP1T51BAux.firstPositiveLift χ hirr hm hρ hfΓ hpf
      obtain ⟨j, hj, hc, hw⟩ := hL.2.1 A (ws i) hA hpA
      refine ⟨j, hj, ?_, congrArg (fun w => w * χ.prod false) hw⟩
      simpa only [Ds, hc] using hfirst
    have sheets (u : W) : ∃ j < N, Ds j = Ds i ∧ zs j = u := by
      obtain ⟨j, hj, hc, hw⟩ := hL.2.1 (Cs i) (u * (χ.prod false)⁻¹) hC hp
      exact ⟨j, hj, congrArg (fun C => C.image (H χ m)) hc, by simp [zs, hw, mul_assoc]⟩
    have tr (j : ℕ) (hj : j < i) :
        pf χ f (ws i) ⊆ pf χ (Cs j) (ws j) ↔
        pf (swapC χ) (f.image (H χ m)) (zs i) ⊆ pf (swapC χ) (Ds j) (zs j) :=
      HXP1T51BAux.transported_subset χ hm (hf.trans (labels i hi)) (labels j (hj.trans hi)) hpf _ _
    have pull : R i ⊆ f ↔ T i ⊆ f.image (H χ m) := by
      have ht : T i ⊆ Ds i := P1FCP.Tset_sub cs _ _ _ _ _
      constructor
      · intro hs a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (ht ha)
        exact Finset.mem_image_of_mem _ (hs (Finset.mem_filter.mpr ⟨hb, ha⟩))
      · intro hs a ha
        obtain ⟨haC, haT⟩ := Finset.mem_filter.mp ha
        obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (hs haT)
        exact HXP1T51BAux.halfStep_injOn χ hm (labels i hi (hf hb)) (labels i hi haC) he ▸ hb
    have hnew :
        (∀ j < i, ¬ pf χ f (ws i) ⊆ pf χ (Cs j) (ws j)) ↔ R i ⊆ f := by
      calc
        _ ↔ ∀ j < i, ¬ pf (swapC χ) (f.image (H χ m)) (zs i) ⊆ pf (swapC χ) (Ds j) (zs j) :=
          ⟨fun h j hj hsub => h j hj ((tr j hj).2 hsub), fun h j hj hsub => h j hj ((tr j hj).1 hsub)⟩
        _ ↔ T i ⊆ f.image (H χ m) :=
          frame_new_iff (swapC χ) hirr hm hρ hσ cl order hi (Finset.image_subset_image hf)
            first sheets (fun j hj => unique i j hi hj)
        _ ↔ R i ⊆ f := pull.symm
    rw [P1FCP.pf_sub_iff]
    exact ⟨fun h => hnew.1 h.2, fun h => ⟨hmem, hnew.2 h⟩⟩
  have cover (S : Finset (FussVtx B)) (hS : S ∈ cpfPos cs χ m) :
      ∃ i < N, S ⊆ pf χ (Cs i) (ws i) := by
    obtain ⟨f, w, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hS
    obtain ⟨C, hC, hpC, hfC, _⟩ := HXP1T51BAux.firstPositiveLift χ hirr hm hρ hf hp
    obtain ⟨i, hi, hc, hw⟩ := hL.2.1 C w hC hpC
    refine ⟨i, hi, ?_⟩
    rw [hc, hw]
    exact (P1FCP.pf_sub_iff χ _ _ _).2 hfC
  have hK : IsComplex (cpfPos cs χ m) := by
    constructor
    · apply (HXP1T51BAux.mem_cpfPos_iff χ).2
      exact ⟨∅, 1, by simp [gammaP], by simp, by simp [pf]⟩
    · intro S hS U hUS
      obtain ⟨f, w, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hS
      obtain ⟨g, hg, rfl⟩ := P1FCP.sub_pf χ f w U hUS
      exact (HXP1T51BAux.mem_cpfPos_iff χ).2 ⟨g, w, P1FCP.gammaP_sub χ m hf hg, fun a ha => hp a (hg ha), rfl⟩
  exact ⟨shelling_of_intervals hK rows cover, fun i hi => ⟨(rows i hi).1, (rows i hi).2.2⟩⟩

theorem initial_segment_shelling : C43S := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ Γ hΓ hcl hinit
  let _ : Fintype W := Fintype.ofFinite W
  let K : Finset (Finset (FussVtx B)) :=
    (Γ ×ˢ (Finset.univ : Finset W)).biUnion fun p => (pf χ p.1 p.2).powerset
  change (∀ S ∈ K, ∀ w : W, S.image (P1FCP.tk cs w) ∈ K) ∧
    Shellable K ∧ dim K + 1 = (Fintype.card B : ℤ)
  let I := (↥Γ) × W
  let F (p : I) := pf χ p.1.1 p.2
  let R (p : I) := pf χ (Tset cs χ m ρ p.1.1 p.2) p.2
  let key (p : I) : List ℕ ×ₗ ℕ := toLex ((p.1.1.image ρ).sort (· ≤ ·), cs.length p.2)
  have memK (S : Finset (FussVtx B)) : S ∈ K ↔ ∃ p : I, S ⊆ F p := by
    simp only [K, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_powerset]
    exact ⟨fun ⟨⟨C, z⟩, hC, hs⟩ => ⟨(⟨C, hC⟩, z), hs⟩, fun ⟨p, hs⟩ => ⟨(p.1.1, p.2), p.1.2, hs⟩⟩
  have hK : IsComplex K := by
    obtain ⟨C, hC⟩ := hΓ
    refine ⟨(memK _).2 ⟨(⟨C, hC⟩, 1), Finset.empty_subset _⟩, ?_⟩
    intro S hS U hUS
    obtain ⟨p, hp⟩ := (memK S).1 hS
    exact (memK U).2 ⟨p, hUS.trans hp⟩
  have lex_key {p q : I} (h : lexLt ρ p.1.1 q.1.1) : key p < key q :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (List.lex_lt.1 h))
  have length_key {p q : I} (hC : p.1.1 = q.1.1) (h : cs.length p.2 < cs.length q.2) : key p < key q :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hC], h⟩)
  have iv : IvShell K (Fintype.card B) := by
    apply P1MK.shell_of_key K hK _ F R key
    · exact fun p => (P1FCP.pf_card χ _ _).trans (hcl p.1.1 p.1.2).2
    · exact fun p => (memK _).2 ⟨p, Finset.Subset.rfl⟩
    · exact fun p => (P1FCP.pf_sub_iff χ _ _ _).2 (P1FCP.Tset_sub cs χ m ρ _ _)
    · exact fun S => (memK S).1
    · intro p S hS hR
      obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ _ _ S hS
      have hC := hcl p.1.1 p.1.2
      obtain ⟨A, hA⟩ := HXP1T51BAux.first_cluster χ hirr hm hρ (P1FCP.gammaP_sub χ m hC.1 hf)
      have hT : ¬ Tset cs χ m ρ p.1.1 p.2 ⊆ f :=
        fun h => hR ((P1FCP.pf_sub_iff χ _ _ _).2 h)
      rcases smaller_coordinate χ hirr hm hρ hC hf hA p.2 hT with hlex | ⟨u, hu, hsub⟩
      · let q : I := (⟨A, hinit p.1.1 p.1.2 A hA.1 hlex⟩, p.2)
        exact ⟨q, lex_key hlex, (P1FCP.pf_sub_iff χ _ _ _).2 hA.2.1⟩
      · let q : I := (p.1, u)
        exact ⟨q, length_key rfl hu, hsub⟩
    · intro p S hS hR q hq
      obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ _ _ S hS
      have hT := (P1FCP.pf_sub_iff χ (Tset cs χ m ρ p.1.1 p.2) f p.2).1 hR
      obtain ⟨hC, hz⟩ := least_coordinates χ hirr hm hρ (hcl p.1.1 p.1.2)
        (hcl q.1.1 q.1.2) hf hT hq
      rcases hC with e | h
      · rcases hz with hw | hw
        · exact Or.inl (Prod.ext (Subtype.ext e.symm) hw)
        · exact Or.inr (length_key e hw)
      · exact Or.inr (lex_key h)
  have sh := HXSHCMAux.interval_shellable (FussVtx B) K (Fintype.card B) hK iv
  refine ⟨?_, sh.1, sh.2.symm⟩
  intro S hS w
  obtain ⟨p, hp⟩ := (memK S).1 hS
  refine (memK _).2 ⟨(p.1, w * p.2), ?_⟩
  change S.image (P1FCP.tk cs w) ⊆ pf χ p.1.1 (w * p.2)
  rw [P1FCP.pf_mul]
  exact Finset.image_subset_image hp

end HXP1C43Aux

theorem P1C43.unitProof_P1C43 : P1C43.UNIT_P1C43 := by
  exact ⟨HXP1C43Aux.full_product_shelling, HXP1C43Aux.positive_product_shelling,
    HXP1C43Aux.initial_segment_shelling⟩
