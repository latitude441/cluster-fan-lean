/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.M5b
public import Library.Base001.Basic
public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.Steps.P1fc1p
public import Library.StepsTwo.R2a1
public import Library.Steps.P1c75ars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C75B

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- **Corollary 7.5 (b) of the earlier paper on shellings**: for every nonempty face `σ` of `X = CPF^(m)(W)` the map
`H~_{n-1}(X; ℤ) → H_{n-1}(X, cost σ; ℤ)` is onto, written out on chains. -/
def C75B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ σ ∈ cpfL cs χ m, σ.Nonempty →
        ∀ c : Chains (cpfL cs χ m) ((Fintype.card B : ℤ) - 1),
          (∀ t : faces (cpfL cs χ m) ((Fintype.card B : ℤ) - 1 - 1),
              (t : Finset (FussVtx B)) ∉ LFR2A1.costar (cpfL cs χ m) σ →
                bd (cpfL cs χ m) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) c t = 0) →
          ∃ z : Chains (cpfL cs χ m) ((Fintype.card B : ℤ) - 1),
            bd (cpfL cs χ m) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) z = 0 ∧
            ∃ (d : Chains (cpfL cs χ m) (Fintype.card B : ℤ)) (e : Chains (cpfL cs χ m) ((Fintype.card B : ℤ) - 1)),
              (∀ s : faces (cpfL cs χ m) ((Fintype.card B : ℤ) - 1),
                (s : Finset (FussVtx B)) ∉ LFR2A1.costar (cpfL cs χ m) σ → e s = 0) ∧
              c = z + bd (cpfL cs χ m) (Fintype.card B : ℤ) ((Fintype.card B : ℤ) - 1) d + e

/-- Corollary 7.5 (b) of the earlier paper on shellings. -/
def UNIT_P1C75B : Prop := C75B

end P1C75B

namespace HXP1C75BAux

open F1

/-- Fill the boundary in the subcomplex, then subtract the filling in the ambient complex. -/
private theorem liftRelativeChain {V : Type} [LinearOrder V]
    (X A : Finset (Finset V)) (hX : IsComplex X) (hA : IsComplex A) (hAX : A ⊆ X)
    (k : ℤ) (hv : Subsingleton (homology A (k - 1))) (c : Chains X k)
    (hc : ∀ t : faces X (k - 1), (t : Finset V) ∉ A → bd X k (k - 1) c t = 0) :
    ∃ e : Chains X k, (∀ t : faces X k, (t : Finset V) ∉ A → e t = 0) ∧
      bd X k (k - 1) (c - e) = 0 := by
  classical
  let b := F6.extZero X A (k - 1) (bd X k (k - 1) c)
  have hb : F6.extZero A X (k - 1) b = bd X k (k - 1) c := by
    funext t
    by_cases ht : (t : Finset V) ∈ A
    · have htA : (t : Finset V) ∈ faces A (k - 1) :=
        Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp t.2).2⟩
      simp [F6.extZero, b, htA, t.property]
    · have htA : (t : Finset V) ∉ faces A (k - 1) :=
        fun h => ht (Finset.mem_filter.mp h).1
      simp [F6.extZero, htA, hc t ht]
  have hcycle : bd A (k - 1) (k - 1 - 1) b = 0 := by
    apply (F6.RelChain.sesFacts (V := V)).ext_injective A X hAX (k - 1 - 1)
    rw [map_zero, ← F6.bd_extZero hA.2 hAX, hb]
    exact F6.RelChain.bdBd X hX.2 _ _ _ c
  let cycle : LinearMap.ker (bd A (k - 1) (k - 1 - 1)) := ⟨b, hcycle⟩
  have hq : (Submodule.Quotient.mk cycle : homology A (k - 1)) = 0 := hv.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hq
  have hfill : b ∈ LinearMap.range (bd A (k - 1 + 1) (k - 1)) := hq
  rw [sub_add_cancel] at hfill
  obtain ⟨a, ha⟩ := hfill
  refine ⟨F6.extZero A X k a, ?_, ?_⟩
  · intro t ht
    have htA : (t : Finset V) ∉ faces A k := fun h => ht (Finset.mem_filter.mp h).1
    simp [F6.extZero, htA]
  · rw [map_sub, F6.bd_extZero hA.2 hAX, ha, hb, sub_self]

private theorem liftFromCostarShelling {V : Type} [LinearOrder V]
    {X : Finset (Finset V)} {σ : Finset V} (hX : IsComplex X)
    (hA : IsComplex (LFR2A1.costar X σ)) {n : ℕ}
    (hs : SHL.IvShell (LFR2A1.costar X σ) n)
    (c : Chains X ((n : ℤ) - 1))
    (hc : ∀ t : faces X ((n : ℤ) - 1 - 1), (t : Finset V) ∉ LFR2A1.costar X σ →
      bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1) c t = 0) :
    ∃ e : Chains X ((n : ℤ) - 1),
      (∀ t : faces X ((n : ℤ) - 1), (t : Finset V) ∉ LFR2A1.costar X σ → e t = 0) ∧
      bd X ((n : ℤ) - 1) ((n : ℤ) - 1 - 1) (c - e) = 0 := by
  let A := LFR2A1.costar X σ
  obtain ⟨hsh, hdim⟩ := HXSHCMAux.interval_shellable V A n hA hs
  have hcm := HXSHCMAux.shellable_cm V A hsh
  have hlink : link A ∅ = A := by ext t; simp [link]
  have hv := hcm.2 ∅ hA.1
  rw [hlink] at hv
  exact liftRelativeChain X A hX hA (Finset.filter_subset _ _) _ (hv _ (by omega)) c hc

section ClusterGeometry

open F1 F16 F18 HXRF DIMC FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- Swapping the colouring reverses the pairing with the label vector. -/
private theorem swappedLamPair {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (r v : B →₀ ℝ) :
    let Q := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
    bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
  let Q := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  change bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v)
  rw [P1MK.bf_expand Q r (HXRF.lam Q v), P1MK.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := U09b2Aux.lam_pair Q v i
  have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
    apply LD1Aux.lam_pair
  have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
    change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
    linarith
  rw [P1MK.bf_comm Q (simpleRoot i), h1, h2']
  have hc : Q.chi.colour i = !χ.colour i := rfl
  rw [hc]
  unfold TWU.epsCol
  cases χ.colour i <;> simp <;> ring

private theorem clusterExtensionsAndWalls : P1FCP.LEM43B ∧ P1FCP.L44 := by
  constructor
  · intro B W _ _ M _ _ cs hirr χ m hm f hf
    classical
    let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
    rw [P1MKB.gammaP_eq_gammaM_swap] at hf
    obtain ⟨C, hC, hcard, hsub⟩ := (P1MK.whole_key Q m hm).2.2.1 f hf
    refine ⟨C, ⟨?_, hcard⟩, hsub⟩
    rw [P1MKB.gammaP_eq_gammaM_swap]
    exact hC
  · intro B W _ _ M _ _ cs hirr χ m hm C hC k hk
    classical
    let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
    have hCg : C ∈ gammaM Q.chi m := by
      have h := hC.1
      rw [P1MKB.gammaP_eq_gammaM_swap] at h
      exact h
    obtain ⟨hlab, hface⟩ := (P1MK.mem_gamma Q m hm).1 hCg
    have hca : ∀ a ∈ C, P1MK.Cod Q m a (P1MK.code Q m a) := fun a ha => (P1MK.mem_labels Q m hm).1 (hlab a ha)
    have hcinj : Set.InjOn (P1MK.code Q m) ↑C := by
      intro a ha b hb he
      exact P1MK.cod_inj Q m (hca a ha) (by rw [he]; exact hca b hb)
    have hcard : (C.image (P1MK.code Q m)).card = Fintype.card Q.B := by
      rw [Finset.card_image_of_injOn hcinj]
      exact hC.2
    have hperp : ∀ a ∈ C, ∀ r : B →₀ ℝ,
        (bf Q r (P1MK.vec Q m true (P1MK.code Q m a)) = 0 ↔ F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0) := by
      intro a ha r
      have hx1 : (P1MK.code Q m a).1 = a.1 ∨ (P1MK.code Q m a).1 = -a.1 := by
        have hc := hca a ha
        rw [P1MK.cod_code Q m hc]
        rcases hc with ⟨_, _, _, hx⟩ | ⟨i, _, ha', hx⟩ | ⟨j, _, ha', hx⟩
        · left; rw [hx]
        · right; rw [hx, ha']; simp
        · right; rw [hx, ha']; simp
      rw [P1MK.vec_perp Q m r]
      have hL : bf Q r (P1MK.L Q true (P1MK.code Q m a).1) = 0 ↔ bf Q r (P1MK.L Q true a.1) = 0 := by
        rcases hx1 with h | h
        · rw [h]
        · rw [h, P1MK.L_neg Q true, P1MK.bf_neg Q, neg_eq_zero]
      rw [hL, P1MK.perp_L Q true r a.1, swappedLamPair cs hirr χ r a.1, neg_eq_zero]
      rfl
    -- Choose the positive wall root opposite the label k.
    obtain ⟨g, hgpos, hgo, _⟩ := P1MK.wall Q m hface (Finset.mem_image_of_mem (P1MK.code Q m) hk)
    have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 := by
      refine ⟨g, hgpos, fun a ha hak => (hperp a ha g).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hcinj ha hk h))⟩
    have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
      Classical.epsilon_spec hex
    refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
    -- A root orthogonal to every vector of the cluster would be zero.
    have hz : wallR cs (lamL χ) C k = 0 := by
      refine P1MK.perp_full Q m hface hcard fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      refine (hperp a ha _).2 ?_
      by_cases hak : a = k
      · rw [hak]; exact h0
      · exact hspec.2 a ha hak
    exact F16.Glue.root_ne_zero cs hspec.1.1 hz

open Classical in
private theorem wallsOfMinimalCluster (h44 : P1FCP.L44) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (C f : Finset ((B →₀ ℝ) × ℕ)) (hC : IsCl χ m C)
    (hfC : f ⊆ C) (hMin : P1F3R.MinOver χ m ρ C f) :
    (∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
      x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k) ∧
    ∀ k ∈ C, k ∉ f → 0 < F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, P1MK.Cod Q m a (P1MK.code Q m a) := fun a ha => (P1MK.mem_labels Q m hm).1 ha
  -- Identify the clusters with the full faces in the coded labels.
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ P1MK.Face Q m true (D.image (P1MK.code Q m)) ∧
      Set.InjOn (P1MK.code Q m) ↑D ∧ (D.image (P1MK.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [P1MKB.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (P1MK.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (P1MK.code Q m) ↑D := by
      intro a ha b hb he
      exact P1MK.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      P1MK.Face Q m true (D.image (P1MK.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [P1MKB.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (P1MK.mem_gamma Q m hm).2 ⟨hl, hF⟩
  -- Compare the positions of labels in the two colour conventions.
  have hord : Q.chi.order = χ.order := by
    show orderOf ((P1MKB.swapC χ).prod true * (P1MKB.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [P1MKB.swapC_prod, P1MKB.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : P1MK.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := P1MKB.swapC_prod χ e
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
      · refine ⟨(P1MIN5.bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((P1MIN5.bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = P1MK.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := P1MK.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (P1MK.Fr true)).2.2.2.2
    have h2' : P1MK.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (P1MK.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {P1MK.slc Q true b} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, P1MK.Cod Q m a (P1MK.code Q m a) → P1OF.pos χ m a = P1MK.pos Q true (P1MK.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => P1MK.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos P1MK.pos
      rw [ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi), ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi),
        ite_eq_right (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos P1MK.pos
      dsimp only
      rw [ite_eq_left e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := P1MK.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos P1MK.pos
      dsimp only
      rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right (by omega), P1MK.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  -- Transfer minimality over f to the coded faces.
  have hMinT : ∀ D, IsCl χ m D → f ⊆ D → P1F3R.MinOver χ m ρ D f →
      ∀ x ∈ D.image (P1MK.code Q m), x ∉ f.image (P1MK.code Q m) → P1MK.Min Q m true (D.image (P1MK.code Q m)) x := by
    intro D hD hfD hMD x hx hxf l hl hlD hlt hF
    obtain ⟨hlabD, -, hinjD, -⟩ := hclD D hD
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have hkf : k ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
    obtain ⟨a, hcl⟩ : ∃ a, P1MK.Cod Q m a l := ⟨_, P1MK.icode_cod Q m hl⟩
    have hcl' : P1MK.code Q m a = l := P1MK.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (P1MK.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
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
      · have heq : (insert a (D.erase k)).image (P1MK.code Q m) =
            insert l ((D.image (P1MK.code Q m)).erase (P1MK.code Q m k)) := by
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
  obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
  have hpair : ∀ a, P1MK.Cod Q m a (P1MK.code Q m a) → ∀ r : B →₀ ℝ,
      bf Q r (P1MK.vec Q m true (P1MK.code Q m a)) = bf Q r (lamL χ a) := by
    intro a hc r
    have hL (v : B →₀ ℝ) : bf Q r (P1MK.L Q true v) = bf Q r (TWU.lamV χ v) := by
      rw [P1MK.L, P1MK.bf_smul, swappedLamPair cs hirr χ]
      simp [P1MK.sg, Q]
    rcases hc with ⟨hp, h1, h2, he⟩ | ⟨i, hi, ha, he⟩ | ⟨j, hj, ha, he⟩
    · rw [he, P1MK.vec, ite_eq_left ⟨h1, h2⟩]
      exact hL _
    · rw [he, ha]
      change bf Q r (if 1 ≤ 0 ∧ 0 ≤ m then P1MK.L Q true (simpleRoot i) else -P1MK.L Q true (simpleRoot i)) = bf Q r (TWU.lamV χ (-simpleRoot i))
      rw [ite_eq_right (by omega), ← P1MK.L_neg, hL]
    · rw [he, ha]
      simp only [P1MK.vec, Nat.not_succ_le_self, and_false, ite_false, lamL]
      rw [← P1MK.L_neg, hL]
  have hperpL (a) (hc : P1MK.Cod Q m a (P1MK.code Q m a)) (r : B →₀ ℝ) :
      (bf Q r (P1MK.vec Q m true (P1MK.code Q m a)) = 0 ↔ bf Q r (lamL χ a) = 0) := by
    rw [hpair a hc]
  have hwall := h44 B W M cs hirr χ m hm C hC
  have hwuniq : ∀ k ∈ C, ∀ v : B →₀ ℝ, v ∈ positiveRoots cs →
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M v (lamL χ a) = 0) → v = wallR cs (lamL χ) C k := by
    intro k hk v hv hvo
    obtain ⟨hwp, hwo, hwk⟩ := hwall k hk
    generalize hw : wallR cs (lamL χ) C k = w at hwp hwo hwk ⊢
    have hu : v - (F16.CoxeterMatrix.geometricForm M v (lamL χ k) / F16.CoxeterMatrix.geometricForm M w (lamL χ k)) • w
        = 0 := by
      refine P1MK.perp_full Q m hFC hcC fun y hy => ?_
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
      exact P1MK.not_both Q hwp hv
  have hdec : ∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
      x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k := by
    intro x hx
    obtain ⟨c, g, hcg, hxs⟩ := (P1MK.key_lemma Q m hm hFC hcC (Finset.image_subset_image hfC)
      (hMinT C hC hfC hMin)).2 x hx.1 (fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        exact (hperpL a (hcodL a (hlC a (hfC ha))) x).2 (hx.2 a ha))
    have hkf' : ∀ k ∈ C \ f, P1MK.code Q m k ∉ f.image (P1MK.code Q m) := by
      intro k hk h
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
      exact (Finset.mem_sdiff.1 hk).2 (hiC (hfC hb) (Finset.mem_sdiff.1 hk).1 hbe ▸ hb)
    have hgk : ∀ k ∈ C \ f, g (P1MK.code Q m k) = wallR cs (lamL χ) C k := by
      intro k hk
      obtain ⟨hkC, -⟩ := Finset.mem_sdiff.1 hk
      obtain ⟨-, hgp, hgo⟩ := hcg _ (Finset.mem_image_of_mem _ hkC) (hkf' k hk)
      refine hwuniq k hkC _ hgp fun a ha hak => ?_
      exact (hperpL a (hcodL a (hlC a ha)) _).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hkC h))
    have hS : (C.image (P1MK.code Q m)).filter (fun y => y ∉ f.image (P1MK.code Q m)) = (C \ f).image (P1MK.code Q m) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hy⟩
        exact ⟨k, ⟨hk, fun h => hy ⟨k, h, rfl⟩⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hkf⟩, rfl⟩
        refine ⟨⟨k, hk, rfl⟩, ?_⟩
        rintro ⟨b, hb, hbe⟩
        exact hkf (hiC (hfC hb) hk hbe ▸ hb)
    refine ⟨fun k => c (P1MK.code Q m k), fun k hk =>
      (hcg _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hk).1) (hkf' k hk)).1, ?_⟩
    rw [hxs, hS, Finset.sum_image (hiC.mono fun z hz => (Finset.mem_sdiff.1 hz).1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hgk k hk]
  refine ⟨hdec, ?_⟩
  intro k hk hkf
  have hkcode : P1MK.code Q m k ∉ f.image (P1MK.code Q m) := by
    intro h
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp h
    exact hkf (hiC (hfC hb) hk he ▸ hb)
  have hmin := hMinT C hC hfC hMin _ (Finset.mem_image_of_mem _ hk) hkcode
  obtain ⟨hr, horth, hn⟩ := hwall k hk
  let r := wallR cs (lamL χ) C k
  have hval := hpair k (hcodL k (hlC k hk)) r
  change 0 < bf Q r (lamL χ k)
  rw [← hval]
  apply P1MK.sign Q m hm _ true _ _ r hFC (Finset.mem_image_of_mem _ hk) rfl hmin hr
  · intro y hy hyk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [hpair b (hcodL b (hlC b hb))]
    exact horth b hb fun e => hyk (e ▸ rfl)
  · rw [hval]
    exact hn

end ClusterGeometry

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

private theorem enumerateByKey {α β : Type*} [LinearOrder β]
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

private theorem paperListExists {B W : Type} [Fintype B] [Group W] [Finite W]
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
private theorem labelOrderExists {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    ∃ ρ, IsLabOrd cs χ m ρ := by
  classical
  let s := labelsM cs m
  let n := Fintype.card ↥s
  let index := Fintype.equivFin ↥s
  let tag (a : (B →₀ ℝ) × ℕ) := if h : a ∈ s then (index ⟨a, h⟩).val else 0
  let ρ (a : (B →₀ ℝ) × ℕ) := pos χ m a * n + tag a
  have small (a) (ha : a ∈ s) : tag a < n := by
    simpa only [tag, dite_eq_left ha] using (index ⟨a, ha⟩).isLt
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
  simp only [tag, dite_eq_left (show a ∈ s from ha), dite_eq_left (show b ∈ s from hb)] at ht
  exact congrArg Subtype.val (index.injective (Fin.ext ht))

/-- The restriction face in the paper listing, using the wall expansion of a minimal cluster. -/
private theorem restrictionCriterion (h44 : P1FCP.L44) : P1FCP.THM52 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
  have hCl := hL.1 i hi
  have sheets (s C : Finset ((B →₀ ℝ) × ℕ)) (z z' : W) :
      pf χ s z ⊆ pf χ C z' ↔ s ⊆ C ∧ ∀ a ∈ s,
        CoxeterSystem.geometricRepresentation cs z' (lamL χ a) =
        CoxeterSystem.geometricRepresentation cs z (lamL χ a) := by
    change P1MK.sheetFace Q (lamL χ) z s ⊆ P1MK.sheetFace Q (lamL χ) z' C ↔ _
    rw [P1MK.sheet_sub]
    exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm
  have asymm (C D : Finset ((B →₀ ℝ) × ℕ)) (h : lexLt ρ C D) : ¬ lexLt ρ D C := by
    unfold lexLt at h ⊢
    rw [List.lex_lt] at h ⊢
    exact lt_asymm h
  have total {C D : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (hD : IsCl χ m D)
      (hne : C ≠ D) : lexLt ρ C D ∨ lexLt ρ D C := by
    unfold lexLt
    rw [List.lex_lt, List.lex_lt]
    apply lt_or_gt_of_ne
    intro he
    apply hne
    apply (Finset.image_eq_image_iff_of_injOn hρ.1
      (P1F3R.cl_sub_labels χ m hC) (P1F3R.cl_sub_labels χ m hD)).mp
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset he
  have hnew : (∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j)) ↔
      IsFirst χ m ρ (Cs i) f ∧ ∀ r ∈ PhiP cs χ f,
        CoxeterSystem.geometricRepresentation cs (zs i) r ∈ positiveRoots cs := by
    constructor
    · intro hnew
      refine ⟨⟨hCl, hf, fun C' hC' hfC' hne => ?_⟩, fun r hr => ?_⟩
      · rcases total hCl hC' (Ne.symm hne) with h | h
        · exact h
        · exfalso
          obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 C' (zs i) hC'
          rcases lt_trichotomy j i with hji | hji | hji
          · apply hnew j hji
            rw [sheets]
            exact ⟨hCj ▸ hfC', fun a _ => by rw [hzj]⟩
          · rw [hji] at hCj
            exact hne hCj.symm
          · have h2 := (hL.2.2.2 i j hji hj).2 hzj.symm
            rw [hCj] at h2
            exact asymm _ _ h2 h
      · by_contra hneg
        have hr' : HXRF.IsPosRoot Q r := hr.1
        have hneg' : ¬ HXRF.IsPosRoot Q (HXRF.grp Q (zs i) r) := hneg
        have hshort : cs.length (zs i * rootRefl cs r) < cs.length (zs i) := P1MK.shorter Q (zs i) hr' hneg'
        obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 (Cs i) (zs i * rootRefl cs r) hCl
        rcases lt_trichotomy j i with hji | hji | hji
        · apply hnew j hji
          rw [sheets]
          refine ⟨hCj ▸ hf, fun a ha => ?_⟩
          rw [hzj]
          show HXRF.grp Q (zs i * rootRefl cs r) (lamL χ a) = HXRF.grp Q (zs i) (lamL χ a)
          rw [P1MK.grp_mul Q, P1MK.refl_fix Q hr' (hr.2 a ha)]
        · rw [hji] at hzj
          rw [← hzj] at hshort
          exact lt_irrefl _ hshort
        · have h2 := (hL.2.2.2 i j hji hj).1
          rw [hzj] at h2
          omega
    · rintro ⟨hfirst, hpos⟩ j hj hsub
      rw [sheets] at hsub
      obtain ⟨hfCj, hagree⟩ := hsub
      have hjN : j < N := hj.trans hi
      rcases P1MK.coset_min Q ((fun a => lamL χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ))) (zs i)
          (fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩) (zs j)
          (by rintro x ⟨a, ha, rfl⟩; exact hagree a ha) with he | hlt
      · have hlex := (hL.2.2.2 j i hj hi).2 he
        by_cases hCe : Cs j = Cs i
        · exact absurd (hL.2.2.1 j hjN i hi hCe he) (ne_of_lt hj)
        · exact asymm _ _ (hfirst.2.2 (Cs j) (hL.1 j hjN) hfCj hCe) hlex
      · have h2 := (hL.2.2.2 j i hj hi).1
        have h3 : cs.length (zs i) < cs.length (zs j) := hlt
        omega
  obtain ⟨hfirst, _⟩ := P1F3R.unitProof_COR46R P1MIN5.lem45_proved B W M cs hirr χ m hm ρ hρ (Cs i) hCl
  rw [hnew, hfirst f hf]
  constructor
  · rintro ⟨hDf, hpos⟩ x hx
    rcases (P1FCP.mem_Tset cs χ m ρ (Cs i) (zs i) x).1 hx with hxD | ⟨hxC, hneg⟩
    · exact hDf hxD
    · by_contra hxf
      obtain ⟨hgp, hgo, _⟩ := h44 B W M cs hirr χ m hm (Cs i) hCl x hxC
      have hgf : wallR cs (lamL χ) (Cs i) x ∈ PhiP cs χ f :=
        ⟨hgp, fun a ha => hgo a (hf ha) (fun h => hxf (h ▸ ha))⟩
      exact P1MK.not_both Q (hpos _ hgf) hneg
  · intro hT
    have hDf : Dset χ m ρ (Cs i) ⊆ f := fun x hx =>
      hT ((P1FCP.mem_Tset cs χ m ρ (Cs i) (zs i) x).2 (Or.inl hx))
    have hmin := P1F3R.minimal_of_D χ m ρ hρ (Cs i) f hCl hDf
    obtain ⟨hdec, _⟩ := wallsOfMinimalCluster h44 cs hirr χ m hm ρ hρ (Cs i) f hCl hf hmin
    refine ⟨hDf, fun r hr => ?_⟩
    obtain ⟨d, hd, he⟩ := hdec r hr
    refine ⟨P1MK.root_grp Q (zs i) hr.1.1, fun j => ?_⟩
    have happ : ∀ v : B →₀ ℝ, v j = Finsupp.applyAddHom j v := fun v => rfl
    rw [he, map_sum, happ, map_sum]
    apply Finset.sum_nonneg
    intro k hk
    obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.mp hk
    have hgp := (h44 B W M cs hirr χ m hm (Cs i) hCl k hkC).1
    have hpos : HXRF.IsPosRoot Q (HXRF.grp Q (zs i) (wallR cs (lamL χ) (Cs i) k)) := by
      rcases P1MK.sign_root Q (P1MK.root_grp Q (zs i) hgp.1) with h | h
      · exact h
      · exact (hkf (hT ((P1FCP.mem_Tset cs χ m ρ (Cs i) (zs i) k).2 (Or.inr ⟨hkC, h⟩)))).elim
    rw [← happ, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hd k hk) (hpos.2 j)

/-- Apply the chamber choice and shelling criterion to this costar. -/
private theorem costarShelling {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (σ : Finset (FussVtx B))
    (hσ : σ ∈ cpfL cs χ m) (hne : σ.Nonempty) :
    IsComplex (LFR2A1.costar (cpfL cs χ m) σ) ∧
      SHL.IvShell (LFR2A1.costar (cpfL cs χ m) σ) (Fintype.card B) := by
  classical
  obtain ⟨h43, h44⟩ := clusterExtensionsAndWalls
  obtain ⟨ρ, hρ⟩ := labelOrderExists cs χ m
  have hs : P1FCP.SIGN cs χ m ρ (fun _ => 1) := by
    refine ⟨fun _ => Or.inl rfl, ?_⟩
    intro C hC
    let D := Dset χ m ρ C
    have hmin := P1F3R.minimal_of_D χ m ρ hρ C D hC (subset_refl _)
    have h := (wallsOfMinimalCluster h44 cs hirr χ m hm ρ hρ C D hC
      (P1F3R.Dset_sub' χ m ρ C) hmin).2
    simpa only [one_smul] using h
  obtain ⟨_, _, _, hA, hI, _, _⟩ := (P1FCP.unitProof_FC1P (restrictionCriterion h44)
    h43 h44 M cs hirr χ m hm ρ hρ _ hs (paperListExists cs χ m ρ hρ) σ hσ hne).2
  exact ⟨hA, (LFR2A1.ivShell_iff_exists_ivData _ _).2 hI⟩

end HXP1C75BAux

theorem P1C75B.unitProof_P1C75B : P1C75B.UNIT_P1C75B := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm σ hσ hne c hc
  let : LinearOrder (FUSS.FussVtx B) := FUSS.FussVtx.linearOrder B
  obtain ⟨hA, hs⟩ := HXP1C75BAux.costarShelling cs hirr χ m hm σ hσ hne
  obtain ⟨e, he, hz⟩ := HXP1C75BAux.liftFromCostarShelling
    (P1FCP.cpfL_isComplex cs χ m) hA hs c hc
  exact ⟨c - e, hz, 0, e, he, by simp⟩
