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
public import Library.Steps.P1c75ars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C75F

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The chain space `C~_n(Δ; K)`: coefficients in the field `K` on the `n`-faces. -/
abbrev ChainsK (K : Type*) [Field K] {V : Type*} (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  (faces Δ n) → K

/-- The boundary map `C~_m(Δ; K) → C~_n(Δ; K)` (used with `m = n + 1`): -/
def bdK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ChainsK K Δ m →ₗ[K] ChainsK K Δ n :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → K)).mulVecLin

/-- Reduced simplicial homology `H~_n(Δ; K)`: -/
abbrev homologyK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (bdK K Δ n (n - 1)) ⧸
    (LinearMap.range (bdK K Δ (n + 1) n)).comap (LinearMap.ker (bdK K Δ n (n - 1))).subtype

/-- Cohen--Macaulay over `K` (Reisner's condition with coefficients in `K`). -/
def IsCMK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) : Prop :=
  IsComplex Δ ∧ ∀ s ∈ Δ, ∀ i : ℤ, i < dim (link Δ s) → Subsingleton (homologyK K (link Δ s) i)

def IsDCMK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) : Prop :=
  IsCMK K Δ ∧ ∀ v : V, {v} ∈ Δ → IsCMK K (P1C75A.del Δ v) ∧ dim (P1C75A.del Δ v) = dim Δ

open Classical in
/-- **Corollary 7.5 (a) of the earlier paper on shellings**, over every field. -/
def C75F : Prop :=
  ∀ (K : Type) [Field K] (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      IsDCMK K (cpfL cs χ m) ∧ ∀ σ ∈ cpfL cs χ m, IsDCMK K (link (cpfL cs χ m) σ)

/-- Corollary 7.5 (a) of the earlier paper on shellings, over every field. -/
def UNIT_P1C75F : Prop := C75F

end P1C75F

namespace HXP1C75FAux

open F1 P1C75F
open scoped Matrix

/-- Acyclicity of the two middle terms gives an integral contracting homotopy
at the first of them.  The image of the last differential is free over ℤ. -/
private theorem integral_contraction {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module.Free ℤ B] [Module.Free ℤ C] [Module.Finite ℤ D] [Module.IsTorsionFree ℤ D]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (k : C →ₗ[ℤ] D)
    (hB : LinearMap.ker g ≤ LinearMap.range f) (hC : LinearMap.ker k ≤ LinearMap.range g)
    (hkg : ∀ x, k (g x) = 0) :
    ∃ (s : B →ₗ[ℤ] A) (t : C →ₗ[ℤ] B), f.comp s + t.comp g = LinearMap.id := by
  obtain ⟨u, hu⟩ := k.rangeRestrict.exists_rightInverse_of_surjective k.range_rangeRestrict
  let p : C →ₗ[ℤ] C := LinearMap.id - u.comp k.rangeRestrict
  have hp (x : C) : p x ∈ LinearMap.range g := by
    apply hC
    change k (x - u (k.rangeRestrict x)) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hu (k.rangeRestrict x))).symm
  obtain ⟨t, ht⟩ := Module.projective_lifting_property g.rangeRestrict
    (p.codRestrict _ hp) g.surjective_rangeRestrict
  have hgt (x : B) : g (t (g x)) = g x := by
    have hz : k.rangeRestrict (g x) = 0 := Subtype.ext (hkg x)
    calc
      g (t (g x)) = p (g x) := congrArg Subtype.val (LinearMap.congr_fun ht (g x))
      _ = g x := by change g x - u (k.rangeRestrict (g x)) = _; rw [hz, map_zero, sub_zero]
  let q : B →ₗ[ℤ] B := LinearMap.id - t.comp g
  have hq (x : B) : q x ∈ LinearMap.range f := by
    apply hB
    change g (x - t (g x)) = 0
    rw [map_sub, hgt, sub_self]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
    (q.codRestrict _ hq) f.surjective_rangeRestrict
  refine ⟨s, t, LinearMap.ext fun x => ?_⟩
  have he : f (s x) = x - t (g x) := congrArg Subtype.val (LinearMap.congr_fun hs x)
  exact (congrArg (· + t (g x)) he).trans (sub_add_cancel _ _)

private theorem cycles_le_boundaries {R M N P : Type} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Subsingleton (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ↔
      LinearMap.ker g ≤ LinearMap.range f := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h x hx => h (show (⟨x, hx⟩ : LinearMap.ker g) ∈ ⊤ from trivial),
    fun h x _ => h x.property⟩

/-- Read an integral degreewise homotopy identity in the coefficient field. -/
private theorem contract_over_field (K : Type) [Field K] {a b c : Type}
    [Fintype a] [Fintype b] [Fintype c]
    (F : Matrix b a ℤ) (G : Matrix c b ℤ)
    (s : (b → ℤ) →ₗ[ℤ] a → ℤ) (t : (c → ℤ) →ₗ[ℤ] b → ℤ)
    (h : F.mulVecLin.comp s + t.comp G.mulVecLin = LinearMap.id) :
    LinearMap.ker (G.map (Int.cast : ℤ → K)).mulVecLin ≤
      LinearMap.range (F.map (Int.cast : ℤ → K)).mulVecLin := by
  classical
  have hz : F * LinearMap.toMatrix' s + LinearMap.toMatrix' t * G = 1 := by
    change (Matrix.toLin' F).comp s + t.comp (Matrix.toLin' G) = LinearMap.id at h
    simpa only [map_add, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' h
  let φ := Int.castRingHom K
  have hk := congrArg (fun T : Matrix b b ℤ => T.map φ) hz
  simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul,
    Matrix.map_one _ (map_zero φ) (map_one φ)] at hk
  intro x hx
  change (G.map φ) *ᵥ x = 0 at hx
  refine ⟨((LinearMap.toMatrix' s).map φ) *ᵥ x, ?_⟩
  change (F.map φ) *ᵥ (((LinearMap.toMatrix' s).map φ) *ᵥ x) = x
  have hv := congrArg (fun T : Matrix b b K => T *ᵥ x) hk
  simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
    add_zero, Matrix.one_mulVec] using hv

/-- Integral Reisner vanishing supplies both degrees needed for a change of coefficients. -/
theorem isCMK_of_isCM (K : Type) [Field K] {V : Type} [LinearOrder V]
    {X : Finset (Finset V)} (h : F1.IsCM X) : P1C75F.IsCMK K X := by
  classical
  refine ⟨h.1, ?_⟩
  intro s hs n hn
  let L := link X s
  have hc := F1.Sphere.isComplex_link X s h.1 hs
  let f := bd L (n + 1) n
  let g := bd L n (n - 1)
  let k := bd L (n - 1) (n - 1 - 1)
  have exactAt (a b : ℤ) (hab : a = b + 1) (hb : b < dim L) :
      LinearMap.ker (bd L b (b-1)) ≤ LinearMap.range (bd L a b) := by
    subst a
    exact (cycles_le_boundaries _ _).1 (h.2 s hs b hb)
  have hB := exactAt (n+1) n rfl hn
  have hC := exactAt n (n-1) (by omega) (lt_trans (by omega) hn)
  obtain ⟨u, v, huv⟩ := integral_contraction f g k hB hC
    (fun x => F6.RelChain.bdBd L hc.2 n (n-1) (n-1-1) x)
  exact (cycles_le_boundaries _ _).2
    (contract_over_field K (bdMatrix L (n+1) n) (bdMatrix L n (n-1)) u v huv)

private theorem dim_link_of_cm {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (h : IsCM X) {s : Finset V} (hs : s ∈ X) : dim (link X s) = dim X - s.card := by
  obtain ⟨F, hF, hsub⟩ := F10.PureConn.facet_above hs
  have hFX := (F10.PureConn.mem_facets'.mp hF).1
  have hsz := F10.isPure_of_isCM X h F hF
  have hd : F \ s ∈ link X s := (F1.Sphere.mem_link _ _ _).2
    ⟨h.1.2 _ hFX _ Finset.sdiff_subset, Finset.sdiff_disjoint,
      by rwa [Finset.sdiff_union_of_subset hsub]⟩
  apply F10.PureConn.dim_eq_of hd
  · have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · intro t ht
    obtain ⟨_, hd', hu⟩ := (F1.Sphere.mem_link _ _ _).1 ht
    have hb := F10.PureConn.card_le_dim hu
    rw [Finset.card_union_of_disjoint hd'] at hb
    omega

theorem field_and_links (K : Type) [Field K] {V : Type} [LinearOrder V]
    {X : Finset (Finset V)} (h : P1C75A.IsDCM X) :
    IsDCMK K X ∧ ∀ s ∈ X, IsDCMK K (link X s) := by
  refine ⟨⟨isCMK_of_isCM K h.1, fun v hv => ⟨isCMK_of_isCM K (h.2 v hv).1, (h.2 v hv).2⟩⟩, ?_⟩
  intro s hs
  refine ⟨isCMK_of_isCM K (F10.PureConn.isCM_link h.1 hs), ?_⟩
  intro v hv
  obtain ⟨hvX, hd, _⟩ := (F1.Sphere.mem_link X s {v}).1 hv
  have hvs := Finset.disjoint_singleton_left.mp hd
  have hdels : s ∈ P1C75A.del X v := Finset.mem_filter.mpr ⟨hs, hvs⟩
  obtain ⟨hcm, hdim⟩ := h.2 v hvX
  have comm : P1C75A.del (link X s) v = link (P1C75A.del X v) s := by
    ext t
    simp only [P1C75A.del, link, Finset.mem_filter, Finset.mem_union, not_or]
    tauto
  rw [comm]
  exact ⟨isCMK_of_isCM K (F10.PureConn.isCM_link hcm hdels),
    by rw [dim_link_of_cm hcm hdels, dim_link_of_cm h.1 hs, hdim]⟩

open F16 F18 HXRF DIMC FUSS P1OF
attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- Transfer the wall expansion and the positive diagonal pairings from the coded
cluster to the paper's labels. The face contains the cluster restriction set. -/
private theorem restriction_walls {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) (C f : Finset ((B →₀ ℝ) × ℕ)) (hC : IsCl χ m C)
    (hfC : f ⊆ C) (hD : Dset χ m ρ C ⊆ f) :
    (∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0) ∧
    (∀ k ∈ C, k ∉ f → 0 < F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k)) ∧
    ∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
      x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k := by
  classical
  have hMin := P1F3R.minimal_of_D χ m ρ hρ C f hC hD
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, P1MK.Cod Q m a (P1MK.code Q m a) := fun a ha => (P1MK.mem_labels Q m hm).1 ha
  -- Encode a full cluster and its exchanges.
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
  -- The two positions agree after swapping the colouring.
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
  -- Minimality over the face is preserved by the coding.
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
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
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
  have hpair : ∀ a, P1MK.Cod Q m a (P1MK.code Q m a) → ∀ r : B →₀ ℝ,
      bf Q r (P1MK.vec Q m true (P1MK.code Q m a)) = bf Q r (lamL χ a) := by
    intro a hc r
    have hL (v : B →₀ ℝ) : bf Q r (P1MK.L Q true v) = bf Q r (TWU.lamV χ v) := by
      rw [P1MK.L, P1MK.bf_smul, hlam]
      simp [P1MK.sg]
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
  have hwall : ∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0 := by
    intro k hk
    obtain ⟨g, hgpos, hgo, _⟩ := P1MK.wall Q m hFC (Finset.mem_image_of_mem (P1MK.code Q m) hk)
    have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 :=
      ⟨g, hgpos, fun a ha hak => (hperpL a (hcodL a (hlC a ha)) g).1
        (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hk h))⟩
    have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
      Classical.epsilon_spec hex
    refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
    have hz : wallR cs (lamL χ) C k = 0 := by
      refine P1MK.perp_full Q m hFC hcC fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
      by_cases hak : a = k
      · rw [hak]; exact h0
      · exact hspec.2 a ha hak
    exact F16.Glue.root_ne_zero cs hspec.1.1 hz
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
  refine ⟨hwall, ?_, hdec⟩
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

private theorem shelling_inputs : P1FCP.THM52 ∧ P1FCP.LEM43B ∧ P1FCP.L44 := by
  have hw : P1FCP.L44 := by
    intro B W _ _ M _ _ cs hirr χ m hm C hC
    obtain ⟨ρ, hρ⟩ := labelOrderExists cs χ m
    exact (restriction_walls cs hirr χ m hm ρ hρ C C hC (Finset.Subset.refl _)
      (P1F3R.Dset_sub' χ m ρ C)).1
  refine ⟨?_, ?_, hw⟩
  · intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf
    classical
    let Q := F18.CoxFactor.mk B M W cs χ hirr
    have hC := hL.1 i hi
    have walls := hw B W M cs hirr χ m hm (Cs i) hC
    have hdescent := (P1F3R.unitProof_COR46R P1MIN5.lem45_proved B W M cs hirr χ m hm ρ hρ
      (Cs i) hC).1 f hf
    have before (z' : W) (hl : cs.length z' < cs.length (zs i)) :
        ∃ j < i, Cs j = Cs i ∧ zs j = z' := by
      obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 (Cs i) z' hC
      rcases lt_trichotomy j i with hij | hij | hij
      · exact ⟨j, hij, hCj, hzj⟩
      · subst j
        rw [← hzj] at hl
        exact (lt_irrefl _ hl).elim
      · have ho := (hL.2.2.2 i j hij hj).1
        rw [hzj] at ho
        exact (not_lt_of_ge ho hl).elim
    constructor
    · intro hnew x hx
      rcases (P1FCP.mem_Tset cs χ m ρ (Cs i) (zs i) x).1 hx with hxD | ⟨hxC, hn⟩
      · have hfirst : IsFirst χ m ρ (Cs i) f := by
          refine ⟨hC, hf, ?_⟩
          intro C' hc' hfc' hne
          obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 C' (zs i) hc'
          rcases lt_trichotomy j i with hij | hij | hij
          · exfalso
            apply hnew j hij
            rwa [hCj, hzj, P1FCP.pf_sub_iff]
          · subst j
            exact (hne hCj.symm).elim
          · simpa only [hCj] using (hL.2.2.2 i j hij hj).2 hzj.symm
        exact hdescent.1 hfirst hxD
      · by_contra hxf
        let r := wallR cs (lamL χ) (Cs i) x
        have hp : HXRF.IsPosRoot Q r := (walls x hxC).1
        have hn' : ¬ HXRF.IsPosRoot Q (HXRF.grp Q (zs i) r) := fun h => P1MK.not_both Q h hn
        obtain ⟨j, hj, hCj, hzj⟩ := before (zs i * rootRefl cs r) (P1MK.shorter Q (zs i) hp hn')
        apply hnew j hj
        rw [hCj, hzj]
        apply (P1MK.sheet_sub Q (y := lamL χ) (z := zs i) (z' := zs i * rootRefl cs r)
          (f := f) (f' := Cs i)).2
        refine ⟨hf, fun a ha => ?_⟩
        rw [P1MK.grp_mul, P1MK.refl_fix Q hp ((walls x hxC).2.1 a (hf ha) (fun he => hxf (he ▸ ha)))]
    · intro hT
      have hD : Dset χ m ρ (Cs i) ⊆ f := fun x hx =>
        hT ((P1FCP.mem_Tset cs χ m ρ (Cs i) (zs i) x).2 (Or.inl hx))
      have hfirst := hdescent.2 hD
      have hdec := (restriction_walls cs hirr χ m hm ρ hρ (Cs i) f hC hf hD).2.2
      have hpos (r : B →₀ ℝ) (hr : r ∈ PhiP cs χ f) : HXRF.IsPosRoot Q (HXRF.grp Q (zs i) r) := by
        obtain ⟨c, hc, he⟩ := hdec r hr
        refine ⟨F16.Glue.geometricRepresentation_mem_roots cs (zs i) hr.1.1, ?_⟩
        intro b
        change 0 ≤ (CoxeterSystem.geometricRepresentation cs (zs i) r) b
        rw [he, map_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_nonneg
        intro x hx
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        apply mul_nonneg (hc x hx)
        obtain ⟨hxC, hxf⟩ := Finset.mem_sdiff.mp hx
        have hroot := F16.Glue.geometricRepresentation_mem_roots cs (zs i) (walls x hxC).1.1
        have hp := (P1MK.sign_root Q hroot).resolve_right fun hn =>
          hxf (hT ((P1FCP.mem_Tset cs χ m ρ (Cs i) (zs i) x).2 (Or.inr ⟨hxC, hn⟩)))
        exact hp.2 b
      intro j hj hsub
      obtain ⟨hf', heq⟩ := (P1MK.sheet_sub Q (y := lamL χ) (z := zs i) (z' := zs j)
        (f := f) (f' := Cs j)).1 hsub
      rcases P1MK.coset_min Q ((lamL χ) '' (↑f : Set ((B →₀ ℝ) × ℕ))) (zs i)
          (fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩) (zs j)
          (by rintro _ ⟨a, ha, rfl⟩; exact (heq a ha).symm) with he | hlt
      · have hlex := (hL.2.2.2 j i hj hi).2 he
        by_cases hsame : Cs j = Cs i
        · exact (ne_of_lt hj) (hL.2.2.1 j (hj.trans hi) i hi hsame he)
        · exact P1F3R.lex_asymm_nat (hfirst.2.2 (Cs j) (hL.1 j (hj.trans hi)) hf' hsame) hlex
      · exact (not_lt_of_ge (hL.2.2.2 j i hj hi).1) hlt
  · intro B W _ _ M _ _ cs hirr χ m hm f hf
    classical
    let Q := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
    rw [P1MKB.gammaP_eq_gammaM_swap] at hf
    obtain ⟨C, hC, hcard, hsub⟩ := (P1MK.whole_key Q m hm).2.2.1 f hf
    refine ⟨C, ⟨?_, hcard⟩, hsub⟩
    rw [P1MKB.gammaP_eq_gammaM_swap]
    exact hC

private theorem parking_dcm {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) : P1C75A.IsDCM (cpfL cs χ m) := by
  classical
  obtain ⟨h52, h43, hw⟩ := shelling_inputs
  obtain ⟨ρ, hρ⟩ := labelOrderExists cs χ m
  obtain ⟨N, Cs, zs, hL⟩ := paperListExists cs χ m ρ hρ
  have hc := P1FCP.cpfL_isComplex cs χ m
  have iv := P1FCP.ivData_paper h52 h43 M cs hirr χ m hm ρ hρ N Cs zs hL
  have shell := (HXSHCMAux.interval_shellable _ _ _ hc ⟨N, _, _, iv⟩).1
  refine ⟨HXSHCMAux.shellable_cm _ _ shell, ?_⟩
  intro v hv
  have hsign : P1FCP.SIGN cs χ m ρ (fun _ => 1) := by
    refine ⟨fun _ => Or.inl rfl, ?_⟩
    intro C hC
    have hw' := (restriction_walls cs hirr χ m hm ρ hρ C (Dset χ m ρ C) hC
      (P1F3R.Dset_sub' χ m ρ C) (Finset.Subset.refl _)).2.1
    simpa only [one_smul] using hw'
  obtain ⟨_, _, _, _, _, hsh, hdim⟩ := (P1FCP.unitProof_FC1P h52 h43 hw M cs hirr χ m hm ρ hρ
    (fun _ => 1) hsign ⟨N, Cs, zs, hL⟩ {v} hv (Finset.singleton_nonempty v)).2
  have hdel : LFR2A1.costar (cpfL cs χ m) {v} = P1C75A.del (cpfL cs χ m) v := by
    ext t
    simp [LFR2A1.costar, P1C75A.del]
  rw [← hdel]
  exact ⟨HXSHCMAux.shellable_cm _ _ hsh, hdim⟩

end HXP1C75FAux

theorem P1C75F.unitProof_P1C75F : P1C75F.UNIT_P1C75F := by
  classical
  intro K _ B W _ _ M _ _ cs hirr χ m hm
  let : LinearOrder (FUSS.FussVtx B) := FUSS.FussVtx.linearOrder B
  exact HXP1C75FAux.field_and_links K (HXP1C75FAux.parking_dcm cs hirr χ m hm)
