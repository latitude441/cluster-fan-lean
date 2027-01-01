/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ii2
public import Library.StepsTwo.R2a1
public import Library.Base024.Glue
public import Library.Steps.P1o5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1FCP

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

def THM52 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        ∀ i < N, ∀ f, f ⊆ Cs i →
          ((∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j)) ↔ Tset cs χ m ρ (Cs i) (zs i) ⊆ f)

/-- every face of the
`m`-cluster complex lies in an `m`-cluster. -/
def LEM43B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ f ∈ gammaP χ m, ∃ C, IsCl χ m C ∧ f ⊆ C

def L44 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ k ∈ C,
      wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0

/-- (7.1) in the paper's frame: the sign
function `η` (values `±1`, a function of the label) satisfies `(g(C, a), η(a) λ(a)) > 0` for every `m`-cluster `C` and
every `a ∈ C \ D(C)`. -/
def SIGN {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (η : (B →₀ ℝ) × ℕ → ℝ) : Prop :=
  (∀ a, η a = 1 ∨ η a = -1) ∧
    ∀ C, IsCl χ m C → ∀ a ∈ C, a ∉ Dset χ m ρ C →
      0 < F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C a) (η a • lamL χ a)

/-- the pairs (an `m`-cluster, an element of `W`) can be listed by the length of
the element and, for equal elements, by LEX (the order of Theorem 5.1 (A)). -/
def LISTEX {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) : Prop :=
  ∃ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs

/-- (7.6): `v_σ = -∑_{(a, y_a) ∈ σ} η(a) y_a`. -/
noncomputable def vSig {B : Type} (η : (B →₀ ℝ) × ℕ → ℝ) (σ : Finset (FussVtx B)) : B →₀ ℝ :=
  -∑ x ∈ σ, η (x.root, x.colour) • x.pt

/-- The left translation `(a, p) ↦ (a, k p)` of the vertices. -/
noncomputable def tk {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (k : W) (v : FussVtx B) :
    FussVtx B :=
  ⟨v.root, v.colour, CoxeterSystem.geometricRepresentation cs k v.pt⟩

section Proof

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem eq_sum_simple (y : B →₀ ℝ) : y = ∑ k ∈ y.support, y k • simpleRoot k := by
  calc y = y.sum Finsupp.single := (Finsupp.sum_single y).symm
    _ = _ := by
      unfold Finsupp.sum
      refine Finset.sum_congr rfl ?_
      intro k _
      simp [simpleRoot]

theorem form_nonneg_of_nonneg {β x : B →₀ ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hx : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) x) :
    0 ≤ F16.CoxeterMatrix.geometricForm M β x := by
  rw [eq_sum_simple β, LinearMap.BilinForm.sum_left]
  apply Finset.sum_nonneg
  intro k _
  rw [LinearMap.BilinForm.smul_left]
  exact mul_nonneg (hβ k) (hx k)

theorem neg_pos_of_form_neg [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {β x : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hx : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) x)
    (hneg : F16.CoxeterMatrix.geometricForm M β x < 0) : -β ∈ positiveRoots cs := by
  have hd := (F9.Glue.root_nonneg_or_nonpos cs β hβ).1
  rcases hd with hnn | hnp
  · exact absurd (form_nonneg_of_nonneg (M := M) hnn hx) (not_le.mpr hneg)
  · refine ⟨(F16.Glue.neg_mem_roots_iff cs β).mpr hβ, ?_⟩
    intro i
    have := hnp i
    simp only [Finsupp.coe_neg, Pi.neg_apply]
    linarith

/-- The vertex `(a, z λ(a))`. -/
noncomputable def vtxL (cs : CoxeterSystem M W) (χ : Bicolouring cs) (z : W) (a : (B →₀ ℝ) × ℕ) : FussVtx B :=
  ⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩

open Classical in
theorem mem_Tset [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) (x : (B →₀ ℝ) × ℕ) :
    x ∈ Tset cs χ m ρ C z ↔ x ∈ Dset χ m ρ C ∨
      (x ∈ C ∧ IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C x))) := by
  unfold Tset
  rw [Finset.mem_union, Finset.mem_filter]

open Classical in
theorem pf_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    pf χ f z = f.image (vtxL cs χ z) := rfl

theorem geo_inv (cs : CoxeterSystem M W) (k : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs k⁻¹ (CoxeterSystem.geometricRepresentation cs k x) = x := by
  show (CoxeterSystem.geometricRepresentation cs k⁻¹ * CoxeterSystem.geometricRepresentation cs k) x = x
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

theorem tk_inj (cs : CoxeterSystem M W) (k : W) : Function.Injective (tk cs k) := by
  intro v w h
  cases v
  cases w
  simp only [tk, FussVtx.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := congrArg (CoxeterSystem.geometricRepresentation cs k⁻¹) h3
  rw [geo_inv, geo_inv] at h4
  rw [h1, h2, h4]

open Classical in
theorem pf_mul (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (k z : W) :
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
theorem cpfL_tk [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (k : W)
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
theorem cpfL_tk_surj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (k : W)
    (S : Finset (FussVtx B)) (hS : S ∈ cpfL cs χ m) : ∃ S' : Finset (FussVtx B), S = S'.image (tk cs k) := by
  simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists] at hS
  obtain ⟨f, z, _, rfl⟩ := hS
  refine ⟨pf χ f (k⁻¹ * z), ?_⟩
  rw [← pf_mul, mul_inv_cancel_left]

/-- Interval-shelling data are carried by an injective map that preserves the complex. -/
theorem ivData_map {V : Type} [DecidableEq V] (φ : V → V) (hφ : Function.Injective φ) (K : Finset (Finset V))
    (hK1 : ∀ S : Finset V, S ∈ K ↔ S.image φ ∈ K) (hK2 : ∀ S ∈ K, ∃ S' : Finset V, S = S'.image φ) (n N : ℕ) (Fc τ : ℕ → Finset V)
    (h : LFR2A1.IvData K n N Fc τ) :
    LFR2A1.IvData K n N (fun i => (Fc i).image φ) (fun i => (τ i).image φ) := by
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

open Classical in
theorem pf_inj {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : W) :
    Function.Injective (fun a : (B →₀ ℝ) × ℕ =>
      (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B)) := by
  intro a b h
  simp only [FussVtx.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

open Classical in
theorem pf_card {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    (pf χ f z).card = f.card := by
  unfold pf
  convert Finset.card_image_of_injective f (pf_inj χ z)

open Classical in
theorem pf_sub_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f g : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    pf χ f z ⊆ pf χ g z ↔ f ⊆ g := by
  unfold pf
  convert Finset.image_subset_image_iff (pf_inj χ z)

open Classical in
theorem Tset_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) : Tset cs χ m ρ C z ⊆ C := by
  intro x hx
  unfold Tset at hx
  rcases Finset.mem_union.mp hx with h | h
  · unfold Dset at h
    exact (Finset.mem_filter.mp h).1
  · exact (Finset.mem_filter.mp h).1

open Classical in
theorem gammaP_sub [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    {f C : Finset ((B →₀ ℝ) × ℕ)} (hC : C ∈ gammaP χ m) (hf : f ⊆ C) : f ∈ gammaP χ m := by
  unfold gammaP at hC ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
  exact ⟨hf.trans hC.1, fun a ha b hb hab => hC.2 a (hf ha) b (hf hb) hab⟩

open Classical in
theorem sub_pf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W)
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

open Classical in
/-- a listing in the order of
Theorem 5.1 (A) gives interval-shelling data of `CPF^(m)(W)` with facets `[C_i, z_i]` and restriction faces
`[T(C_i, z_i), z_i]`. -/
theorem ivData_paper (h52 : THM52) (h43 : LEM43B) {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W)
    (hL : IsPaperList cs χ m ρ N Cs zs) :
    LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N (fun i => pf χ (Cs i) (zs i))
      (fun i => pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i)) := by
  refine ⟨fun i hi => ⟨?_, ?_, ?_⟩, ?_⟩
  · show (pf χ (Cs i) (zs i)).card = Fintype.card B
    rw [pf_card]
    exact (hL.1 i hi).2
  · exact (pf_sub_iff χ _ _ _).2 (Tset_sub cs χ m ρ _ _)
  · intro S hS
    obtain ⟨f, hf, rfl⟩ := sub_pf χ (Cs i) (zs i) S hS
    have hmem : pf χ f (zs i) ∈ cpfL cs χ m := by
      simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
      exact ⟨f, zs i, gammaP_sub χ m (hL.1 i hi).1 hf, rfl⟩
    show (pf χ f (zs i) ∈ cpfL cs χ m ∧ ∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j)) ↔
      pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i) ⊆ pf χ f (zs i)
    rw [pf_sub_iff, ← h52 B W M cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf]
    exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩
  · intro S hS
    simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists] at hS
    obtain ⟨f, z, hp, rfl⟩ := hS
    obtain ⟨C, hC, hfC⟩ := h43 B W M cs hirr χ m hm f hp
    obtain ⟨i, hi, hCi, hzi⟩ := hL.2.1 C z hC
    refine ⟨i, hi, ?_⟩
    show pf χ f z ⊆ pf χ (Cs i) (zs i)
    rw [hCi, hzi]
    exact (pf_sub_iff χ f C z).2 hfC

theorem mem_filter_any {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

theorem mem_image_any {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {y : β} :
    y ∈ @Finset.image α β inst f s ↔ ∃ x ∈ s, f x = y := @Finset.mem_image α β inst f s y

theorem mem_univ_any {α : Type*} {inst : Fintype α} (x : α) : x ∈ @Finset.univ α inst := @Finset.mem_univ α inst x

open Classical in
/-- `CPF^(m)(W)` (points `z λ(a)`, faces of `gammaP`) is a simplicial complex. -/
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

open Classical in
/-- if `σ(k⁻¹) v_σ` lies in the closed fundamental chamber, then every
`m`-cluster facet `[C, z]` containing `σ` has `σ` inside `[T(C, k⁻¹ z), z]`, the restriction face (7.8) of the
`k`-translated order. -/
theorem core [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ) (η : (B →₀ ℝ) × ℕ → ℝ)
    (h44 : L44) (hS : SIGN cs χ m ρ η) (σ : Finset (FussVtx B)) (k : W)
    (hk : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs k⁻¹ (vSig η σ)))
    (C : Finset ((B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : W) (hσ : σ ⊆ pf χ C z) :
    σ ⊆ pf χ (Tset cs χ m ρ C (k⁻¹ * z)) z := by
  intro x hx
  have hxF := hσ hx
  rw [pf_eq] at hxF
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxF
  rw [pf_eq]
  refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
  rw [mem_Tset]
  by_cases hD : a ∈ Dset χ m ρ C
  · exact Or.inl hD
  · refine Or.inr ⟨ha, ?_⟩
    obtain ⟨hrpos, horth, -⟩ := h44 B W M cs hirr χ m hm C hC a ha
    have hsum : F16.CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C a)) (vSig η σ) =
        -(η a * F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C a) (lamL χ a)) := by
      unfold vSig
      rw [map_neg, map_sum]
      congr 1
      rw [Finset.sum_eq_single (vtxL cs χ z a)]
      · simp only [map_smul, smul_eq_mul, vtxL, Prod.mk.eta]
        rw [F16.Glue.geometricForm_geometricRepresentation]
      · intro y hy hne
        have hyF := hσ hy
        rw [pf_eq] at hyF
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyF
        have hba : b ≠ a := by
          rintro rfl
          exact hne rfl
        simp only [map_smul, smul_eq_mul, vtxL]
        rw [F16.Glue.geometricForm_geometricRepresentation, horth b hb hba, mul_zero]
      · intro h
        exact absurd hx h
    have hpos := hS.2 C hC a ha hD
    rw [map_smul, smul_eq_mul] at hpos
    have hlt : F16.CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C a)) (vSig η σ) < 0 := by
      rw [hsum]
      linarith
    have hlt' : F16.CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs (k⁻¹ * z) (wallR cs (lamL χ) C a))
        (CoxeterSystem.geometricRepresentation cs k⁻¹ (vSig η σ)) < 0 := by
      have hmul : CoxeterSystem.geometricRepresentation cs (k⁻¹ * z) (wallR cs (lamL χ) C a) =
          CoxeterSystem.geometricRepresentation cs k⁻¹
            (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C a)) := by
        rw [map_mul]; rfl
      rw [hmul, F16.Glue.geometricForm_geometricRepresentation]
      exact hlt
    exact neg_pos_of_form_neg cs (F16.Glue.geometricRepresentation_mem_roots cs _ hrpos.1) hk hlt'

end Proof

/-- For every nonempty face `σ` of `CPF^(m)(W)`:
(1) for every `k` with `σ(k⁻¹) v_σ` in the closed fundamental chamber, every `m`-cluster facet `[C, z]` containing `σ`
has `σ` inside `[T(C, k⁻¹ z), z]`;
(2) such a `k` exists, and for every listing `(C_i, z_i)` in the order of Theorem 5.1 (A) the `k`-translated facets
`[C_i, k z_i]` with the faces `[T(C_i, z_i), k z_i]` are interval-shelling data of `CPF^(m)(W)` with (7.4): `σ ⊆ [C_i, k z_i]`
implies `σ ⊆ [T(C_i, z_i), k z_i]`;
(3) (7.5): the costar of `σ` is a complex, has interval-shelling data with facets of `|B|` vertices, is shellable, and
has the dimension of `CPF^(m)(W)`. -/
theorem unitProof_FC1P (h52 : THM52) (h43 : LEM43B) (h44 : L44) {B W : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ)
    (η : (B →₀ ℝ) × ℕ → ℝ) (hS : SIGN cs χ m ρ η) (hLE : LISTEX cs χ m ρ)
    (σ : Finset (FussVtx B)) (hσK : σ ∈ cpfL cs χ m) (hσ : σ.Nonempty) :
    (∀ k : W, (∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs k⁻¹ (vSig η σ))) →
      ∀ C, IsCl χ m C → ∀ z : W, σ ⊆ pf χ C z → σ ⊆ pf χ (Tset cs χ m ρ C (k⁻¹ * z)) z) ∧
    ∃ k : W, (∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs k⁻¹ (vSig η σ))) ∧
      (∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N (fun i => pf χ (Cs i) (k * zs i))
          (fun i => pf χ (Tset cs χ m ρ (Cs i) (zs i)) (k * zs i)) ∧
        ∀ i < N, σ ⊆ pf χ (Cs i) (k * zs i) → σ ⊆ pf χ (Tset cs χ m ρ (Cs i) (zs i)) (k * zs i)) ∧
      IsComplex (LFR2A1.costar (cpfL cs χ m) σ) ∧
      (∃ (N' : ℕ) (Fc' τ' : ℕ → Finset (FussVtx B)),
        LFR2A1.IvData (LFR2A1.costar (cpfL cs χ m) σ) (Fintype.card B) N' Fc' τ') ∧
      SHL.Shellable (LFR2A1.costar (cpfL cs χ m) σ) ∧
      dim (LFR2A1.costar (cpfL cs χ m) σ) = dim (cpfL cs χ m) := by
  classical
  have hcore := fun k hk C hC z hz => core cs hirr χ m hm ρ η h44 hS σ k hk C hC z hz
  refine ⟨hcore, ?_⟩
  obtain ⟨w, hw⟩ := F24.Glue.exists_mem_closedChamber cs (vSig η σ)
  have hw' : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w (vSig η σ)) := (F24.Glue.mem_closedChamber_iff M _).1 hw
  have hk : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs (w⁻¹)⁻¹ (vSig η σ)) := by simpa using hw'
  have hlist : ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
      LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N (fun i => pf χ (Cs i) (w⁻¹ * zs i))
        (fun i => pf χ (Tset cs χ m ρ (Cs i) (zs i)) (w⁻¹ * zs i)) ∧
      ∀ i < N, σ ⊆ pf χ (Cs i) (w⁻¹ * zs i) → σ ⊆ pf χ (Tset cs χ m ρ (Cs i) (zs i)) (w⁻¹ * zs i) := by
    intro N Cs zs hL
    refine ⟨?_, ?_⟩
    · have hiv := ivData_map (tk cs w⁻¹) (tk_inj cs w⁻¹) (cpfL cs χ m) (cpfL_tk cs χ m w⁻¹)
        (cpfL_tk_surj cs χ m w⁻¹) (Fintype.card B) N _ _ (ivData_paper h52 h43 M cs hirr χ m hm ρ hρ N Cs zs hL)
      simp only [← pf_mul] at hiv
      exact hiv
    · intro i hi hsub
      have := hcore w⁻¹ hk (Cs i) (hL.1 i hi) (w⁻¹ * zs i) hsub
      rwa [inv_inv, mul_inv_cancel_left] at this
  refine ⟨w⁻¹, hk, hlist, ?_⟩
  obtain ⟨N, Cs, zs, hL⟩ := hLE
  obtain ⟨hiv, h112⟩ := hlist N Cs zs hL
  obtain ⟨-, -, ⟨N', e, -, -, -, hIv⟩, hcx, hsh, hdim⟩ :=
    LFR2A1.A1_shelling_criterion (cpfL cs χ m) (Fintype.card B) N _ _ σ (cpfL_isComplex cs χ m) hiv hσK hσ h112
  exact ⟨hcx, ⟨N', _, _, hIv⟩, hsh, hdim⟩

end P1FCP
