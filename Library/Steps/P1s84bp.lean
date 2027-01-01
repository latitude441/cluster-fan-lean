/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1s84i
public import Library.Steps.P1i72

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1S84BP

open F1 F16 FUSS P1OF Classical

/-- The faces of the complex of a family: the `[f, z]` of `cpfL` with `f` inside a cluster of the family (the faces of the facets `[C, z]`, `C` in the family). -/
noncomputable def famFaces {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Finset (Finset (FUSS.FussVtx B)) :=
  (cpfL cs κ m).filter fun S => ∃ (f C : Finset ((B →₀ ℝ) × ℕ)) (z : W), Fam C ∧ f ⊆ C ∧ S = pf κ f z

/-- `φ` is a family of cochains dual to the integral block basis `β`: the pairing `Σ_F φ(C, u)(F) β(C', u')(F)` over the facets `F` of `Δ`
(the values of the integral chain `β` read in `k` through their numerators) is `1` on the same block and `0` on distinct blocks. -/
noncomputable def DualBasis {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (Δ : Finset (Finset (FUSS.FussVtx B))) {k : Type} [Field k]
    (β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) → ℚ)
    (φ : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) → k) : Prop :=
  ∀ p q : Finset ((B →₀ ℝ) × ℕ) × W, Fam p.1 → Fam q.1 →
    ∑ F ∈ Δ.filter (fun G => G.card = Fintype.card B), φ p.1 p.2 F * (((β q.1 q.2 F).num : ℤ) : k)
      = if P1I72.BlkEq cs κ m ρ p q then 1 else 0

/-- Proposition 8.4, last sentences, for one family `(κ, ρ, Fam)` with complex `Δ`. -/
def PROP84BF {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (Δ : Finset (Finset (FUSS.FussVtx B))) : Prop :=
  ∀ (k : Type) [Field k] (c : Fin (Fintype.card B) → FUSS.FussVtx B → k),
    (∀ F ∈ Δ, F.card = Fintype.card B → LinearIndependent k (fun v : F => fun l => c l v)) →
    (∀ (l : Fin (Fintype.card B)) (w : W) (v : FUSS.FussVtx B), c l (P1S8.act cs w v) = c l v) →
    ∀ (d0 d : Finset ((B →₀ ℝ) × ℕ) → Finset (FUSS.FussVtx B) → ℚ)
      (x : Finset ((B →₀ ℝ) × ℕ) → W → Finset ((B →₀ ℝ) × ℕ) → W → ℤ)
      (β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) → ℚ),
      P1I72.SpecZ cs κ m ρ Fam d0 d x β →
      (∃ φ : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) → k, DualBasis cs κ m ρ Fam Δ β φ) ∧
      ∀ φ : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) → k, DualBasis cs κ m ρ Fam Δ β φ →
        (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (y : Finset ((B →₀ ℝ) × ℕ) × W → k),
          (∀ p ∈ s, Fam p.1) → (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ P1I72.BlkEq cs κ m ρ p q) →
          ∑ p ∈ s, y p • P1S8.topMap ρ Δ c (φ p.1 p.2) = 0 → ∀ p ∈ s, y p = 0) ∧
        (∀ a ∈ P1LEV.degPart k Δ c (Fintype.card B),
          ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (y : Finset ((B →₀ ℝ) × ℕ) × W → k),
            (∀ p ∈ s, Fam p.1) ∧ a = ∑ p ∈ s, y p • P1S8.topMap ρ Δ c (φ p.1 p.2)) ∧
        (∀ (w : W) (f : P1LEV.ArtRed k Δ c →ₐ[k] P1LEV.ArtRed k Δ c),
          (∀ v, f (P1LEV.red k Δ c (MvPolynomial.X v)) = P1LEV.red k Δ c (MvPolynomial.X (P1S8.act cs w v))) →
          ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C →
            f (P1S8.topMap ρ Δ c (φ C u)) = (-1 : k) ^ cs.length w • P1S8.topMap ρ Δ c (φ C (w * u)))

def UNIT_P1S84BP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      PROP84BF cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) (famFaces cs (P1T51B.swapC χ) m (P1HOM.Fam χ m))

end P1S84BP

namespace HXP1S84BPAux

open F1 F16 FUSS P1OF P1HOM P1REL P1I72 P1S84BP P1S8 Classical
open scoped BigOperators

open private Admissible positive_admissible pf_mem wf_one wf_mul wf_inv
  incidence incidence_witness boundary_restrict boundary_square from Library.Steps.P1hom
open private family_intervals from Library.Steps.P1rel
open private act_injective image_act_inv delta_image_act topLinear redAlg from Library.Steps.P1s84i

noncomputable section

set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

section Algebra

private def intPair {ι k : Type} [Fintype ι] [Field k] (φ : ι → k) : (ι → ℤ) →ₗ[ℤ] k where
  toFun x := ∑ i, (x i : k) * φ i
  map_add' x y := by simp [Int.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [zsmul_eq_mul, Int.cast_mul, Finset.mul_sum, mul_assoc]

private theorem represent_functional {ι k : Type} [Fintype ι] [Field k]
    (L : (ι → ℤ) →ₗ[ℤ] k) : ∃ φ, intPair φ = L := by
  classical
  refine ⟨fun i => L (Pi.single i 1), ?_⟩
  apply LinearMap.ext
  intro x
  change (∑ i, (x i : k) * L (Pi.single i 1)) = L x
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul]

/-- The kernel of a map into a finite free abelian group is an integral direct summand. -/
private theorem split_kernel {A ι : Type} [AddCommGroup A] [Fintype ι]
    (D : A →ₗ[ℤ] (ι → ℤ)) :
    ∃ (s : D.range →ₗ[ℤ] A) (p : A →ₗ[ℤ] D.ker),
      (∀ b, D.rangeRestrict (s b) = b) ∧
      (∀ a, (p a : A) = a - s (D.rangeRestrict a)) := by
  let : Module.Free ℤ D.range :=
    Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ ι) D.range).2
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.surjective_rangeRestrict)
  have hs' (b : D.range) : D.rangeRestrict (s b) = b := LinearMap.congr_fun hs b
  refine ⟨s, (LinearMap.id - s.comp D.rangeRestrict).codRestrict D.ker ?_, hs', fun _ => rfl⟩
  intro a
  change D (a - s (D.rangeRestrict a)) = 0
  rw [map_sub, sub_eq_zero]
  exact (congrArg Subtype.val (hs' (D.rangeRestrict a))).symm

/-- Exactness over the integers gives an extension of any functional annihilating the top cycles. -/
private theorem factor_functional {A ι η k : Type} [AddCommGroup A]
    [Fintype ι] [Fintype η] [Field k]
    (D : A →ₗ[ℤ] (ι → ℤ)) (D' : (ι → ℤ) →ₗ[ℤ] (η → ℤ)) (hex : D.range = D'.ker)
    (L : A →ₗ[ℤ] k) (hL : ∀ x : D.ker, L x = 0) :
    ∃ N : (ι → ℤ) →ₗ[ℤ] k, ∀ x, N (D x) = L x := by
  obtain ⟨s, p, _, hp⟩ := split_kernel D
  obtain ⟨s', p', hs', hp'⟩ := split_kernel D'
  let j : D'.ker →ₗ[ℤ] D.range := (LinearEquiv.ofEq _ _ hex.symm).toLinearMap
  refine ⟨L.comp (s.comp (j.comp p')), fun x => ?_⟩
  have hDx : D' (D x) = 0 :=
    LinearMap.mem_ker.mp (hex ▸ (LinearMap.mem_range_self D x))
  have hzero : D'.rangeRestrict (D x) = 0 := Subtype.ext hDx
  have hx : j (p' (D x)) = D.rangeRestrict x := by
    apply Subtype.ext
    change (p' (D x) : ι → ℤ) = D x
    rw [hp', hzero, map_zero, sub_zero]
  have h := hL (p x)
  rw [hp, map_sub, sub_eq_zero] at h
  change L (s (j (p' (D x)))) = L x
  rw [hx, h]

private theorem finite_representatives {ι : Type} (A : Finset ι) (r : ι → ι → Prop)
    (hr : Equivalence r) :
    ∃ S : Finset ι, S ⊆ A ∧ (∀ p ∈ A, ∃ q ∈ S, r p q) ∧
      ∀ p ∈ S, ∀ q ∈ S, r p q → p = q := by
  classical
  let R : Setoid ι := ⟨r, hr⟩
  let key : ι → Quotient R := Quotient.mk R
  let Q := A.image key
  have hQ (i : Q) : ∃ p ∈ A, key p = i.val := Finset.mem_image.mp i.property
  choose rep hrep hrepeq using hQ
  refine ⟨Q.attach.image rep, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hrep i
  · intro p hp
    let i : Q := ⟨key p, Finset.mem_image_of_mem _ hp⟩
    have h : key p = key (rep i) := (hrepeq i).symm
    exact ⟨rep i, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), Quotient.exact h⟩
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have h : key (rep i) = key (rep j) := Quotient.sound hpq
    rw [hrepeq, hrepeq] at h
    exact congrArg rep (Subtype.ext h)

private def combine {ι A : Type} [Fintype ι] [AddCommGroup A]
    (b : ι → A) : (ι → ℤ) →ₗ[ℤ] A where
  toFun x := ∑ i, x i • b i
  map_add' x y := by
    change (∑ i, (x i + y i) • b i) = _
    simp only [add_zsmul, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i, (a * x i) • b i) = a • ∑ i, x i • b i
    simp only [mul_zsmul, Finset.smul_sum]

private theorem combine_single {ι A : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (b : ι → A) (i : ι) : combine b (Pi.single i 1) = b i := by
  change (∑ j, (Pi.single (M := fun _ : ι => ℤ) i 1) j • b j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem pair_unit_left {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
    (i : ι) (x : ι → ℤ) : intPair (Pi.single i 1 : ι → k) x = (x i : k) := by
  change (∑ j, (x j : k) * (Pi.single (M := fun _ : ι => k) i 1) j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem pair_unit_right {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
    (φ : ι → k) (i : ι) : intPair φ (Pi.single i 1) = φ i := by
  change (∑ j, ((Pi.single (M := fun _ : ι => ℤ) i 1) j : k) * φ j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

end Algebra

section Chains

variable {B : Type}
local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ

private noncomputable def extend {ι K : Type} [Zero K] (S : Finset ι) (x : S → K) (i : ι) : K :=
  if h : i ∈ S then x ⟨i, h⟩ else 0

private theorem extend_mem {ι K : Type} [Zero K] (S : Finset ι) (x : S → K) (i : S) :
    extend S x i = x i := by
  simp [extend, i.property]

private theorem extend_notMem {ι K : Type} [Zero K] (S : Finset ι) (x : S → K)
    {i : ι} (hi : i ∉ S) : extend S x i = 0 := by simp [extend, hi]

private def rationalChain (S : Finset Face) : (S → ℤ) →ₗ[ℤ] Chain where
  toFun x := extend S (fun i => (x i : ℚ))
  map_add' x y := by
    funext F
    by_cases h : F ∈ S <;> simp [extend, h, Int.cast_add]
  map_smul' a x := by
    funext F
    by_cases h : F ∈ S <;> simp [extend, h, zsmul_eq_mul, Int.cast_mul]

private theorem rational_at (S : Finset Face) (x : S → ℤ) (F : S) :
    rationalChain S x F = (x F : ℚ) := extend_mem S (fun i => (x i : ℚ)) F

private theorem rational_off (S : Finset Face) (x : S → ℤ) {F : Face} (h : F ∉ S) :
    rationalChain S x F = 0 := extend_notMem S (fun i => (x i : ℚ)) h

private theorem rationalChain_injective (S : Finset Face) : Function.Injective (rationalChain S) := by
  intro x y h
  funext F
  apply Rat.intCast_injective
  exact (rational_at S x F).symm.trans ((congrFun h F).trans (rational_at S y F))

private theorem rationalChain_integral (S : Finset Face) (x : S → ℤ) :
    IsIntCh (rationalChain S x) := by
  intro F
  by_cases h : F ∈ S
  · exact ⟨x ⟨F, h⟩, rational_at S x ⟨F, h⟩⟩
  · exact ⟨0, by simpa only [Int.cast_zero] using rational_off S x h⟩

private theorem rationalChain_values (S : Finset Face) {z : Chain} (hz : IsIntCh z)
    (hS : ∀ F, z F ≠ 0 → F ∈ S) :
    rationalChain S (fun i => (z i).num) = z := by
  funext F
  by_cases h : F ∈ S
  · rw [show rationalChain S (fun i => (z i).num) F = ((z F).num : ℚ) from
      rational_at S _ ⟨F, h⟩]
    obtain ⟨a, ha⟩ := hz F
    simp [ha]
  · exact (rational_off S _ h).trans (not_ne_iff.mp (mt (hS F) h)).symm

private def incidenceInt (ρ : Label → ℕ) (F G : Face) : ℤ :=
  ∑ v ∈ F, if F.erase v = G then (-1 : ℤ) ^ P1S8.rk ρ F v else 0

private theorem erase_instance {ι : Type} (F : Finset ι) (v : ι) (i j : DecidableEq ι) :
    @Finset.erase ι i F v = @Finset.erase ι j F v := by
  rw [Subsingleton.elim i j]

private theorem cast_incidence (ρ : Label → ℕ) (F G : Face) :
    (incidenceInt ρ F G : ℚ) = incidence ρ F G := by
  simp only [incidenceInt, incidence, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hs : (-1 : ℚ) ^ rk ρ F v = sgnV ρ F v := by
    unfold rk sgnV
    apply congrArg (fun S : Face => (-1 : ℚ) ^ S.card)
    exact @Finset.filter_congr_decidable _ F
      (fun u => ρ (u.root, u.colour) < ρ (v.root, v.colour)) _ _
  rw [Int.cast_ite, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero, hs]
  congr 1
  exact congrArg (fun T : Face => T = G) (erase_instance F v _ _)

private def boundaryInt (ρ : Label → ℕ) (S T : Finset Face) : (S → ℤ) →ₗ[ℤ] (T → ℤ) where
  toFun x G := ∑ F : S, incidenceInt ρ F G * x F
  map_add' x y := by
    funext G
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext G
    simp [Finset.mul_sum, mul_left_comm]

variable {W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}

private theorem boundaryInt_eq {S T : Finset Face} (hS : S ⊆ cpfL cs κ m) (x : S → ℤ) (G : T) :
    ((boundaryInt ρ S T x G : ℤ) : ℚ) = bdCh cs κ m ρ (rationalChain S x) G := by
  rw [boundary_restrict ρ _ hS (fun F hF => by
    by_contra hn
    exact hF (rational_off _ _ hn))]
  rw [← Finset.sum_coe_sort S (fun F => incidence ρ F G * rationalChain S x F)]
  change ((∑ F : S, incidenceInt ρ F G * x F : ℤ) : ℚ) = _
  simp only [Int.cast_sum, Int.cast_mul, cast_incidence, rational_at]

private theorem boundaryInt_support {S : Finset Face} (hS : S ⊆ cpfL cs κ m)
    (x : S → ℤ) {G : Face} (hG : bdCh cs κ m ρ (rationalChain S x) G ≠ 0) :
    ∃ F ∈ S, ∃ v ∈ F, F.erase v = G := by
  rw [boundary_restrict ρ _ hS (fun F hF => by
    by_contra hn
    exact hF (rational_off _ _ hn))] at hG
  by_contra! h
  apply hG
  apply Finset.sum_eq_zero
  intro F hF
  have hi : incidence ρ F G = 0 := by
    by_contra hn
    obtain ⟨v, hv, he⟩ := incidence_witness ρ hn
    exact h F hF v hv ((erase_instance F v _ _).trans he)
  simp [hi]

private theorem boundaryInt_zero {S T : Finset Face} (hS : S ⊆ cpfL cs κ m)
    (hT : ∀ F ∈ S, ∀ v ∈ F, F.erase v ∈ T) (x : S → ℤ) :
    boundaryInt ρ S T x = 0 ↔ bdCh cs κ m ρ (rationalChain S x) = 0 := by
  constructor
  · intro hx
    funext G
    by_contra hn
    obtain ⟨F, hF, v, hv, rfl⟩ := boundaryInt_support hS x hn
    have e := boundaryInt_eq (ρ := ρ) hS x (⟨F.erase v, hT F hF v hv⟩ : T)
    rw [hx] at e
    exact hn (by simpa using e.symm)
  · intro hx
    funext G
    have h := boundaryInt_eq (ρ := ρ) hS x G
    rw [hx] at h
    exact Rat.intCast_injective (by simpa using h)

private theorem boundaryInt_values {S T : Finset Face} (hS : S ⊆ cpfL cs κ m)
    (hT : ∀ F ∈ S, ∀ v ∈ F, F.erase v ∈ T) (x : S → ℤ) :
    rationalChain T (boundaryInt ρ S T x) = bdCh cs κ m ρ (rationalChain S x) := by
  funext G
  by_cases h : G ∈ T
  · exact (rational_at T _ ⟨G, h⟩).trans (boundaryInt_eq hS x ⟨G, h⟩)
  · rw [rational_off _ _ h]
    by_contra hn
    obtain ⟨F, hF, v, hv, rfl⟩ := boundaryInt_support hS x (Ne.symm hn)
    exact h (hT F hF v hv)

private theorem transpose_boundary {k : Type} [Field k] (ρ : Label → ℕ) {S T : Finset Face}
    (hT : ∀ F ∈ S, ∀ v ∈ F, F.erase v ∈ T) (ψ : T → k) (x : S → ℤ) :
    intPair (fun F : S => cob ρ (extend T ψ) F) x = intPair ψ (boundaryInt ρ S T x) := by
  classical
  have h (F : S) : cob ρ (extend T ψ) F =
      ∑ G : T, (incidenceInt ρ F G : k) * ψ G := by
    unfold cob incidenceInt
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    let G : T := ⟨F.val.erase v, hT F F.property v hv⟩
    rw [Finset.sum_eq_single G]
    · have hG : extend T ψ (F.val.erase v) = ψ G := extend_mem T ψ G
      rw [hG]
      simp [G, Int.cast_pow]
    · intro H _ hHG
      have he : F.val.erase v ≠ H.val := fun e => hHG (Subtype.ext e.symm)
      simp [he]
    · simp
  change (∑ F : S, (x F : k) * cob ρ (extend T ψ) F) =
    ∑ G : T, ((∑ F : S, incidenceInt ρ F G * x F : ℤ) : k) * ψ G
  simp only [h, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def evaluate {k : Type} [Field k] (S : Finset Face) (z : Chain) : (Face → k) →ₗ[k] k where
  toFun φ := ∑ F ∈ S, φ F * (z F).num
  map_add' φ ψ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a φ := by simp [smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem evaluate_eq_pair {k : Type} [Field k] (S : Finset Face) (z : Chain) (φ : Face → k) :
    evaluate S z φ = intPair (fun F : S => φ F) (fun F : S => (z F).num) := by
  change (∑ F ∈ S, φ F * ((z F).num : k)) = ∑ F : S, ((z F).num : k) * φ F
  rw [Finset.sum_coe_sort S (fun F => ((z F).num : k) * φ F)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

section Parking

variable {family : Finset ((B →₀ ℝ) × ℕ) → Prop}
local notation "Pair" => Finset Label × W
local notation "n" => Fintype.card B
local notation "Δ" => famFaces cs κ m family
local notation "Facets" => (Finset.filter (fun F : Face => Finset.card F = n) Δ)
local notation "Ridges" => (Finset.filter (fun F : Face => Finset.card F + 1 = n) Δ)

private theorem faces_subset : Δ ⊆ cpfL cs κ m := Finset.filter_subset _ _

private theorem mem_family_faces (hcl : ∀ C, family C → IsCl κ m C) (F : Face) :
    F ∈ Δ ↔ InAll κ family F := by
  classical
  constructor
  · intro h
    obtain ⟨f, C, w, hC, hf, rfl⟩ := (Finset.mem_filter.mp h).2
    exact ⟨C, w, hC, (P1FCP.pf_sub_iff κ _ _ _).2 hf⟩
  · rintro ⟨C, w, hC, hF⟩
    have hcpf := P1FCP.cpfL_isComplex cs κ m
    have hmem := hcpf.2 _ (pf_mem (hcl C hC).1 w) _ hF
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf κ C w F hF
    exact Finset.mem_filter.mpr ⟨hmem, f, C, w, hC, hf, rfl⟩

private theorem family_closed (hcl : ∀ C, family C → IsCl κ m C) :
    ∀ F ∈ Δ, ∀ G ⊆ F, G ∈ Δ := by
  intro F hF G hG
  obtain ⟨C, w, hC, hF'⟩ := (mem_family_faces hcl F).1 hF
  exact (mem_family_faces hcl G).2 ⟨C, w, hC, hG.trans hF'⟩

private theorem mem_family_facets (hcl : ∀ C, family C → IsCl κ m C) (F : Face) :
    F ∈ Facets ↔ ∃ C w, family C ∧ F = pf κ C w := by
  constructor
  · intro h
    obtain ⟨hF, hn⟩ := Finset.mem_filter.mp h
    obtain ⟨C, w, hC, hFC⟩ := (mem_family_faces hcl F).1 hF
    have he := (P1FCP.pf_card κ C w).trans (hcl C hC).2
    exact ⟨C, w, hC, Finset.eq_of_subset_of_card_le hFC (by rw [he, hn])⟩
  · rintro ⟨C, w, hC, rfl⟩
    exact Finset.mem_filter.mpr ⟨(mem_family_faces hcl _).2
      ⟨C, w, hC, Finset.Subset.rfl⟩, (P1FCP.pf_card κ C w).trans (hcl C hC).2⟩

private theorem erase_facet (hcl : ∀ C, family C → IsCl κ m C) :
    ∀ F ∈ Facets, ∀ v ∈ F, F.erase v ∈ Ridges := by
  intro F hF v hv
  obtain ⟨hF, hn⟩ := Finset.mem_filter.mp hF
  exact Finset.mem_filter.mpr
    ⟨family_closed hcl F hF _ (Finset.erase_subset _ _), Finset.card_erase_add_one hv |>.trans hn⟩

private theorem integral_boundary_exact (hρ : IsLabOrd cs κ m ρ)
    (hcl : ∀ C, family C → IsCl κ m C) (hrel : RED714 cs κ m ρ family) :
    (boundaryInt ρ Facets Ridges).range = (boundaryInt ρ Ridges Δ).ker := by
  classical
  have hF : Facets ⊆ cpfL cs κ m := (Finset.filter_subset _ _).trans faces_subset
  have hR : Ridges ⊆ cpfL cs κ m := (Finset.filter_subset _ _).trans faces_subset
  have hR' : ∀ G ∈ Ridges, ∀ v ∈ G, G.erase v ∈ Δ :=
    fun G hG v _ => family_closed hcl G (Finset.mem_filter.mp hG).1 _ (Finset.erase_subset v G)
  ext x
  change (∃ y, boundaryInt ρ Facets Ridges y = x) ↔ boundaryInt ρ Ridges Δ x = 0
  constructor
  · rintro ⟨y, rfl⟩
    apply (boundaryInt_zero (ρ := ρ) hR hR' _).2
    rw [boundaryInt_values hF (erase_facet hcl) y]
    exact boundary_square hρ _
  · intro hx
    have hcycle := (boundaryInt_zero (ρ := ρ) hR hR' x).1 hx
    have hxI : IsSigCh κ family ((n : ℤ) - 2) (rationalChain Ridges x) := by
      refine ⟨rationalChain_integral _ _, fun G hG => ?_⟩
      have hmem : G ∈ Ridges := by
        by_contra hn
        exact hG (rational_off _ _ hn)
      obtain ⟨hΔ, hn⟩ := Finset.mem_filter.mp hmem
      exact ⟨(mem_family_faces hcl G).1 hΔ, by omega⟩
    obtain ⟨z, hz, hbd⟩ := hrel.1 ((n : ℤ) - 2) (by omega) _ hxI hcycle
    have hzS (F : Face) (h : z F ≠ 0) : F ∈ Facets := by
      obtain ⟨hF, hn⟩ := hz.2 F h
      exact Finset.mem_filter.mpr ⟨(mem_family_faces hcl F).2 hF, by omega⟩
    refine ⟨fun F => (z F).num, ?_⟩
    funext G
    apply Rat.intCast_injective
    rw [boundaryInt_eq hF, rationalChain_values _ hz.1 hzS, hbd]
    exact rational_at _ _ G

private theorem blk_equiv : Equivalence (BlkEq cs κ m ρ) where
  refl p := ⟨rfl, by simpa using wf_one (cs := cs) (κ := κ) (Dset κ m ρ p.1)⟩
  symm := by
    rintro ⟨C, u⟩ ⟨C', u'⟩ ⟨h, hw⟩
    change C = C' at h
    subst C'
    exact ⟨rfl, by simpa [mul_inv_rev] using wf_inv hw⟩
  trans := by
    rintro ⟨C, u⟩ ⟨C', u'⟩ ⟨C'', u''⟩ ⟨h, hw⟩ ⟨h', hw'⟩
    change C = C' at h
    change C' = C'' at h'
    subst C''
    subst C'
    exact ⟨rfl, by simpa [mul_assoc] using wf_mul hw hw'⟩

private theorem family_act (hcl : ∀ C, family C → IsCl κ m C)
    (w : W) {F : Face} (hF : F ∈ Δ) : F.image (P1S8.act cs w) ∈ Δ := by
  obtain ⟨C, z, hC, hsub⟩ := (mem_family_faces hcl F).1 hF
  apply (mem_family_faces hcl _).2
  refine ⟨C, w * z, hC, ?_⟩
  have h := Finset.image_subset_image (f := P1S8.act cs w) hsub
  have he : (pf κ C z).image (P1S8.act cs w) = pf κ C (w * z) := by
    ext v
    simp only [pf, P1FCP.mem_image_any]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by simp only [P1S8.act, F16.Glue.geometricRepresentation_mul_apply]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by simp only [P1S8.act, F16.Glue.geometricRepresentation_mul_apply]⟩
  exact he ▸ h

private theorem facet_act (hcl : ∀ C, family C → IsCl κ m C)
    (w : W) {F : Face} (hF : F ∈ Facets) : F.image (P1S8.act cs w) ∈ Facets := by
  obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hF
  exact Finset.mem_filter.mpr ⟨family_act hcl w hF,
    (Finset.card_image_of_injective _ (act_injective cs w)).trans hd⟩

variable {k : Type} [Field k]

private theorem family_topMap_equivariant (hcl : ∀ C, family C → IsCl κ m C) (hρ : IsLabOrd cs κ m ρ)
    (c : Fin n → FussVtx B → k) (w : W) (hc : ∀ i v, c i (P1S8.act cs w v) = c i v)
    (f : P1LEV.ArtRed k Δ c →ₐ[k] P1LEV.ArtRed k Δ c)
    (hf : ∀ v, f (P1LEV.red k Δ c (MvPolynomial.X v)) =
      P1LEV.red k Δ c (MvPolynomial.X (P1S8.act cs w v))) (φ : Face → k) :
    f (topMap ρ Δ c φ) = topMap ρ Δ c (fun F => φ (F.image (P1S8.act cs w⁻¹))) := by
  classical
  have hr (F : Face) (hF : F ∈ Δ) :=
    HXP1S84IAux.parking_rank cs κ m (cpfL cs κ m) (Or.inl rfl) ρ hρ.1 F (faces_subset hF)
  unfold topMap
  rw [map_sum]
  refine Finset.sum_bij' (fun F _ => F.image (P1S8.act cs w))
    (fun F _ => F.image (P1S8.act cs w⁻¹)) (fun _ hF => facet_act hcl w hF)
    (fun _ hF => facet_act hcl w⁻¹ hF) (fun F _ => image_act_inv cs w F)
    (fun F _ => by simpa only [inv_inv] using image_act_inv cs w⁻¹ F) ?_
  intro F hF
  obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hF
  dsimp only
  rw [image_act_inv cs w F, delta_image_act cs ρ c w hc F hd
    (hr F hF) (hr _ (family_act hcl w hF))]
  simp only [map_smul]
  change φ F • (delta ρ c F • f (redAlg Δ c (∏ v ∈ F, MvPolynomial.X v))) =
    φ F • (delta ρ c F • redAlg Δ c (∏ v ∈ F.image (P1S8.act cs w), MvPolynomial.X v))
  simp only [map_prod]
  rw [Finset.prod_image (act_injective cs w).injOn]
  exact congrArg (fun x => φ F • (delta ρ c F • x))
    (Finset.prod_congr rfl fun v _ => hf v)

private theorem family_representatives (hcl : ∀ C, family C → IsCl κ m C) :
    ∃ S : Finset Pair, (∀ p ∈ S, family p.1) ∧
      (∀ p, family p.1 → ∃ q ∈ S, BlkEq cs κ m ρ p q) ∧
      ∀ p ∈ S, ∀ q ∈ S, BlkEq cs κ m ρ p q → p = q := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let A := ((gammaP κ m).filter family).product (Finset.univ : Finset W)
  have hA (p : Pair) : p ∈ A ↔ family p.1 := by
    rcases p with ⟨C, u⟩
    exact ⟨fun h => (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2,
      fun h => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hcl C h).1, h⟩, Finset.mem_univ u⟩⟩
  obtain ⟨S, hS, hrep, hd⟩ := finite_representatives A (BlkEq cs κ m ρ) blk_equiv
  exact ⟨S, fun p hp => (hA p).1 (hS hp), fun p hp => hrep p ((hA p).2 hp), hd⟩

private theorem beta_respects {d : Finset Label → Chain} {β : Finset Label → W → Chain}
    (hβ : ConclZ cs κ m ρ family d β) {p q : Pair} (hp : family p.1)
    (he : BlkEq cs κ m ρ p q) : β p.1 p.2 = β q.1 q.2 := by
  rcases p with ⟨C, u⟩
  rcases q with ⟨C', u'⟩
  obtain ⟨h, hu⟩ := he
  change C = C' at h
  subst C'
  exact (hβ.1 C hp).2.1 u u' hu

/-- The coordinates of the integral block basis extend to all integral facet chains. -/
private theorem block_coordinates (hcl : ∀ C, family C → IsCl κ m C)
    {d : Finset Label → Chain} {β : Finset Label → W → Chain}
    (hβ : ConclZ cs κ m ρ family d β) {S : Finset Pair}
    (hS : ∀ p ∈ S, family p.1) (hrep : ∀ p, family p.1 → ∃ q ∈ S, BlkEq cs κ m ρ p q)
    (hd : ∀ p ∈ S, ∀ q ∈ S, BlkEq cs κ m ρ p q → p = q) :
    ∃ L : (Facets → ℤ) →ₗ[ℤ] (S → ℤ),
      (∀ p, family p.1 → ∀ i : S,
        L (fun F : Facets => (β p.1 p.2 F).num) i = if BlkEq cs κ m ρ p i.val then 1 else 0) ∧
      ∀ x : (boundaryInt ρ Facets Ridges).ker,
        (x : Facets → ℤ) = ∑ i : S, L x i • (fun F : Facets => (β i.val.1 i.val.2 F).num) := by
  classical
  let D := boundaryInt ρ Facets Ridges
  let Z (p : Pair) (F : Facets) := (β p.1 p.2 F).num
  have hF : Facets ⊆ cpfL cs κ m := (Finset.filter_subset _ _).trans faces_subset
  have hβZ (p : Pair) (hp : family p.1) : rationalChain Facets (Z p) = β p.1 p.2 := by
    have h := (hβ.1 _ hp).2.2.2.1 p.2
    exact rationalChain_values _ h.1 (fun F hF => (mem_family_facets hcl F).2 (h.2.1 F hF))
  let b (i : S) : D.ker := ⟨Z i, (boundaryInt_zero hF (erase_facet hcl) _).2 (by
    rw [hβZ i (hS i i.property)]
    exact ((hβ.1 _ (hS i i.property)).2.2.2.1 i.val.2).2.2)⟩
  let chain : D.ker →ₗ[ℤ] Chain := (rationalChain Facets).comp D.ker.subtype
  have hinj : Function.Injective chain := (rationalChain_injective Facets).comp Subtype.val_injective
  have hb (i : S) : chain (b i) = β i.val.1 i.val.2 := hβZ i (hS i i.property)
  have hsum (y : S → ℤ) :
      chain (combine b y) = ∑ p ∈ S, (extend (K := ℤ) S y p : ℚ) • β p.1 p.2 := by
    rw [← Finset.sum_coe_sort S (fun p => (extend (K := ℤ) S y p : ℚ) • β p.1 p.2)]
    change chain (∑ i : S, y i • b i) = _
    simp only [map_sum, LinearMap.map_smul, hb, extend_mem]
    exact Finset.sum_congr rfl fun i _ => by
      funext F
      simp [Pi.smul_apply, zsmul_eq_mul]
  have hi : Function.Injective (combine b) := by
    intro a y h
    have hh : combine b (a - y) = 0 := by rw [map_sub, h, sub_self]
    have hz : (∑ p ∈ S, (extend (K := ℤ) S (a - y) p : ℚ) • β p.1 p.2) = 0 := by
      rw [← hsum, hh, map_zero]
    have ho := hβ.2.1 S (extend S (a - y)) hS
      (fun p hp q hq hne he => hne (hd p hp q hq he)) hz
    funext i
    exact sub_eq_zero.mp (by simpa only [extend_mem, Pi.sub_apply] using ho i i.property)
  have hs : Function.Surjective (combine b) := by
    intro x
    have hcycle := (boundaryInt_zero hF (erase_facet hcl) (x : Facets → ℤ)).1 x.property
    have htop : IsTopCyc cs κ m ρ family (chain x) :=
      ⟨fun F h => (mem_family_facets hcl F).1 (by
        by_contra hn
        exact h (rational_off _ _ hn)), hcycle⟩
    obtain ⟨T, y, hT, hy⟩ := hβ.2.2 (chain x) (rationalChain_integral _ _) htop
    have hm : chain x ∈ (chain.comp (combine b)).range := by
      rw [hy]
      refine Submodule.sum_mem _ fun p hp => ?_
      obtain ⟨q, hq, he⟩ := hrep p (hT p hp)
      have hcoef : (y p : ℚ) • β p.1 p.2 = y p • β q.1 q.2 := by
        rw [beta_respects hβ (hT p hp) he]
        funext F
        simp [Pi.smul_apply, zsmul_eq_mul]
      rw [hcoef]
      apply Submodule.smul_mem
      exact ⟨Pi.single ⟨q, hq⟩ 1, by rw [LinearMap.comp_apply, combine_single, hb]⟩
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, hinj hy⟩
  let E := LinearEquiv.ofBijective (combine b) ⟨hi, hs⟩
  obtain ⟨s, proj, _, hproj⟩ := split_kernel D
  have hp (x : D.ker) : proj x = x := by
    apply Subtype.ext
    rw [hproj, show D.rangeRestrict (x : Facets → ℤ) = 0 from Subtype.ext x.property,
      map_zero, sub_zero]
  let L := E.symm.toLinearMap.comp proj
  refine ⟨L, ?_, ?_⟩
  · intro p hp' i
    obtain ⟨q, hq, hpq⟩ := hrep p hp'
    let a : S := ⟨q, hq⟩
    have he : Z p = (b a : Facets → ℤ) := by
      funext F
      change (β p.1 p.2 F).num = (β q.1 q.2 F).num
      rw [beta_respects hβ hp' hpq]
    change (E.symm (proj (Z p))) i = _
    rw [he, hp, ← combine_single b a]
    change (E.symm (E (Pi.single a 1))) i = _
    rw [E.symm_apply_apply]
    have hiff : i = a ↔ BlkEq cs κ m ρ p i.val := by
      refine ⟨fun h => h.symm ▸ hpq, fun h => Subtype.ext ?_⟩
      exact hd i i.property q hq (blk_equiv.trans (blk_equiv.symm h) hpq)
    by_cases h : i = a
    · rw [ite_eq_left (hiff.mp h), h, Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne h, hiff.not.mp h]
  · intro x
    have hL : L x = E.symm x := by
      change E.symm (proj x) = _
      rw [hp]
    rw [hL]
    calc
      (x : Facets → ℤ) = D.ker.subtype (E (E.symm x)) := by rw [E.apply_symm_apply]; rfl
      _ = ∑ i : S, E.symm x i • Z i := by
        change D.ker.subtype (∑ i : S, E.symm x i • b i) = _
        simp only [map_sum, LinearMap.map_smul]
        rfl

private theorem cochain_pairing_action (hcl : ∀ C, family C → IsCl κ m C)
    {d : Finset Label → Chain} {β : Finset Label → W → Chain}
    (hβ : ConclZ cs κ m ρ family d β) (φ : Face → k) (w : W) (q : Pair) (hq : family q.1) :
    evaluate Facets (β q.1 q.2) (fun F => φ (F.image (P1S8.act cs w⁻¹))) =
      (-1 : k) ^ cs.length w * evaluate Facets (β q.1 (w⁻¹ * q.2)) φ := by
  classical
  change (∑ F ∈ Facets, φ (F.image (P1S8.act cs w⁻¹)) * ((β q.1 q.2 F).num : k)) =
    (-1 : k) ^ cs.length w * ∑ F ∈ Facets, φ F * ((β q.1 (w⁻¹ * q.2) F).num : k)
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun F _ => F.image (P1S8.act cs w⁻¹))
    (fun G _ => G.image (P1S8.act cs w))
    (fun _ h => facet_act hcl w⁻¹ h) (fun _ h => facet_act hcl w h)
    (fun F _ => by simpa only [inv_inv] using image_act_inv cs w⁻¹ F)
    (fun F _ => image_act_inv cs w F) ?_
  intro F _
  let G := F.image (P1S8.act cs w⁻¹)
  have heq := congrFun ((hβ.1 q.1 hq).2.2.2.2 q.2 w⁻¹) G
  change β q.1 q.2 (G.image (P1S8.act cs (w⁻¹)⁻¹)) =
    (-1 : ℚ) ^ cs.length w⁻¹ * β q.1 (w⁻¹ * q.2) G at heq
  rw [show G.image (P1S8.act cs (w⁻¹)⁻¹) = F from image_act_inv cs w⁻¹ F,
    cs.length_inv] at heq
  obtain ⟨a, ha⟩ := ((hβ.1 q.1 hq).2.2.2.1 (w⁻¹ * q.2)).1 G
  have hF : β q.1 q.2 F = (((-1 : ℤ) ^ cs.length w * a : ℤ) : ℚ) := by
    rw [heq, ha]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  change φ G * ((β q.1 q.2 F).num : k) =
    (-1 : k) ^ cs.length w * (φ G * ((β q.1 (w⁻¹ * q.2) G).num : k))
  rw [hF, ha, Rat.num_intCast, Rat.num_intCast]
  push_cast
  ring

private theorem block_proposition (hρ : IsLabOrd cs κ m ρ)
    (hcl : ∀ C, family C → IsCl κ m C) {N : ℕ} {F R : ℕ → Face}
    (hshell : P5P71S.IvShellData Δ n N F R)
    (hrel : RED714 cs κ m ρ family) (h72 : PROP72F cs κ m ρ family) :
    PROP84BF cs κ m ρ family Δ := by
  classical
  intro k _ c hc hInv d0 d x β hspec
  have hβ := h72.2 d0 d x β hspec
  obtain ⟨S, hS, hrep, hdist⟩ := family_representatives (ρ := ρ) hcl
  obtain ⟨L, hL, hspan⟩ := block_coordinates hcl hβ hS hrep hdist
  let D := boundaryInt ρ Facets Ridges
  let D' := boundaryInt ρ Ridges Δ
  let b (p : Pair) (F : Facets) : ℤ := (β p.1 p.2 F).num
  have hFac : Facets ⊆ cpfL cs κ m := (Finset.filter_subset _ _).trans faces_subset
  have hEr := erase_facet hcl
  have hClose := family_closed hcl
  have hr (F : Face) (hF : F ∈ Δ) : Set.InjOn (ρ ∘ P1S8.lab) ↑F :=
    HXP1S84IAux.parking_rank cs κ m (cpfL cs κ m) (Or.inl rfl) ρ hρ.1 F (faces_subset hF)
  have hbcycle (p : Pair) (hp : family p.1) : D (b p) = 0 := by
    have h := (hβ.1 p.1 hp).2.2.2.1 p.2
    apply (boundaryInt_zero hFac hEr _).2
    rw [rationalChain_values _ h.1 (fun F hf => (mem_family_facets hcl F).2 (h.2.1 F hf))]
    exact h.2.2
  have hzero (ξ : Face → k) : topMap ρ Δ c ξ = 0 ↔
      ∀ p : Pair, family p.1 → evaluate Facets (β p.1 p.2) ξ = 0 := by
    constructor
    · intro hz p hp
      obtain ⟨ψ, hψ⟩ := HXP1S84IAux.topMap_kernel ρ c hshell hClose hc hr ξ hz
      let ψ' (G : Ridges) := ψ G
      have he (G : Facets) : ξ G = cob ρ (extend Ridges ψ') G := by
        obtain ⟨hG, hd⟩ := Finset.mem_filter.mp G.property
        rw [hψ G hG hd]
        unfold cob
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [show extend Ridges ψ' (G.val.erase v) = ψ (G.val.erase v) from
          extend_mem Ridges ψ' ⟨G.val.erase v, hEr G G.property v hv⟩]
      rw [evaluate_eq_pair, show (fun G : Facets => ξ G) = _ from funext he,
        transpose_boundary ρ hEr]
      change intPair ψ' (D (b p)) = 0
      rw [hbcycle p hp, map_zero]
    · intro hξ
      let P := intPair (fun G : Facets => ξ G)
      have hP (z : D.ker) : P z = 0 := by
        rw [hspan z, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [LinearMap.map_smul]
        change L z i • intPair (fun G : Facets => ξ G) (b i) = 0
        rw [← evaluate_eq_pair, hξ i (hS i i.property), smul_zero]
      obtain ⟨Q, hQ⟩ := factor_functional D D' (integral_boundary_exact hρ hcl hrel) P hP
      obtain ⟨ψ, hψ⟩ := represent_functional Q
      have he (G : Facets) : ξ G = cob ρ (extend Ridges ψ) G := by
        have h' : intPair ψ (D (Pi.single G 1)) = P (Pi.single G 1) :=
          (LinearMap.congr_fun hψ _).trans (hQ (Pi.single G 1))
        have h := (transpose_boundary ρ hEr ψ (Pi.single G 1)).trans h'
        change intPair _ (Pi.single G 1) = intPair _ (Pi.single G 1) at h
        rw [pair_unit_right, pair_unit_right] at h
        exact h.symm
      calc
        topMap ρ Δ c ξ = topMap ρ Δ c (cob ρ (extend Ridges ψ)) := by
          unfold topMap
          exact Finset.sum_congr rfl fun G hG =>
            congrArg (fun a : k => a • _) (he ⟨G, hG⟩)
        _ = 0 := HXP1S84IAux.topMap_cob_zero ρ Δ c hClose hr _
  constructor
  · choose rep hrepS hrepEq using hrep
    let Q (i : S) := (intPair (Pi.single i (1 : k) : S → k)).comp L
    choose ψ hψ using fun i : S => represent_functional (Q i)
    let φ (C : Finset Label) (u : W) : Face → k :=
      if h : family C then extend Facets (ψ ⟨rep (C, u) h, hrepS (C, u) h⟩) else 0
    refine ⟨φ, fun p q hp hq => ?_⟩
    let i : S := ⟨rep p hp, hrepS p hp⟩
    change evaluate Facets (β q.1 q.2) (φ p.1 p.2) = _
    rw [evaluate_eq_pair]
    have he : (fun F : Facets => φ p.1 p.2 F) = ψ i := by
      funext F
      simp only [φ, dite_eq_left hp, extend_mem, i]
    rw [he, hψ]
    change intPair (Pi.single i (1 : k) : S → k) (L (b q)) = _
    rw [pair_unit_left, hL q hq i]
    have hpi : BlkEq cs κ m ρ p i.val := hrepEq p hp
    have hiff : BlkEq cs κ m ρ q i.val ↔ BlkEq cs κ m ρ p q :=
      ⟨fun h => blk_equiv.trans hpi (blk_equiv.symm h),
      fun h => blk_equiv.trans (blk_equiv.symm h) hpi⟩
    simp [hiff]
  intro φ hφ
  have hdual (p q : Pair) (hp : family p.1) (hq : family q.1) :
      evaluate Facets (β q.1 q.2) (φ p.1 p.2) = if BlkEq cs κ m ρ p q then 1 else 0 :=
    hφ p q hp hq
  refine ⟨?_, ?_, ?_⟩
  · intro T y hT hdistinct hz p hp
    let ξ : Face → k := ∑ q ∈ T, y q • φ q.1 q.2
    have hξ : topMap ρ Δ c ξ = 0 := by
      change topLinear ρ Δ c (∑ q ∈ T, y q • φ q.1 q.2) = 0
      simp only [map_sum, LinearMap.map_smul]
      exact hz
    have he := (hzero ξ).1 hξ p (hT p hp)
    simp only [ξ, map_sum, LinearMap.map_smul] at he
    rw [Finset.sum_eq_single_of_mem p hp] at he
    · simpa only [hdual p p (hT p hp) (hT p hp), ite_eq_left (blk_equiv.refl p), smul_eq_mul,
        mul_one] using he
    · intro q hq hne
      rw [hdual q p (hT q hq) (hT p hp), ite_eq_right (hdistinct q hq p hp hne), smul_zero]
  · intro a ha
    obtain ⟨ξ, hξ⟩ := HXP1S84IAux.topMap_onto ρ c hshell hc hr a ha
    let y (p : Pair) := evaluate Facets (β p.1 p.2) ξ
    let η : Face → k := ∑ p ∈ S, y p • φ p.1 p.2
    have hη (q : Pair) (hq : q ∈ S) : evaluate Facets (β q.1 q.2) (ξ - η) = 0 := by
      rw [map_sub, sub_eq_zero]
      change y q = (evaluate Facets (β q.1 q.2)) (∑ p ∈ S, y p • φ p.1 p.2)
      simp only [map_sum, LinearMap.map_smul]
      rw [Finset.sum_eq_single_of_mem q hq]
      · rw [hdual q q (hS q hq) (hS q hq), ite_eq_left (blk_equiv.refl q), smul_eq_mul, mul_one]
      · intro p hp hne
        rw [hdual p q (hS p hp) (hS q hq), ite_eq_right (fun h => hne (hdist p hp q hq h)),
          smul_zero]
    have hz := (hzero (ξ - η)).2 (fun p hp => by
      obtain ⟨q, hq, he⟩ := hrep p hp
      rw [beta_respects hβ hp he]
      exact hη q hq)
    change topLinear ρ Δ c (ξ - η) = 0 at hz
    rw [map_sub, sub_eq_zero] at hz
    refine ⟨S, y, hS, hξ.symm.trans (hz.trans ?_)⟩
    simp only [η, map_sum, LinearMap.map_smul]
    rfl
  · intro w f hf C u hC
    rw [family_topMap_equivariant hcl hρ c w (fun i v => hInv i w v) f hf]
    let ξ (F : Face) := φ C u (F.image (P1S8.act cs w⁻¹))
    let η := (-1 : k) ^ cs.length w • φ C (w * u)
    have hη (q : Pair) (hq : family q.1) : evaluate Facets (β q.1 q.2) (ξ - η) = 0 := by
      rw [map_sub, sub_eq_zero]
      change evaluate Facets (β q.1 q.2) ξ =
        evaluate Facets (β q.1 q.2) ((-1 : k) ^ cs.length w • φ C (w * u))
      rw [show ξ = _ from rfl, cochain_pairing_action hcl hβ (φ C u) w q hq, LinearMap.map_smul]
      have he : BlkEq cs κ m ρ (C, u) (q.1, w⁻¹ * q.2) ↔ BlkEq cs κ m ρ (C, w * u) q := by
        simp only [BlkEq, mul_inv_rev, mul_assoc]
      rw [hdual (C, u) (q.1, w⁻¹ * q.2) hC hq, hdual (C, w * u) q hC hq]
      simp [he, smul_eq_mul]
    have hz := (hzero (ξ - η)).2 hη
    change topLinear ρ Δ c (ξ - η) = 0 at hz
    rw [map_sub, sub_eq_zero] at hz
    change topLinear ρ Δ c ξ = (-1 : k) ^ cs.length w • topLinear ρ Δ c (φ C (w * u))
    simpa only [η, LinearMap.map_smul] using hz

private theorem positive_block_basis (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hm : 1 ≤ m) (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) :
    PROP84BF cs (P1T51B.swapC χ) m ρ (P1HOM.Fam χ m)
      (famFaces cs (P1T51B.swapC χ) m (P1HOM.Fam χ m)) := by
  obtain ⟨σ, hs, _⟩ := HXP1T62PAux.positiveOrdering cs (P1T51B.swapC χ) m hm
  have hs' : IsLabOrd cs χ m σ := by simpa only [HXP1T51BAux.Half.swap_swap] using hs
  have h72 := (P1I72.unitProof_P1I72 B W M cs hirr χ m hm σ hs' ρ hρ).2
  have h71 := (P1REL.unitProof_P1REL B W M cs hirr χ m hm σ hs' ρ hρ).2.2.2
  have hadm := positive_admissible (κ := χ) hirr hm hρ
  obtain ⟨N, F, R, rows, cover⟩ := family_intervals hirr hm hρ hadm
    (famFaces cs (P1T51B.swapC χ) m (P1HOM.Fam χ m)) (mem_family_faces hadm.1)
  exact block_proposition hρ hadm.1 (N := N) (F := F) (R := R) ⟨rows, cover⟩ h71 h72

end Parking

end Chains

end
end HXP1S84BPAux

theorem P1S84BP.unitProof_P1S84BP : P1S84BP.UNIT_P1S84BP := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ' hρ'
  exact HXP1S84BPAux.positive_block_basis hirr χ hm hρ'
