/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t51brs
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P71S

open MvPolynomial

/-- The data of an interval shelling (the body of `SHL.IvShell M d` for given `N`, `Fc`, `τ`): the facets `Fc i`
(`i < N`) have `d` vertices, `τ i ⊆ Fc i`, the subsets of `Fc i` that are in `M` and in no earlier facet are exactly
the sets between `τ i` and `Fc i`, and every set of `M` lies in some `Fc i`. -/
def IvShellData {V : Type} (M : Finset (Finset V)) (d N : ℕ) (Fc τ : ℕ → Finset V) : Prop :=
  (∀ i < N, (Fc i).card = d ∧ τ i ⊆ Fc i ∧ ∀ S, S ⊆ Fc i → ((S ∈ M ∧ ∀ j < i, ¬ S ⊆ Fc j) ↔ τ i ⊆ S)) ∧
    ∀ S ∈ M, ∃ i < N, S ⊆ Fc i

/-- The face ring `R[Δ]`: polynomials in `x_v` modulo the monomials whose support is not a face of `Δ`. -/
abbrev FaceRing (R : Type) [CommRing R] {V : Type} (Δ : Finset (Finset V)) : Type :=
  MvPolynomial V R ⧸ Ideal.span {p : MvPolynomial V R | ∃ s : V →₀ ℕ, s.support ∉ Δ ∧ p = monomial s 1}

/-- The linear form `θ_l = Σ_v c_l(v) x_v` in `R[Δ]`, the sum over the vertices `v` of `Δ` (a variable `x_u` with `u`
in no face is `0` in `R[Δ]`). -/
noncomputable def theta {R : Type} [CommRing R] {V : Type} [DecidableEq V] (Δ : Finset (Finset V)) {d : ℕ}
    (c : Fin d → V → R) (l : Fin d) : FaceRing R Δ :=
  Ideal.Quotient.mk _ (∑ v ∈ Δ.biUnion id, C (c l v) * X v)

/-- The monomial `x^G = ∏_{v ∈ G} x_v` in `R[Δ]`. -/
noncomputable def xmon (R : Type) [CommRing R] {V : Type} (Δ : Finset (Finset V)) (G : Finset V) : FaceRing R Δ :=
  Ideal.Quotient.mk _ (∏ v ∈ G, X v)

/-- `θ` is unimodular on `G`: the vectors `c(v) = (c_1(v), ..., c_d(v))`, `v ∈ G`, are part of a basis of `R^d`. -/
def Unimod {R : Type} [CommRing R] {V : Type} {d : ℕ} (c : Fin d → V → R) (G : Finset V) : Prop :=
  ∃ (b : Module.Basis (Fin d) R (Fin d → R)) (e : G → Fin d), Function.Injective e ∧
    ∀ v : G, b (e v) = fun l => c l v

/-- Proposition 7.1 of the earlier paper on fixed complexes and folded associahedra, the case `m = d`: the monomials of the restriction faces are a basis of `R[Δ]` over
`R[θ_1, ..., θ_d]`. -/
def UNIT_P5P71S : Prop :=
  ∀ (R : Type) [CommRing R] (V : Type) [DecidableEq V] (Δ : Finset (Finset V)) (d N : ℕ)
    (Fc τ : ℕ → Finset V) (c : Fin d → V → R),
    (∀ S ∈ Δ, ∀ T ⊆ S, T ∈ Δ) → IvShellData Δ d N Fc τ → (∀ i < N, Unimod c (Fc i)) →
    Function.Bijective (fun p : Fin N → MvPolynomial (Fin d) R =>
      ∑ i : Fin N, aeval (theta Δ c) (p i) * xmon R Δ (τ i))

end P5P71S

namespace P5C72P

open F16 P1OF Classical

/-- Corollary 7.2 of the earlier paper on fixed complexes and folded associahedra, the positive part: the basis from the shelling of Theorem 5.1 (B) and its degrees. -/
def UNIT_P5C72P : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
    ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W), P1T51B.IsPosList cs χ m ρ' N Cs ws →
    ∃ Rs : ℕ → Finset (FUSS.FussVtx B),
      (∀ i < N, (pf χ (Cs i) (ws i)).card = Fintype.card B ∧ Rs i ⊆ pf χ (Cs i) (ws i) ∧
        ∀ S, S ⊆ pf χ (Cs i) (ws i) →
          ((S ∈ P1T51B.cpfPos cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (ws j)) ↔ Rs i ⊆ S)) ∧
      ∀ (R : Type) [CommRing R] (c : Fin (Fintype.card B) → FUSS.FussVtx B → R),
        (∀ i < N, (∏ v ∈ Rs i, (MvPolynomial.X v : MvPolynomial (FUSS.FussVtx B) R)).IsHomogeneous (Rs i).card) ∧
        ((∀ i < N, P5P71S.Unimod c (pf χ (Cs i) (ws i))) →
          Function.Bijective (fun p : Fin N → MvPolynomial (Fin (Fintype.card B)) R =>
            ∑ i : Fin N, MvPolynomial.aeval (P5P71S.theta (P1T51B.cpfPos cs χ m) c) (p i) *
              P5P71S.xmon R (P1T51B.cpfPos cs χ m) (Rs i)))

end P5C72P

/-! ## Stage 1 (lfnight-p5c): one facet. For `G` with `d` vertices and `c` unimodular on `G`, the substitution
`t_l ↦ θ_G,l = Σ_{v ∈ G} c_l(v) x_v` has a left inverse `ψ` and `θ_G ∘ ψ` fixes every monomial supported in `G`. -/

namespace P5P71S

open MvPolynomial

/-- `θ_l` over the vertex set `G`, in the polynomial ring `R[x_v]` (before the quotient). -/
noncomputable def thG {R : Type} [CommRing R] {V : Type} {d : ℕ} (c : Fin d → V → R) (G : Finset V) (l : Fin d) :
    MvPolynomial V R :=
  ∑ v ∈ G, C (c l v) * X v

theorem stage1 {R : Type} [CommRing R] {V : Type} [DecidableEq V] {d : ℕ} (c : Fin d → V → R) (G : Finset V)
    (hG : G.card = d) (hU : Unimod c G) :
    ∃ ψ : MvPolynomial V R →ₐ[R] MvPolynomial (Fin d) R,
      (∀ f, ψ (aeval (thG c G) f) = f) ∧
      (∀ (s : V →₀ ℕ) (r : R), s.support ⊆ G → aeval (thG c G) (ψ (monomial s r)) = monomial s r) := by
  obtain ⟨b, e, he, hb⟩ := hU
  have hbij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨he, by simp [hG]⟩
  let r : V → Fin d → R := fun v l' => if h : v ∈ G then b.repr (Pi.single l' 1) (e ⟨v, h⟩) else 0
  have hr : ∀ v (hv : v ∈ G) l', r v l' = b.repr (Pi.single l' 1) (e ⟨v, hv⟩) := fun v hv l' => by
    simp [r, hv]
  -- the two inverse relations between the matrix `c` on `G` and the coordinates `r`
  have key1 : ∀ l l', ∑ v ∈ G, c l v * r v l' = if l = l' then 1 else 0 := by
    intro l l'
    have h1 := congrFun (b.sum_repr (Pi.single l' (1 : R))) l
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ v : G, b.repr (Pi.single l' 1) (e v) * b (e v) l =
        ∑ k, b.repr (Pi.single l' 1) k * b k l :=
      hbij.sum_comp (fun k => b.repr (Pi.single l' 1) k * b k l)
    rw [← Finset.sum_coe_sort G]
    calc ∑ v : G, c l v * r v l' = ∑ v : G, b.repr (Pi.single l' 1) (e v) * b (e v) l := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp only [hb v, hr v.1 v.2]
          ring
      _ = _ := by rw [h2, h1, Pi.single_apply]
  have key2 : ∀ v ∈ G, ∀ u ∈ G, ∑ l', r v l' * c l' u = if v = u then 1 else 0 := by
    intro v hv u hu
    have h3 := congrArg (fun z => b.repr z (e ⟨v, hv⟩)) (pi_eq_sum_univ' (b (e ⟨u, hu⟩)))
    simp only [Module.Basis.repr_self, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at h3
    calc ∑ l', r v l' * c l' u = ∑ l', b (e ⟨u, hu⟩) l' * b.repr (Pi.single l' 1) (e ⟨v, hv⟩) := by
          refine Finset.sum_congr rfl (fun l' _ => ?_)
          simp only [hb ⟨u, hu⟩, hr v hv l']
          ring
      _ = Finsupp.single (e ⟨u, hu⟩) (1 : R) (e ⟨v, hv⟩) := h3.symm
      _ = _ := by
          rw [Finsupp.single_apply]
          by_cases h : v = u
          · subst h; simp
          · rw [if_neg, if_neg h]
            intro h'
            exact h (congrArg Subtype.val (he h')).symm
  let ψ : MvPolynomial V R →ₐ[R] MvPolynomial (Fin d) R := aeval (fun v => ∑ l', C (r v l') * X l')
  have hψX : ∀ v, ψ (X v) = ∑ l', C (r v l') * X l' := fun v => by simp [ψ]
  have hψθ : ∀ l, ψ (thG c G l) = X l := by
    intro l
    calc ψ (thG c G l) = ∑ v ∈ G, ∑ l', C (c l v * r v l') * X l' := by
          simp only [thG, map_sum, map_mul, hψX, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun l' _ => ?_))
          simp [ψ, map_mul, mul_assoc, aeval_C, algebraMap_eq]
      _ = ∑ l', C (∑ v ∈ G, c l v * r v l') * X l' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun l' _ => ?_)
          rw [map_sum, Finset.sum_mul]
      _ = X l := by
          simp only [key1]
          rw [Finset.sum_eq_single l]
          · simp
          · intro l' _ hl'
            rw [if_neg (Ne.symm hl'), map_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ l) h
  have hθψ : ∀ v ∈ G, aeval (thG c G) (ψ (X v)) = X v := by
    intro v hv
    calc aeval (thG c G) (ψ (X v)) = ∑ l', ∑ u ∈ G, C (r v l' * c l' u) * X u := by
          rw [hψX]
          simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, thG, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l' _ => Finset.sum_congr rfl (fun u _ => ?_))
          simp only [map_mul, mul_assoc]
      _ = ∑ u ∈ G, C (∑ l', r v l' * c l' u) * X u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [map_sum, Finset.sum_mul]
      _ = X v := by
          rw [Finset.sum_eq_single v]
          · rw [key2 v hv v hv, if_pos rfl, map_one, one_mul]
          · intro u hu huv
            rw [key2 v hv u hu, if_neg (Ne.symm huv), map_zero, zero_mul]
          · intro h; exact absurd hv h
  refine ⟨ψ, ?_, ?_⟩
  · intro f
    have h : ψ.comp (aeval (thG c G)) = AlgHom.id R _ := by
      apply algHom_ext
      intro l
      rw [AlgHom.comp_apply, aeval_X, hψθ, AlgHom.id_apply]
    exact DFunLike.congr_fun h f
  · intro s r0 hs
    have h : (aeval (thG c G)).comp ψ = aeval (fun v => aeval (thG c G) (ψ (X v))) := by
      apply algHom_ext
      intro v
      simp only [AlgHom.comp_apply, aeval_X, hψX]
    rw [← AlgHom.comp_apply, h, aeval_monomial, monomial_eq, algebraMap_eq]
    congr 1
    apply Finsupp.prod_congr
    intro v hv
    rw [hθψ v (hs hv)]

end P5P71S

/-! ## Stage 2 (lfnight-p5c): the layer of one facet. `kill G` sets `x_v = 0` for `v ∉ G`; it keeps exactly the
monomials supported in `G`, it kills the face ideal when `G` is a face, it turns `θ` into `θ_G`, and a product
`x^T` survives it exactly when `T ⊆ G`. -/

namespace P5P71S

open MvPolynomial

/-- `x_v ↦ x_v` for `v ∈ G`, `x_v ↦ 0` otherwise. -/
noncomputable def kill {R : Type} [CommRing R] {V : Type} [DecidableEq V] (G : Finset V) :
    MvPolynomial V R →ₐ[R] MvPolynomial V R :=
  aeval (fun v => if v ∈ G then X v else 0)

theorem kill_monomial {R : Type} [CommRing R] {V : Type} [DecidableEq V] (G : Finset V) (s : V →₀ ℕ) (r : R) :
    kill G (monomial s r) = if s.support ⊆ G then monomial s r else 0 := by
  simp only [kill, aeval_monomial, algebraMap_eq]
  split_ifs with h
  · rw [monomial_eq]
    congr 1
    apply Finsupp.prod_congr
    intro x hx
    rw [if_pos (h hx)]
  · obtain ⟨v, hv, hvG⟩ := Finset.not_subset.mp h
    rw [Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
    rw [if_neg hvG]
    exact zero_pow (Finsupp.mem_support_iff.mp hv)

theorem coeff_kill {R : Type} [CommRing R] {V : Type} [DecidableEq V] (G : Finset V) (f : MvPolynomial V R)
    (a : V →₀ ℕ) : (kill G f).coeff a = if a.support ⊆ G then f.coeff a else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [kill_monomial]
    by_cases h1 : s.support ⊆ G
    · rw [if_pos h1]
      by_cases h2 : a.support ⊆ G
      · rw [if_pos h2]
      · rw [if_neg h2, coeff_monomial, if_neg]
        rintro rfl
        exact h2 h1
    · rw [if_neg h1]
      by_cases h2 : a.support ⊆ G
      · rw [if_pos h2, coeff_monomial, if_neg]
        · simp
        · rintro rfl
          exact h1 h2
      · rw [if_neg h2]
        simp
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
    split_ifs <;> simp

theorem kill_prod {R : Type} [CommRing R] {V : Type} [DecidableEq V] (G T : Finset V) :
    kill G (∏ v ∈ T, X v : MvPolynomial V R) = if T ⊆ G then ∏ v ∈ T, X v else 0 := by
  simp only [kill, map_prod, aeval_X]
  split_ifs with h
  · exact Finset.prod_congr rfl (fun v hv => if_pos (h hv))
  · obtain ⟨v, hv, hvG⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hv (if_neg hvG)

theorem kill_thG {R : Type} [CommRing R] {V : Type} [DecidableEq V] {d : ℕ} (c : Fin d → V → R)
    {G W : Finset V} (hGW : G ⊆ W) (l : Fin d) : kill G (thG c W l) = thG c G l := by
  simp only [thG, kill, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hGW]

theorem kill_aeval {R : Type} [CommRing R] {V : Type} [DecidableEq V] {d : ℕ} (c : Fin d → V → R)
    {G W : Finset V} (hGW : G ⊆ W) (q : MvPolynomial (Fin d) R) :
    kill G (aeval (thG c W) q) = aeval (thG c G) q := by
  have h : (kill G).comp (aeval (thG c W)) = aeval (thG c G) := by
    apply algHom_ext
    intro l
    rw [AlgHom.comp_apply, aeval_X, aeval_X, kill_thG c hGW]
  rw [← AlgHom.comp_apply, h]

theorem prodX_eq {R : Type} [CommRing R] {V : Type} [DecidableEq V] (T : Finset V) :
    (∏ v ∈ T, X v : MvPolynomial V R) = monomial (∑ v ∈ T, Finsupp.single v 1) 1 := by
  rw [monomial_sum_one]
  rfl

theorem tsum_apply {V : Type} [DecidableEq V] (T : Finset V) (w : V) :
    (∑ v ∈ T, Finsupp.single v 1 : V →₀ ℕ) w = if w ∈ T then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- A polynomial all of whose monomials have a non-face support lies in the face ideal. -/
theorem mem_I_of {R : Type} [CommRing R] {V : Type} (Δ : Finset (Finset V)) (f : MvPolynomial V R)
    (hf : ∀ a ∈ f.support, a.support ∉ Δ) :
    f ∈ Ideal.span {p : MvPolynomial V R | ∃ s : V →₀ ℕ, s.support ∉ Δ ∧ p = monomial s 1} := by
  rw [as_sum f]
  apply Ideal.sum_mem
  intro a ha
  rw [show monomial a (f.coeff a) = C (f.coeff a) * monomial a 1 by rw [C_mul_monomial, mul_one]]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, hf a ha, rfl⟩)

/-- The layer map of a face `G` kills the face ideal. -/
theorem kill_I {R : Type} [CommRing R] {V : Type} [DecidableEq V] (Δ : Finset (Finset V))
    (hcl : ∀ S ∈ Δ, ∀ T ⊆ S, T ∈ Δ) {G : Finset V} (hG : G ∈ Δ) (f : MvPolynomial V R)
    (hf : f ∈ Ideal.span {p : MvPolynomial V R | ∃ s : V →₀ ℕ, s.support ∉ Δ ∧ p = monomial s 1}) :
    kill G f = 0 := by
  have hle : Ideal.span {p : MvPolynomial V R | ∃ s : V →₀ ℕ, s.support ∉ Δ ∧ p = monomial s 1} ≤
      RingHom.ker (kill G : MvPolynomial V R →ₐ[R] MvPolynomial V R) := by
    rw [Ideal.span_le]
    rintro p ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, kill_monomial, if_neg]
    intro h
    exact hs (hcl G hG _ h)
  exact (RingHom.mem_ker).mp (hle hf)

end P5P71S

/-! ## Stage 3 (lfnight-p5c): the induction over the shelling. Injective: at the first index `i` with `p_i ≠ 0` the layer
map of `F_i` leaves `θ_{F_i}(p_i) x^{R_i}`, so `p_i = 0` by stage 1. Onto: downward induction on `i`, for polynomials whose
face monomials lie in no facet before `F_i`; a monomial in `F_i` is `x^{R_i}` times a monomial on `F_i`, hit by stage 1
up to a remainder whose face monomials lie in no facet up to `F_i`. -/

namespace P5P71S

open MvPolynomial

theorem unitProof_P5P71S : UNIT_P5P71S := by
  intro R _ V _ Δ d N Fc τ c hcl hsh hU
  let I : Ideal (MvPolynomial V R) :=
    Ideal.span {p : MvPolynomial V R | ∃ s : V →₀ ℕ, s.support ∉ Δ ∧ p = monomial s 1}
  let W : Finset V := Δ.biUnion id
  let Φ : (Fin N → MvPolynomial (Fin d) R) → FaceRing R Δ :=
    fun p => ∑ i : Fin N, aeval (theta Δ c) (p i) * xmon R Δ (τ i)
  show Function.Bijective Φ
  have hae : ∀ q : MvPolynomial (Fin d) R,
      aeval (theta Δ c) q = Ideal.Quotient.mk I (aeval (thG c W) q) := by
    intro q
    have h : (Ideal.Quotient.mkₐ R I).comp (aeval (thG c W)) = aeval (theta Δ c) := by
      apply algHom_ext
      intro l
      rw [AlgHom.comp_apply, aeval_X, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    rw [← h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  have hx : ∀ T : Finset V, xmon R Δ T = Ideal.Quotient.mk I (∏ v ∈ T, X v) := fun T => rfl
  have Φadd : ∀ p p', Φ (p + p') = Φ p + Φ p' := by
    intro p p'
    simp only [Φ, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have Φsub : ∀ p p', Φ (p - p') = Φ p - Φ p' := by
    intro p p'
    simp only [Φ, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  have Φzero : Φ 0 = 0 := by simp [Φ]
  have Φsingle : ∀ (j : Fin N) (q : MvPolynomial (Fin d) R),
      Φ (Pi.single j q) = aeval (theta Δ c) q * xmon R Δ (τ j) := by
    intro j q
    simp only [Φ]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  -- the shelling facts used
  have hFΔ : ∀ i < N, Fc i ∈ Δ := fun i hi =>
    (((hsh.1 i hi).2.2 (Fc i) subset_rfl).mpr (hsh.1 i hi).2.1).1
  have hτe : ∀ i < N, ∀ j < i, ¬ τ i ⊆ Fc j := fun i hi =>
    (((hsh.1 i hi).2.2 (τ i) (hsh.1 i hi).2.1).mpr subset_rfl).2
  have hFW : ∀ i < N, Fc i ⊆ W := fun i hi v hv => Finset.mem_biUnion.mpr ⟨Fc i, hFΔ i hi, hv⟩
  have cancel : ∀ (T : Finset V) (g : MvPolynomial V R), g * ∏ v ∈ T, X v = 0 → g = 0 := by
    intro T g h
    rw [prodX_eq] at h
    ext a
    have := congrArg (fun z : MvPolynomial V R => z.coeff (a + ∑ v ∈ T, Finsupp.single v 1)) h
    simpa [coeff_mul_monomial] using this
  -- injective
  have inj0 : ∀ p, Φ p = 0 → p = 0 := by
    intro p hp
    have hF : (∑ i : Fin N, aeval (thG c W) (p i) * ∏ v ∈ τ i, X v) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      simpa only [Φ, map_mul, hae, hx] using hp
    suffices h : ∀ n : ℕ, ∀ i : Fin N, (i : ℕ) < n → p i = 0 by
      funext i
      exact h (i + 1) i (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro i hi
      by_cases hlt : (i : ℕ) < n
      · exact ih i hlt
      have hiN := i.2
      have hk := kill_I Δ hcl (hFΔ i hiN) _ hF
      rw [map_sum, Finset.sum_eq_single i] at hk
      · rw [map_mul, kill_prod, if_pos (hsh.1 i hiN).2.1, kill_aeval c (hFW i hiN)] at hk
        obtain ⟨ψ, hψ1, -⟩ := stage1 c (Fc i) (hsh.1 i hiN).1 (hU i hiN)
        rw [← hψ1 (p i), cancel _ _ hk, map_zero]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hj | hj
        · have hjn : (j : ℕ) < n := by
            have := Fin.lt_def.mp hj
            omega
          simp [ih j hjn]
        · rw [map_mul, kill_prod, if_neg (hτe j j.2 i (Fin.lt_def.mp hj)), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
  -- onto
  have surj : ∀ k, ∀ i, i + k = N → ∀ f : MvPolynomial V R,
      (∀ a ∈ f.support, a.support ∈ Δ → ∀ j < i, ¬ a.support ⊆ Fc j) →
      ∃ p, Φ p = Ideal.Quotient.mk I f := by
    intro k
    induction k with
    | zero =>
      intro i hi f hf
      refine ⟨0, ?_⟩
      rw [Φzero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      apply mem_I_of
      intro a ha haΔ
      obtain ⟨j, hj, hsub⟩ := hsh.2 _ haΔ
      exact hf a ha haΔ j (by omega) hsub
    | succ k ih =>
      intro i hi f hf
      have hiN : i < N := by omega
      obtain ⟨hcard, hτF, hiff⟩ := hsh.1 i hiN
      have mono : ∀ (a : V →₀ ℕ) (r : R), (a.support ∈ Δ → ∀ j < i, ¬ a.support ⊆ Fc j) →
          ∃ p, Φ p = Ideal.Quotient.mk I (monomial a r) := by
        intro a r ha
        by_cases hΔ : a.support ∈ Δ
        · by_cases hG : a.support ⊆ Fc i
          · have hτa : τ i ⊆ a.support := (hiff _ hG).mp ⟨hΔ, ha hΔ⟩
            obtain ⟨t, ht⟩ : ∃ t : V →₀ ℕ, t = ∑ v ∈ τ i, Finsupp.single v 1 := ⟨_, rfl⟩
            have hta : t ≤ a := by
              rw [Finsupp.le_def]
              intro w
              rw [ht, tsum_apply]
              split_ifs with hw
              · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hτa hw))
              · exact Nat.zero_le _
            have hxt : xmon R Δ (τ i) = Ideal.Quotient.mk I (monomial t 1) := by
              rw [hx, prodX_eq, ht]
            obtain ⟨ψ, -, hψ2⟩ := stage1 c (Fc i) hcard (hU i hiN)
            obtain ⟨q, hqd⟩ : ∃ q, q = ψ (monomial (a - t) r) := ⟨_, rfl⟩
            have hq : aeval (thG c (Fc i)) q = monomial (a - t) r := by
              rw [hqd]
              exact hψ2 _ r (subset_trans Finsupp.support_tsub hG)
            obtain ⟨p', hp'⟩ := ih (i + 1) (by omega)
                ((aeval (thG c (Fc i)) q - aeval (thG c W) q) * monomial t 1) (by
              intro x hx' hxΔ j hj hxj
              rw [mem_support_iff, coeff_mul_monomial'] at hx'
              split_ifs at hx' with htx
              · rw [mul_one] at hx'
                have hk : kill (Fc i) (aeval (thG c (Fc i)) q - aeval (thG c W) q) = 0 := by
                  rw [map_sub, kill_aeval c (hFW i hiN), kill_aeval c (subset_refl _), sub_self]
                by_cases hj' : j < i
                · apply hτe i hiN j hj'
                  intro v hv
                  apply hxj
                  rw [Finsupp.mem_support_iff]
                  have h1 := (Finsupp.le_def.mp htx) v
                  rw [ht, tsum_apply, if_pos hv] at h1
                  omega
                · have hji : j = i := by omega
                  rw [hji] at hxj
                  have h2 := coeff_kill (Fc i) (aeval (thG c (Fc i)) q - aeval (thG c W) q) (x - t)
                  rw [hk, if_pos (subset_trans Finsupp.support_tsub hxj)] at h2
                  exact hx' (by simpa using h2.symm)
              · exact hx' rfl)
            refine ⟨p' + Pi.single ⟨i, hiN⟩ q, ?_⟩
            rw [Φadd, hp', Φsingle, hae]
            rw [show xmon R Δ (τ ((⟨i, hiN⟩ : Fin N) : ℕ)) = Ideal.Quotient.mk I (monomial t 1) from hxt]
            rw [← map_mul, ← map_add]
            congr 1
            rw [hq, sub_mul, sub_add_cancel, monomial_mul_monomial, tsub_add_cancel_of_le hta, mul_one]
          · apply ih (i + 1) (by omega)
            intro x hx' hxΔ j hj
            have hxa : x = a := Finset.mem_singleton.mp (support_monomial_subset hx')
            rw [hxa] at hxΔ ⊢
            by_cases hj' : j < i
            · exact ha hxΔ j hj'
            · have hji : j = i := by omega
              rw [hji]
              exact hG
        · refine ⟨0, ?_⟩
          rw [Φzero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
          apply mem_I_of
          intro x hx'
          rw [Finset.mem_singleton.mp (support_monomial_subset hx')]
          exact hΔ
      rw [as_sum f, map_sum]
      apply Finset.sum_induction _ (fun y => ∃ p, Φ p = y)
      · rintro _ _ ⟨p1, rfl⟩ ⟨p2, rfl⟩
        exact ⟨p1 + p2, Φadd _ _⟩
      · exact ⟨0, Φzero⟩
      · intro a ha
        exact mono a _ (hf a ha)
  refine ⟨fun p p' h => ?_, fun y => ?_⟩
  · have h0 := inj0 (p - p') (by rw [Φsub, h, sub_self])
    exact sub_eq_zero.mp h0
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact surj N 0 (by omega) f (fun a _ _ j hj => absurd hj (Nat.not_lt_zero j))

end P5P71S

namespace P5C72P

open F16 P1OF Classical

section Closed

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The positive part is closed under subsets: a subset of `[f, w]` is `[f', w]` with `f' ⊆ f`, a face with positive
labels. -/
theorem cpfPos_closed {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) :
    ∀ S ∈ P1T51B.cpfPos cs χ m, ∀ T ⊆ S, T ∈ P1T51B.cpfPos cs χ m := by
  letI : Fintype W := Fintype.ofFinite W
  intro S hS T hT
  unfold P1T51B.cpfPos at hS ⊢
  obtain ⟨⟨f, z⟩, hp, rfl⟩ := Finset.mem_image.1 hS
  rw [Finset.mem_product] at hp
  unfold pf at hT
  obtain ⟨f', hf', rfl⟩ := Finset.subset_image_iff.1 hT
  have hf := Finset.mem_filter.1 hp.1
  exact Finset.mem_image.2 ⟨(f', z), Finset.mem_product.2
    ⟨Finset.mem_filter.2 ⟨P1F5.gammaP_sub χ m hf.1 hf', fun a ha => hf.2 a (hf' ha)⟩, Finset.mem_univ _⟩, rfl⟩

end Closed

theorem unitProof_P5C72P : UNIT_P5C72P := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ' hρ' N Cs ws hL
  have hB := P1T51B.unitProof_P1T51B B W M cs hirr χ m hm ρ' hρ' N Cs ws hL
  let Rs : ℕ → Finset (FUSS.FussVtx B) := fun i => if h : i < N then Classical.choose (hB.1 i h).2 else ∅
  have hRs : ∀ i < N, Rs i ⊆ pf χ (Cs i) (ws i) ∧ ∀ S, S ⊆ pf χ (Cs i) (ws i) →
      ((S ∈ P1T51B.cpfPos cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (ws j)) ↔ Rs i ⊆ S) := by
    intro i hi
    have hc := Classical.choose_spec (hB.1 i hi).2
    simp only [Rs, dif_pos hi]
    exact hc
  refine ⟨Rs, fun i hi => ⟨(hB.1 i hi).1, hRs i hi⟩, ?_⟩
  intro R _ c
  refine ⟨?_, ?_⟩
  · intro i _
    have h := MvPolynomial.IsHomogeneous.prod (Rs i) (fun v => (MvPolynomial.X v : MvPolynomial (FUSS.FussVtx B) R))
      (fun _ => 1) (fun v _ => MvPolynomial.isHomogeneous_X R v)
    simpa using h
  · intro hc
    exact P5P71S.unitProof_P5P71S R (FUSS.FussVtx B) (P1T51B.cpfPos cs χ m) (Fintype.card B) N
      (fun i => pf χ (Cs i) (ws i)) Rs c (cpfPos_closed cs χ m)
      ⟨fun i hi => ⟨(hB.1 i hi).1, hRs i hi⟩, hB.2⟩ hc

end P5C72P
