/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5p81k
public import Library.Steps.P1t51brs
public import Library.Steps.P1t62p
public import Library.Steps.P1m6

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1LEV

open F16 P1OF Classical

abbrev ArtRed (k : Type) [Field k] {V : Type} (Δ : Finset (Finset V)) {d : ℕ} (c : Fin d → V → k) : Type :=
  P5P81K.FaceRing k Δ ⧸
    Ideal.span (Set.range fun l : Fin d => P5P81K.cls k Δ (∑ v ∈ Δ.biUnion id, MvPolynomial.C (c l v) * MvPolynomial.X v))

/-- The class in the Artinian reduction of a polynomial. -/
noncomputable def red (k : Type) [Field k] {V : Type} (Δ : Finset (Finset V)) {d : ℕ} (c : Fin d → V → k)
    (p : MvPolynomial V k) : ArtRed k Δ c :=
  Ideal.Quotient.mk _ (P5P81K.cls k Δ p)

/-- the elements killed by every variable. -/
noncomputable def socle (k : Type) [Field k] {V : Type} (Δ : Finset (Finset V)) {d : ℕ} (c : Fin d → V → k) : Set (ArtRed k Δ c) :=
  {a | ∀ v : V, red k Δ c (MvPolynomial.X v) * a = 0}

/-- the span of the classes of the monomials of degree `e`. -/
noncomputable def degPart (k : Type) [Field k] {V : Type} (Δ : Finset (Finset V)) {d : ℕ} (c : Fin d → V → k) (e : ℕ) :
    Submodule k (ArtRed k Δ c) :=
  Submodule.span k {a | ∃ s : V →₀ ℕ, (s.sum fun _ x => x) = e ∧ a = red k Δ c (MvPolynomial.monomial s 1)}

/-- **Corollary 6.3 (3), levelness, the full parking complex.** -/
def LEVF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (k : Type) [Field k] (c : Fin (Fintype.card B) → FUSS.FussVtx B → k),
      (∀ F ∈ cpfL cs χ m, F.card = Fintype.card B → LinearIndependent k (fun v : F => fun l => c l v)) →
        socle k (cpfL cs χ m) c ⊆ degPart k (cpfL cs χ m) c (Fintype.card B)

/-- **Corollary 6.3 (3), levelness, the positive part.** -/
def LEVP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (k : Type) [Field k] (c : Fin (Fintype.card B) → FUSS.FussVtx B → k),
      (∀ F ∈ P1T51B.cpfPos cs χ m, F.card = Fintype.card B → LinearIndependent k (fun v : F => fun l => c l v)) →
        socle k (P1T51B.cpfPos cs χ m) c ⊆ degPart k (P1T51B.cpfPos cs χ m) c (Fintype.card B)

def UNIT_P1LEV : Prop := LEVF ∧ LEVP

end P1LEV

namespace HXP1LEVAux

open Classical MvPolynomial

noncomputable section

variable {k V : Type} [Field k]

private def onFacet (G : Finset V) : MvPolynomial V k →ₐ[k] MvPolynomial V k :=
  aeval fun v => if v ∈ G then X v else 0

private theorem onFacet_monomial (G : Finset V) (s : V →₀ ℕ) (r : k) :
    onFacet G (monomial s r) = if s.support ⊆ G then monomial s r else 0 := by
  simp only [onFacet, aeval_monomial, algebraMap_eq]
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

private theorem onFacet_coeff (G : Finset V) (f : MvPolynomial V k) (s : V →₀ ℕ) :
    (onFacet G f).coeff s = if s.support ⊆ G then f.coeff s else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial a r =>
    by_cases h : a = s
    · subst a
      by_cases hs : s.support ⊆ G <;> simp [onFacet_monomial, hs]
    · by_cases ha : a.support ⊆ G <;> by_cases hs : s.support ⊆ G <;>
        simp [onFacet_monomial, ha, hs, coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
    split_ifs <;> simp

private theorem onFacet_prod (G T : Finset V) :
    onFacet G (∏ v ∈ T, X v : MvPolynomial V k) = if T ⊆ G then ∏ v ∈ T, X v else 0 := by
  simp only [onFacet, map_prod, aeval_X]
  split_ifs with h
  · exact Finset.prod_congr rfl (fun v hv => if_pos (h hv))
  · obtain ⟨v, hv, hvG⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hv (if_neg hvG)

private def params {d : ℕ} (c : Fin d → V → k) (U : Finset V) (l : Fin d) :
    MvPolynomial V k :=
  ∑ v ∈ U, C (c l v) * X v

private theorem onFacet_params {d : ℕ} (c : Fin d → V → k)
    {G U : Finset V} (h : G ⊆ U) (q : MvPolynomial (Fin d) k) :
    onFacet G (aeval (params c U) q) = aeval (params c G) q := by
  have he : (onFacet G).comp (aeval (params c U)) = aeval (params c G) := by
    apply algHom_ext
    intro l
    simp only [AlgHom.comp_apply, aeval_X, params, onFacet, map_sum, map_mul,
      aeval_C, algebraMap_eq]
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h]
  exact DFunLike.congr_fun he q

private theorem onFacet_eq_of_cls_eq {Δ : Finset (Finset V)}
    (hcl : ∀ S ∈ Δ, ∀ T ⊆ S, T ∈ Δ) {G : Finset V} (hG : G ∈ Δ)
    {p q : MvPolynomial V k} (h : P5P81K.cls k Δ p = P5P81K.cls k Δ q) :
    onFacet G p = onFacet G q := by
  have hs : p - q ∈ P5P81K.faceIdeal k Δ := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change P5P81K.cls k Δ (p - q) = 0
    rw [map_sub, h, sub_self]
  have hz : onFacet G (p - q) = 0 := by
    ext s
    rw [onFacet_coeff]
    split_ifs with hx
    · have hn := (P5P81K.mem_faceIdeal_iff Δ hcl _).mp hs
      exact not_ne_iff.mp fun h0 => hn s (mem_support_iff.mpr h0) (hcl G hG _ hx)
    · simp
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

private theorem cls_eq_zero_of_onFacets {Δ : Finset (Finset V)}
    (hcl : ∀ S ∈ Δ, ∀ T ⊆ S, T ∈ Δ) {p : MvPolynomial V k}
    (h : ∀ G ∈ Δ, onFacet G p = 0) : P5P81K.cls k Δ p = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (P5P81K.mem_faceIdeal_iff Δ hcl _).mpr
  intro s hs hface
  have hz := congrArg (fun p : MvPolynomial V k => p.coeff s) (h s.support hface)
  exact (mem_support_iff.mp hs) (by simpa [onFacet_coeff] using hz)

private theorem prod_variables (S : Finset V) :
    (∏ v ∈ S, X v : MvPolynomial V k) = monomial (∑ v ∈ S, Finsupp.single v 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem squarefree_apply (S : Finset V) (v : V) :
    (∑ u ∈ S, Finsupp.single u 1 : V →₀ ℕ) v = if v ∈ S then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem squarefree_le {S : Finset V} {s : V →₀ ℕ} (h : S ⊆ s.support) :
    (∑ v ∈ S, Finsupp.single v 1 : V →₀ ℕ) ≤ s := by
  rw [Finsupp.le_def]
  intro v
  rw [squarefree_apply]
  split_ifs with hv
  · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (h hv))
  · exact Nat.zero_le _

private theorem subset_of_support_mul {S : Finset V} {p : MvPolynomial V k}
    {s : V →₀ ℕ} (h : s ∈ (p * ∏ v ∈ S, X v).support) : S ⊆ s.support := by
  rw [prod_variables, mem_support_iff, coeff_mul_monomial'] at h
  split_ifs at h with hle
  · intro v hv
    have hv' := Finsupp.le_def.mp hle v
    rw [squarefree_apply, if_pos hv] at hv'
    exact Finsupp.mem_support_iff.mpr (by omega)
  · exact False.elim (h (by simp))

private theorem prod_variables_ne_zero (S : Finset V) :
    (∏ v ∈ S, X v : MvPolynomial V k) ≠ 0 := by
  rw [prod_variables]
  simp

/-- On one facet the parameters are a change of polynomial coordinates. -/
private theorem facet_coordinates {d : ℕ} (c : Fin d → V → k) (G : Finset V)
    (hG : G.card = d) (hi : LinearIndependent k (fun v : G => fun l => c l v)) :
    ∃ ψ : MvPolynomial V k →ₐ[k] MvPolynomial (Fin d) k,
      ψ.comp (aeval (params c G)) = AlgHom.id k _ ∧
      (aeval (params c G)).comp ψ = onFacet G ∧
      ∀ p, constantCoeff (ψ p) = constantCoeff p := by
  have hcard : Fintype.card G = Module.finrank k (Fin d → k) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simpa using hG
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hi hcard
  have hb (v : G) : b v = fun l => c l v := by simp [b]
  let r (v : V) (l : Fin d) : k :=
    if h : v ∈ G then b.repr (Pi.single l 1) ⟨v, h⟩ else 0
  have hr v (hv : v ∈ G) l : r v l = b.repr (Pi.single l 1) ⟨v, hv⟩ := by
    simp [r, hv]
  have hr0 v (hv : v ∉ G) l : r v l = 0 := by simp [r, hv]
  have key1 (l j : Fin d) : ∑ v ∈ G, c l v * r v j = if l = j then 1 else 0 := by
    have h := congrFun (b.sum_repr (Pi.single j (1 : k))) l
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← Finset.sum_coe_sort G]
    calc
      ∑ v : G, c l v * r v j = ∑ v : G, b.repr (Pi.single j 1) v * b v l := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hr v v.property, hb, mul_comm]
      _ = _ := by rw [h, Pi.single_apply]
  have key2 (v : V) (hv : v ∈ G) (u : V) (hu : u ∈ G) :
      ∑ j, r v j * c j u = if v = u then 1 else 0 := by
    have h := congrArg (fun z => b.repr z ⟨v, hv⟩) (pi_eq_sum_univ' (b ⟨u, hu⟩))
    simp only [Module.Basis.repr_self, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] at h
    calc
      ∑ j, r v j * c j u = ∑ j, b ⟨u, hu⟩ j * b.repr (Pi.single j 1) ⟨v, hv⟩ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hr v hv, hb, mul_comm]
      _ = Finsupp.single (⟨u, hu⟩ : G) (1 : k) ⟨v, hv⟩ := h.symm
      _ = _ := by
        rw [Finsupp.single_apply]
        by_cases e : v = u
        · subst u; simp
        · rw [if_neg, if_neg e]
          exact fun he => e (congrArg Subtype.val he).symm
  let ψ : MvPolynomial V k →ₐ[k] MvPolynomial (Fin d) k :=
    aeval fun v => ∑ j, C (r v j) * X j
  have hψX (v : V) : ψ (X v) = ∑ j, C (r v j) * X j := by simp [ψ]
  have hψθ (l : Fin d) : ψ (params c G l) = X l := by
    calc
      ψ (params c G l) = ∑ v ∈ G, ∑ j, C (c l v * r v j) * X j := by
        simp only [params, map_sum, map_mul, hψX, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun j _ => ?_))
        simp [ψ, map_mul, mul_assoc, aeval_C, algebraMap_eq]
      _ = ∑ j, C (∑ v ∈ G, c l v * r v j) * X j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_sum, Finset.sum_mul]
      _ = X l := by
        simp only [key1]
        rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hj
          rw [if_neg (Ne.symm hj), map_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ l) h
  have hθψ (v : V) (hv : v ∈ G) : aeval (params c G) (ψ (X v)) = X v := by
    calc
      aeval (params c G) (ψ (X v)) = ∑ j, ∑ u ∈ G, C (r v j * c j u) * X u := by
        rw [hψX]
        simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, params, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun u _ => ?_))
        simp only [map_mul, mul_assoc]
      _ = ∑ u ∈ G, C (∑ j, r v j * c j u) * X u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [map_sum, Finset.sum_mul]
      _ = X v := by
        rw [Finset.sum_eq_single v]
        · rw [key2 v hv v hv, if_pos rfl, map_one, one_mul]
        · intro u hu huv
          rw [key2 v hv u hu, if_neg (Ne.symm huv), map_zero, zero_mul]
        · intro h; exact absurd hv h
  refine ⟨ψ, ?_, ?_, ?_⟩
  · apply algHom_ext
    intro l
    rw [AlgHom.comp_apply, aeval_X, hψθ, AlgHom.id_apply]
  · apply algHom_ext
    intro v
    simp only [AlgHom.comp_apply, onFacet, aeval_X]
    by_cases hv : v ∈ G
    · rw [if_pos hv, hθψ v hv]
    · rw [if_neg hv, hψX]
      simp [hr0 v hv]
  · let ct (I : Type) : MvPolynomial I k →ₐ[k] k :=
      ⟨constantCoeff, fun a => constantCoeff_C _ a⟩
    have he : (ct (Fin d)).comp ψ = ct V := by
      apply algHom_ext
      intro v
      change constantCoeff (ψ (X v)) = constantCoeff (X v)
      simp [hψX]
    exact fun p => DFunLike.congr_fun he p

private def shellSum {d N : ℕ} (c : Fin d → V → k) (U : Finset V)
    (S : ℕ → Finset V) (q : Fin N → MvPolynomial (Fin d) k) : MvPolynomial V k :=
  ∑ j : Fin N, aeval (params c U) (q j) * ∏ v ∈ S j, X v

private theorem shellSum_add {d N : ℕ} (c : Fin d → V → k) (U : Finset V)
    (S : ℕ → Finset V) (p q : Fin N → MvPolynomial (Fin d) k) :
    shellSum c U S (p + q) = shellSum c U S p + shellSum c U S q := by
  simp only [shellSum, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem shellSum_combine {d N : ℕ} {ι : Type} [Fintype ι]
    (c : Fin d → V → k) (U : Finset V) (S : ℕ → Finset V)
    (a : ι → MvPolynomial (Fin d) k) (b : ι → Fin N → MvPolynomial (Fin d) k) :
    shellSum c U S (fun i => ∑ j, a j * b j i) =
      ∑ j, aeval (params c U) (a j) * shellSum c U S (b j) := by
  simp only [shellSum, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem shellSum_single {d N : ℕ} (c : Fin d → V → k) (U : Finset V)
    (S : ℕ → Finset V) (i : Fin N) (p : MvPolynomial (Fin d) k) :
    shellSum c U S (Pi.single i p) = aeval (params c U) p * ∏ v ∈ S i, X v := by
  unfold shellSum
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
  · simp

section Shelling

variable {Δ : Finset (Finset V)} {d N : ℕ} {F T : ℕ → Finset V} {c : Fin d → V → k}

private theorem facet_mem (h : LFR2A1.IvData Δ d N F T) (i : Fin N) : F i ∈ Δ :=
  (((h.1 i i.isLt).2.2 (F i) subset_rfl).mpr (h.1 i i.isLt).2.1).1

private theorem restriction_new (h : LFR2A1.IvData Δ d N F T) (i : Fin N) {j : ℕ}
    (hj : j < i) : ¬ T i ⊆ F j :=
  (((h.1 i i.isLt).2.2 (T i) (h.1 i i.isLt).2.1).mpr subset_rfl).2 j hj

private theorem facet_subset_verts (h : LFR2A1.IvData Δ d N F T)
    (i : Fin N) : F i ⊆ Δ.biUnion id :=
  fun _ hv => Finset.mem_biUnion.mpr ⟨F i, facet_mem h i, hv⟩

/-- An expansion for a polynomial all of whose terms are divisible by the
squarefree monomial of `D`. Its shelling terms are indexed by facets containing
`D` and use the restrictions enlarged by `D`. -/
private theorem expand_supported (h : LFR2A1.IvData Δ d N F T)
    (hcl : ∀ S ∈ Δ, ∀ U ⊆ S, U ∈ Δ)
    (hc : ∀ S ∈ Δ, S.card = d → LinearIndependent k (fun v : S => fun l => c l v))
    (D : Finset V) (p : MvPolynomial V k)
    (hp : ∀ a ∈ p.support, D ⊆ a.support) :
    ∃ q : Fin N → MvPolynomial (Fin d) k,
      (∀ j : Fin N, ¬ D ⊆ F j → q j = 0) ∧
      P5P81K.cls k Δ (shellSum c (Δ.biUnion id) (fun j => T j ∪ D) q) =
        P5P81K.cls k Δ p := by
  let W := Δ.biUnion id
  let S : ℕ → Finset V := fun j => T j ∪ D
  suffices aux : ∀ r i, i + r = N → ∀ f : MvPolynomial V k,
      (∀ a ∈ f.support, D ⊆ a.support) →
      (∀ j : Fin N, (j : ℕ) < i → onFacet (F j) f = 0) →
      ∃ q : Fin N → MvPolynomial (Fin d) k,
        (∀ j : Fin N, (j : ℕ) < i ∨ ¬ D ⊆ F j → q j = 0) ∧
        P5P81K.cls k Δ (shellSum c W S q) = P5P81K.cls k Δ f by
    obtain ⟨q, hq, eq⟩ := aux N 0 (by omega) p hp (fun _ hj => absurd hj (Nat.not_lt_zero _))
    exact ⟨q, fun j hj => hq j (Or.inr hj), eq⟩
  intro r
  induction r with
  | zero =>
    intro i hi f _ hf
    refine ⟨0, fun _ _ => rfl, ?_⟩
    have hz : P5P81K.cls k Δ f = 0 := by
      apply cls_eq_zero_of_onFacets hcl
      intro G hG
      obtain ⟨j, hj, hGF⟩ := h.2 G hG
      have hzero := hf ⟨j, hj⟩ (by dsimp; omega)
      ext a
      rw [onFacet_coeff]
      split_ifs with ha
      · have := congrArg (fun p : MvPolynomial V k => p.coeff a) hzero
        rwa [onFacet_coeff, if_pos (ha.trans hGF)] at this
      · simp
    simpa [shellSum, hz]
  | succ r ih =>
    intro i hi f hd hf
    let I : Fin N := ⟨i, by omega⟩
    by_cases hD : D ⊆ F i
    · have hS : S i ⊆ F i := Finset.union_subset (h.1 i I.isLt).2.1 hD
      let t : V →₀ ℕ := ∑ v ∈ S i, Finsupp.single v 1
      let g := onFacet (F i) f
      have ht (a : V →₀ ℕ) (ha : a ∈ g.support) : t ≤ a := by
        have hane := mem_support_iff.mp ha
        change (onFacet (F i) f).coeff a ≠ 0 at hane
        rw [onFacet_coeff] at hane
        split_ifs at hane with hF
        · apply squarefree_le
          apply Finset.union_subset _ (hd a (mem_support_iff.mpr hane))
          apply ((h.1 i I.isLt).2.2 a.support hF).mp
          refine ⟨hcl _ (facet_mem h I) _ hF, fun j hj haF => hane ?_⟩
          have eq := congrArg (fun p : MvPolynomial V k => p.coeff a) (hf ⟨j, by omega⟩ hj)
          rwa [onFacet_coeff, if_pos haF, MvPolynomial.coeff_zero] at eq
        · exact False.elim (hane rfl)
      let u := ∑ a ∈ g.support, monomial (a - t) (g.coeff a)
      have hfac : g = u * ∏ v ∈ S i, X v := by
        conv_lhs => rw [as_sum g]
        dsimp only [u]
        rw [Finset.sum_mul, prod_variables]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [monomial_mul_monomial, show (∑ v ∈ S i, Finsupp.single v 1) = t from rfl,
          tsub_add_cancel_of_le (ht a ha), mul_one]
      obtain ⟨ψ, _, hψ, _⟩ := facet_coordinates c (F i) (h.1 i I.isLt).1
        (hc _ (facet_mem h I) (h.1 i I.isLt).1)
      let q := ψ u
      let term := aeval (params c W) q * ∏ v ∈ S i, X v
      have hterm : onFacet (F i) term = g := by
        have eq := congrArg (onFacet (F i)) hfac
        have hg : onFacet (F i) g = g := by
          ext a
          simp only [g, onFacet_coeff]
          split_ifs <;> simp
        rw [hg, map_mul, onFacet_prod, if_pos hS] at eq
        have hq : aeval (params c (F i)) q = onFacet (F i) u :=
          DFunLike.congr_fun hψ u
        rw [map_mul, onFacet_params c (facet_subset_verts h I), onFacet_prod, if_pos hS, hq]
        exact eq.symm
      have hresD : ∀ a ∈ (f - term).support, D ⊆ a.support := by
        intro a ha
        by_cases haf : a ∈ f.support
        · exact hd a haf
        · have hat : a ∈ term.support := by
            by_contra hat
            simpa [coeff_sub, notMem_support_iff.mp haf, notMem_support_iff.mp hat] using
              (mem_support_iff.mp ha)
          exact (Finset.subset_union_right : D ⊆ S i).trans (subset_of_support_mul hat)
      have hresF (j : Fin N) (hj : (j : ℕ) < i + 1) : onFacet (F j) (f - term) = 0 := by
        rw [map_sub]
        by_cases hj' : (j : ℕ) < i
        · have hn : ¬ S i ⊆ F j := fun hs => restriction_new h I hj'
            ((Finset.subset_union_left : T i ⊆ S i).trans hs)
          rw [hf j hj']
          change 0 - onFacet (F j) (aeval (params c W) q * ∏ v ∈ S i, X v) = 0
          rw [map_mul, onFacet_prod, if_neg hn, mul_zero, sub_zero]
        · have hj'': j = I := Fin.ext (by change (j : ℕ) = i; omega)
          subst j
          exact sub_eq_zero.mpr hterm.symm
      obtain ⟨q', hq', heq⟩ := ih (i + 1) (by omega) _ hresD hresF
      refine ⟨q' + Pi.single I q, ?_, ?_⟩
      · intro j hj
        have hjI : j ≠ I := by
          intro e
          subst j
          exact hj.elim (Nat.lt_irrefl _) (fun hn => hn hD)
        rw [Pi.add_apply, hq' j (hj.imp (fun hl => by omega) id),
          Pi.single_eq_of_ne hjI, add_zero]
      · rw [shellSum_add, shellSum_single, map_add, heq]
        change P5P81K.cls k Δ (f - term) + P5P81K.cls k Δ term = _
        rw [← map_add, sub_add_cancel]
    · have hzero : onFacet (F i) f = 0 := by
        ext a
        rw [onFacet_coeff, MvPolynomial.coeff_zero]
        split_ifs with ha
        · apply not_ne_iff.mp
          intro hh
          exact hD ((hd a (mem_support_iff.mpr hh)).trans ha)
        · rfl
      obtain ⟨q, hq, heq⟩ := ih (i + 1) (by omega) f hd (fun j hj => by
        by_cases hj' : (j : ℕ) < i
        · exact hf j hj'
        · have he : (j : ℕ) = i := by omega
          rw [he]
          exact hzero)
      exact ⟨q, fun j hj => hq j (hj.imp (fun hj => by omega) id), heq⟩

private theorem onFacet_shellSum (h : LFR2A1.IvData Δ d N F T)
    {S : ℕ → Finset V} (hs : ∀ j : Fin N, T j ⊆ S j)
    (p : Fin N → MvPolynomial (Fin d) k) (i : Fin N)
    (hp : ∀ j : Fin N, j < i → p j = 0) :
    onFacet (F i) (shellSum c (Δ.biUnion id) S p) =
      aeval (params c (F i)) (p i) *
        (if S i ⊆ F i then ∏ v ∈ S i, X v else 0) := by
  rw [shellSum, map_sum, Finset.sum_eq_single i]
  · rw [map_mul, onFacet_params c (facet_subset_verts h i), onFacet_prod]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · simp [hp j hj]
    · have hn := fun ht => restriction_new h j (Fin.lt_def.mp hj) ((hs j).trans ht)
      rw [map_mul, onFacet_prod, if_neg hn, mul_zero]
  · simp

private theorem shell_prefix (h : LFR2A1.IvData Δ d N F T)
    (hc : ∀ S ∈ Δ, S.card = d → LinearIndependent k (fun v : S => fun l => c l v))
    {S : ℕ → Finset V} (hs : ∀ j : Fin N, T j ⊆ S j) (p : Fin N → MvPolynomial (Fin d) k)
    (hp : ∀ j : Fin N, ¬ S j ⊆ F j → p j = 0) (n : ℕ)
    (hz : ∀ j : Fin N, (j : ℕ) < n → onFacet (F j) (shellSum c (Δ.biUnion id) S p) = 0) :
    ∀ j : Fin N, (j : ℕ) < n → p j = 0 := by
  intro i hi
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hS : S i ⊆ F i
    · have he := onFacet_shellSum (c := c) h hs p i (fun j hj =>
        ih j hj (lt_trans (Fin.lt_def.mp hj) hi))
      rw [if_pos hS, hz i hi] at he
      have he' := (mul_eq_zero.mp he.symm).resolve_right (prod_variables_ne_zero _)
      obtain ⟨ψ, hψ, _, _⟩ := facet_coordinates c (F i) (h.1 i i.isLt).1
        (hc _ (facet_mem h i) (h.1 i i.isLt).1)
      have hq : ψ (aeval (params c (F i)) (p i)) = p i := DFunLike.congr_fun hψ _
      rw [he', map_zero] at hq
      exact hq.symm
    · exact hp i hS

private theorem shellSum_injective (h : LFR2A1.IvData Δ d N F T)
    (hcl : ∀ S ∈ Δ, ∀ U ⊆ S, U ∈ Δ)
    (hc : ∀ S ∈ Δ, S.card = d → LinearIndependent k (fun v : S => fun l => c l v)) :
    Function.Injective fun p : Fin N → MvPolynomial (Fin d) k =>
      P5P81K.cls k Δ (shellSum c (Δ.biUnion id) T p) := by
  intro p q he
  have diff : shellSum c (Δ.biUnion id) T (p - q) =
      shellSum c (Δ.biUnion id) T p - shellSum c (Δ.biUnion id) T q := by
    simp only [shellSum, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  funext i
  apply sub_eq_zero.mp
  exact shell_prefix h hc (fun _ => subset_rfl) (p - q)
    (fun j hj => False.elim (hj (h.1 j j.isLt).2.1)) N
    (fun j _ => by
      rw [diff, map_sub, onFacet_eq_of_cls_eq hcl (facet_mem h j) he, sub_self]) i i.isLt

private def reduceFace (Δ : Finset (Finset V)) (c : Fin d → V → k) :
    P5P81K.FaceRing k Δ →ₐ[k] P1LEV.ArtRed k Δ c :=
  Ideal.Quotient.mkₐ k _

private def reducePoly (Δ : Finset (Finset V)) (c : Fin d → V → k) :
    MvPolynomial V k →ₐ[k] P1LEV.ArtRed k Δ c :=
  (reduceFace Δ c).comp (P5P81K.cls k Δ)

private theorem reduce_mul_of_right_zero (p q : MvPolynomial V k)
    (hq : reducePoly Δ c q = 0) : reducePoly Δ c (p * q) = 0 := calc
  _ = reducePoly Δ c p * reducePoly Δ c q := map_mul (reducePoly Δ c) p q
  _ = reducePoly Δ c p * reducePoly Δ c 0 :=
    congrArg (fun x => reducePoly Δ c p * x) (hq.trans (map_zero (reducePoly Δ c)).symm)
  _ = 0 := by rw [← map_mul, mul_zero, map_zero]

private theorem reduce_param (p : MvPolynomial (Fin d) k) :
    reducePoly Δ c (aeval (params c (Δ.biUnion id)) p) =
      reducePoly Δ c (C (constantCoeff p)) := by
  have he : (reducePoly Δ c).comp (aeval (params c (Δ.biUnion id))) =
      (reducePoly Δ c).comp (aeval (fun _ : Fin d => (0 : MvPolynomial V k))) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, map_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨i, rfl⟩
  have h := DFunLike.congr_fun he p
  simpa only [AlgHom.comp_apply, aeval_zero', algebraMap_eq] using h

private theorem zero_reduction_coefficients (h : LFR2A1.IvData Δ d N F T)
    (hcl : ∀ S ∈ Δ, ∀ U ⊆ S, U ∈ Δ)
    (hc : ∀ S ∈ Δ, S.card = d → LinearIndependent k (fun v : S => fun l => c l v))
    (p : Fin N → MvPolynomial (Fin d) k)
    (hp : reducePoly Δ c (shellSum c (Δ.biUnion id) T p) = 0) :
    ∀ j, constantCoeff (p j) = 0 := by
  let W := Δ.biUnion id
  have hm : P5P81K.cls k Δ (shellSum c W T p) ∈
      Ideal.span (Set.range fun l => P5P81K.cls k Δ (params c W l)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  have hrepr (l : Fin d) : ∃ q : Fin N → MvPolynomial (Fin d) k,
      P5P81K.cls k Δ (shellSum c W T q) = b l := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (b l)
    obtain ⟨q, _, hq⟩ := expand_supported h hcl hc ∅ f (fun _ _ => Finset.empty_subset _)
    have hf' : P5P81K.cls k Δ f = b l := hf
    refine ⟨q, ?_⟩
    rw [← hf']
    simpa only [Finset.union_empty] using hq
  choose q hq using hrepr
  have he : p = fun j => ∑ l : Fin d, X l * q l j := by
    apply shellSum_injective h hcl hc
    change P5P81K.cls k Δ (shellSum c W T p) =
      P5P81K.cls k Δ (shellSum c W T (fun j => ∑ l : Fin d, X l * q l j))
    rw [shellSum_combine, map_sum]
    rw [← hb]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul, aeval_X, hq, mul_comm]
  simp [he, map_sum, map_mul]

private theorem top_product_killed (h : LFR2A1.IvData Δ d N F T)
    (hcl : ∀ S ∈ Δ, ∀ U ⊆ S, U ∈ Δ)
    (hc : ∀ S ∈ Δ, S.card = d → LinearIndependent k (fun v : S => fun l => c l v))
    (G : Finset V) (hG : G ∈ Δ) (hd : G.card = d) (v : V) :
    reducePoly Δ c (X v * ∏ u ∈ G, X u) = 0 := by
  obtain ⟨ψ, _, hψ, hct⟩ := facet_coordinates c G hd (hc G hG hd)
  let W := Δ.biUnion id
  have hGW : G ⊆ W := fun _ hu => Finset.mem_biUnion.mpr ⟨G, hG, hu⟩
  let p := aeval (params c W) (ψ (X v)) * ∏ u ∈ G, X u
  have he : P5P81K.cls k Δ (X v * ∏ u ∈ G, X u) = P5P81K.cls k Δ p := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply cls_eq_zero_of_onFacets hcl
    intro H hH
    by_cases hsub : G ⊆ H
    · have Hle : H.card ≤ d := by
        obtain ⟨j, hj, hHF⟩ := h.2 H hH
        simpa [(h.1 j hj).1] using Finset.card_le_card hHF
      have e : G = H := Finset.eq_of_subset_of_card_le hsub (hd ▸ Hle)
      subst H
      have hψv : aeval (params c G) (ψ (X v)) = onFacet G (X v) := DFunLike.congr_fun hψ _
      simp only [p, map_sub, map_mul, onFacet_params c hGW, hψv, sub_self]
    · change onFacet H
          (X v * (∏ u ∈ G, X u) - aeval (params c W) (ψ (X v)) * ∏ u ∈ G, X u) = 0
      rw [map_sub, map_mul, map_mul, onFacet_prod, if_neg hsub, mul_zero, mul_zero, sub_zero]
  change reduceFace Δ c (P5P81K.cls k Δ _) = _
  rw [he]
  change reducePoly Δ c (aeval (params c W) (ψ (X v)) * ∏ u ∈ G, X u) = 0
  rw [mul_comm]
  apply reduce_mul_of_right_zero
  rw [reduce_param, hct, constantCoeff_X, map_zero, map_zero]

private theorem squarefree_degree (S : Finset V) :
    (∑ v ∈ S, Finsupp.single v 1 : V →₀ ℕ).sum (fun _ x => x) = S.card := by
  have hs : (∑ v ∈ S, Finsupp.single v 1 : V →₀ ℕ).support = S := by
    ext v
    by_cases hv : v ∈ S <;> simp [Finsupp.mem_support_iff, squarefree_apply, hv]
  rw [Finsupp.sum, hs]
  simp +contextual [squarefree_apply]

private theorem top_product_degree (S : Finset V) (hs : S.card = d) :
    reducePoly Δ c (∏ v ∈ S, X v) ∈ P1LEV.degPart k Δ c d := by
  rw [prod_variables]
  exact Submodule.subset_span ⟨_, (squarefree_degree S).trans hs, rfl⟩

/-- A zero class represented by a polynomial divisible by a squarefree
monomial has an expansion with zero constant coefficients after enlarging the
restriction faces by its support. The prescribed shelling first establishes
this in its own basis, and the coefficients then transfer to the given shelling. -/
private theorem expand_zero_supported (h : LFR2A1.IvData Δ d N F T)
    (hcl : ∀ S ∈ Δ, ∀ U ⊆ S, U ∈ Δ)
    (hc : ∀ S ∈ Δ, S.card = d → LinearIndependent k (fun v : S => fun l => c l v))
    {N' : ℕ} {F' T' : ℕ → Finset V} (h' : LFR2A1.IvData Δ d N' F' T')
    (D : Finset V) (hpres : ∀ i < N', D ⊆ F' i → D ⊆ T' i)
    (g : MvPolynomial V k) (hg : ∀ s ∈ g.support, D ⊆ s.support)
    (hz : reducePoly Δ c g = 0) :
    ∃ p : Fin N → MvPolynomial (Fin d) k,
      (∀ j : Fin N, ¬ D ⊆ F j → p j = 0) ∧ (∀ j, constantCoeff (p j) = 0) ∧
      P5P81K.cls k Δ (shellSum c (Δ.biUnion id) (fun j => T j ∪ D) p) = P5P81K.cls k Δ g := by
  let W := Δ.biUnion id
  let S : ℕ → Finset V := fun j => T j ∪ D
  obtain ⟨q, hq, hqg⟩ := expand_supported h' hcl hc D g hg
  let b (j : Fin N') : MvPolynomial V k :=
    if D ⊆ F' j then ∏ v ∈ T' j, X v else 0
  have he : shellSum c W (fun j => T' j ∪ D) q = shellSum c W T' q := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : D ⊆ F' j
    · dsimp only
      rw [Finset.union_eq_left.mpr (hpres j j.isLt hj)]
    · simp [hq j hj]
  have hqb : shellSum c W T' q = ∑ j : Fin N', aeval (params c W) (q j) * b j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : D ⊆ F' j <;> simp [b, hj, hq]
  rw [he] at hqg
  have hct := zero_reduction_coefficients h' hcl hc q (by
    change reduceFace Δ c (P5P81K.cls k Δ (shellSum c W T' q)) = 0
    rw [hqg]
    exact hz)
  have hb (j : Fin N') (s : V →₀ ℕ) (hs : s ∈ (b j).support) : D ⊆ s.support := by
    by_cases hj : D ⊆ F' j
    · apply (hpres j j.isLt hj).trans
      apply subset_of_support_mul (p := (1 : MvPolynomial V k))
      simpa [b, hj] using hs
    · simp [b, hj] at hs
  choose a ha heq using fun j => expand_supported h hcl hc D (b j) (hb j)
  refine ⟨fun i => ∑ j, q j * a j i, ?_, ?_, ?_⟩
  · intro i hi
    simp [ha _ i hi]
  · intro i
    simp [map_sum, map_mul, hct]
  · rw [shellSum_combine, map_sum, ← hqg, hqb, map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_mul, map_mul, heq j])

private theorem level_of_prescribed
    (hcl : F1.IsComplex Δ)
    (hsh : ∀ D ∈ Δ, ∃ N F T, LFR2A1.IvData Δ d N F T ∧ ∀ i < N, D ⊆ F i → D ⊆ T i)
    (hc : ∀ S ∈ Δ, S.card = d → LinearIndependent k (fun v : S => fun l => c l v)) :
    P1LEV.socle k Δ c ⊆ P1LEV.degPart k Δ c d := by
  obtain ⟨N, F, T, h, _⟩ := hsh ∅ hcl.1
  let W := Δ.biUnion id
  intro a ha
  change ∀ v, reducePoly Δ c (X v) * a = 0 at ha
  obtain ⟨f₀, hf₀⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective f₀
  have hfa : reducePoly Δ c f = a := by
    change reduceFace Δ c (Ideal.Quotient.mk _ f) = a
    rw [hf]
    exact hf₀
  obtain ⟨q, _, hq⟩ := expand_supported h hcl.2 hc ∅ f (fun _ _ => Finset.empty_subset _)
  simp only [Finset.union_empty] at hq
  have ha' : a = reducePoly Δ c (∑ j : Fin N, C (constantCoeff (q j)) * ∏ v ∈ T j, X v) := by
    rw [← hfa]
    have he := congrArg (reduceFace Δ c) hq
    change reducePoly Δ c (shellSum c W T q) = reducePoly Δ c f at he
    rw [← he]
    simp only [shellSum, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [reduce_param (Δ := Δ) (c := c) (q j)]
  let z (j : Fin N) : k := if (T j).card = d then 0 else constantCoeff (q j)
  let p := shellSum c W T (fun j => C (z j))
  let y (j : Fin N) : k := if (T j).card = d then constantCoeff (q j) else 0
  let t : MvPolynomial V k := ∑ j : Fin N, C (y j) * ∏ v ∈ T j, X v
  have ha_sum : a = reducePoly Δ c (p + t) := by
    rw [ha']
    apply congrArg (reducePoly Δ c)
    simp only [p, t, shellSum, aeval_C, algebraMap_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ht : (T j).card = d <;> simp [z, y, ht]
  have hT (j : Fin N) : T j ∈ Δ := hcl.2 _ (facet_mem h j) _ (h.1 j j.isLt).2.1
  have htop : reducePoly Δ c t ∈ P1LEV.degPart k Δ c d := by
    simp only [t, map_sum]
    apply Submodule.sum_mem
    intro j _
    by_cases ht : (T j).card = d
    · rw [map_mul, algHom_C, ← Algebra.smul_def]
      exact (P1LEV.degPart k Δ c d).smul_mem (y j) (top_product_degree (c := c) _ ht)
    · have he : C (y j) * (∏ v ∈ T j, X v) = (0 : MvPolynomial V k) := by simp [y, ht]
      rw [he, map_zero]
      exact (P1LEV.degPart k Δ c d).zero_mem
  have htopkill (v : V) : reducePoly Δ c (X v * t) = 0 := by
    dsimp only [t]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases ht : (T j).card = d
    · rw [mul_left_comm]
      exact reduce_mul_of_right_zero _ _ (top_product_killed h hcl.2 hc _ (hT j) ht v)
    · have he : C (y j) = (0 : MvPolynomial V k) := by simp [y, ht]
      rw [he, zero_mul, mul_zero, map_zero]
  have hpkill (v : V) : reducePoly Δ c (p * X v) = 0 := by
    calc
      _ = reducePoly Δ c (X v * p + 0) := by rw [add_zero, mul_comm]
      _ = reducePoly Δ c (X v * p) + reducePoly Δ c 0 := map_add (reducePoly Δ c) _ _
      _ = reducePoly Δ c (X v * p) + reducePoly Δ c (X v * t) :=
        congrArg (fun x => reducePoly Δ c (X v * p) + x)
          ((map_zero (reducePoly Δ c)).trans (htopkill v).symm)
      _ = reducePoly Δ c (X v * (p + t)) := by rw [mul_add, map_add]
      _ = 0 := by rw [map_mul, ← ha_sum]; exact ha v
  suffices hz : ∀ j, z j = 0 by
    have hp : p = 0 := by simp [p, shellSum, hz]
    change a ∈ P1LEV.degPart k Δ c d
    rw [ha_sum, hp, zero_add]
    exact htop
  by_contra hn
  push_neg at hn
  let J : Finset (Fin N) := Finset.univ.filter fun j => z j ≠ 0
  have hJ : J.Nonempty := by
    obtain ⟨j, hj⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := J.min' hJ
  have hi : z i ≠ 0 := (Finset.mem_filter.mp (J.min'_mem hJ)).2
  have hsmall (j : Fin N) (hj : j < i) : z j = 0 := by
    by_contra he
    exact not_le_of_gt hj (J.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  have hne : (T i).card ≠ d := by
    intro he
    exact hi (by simp [z, he])
  have hTi : T i ⊆ F i := (h.1 i i.isLt).2.1
  obtain ⟨v, hvF, hvT⟩ := Finset.not_subset.mp (show ¬ F i ⊆ T i from fun he =>
    hne (by rw [Finset.Subset.antisymm hTi he, (h.1 i i.isLt).1]))
  let D : Finset V := {v}
  have hD : D ∈ Δ := hcl.2 _ (facet_mem h i) _ (Finset.singleton_subset_iff.mpr hvF)
  obtain ⟨N', F', T', h', hp'⟩ := hsh D hD
  let g := p * X v
  have hg : ∀ s ∈ g.support, D ⊆ s.support := by
    intro s hs
    apply subset_of_support_mul (p := p)
    simpa [D, g] using hs
  obtain ⟨b, hb, hb0, hbg⟩ := expand_zero_supported h hcl.2 hc h' D hp' g hg (hpkill v)
  let S : ℕ → Finset V := fun j => T j ∪ D
  have hmask (j : Fin N) : onFacet (F j) (shellSum c W S b) = onFacet (F j) g :=
    onFacet_eq_of_cls_eq hcl.2 (facet_mem h j) hbg
  have hprev (j : Fin N) (hj : j < i) : onFacet (F j) g = 0 := by
    have he := onFacet_shellSum (c := c) h (S := T) (fun _ => subset_rfl) (fun l => C (z l)) j
      (fun l hl => by rw [hsmall l (hl.trans hj), map_zero])
    change onFacet (F j) (p * X v) = 0
    rw [map_mul, he, hsmall j hj, map_zero, map_zero, zero_mul, zero_mul]
  have hbefore : ∀ j : Fin N, j < i → b j = 0 :=
    shell_prefix h hc (S := S) (fun j => (Finset.subset_union_left : T j ⊆ S j)) b
      (fun j hj => hb j (fun hD => hj (Finset.union_subset (h.1 j j.isLt).2.1 hD))) i
      (fun j hj => (hmask j).trans (hprev j hj))
  have hSi : S i ⊆ F i := Finset.union_subset hTi (Finset.singleton_subset_iff.mpr hvF)
  have hbval := onFacet_shellSum (c := c) h (S := S)
    (fun j => (Finset.subset_union_left : T j ⊆ S j)) b i hbefore
  rw [hmask i, if_pos hSi] at hbval
  have hpval := onFacet_shellSum (c := c) h (S := T) (fun _ => subset_rfl) (fun l => C (z l)) i
    (fun l hl => by rw [hsmall l hl, map_zero])
  rw [if_pos hTi, aeval_C, algebraMap_eq] at hpval
  have hgval : onFacet (F i) g = C (z i) * ∏ u ∈ S i, X u := by
    change onFacet (F i) (p * X v) = _
    rw [map_mul, hpval, show onFacet (F i) (X v : MvPolynomial V k) = X v by simp [onFacet, hvF]]
    rw [show S i = insert v (T i) by simp [S, D, Finset.union_comm, Finset.singleton_union],
      Finset.prod_insert hvT]
    ring
  rw [hgval] at hbval
  have he := mul_right_cancel₀ (prod_variables_ne_zero (k := k) (S i)) hbval
  obtain ⟨ψ, hψ, _, _⟩ := facet_coordinates c (F i) (h.1 i i.isLt).1
    (hc _ (facet_mem h i) (h.1 i i.isLt).1)
  have hbi : ψ (aeval (params c (F i)) (b i)) = b i := DFunLike.congr_fun hψ _
  have h0 := hb0 i
  rw [← hbi, ← he, algHom_C] at h0
  exact hi (by simpa using h0)

end Shelling

private theorem positive_level : P1LEV.LEVP := by
  intro B W _ _ M _ _ cs χ m hm k _ c hc
  exact level_of_prescribed (HXP1T62PAux.positiveComplex cs χ m)
    (HXP1T62PAux.allPrescribed cs χ m hm) hc

section Full

open F1 F16 F18 FUSS P1OF
open F49.ProdApiAuxBlock HXP1L43AAux

attribute [local instance] FussVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

set_option quotPrecheck false

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {P : ParaPres B W}

local notation "joined(" f ", " e ")" => Finset.univ.biUnion (fun j => (f j).image (e j))
local notation "embedVertex(" e ")" =>
  (fun v : FussVtx _ => (⟨Finsupp.mapDomain e v.root, v.colour, Finsupp.mapDomain e v.pt⟩ : FussVtx _))
local notation "componentVertices(" P ")" => (fun j => embedVertex((P).e j))
local notation "prescribes(" K ", " n ", " s ")" =>
  ∃ (N : ℕ) (F T : ℕ → _), LFR2A1.IvData K n N F T ∧ ∀ i < N, s ⊆ F i → s ⊆ T i

private theorem full_irreducible (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (σ : Finset (FussVtx B)) (hσ : σ ∈ cpfL cs χ m) :
    prescribes(cpfL cs χ m, Fintype.card B, σ) := by
  obtain ⟨ρ, hr, _⟩ := HXP1T62PAux.positiveOrdering cs (P1T51B.swapC χ) m hm
  have hρ : IsLabOrd cs χ m ρ := by simpa only [HXP1T51BAux.Half.swap_swap] using hr
  obtain ⟨N, Cs, zs, hL⟩ := P1LISTX.unitProof_P1LISTX B W M cs hirr χ m hm ρ hρ
  by_cases hn : σ.Nonempty
  · obtain ⟨_, _, hk, _⟩ := (P1FCP.unitProof_FC1P P1MIN6.thm52_proved
      P1MIN4.lem43b_proved P1MIN2.l44_proved M cs hirr χ m hm ρ hρ (fun _ => 1)
      (P1SIGN.unitProof_P1SIGN B W M cs hirr χ m hm ρ hρ) ⟨N, Cs, zs, hL⟩ σ hσ hn).2
    exact ⟨N, _, _, hk N Cs zs hL⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨N, _, _, P1FCP.ivData_paper P1MIN6.thm52_proved
      P1MIN4.lem43b_proved M cs hirr χ m hm ρ hρ N Cs zs hL, fun _ _ _ => Finset.empty_subset _⟩

private theorem mem_full_face (S : Finset (FussVtx B)) (m : ℕ) :
    S ∈ cpfL cs χ m ↔ ∃ f w, f ∈ gammaP χ m ∧ pf χ f w = S := by
  unfold cpfL
  constructor
  · intro hS
    obtain ⟨⟨f,w⟩, hfw, he⟩ := P1FCP.mem_image_any.mp hS
    exact ⟨f, w, (Finset.mem_product.mp hfw).1, he⟩
  · rintro ⟨f, w, hf, rfl⟩
    exact P1FCP.mem_image_any.mpr ⟨(f,w), Finset.mem_product.mpr ⟨hf, P1FCP.mem_univ_any _⟩, rfl⟩

private theorem full_components_labels (h : PD cs χ P) (m : ℕ) (hm : 1 ≤ m)
    (f : Finset ((B →₀ ℝ) × ℕ)) :
    f ∈ gammaP χ m ↔ ∃ s : ∀ j, Finset (((P.Q j).B →₀ ℝ) × ℕ),
      (∀ j, s j ∈ gammaP (P.Q j).chi m) ∧ joined(s, (fun j => liftLab (P.e j))) = f := by
  let P' : ParaPres B W := { P with Q := fun j => { P.Q j with chi := P1F1.swapC (P.Q j).chi } }
  have h' : PD cs (P1F1.swapC χ) P' :=
    ⟨h.gen, h.mat, fun j i => congrArg Bool.not (h.col j i), h.inj, h.cross, h.cov⟩
  have same (j) {a b : ((P.Q j).B →₀ ℝ) × ℕ}
      (ha : a ∈ labelsM (P.Q j).cs m) (hb : b ∈ labelsM (P.Q j).cs m) :
      CompatP χ m (liftLab (P.e j) a) (liftLab (P.e j) b) ↔ CompatP (P.Q j).chi m a b :=
    (compat_swap χ m _ _).trans ((compat_same h' j m hm ha hb).trans (compat_swap _ m a b).symm)
  constructor
  · intro hf
    obtain ⟨hfl, hc⟩ := (HXP1T51BAux.face_iff χ).1 hf
    let s (j : Fin P.r) := (labelsM (P.Q j).cs m).filter fun a => liftLab (P.e j) a ∈ f
    refine ⟨s, ?_, ?_⟩
    · intro j
      apply (HXP1T51BAux.face_iff _).2
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro a ha b hb hab
      obtain ⟨hal, haf⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbl, hbf⟩ := Finset.mem_filter.mp hb
      exact (same j hal hbl).1 (hc _ haf _ hbf ((lift_injective (h.e_inj j)).ne hab))
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, s, Finset.mem_filter]
      constructor
      · rintro ⟨j, b, ⟨_, hb⟩, rfl⟩
        exact hb
      · intro ha
        obtain ⟨j, b, hb, rfl⟩ := label_cover h m (hfl ha)
        exact ⟨j, b, ⟨hb, ha⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have parts (j) := (HXP1T51BAux.face_iff _).1 (hs j)
    have locate (a) (ha : a ∈ joined(s, (fun j => liftLab (P.e j)))) :
        ∃ j b, b ∈ s j ∧ liftLab (P.e j) b = a := by
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] using ha
    apply (HXP1T51BAux.face_iff χ).2
    constructor
    · intro a ha
      obtain ⟨j, b, hb, rfl⟩ := locate _ ha
      have hbl := (parts j).1 hb
      exact (lift_label_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) m b ((label_iff _ m _).1 hbl).1).2 hbl
    · intro a ha b hb hab
      obtain ⟨j, x, hx, rfl⟩ := locate _ ha
      obtain ⟨l, y, hy, rfl⟩ := locate _ hb
      by_cases eq : j = l
      · subst l
        exact (same j ((parts j).1 hx) ((parts j).1 hy)).2
          ((parts j).2 x hx y hy (fun e => hab (congrArg _ e)))
      · exact (compat_swap χ m _ _).2
          (compat_different h' eq m hm ((parts j).1 hx) ((parts l).1 hy))

private theorem full_components_faces (h : PD cs χ P) (m : ℕ) (hm : 1 ≤ m)
    (S : Finset (FussVtx B)) :
    S ∈ cpfL cs χ m ↔ ∃ s : ∀ j, Finset (FussVtx (P.Q j).B),
      (∀ j, s j ∈ cpfL (P.Q j).cs (P.Q j).chi m) ∧ joined(s, componentVertices(P)) = S := by
  constructor
  · intro hS
    obtain ⟨f, w, hf, rfl⟩ := (mem_full_face S m).1 hS
    obtain ⟨f', hf', rfl⟩ := (full_components_labels h m hm f).1 hf
    obtain ⟨g, hg⟩ := tuple_exists h w
    exact ⟨fun j => pf (P.Q j).chi (f' j) (g j),
      fun j => (mem_full_face _ m).2 ⟨f' j, g j, hf' j, rfl⟩,
      (HXP1T62PAux.componentPoints h w g hg f').symm⟩
  · rintro ⟨s, hs, rfl⟩
    choose f g hγ he using fun j => (mem_full_face _ m).1 (hs j)
    have hf := (full_components_labels h m hm _).2 ⟨f, hγ, rfl⟩
    refine (mem_full_face _ m).2 ⟨_, pelt P g, hf, ?_⟩
    rw [HXP1T62PAux.componentPoints h _ g (pelt_act h g)]
    simp_rw [he]

private theorem full_root {m : ℕ} {S : Finset (FussVtx B)} (hS : S ∈ cpfL cs χ m)
    {v : FussVtx B} (hv : v ∈ S) : v.root ∈ F16.aPos cs := by
  obtain ⟨f, w, hf, rfl⟩ := (mem_full_face S m).1 hS
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hv
  exact ((label_iff _ m _).1 (((HXP1T51BAux.face_iff χ).1 hf).1 ha)).1

private theorem full_prescribed (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (σ : Finset (FussVtx B)) (hσ : σ ∈ cpfL cs χ m) :
    prescribes(cpfL cs χ m, Fintype.card B, σ) := by
  obtain ⟨P, h, _, hcard, _⟩ := HXRF.U22tAux.component_presentation cs χ
  let A (j : Fin P.r) := cpfL (P.Q j).cs (P.Q j).chi m
  let pack (s : ∀ j, Finset (FussVtx (P.Q j).B)) := joined(s, componentVertices(P))
  have inj (j : Fin P.r) : Function.Injective embedVertex(P.e j) := by
    rintro ⟨x, l, y⟩ ⟨x', l', y'⟩ e
    have hx := Finsupp.mapDomain_injective (h.e_inj j) (congrArg FussVtx.root e)
    have hl := congrArg FussVtx.colour e
    have hy := Finsupp.mapDomain_injective (h.e_inj j) (congrArg FussVtx.pt e)
    rw [FussVtx.mk.injEq]
    exact ⟨hx, hl, hy⟩
  have factor {j l : Fin P.r} {s} (hs : s ∈ A j) {v : FussVtx (P.Q j).B} (hv : v ∈ s)
      (y : FussVtx (P.Q l).B) (he : embedVertex(P.e j) v = embedVertex(P.e l) y) : j = l :=
    block_eq h (full_root hs hv) (congrArg FussVtx.root he)
  rw [← hcard]
  apply HXP1T62PAux.productIntervals (cpfL cs χ m) A (fun j => Fintype.card (P.Q j).B) pack
    (P1FCP.cpfL_isComplex cs χ m) (full_components_faces h m hm) _ _ _ σ hσ
  · intro s t hs ht
    constructor
    · intro hst j v hv
      have hx : embedVertex(P.e j) v ∈ pack s :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hv⟩
      obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp (hst hx)
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hl
      obtain rfl := factor (hs j) hv y he.symm
      exact inj j he ▸ hy
    · intro hst v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.image_subset_image (hst j) hj⟩
  · intro s hs
    dsimp only [pack]
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (inj j)
    · intro j _ l _ hjl
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hw
      exact hjl (factor (hs j) hx y he.symm)
  · intro j s hs
    exact full_irreducible (P.Q j).cs (P.Q j).irr (P.Q j).chi m hm s hs

private theorem full_level : P1LEV.LEVF := by
  intro B W _ _ M _ _ cs χ m hm k _ c hc
  exact level_of_prescribed (P1FCP.cpfL_isComplex cs χ m) (full_prescribed cs χ m hm) hc

end Full

end

end HXP1LEVAux

theorem P1LEV.unitProof_P1LEV : P1LEV.UNIT_P1LEV := by
  exact ⟨HXP1LEVAux.full_level, HXP1LEVAux.positive_level⟩
