/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rhoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
/-! # A complex representation of a finite group is determined by its character; permutation representations -/
open Module
namespace VI96

/-- the trace is additive on a pair of complementary stable subspaces -/
theorem trace_compl {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) {p q : Submodule ℂ V} (h : IsCompl p q)
    (hp : ∀ x ∈ p, T x ∈ p) (hq : ∀ x ∈ q, T x ∈ q) :
    LinearMap.trace ℂ V T = LinearMap.trace ℂ p (T.restrict hp) + LinearMap.trace ℂ q (T.restrict hq) := by
  rw [← LinearMap.trace_prodMap', ← LinearMap.trace_conj' _ (Submodule.prodEquivOfIsCompl p q h)]
  congr 1
  ext x
  obtain ⟨y, rfl⟩ := (Submodule.prodEquivOfIsCompl p q h).surjective x
  rw [LinearEquiv.conj_apply]
  simp [Submodule.coe_prodEquivOfIsCompl']

variable {G : Type} [Group G] [Finite G]

theorem equiv_of_char : ∀ (d : ℕ) (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W), finrank ℂ V = d → (∀ g, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ W (σ g)) →
    ∃ e : V ≃ₗ[ℂ] W, ∀ g v, e (ρ g v) = σ g (e v) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V W _ _ _ _ _ _ ρ σ hd hχ
  have hdim : finrank ℂ V = finrank ℂ W := by
    have h1 := hχ 1
    rw [show ρ 1 = 1 from map_one ρ, show σ 1 = 1 from map_one σ, LinearMap.trace_one, LinearMap.trace_one] at h1
    exact_mod_cast h1
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    have h1 : Subsingleton V := finrank_zero_iff.mp hd
    have h2 : Subsingleton W := finrank_zero_iff.mp (hdim ▸ hd)
    exact ⟨LinearEquiv.ofFinrankEq V W hdim, fun g v => Subsingleton.elim _ _⟩
  · have hV : Nontrivial V := finrank_pos_iff.mp (hd ▸ hpos)
    have := Fintype.ofFinite G
    have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
    have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
    have hχ' : ρ.character = σ.character := funext hχ
    obtain ⟨f, hf⟩ : ∃ f : Representation.IntertwiningMap ρ σ, f ≠ 0 := by
      by_contra hno
      push Not at hno
      have hs : Subsingleton (Representation.IntertwiningMap ρ σ) := ⟨fun a b => (hno a).trans (hno b).symm⟩
      have e1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
      have e2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
      rw [← hχ', e2, finrank_zero_of_subsingleton (M := Representation.IntertwiningMap ρ σ)] at e1
      have e3 : finrank ℂ (Representation.IntertwiningMap ρ ρ) = 0 := by exact_mod_cast e1
      have e4 : Nontrivial (Representation.IntertwiningMap ρ ρ) := by
        refine ⟨Representation.IntertwiningMap.id ρ, 0, fun h => ?_⟩
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        exact hv (by simpa using congrArg (fun a : Representation.IntertwiningMap ρ ρ => a v) h)
      exact (finrank_pos (R := ℂ) (M := Representation.IntertwiningMap ρ ρ)).ne' e3
    have hfe : ∀ g v, f (ρ g v) = σ g (f v) := fun g v => by
      exact LinearMap.congr_fun (f.isIntertwining' g) v
    let F : V →ₗ[ℂ] W := f.toLinearMap
    have hF : ∀ v, F v = f v := fun _ => rfl
    have hF0 : F ≠ 0 := by
      intro h; apply hf; ext v; exact LinearMap.congr_fun h v
    let k : Subrepresentation ρ := ⟨LinearMap.ker F, fun g v hv => by
      rw [LinearMap.mem_ker, hF] at hv ⊢; rw [hfe, hv, map_zero]⟩
    let r : Subrepresentation σ := ⟨LinearMap.range F, by
      rintro g _ ⟨v, rfl⟩; exact ⟨ρ g v, hfe g v⟩⟩
    obtain ⟨c, hc⟩ := exists_isCompl k
    obtain ⟨t, ht⟩ := exists_isCompl r
    have hc' : IsCompl k.toSubmodule c.toSubmodule :=
      ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hc.1)), codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp hc.2))⟩
    have ht' : IsCompl r.toSubmodule t.toSubmodule :=
      ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (disjoint_iff.mp ht.1)), codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp ht.2))⟩
    -- the complement of the kernel is the range
    let q0 : c.toSubmodule →ₗ[ℂ] r.toSubmodule := (F.domRestrict c.toSubmodule).codRestrict _ fun x => ⟨x.1, rfl⟩
    have hq : Function.Bijective q0 := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        have h1 : x.1 ∈ LinearMap.ker F := by rw [LinearMap.mem_ker]; exact congrArg Subtype.val hx
        exact Subtype.ext (by simpa using Submodule.disjoint_def.mp hc'.1 x.1 h1 x.2)
      · rintro ⟨_, v, rfl⟩
        have hv : v ∈ k.toSubmodule ⊔ c.toSubmodule := by rw [hc'.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
        refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
        change F b = F (a + b)
        rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
    let q : c.toSubmodule ≃ₗ[ℂ] r.toSubmodule := LinearEquiv.ofBijective q0 hq
    have hqe : ∀ g x, q (c.toRepresentation g x) = r.toRepresentation g (q x) := fun g x => Subtype.ext (hfe g x.1)
    have h1 : ∀ g, LinearMap.trace ℂ _ (k.toRepresentation g) = LinearMap.trace ℂ _ (t.toRepresentation g) := by
      intro g
      have e1 := trace_compl (ρ g) hc' (fun x hx => k.apply_mem_toSubmodule g hx) (fun x hx => c.apply_mem_toSubmodule g hx)
      have e2 := trace_compl (σ g) ht' (fun x hx => r.apply_mem_toSubmodule g hx) (fun x hx => t.apply_mem_toSubmodule g hx)
      have e3 : LinearMap.trace ℂ _ (c.toRepresentation g) = LinearMap.trace ℂ _ (r.toRepresentation g) := by
        rw [← LinearMap.trace_conj' (c.toRepresentation g) q]
        congr 1
        ext x
        obtain ⟨y, rfl⟩ := q.surjective x
        rw [LinearEquiv.conj_apply]
        simp [hqe]
      have e4 := hχ g
      rw [e1, e2] at e4
      change LinearMap.trace ℂ _ (k.toRepresentation g) + LinearMap.trace ℂ _ (c.toRepresentation g) =
        LinearMap.trace ℂ _ (r.toRepresentation g) + LinearMap.trace ℂ _ (t.toRepresentation g) at e4
      rw [e3, add_comm] at e4
      exact add_left_cancel e4
    have h2 : finrank ℂ k.toSubmodule < d := by
      rw [← hd]
      refine Submodule.finrank_lt fun h => hF0 (LinearMap.ker_eq_top.mp h)
    obtain ⟨e, he⟩ := ih _ h2 k.toSubmodule t.toSubmodule k.toRepresentation t.toRepresentation rfl h1
    let E1 := Submodule.prodEquivOfIsCompl _ _ hc'
    let E2 := Submodule.prodEquivOfIsCompl _ _ ht'.symm
    refine ⟨E1.symm.trans ((LinearEquiv.prodCongr e q).trans E2), fun g v => ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := E1.surjective v
    have h3 : ρ g (E1 (a, b)) = E1 (k.toRepresentation g a, c.toRepresentation g b) := by
      simp only [E1, Submodule.coe_prodEquivOfIsCompl', map_add]; rfl
    rw [h3]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply, he, hqe]
    simp only [E2, Submodule.coe_prodEquivOfIsCompl', map_add]; rfl

/-- the trace of a permutation of the coordinates -/
theorem trace_perm {Y : Type} [Finite Y] (e : Y → Y) : LinearMap.trace ℂ (Y → ℂ) (LinearMap.funLeft ℂ ℂ e) = (Set.ncard {y | e y = y} : ℂ) := by
  classical
  have := Fintype.ofFinite Y
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace]
  have : ∀ y, (LinearMap.toMatrix (Pi.basisFun ℂ Y) (Pi.basisFun ℂ Y) (LinearMap.funLeft ℂ ℂ e)).diag y = if e y = y then 1 else 0 := by
    intro y
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.funLeft_apply, Pi.single_apply]
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2; ext y; simp

/-- the trace of the linear map of a map of the basis -/
theorem trace_perm' {Y : Type} [Finite Y] (e : Y → Y) : LinearMap.trace ℂ (Y →₀ ℂ) (Finsupp.lmapDomain ℂ ℂ e) = (Set.ncard {y | e y = y} : ℂ) := by
  classical
  have := Fintype.ofFinite Y
  rw [LinearMap.trace_eq_matrix_trace ℂ (Finsupp.basisSingleOne (R := ℂ) (ι := Y)), Matrix.trace]
  have : ∀ y, (LinearMap.toMatrix (Finsupp.basisSingleOne (R := ℂ) (ι := Y)) (Finsupp.basisSingleOne (R := ℂ) (ι := Y)) (Finsupp.lmapDomain ℂ ℂ e)).diag y = if e y = y then 1 else 0 := by
    intro y
    simp [Matrix.diag, LinearMap.toMatrix_apply, Finsupp.single_apply]
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2; ext y; simp

end VI96
end

section
open MvPolynomial Module Matrix NCCount NCL C86
namespace VI96

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- the ideal `(Θ - x)` -/
noncomputable def J (θ : Fin n → MvPolynomial (Fin n) ℂ) : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range fun i => θ i - X i)

/-- `f ↦ (x ↦ f (ζ w⁻¹ x))`: `w` acts by linear substitution, and a polynomial of degree `d` gets the factor `ζ^d` -/
noncomputable def subst (ζ : ℂ) (w : W) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun i => C ζ * ∑ j, C (cM W w⁻¹ i j) * X j

/-- **the module clause**: `ℂ[V]/(Θ - x)` with the action of `W × ℤ/L` (`w` by substitution, the generator by `ζ^d` in degree `d`) is isomorphic to the
permutation module of the set `V^Θ` (`w` acts as on `V`, the generator multiplies by `ζ`); the trace of `(w, v)` is `(L + 1)^(dim ker (w - ζ^v))` -/
def ModEq (θ : Fin n → MvPolynomial (Fin n) ℂ) (L : ℕ) (ζ : ℂ) : Prop :=
  ∃ (ρ : Representation ℂ (W × Multiplicative (ZMod L)) (MvPolynomial (Fin n) ℂ ⧸ J θ)) (σ : Representation ℂ (W × Multiplicative (ZMod L)) (VT θ →₀ ℂ)),
    (∀ (w : W) (v : ℕ) (f : MvPolynomial (Fin n) ℂ), ρ (w, Multiplicative.ofAdd (v : ZMod L)) (Ideal.Quotient.mk (J θ) f) = Ideal.Quotient.mk (J θ) (subst W (ζ ^ v) w f)) ∧
    (∀ (w : W) (v : ℕ) (x : VT θ), ∃ y : VT θ, y.1 = ζ ^ v • (cM W w *ᵥ x.1) ∧ σ (w, Multiplicative.ofAdd (v : ZMod L)) (Finsupp.single x 1) = Finsupp.single y 1) ∧
    (∃ e : (MvPolynomial (Fin n) ℂ ⧸ J θ) ≃ₗ[ℂ] (VT θ →₀ ℂ), ∀ g x, e (ρ g x) = σ g (e x)) ∧
    ∀ (w : W) (v : ℕ), LinearMap.trace ℂ _ (ρ (w, Multiplicative.ofAdd (v : ZMod L))) =
      ((L : ℂ) + 1) ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w - ζ ^ v • (1 : Matrix (Fin n) (Fin n) ℂ))))

variable {W}

theorem cM_mat (w : W) : cM W w = (matH W w).map (algebraMap ℝ ℂ) := cM_eq w
theorem cM_one : cM W 1 = 1 := by rw [cM_mat, map_one]; exact Matrix.map_one _ (map_zero _) (map_one _)
theorem cM_mul (w u : W) : cM W (w * u) = cM W w * cM W u := by rw [cM_mat, cM_mat, cM_mat, map_mul, Matrix.map_mul]

theorem subst_eval (ζ : ℂ) (w : W) (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (subst W ζ w f) = eval (ζ • (cM W w⁻¹ *ᵥ x)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]; congr 1
    simp [subst, Matrix.mulVec, dotProduct]

open scoped ComplexOrder in
/-- the matrix of `w` is real, so conjugate eigenvalues have the same multiplicity -/
theorem ker_conj (w : W) (s : ℂ) : finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w - star s • (1 : Matrix (Fin n) (Fin n) ℂ)))) =
    finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w - s • (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
  have h1 : (cM W w - s • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = (cM W w - star s • (1 : Matrix (Fin n) (Fin n) ℂ))ᵀ := by
    rw [cM_mat]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, star_sub, smul_eq_mul, star_mul']
    congr 1
    · exact Complex.conj_ofReal _
    · congr 1; rw [Matrix.one_apply]; split_ifs <;> simp
  have h2 : (cM W w - star s • (1 : Matrix (Fin n) (Fin n) ℂ)).rank = (cM W w - s • (1 : Matrix (Fin n) (Fin n) ℂ)).rank := by
    rw [← Matrix.rank_transpose, ← h1, Matrix.rank_conjTranspose]
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (cM W w - s • (1 : Matrix (Fin n) (Fin n) ℂ)))
  have h4 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (cM W w - star s • (1 : Matrix (Fin n) (Fin n) ℂ)))
  have h5 : ∀ A : Matrix (Fin n) (Fin n) ℂ, finrank ℂ (LinearMap.range (Matrix.toLin' A)) = A.rank := fun _ => rfl
  rw [h5] at h3 h4
  omega

/-- the general form: `W` any finite group of isometries of `ℝ^n`, `ζ^L = 1`, `L ≥ 1`, and any system `θ` of degree `L + 1` with simple fixed points -/
theorem modEq [Finite W] {L : ℕ} (hL : 0 < L) {ζ : ℂ} (hζ : ζ ^ L = 1) {θ : Fin n → MvPolynomial (Fin n) ℂ} (h1 : ∀ i, (θ i).IsHomogeneous (L + 1))
    (h2 : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0) (h3 : ∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (cM W w *ᵥ x) (θ i) = ∑ j, cM W w i j * eval x (θ j))
    (h5 : ∀ x ∈ VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) : ModEq W θ L ζ := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  have hV : ∀ x, x ∈ VT θ ↔ ∀ i, eval x (θ i) = x i := fun x => by simp [VT, sub_eq_zero]
  have hsim : ∀ x : Fin n → ℂ, (∀ t, eval x (θ t) = x t) → ∀ x' : Fin n → ℂ, (∀ t, ∑ j, eval x (pderiv j (θ t)) * x' j = x' t) → x' = 0 := by
    intro x hx x' hx'
    refine Matrix.eq_zero_of_mulVec_eq_zero (h5 x ((hV x).mpr hx)) (funext fun t => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sub, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero]
    rw [hx', Finset.sum_eq_single t]
    · simp
    · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
    · simp
  have hcount := NCBez.bez_sub θ (L + 1) (by omega) h1 h2 hsim
  have hfin : (VT θ).Finite := by
    have h := hcount ⊤ fun _ _ => trivial
    have e : {x : Fin n → ℂ | x ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) ∧ ∀ t, eval x (θ t) = x t} = VT θ := by ext x; simp [hV]
    rw [e] at h
    exact Set.finite_of_ncard_ne_zero (by rw [h]; positivity)
  have : Finite (VT θ) := hfin
  -- the roots of unity
  let z : Multiplicative (ZMod L) → ℂ := fun a => ζ ^ (Multiplicative.toAdd a).val
  have hmod : ∀ k : ℕ, ζ ^ (k % L) = ζ ^ k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k L, pow_add, pow_mul, hζ, one_pow, mul_one]
  have hz1 : z 1 = 1 := by simp [z]
  have hzm : ∀ a b, z (a * b) = z a * z b := fun a b => by
    simp only [z, toAdd_mul]; rw [ZMod.val_add, hmod, pow_add]
  have hzv : ∀ v : ℕ, z (Multiplicative.ofAdd (v : ZMod L)) = ζ ^ v := fun v => by
    simp only [z, toAdd_ofAdd]; rw [ZMod.val_natCast, hmod]
  have hzL : ∀ a, z a ^ L = 1 := fun a => by simp only [z]; rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hz0 : ∀ a, z a ≠ 0 := fun a h => by have := hzL a; rw [h, zero_pow hL.ne'] at this; exact zero_ne_one this
  have hzc : ∀ a, (z a)⁻¹ = star (z a) := fun a => by
    have h := Complex.norm_eq_one_of_pow_eq_one (hzL a) hL.ne'
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp
  have hθs : ∀ (s : ℂ), s ^ L = 1 → ∀ (w : W) x i, eval (s • (cM W w *ᵥ x)) (θ i) = s * ∑ j, cM W w i j * eval x (θ j) := fun s hs w x i => by
    rw [NCL.Dat.hom_eval (h1 i), pow_succ, hs, one_mul, h3]
  -- the points
  let p : Multiplicative (ZMod L) → W → VT θ → VT θ := fun a w x => ⟨z a • (cM W w *ᵥ x.1), (hV _).mpr fun i => by
    rw [hθs _ (hzL a), Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [(hV _).mp x.2 j]⟩
  have hp : ∀ a b w u x, p a w (p b u x) = p (a * b) (w * u) x := fun a b w u x => Subtype.ext (by
    simp only [p]; rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, hzm, cM_mul])
  have hp1 : ∀ x, p 1 1 x = x := fun x => Subtype.ext (by simp only [p]; rw [hz1, cM_one, one_smul, Matrix.one_mulVec])
  let σ : Representation ℂ (W × Multiplicative (ZMod L)) (VT θ →₀ ℂ) :=
    { toFun := fun g => Finsupp.lmapDomain ℂ ℂ (p g.2 g.1)
      map_one' := by
        refine Finsupp.lhom_ext fun x a => ?_
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Prod.fst_one, Prod.snd_one, hp1]; rfl
      map_mul' := fun g h => by
        refine Finsupp.lhom_ext fun x a => ?_
        simp only [Module.End.mul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Prod.fst_mul, Prod.snd_mul, hp] }
  -- functions on the points
  let evA : MvPolynomial (Fin n) ℂ →ₐ[ℂ] (VT θ → ℂ) := AlgHom.pi fun y => aeval y.1
  have hev : ∀ f y, evA f y = eval y.1 f := fun f y => by simp [evA, coe_aeval_eq_eval]
  have hsurj : Function.Surjective evA := by
    intro F
    obtain ⟨f, hf⟩ := NCBez.interp' hfin.toFinset fun y => if h : y ∈ VT θ then F ⟨y, h⟩ else 0
    refine ⟨f, funext fun y => ?_⟩
    rw [hev, hf y.1 (hfin.mem_toFinset.mpr y.2), dite_eq_left y.2]
  have hker : J θ = RingHom.ker evA := by
    refine le_antisymm (Ideal.span_le.mpr ?_) fun f hf => ?_
    · rintro _ ⟨i, rfl⟩
      exact funext fun y => by rw [hev]; exact y.2 i
    · refine NCBez.rad_of_simple (fun i => θ i - X i) (fun x hx => h5 x hx) f fun x hx => ?_
      rw [← hev f ⟨x, hx⟩, RingHom.mem_ker.mp hf]; rfl
  let E : (MvPolynomial (Fin n) ℂ ⧸ J θ) ≃ₗ[ℂ] (VT θ → ℂ) := ((Ideal.quotientEquivAlgOfEq ℂ hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)).toLinearEquiv
  have hE : ∀ f y, E (Ideal.Quotient.mk (J θ) f) y = eval y.1 f := fun f y => hev f y
  let ρ : Representation ℂ (W × Multiplicative (ZMod L)) (MvPolynomial (Fin n) ℂ ⧸ J θ) :=
    { toFun := fun g => E.symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ (p g.2 g.1⁻¹) ∘ₗ E.toLinearMap
      map_one' := by
        refine LinearMap.ext fun x => E.injective (funext fun y => ?_)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.funLeft_apply, Prod.fst_one, Prod.snd_one, inv_one, hp1]; rfl
      map_mul' := fun g h => by
        refine LinearMap.ext fun x => E.injective (funext fun y => ?_)
        simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.funLeft_apply, Prod.fst_mul, Prod.snd_mul, hp,
          _root_.mul_inv_rev, mul_comm g.2 h.2] }
  have hρ : ∀ g x y, E (ρ g x) y = E x (p g.2 g.1⁻¹ y) := fun g x y => by
    change E (E.symm (LinearMap.funLeft ℂ ℂ (p g.2 g.1⁻¹) (E x))) y = _
    rw [LinearEquiv.apply_symm_apply, LinearMap.funLeft_apply]
  -- the two traces
  have hfix : ∀ (a : Multiplicative (ZMod L)) (w : W) (s : ℂ), s ^ L = 1 → ∀ q : VT θ → VT θ, (∀ x, q x = x ↔ cM W w *ᵥ x.1 = s • x.1) →
      Set.ncard {x : VT θ | q x = x} = (L + 1) ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w - s • (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
    intro a w s hs q hq
    have hm : ∀ x, x ∈ LinearMap.ker (Matrix.toLin' (cM W w - s • (1 : Matrix (Fin n) (Fin n) ℂ))) ↔ cM W w *ᵥ x = s • x := fun x => by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    rw [← hcount _ fun x hx => ?_, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    · congr 1; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, hm]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨(hq y).mp hy, (hV _).mp y.2⟩
      · rintro ⟨hx, hx'⟩; exact ⟨⟨x, (hV x).mpr hx'⟩, (hq _).mpr hx, rfl⟩
    · rw [hm] at hx ⊢
      funext i
      have e1 := h3 w x i
      rw [hx, NCL.Dat.hom_eval (h1 i), pow_succ, hs, one_mul] at e1
      exact e1.symm
  have hinv : ∀ (w : W) x y, cM W w⁻¹ *ᵥ x = y ↔ x = cM W w *ᵥ y := fun w x y => by
    constructor
    · rintro rfl; rw [Matrix.mulVec_mulVec, ← cM_mul, mul_inv_cancel, cM_one, Matrix.one_mulVec]
    · rintro rfl; rw [Matrix.mulVec_mulVec, ← cM_mul, inv_mul_cancel, cM_one, Matrix.one_mulVec]
  have tρ : ∀ g, LinearMap.trace ℂ _ (ρ g) = ((L : ℂ) + 1) ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W g.1 - z g.2 • (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
    intro g
    have e1 : ρ g = E.symm.conj (LinearMap.funLeft ℂ ℂ (p g.2 g.1⁻¹)) := rfl
    rw [e1, LinearMap.trace_conj', trace_perm, hfix g.2 g.1 (z g.2) (hzL _)]
    · push_cast; rfl
    · intro x
      rw [Subtype.ext_iff]
      change z g.2 • (cM W g.1⁻¹ *ᵥ x.1) = x.1 ↔ _
      rw [← Matrix.mulVec_smul, hinv]; exact eq_comm
  have tσ : ∀ g, LinearMap.trace ℂ _ (σ g) = ((L : ℂ) + 1) ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W g.1 - z g.2 • (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
    intro g
    have e1 : σ g = Finsupp.lmapDomain ℂ ℂ (p g.2 g.1) := rfl
    rw [e1, trace_perm', hfix g.2 g.1 (z g.2)⁻¹ (by rw [inv_pow, hzL, inv_one]), hzc, ker_conj]
    · push_cast; rfl
    · intro x
      rw [Subtype.ext_iff]
      change z g.2 • (cM W g.1 *ᵥ x.1) = x.1 ↔ _
      rw [eq_inv_smul_iff₀ (hz0 _)]
  have : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ J θ) := E.symm.finiteDimensional
  refine ⟨ρ, σ, fun w v f => E.injective (funext fun y => ?_), fun w v x => ⟨p (Multiplicative.ofAdd (v : ZMod L)) w x, ?_, ?_⟩, ?_, fun w v => ?_⟩
  · rw [hρ, hE, hE, subst_eval]
    change eval (z _ • (cM W w⁻¹ *ᵥ y.1)) f = _
    rw [hzv]
  · change z _ • (cM W w *ᵥ x.1) = _
    rw [hzv]
  · exact Finsupp.mapDomain_single
  · exact equiv_of_char _ _ _ ρ σ rfl fun g => by rw [tρ, tσ]
  · rw [tρ]
    change _ ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w - z (Multiplicative.ofAdd (v : ZMod L)) • (1 : Matrix (Fin n) (Fin n) ℂ)))) = _
    rw [hzv]

end VI96
end

section
open MvPolynomial Module Matrix NCCount NCL C86
namespace VI96
variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- `exp(2 π i / (k h))`, `k = m + 1`, `h` = the order of `c` -/
noncomputable def om (c : W) (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c))

/-- the clauses (1) and (2) of Theorem 9.3 of the earlier paper on twisted integral duality for one system `θ` -/
def Sys (c : W) (m : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ i, (θ i).IsHomogeneous ((m + 1) * orderOf c + 1)) ∧
  (∀ x, (∀ i, eval x (θ i) = 0) → x = 0) ∧
  Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range θ)) ∧
  (∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (cM W w *ᵥ x) (θ i) = ∑ j, cM W w i j * eval x (θ j)) ∧
  (VT θ).ncard = ((m + 1) * orderOf c + 1) ^ n ∧
  (∀ x ∈ VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0)

/-- clause (3) of Theorem 9.3 -/
def Bij (c : W) (m : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (RPark W c (m + 1)) ∧
    (∀ (w : W), ∀ x ∈ VT θ, cM W w *ᵥ x ∈ VT θ ∧ Φ (cM W w *ᵥ x) = Ract W w (Φ x)) ∧
    (∀ x ∈ VT θ, om W c m • x ∈ VT θ ∧ Φ (om W c m • x) = Rgen W c (Φ x))

/-- **the module clause for every system with (1) and (2)**: `W` any finite group of isometries, `c` any element -/
theorem unit_VI96MOD_all [Finite W] (c : W) (m : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) (h : Sys W c m θ) :
    ModEq W θ ((m + 1) * orderOf c) (om W c m) := by
  obtain ⟨h1, h2, -, h3, -, h5⟩ := h
  have hc : 0 < orderOf c := orderOf_pos c
  have h0 : (((m + 1 : ℕ) : ℂ) * orderOf c) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : m + 1 ≠ 0)) (by exact_mod_cast hc.ne')
  refine modEq (by positivity) ?_ h1 h2 h3 h5
  rw [om, ← Complex.exp_nat_mul]
  have e : (((m + 1) * orderOf c : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) = 2 * Real.pi * Complex.I := by
    rw [Nat.cast_mul, mul_div_cancel₀ _ h0]
  rw [e, Complex.exp_two_pi_mul_I]

/-- **the Intermediate Conjecture with its module clause**, for every finite irreducible real reflection group, every Coxeter element and every
`k = m + 1 ≥ 1` -/
theorem unit_VI96MOD : ∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ),
    IsFinIrrRefl W → IsCoxeterElt W c → ∃ θ : Fin n → MvPolynomial (Fin n) ℂ,
      Sys W c m θ ∧ Bij W c m θ ∧ ModEq W θ ((m + 1) * orderOf c) (om W c m) := by
  intro n W c m hW hc
  obtain ⟨θ, h1, h2, h2', h3, h4, h5, h6⟩ := intermediate hW hc m
  have := hW.fin
  exact ⟨θ, ⟨h1, h2, h2', h3, h4, h5⟩, h6, unit_VI96MOD_all W c m θ ⟨h1, h2, h2', h3, h4, h5⟩⟩

end VI96
end

section
namespace VI96
open MvPolynomial NCCount C86 Module
/-- the trace with `L` in place of `L + 1` is refuted at `w = 1`, `v = 0`, for every `n ≥ 1`. -/
theorem plant_VI96MOD {n : ℕ} (hn : 1 ≤ n) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (θ : Fin n → MvPolynomial (Fin n) ℂ) (L : ℕ) (ζ : ℂ)
    (h : ModEq W θ L ζ) :
    ¬ ∃ ρ : Representation ℂ (W × Multiplicative (ZMod L)) (MvPolynomial (Fin n) ℂ ⧸ J θ), ∀ (w : W) (v : ℕ), LinearMap.trace ℂ _ (ρ (w, Multiplicative.ofAdd (v : ZMod L))) =
      (L : ℂ) ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w - ζ ^ v • (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
  rintro ⟨ρ', h'⟩
  obtain ⟨ρ, σ, -, -, -, h4⟩ := h
  have h1 := h4 1 0
  have h2 := h' 1 0
  have e : ((1 : W), Multiplicative.ofAdd ((0 : ℕ) : ZMod L)) = 1 := by rw [Nat.cast_zero]; rfl
  have hk : finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W 1 - ζ ^ 0 • (1 : Matrix (Fin n) (Fin n) ℂ)))) = n := by
    rw [cM_one, pow_zero, one_smul, sub_self, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  rw [e, show ρ 1 = 1 from map_one ρ, hk] at h1
  rw [e, show ρ' 1 = 1 from map_one ρ', hk, h1] at h2
  have h3 : (L + 1) ^ n = L ^ n := by exact_mod_cast h2
  exact absurd h3 (Nat.pow_lt_pow_left (Nat.lt_succ_self L) (by omega)).ne'
end VI96
end
