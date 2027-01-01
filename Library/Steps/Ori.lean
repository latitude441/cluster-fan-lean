/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sign1gal
public import Library.Steps.Fancount
public import Library.Steps.Fanzeta
public import Library.Steps.Fanfix
public import Library.Steps.Rotcm
public import Library.Base079.Kit
public import Library.Base084.Plugs
public import Library.Tools077.Main
public import Library.Tools080.Main
public import Library.Tools191.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ORI

open Finset

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- multiplication by `i` on `V ⊗ ℂ = V × V` (real part, imaginary part) -/
noncomputable def J {B : Type} (u : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) := (-u.2, u.1)

/-- `D` is the map that is linear on each cone of the doubled cluster fan, the identity on the rays of colour 1 (`half = false`) and minus the identity on the
rays of colour 2 (`half = true`) -/
def IsD {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (D : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  ∀ c ∈ Xi cs χ ω k, ∀ l : XiVtx B → ℝ, (∀ a ∈ c, 0 ≤ l a) → D (∑ a ∈ c, l a • xiRay χ k a) = ∑ a ∈ c, (if a.half then -(l a) else l a) • xiRay χ k a

/-- a real basis `f_1, ..., f_e, i f_1, ..., i f_e` of a subspace; its order has the sign `(-1)^(e(e-1)/2)` against `f_1, i f_1, ..., f_e, i f_e`, the same for
all subspaces with the same `e` -/
def IsCBasis {B κ : Type} {F : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))} (b : Module.Basis (κ ⊕ κ) ℝ F) : Prop :=
  ∀ i, (b (Sum.inr i) : (B →₀ ℝ) × (B →₀ ℝ)) = J (b (Sum.inl i))

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

/-- the real-linear map `g = w z^n` of `V ⊗ ℂ = V × V` (real part, imaginary part), `z = e^(iπ/(h + 2))`, `h = χ.order`: -/
noncomputable def gL [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs w) (F16.CoxeterSystem.geometricRepresentation cs w) ∘ₗ
    ROTCM.rotL B ((n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)))

/-- `E = ker (g - 1)` for `g = w z^n` -/
noncomputable def Ep [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.ker (gL cs χ w n - 1)
/-- `E_- = ker (g + 1)` for `g = w z^n` -/
noncomputable def En [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.ker (gL cs χ w n + 1)

/-- the flat of a point `x` of `V ⊗ ℂ`: the vectors of `V` that each element of `W` that fixes `x` fixes -/
noncomputable def flat (cs : CoxeterSystem M W) (x : (B →₀ ℝ) × (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) :=
  ROTCM.fixSet cs {t | F16.CoxeterSystem.geometricRepresentation cs t x.1 = x.1 ∧ F16.CoxeterSystem.geometricRepresentation cs t x.2 = x.2}

theorem freeSub (F : Submodule ℝ (B →₀ ℝ)) : Module.Free ℝ F := Module.Free.of_divisionRing ℝ F

attribute [local instance] freeSub

/-- the multiset of the eigenvalues of `g = w z^n` on `M' ⊗ ℂ`, `M'` a subspace of `V` with `w M' ⊆ M'`: the numbers `z^n x`, `x` in the multiset of the complex
eigenvalues of `w` on `M'` -/
noncomputable def eig [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) (M' : Submodule ℝ (B →₀ ℝ))
    (h : ∀ y ∈ M', F16.CoxeterSystem.geometricRepresentation cs w y ∈ M') : Multiset ℂ :=
  ((LinearMap.charpoly (R := ℝ) (M := M') ((F16.CoxeterSystem.geometricRepresentation cs w).restrict h)).map Complex.ofRealHom).roots.map
    fun x => Complex.exp ((((n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I) * x
end Defs

def UNIT_ORI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      (∃! D, IsD cs χ ω k D) ∧
      ∀ D, IsD cs χ ω k D → ∀ (w : W) (n : ℤ), Odd n →
        (Module.finrank ℝ (Ep cs χ w n) = Module.finrank ℝ (En cs χ w n) →
          ∃ e : ℕ, Module.finrank ℝ (Ep cs χ w n) = 2 * e ∧ (∃ b : Module.Basis (Fin e ⊕ Fin e) ℝ (Ep cs χ w n), IsCBasis b) ∧
            ∃ b' : Module.Basis (Fin e ⊕ Fin e) ℝ (En cs χ w n), IsCBasis b') ∧
        ∀ (e : ℕ) (b : Module.Basis (Fin e ⊕ Fin e) ℝ (Ep cs χ w n)) (b' : Module.Basis (Fin e ⊕ Fin e) ℝ (En cs χ w n)), IsCBasis b → IsCBasis b' →
          -- there is a maximal cone of the fan on `E`
          (∃ c ∈ Xi cs χ ω k, Submodule.span ℝ (coneOf (xiRay χ k) c ∩ (Ep cs χ w n : Set ((B →₀ ℝ) × (B →₀ ℝ)))) = Ep cs χ w n) ∧
          -- ORI-ALL
          (∀ c ∈ Xi cs χ ω k, Submodule.span ℝ (coneOf (xiRay χ k) c ∩ (Ep cs χ w n : Set ((B →₀ ℝ) × (B →₀ ℝ)))) = Ep cs χ w n →
            ∃ T : Ep cs χ w n →ₗ[ℝ] En cs χ w n,
              (∀ T' : Ep cs χ w n →ₗ[ℝ] En cs χ w n, (∀ u : Ep cs χ w n, (u : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) c → (T' u : (B →₀ ℝ) × (B →₀ ℝ)) = D u) ↔ T' = T) ∧
              SignType.sign (LinearMap.toMatrix b b' T).det = (-1) ^ e) ∧

          ∀ c ∈ Xi cs χ ω k, ∀ l : XiVtx B → ℝ, (∀ a ∈ c, 0 < l a) → (∑ a ∈ c, l a • xiRay χ k a) ∈ Ep cs χ w n →
            Submodule.span ℝ (coneOf (xiRay χ k) c ∩ (Ep cs χ w n : Set ((B →₀ ℝ) × (B →₀ ℝ)))) = Ep cs χ w n →
            let M' := flat cs (∑ a ∈ c, l a • xiRay χ k a)
            ((∀ a ∈ c, xiRay χ k a ∈ M'.prod M') ∧ (c.filter fun a => a.half = false).card = Module.finrank ℝ M' ∧
              (c.filter fun a => a.half = true).card = Module.finrank ℝ M') ∧
            (Ep cs χ w n ≤ M'.prod M' ∧ En cs χ w n ≤ M'.prod M') ∧
            ∃ h : ∀ y ∈ M', F16.CoxeterSystem.geometricRepresentation cs w y ∈ M',
              (eig cs χ w n M' h).map (fun x => -(starRingEnd ℂ x)) = eig cs χ w n M' h

end ORI

section PartA

/-! Part A: linear algebra for (ORI). No Coxeter group here. -/

open Matrix Finset

namespace ORIA

theorem exists_common_eigen {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U] (S P : Module.End ℂ U)
    (h : ∀ v, S (P v) = P (S v)) : ∃ v : U, v ≠ 0 ∧ ∃ a p : ℂ, S v = a • v ∧ P v = p • v := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue S
  let K := Module.End.eigenspace S a
  have hK : ∀ v ∈ K, P v ∈ K := fun v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [h, hv, map_smul]
  have : Nontrivial K := (Submodule.nontrivial_iff_ne_bot).2 ha
  obtain ⟨p, hp⟩ := Module.End.exists_eigenvalue (P.restrict hK)
  obtain ⟨v, hv⟩ := hp.exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  refine ⟨v, fun h0 => hv.2 (Subtype.ext h0), a, p, Module.End.mem_eigenspace_iff.1 v.2, ?_⟩
  have := congrArg Subtype.val h1
  simpa using this

theorem antilin_det : ∀ (n : ℕ) {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U], Module.finrank ℂ U = n →
    ∀ (P : Module.End ℂ U) (A : U →ₛₗ[starRingEnd ℂ] U) (S : Module.End ℂ U) (N : ℕ), 0 < N → P ^ N = 1 → LinearMap.det (P - 1) ≠ 0 → LinearMap.det S ≠ 0 →
      (∀ v, A (P v) = P (A v)) → (∀ v, S v = A (A v)) → ∃ r : ℝ, 0 ≤ r ∧ LinearMap.det (S - P) = (r : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U _ _ _ hn P A S N hN hPN hP1 hS0 hAP hS
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · refine ⟨1, zero_le_one, ?_⟩
    rw [LinearMap.det_eq_one_of_finrank_eq_zero (by omega)]; simp
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv0, a, p, hSv, hPv⟩ := exists_common_eigen S P (fun v => by rw [hS, hS, hAP, hAP])
  have hSA : S (A v) = (starRingEnd ℂ a) • A v := by rw [hS, ← hS v, hSv, LinearMap.map_smulₛₗ]
  have hPA : P (A v) = (starRingEnd ℂ p) • A v := by rw [← hAP, hPv, LinearMap.map_smulₛₗ]
  -- one stable subspace with a nonnegative determinant is enough
  have key : ∀ K : Submodule ℂ U, v ∈ K → (hKA : ∀ u ∈ K, A u ∈ K) → (hKP : ∀ u ∈ K, P u ∈ K) → (hKS : K ≤ K.comap (S - P)) →
      (∃ r : ℝ, 0 ≤ r ∧ LinearMap.det ((S - P).restrict hKS) = (r : ℂ)) → ∃ r : ℝ, 0 ≤ r ∧ LinearMap.det (S - P) = (r : ℂ) := by
    rintro K hvK hKA hKP hKS ⟨r, hr, hrd⟩
    have hKSS : ∀ u ∈ K, S u ∈ K := fun u hu => by rw [hS]; exact hKA _ (hKA _ hu)
    have hlt : Module.finrank ℂ (U ⧸ K) < n := by
      have h1 := Submodule.finrank_quotient_add_finrank K
      have h2 : 0 < Module.finrank ℂ K := by
        have : Nontrivial K := ⟨⟨⟨v, hvK⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      omega
    have hP1K : K ≤ K.comap (P - 1) := fun u hu => by
      change P u - u ∈ K; exact K.sub_mem (hKP u hu) hu
    have hdP := LinearMap.det_eq_det_mul_det K (P - 1) hP1K
    have hdS := LinearMap.det_eq_det_mul_det K S hKSS
    have hmap : K.mapQ K (P - 1) hP1K = K.mapQ K P hKP - 1 := by
      ext u; rfl
    have hmapS : K.mapQ K (S - P) hKS = K.mapQ K S hKSS - K.mapQ K P hKP := by
      ext u; rfl
    obtain ⟨r', hr', hrd'⟩ := ih _ hlt (U := U ⧸ K) rfl (K.mapQ K P hKP) (K.mapQ K A hKA) (K.mapQ K S hKSS) N hN
      (by
        have h1 : ∀ m : ℕ, ∀ u : U, ((K.mapQ K P hKP) ^ m) (K.mkQ u) = K.mkQ ((P ^ m) u) := by
          intro m
          induction m with
          | zero => intro u; rfl
          | succ m ihm => intro u; rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply]; rfl
        ext u
        have := h1 N u
        rw [hPN] at this
        exact this)
      (by rw [← hmap]; intro h; rw [h, mul_zero] at hdP; exact hP1 hdP)
      (by intro h; rw [h, mul_zero] at hdS; exact hS0 hdS)
      (by
        intro u; obtain ⟨u, rfl⟩ := K.mkQ_surjective u
        change K.mkQ (A (P u)) = K.mkQ (P (A u)); rw [hAP])
      (by
        intro u; obtain ⟨u, rfl⟩ := K.mkQ_surjective u
        change K.mkQ (S u) = K.mkQ (A (A u)); rw [hS])
    refine ⟨r * r', mul_nonneg hr hr', ?_⟩
    rw [LinearMap.det_eq_det_mul_det K (S - P) hKS, hrd, hmapS, hrd', Complex.ofReal_mul]
  -- p is a root of unity
  have hpN : p ^ N = 1 := by
    have h1 : ∀ m : ℕ, (P ^ m) v = p ^ m • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ', Module.End.mul_apply, ihm, map_smul, hPv, smul_smul, pow_succ]
    have := h1 N
    rw [hPN, Module.End.one_apply] at this
    have h2 : (p ^ N - 1) • v = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
  have hp1 : p ≠ 1 := by
    rintro rfl
    apply hP1
    by_contra hne
    have hinj : Function.Injective ⇑(P - 1 : Module.End ℂ U) := by
      have := (LinearMap.equivOfDetNeZero _ hne).injective
      exact this
    exact hv0 (hinj (by rw [map_zero, LinearMap.sub_apply, hPv, one_smul, Module.End.one_apply, sub_self]))
  by_cases hli : LinearIndependent ℂ ![v, A v]
  · let K := Submodule.span ℂ (Set.range ![v, A v])
    have hvK : v ∈ K := Submodule.subset_span ⟨0, rfl⟩
    have hAvK : A v ∈ K := Submodule.subset_span ⟨1, rfl⟩
    have hK : ∀ u, u ∈ K ↔ ∃ x y : ℂ, x • v + y • A v = u := fun u => by
      simp only [K, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.union_singleton]
      rw [Set.pair_comm, Submodule.mem_span_pair]
    have hKA : ∀ u ∈ K, A u ∈ K := fun u hu => by
      obtain ⟨x, y, rfl⟩ := (hK u).1 hu
      rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, ← hS, hSv]
      exact K.add_mem (K.smul_mem _ hAvK) (K.smul_mem _ (K.smul_mem _ hvK))
    have hKP : ∀ u ∈ K, P u ∈ K := fun u hu => by
      obtain ⟨x, y, rfl⟩ := (hK u).1 hu
      rw [map_add, map_smul, map_smul, hPv, hPA]
      exact K.add_mem (K.smul_mem _ (K.smul_mem _ hvK)) (K.smul_mem _ (K.smul_mem _ hAvK))
    have hKS : K ≤ K.comap (S - P) := fun u hu => by
      change S u - P u ∈ K
      rw [hS]; exact K.sub_mem (hKA _ (hKA _ hu)) (hKP _ hu)
    refine key K hvK hKA hKP hKS ⟨Complex.normSq (a - p), Complex.normSq_nonneg _, ?_⟩
    let b : Module.Basis (Fin 2) ℂ K := Module.Basis.span hli
    have hb0 : (b 0 : U) = v := congrArg Subtype.val (Module.Basis.span_apply hli 0)
    have hb1 : (b 1 : U) = A v := congrArg Subtype.val (Module.Basis.span_apply hli 1)
    have e0 : (S - P).restrict hKS (b 0) = (a - p) • b 0 := by
      apply Subtype.ext
      rw [LinearMap.restrict_coe_apply, Submodule.coe_smul, hb0, LinearMap.sub_apply, hSv, hPv, sub_smul]
    have e1 : (S - P).restrict hKS (b 1) = (starRingEnd ℂ (a - p)) • b 1 := by
      apply Subtype.ext
      rw [LinearMap.restrict_coe_apply, Submodule.coe_smul, hb1, LinearMap.sub_apply, hSA, hPA, map_sub, sub_smul]
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, e0, e1, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
    simp only [Finsupp.single_apply]
    norm_num
    rw [← map_sub, Complex.mul_conj]
  · -- A v is a multiple of v
    rw [LinearIndependent.pair_iff' hv0] at hli
    push Not at hli
    obtain ⟨c, hc⟩ := hli
    have ha : a = (Complex.normSq c : ℂ) := by
      have h1 : S v = (Complex.normSq c : ℂ) • v := by
        rw [hS, ← hc, LinearMap.map_smulₛₗ, ← hc, smul_smul, mul_comm, Complex.mul_conj]
      rw [hSv] at h1
      have h2 : (a - (Complex.normSq c : ℂ)) • v = 0 := by rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
    have hSv0 : S v ≠ 0 := fun h => hv0 ((LinearMap.equivOfDetNeZero _ hS0).injective (h.trans (map_zero _).symm))
    have hA0 : A v ≠ 0 := fun h => hSv0 (by rw [hS, h, map_zero])
    have hp : p = -1 := by
      have h1 : (starRingEnd ℂ p - p) • A v = 0 := by
        rw [sub_smul, ← hPA, ← hc, map_smul, hPv, smul_comm, sub_self]
      have h2 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hA0)
      obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 h2
      subst hx
      have h3 : x ^ N = 1 := by exact_mod_cast hpN
      have h4 : |x| = 1 := by
        have : |x| ^ N = 1 := by rw [← abs_pow, h3, abs_one]
        exact (pow_eq_one_iff_of_nonneg (abs_nonneg x) (by omega)).1 this
      rcases (abs_eq zero_le_one).1 h4 with h5 | h5
      · exact absurd (by rw [h5]; simp) hp1
      · rw [h5]; simp
    subst hp
    let K := Submodule.span ℂ {v}
    have hvK : v ∈ K := Submodule.mem_span_singleton_self v
    have hKA : ∀ u ∈ K, A u ∈ K := fun u hu => by
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [LinearMap.map_smulₛₗ, ← hc]; exact K.smul_mem _ (K.smul_mem _ hvK)
    have hKP : ∀ u ∈ K, P u ∈ K := fun u hu => by
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [map_smul, hPv]; exact K.smul_mem _ (K.smul_mem _ hvK)
    have hKS : K ≤ K.comap (S - P) := fun u hu => by
      change S u - P u ∈ K
      rw [hS]; exact K.sub_mem (hKA _ (hKA _ hu)) (hKP _ hu)
    refine key K hvK hKA hKP hKS ⟨Complex.normSq c + 1, by have := Complex.normSq_nonneg c; linarith, ?_⟩
    have e : (S - P).restrict (show ∀ x ∈ K, (S - P) x ∈ K from hKS) = (Complex.normSq c + 1 : ℂ) • LinearMap.id := by
      ext ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [LinearMap.restrict_coe_apply]
      change (S - P) (x • v) = (Complex.normSq c + 1 : ℂ) • (x • v)
      rw [map_smul, LinearMap.sub_apply, hSv, hPv, ha]; module
    rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_span_singleton hv0]; push_cast; ring

end ORIA

end PartA

section PartB

open Matrix Finset Polynomial

namespace ORIB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the matrix `v ^ E ∘ G` -/
noncomputable def pw (G : Matrix ι ι ℂ) (E : ι → ι → ℕ) (v : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => v ^ E i j * G i j

theorem pw_apply (G : Matrix ι ι ℂ) (E : ι → ι → ℕ) (v : ℂ) (i j : ι) : pw G E v i j = v ^ E i j * G i j := rfl

theorem prod_pw (G : Matrix ι ι ℂ) (E : ι → ι → ℕ) (v : ℂ) (s : Equiv.Perm ι) :
    ∏ i, pw G E v (s i) i = v ^ (∑ i, E (s i) i) * ∏ i, G (s i) i := by
  simp only [pw_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- a polynomial with no root but 0 is a monomial -/
theorem monomial_of_roots {p : ℂ[X]} (h : ∀ v : ℂ, v ≠ 0 → p.eval v ≠ 0) : ∃ (c : ℂ) (d : ℕ), p = C c * X ^ d := by
  have hp0 : p ≠ 0 := by rintro rfl; exact h 1 one_ne_zero (by simp)
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  have hdeg : q.degree = 0 := by
    by_contra hd
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hd
    by_cases hx0 : x = 0
    · subst hx0; exact hnd (Polynomial.dvd_iff_isRoot.2 hx)
    · refine h x hx0 ?_
      rw [hq, eval_mul, hx.eq_zero, mul_zero]
  rw [Polynomial.eq_C_of_degree_eq_zero hdeg] at hq
  exact ⟨q.coeff 0, p.rootMultiplicity 0, by rw [mul_comm]; simpa using hq⟩

theorem det_pw (G : Matrix ι ι ℂ) (E : ι → ι → ℕ) (h : ∀ v : ℂ, v ≠ 0 → (pw G E v).det ≠ 0) (z : ℂ) :
    ∃ d : ℕ, (pw G E z).det = G.det * z ^ d ∧
      ∑ i, ∑ j, (pw G E z).adjugate i j * ((E j i : ℂ) * pw G E z j i) = d * (pw G E z).det := by
  let N : Equiv.Perm ι → ℕ := fun s => ∑ i, E (s i) i
  let w : Equiv.Perm ι → ℂ := fun s => ((Equiv.Perm.sign s : ℤ) : ℂ) * ∏ i, G (s i) i
  let p : ℂ[X] := ∑ s : Equiv.Perm ι, C (w s) * X ^ N s
  have hp : ∀ v, p.eval v = (pw G E v).det := by
    intro v
    rw [Matrix.det_apply']
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, prod_pw]
    exact Finset.sum_congr rfl fun s _ => by simp only [w, N]; ring
  obtain ⟨c, d, hcd⟩ := monomial_of_roots (p := p) (fun v hv => by rw [hp]; exact h v hv)
  have hG : pw G E 1 = G := by ext i j; simp [pw_apply]
  have hc : c = G.det := by
    have := hp 1
    rw [hcd, hG] at this; simpa using this
  have hdet : ∀ v, (pw G E v).det = G.det * v ^ d := fun v => by rw [← hp, hcd, hc]; simp
  refine ⟨d, hdet z, ?_⟩
  have hmon : ∀ (a : ℂ) (n : ℕ), z * (derivative (C a * X ^ n)).eval z = n * (a * z ^ n) := by
    intro a n
    rcases n with _ | n
    · simp
    · simp only [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
      push_cast; ring
  have e1 : z * (derivative p).eval z = d * (pw G E z).det := by rw [hcd, hmon, hdet, hc]
  have e2 : z * (derivative p).eval z = ∑ s : Equiv.Perm ι, (N s : ℂ) * (w s * z ^ N s) := by
    simp only [p, derivative_sum, eval_finsetSum, Finset.mul_sum, hmon]
  rw [← e1, e2]
  have e3 : ∀ i, ∑ j, (pw G E z).adjugate i j * ((E j i : ℂ) * pw G E z j i) =
      ∑ s : Equiv.Perm ι, (E (s i) i : ℂ) * (w s * z ^ N s) := by
    intro i
    have h1 := congrFun (Matrix.cramer_eq_adjugate_mulVec (pw G E z) (fun j => (E j i : ℂ) * pw G E z j i)) i
    rw [Matrix.cramer_apply] at h1
    change _ = ∑ j, (pw G E z).adjugate i j * ((E j i : ℂ) * pw G E z j i) at h1
    rw [← h1, Matrix.det_apply']
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : ∏ k, (pw G E z).updateCol i (fun j => (E j i : ℂ) * pw G E z j i) (s k) k = (E (s i) i : ℂ) * ∏ k, pw G E z (s k) k := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun k => pw G E z (s k) k) (Finset.mem_univ i), ← mul_assoc]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun k hk => ?_
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]
    rw [h2, prod_pw]; simp only [w, N]; ring
  rw [Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul]; simp only [N]; push_cast; rfl

/-- `ζ = exp (i π / L)` -/
noncomputable def zt (L : ℕ) : ℂ := Complex.exp (((Real.pi / L : ℝ) : ℂ) * Complex.I)

theorem zt_pow (L n : ℕ) : zt L ^ n = Complex.exp (((n * (Real.pi / L) : ℝ) : ℂ) * Complex.I) := by
  rw [zt, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- the matrix of the permutation `s` -/
def pm (s : Equiv.Perm ι) : Matrix ι ι ℂ := Matrix.of fun i j => if i = s j then 1 else 0

theorem posdet (s : Equiv.Perm ι) {L : ℕ} (hL : 0 < L) (G : Matrix ι ι ℝ) (E : ι → ι → ℕ)
    (hC : pw (G.map (fun x => (x : ℂ))) E (zt L) * pw (G.map (fun x => (x : ℂ))) E (zt L) = pm s)
    (hE : ∀ i j, G j i ≠ 0 → G (s i) j ≠ 0 → E j i + E (s i) j = L)
    (h1 : ∀ v : ℂ, v ≠ 0 → (pw (G.map (fun x => (x : ℂ))) E v).det ≠ 0)
    (h2 : 0 < (Matrix.of fun i j => Real.sin (E i j * (Real.pi / L)) * G i j).det * G.det) :
    ∃ r : ℝ, 0 < r ∧ ((pw (G.map (fun x => (x : ℂ))) E (zt L)).map (starRingEnd ℂ) * pw (G.map (fun x => (x : ℂ))) E (zt L) - pm s).det = (r : ℂ) := by
  set Gc : Matrix ι ι ℂ := G.map (fun x => (x : ℂ)) with hGc
  set K : Matrix ι ι ℂ := pw Gc E (zt L) with hK
  have hz : zt L ≠ 0 := Complex.exp_ne_zero _
  have hKdet : K.det ≠ 0 := h1 _ hz
  obtain ⟨d, hd1, hd2⟩ := det_pw Gc E h1 (zt L)
  rw [← hK] at hd1 hd2
  -- the inverse of K
  have hinv : (Matrix.of fun i j => K (s i) j) * K = 1 := by
    ext i j
    have := congrFun (congrFun hC (s i)) j
    rw [Matrix.mul_apply] at this ⊢
    simp only [Matrix.of_apply]
    rw [this, pm, Matrix.of_apply, Matrix.one_apply]
    simp only [s.injective.eq_iff]
  have hadj : K.adjugate = K.det • Matrix.of fun i j => K (s i) j := by
    have h3 := mul_eq_one_comm.1 hinv
    calc K.adjugate = K.adjugate * (K * Matrix.of fun i j => K (s i) j) := by rw [h3, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  have hcomm : ∀ i j, K (s i) (s j) = K i j := by
    intro i j
    have h3 : pm s * K = K * pm s := by rw [← hC, mul_assoc]
    have h4 := congrFun (congrFun h3 (s i)) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at h4
    simp only [pm, Matrix.of_apply, s.injective.eq_iff, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h4
    exact h4.symm
  let q : ι → ι → ℂ := fun i j => K (s i) j * K j i
  have hd3 : (d : ℂ) = ∑ i, ∑ j, (E j i : ℂ) * q i j := by
    have : K.det * d = K.det * ∑ i, ∑ j, (E j i : ℂ) * q i j := by
      rw [mul_comm, ← hd2, hadj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, q]; ring
    exact mul_left_cancel₀ hKdet this
  have hd4 : (d : ℂ) = ∑ i, ∑ j, (E (s i) j : ℂ) * q i j := by
    rw [hd3, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (E (s i) j : ℂ) * q i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp s]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [q]; rw [hcomm]; ring
  have hsumq : ∑ i, ∑ j, q i j = Fintype.card ι := by
    have : ∀ i, ∑ j, q i j = 1 := fun i => by
      have := congrFun (congrFun hC (s i)) i
      rw [Matrix.mul_apply] at this
      rw [this]; simp [pm]
    rw [Finset.sum_congr rfl fun i _ => this i]; simp
  have hEq : ∀ i j, ((E j i : ℂ) + (E (s i) j : ℂ)) * q i j = L * q i j := by
    intro i j
    by_cases h3 : G j i = 0
    · simp only [q]; rw [show K j i = 0 by simp [hK, pw_apply, hGc, h3]]; ring
    by_cases h4 : G (s i) j = 0
    · simp only [q]; rw [show K (s i) j = 0 by simp [hK, pw_apply, hGc, h4]]; ring
    rw [← hE i j h3 h4]; push_cast; ring
  have h2d : 2 * d = L * Fintype.card ι := by
    have : ((2 * d : ℕ) : ℂ) = ((L * Fintype.card ι : ℕ) : ℂ) := by
      push_cast
      rw [two_mul]; nth_rw 1 [hd3]; rw [hd4, ← hsumq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, hEq]
    exact_mod_cast this
  have hzd : zt L ^ d = Complex.I ^ Fintype.card ι := by
    have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have h5 : (d : ℝ) * (Real.pi / L) = Fintype.card ι * (Real.pi / 2) := by
      have h6 : (2 : ℝ) * d = L * Fintype.card ι := by exact_mod_cast h2d
      field_simp; linarith
    rw [zt_pow, h5]
    have h6 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    calc Complex.exp (((Fintype.card ι * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) ^ Fintype.card ι := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      _ = _ := by rw [h6]
  -- the imaginary part
  set Y : Matrix ι ι ℝ := Matrix.of fun i j => Real.sin (E i j * (Real.pi / L)) * G i j with hY
  have hconj : K.map (starRingEnd ℂ) - K = (-2 * Complex.I) • Y.map (fun x => (x : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, hK, pw_apply, hGc, hY, Matrix.of_apply, map_mul, Complex.conj_ofReal, smul_eq_mul, zt_pow]
    rw [← sub_mul]
    have h7 : ∀ x : ℝ, (starRingEnd ℂ) (Complex.exp ((x : ℂ) * Complex.I)) - Complex.exp ((x : ℂ) * Complex.I) = -2 * Complex.I * (Real.sin x : ℂ) := by
      intro x
      apply Complex.ext
      · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      · simp only [Complex.sub_im, Complex.conj_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [h7]; push_cast; ring
  refine ⟨2 ^ Fintype.card ι * (Y.det * G.det), by positivity, ?_⟩
  have hYd : (Y.map (fun x => (x : ℂ))).det = (Y.det : ℂ) := ((Complex.ofRealHom).map_det Y).symm
  have hGd : Gc.det = (G.det : ℂ) := ((Complex.ofRealHom).map_det G).symm
  rw [← hC, ← sub_mul, hconj, Matrix.det_mul, Matrix.det_smul, hYd, hd1, hGd, hzd]
  have h8 : (-2 * Complex.I) ^ Fintype.card ι * Complex.I ^ Fintype.card ι = 2 ^ Fintype.card ι := by
    rw [← mul_pow]; congr 1; linear_combination (-2 : ℂ) * Complex.I_mul_I
  push_cast
  linear_combination ((Y.det : ℂ) * (G.det : ℂ)) * h8

end ORIB

end PartB

section PartC

open Matrix Finset

namespace ORIC

open ORIB

/-! ## 1. Block determinants -/

section Blocks
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem det_swap : (fromBlocks (0 : Matrix κ κ ℂ) 1 1 (0 : Matrix κ κ ℂ)).det = (-1) ^ Fintype.card κ := by
  have h : fromBlocks (0 : Matrix κ κ ℂ) 1 1 (0 : Matrix κ κ ℂ) * fromBlocks 1 0 1 1 = fromBlocks 1 1 1 0 := by
    rw [fromBlocks_multiply]; simp
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_one₁₁] at h2
  simp only [Matrix.det_one, mul_one, zero_sub] at h2
  rw [h2, Matrix.det_neg, Matrix.det_one, mul_one]

theorem det_zero₁₁ (B C D : Matrix κ κ ℂ) : (fromBlocks 0 B C D).det = (-1) ^ Fintype.card κ * (B.det * C.det) := by
  have h : fromBlocks 0 B C D = fromBlocks 0 1 1 0 * fromBlocks C D 0 B := by
    rw [fromBlocks_multiply]; simp
  rw [h, Matrix.det_mul, det_swap, det_fromBlocks_zero₂₁]; ring

/-- `Δ = diag (1, -1)` -/
def Dl (κ : Type*) [Fintype κ] [DecidableEq κ] : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 1 0 0 (-1)

/-- complex matrix from a real and an imaginary part -/
def cx {m n : Type*} (R I : Matrix m n ℝ) : Matrix m n ℂ := Matrix.of fun i j => (R i j : ℂ) + (I i j : ℂ) * Complex.I

/-- the real square matrix of the rows `inl` / `inr` of a complex matrix with `2e` columns -/
def rowsRI (R I : Matrix κ (κ ⊕ κ) ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := Matrix.of (Sum.elim R I)

theorem det_rows (R I : Matrix κ (κ ⊕ κ) ℝ) :
    (Matrix.of (Sum.elim (cx R I) ((cx R I).map (starRingEnd ℂ))) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ).det = (-2 * Complex.I) ^ Fintype.card κ * ((rowsRI R I).det : ℂ) := by
  have h : (Matrix.of (Sum.elim (cx R I) ((cx R I).map (starRingEnd ℂ))) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) =
      fromBlocks 1 (Complex.I • (1 : Matrix κ κ ℂ)) 1 (-(Complex.I • (1 : Matrix κ κ ℂ))) * (rowsRI R I).map (fun x => (x : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with i | i
    · change (R i j : ℂ) + (I i j : ℂ) * Complex.I = ∑ k, (1 : Matrix κ κ ℂ) i k * (R k j : ℂ) + ∑ k, (Complex.I • (1 : Matrix κ κ ℂ)) i k * (I k j : ℂ)
      simp [Matrix.one_apply, mul_comm]
    · change (starRingEnd ℂ) ((R i j : ℂ) + (I i j : ℂ) * Complex.I) = ∑ k, (1 : Matrix κ κ ℂ) i k * (R k j : ℂ) + ∑ k, (-(Complex.I • (1 : Matrix κ κ ℂ))) i k * (I k j : ℂ)
      simp [Matrix.one_apply, mul_comm]
  have hc : ((rowsRI R I).map (fun x => (x : ℂ))).det = ((rowsRI R I).det : ℂ) := ((Complex.ofRealHom).map_det _).symm
  rw [h, Matrix.det_mul, det_fromBlocks_one₁₁, hc]
  congr 1
  rw [one_mul, show -(Complex.I • (1 : Matrix κ κ ℂ)) - Complex.I • (1 : Matrix κ κ ℂ) = (-2 * Complex.I) • 1 by module, Matrix.det_smul, Matrix.det_one, mul_one]

/-- the orientation sign from `det (C~ C - 1) > 0` -/
theorem orient (R I : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) (C0 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) (hM : (cx R I).det ≠ 0) (hrel : cx R I * C0 = Dl κ * cx R I)
    (hpos : ∃ r : ℝ, 0 < r ∧ (C0.map (starRingEnd ℂ) * C0 - 1).det = (r : ℂ)) :
    0 < (-1) ^ Fintype.card κ * ((rowsRI (fun i => R (Sum.inl i)) (fun i => I (Sum.inl i))).det * (rowsRI (fun i => R (Sum.inr i)) (fun i => I (Sum.inr i))).det) := by
  set M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := cx R I with hMdef
  set Mb : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := M.map (starRingEnd ℂ) with hMb
  set Cb : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := C0.map (starRingEnd ℂ) with hCb
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have hDD : Dl κ * Dl κ = 1 := by unfold Dl; rw [fromBlocks_multiply]; simp [fromBlocks_one]
  have hDdet : (Dl κ).det = (-1) ^ Fintype.card κ := by
    unfold Dl; rw [det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one, mul_one]
  have hDb : (Dl κ).map (starRingEnd ℂ) = Dl κ := by
    unfold Dl; rw [fromBlocks_map]; congr 1 <;> · ext i j; simp [Matrix.one_apply, apply_ite]
  have hrelb : Mb * Cb = Dl κ * Mb := by
    have := congrArg (fun X : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ => X.map (starRingEnd ℂ)) hrel
    simp only [Matrix.map_mul, hDb] at this
    exact this
  have hCC : C0 * C0 = 1 := by
    have h1 : M * (C0 * C0) = M * 1 := by rw [← mul_assoc, hrel, mul_assoc, hrel, ← mul_assoc, hDD, one_mul, mul_one]
    have h2 := congrArg (fun X => M⁻¹ * X) h1
    simpa only [← mul_assoc, Matrix.nonsing_inv_mul M hu, one_mul] using h2
  have hC0det : C0.det = (-1) ^ Fintype.card κ := by
    have h := congrArg Matrix.det hrel
    rw [Matrix.det_mul, Matrix.det_mul, hDdet, mul_comm] at h
    exact mul_right_cancel₀ hM h
  -- the matrix `N = M~ M⁻¹`
  obtain ⟨a, b, c, d, hN⟩ : ∃ a b c d : Matrix κ κ ℂ, Mb = fromBlocks a b c d * M := by
    refine ⟨(Mb * M⁻¹).toBlocks₁₁, (Mb * M⁻¹).toBlocks₁₂, (Mb * M⁻¹).toBlocks₂₁, (Mb * M⁻¹).toBlocks₂₂, ?_⟩
    rw [fromBlocks_toBlocks, mul_assoc, Matrix.nonsing_inv_mul M hu, mul_one]
  have hrow1 : (Matrix.of (Sum.elim (fun i => M (Sum.inl i)) (fun i => Mb (Sum.inl i))) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) = fromBlocks 1 0 a b * M := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with i | i
    · simp [Matrix.one_apply]
    · simp only [Matrix.of_apply, Sum.elim_inr]
      rw [hN, Matrix.mul_apply, Fintype.sum_sum_type]; simp
  have hrow2 : (Matrix.of (Sum.elim (fun i => M (Sum.inr i)) (fun i => Mb (Sum.inr i))) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) = fromBlocks 0 1 c d * M := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with i | i
    · simp [Matrix.one_apply]
    · simp only [Matrix.of_apply, Sum.elim_inr]
      rw [hN, Matrix.mul_apply, Fintype.sum_sum_type]; simp
  have e1 := det_rows (fun i => R (Sum.inl i)) (fun i => I (Sum.inl i))
  have e2 := det_rows (fun i => R (Sum.inr i)) (fun i => I (Sum.inr i))
  change (Matrix.of (Sum.elim (fun i => M (Sum.inl i)) (fun i => Mb (Sum.inl i))) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ).det = _ at e1
  change (Matrix.of (Sum.elim (fun i => M (Sum.inr i)) (fun i => Mb (Sum.inr i))) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ).det = _ at e2
  rw [hrow1, Matrix.det_mul, det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at e1
  rw [hrow2, Matrix.det_mul, det_zero₁₁, Matrix.det_one, one_mul] at e2
  -- `M~ (C~ - C) = (Δ N - N Δ) M`
  have e3 : Mb * (Cb - C0) = fromBlocks 0 ((2 : ℂ) • b) ((-2 : ℂ) • c) 0 * M := by
    have h1 : Mb * C0 = fromBlocks a b c d * Dl κ * M := by rw [hN, mul_assoc, hrel, mul_assoc]
    rw [mul_sub, hrelb, h1, hN, ← mul_assoc, ← sub_mul]
    congr 1
    unfold Dl
    rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1
    · simp
    · simp; module
    · simp; module
    · simp
  obtain ⟨r, hr, hrd⟩ := hpos
  have e4 : (Cb * C0 - 1).det = (Cb - C0).det * (-1) ^ Fintype.card κ := by
    rw [← hCC, ← sub_mul, Matrix.det_mul, hC0det]
  have e5 := congrArg Matrix.det e3
  rw [Matrix.det_mul, Matrix.det_mul, det_zero₁₁, Matrix.det_smul, Matrix.det_smul] at e5
  rw [hrd] at e4
  have hMbdet : Mb.det = starRingEnd ℂ M.det := ((starRingEnd ℂ).map_det M).symm
  set S1 : ℝ := (rowsRI (fun i => R (Sum.inl i)) (fun i => I (Sum.inl i))).det with hS1
  set S2 : ℝ := (rowsRI (fun i => R (Sum.inr i)) (fun i => I (Sum.inr i))).det with hS2
  set n := Fintype.card κ with hn
  have hq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h4 : (-2 * Complex.I) ^ n * (-2 * Complex.I) ^ n = (-1) ^ n * 4 ^ n := by
    rw [← mul_pow, ← mul_pow]; congr 1; linear_combination (4 : ℂ) * Complex.I_mul_I
  have h5 : (2 : ℂ) ^ n * (-2) ^ n = (-1) ^ n * 4 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num

  have h6 : ((4 : ℂ) ^ n * 4 ^ n) * ((-1) ^ n * (S1 * S2)) = (M.det * Mb.det) * r := by
    have h7 : (-2 * Complex.I) ^ n * (S1 : ℂ) * ((-2 * Complex.I) ^ n * S2) = b.det * M.det * ((-1) ^ n * c.det * M.det) := by rw [← e1, ← e2]
    have h8 : (-1 : ℂ) ^ n * 4 ^ n * (S1 * S2) = b.det * M.det * ((-1) ^ n * c.det * M.det) := by rw [← h7, ← h4]; ring
    have h9 : (4 : ℂ) ^ n * (b.det * c.det * M.det) = Mb.det * (r * (-1) ^ n) := by
      have : (r : ℂ) * (-1) ^ n = (Cb - C0).det := by rw [e4, mul_assoc, hq, mul_one]
      rw [this, e5]
      linear_combination (-(b.det * c.det * M.det) * (-1) ^ n) * h5 - (4 ^ n * (b.det * c.det * M.det)) * hq
    linear_combination (4 : ℂ) ^ n * h8 + M.det * (-1) ^ n * h9 + M.det * Mb.det * r * hq
  have h10 : (4 ^ n * 4 ^ n) * ((-1) ^ n * (S1 * S2)) = Complex.normSq M.det * r := by
    rw [hMbdet, Complex.mul_conj] at h6
    exact_mod_cast h6
  have h11 : 0 < Complex.normSq M.det * r := mul_pos (Complex.normSq_pos.2 hM) hr
  rw [← h10] at h11
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h11

end Blocks

/-! ## 2. The orientation sign of one cone -/

section Core
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem pos_on_fixed (s : Equiv.Perm ι) (K : Matrix ι ι ℂ) (hKK : K * K = pm s)
    (hpos : ∃ r : ℝ, 0 < r ∧ (K.map (starRingEnd ℂ) * K - pm s).det = (r : ℂ)) {W : Submodule ℂ (ι → ℂ)} (hW : ∀ v, v ∈ W ↔ pm s *ᵥ v = v)
    (hS : ∀ v ∈ W, (Matrix.toLin' (K.map (starRingEnd ℂ) * K) - Matrix.toLin' (pm s)) v ∈ W) :
    ∃ r : ℝ, 0 < r ∧ LinearMap.det ((Matrix.toLin' (K.map (starRingEnd ℂ) * K) - Matrix.toLin' (pm s)).restrict hS) = (r : ℂ) := by
  set S : Module.End ℂ (ι → ℂ) := Matrix.toLin' (K.map (starRingEnd ℂ) * K) with hSdef
  set P : Module.End ℂ (ι → ℂ) := Matrix.toLin' (pm s) with hPdef
  have hPreal : (pm s).map (starRingEnd ℂ) = pm s := by
    ext i j; simp [pm, apply_ite]
  have hPv : ∀ (v : ι → ℂ) (j : ι), P v (s j) = v j := by
    intro v j
    rw [hPdef, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    simp [pm, s.injective.eq_iff]
  have hPn : ∀ (n : ℕ) (v : ι → ℂ) (j : ι), (P ^ n) v ((s ^ n) j) = v j := by
    intro n
    induction n with
    | zero => intro v j; rfl
    | succ n ih => intro v j; rw [pow_succ', Module.End.mul_apply, pow_succ', Equiv.Perm.mul_apply, hPv, ih]
  let N := orderOf s
  have hN : 0 < N := orderOf_pos s
  have hPN : P ^ N = 1 := by
    ext v j
    simp only [LinearMap.comp_apply, Module.End.one_apply]
    have := hPn N (LinearMap.single ℂ (fun _ => ℂ) v 1) j
    rwa [pow_orderOf_eq_one, Equiv.Perm.one_apply] at this
  let A : (ι → ℂ) →ₛₗ[starRingEnd ℂ] (ι → ℂ) :=
    { toFun := fun v i => starRingEnd ℂ ((K *ᵥ v) i)
      map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by ext i; simp [Matrix.mulVec_smul] }
  have hAv : ∀ v, A v = (K.map (starRingEnd ℂ)) *ᵥ (fun i => starRingEnd ℂ (v i)) := fun v => by
    ext i; change starRingEnd ℂ ((K *ᵥ v) i) = _
    simp [Matrix.mulVec, dotProduct, map_sum]
  have hAA : ∀ v, S v = A (A v) := fun v => by
    rw [hAv (A v), hSdef, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    congr 1; ext i; change _ = starRingEnd ℂ (starRingEnd ℂ ((K *ᵥ v) i)); rw [Complex.conj_conj]
  have hKP : K * pm s = pm s * K := by rw [← hKK, mul_assoc]
  have hAP : ∀ v, A (P v) = P (A v) := fun v => by
    ext i
    obtain ⟨j, rfl⟩ := s.surjective i
    rw [hPv]
    change starRingEnd ℂ ((K *ᵥ (P v)) (s j)) = starRingEnd ℂ ((K *ᵥ v) j)
    rw [hPdef, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hKP, ← Matrix.mulVec_mulVec]
    have := hPv (K *ᵥ v) j
    rw [hPdef, Matrix.toLin'_apply] at this; rw [this]
  have hdetP : (pm s).det ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (P ^ N) = 1 := by rw [hPN]; simp
    rw [map_pow, hPdef, LinearMap.det_toLin', h0, zero_pow hN.ne'] at h1
    exact zero_ne_one h1
  have hdetK : K.det ≠ 0 := by
    intro h0; apply hdetP; rw [← hKK, Matrix.det_mul, h0, zero_mul]
  have hdetS : LinearMap.det S ≠ 0 := by
    rw [hSdef, LinearMap.det_toLin', Matrix.det_mul]
    refine mul_ne_zero ?_ hdetK
    rw [show (K.map (starRingEnd ℂ)).det = starRingEnd ℂ K.det from ((starRingEnd ℂ).map_det K).symm]
    exact (map_ne_zero _).2 hdetK
  have hWP : ∀ v, v ∈ W ↔ P v = v := fun v => by rw [hW, hPdef, Matrix.toLin'_apply]
  have hWP' : W ≤ W.comap P := fun v hv => by change P v ∈ W; rw [(hWP v).1 hv]; exact hv
  have hWA : W ≤ W.comap A := fun v hv => by
    change A v ∈ W; rw [hWP, ← hAP, (hWP v).1 hv]
  have hWS : W ≤ W.comap S := fun v hv => by change S v ∈ W; rw [hAA]; exact hWA (hWA hv)
  have hWSP : W ≤ W.comap (S - P) := hS
  have hd := LinearMap.det_eq_det_mul_det W (S - P) hWSP
  have hdS := LinearMap.det_eq_det_mul_det W S hWS
  have hmap : W.mapQ W (S - P) hWSP = W.mapQ W S hWS - W.mapQ W P hWP' := by ext u; rfl
  -- `P - 1` is injective on the quotient
  have hinj : LinearMap.det (W.mapQ W P hWP' - 1) ≠ 0 := by
    have hk : LinearMap.ker (W.mapQ W P hWP' - 1) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro u hu
      obtain ⟨v, rfl⟩ := W.mkQ_surjective u
      have h1 : W.mkQ (P v - v) = 0 := hu
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      set w := P v - v with hw
      have h2 : P w = w := (hWP w).1 h1
      have h3 : ∀ n : ℕ, (P ^ n) v = v + (n : ℂ) • w := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, h2, show P v = v + w by rw [hw]; abel]; push_cast; module
      have h4 := h3 N
      rw [hPN, Module.End.one_apply] at h4
      have h5 : (N : ℂ) • w = 0 := by
        have := congrArg (fun x => x - v) h4
        simpa using this.symm
      have h6 : w = 0 := (smul_eq_zero.1 h5).resolve_left (by exact_mod_cast hN.ne')
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hWP]
      exact sub_eq_zero.1 h6
    exact ((LinearMap.isUnit_iff_ker_eq_bot _).2 hk |> fun h => (LinearMap.isUnit_det _ h).ne_zero)
  obtain ⟨r1, hr1, hrd1⟩ := ORIA.antilin_det _ rfl (W.mapQ W P hWP') (W.mapQ W A hWA) (W.mapQ W S hWS) N hN
    (by
      have h1 : ∀ m : ℕ, ∀ u, ((W.mapQ W P hWP') ^ m) (W.mkQ u) = W.mkQ ((P ^ m) u) := by
        intro m
        induction m with
        | zero => intro u; rfl
        | succ m ihm => intro u; rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply]; rfl
      apply LinearMap.ext
      intro u
      obtain ⟨v, rfl⟩ := W.mkQ_surjective u
      rw [h1, hPN]; rfl)
    hinj (by intro h; rw [h, mul_zero] at hdS; exact hdetS hdS)
    (by
      intro u; obtain ⟨u, rfl⟩ := W.mkQ_surjective u
      change W.mkQ (A (P u)) = W.mkQ (P (A u)); rw [hAP])
    (by
      intro u; obtain ⟨u, rfl⟩ := W.mkQ_surjective u
      change W.mkQ (S u) = W.mkQ (A (A u)); rw [hAA])
  obtain ⟨r, hr, hrd⟩ := hpos
  have htot : LinearMap.det (S - P) = (r : ℂ) := by
    rw [hSdef, hPdef, ← map_sub, LinearMap.det_toLin', hrd]
  rw [hmap, hrd1, htot] at hd
  have hr1' : r1 ≠ 0 := by rintro rfl; rw [Complex.ofReal_zero, mul_zero] at hd; exact hr.ne' (by exact_mod_cast hd)
  refine ⟨r / r1, div_pos hr (lt_of_le_of_ne hr1 hr1'.symm), ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hr1')]
  exact hd.symm

end Core

end ORIC

end PartC

section PartD

open Matrix Finset

namespace ORID

open ORIB ORIC

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable {U : Type} [AddCommGroup U] [Module ℝ U] [Module ℂ U] [IsScalarTower ℝ ℂ U]

theorem pm_mulVec (s : Equiv.Perm ι) (v : ι → ℂ) (j : ι) : (pm s *ᵥ v) (s j) = v j := by
  rw [Matrix.mulVec, dotProduct]; simp [pm, s.injective.eq_iff]

theorem ofReal_smul' (r : ℝ) (u : U) : (r : ℂ) • u = r • u := by
  rw [← smul_one_smul ℂ r u, Complex.real_smul, mul_one]

theorem inv_ap (s : Equiv.Perm ι) (i : ι) : s⁻¹ (s i) = i := s.symm_apply_apply i

theorem ap_inv (s : Equiv.Perm ι) (i : ι) : s (s⁻¹ i) = i := s.apply_symm_apply i

/-- `x` = the rays of colour 1 of the cone, `g x` = its rays of colour 2, `K` = the matrix of `g`; `b`, `b'` = bases of the two
eigenspaces that are positive for the complex structure. -/
theorem sign_core (g : U →ₗ[ℂ] U) (x : ι → U) (hx : LinearIndependent ℂ x) (hxg : LinearIndependent ℝ (Sum.elim x (fun i => g (x i))))
    (s : Equiv.Perm ι) (hs : ∀ i, g (g (x i)) = x (s i)) (K : Matrix ι ι ℂ) (hgx : ∀ j, g (x j) = ∑ i, K i j • x i)
    (hpos : ∃ r : ℝ, 0 < r ∧ (K.map (starRingEnd ℂ) * K - pm s).det = (r : ℂ))
    (E Em : Submodule ℝ U) (hE : ∀ u, u ∈ E ↔ g u = u) (hEm : ∀ u, u ∈ Em ↔ g u = -u)
    (hsp : ∀ u ∈ E, ∃ l l' : ι → ℝ, u = ∑ i, l i • x i + ∑ i, l' i • g (x i))
    (b : Module.Basis (κ ⊕ κ) ℝ E) (hb : ∀ i, (b (Sum.inr i) : U) = Complex.I • (b (Sum.inl i) : U))
    (b' : Module.Basis (κ ⊕ κ) ℝ Em) (hb' : ∀ i, (b' (Sum.inr i) : U) = Complex.I • (b' (Sum.inl i) : U))
    (T : E →ₗ[ℝ] Em) (hT : ∀ (u : E) (l l' : ι → ℝ), (u : U) = ∑ i, l i • x i + ∑ i, l' i • g (x i) →
      (T u : U) = ∑ i, l i • x i - ∑ i, l' i • g (x i)) :
    0 < (-1) ^ Fintype.card κ * (LinearMap.toMatrix b b' T).det := by
  -- `K^2` is the permutation matrix
  have hKK : K * K = pm s := by
    have h1 : ∀ j, ∑ i, (K * K) i j • x i = ∑ i, pm s i j • x i := by
      intro j
      have h2 : ∑ i, pm s i j • x i = x (s j) := by simp [pm]
      rw [h2, ← hs j, hgx j, map_sum]
      simp only [map_smul, hgx, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    ext i j
    have h3 : ∑ i, ((K * K) i j - pm s i j) • x i = 0 := by simp only [sub_smul, Finset.sum_sub_distrib, h1 j, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hx _ h3 i)
  -- uniqueness of coordinates in the `2 |ι|` rays
  have huniq : ∀ l l' m m' : ι → ℝ, ∑ i, l i • x i + ∑ i, l' i • g (x i) = ∑ i, m i • x i + ∑ i, m' i • g (x i) → l = m ∧ l' = m' := by
    intro l l' m m' h
    have h1 := Fintype.linearIndependent_iff.1 hxg (Sum.elim (l - m) (l' - m')) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [show ∀ a b c d : U, a - b + (c - d) = (a + c) - (b + d) from fun a b c d => by abel, h, sub_self])
    exact ⟨funext fun i => sub_eq_zero.1 (h1 (Sum.inl i)), funext fun i => sub_eq_zero.1 (h1 (Sum.inr i))⟩
  let φ : (ι → ℝ) → U := fun f => ∑ i, f i • x i
  have hgφ : ∀ f, g (φ f) = ∑ i, f i • g (x i) := fun f => by
    simp only [φ, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← ofReal_smul', map_smul, ofReal_smul']
  have hggφ : ∀ f : ι → ℝ, g (g (φ f)) = ∑ i, f (s⁻¹ i) • x i := fun f => by
    rw [hgφ, map_sum, ← Equiv.sum_comp s (fun i => f (s⁻¹ i) • x i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ofReal_smul', map_smul, ofReal_smul', hs, inv_ap]
  -- the points of `E`
  have hEf : ∀ u ∈ E, ∃ f : ι → ℝ, (∀ i, f (s i) = f i) ∧ u = φ f + g (φ f) := by
    intro u hu
    obtain ⟨l, l', h⟩ := hsp u hu
    have h1 := (hE u).1 hu
    have h2 : g u = ∑ i, l' (s⁻¹ i) • x i + ∑ i, l i • g (x i) := by
      rw [h, map_add, show ∑ i, l i • x i = φ l from rfl, hgφ, ← hgφ l', hggφ, add_comm]
    rw [h2, h] at h1
    obtain ⟨h3, h4⟩ := huniq _ _ _ _ h1
    refine ⟨l, fun i => ?_, by rw [hgφ, h, ← h4]⟩
    have := congrFun h3 (s i)
    rw [inv_ap, ← h4] at this
    exact this.symm
  choose f hfs hfb using fun r => hEf (b r) (b r).2
  have hfix : ∀ h : ι → ℝ, (∀ i, h (s i) = h i) → φ h + g (φ h) ∈ E := by
    intro h hh
    rw [hE, map_add, hggφ, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hh (s⁻¹ i); rw [ap_inv] at this; rw [this]
  have hTb : ∀ r, (T (b r) : U) = φ (f r) - g (φ (f r)) := fun r => by
    rw [hgφ]; exact hT (b r) (f r) (f r) (by rw [hfb, hgφ])
  -- the complex space of the fixed vectors
  let W : Submodule ℂ (ι → ℂ) := LinearMap.ker (Matrix.toLin' (pm s) - 1)
  have hW : ∀ v, v ∈ W ↔ pm s *ᵥ v = v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply, sub_eq_zero]
  have hW' : ∀ v : ι → ℂ, v ∈ W ↔ ∀ i, v (s i) = v i := fun v => by
    rw [hW]
    constructor
    · intro h i; rw [← pm_mulVec s v i, h]
    · intro h; ext i; obtain ⟨j, rfl⟩ := s.surjective i; rw [pm_mulVec, h]
  let fc : κ ⊕ κ → W := fun r => ⟨fun i => (f r i : ℂ), (hW' _).2 fun i => by rw [hfs r i]⟩
  have hcomb : ∀ (t : κ ⊕ κ → ℝ) (h : ι → ℝ), (∀ i, h (s i) = h i) → ((∑ r, t r • (b r : U)) = φ h + g (φ h) ↔ ∀ i, h i = ∑ r, t r * f r i) := by
    intro t h hh
    have h1 : ∑ r, t r • (b r : U) = ∑ i, (∑ r, t r * f r i) • x i + ∑ i, (∑ r, t r * f r i) • g (x i) := by
      simp only [hfb, hgφ, smul_add, Finset.sum_add_distrib, φ, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun r i => (t r * f r i) • g (x i))]
    rw [h1, hgφ]
    constructor
    · intro h2 i; exact (congrFun (huniq _ _ _ _ h2).1 i).symm
    · intro h2; simp only [φ, h2]
  have hfcli : LinearIndependent ℂ fc := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h1 : ∀ i, ∑ r, a r * (f r i : ℂ) = 0 := by
      intro i
      have := congrArg (fun w : W => (w : ι → ℂ) i) ha
      simpa [fc, Submodule.coe_sum] using this
    have h2 : ∀ t : κ ⊕ κ → ℝ, (∀ i, ∑ r, t r * f r i = 0) → ∀ r, t r = 0 := by
      intro t ht
      have h3 := (hcomb t 0 (fun _ => rfl)).2 (fun i => by rw [ht i]; rfl)
      have h4 : ∑ r, t r • b r = 0 := Subtype.ext (by
        rw [Submodule.coe_sum]; simp only [Submodule.coe_smul]; rw [h3]; simp [φ])
      exact Fintype.linearIndependent_iff.1 b.linearIndependent t h4
    have h5 := h2 (fun r => (a r).re) fun i => by
      have := congrArg Complex.re (h1 i); simpa [Complex.re_sum] using this
    have h6 := h2 (fun r => (a r).im) fun i => by
      have := congrArg Complex.im (h1 i); simpa [Complex.im_sum] using this
    exact fun r => Complex.ext (h5 r) (h6 r)
  have hfcspan : ⊤ ≤ Submodule.span ℂ (Set.range fc) := by
    rintro ⟨v, hv⟩ -
    have hvs := (hW' v).1 hv
    have h1 : ∀ h : ι → ℝ, (∀ i, h (s i) = h i) → ∃ t : κ ⊕ κ → ℝ, ∀ i, h i = ∑ r, t r * f r i := by
      intro h hh
      refine ⟨fun r => b.repr ⟨_, hfix h hh⟩ r, (hcomb _ h hh).1 ?_⟩
      have := congrArg Subtype.val (b.sum_repr ⟨_, hfix h hh⟩)
      rw [Submodule.coe_sum] at this; exact this
    obtain ⟨t, ht⟩ := h1 (fun i => (v i).re) fun i => by rw [hvs]
    obtain ⟨t', ht'⟩ := h1 (fun i => (v i).im) fun i => by rw [hvs]
    have h2 : (⟨v, hv⟩ : W) = ∑ r, ((t r : ℂ) + (t' r : ℂ) * Complex.I) • fc r := by
      apply Subtype.ext
      ext i
      rw [Submodule.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, fc]
      conv_lhs => rw [← Complex.re_add_im (v i), ht i, ht' i]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [h2]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  let fb : Module.Basis (κ ⊕ κ) ℂ W := Module.Basis.mk hfcli hfcspan
  have hfbr : ∀ r, fb r = fc r := fun r => Module.Basis.mk_apply hfcli hfcspan r
  -- the matrix of `K` on `W`
  have hKP : K * pm s = pm s * K := by rw [← hKK, mul_assoc]
  have hKW : ∀ v ∈ W, K *ᵥ v ∈ W := fun v hv => by
    rw [hW] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hKP, ← Matrix.mulVec_mulVec, hv]
  let C0 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := Matrix.of fun r' r => fb.repr ⟨K *ᵥ (fc r : ι → ℂ), hKW _ (fc r).2⟩ r'
  have hC0 : ∀ r i, (K *ᵥ (fc r : ι → ℂ)) i = ∑ r', C0 r' r * (f r' i : ℂ) := by
    intro r i
    have h1 := congrArg (fun w : W => (w : ι → ℂ) i) (fb.sum_repr ⟨K *ᵥ (fc r : ι → ℂ), hKW _ (fc r).2⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hfbr] at h1
    exact h1.symm
  have hSW : ∀ v ∈ W, (Matrix.toLin' (K.map (starRingEnd ℂ) * K) - Matrix.toLin' (pm s)) v ∈ W := by
    intro v hv
    have hreal : (pm s).map (starRingEnd ℂ) = pm s := by ext i j; simp [pm, apply_ite]
    have h1 : K.map (starRingEnd ℂ) * pm s = pm s * K.map (starRingEnd ℂ) := by
      have := congrArg (fun X : Matrix ι ι ℂ => X.map (starRingEnd ℂ)) hKP
      simpa only [Matrix.map_mul, hreal] using this
    rw [LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, (hW v).1 hv]
    refine W.sub_mem ?_ hv
    rw [hW] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← h1, mul_assoc, ← hKP, ← mul_assoc, ← Matrix.mulVec_mulVec, hv]
  obtain ⟨r, hr, hrd⟩ := pos_on_fixed s K hKK hpos hW hSW
  have hdet0 : (C0.map (starRingEnd ℂ) * C0 - 1).det = (r : ℂ) := by
    rw [← hrd, ← LinearMap.det_toMatrix fb]
    congr 1
    ext p q
    rw [LinearMap.toMatrix_apply]
    have h1 : (Matrix.toLin' (K.map (starRingEnd ℂ) * K) - Matrix.toLin' (pm s)).restrict hSW (fb q) =
        ∑ p, (C0.map (starRingEnd ℂ) * C0 - 1) p q • fb p := by
      apply Subtype.ext
      ext i
      rw [LinearMap.restrict_coe_apply, hfbr, LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, (hW _).1 (fc q).2, Submodule.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hfbr, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [← Matrix.mulVec_mulVec]
        have h2 : ∀ r' i, (K.map (starRingEnd ℂ) *ᵥ (fc r' : ι → ℂ)) i = ∑ p, starRingEnd ℂ (C0 p r') * (f p i : ℂ) := by
          intro r' i
          have := congrArg (starRingEnd ℂ) (hC0 r' i)
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, fc, Complex.conj_ofReal] at this
          simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, fc] using this
        have h3 : K *ᵥ (fc q : ι → ℂ) = ∑ r', C0 r' q • (fc r' : ι → ℂ) := by
          ext i; rw [hC0, Finset.sum_apply]; rfl
        rw [h3, Matrix.mulVec_sum, Finset.sum_apply]
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r' _ => by simp only [fc]; ring
      · simp [Matrix.one_apply]
    rw [h1, map_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  -- the complex coordinates of `2 φ (f r)`
  let u : κ ⊕ κ → U := Sum.elim (fun i => (b (Sum.inl i) : U)) (fun i => (b' (Sum.inl i) : U))
  set Tm := LinearMap.toMatrix b b' T with hTm
  let R : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := Matrix.of (Sum.elim (fun i r => if r = Sum.inl i then 1 else 0) (fun i r => Tm (Sum.inl i) r))
  let Im : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := Matrix.of (Sum.elim (fun i r => if r = Sum.inr i then 1 else 0) (fun i r => Tm (Sum.inr i) r))
  have hbr : ∀ r, (b r : U) = ∑ i, cx R Im (Sum.inl i) r • u (Sum.inl i) := by
    intro r
    change (b r : U) = ∑ i, (((if r = Sum.inl i then (1 : ℝ) else 0 : ℝ) : ℂ) + ((if r = Sum.inr i then (1 : ℝ) else 0 : ℝ) : ℂ) * Complex.I) • (b (Sum.inl i) : U)
    rcases r with r | r
    · rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single r]
      · simp [hb]
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hTbr : ∀ r, (T (b r) : U) = ∑ i, cx R Im (Sum.inr i) r • u (Sum.inr i) := by
    intro r
    change (T (b r) : U) = ∑ i, ((Tm (Sum.inl i) r : ℂ) + (Tm (Sum.inr i) r : ℂ) * Complex.I) • (b' (Sum.inl i) : U)
    have h1 := congrArg Subtype.val (b'.sum_repr (T (b r)))
    rw [Submodule.coe_sum, Fintype.sum_sum_type] at h1
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Submodule.coe_smul, hb', add_smul, mul_smul, ofReal_smul', ofReal_smul', hTm, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have h2φ : ∀ r, (2 : ℂ) • φ (f r) = ∑ t, cx R Im t r • u t := by
    intro r
    rw [Fintype.sum_sum_type, ← hbr, ← hTbr, hTb]; conv_rhs => rw [hfb r]
    module
  have h2gφ : ∀ r, (2 : ℂ) • g (φ (f r)) = ∑ t, (Dl κ * cx R Im) t r • u t := by
    intro r
    have e1 : ∀ i, (Dl κ * cx R Im) (Sum.inl i) r = cx R Im (Sum.inl i) r := fun i => by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [Dl, Matrix.one_apply]
    have e2 : ∀ i, (Dl κ * cx R Im) (Sum.inr i) r = -cx R Im (Sum.inr i) r := fun i => by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [Dl, Matrix.one_apply]
    rw [Fintype.sum_sum_type]
    simp only [e1, e2, neg_smul, Finset.sum_neg_distrib]
    rw [← hbr, ← hTbr, hTb]; conv_rhs => rw [hfb r]
    module
  -- `u` is independent over ℂ
  have huli : ∀ a : κ ⊕ κ → ℂ, ∑ t, a t • u t = 0 → a = 0 := by
    intro a ha
    have split : ∀ {F : Submodule ℝ U} (β : Module.Basis (κ ⊕ κ) ℝ F), (∀ i, (β (Sum.inr i) : U) = Complex.I • (β (Sum.inl i) : U)) → ∀ c : κ → ℂ,
        ∑ i, c i • (β (Sum.inl i) : U) = ((∑ t, (Sum.elim (fun i => (c i).re) (fun i => (c i).im)) t • β t : F) : U) := by
      intro F β hβ c
      rw [Submodule.coe_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, Submodule.coe_smul, hβ, Sum.elim_inl, Sum.elim_inr, ← ofReal_smul', ← ofReal_smul', smul_smul, ← add_smul, Complex.re_add_im]
    rw [Fintype.sum_sum_type] at ha
    have h1 := split b hb (fun i => a (Sum.inl i))
    have h2 := split b' hb' (fun i => a (Sum.inr i))
    set p := ∑ t, (Sum.elim (fun i => (a (Sum.inl i)).re) (fun i => (a (Sum.inl i)).im)) t • b t
    set q := ∑ t, (Sum.elim (fun i => (a (Sum.inr i)).re) (fun i => (a (Sum.inr i)).im)) t • b' t
    have h3 : (p : U) + q = 0 := by rw [← h1, ← h2]; exact ha
    have h4 : (p : U) - q = 0 := by
      have := congrArg g h3
      rw [map_add, map_zero, (hE _).1 p.2, (hEm _).1 q.2] at this
      rw [sub_eq_add_neg]; exact this
    have h5 : (p : U) = 0 := by
      have h6 : (2 : ℂ) • (p : U) = 0 := by
        rw [show (2 : ℂ) • (p : U) = ((p : U) + q) + ((p : U) - q) by rw [two_smul]; abel, h3, h4, add_zero]
      exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
    have h7 : (q : U) = 0 := by rw [h5, zero_add] at h3; exact h3
    have h8 := Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext h5 : p = 0)
    have h9 := Fintype.linearIndependent_iff.1 b'.linearIndependent _ (Subtype.ext h7 : q = 0)
    ext t
    rcases t with i | i
    · exact Complex.ext (h8 (Sum.inl i)) (h8 (Sum.inr i))
    · exact Complex.ext (h9 (Sum.inl i)) (h9 (Sum.inr i))
  have hφfc : ∀ a : κ ⊕ κ → ℂ, ∑ r, a r • φ (f r) = ∑ i, (∑ r, a r * (f r i : ℂ)) • x i := by
    intro a
    simp only [φ, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by rw [← ofReal_smul', smul_smul]
  have hM : (cx R Im).det ≠ 0 := by
    intro h0
    obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply ha0
    have h1 : ∑ r, a r • ((2 : ℂ) • φ (f r)) = 0 := by
      simp only [h2φ, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← Finset.sum_smul]
      have := congrFun ha t
      change ∑ r, cx R Im t r * a r = 0 at this
      rw [show ∑ r, a r * cx R Im t r = 0 by rw [← this]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _, zero_smul]
    have h2 : ∑ r, a r • φ (f r) = 0 := by
      have h3 : (2 : ℂ) • ∑ r, a r • φ (f r) = 0 := by
        rw [← h1, Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    rw [hφfc] at h2
    have h4 := Fintype.linearIndependent_iff.1 hx _ h2
    have h5 : ∑ r, a r • fc r = 0 := by
      apply Subtype.ext; ext i
      rw [Submodule.coe_sum, Finset.sum_apply]; exact h4 i
    exact funext (Fintype.linearIndependent_iff.1 hfcli a h5)
  have hrel : cx R Im * C0 = Dl κ * cx R Im := by
    have h1 : ∀ r, ∑ t, (cx R Im * C0) t r • u t = ∑ t, (Dl κ * cx R Im) t r • u t := by
      intro r
      rw [← h2gφ]
      have h2 : g (φ (f r)) = ∑ r', C0 r' r • φ (f r') := by
        rw [hφfc, hgφ]
        simp only [← hC0, ← ofReal_smul', hgx, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
        congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h2, Finset.smul_sum]
      simp only [smul_comm (2 : ℂ), h2φ, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun t _ => by rw [mul_comm]
    ext t r
    have h2 := huli (fun t => (cx R Im * C0) t r - (Dl κ * cx R Im) t r) (by simp only [sub_smul, Finset.sum_sub_distrib, h1 r, sub_self])
    exact sub_eq_zero.1 (congrFun h2 t)
  have key := orient R Im C0 hM hrel ⟨r, hr, hdet0⟩
  have hR1 : rowsRI (fun i => R (Sum.inl i)) (fun i => Im (Sum.inl i)) = 1 := by
    ext p q
    rcases p with p | p
    · change (if q = Sum.inl p then (1 : ℝ) else 0) = _; rw [Matrix.one_apply]; simp only [eq_comm]
    · change (if q = Sum.inr p then (1 : ℝ) else 0) = _; rw [Matrix.one_apply]; simp only [eq_comm]
  have hR2 : rowsRI (fun i => R (Sum.inr i)) (fun i => Im (Sum.inr i)) = Tm := by
    ext p q; rcases p with p | p <;> rfl
  rw [hR1, hR2, Matrix.det_one, one_mul] at key
  exact key

end ORID

end PartD

section PartE

open Finset

namespace SGAL

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

namespace Gal

set_option linter.unusedSectionVars false

variable {C D : ℤ → Finset V} {f : ℤ → ℤ → V → ℝ} {m0 δ Δ : ℝ}

theorem re_zero {x : ℂ} (h : ∀ z : ℂ, (z * x).re = 0) : x = 0 := by
  have h1 := h (starRingEnd ℂ x)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re] at h1
  exact Complex.normSq_eq_zero.1 h1

/-- The sums of the backwards trajectories of the seeds, with complex coefficients `q v^(j+k)` (real parts). -/
noncomputable def Fq (G : Gal V) (C D : ℤ → Finset V) (q : ℤ → V → ℂ) (v0 : ℂ) (k : ℕ) (t : ℤ) : V :=
  ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + j), (q (t + j) b * v0 ^ (j + k)).re • G.Qb C j t b

theorem Fq_shift (q : ℤ → V → ℂ) (v0 z : ℂ) (t : ℤ) :
    Fq G C D (fun t b => z * q t b) v0 1 t = Fq G C D (fun t b => (z * v0) * q t b) v0 0 t := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2; ring

theorem Fq_zero (hC : Clu G C) (hD : Clu G D) (q : ℤ → V → ℂ) (v0 : ℂ) (t : ℤ) :
    Fq G C D q v0 0 t = G.pc C t (Fq G C D q v0 1 (t + 1)) + ∑ b ∈ Ed C D t, (q t b).re • b := by
  have h1 : G.pc C t (Fq G C D q v0 1 (t + 1)) = ∑ j ∈ range G.h, ∑ b ∈ Ed C D (t + ((j + 1 : ℕ) : ℤ)),
      (q (t + ((j + 1 : ℕ) : ℤ)) b * v0 ^ (j + 1)).re • G.Qb C (j + 1) t b := by
    simp only [Fq, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show t + 1 + (j : ℤ) = t + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    rfl
  have h2 := sum_shift (fun j => ∑ b ∈ Ed C D (t + j), (q (t + j) b * v0 ^ (j + 0)).re • G.Qb C j t b) G.h
    (Finset.sum_eq_zero fun b hb => by
      rw [mem_Ed] at hb
      rw [Qb_nil hC (hD.sub _ hb.1) hb.2, smul_zero])
  rw [h1, Fq, h2]
  congr 1
  rw [show t + ((0 : ℕ) : ℤ) = t by simp]
  exact Finset.sum_congr rfl fun b _ => by simp [Qb]

theorem Fq_van (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℂ) (v0 : ℂ)
    (k : ℕ) (t : ℤ) {b : V} (hb : b ∈ D (t - 1)) : G.B (G.c (G.X b)) (Fq G C D q v0 k t) = 0 := by
  rw [Fq, map_sum, Finset.sum_eq_zero]
  intro j _
  rw [map_sum, Finset.sum_eq_zero]
  intro b' hb'
  have h1 := ((tg_seed (f := f) hC hD hb').opA_pow hcov hC hD hc j).van hD t hb
  rw [opA_pow_single, add_sub_cancel_right, Pi.single_eq_same] at h1
  rw [map_smul, h1, smul_zero]

theorem nonvanishC (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hc : Cost G f m0 δ Δ) (q : ℤ → V → ℂ) {v0 : ℂ} (hv0 : v0 ≠ 0)
    (hK : ∀ z : ℂ, ∀ t, ∀ a ∈ C t, a ∉ D t → G.B (G.X a) (Fq G C D (fun t b => z * q t b) v0 1 (t + 1)) = 0) :
    ∀ t, ∀ b ∈ D t, b ∉ C t → q t b = 0 := by
  classical
  have step : ∀ z : ℂ, (G.opB D : Module.End ℝ (ℤ → V)) (Fq G C D (fun t b => z * q t b) v0 0) = Fq G C D (fun t b => (z * v0) * q t b) v0 0 := by
    intro z
    ext t
    rw [opB_apply, Fq_zero hC hD, map_add, map_sum, Finset.sum_eq_zero (s := Ed C D (t - 1)), add_zero, sub_add_cancel, pd_pc hC hD, Fq_shift]
    · intro b hb; exact Fq_van hcov hC hD hc _ v0 1 t hb
    · intro a ha haD; have := hK z (t - 1) a ha haD; rwa [sub_add_cancel] at this
    · intro b hb
      rw [mem_Ed] at hb
      rw [map_smul, pd_mem hD hb.1, smul_zero]
  have pw : ∀ (n : ℕ) (z : ℂ), ((G.opB D : Module.End ℝ (ℤ → V)) ^ n) (Fq G C D (fun t b => z * q t b) v0 0) = Fq G C D (fun t b => (z * v0 ^ n) * q t b) v0 0 := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [pow_succ', Module.End.mul_apply, ih, step, pow_succ, mul_assoc]
  have h0 : ∀ z : ℂ, Fq G C D (fun t b => z * q t b) v0 0 = 0 := by
    intro z
    funext t
    have h1 := opB_nil hD (Fq G C D (fun t b => (z / v0 ^ (G.h + 2)) * q t b) v0 0) t
    rw [pw, div_mul_cancel₀ _ (pow_ne_zero _ hv0)] at h1
    exact h1
  intro t b hb hbC
  refine re_zero fun z => ?_
  have h1 := Fq_zero hC hD (fun t b => z * q t b) v0 t
  have h2 : Fq G C D (fun t b => z * q t b) v0 1 (t + 1) = 0 := by rw [Fq_shift, h0]; rfl
  rw [h0, Pi.zero_apply, h2, map_zero, zero_add] at h1
  have hsub : Ed C D t ⊆ G.Fr t := fun x hx => hD.sub _ (mem_Ed.mp hx).1
  have hb' : b ∈ Ed C D t := mem_Ed.mpr ⟨hb, hbC⟩
  have h3 := X_sum hsub (hsub hb') (fun b => (z * q t b).re)
  rw [← h1, map_zero, ite_eq_left hb'] at h3
  exact h3.symm

section Pair

variable [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Deck G} {lev : V → ℤ} {a b : ι → V} {Gm : Matrix ι ι ℝ}

theorem Pair.det_ne_zeroC (hP : Pair T lev a b Gm) (hcov : Cov G) (hc : Cost G f m0 δ Δ) {v0 : ℂ} (hv0 : v0 ≠ 0) :
    (Matrix.of fun i j => v0 ^ (Ew G lev (a i) (b j)).toNat * (Gm i j : ℂ)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨q0, hq0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hL := Lpos G
  have hC := clu_CL T hP.hA
  have hD := clu_CL T hP.hB
  set C := CL T (univ.image a) lev with hCdef
  set D := CL T (univ.image b) lev with hDdef
  have hrow : ∀ (z : ℂ) (i : ι), ∑ j, (z * q0 j * v0 ^ ((Ew G lev (a i) (b j)).toNat - 1)).re * Gm i j = 0 := fun z i => by
    have h1 := congrFun hker i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    have h2 : ∑ j, z * q0 j * v0 ^ ((Ew G lev (a i) (b j)).toNat - 1) * (Gm i j : ℂ) = 0 := by
      have h3 : z * v0⁻¹ * ∑ j, v0 ^ (Ew G lev (a i) (b j)).toNat * (Gm i j : ℂ) * q0 j = 0 := by rw [h1, mul_zero]
      rw [← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hr := Ew_range (G := G) lev (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
      by_cases h : Ew G lev (a i) (b j) = 0
      · rw [hP.G_late (by omega) (Or.inl h)]; simp
      · obtain ⟨n, hn⟩ : ∃ n, (Ew G lev (a i) (b j)).toNat = n + 1 := ⟨(Ew G lev (a i) (b j)).toNat - 1, by omega⟩
        rw [hn, Nat.add_sub_cancel, pow_succ]; field_simp
    have h4 := congrArg Complex.re h2
    rw [Complex.re_sum, Complex.zero_re] at h4
    rw [← h4]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.re_mul_ofReal]
  let q (t : ℤ) (v : V) : ℂ := ∑ j, if lev (b j) = t % (G.h + 2) ∧ T.f (t / (G.h + 2)) (b j) = v then q0 j else 0
  have divmod : ∀ (j : ι) (k t : ℤ), t = lev (b j) + k * (G.h + 2) → t / (G.h + 2) = k ∧ t % (G.h + 2) = lev (b j) := by
    intro j k t ht
    exact (Int.ediv_emod_unique hL).mpr ⟨by rw [ht]; ring, hP.b0 j, hP.b1 j⟩
  have hqlift : ∀ (j : ι) (k : ℤ), q (lev (b j) + k * (G.h + 2)) (T.f k (b j)) = q0 j := by
    intro j k
    obtain ⟨h1, h2⟩ := divmod j k _ rfl
    simp only [q, h1, h2]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro j' _ hne
      rw [ite_eq_right]
      rintro ⟨_, h3⟩; exact hne (hP.binj (T.inj _ h3))
    · intro h; exact absurd (mem_univ j) h
  -- membership of a lift of `b j` in `C`
  have hinC : ∀ (j : ι) (k : ℤ), T.f k (b j) ∈ C (lev (b j) + k * (G.h + 2)) ↔ ∃ i', b j = a i' := by
    intro j k
    rw [hP.memA]
    constructor
    · rintro ⟨i', k', h1, h2⟩
      have q1 := (Int.ediv_emod_unique hL (a := lev (b j) + k * (G.h + 2)) (r := lev (b j)) (q := k)).mpr
        ⟨by ring, hP.b0 j, hP.b1 j⟩
      have q2 := (Int.ediv_emod_unique hL (a := lev (a i') + k' * (G.h + 2)) (r := lev (a i')) (q := k')).mpr
        ⟨by ring, hP.a0 i', hP.a1 i'⟩
      have hk : k = k' := by rw [← q1.1, ← q2.1, h1]
      subst hk
      exact ⟨i', T.inj _ h2⟩
    · rintro ⟨i', h⟩
      exact ⟨i', k, by rw [h], by rw [h]⟩
  have hK : ∀ z : ℂ, ∀ t, ∀ x ∈ C t, x ∉ D t → G.B (G.X x) (Fq G C D (fun t v => z * q t v) v0 1 (t + 1)) = 0 := by
    intro z t x hx hxD
    obtain ⟨i0, u, ht, hxe⟩ := hP.memA.mp hx
    have hib : ∀ j, b j ≠ a i0 := by
      intro j h
      exact hxD (hP.memB.mpr ⟨j, u, by rw [h]; exact ht, by rw [h]; exact hxe⟩)
    rw [← hrow z i0, Fq, map_sum]
    have e1 : ∀ n ∈ range G.h, G.B (G.X x) (∑ v ∈ Ed C D (t + 1 + n), (z * q (t + 1 + n) v * v0 ^ (n + 1)).re • G.Qb C n (t + 1) v)
        = ∑ j, if lev (b j) = (t + 1 + n) % (G.h + 2) ∧ T.f ((t + 1 + n) / (G.h + 2)) (b j) ∉ C (t + 1 + n) then
            (z * q0 j * v0 ^ (n + 1)).re * G.B (G.X x) (G.Qb C n (t + 1) (T.f ((t + 1 + n) / (G.h + 2)) (b j))) else 0 := by
      intro n _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, q, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [Finset.sum_eq_single (T.f ((t + 1 + n) / (G.h + 2)) (b j))]
        · rw [ite_eq_left ⟨h.1, rfl⟩]
        · intro v _ hne
          rw [ite_eq_right (fun h => hne h.2.symm)]; simp
        · intro hno
          refine absurd (mem_Ed.mpr ⟨?_, h.2⟩) hno
          refine hP.memB.mpr ⟨j, _, ?_, rfl⟩
          rw [h.1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      · refine Finset.sum_eq_zero fun v hv => ?_
        rw [mem_Ed] at hv
        rw [ite_eq_right]
        · simp
        · rintro ⟨h1, h2⟩; exact h ⟨h1, h2 ▸ hv.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- one column
    set κ := kap G lev (a i0) (b j) with hκ
    set E := Ew G lev (a i0) (b j) with hE
    have hEr := Ew_range (G := G) lev (hP.a0 i0) (hP.a1 i0) (hP.b0 j) (hP.b1 j)
    rw [← hE] at hEr
    have hτ : t + E - 1 = lev (b j) + (u - κ) * (G.h + 2) := by
      rw [ht, hE, Ew, ← hκ]; ring
    have hun : ∀ n ∈ range G.h, lev (b j) = (t + 1 + n) % (G.h + 2) → (n : ℤ) = E - 2 := by
      intro n hn h1
      rw [mem_range] at hn
      have h2 : t + 1 + n = lev (b j) + ((t + 1 + n) / (G.h + 2)) * (G.h + 2) := by
        rw [h1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      have h3 : (n : ℤ) - (E - 2) = ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) := by linarith
      have h4 : ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) < 1 * ((G.h : ℤ) + 2) := by rw [← h3]; omega
      have h5 : (-1) * ((G.h : ℤ) + 2) < ((t + 1 + n) / (G.h + 2) - (u - κ)) * (G.h + 2) := by rw [← h3]; omega
      have h6 := lt_of_mul_lt_mul_right h4 hL.le
      have h7 := lt_of_mul_lt_mul_right h5 hL.le
      have h8 : (t + 1 + n) / ((G.h : ℤ) + 2) - (u - κ) = 0 := by omega
      rw [h8, zero_mul] at h3
      omega
    by_cases hbC : ∃ i', b j = a i'
    · obtain ⟨i', hi'⟩ := hbC
      have hG0 : Gm i0 j = 0 := by
        rw [hP.G_unit hi' i0, ite_eq_right]
        rintro rfl; exact hib j hi'
      rw [hG0, mul_zero]
      refine Finset.sum_eq_zero fun n _ => ite_eq_right ?_
      rintro ⟨h1, h2⟩
      refine h2 ?_
      have h3 : t + 1 + n = lev (b j) + ((t + 1 + n) / (G.h + 2)) * (G.h + 2) := by
        rw [h1, mul_comm]; exact (Int.emod_add_mul_ediv _ _).symm
      have := (hinC j ((t + 1 + n) / (G.h + 2))).mpr ⟨i', hi'⟩
      rwa [← h3] at this
    · rcases lt_or_ge E 2 with hE2 | hE2
      · rw [hP.G_late (i := i0) (j := j) (by omega) (Or.inr fun i' h => hbC ⟨i', h⟩), mul_zero]
        refine Finset.sum_eq_zero fun n hn => ite_eq_right ?_
        rintro ⟨h1, _⟩
        have := hun n hn h1
        omega
      · obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = E - 2 := ⟨(E - 2).toNat, by omega⟩
        have ht0 : t + 1 + n0 = lev (b j) + (u - κ) * (G.h + 2) := by rw [← hτ]; omega
        obtain ⟨d1, d2⟩ := divmod j (u - κ) _ ht0
        rw [Finset.sum_eq_single n0]
        · rw [d1, d2, ite_eq_left]
          · have hnotC : T.f (u - κ) (b j) ∉ C (t + 1 + n0) := by
              rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
            have hbF : T.f (u - κ) (b j) ∈ G.Fr (t + 1 + n0) := by
              rw [ht0]; exact T.mem_Fr (hP.bF j) _
            have hti : ∀ i, lev (a i) + (u - κ + kap G lev (a i) (b j)) * (G.h + 2)
                = lev (a i) + kap G lev (a i) (b j) * (G.h + 2) + (u - κ) * (G.h + 2) := fun i => by ring
            have hs0 : lev (a i0) + (u - κ + kap G lev (a i0) (b j)) * (G.h + 2) = t := by
              rw [ht, ← hκ]; ring
            have := Qb_coef hC _ (hP.lift_inj j (u - κ))
              (fun i => lev (a i) + (u - κ + kap G lev (a i) (b j)) * (G.h + 2))
              (fun i => hP.memA.mpr ⟨i, _, rfl, rfl⟩) (t + 1 + n0)
              (fun i => by rw [hti, ht0]; have := (hP.time i j).1; linarith)
              (fun i => by rw [hti, ht0]; have := (hP.time i j).2; linarith)
              (fun i => Gm i j) hbF hnotC (hP.lift_exp j (u - κ)) i0 n0 (by rw [hs0])
            simp only [hs0] at this
            rw [← hκ, sub_add_cancel, ← hxe] at this
            rw [this, show n0 + 1 = E.toNat - 1 by omega]
          · refine ⟨rfl, ?_⟩
            rw [ht0]; exact fun h => hbC ((hinC j _).mp h)
        · intro n hn hne
          refine ite_eq_right ?_
          rintro ⟨h1, _⟩
          have := hun n hn h1
          omega
        · intro h
          exact absurd (mem_range.mpr (by omega)) h
  have hz := nonvanishC hcov hC hD hc q hv0 hK
  have hz' : ∀ j, (¬ ∃ i', b j = a i') → q0 j = 0 := by
    intro j hj
    rw [← hqlift j 0]
    exact hz _ _ (hP.memB.mpr ⟨j, 0, rfl, rfl⟩) (fun h => hj ((hinC j 0).mp h))
  apply hq0
  funext j
  by_cases hj : ∃ i', b j = a i'
  · obtain ⟨i', hi'⟩ := hj
    have h1 : ∀ z : ℂ, (z * q0 j).re = 0 := fun z => by
      have h1 := hrow z i'
      rw [Finset.sum_eq_single j] at h1
      · have hE1 : Ew G lev (a i') (b j) = 1 := by
          unfold Ew kap; rw [hi', ite_eq_right (by omega), ite_eq_left (by omega)]; ring
        rw [hE1, hP.G_unit hi', ite_eq_left rfl] at h1
        simpa using h1
      · intro j' _ hne
        by_cases hj' : ∃ i'', b j' = a i''
        · obtain ⟨i'', hi''⟩ := hj'
          rw [hP.G_unit hi'', ite_eq_right]
          · ring
          · rintro rfl; exact hne (hP.binj (hi''.trans hi'.symm))
        · rw [hz' j' hj']; simp
      · intro h; exact absurd (mem_univ j) h
    exact re_zero h1
  · exact hz' j hj

/-! ## The block of a face -/

variable (p : ι → Prop) [DecidablePred p]

theorem Pair.block_ne_zeroC (hP : Pair T lev a b Gm) (hcov : Cov G) (hc : Cost G f m0 δ Δ) (hz : ∀ i, ¬ p i → ∀ j, p j → Gm i j = 0)
    {v0 : ℂ} (hv0 : v0 ≠ 0) :
    (ORIB.pw (Matrix.of fun i j : {i // p i} => (Gm i j : ℂ)) (fun i j => (Ew G lev (a i) (b j)).toNat) v0).det ≠ 0 := by
  have h := hP.det_ne_zeroC hcov hc hv0
  rw [Matrix.twoBlockTriangular_det _ p (fun i hi j hj => by rw [Matrix.of_apply, hz i hi j hj]; simp)] at h
  exact left_ne_zero_of_mul h

theorem Pair.block_sign (hP : Pair T lev a b Gm) (hcov : Cov G) (hc : Cost G f m0 δ Δ) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ)
    (hz : ∀ i, ¬ p i → ∀ j, p j → Gm i j = 0) {ϑ : ℝ} (hs : 0 < Real.sin ϑ) (hm : m0 < 2 * Real.cos ϑ) (hm0 : 0 < 2 * Real.cos ϑ) :
    0 < (Matrix.of fun i j : {i // p i} => Real.sin ((Ew G lev (a i) (b j)).toNat * ϑ) * Gm i j).det * (Matrix.of fun i j : {i // p i} => Gm i j).det := by
  let Bl : ℝ → ℝ → Matrix {i // p i} {i // p i} ℝ := fun m s => (Nm G lev a b Gm m s).toSquareBlockProp p
  have hne : ∀ m s, (Nm G lev a b Gm m s).det ≠ 0 → (Bl m s).det ≠ 0 := by
    intro m s h
    rw [Matrix.twoBlockTriangular_det _ p (fun i hi j hj => by unfold Nm; rw [Matrix.of_apply, hz i hi j hj, mul_zero])] at h
    exact left_ne_zero_of_mul h
  have hcont : ∀ m s : ℝ → ℝ, Continuous m → Continuous s → Continuous fun x => (Bl (m x) (s x)).det := by
    intro m s hm hs
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((brk_cont _).comp (hm.prodMk hs)).mul continuous_const
  have h1 : Bl 1 0 = Matrix.of fun i j : {i // p i} => Gm i j := by
    ext i j
    have hr := Ew_range (G := G) lev (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
    change brk 1 0 _ * Gm i j = Gm i j
    by_cases h : Ew G lev (a i) (b j) = 0
    · rw [hP.G_late (by omega) (Or.inl h), mul_zero]
    · rw [brk_one_zero _ (by omega), one_mul]
  have s1 := sign_const (hcont (fun x => x) (fun _ => 0) continuous_id continuous_const) (a := 1) (b := 2 * Real.cos ϑ) fun x hx => by
    refine hne _ _ (hP.det_ne_zero hcov hc Φ hΦ (Or.inr ⟨rfl, ?_⟩))
    rcases (Set.mem_uIcc.mp hx) with h | h
    · linarith [h.1]
    · linarith [h.1]
  have s2 := sign_const (hcont (fun _ => 2 * Real.cos ϑ) (fun x => x) continuous_const continuous_id) (a := 0) (b := 1) fun x hx => by
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact hne _ _ (hP.det_ne_zero hcov hc Φ hΦ (Or.inl ⟨hm, hx.1, hx.2⟩))
  have h2 : (Matrix.of fun i j : {i // p i} => Real.sin ((Ew G lev (a i) (b j)).toNat * ϑ) * Gm i j) = Real.sin ϑ • Bl (2 * Real.cos ϑ) 1 := by
    ext i j
    change _ = Real.sin ϑ * (brk _ _ _ * Gm i j)
    rw [← mul_assoc, brk_sin]; rfl
  have h3 : (Bl 1 0).det ≠ 0 := hne _ _ (hP.det_ne_zero hcov hc Φ hΦ (Or.inr ⟨rfl, one_ne_zero⟩))
  have h4 : SignType.sign (Bl (2 * Real.cos ϑ) 1).det = SignType.sign (Bl 1 0).det := by rw [← s2, ← s1]
  rw [h2, ← h1, Matrix.det_smul, mul_assoc]
  refine mul_pos (pow_pos hs _) ?_
  rw [← sign_eq_one_iff, sign_mul, h4, ← sign_mul, sign_eq_one_iff]
  exact mul_self_pos.2 h3

end Pair

end Gal

end SGAL

end PartE

section PartF

open Matrix Finset

namespace ORIF

open F1 F16 F74
open HXT41 (levIdx)
open F79 (rayOf winLift winSign elapsed)
open ORIB (zt pw pm)
open ORI (gL)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## 1. `V ⊗ ℂ = V × V` -/

section Cplx

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- the complex structure of `V ⊗ ℂ = V × V` (real part, imaginary part) -/
@[reducible] noncomputable def cMod (V : Type) [AddCommGroup V] [Module ℝ V] : Module ℂ (V × V) where
  smul z u := (z.re • u.1 - z.im • u.2, z.im • u.1 + z.re • u.2)
  one_smul u := by
    change ((1 : ℂ).re • u.1 - (1 : ℂ).im • u.2, (1 : ℂ).im • u.1 + (1 : ℂ).re • u.2) = u
    simp
  mul_smul z w u := by
    change ((z * w).re • u.1 - (z * w).im • u.2, (z * w).im • u.1 + (z * w).re • u.2) =
      (z.re • (w.re • u.1 - w.im • u.2) - z.im • (w.im • u.1 + w.re • u.2), z.im • (w.re • u.1 - w.im • u.2) + z.re • (w.im • u.1 + w.re • u.2))
    rw [Complex.mul_re, Complex.mul_im]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> module
  smul_zero z := by
    change (z.re • (0 : V) - z.im • (0 : V), z.im • (0 : V) + z.re • (0 : V)) = 0
    simp
  smul_add z u v := by
    change (z.re • (u.1 + v.1) - z.im • (u.2 + v.2), z.im • (u.1 + v.1) + z.re • (u.2 + v.2)) =
      ((z.re • u.1 - z.im • u.2) + (z.re • v.1 - z.im • v.2), (z.im • u.1 + z.re • u.2) + (z.im • v.1 + z.re • v.2))
    refine Prod.ext ?_ ?_ <;> dsimp only <;> module
  add_smul z w u := by
    change ((z + w).re • u.1 - (z + w).im • u.2, (z + w).im • u.1 + (z + w).re • u.2) =
      ((z.re • u.1 - z.im • u.2) + (w.re • u.1 - w.im • u.2), (z.im • u.1 + z.re • u.2) + (w.im • u.1 + w.re • u.2))
    rw [Complex.add_re, Complex.add_im]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> module
  zero_smul u := by
    change ((0 : ℂ).re • u.1 - (0 : ℂ).im • u.2, (0 : ℂ).im • u.1 + (0 : ℂ).re • u.2) = 0
    simp

attribute [local instance] cMod

theorem csmul (z : ℂ) (u : V × V) : z • u = (z.re • u.1 - z.im • u.2, z.im • u.1 + z.re • u.2) := rfl

theorem I_smul (u : V × V) : Complex.I • u = (-u.2, u.1) := by rw [csmul]; simp

theorem tower (V : Type) [AddCommGroup V] [Module ℝ V] : IsScalarTower ℝ ℂ (V × V) := ⟨fun r z u => by
  rw [csmul, csmul, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  refine Prod.ext ?_ ?_
  · dsimp only [Prod.smul_mk]; module
  · dsimp only [Prod.smul_mk]; module⟩

attribute [local instance] tower

theorem exp_ray (φ α : ℝ) (y : V) : Complex.exp ((φ : ℂ) * Complex.I) • rayOf α y = rayOf (φ + α) y := by
  rw [csmul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  unfold rayOf
  rw [Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

theorem ofReal_ray (r α : ℝ) (y : V) : (r : ℂ) • rayOf α y = rayOf α (r • y) := by
  rw [csmul, Complex.ofReal_re, Complex.ofReal_im]
  unfold rayOf
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

theorem ray_sum {ι : Type*} (s : Finset ι) (θ : ℝ) (v : ι → V) : rayOf θ (∑ i ∈ s, v i) = ∑ i ∈ s, rayOf θ (v i) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; exact Finset.smul_sum
  · rw [Prod.snd_sum]; exact Finset.smul_sum

/-- rays over an independent real family are independent over `ℂ` -/
theorem cli {ι : Type*} [Fintype ι] {v : ι → V} (hv : LinearIndependent ℝ v) (α : ι → ℝ) : LinearIndependent ℂ (fun i => rayOf (α i) (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d : ι → ℂ := fun i => c i * Complex.exp ((α i : ℂ) * Complex.I)
  have h1 : ∀ i, c i • rayOf (α i) (v i) = ((d i).re • v i, (d i).im • v i) := by
    intro i
    have h2 : rayOf (α i) (v i) = Complex.exp ((α i : ℂ) * Complex.I) • rayOf 0 (v i) := by rw [exp_ray, add_zero]
    rw [h2, smul_smul, csmul]; unfold rayOf; simp [d]
  simp only [h1] at hc
  have h3 := congrArg Prod.fst hc
  have h4 := congrArg Prod.snd hc
  rw [Prod.fst_sum] at h3
  rw [Prod.snd_sum] at h4
  intro i
  have h5 : d i = 0 := Complex.ext (Fintype.linearIndependent_iff.1 hv _ h3 i) (Fintype.linearIndependent_iff.1 hv _ h4 i)
  exact (mul_eq_zero.1 h5).resolve_right (Complex.exp_ne_zero _)

/-- two rays that agree have arguments that agree modulo `π` -/
theorem ray_phase {θ1 θ2 : ℝ} {y1 y2 : V} (h : rayOf θ1 y1 = rayOf θ2 y2) (h1 : y1 ≠ 0) : ∃ m : ℤ, (m : ℝ) * Real.pi = θ1 - θ2 := by
  have e1 : Real.cos θ1 • y1 = Real.cos θ2 • y2 := congrArg Prod.fst h
  have e2 : Real.sin θ1 • y1 = Real.sin θ2 • y2 := congrArg Prod.snd h
  have e3 : Real.sin (θ1 - θ2) • y1 = 0 := by
    rw [Real.sin_sub]
    calc (Real.sin θ1 * Real.cos θ2 - Real.cos θ1 * Real.sin θ2) • y1 = Real.cos θ2 • (Real.sin θ1 • y1) - Real.sin θ2 • (Real.cos θ1 • y1) := by module
      _ = 0 := by rw [e1, e2]; module
  exact Real.sin_eq_zero_iff.1 ((smul_eq_zero.1 e3).resolve_right h1)

end Cplx

/-! ## 2. The map `g = w z^n` -/

section Geo

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] cMod tower

theorem gL_ray (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) (α : ℝ) (y : B →₀ ℝ) :
    gL cs χ w n (rayOf α y) = rayOf ((n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) + α) (ρ cs w y) := by
  change LinearMap.prodMap (ρ cs w) (ρ cs w) (ROTCM.rotL B _ (rayOf α y)) = _
  rw [ROTCM.rotL_apply]
  unfold rayOf
  rw [Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ ?_
  · simp only [LinearMap.prodMap_apply, map_sub, map_smul]; module
  · simp only [LinearMap.prodMap_apply, map_add, map_smul]; module

/-- `g` as a complex linear map -/
noncomputable def gC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℂ] ((B →₀ ℝ) × (B →₀ ℝ)) where
  toFun := gL cs χ w n
  map_add' := map_add _
  map_smul' z u := by
    change LinearMap.prodMap (ρ cs w) (ρ cs w) (ROTCM.rotL B _ (z • u)) = z • LinearMap.prodMap (ρ cs w) (ρ cs w) (ROTCM.rotL B _ u)
    rw [ROTCM.rotL_apply, ROTCM.rotL_apply, csmul, csmul]
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.prodMap_apply, map_sub, map_add, map_smul]; module
    · simp only [LinearMap.prodMap_apply, map_sub, map_add, map_smul]; module

theorem gC_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) (u : (B →₀ ℝ) × (B →₀ ℝ)) : gC cs χ w n u = gL cs χ w n u := rfl

theorem exists_vmap (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) (n : ℕ) :
    ∃ Γ : XiVtx B → XiVtx B, (∀ c ∈ Xi cs χ ω k, c.image Γ ∈ Xi cs χ ω k) ∧
      (∀ c ∈ Xi cs χ ω k, ∀ a ∈ c, xiRay χ k (Γ a) = gL cs χ w n (xiRay χ k a)) ∧ ∀ a, (Γ a).half = if Odd n then !a.half else a.half := by
  have hZ : ∀ n : ℕ, (∀ c ∈ Xi cs χ ω k, c.image (FANZETA.Zv χ)^[n] ∈ Xi cs χ ω k) ∧
      (∀ c ∈ Xi cs χ ω k, ∀ a ∈ c, xiRay χ k ((FANZETA.Zv χ)^[n] a) = ROTCM.rotL B ((n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) (xiRay χ k a)) ∧
      ∀ a, ((FANZETA.Zv χ)^[n] a).half = if Odd n then !a.half else a.half := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun c hc => by simpa using hc, fun c hc a ha => ?_, fun a => by simp⟩
      rw [ROTCM.rotL_apply]; simp
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨fun c hc => ?_, fun c hc a ha => ?_, fun a => ?_⟩
      · rw [Function.iterate_succ', ← Finset.image_image]
        exact FANZETA.Xi_zeta cs hM χ hω k hk (h1 c hc)
      · have hmem : (FANZETA.Zv χ)^[n] a ∈ c.image (FANZETA.Zv χ)^[n] := Finset.mem_image_of_mem _ ha
        have hv := F74.Def.mem_verts_of_mem_Xi cs χ ω k (h1 c hc) hmem
        rw [Function.iterate_succ_apply', show (((n + 1 : ℕ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))) = Real.pi / ((χ.order : ℝ) + 2) + (n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) by push_cast; ring,
          ROTCM.rotL_add, ← h2 c hc a ha, ← FANZETA.zmul_eq]
        generalize (FANZETA.Zv χ)^[n] a = v at hv ⊢
        obtain ⟨b, v⟩ := v
        cases b
        · exact FANZETA.ray_true χ k v
        · exact FANZETA.ray_R0 cs χ k hk hv
      · rw [Function.iterate_succ_apply']
        have h4 : ∀ v : XiVtx B, (FANZETA.Zv χ v).half = !v.half := by
          rintro ⟨b, v⟩; cases b <;> rfl
        rw [h4, h3]
        by_cases hn : Odd n
        · rw [if_pos hn, if_neg (by rw [Nat.not_odd_iff_even]; exact hn.add_one), Bool.not_not]
        · rw [if_neg hn, if_pos (Nat.not_odd_iff_even.1 hn).add_one]
  obtain ⟨h1, h2, h3⟩ := hZ n
  refine ⟨ROTCM.liftXi (act cs w) ∘ (FANZETA.Zv χ)^[n], fun c hc => ?_, fun c hc a ha => ?_, fun a => h3 a⟩
  · rw [← Finset.image_image]; exact ROTCM.Xi_act cs χ ω k w (h1 c hc)
  · change xiRay χ k ⟨((FANZETA.Zv χ)^[n] a).half, act cs w ((FANZETA.Zv χ)^[n] a).vtx⟩ = _
    rw [F79.Rays.xiRay_act]
    change LinearMap.prodMap (ρ cs w) (ρ cs w) (xiRay χ k ((FANZETA.Zv χ)^[n] a)) = _
    rw [h2 c hc a ha]; simp [gL]

/-- for each member of a cluster there is an element of `W` that fixes the other labels and moves its own label -/
theorem dual_refl (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) :
    ∃ t : W, (∀ e ∈ C, e ≠ a → ρ cs t (xv χ e) = xv χ e) ∧ ρ cs t (xv χ a) ≠ xv χ a := by
  classical
  let q := HXT191.dualRoot cs χ C (χ.order + 1) a
  let cox : W := χ.prod true * χ.prod false
  let r : B →₀ ℝ := ρ cs cox⁻¹ q
  have hq : q ∈ roots cs := HXT191.dualRoot_mem_roots cs χ C hC _ a ha
  have hr : r ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs _ hq
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).1
  have hwl : ∀ e ∈ C, winLift χ (χ.order + 1) e = e := fun e he => by
    unfold winLift; rw [if_pos (HXT41.levIdx_spec cs hM χ (hsub he)).1]
  have hform : ∀ e ∈ C, F16.CoxeterMatrix.geometricForm M r (xv χ e) = if e = a then -(1 / 2) else 0 := by
    intro e he
    have h1 := HXT191.window_coeff_dualRoot cs χ (F84.Plugs.clusterFactor cs hM χ) (F84.Plugs.levOrth cs hM χ) (F84.Plugs.levPart cs hM χ) C hC (χ.order + 1) e
      (fun x => if x = e then 1 else 0) (by
        rw [Finset.sum_eq_single e]
        · rw [if_pos rfl, one_smul]; exact (hwl e he).symm
        · intro x _ hx; rw [if_neg hx, zero_smul]
        · intro h; exact absurd he h) a ha
    have h2 : F16.CoxeterMatrix.geometricForm M r (xv χ e) = F16.CoxeterMatrix.geometricForm M q (ρ cs cox (xv χ e)) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs cox r (xv χ e)]
      rw [show ρ cs cox r = q from F16.Glue.geometricRepresentation_apply_inv_apply cs cox q]
    rw [h2]
    have h3 : (if a = e then (1 : ℝ) else 0) = -(2 * F16.CoxeterMatrix.geometricForm M q (ρ cs cox (xv χ e))) := h1
    by_cases h : e = a
    · rw [if_pos h.symm] at h3; rw [if_pos h]; linarith
    · rw [if_neg (Ne.symm h)] at h3; rw [if_neg h]; linarith
  refine ⟨F16.rootRefl cs r, fun e he hne => ?_, fun h => ?_⟩
  · rw [F48.RootApi.rootRefl_apply cs hr, hform e he, if_neg hne]; simp
  · rw [F48.RootApi.rootRefl_apply cs hr, hform a ha, if_pos rfl] at h
    have h1 : r = 0 := by
      have h2 : xv χ a - (2 * (-(1 / 2 : ℝ))) • r = xv χ a + r := by module
      rw [h2] at h; exact left_eq_add.1 h.symm
    have h3 := F48.RootApi.geometricForm_root_self cs hr
    rw [h1] at h3; simp at h3

theorem pair_of (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : IsCluster χ (univ.image a)) (hD : IsCluster χ (univ.image a')) (Gm : Matrix B B ℝ)
    (hG : ∀ j, a' j = ∑ i, Gm i j • winLift χ (levIdx χ (a' j) + 1) (a i)) :
    SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (levIdx χ v : ℤ)) a a' Gm := by
  refine ⟨ha, ha', SGINST.base_of_cluster cs χ hM hC, SGINST.base_of_cluster cs χ hM hD, fun j => ?_⟩
  conv_lhs => rw [hG j]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold winLift
  by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
  · rw [if_pos h, if_pos (show (levIdx χ (a i) : ℤ) ≤ (levIdx χ (a' j) : ℤ) + 1 by exact_mod_cast h)]
  · rw [if_neg h, if_neg (show ¬ (levIdx χ (a i) : ℤ) ≤ (levIdx χ (a' j) : ℤ) + 1 by exact_mod_cast h), SGINST.deck_neg_one]

/-- the elapsed time as a natural number -/
noncomputable def Et (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (i j : B) : ℕ :=
  (SGAL.Gal.Ew (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (a i) (a' j)).toNat

/-- the coordinates of the real points of colour 2 -/
theorem pt_coord (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (a a' : B → B →₀ ℝ) (ha : Function.Injective a)
    (hC : IsCluster χ (univ.image a)) (hD : IsCluster χ (univ.image a')) (r : W) (hr : SheetAdj cs χ ω k (univ.image a) (univ.image a') r)
    (Gm : Matrix B B ℝ) (hG : ∀ j, a' j = ∑ i, Gm i j • winLift χ (levIdx χ (a' j) + 1) (a i)) (j : B) :
    ρ cs r (xv χ (a' j)) = ∑ i, (winSign χ (levIdx χ (a' j) + 1) (a i) * Gm i j) • xv χ (a i) := by
  have : Nonempty B := ⟨j⟩
  have hinv : ∀ i, Function.invFun a (a i) = i := Function.leftInverse_invFun ha
  have hmem : a' j ∈ univ.image a' := mem_image_of_mem a' (mem_univ j)
  have hpos : a' j ∈ aPos cs := HXT80.mem_aPos_of_isCluster hD hmem
  have h1 := HXT80.sheet_label cs χ ω k (F79.Base.spec cs hM χ) (F79.Base.levEq cs hM χ)
      (F79.Base.mixIff cs hM χ ω hω k hk) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
      (F79.Base.clusterSpans cs hM χ) (univ.image a) (univ.image a') hC hD r hr (a' j) hmem (levIdx χ (a' j))
      (F79.Base.spec cs hM χ hpos).1 (F79.Base.spec cs hM χ hpos).2
  rw [h1]
  have h2 := HXT77.labelY_window cs χ (F79.Base.spec cs hM χ) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ) (univ.image a) hC (a' j) (levIdx χ (a' j))
    (fun x => Gm (Function.invFun a x) j) (by rw [Finset.sum_image ha.injOn]; simp only [hinv]; exact hG j)
  rw [Finset.sum_image ha.injOn] at h2
  simp only [hinv] at h2
  exact h2

/-- the sign of the window is absorbed by the elapsed time: `ε z^(θ - k_a) = z^E` -/
theorem win_exp {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {x y : B →₀ ℝ} (hx : levIdx χ x < χ.order + 2)
    (hfar : ¬ (levIdx χ x : ℤ) < (levIdx χ y : ℤ) - χ.order) :
    ((winSign χ (levIdx χ y + 1) x : ℝ) : ℂ) * Complex.exp (((Real.pi * ((levIdx χ y : ℝ) + 1) / ((χ.order : ℝ) + 2) - Real.pi * (levIdx χ x : ℝ) / ((χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) =
      zt (χ.order + 2) ^ (SGAL.Gal.Ew (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) x y).toNat := by
  have hL : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  rw [ORIB.zt_pow]
  have hE : ∀ e : ℤ, 0 ≤ e → ((e.toNat : ℕ) : ℝ) = (e : ℝ) := fun e he => by exact_mod_cast Int.toNat_of_nonneg he
  by_cases h : levIdx χ x ≤ levIdx χ y + 1
  · have h1 : SGAL.Gal.Ew (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) x y = (levIdx χ y : ℤ) + 1 - levIdx χ x := by
      unfold SGAL.Gal.Ew SGAL.Gal.kap
      rw [if_neg (by rw [SGINST.gal_h]; exact hfar), if_pos (show (levIdx χ x : ℤ) ≤ (levIdx χ y : ℤ) + 1 by exact_mod_cast h)]; ring
    rw [h1, hE _ (by omega), winSign, if_pos h, Complex.ofReal_one, one_mul]
    congr 3; push_cast; field_simp
  · have h1 : SGAL.Gal.Ew (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) x y = (levIdx χ y : ℤ) + 1 - levIdx χ x + (χ.order + 2) := by
      unfold SGAL.Gal.Ew SGAL.Gal.kap
      rw [if_neg (by rw [SGINST.gal_h]; exact hfar), if_neg (show ¬ (levIdx χ x : ℤ) ≤ (levIdx χ y : ℤ) + 1 by exact_mod_cast h), SGINST.gal_h]; ring
    rw [h1, hE _ (by omega), winSign, if_neg h]
    have h2 : (((((levIdx χ y : ℤ) + 1 - levIdx χ x + (χ.order + 2) : ℤ) : ℝ) * (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((Real.pi * ((levIdx χ y : ℝ) + 1) / ((χ.order : ℝ) + 2) - Real.pi * (levIdx χ x : ℝ) / ((χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2; push_cast; field_simp
    rw [h2, Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring

theorem ray_coord (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (a a' : B → B →₀ ℝ) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hC : IsCluster χ (univ.image a)) (hD : IsCluster χ (univ.image a')) (u r : W) (hr : SheetAdj cs χ ω k (univ.image a) (univ.image a') r)
    (Gm : Matrix B B ℝ) (hG : ∀ j, a' j = ∑ i, Gm i j • winLift χ (levIdx χ (a' j) + 1) (a i)) (j : B) :
    xiRay χ k (F79.Kit.sheetVtx cs χ u r a a' (Sum.inr j)) =
      ∑ i, (zt (χ.order + 2) ^ Et cs hM χ a a' i j * (Gm i j : ℂ)) • xiRay χ k (F79.Kit.sheetVtx cs χ u r a a' (Sum.inl i)) := by
  have hP := pair_of cs hM χ a a' ha ha' hC hD Gm hG
  have hposC : ∀ i, a i ∈ aPos cs := fun i => HXT80.mem_aPos_of_isCluster hC (mem_image_of_mem a (mem_univ i))
  have hposD : ∀ j, a' j ∈ aPos cs := fun j => HXT80.mem_aPos_of_isCluster hD (mem_image_of_mem a' (mem_univ j))
  rw [F79.Kit.sheetVtx_inr, F79.Rays.xiRay_eq_rayOf, F79.Rays.xiAngle_of_isDecoration cs hM χ k hk true _ (hposD j)]
  have h1 : ρ cs (u * r) (xv χ (a' j)) = ∑ i, ρ cs u ((winSign χ (levIdx χ (a' j) + 1) (a i) * Gm i j) • xv χ (a i)) := by
    rw [ROTCM.rho_mul, pt_coord cs hM χ hω k hk a a' ha hC hD r hr Gm hG j, map_sum]
  change rayOf _ (ρ cs (u * r) (xv χ (a' j))) = _
  rw [h1, ray_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F79.Kit.sheetVtx_inl, F79.Rays.xiRay_eq_rayOf, F79.Rays.xiAngle_of_isDecoration cs hM χ k hk false _ (hposC i)]
  change rayOf _ (ρ cs u ((winSign χ (levIdx χ (a' j) + 1) (a i) * Gm i j) • xv χ (a i))) = _ • rayOf _ (ρ cs u (xv χ (a i)))
  by_cases hfar : (levIdx χ (a i) : ℤ) < (levIdx χ (a' j) : ℤ) - χ.order
  · rw [hP.G_far (i := i) (j := j) (by rw [SGINST.gal_h]; exact hfar)]
    have h0 : ∀ (θ : ℝ) (y : B →₀ ℝ), rayOf θ (ρ cs u ((0 : ℝ) • y)) = 0 := fun θ y => by unfold rayOf; rw [zero_smul, map_zero, smul_zero, smul_zero]; rfl
    rw [Complex.ofReal_zero, mul_zero, mul_zero, h0]
    symm
    rw [csmul]
    refine Prod.ext ?_ ?_ <;> simp
  · have h2 := win_exp hM χ (x := a i) (y := a' j) (by have := (HXT41.levIdx_spec cs hM χ (hposC i)).1; omega) hfar
    rw [Et, ← h2, map_smul, ← ofReal_ray, mul_right_comm, mul_smul, exp_ray, Complex.ofReal_mul]
    congr 2
    simp

end Geo

end ORIF

end PartF

section PartG

open Matrix Finset

namespace ORIG

open F1 F16 F74
open HXT41 (levIdx)
open F79 (rayOf winLift winSign elapsed)
open ORIB (zt pw pm)
open ORIF
open ORI (gL)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## 1. `K * K = P`; the span over `ℂ` -/

section Abs

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable {U : Type} [AddCommGroup U] [Module ℝ U] [Module ℂ U] [IsScalarTower ℝ ℂ U]

omit [Module ℝ U] [IsScalarTower ℝ ℂ U] in
theorem sq_eq_pm (g : U →ₗ[ℂ] U) (x : ι → U) (hx : LinearIndependent ℂ x) (s : Equiv.Perm ι) (hs : ∀ i, g (g (x i)) = x (s i))
    (K : Matrix ι ι ℂ) (hgx : ∀ j, g (x j) = ∑ i, K i j • x i) : K * K = pm s := by
  have h1 : ∀ j, ∑ i, (K * K) i j • x i = ∑ i, pm s i j • x i := by
    intro j
    have h2 : ∑ i, pm s i j • x i = x (s j) := by simp [pm]
    rw [h2, ← hs j, hgx j, map_sum]
    simp only [map_smul, hgx, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  ext i j
  have h3 : ∑ i, ((K * K) i j - pm s i j) • x i = 0 := by simp only [sub_smul, Finset.sum_sub_distrib, h1 j, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hx _ h3 i)

/-- coordinates of the points of `E` are constant on the orbits of `g` -/
theorem coord_inv (g : U →ₗ[ℂ] U) (x : ι → U) (hxg : LinearIndependent ℝ (Sum.elim x (fun i => g (x i)))) (s : Equiv.Perm ι) (hs : ∀ i, g (g (x i)) = x (s i))
    {u : U} (hu : g u = u) {l l' : ι → ℝ} (h : u = ∑ i, l i • x i + ∑ i, l' i • g (x i)) : l' = l ∧ ∀ i, l (s i) = l i := by
  have hgs : ∀ (f : ι → ℝ) (y : ι → U), g (∑ i, f i • y i) = ∑ i, f i • g (y i) := fun f y => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← ORID.ofReal_smul', map_smul, ORID.ofReal_smul']
  have h2 : g u = ∑ i, l' (s⁻¹ i) • x i + ∑ i, l i • g (x i) := by
    rw [h, map_add, hgs, hgs, add_comm]
    congr 1
    rw [← Equiv.sum_comp s (fun i => l' (s⁻¹ i) • x i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hs, ORID.inv_ap]
  rw [hu] at h2
  have h3 := Fintype.linearIndependent_iff.1 hxg (Sum.elim (l - fun i => l' (s⁻¹ i)) (l' - l)) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [show ∀ a b c d : U, a - b + (c - d) = (a + c) - (b + d) from fun a b c d => by abel, ← h, ← h2, sub_self])
  have h4 : ∀ i, l' i = l i := fun i => sub_eq_zero.1 (h3 (Sum.inr i))
  refine ⟨funext h4, fun i => ?_⟩
  have h5 : l (s i) = l' (s⁻¹ (s i)) := sub_eq_zero.1 (h3 (Sum.inl (s i)))
  rw [h5, ORID.inv_ap, h4]

theorem E_span (g : U →ₗ[ℂ] U) (x : ι → U) (hx : LinearIndependent ℂ x) (hxg : LinearIndependent ℝ (Sum.elim x (fun i => g (x i))))
    (s : Equiv.Perm ι) (hs : ∀ i, g (g (x i)) = x (s i))
    (E Em : Submodule ℝ U) (hE : ∀ u, u ∈ E ↔ g u = u) (hEm : ∀ u, u ∈ Em ↔ g u = -u)
    (hsp : ∀ u ∈ E, ∃ l l' : ι → ℝ, u = ∑ i, l i • x i + ∑ i, l' i • g (x i))
    (b : Module.Basis (κ ⊕ κ) ℝ E) (hb : ∀ i, (b (Sum.inr i) : U) = Complex.I • (b (Sum.inl i) : U))
    (b' : Module.Basis (κ ⊕ κ) ℝ Em) (hb' : ∀ i, (b' (Sum.inr i) : U) = Complex.I • (b' (Sum.inl i) : U)) :
    (∀ u ∈ E, u ∈ Submodule.span ℂ (Set.range x)) ∧ ∀ u ∈ Em, u ∈ Submodule.span ℂ (Set.range x) := by
  have hEf : ∀ u ∈ E, ∃ f : ι → ℝ, (∀ i, f (s i) = f i) ∧ u = ∑ i, f i • x i + ∑ i, f i • g (x i) := by
    intro u hu
    obtain ⟨l, l', h⟩ := hsp u hu
    obtain ⟨h1, h2⟩ := coord_inv g x hxg s hs ((hE u).1 hu) h
    exact ⟨l, h2, by rw [h1] at h; exact h⟩
  choose f hfs hfb using fun r => hEf (b r) (b r).2
  have hgs : ∀ {α : Type} [Fintype α] (f : α → ℝ) (y : α → U), g (∑ i, f i • y i) = ∑ i, f i • g (y i) := fun f y => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← ORID.ofReal_smul', map_smul, ORID.ofReal_smul']
  let y : κ ⊕ κ → U := fun r => ∑ i, f r i • x i
  have hyx : ∀ r, y r ∈ Submodule.span ℂ (Set.range x) := fun r =>
    Submodule.sum_mem _ fun i _ => by rw [← ORID.ofReal_smul']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hgg : ∀ r, g (g (y r)) = y r := fun r => by
    change g (g (∑ i, f r i • x i)) = ∑ i, f r i • x i
    rw [hgs, hgs, ← Equiv.sum_comp s (fun i => f r i • x i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hs, hfs]
  have hyb : ∀ r, (b r : U) = y r + g (y r) := fun r => by rw [hfb r]; simp only [y, hgs]
  have hyi : LinearIndependent ℂ y := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 : ∑ i, (∑ r, a r * (f r i : ℂ)) • x i = 0 := by
      rw [← ha]
      simp only [y, Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by rw [← ORID.ofReal_smul', smul_smul]
    have h1 := Fintype.linearIndependent_iff.1 hx _ h0
    have h2 : ∀ t : κ ⊕ κ → ℝ, (∀ i, ∑ r, t r * f r i = 0) → ∀ r, t r = 0 := by
      intro t ht
      have h4 : ∑ r, t r • y r = 0 := by
        simp only [y, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_smul, ht i, zero_smul]
      have h5 : ∑ r, t r • b r = 0 := Subtype.ext (by
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul, hyb, smul_add, Finset.sum_add_distrib]
        rw [← hgs, h4, map_zero, add_zero]; rfl)
      exact Fintype.linearIndependent_iff.1 b.linearIndependent t h5
    have h5 := h2 (fun r => (a r).re) fun i => by
      have := congrArg Complex.re (h1 i); simpa [Complex.re_sum] using this
    have h6 := h2 (fun r => (a r).im) fun i => by
      have := congrArg Complex.im (h1 i); simpa [Complex.im_sum] using this
    exact fun r => Complex.ext (h5 r) (h6 r)
  let v : κ ⊕ κ → U := Sum.elim (fun i => (b (Sum.inl i) : U)) (fun i => (b' (Sum.inl i) : U))
  have gen : ∀ {F : Submodule ℝ U} (β : Module.Basis (κ ⊕ κ) ℝ F) (_ : ∀ i, (β (Sum.inr i) : U) = Complex.I • (β (Sum.inl i) : U))
      (_ : ∀ i, (β (Sum.inl i) : U) ∈ Submodule.span ℂ (Set.range v)), ∀ u ∈ F, u ∈ Submodule.span ℂ (Set.range v) := by
    intro F β hβ hin u hu
    have h1 := congrArg Subtype.val (β.sum_repr ⟨u, hu⟩)
    rw [Submodule.coe_sum] at h1
    rw [show u = ((⟨u, hu⟩ : F) : U) from rfl, ← h1]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [Submodule.coe_smul, ← ORID.ofReal_smul']
    refine Submodule.smul_mem _ _ ?_
    rcases r with i | i
    · exact hin i
    · rw [hβ]; exact Submodule.smul_mem _ _ (hin i)
  have hEv := gen b hb (fun i => Submodule.subset_span ⟨Sum.inl i, rfl⟩)
  have hEmv := gen b' hb' (fun i => Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  have hyv : Submodule.span ℂ (Set.range y) ≤ Submodule.span ℂ (Set.range v) := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have h1 : y r - g (y r) ∈ Em := by rw [hEm, map_sub, hgg]; abel
    have h2 : y r = (1 / 2 : ℂ) • (b r : U) + (1 / 2 : ℂ) • (y r - g (y r)) := by rw [hyb]; module
    rw [h2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hEv _ (b r).2)) (Submodule.smul_mem _ _ (hEmv _ h1))
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have heq : Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range v) :=
    Submodule.eq_of_le_of_finrank_le hyv (by rw [finrank_span_eq_card hyi]; exact finrank_range_le_card v)
  have hle : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range x) := by
    rw [← heq, Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hyx r
  exact ⟨fun u hu => hle (hEv u hu), fun u hu => hle (hEmv u hu)⟩

end Abs

/-! ## 2. The smallest cone that holds the points of `E` in a cone -/

section Cone

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem image_mem (c : Finset ι) (G : ι → ι) (g : U →ₗ[ℝ] U) (hG : ∀ a ∈ c, ρ (G a) = g (ρ a)) {x : U} (hx : x ∈ coneOf ρ c) : g x ∈ coneOf ρ (c.image G) := by
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨fun b => ∑ a ∈ c.filter (fun a => G a = b), l a, fun b _ => Finset.sum_nonneg fun a ha => hl a (Finset.mem_filter.1 ha).1, ?_⟩
  rw [map_sum, ← Finset.sum_fiberwise_of_maps_to (g := G) (t := c.image G) (fun a ha => Finset.mem_image_of_mem _ ha)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
  rw [map_smul, ← hG a h1, h2]

/-- the smallest face `c0` of `c` with `cone c ∩ E ⊆ cone c0`; every symmetry of the fan that fixes `E` keeps `c0` -/
theorem exists_small (hF : IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {c : Finset ι} (hc : c ∈ Φ) (E : Submodule ℝ U) :
    ∃ c0 ∈ Φ, c0 ⊆ c ∧ (∀ x ∈ coneOf ρ c, x ∈ E → x ∈ coneOf ρ c0) ∧
      ∀ (G : ι → ι) (g : U →ₗ[ℝ] U), (∀ a ∈ c0, ρ (G a) = g (ρ a)) → c0.image G ∈ Φ → (∀ x ∈ E, g x = x) → c0.image G = c0 := by
  classical
  let P : Finset ι → Prop := fun t => ∀ x ∈ coneOf ρ c, x ∈ E → x ∈ coneOf ρ t
  obtain ⟨c0, h0, hmin⟩ := Finset.exists_min_image (c.powerset.filter P) Finset.card ⟨c, Finset.mem_filter.2 ⟨Finset.mem_powerset_self c, fun x hx _ => hx⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h0
  rw [Finset.mem_powerset] at h1
  have hc0 : c0 ∈ Φ := hF.1.2 c hc c0 h1
  refine ⟨c0, hc0, h1, h2, fun G g hG hGc hg => ?_⟩
  have h3 : P (c0 ∩ c0.image G) := by
    intro x hx hxE
    rw [← hF.2.2.2.1 c0 hc0 _ hGc]
    refine ⟨h2 x hx hxE, ?_⟩
    have := image_mem c0 G g hG (h2 x hx hxE)
    rwa [hg x hxE] at this
  have h4 := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.inter_subset_left.trans h1), h3⟩)
  have h5 : c0 ∩ c0.image G = c0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h4
  exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h5) Finset.card_image_le).symm

end Cone

end ORIG

end PartG

section PartH

open Matrix Finset

namespace ORIH

open F1 F16 F74
open HXT41 (levIdx)
open F79 (rayOf winLift winSign elapsed)
open F79.Kit (sheetVtx)
open ORIB (zt pw pm)
open ORIF ORIG
open ORI (gL)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] cMod tower

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem czero (u : (B →₀ ℝ) × (B →₀ ℝ)) : (0 : ℂ) • u = 0 := by
  rw [csmul]; refine Prod.ext ?_ ?_ <;> simp

/-- the data of a cone `c0` of the fan that `g = w z^n` maps to itself -/
structure Dat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (n : ℕ) (c0 : Finset (XiVtx B)) where
  ι : Type
  f : Fintype ι
  d : DecidableEq ι
  v : ι → B →₀ ℝ
  α : ι → ℝ
  a : ι → XiVtx B
  a' : ι → XiVtx B
  ha : ∀ i, (a i).half = false
  ha' : ∀ i, (a' i).half = true
  ainj : Function.Injective a
  ainj' : Function.Injective a'
  mem : ∀ x, x ∈ c0 ↔ (∃ i, a i = x) ∨ ∃ i, a' i = x
  s : Equiv.Perm ι
  hv : LinearIndependent ℝ v
  hx : ∀ i, xiRay χ k (a i) = rayOf (α i) (v i)
  hpt : ∀ i, (a i).vtx.pt = v i
  rinj : ∀ i j, (a i).vtx.root = (a j).vtx.root → i = j
  hg : ∀ i, xiRay χ k (a' i) = gL cs χ w n (xiRay χ k (a i))
  hgg : ∀ i, gL cs χ w n (gL cs χ w n (xiRay χ k (a i))) = xiRay χ k (a (s i))
  hxg : LinearIndependent ℝ (Sum.elim (fun i => xiRay χ k (a i)) (fun i => gC cs χ w n (xiRay χ k (a i))))
  K : Matrix ι ι ℂ
  hgx : ∀ j, gC cs χ w n (xiRay χ k (a j)) = ∑ i, K i j • xiRay χ k (a i)
  hpos : ∃ r : ℝ, 0 < r ∧ (K.map (starRingEnd ℂ) * K - pm s).det = (r : ℂ)
  hEC : ∀ u, gL cs χ w n u = u → u ∈ Submodule.span ℂ (Set.range fun i => xiRay χ k (a i))
  hEmC : ∀ u, gL cs χ w n u = -u → u ∈ Submodule.span ℂ (Set.range fun i => xiRay χ k (a i))
  fix : ∀ y : B →₀ ℝ, (∀ t : W, (∀ i, ρ cs t (v i) = v i) → ρ cs t y = y) → y ∈ Submodule.span ℝ (Set.range v)

theorem exists_dat {κ : Type} [Fintype κ] [DecidableEq κ] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) (n : ℕ) (hn : Odd n)
    (E Em : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (hE : ∀ u, u ∈ E ↔ gL cs χ w n u = u) (hEm : ∀ u, u ∈ Em ↔ gL cs χ w n u = -u)
    {c0 : Finset (XiVtx B)} (hc0 : c0 ∈ Xi cs χ ω k) (hsub : ∀ u ∈ E, u ∈ Submodule.span ℝ (coneOf (xiRay χ k) c0))
    (hsmall : ∀ (G : XiVtx B → XiVtx B) (g : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ))), (∀ a ∈ c0, xiRay χ k (G a) = g (xiRay χ k a)) →
      c0.image G ∈ Xi cs χ ω k → (∀ x ∈ E, g x = x) → c0.image G = c0)
    (b : Module.Basis (κ ⊕ κ) ℝ E) (hb : ∀ i, (b (Sum.inr i) : (B →₀ ℝ) × (B →₀ ℝ)) = Complex.I • (b (Sum.inl i) : (B →₀ ℝ) × (B →₀ ℝ)))
    (b' : Module.Basis (κ ⊕ κ) ℝ Em) (hb' : ∀ i, (b' (Sum.inr i) : (B →₀ ℝ) × (B →₀ ℝ)) = Complex.I • (b' (Sum.inl i) : (B →₀ ℝ) × (B →₀ ℝ))) :
    Nonempty (Dat cs χ k w n c0) := by
  classical
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  obtain ⟨Γ, hΓ1, hΓ2, hΓ3⟩ := exists_vmap cs hM χ hω k hk w n
  have hΓh : ∀ a, (Γ a).half = !a.half := fun a => by rw [hΓ3, if_pos hn]
  have hΓc : c0.image Γ = c0 := hsmall Γ (gL cs χ w n) (hΓ2 c0 hc0) (hΓ1 c0 hc0) (fun x hx => (hE x).1 hx)
  have hΓm : ∀ {x}, x ∈ c0 → Γ x ∈ c0 := fun {x} hx => by rw [← hΓc]; exact mem_image_of_mem _ hx
  have hΓi : Set.InjOn Γ (c0 : Set (XiVtx B)) := Finset.card_image_iff.1 (by rw [hΓc])
  -- a facet that contains `c0`
  obtain ⟨F, hF1, hF2⟩ := Finset.mem_biUnion.1 hc0
  rw [Finset.mem_powerset] at hF2
  have hFf : F ∈ facets (Xi cs χ ω k) := by rw [F76.facets_xi cs χ ω k]; exact hF1
  obtain ⟨e, e1, u, r, he, he1, hC, hC1, hr1, hFm⟩ := F79.Kit.exists_sheet_enum cs χ ω k hFf
  let p : B → Prop := fun i => sheetVtx cs χ u r e e1 (Sum.inl i) ∈ c0
  -- the partner of a colour-1 vertex
  have hpt : ∀ i : {i // p i}, ∃ j, sheetVtx cs χ u r e e1 (Sum.inr j) = Γ (sheetVtx cs χ u r e e1 (Sum.inl i.1)) := by
    rintro ⟨i, hi⟩
    obtain ⟨s, hs⟩ := (hFm _).1 (hF2 (hΓm hi))
    rcases s with j | j
    · have h1 := hΓh (sheetVtx cs χ u r e e1 (Sum.inl i))
      rw [← hs] at h1
      exact absurd (show false = !false from h1) (by decide)
    · exact ⟨j, hs⟩
  choose τ0 hτ0 using hpt
  have hinjV := F79.Kit.sheetVtx_injective cs χ u r e e1 he he1
  have hτi : Function.Injective τ0 := by
    intro i j hij
    have h1 := hτ0 i
    rw [hij, hτ0 j] at h1
    have h2 := hinjV (hΓi j.2 i.2 h1)
    exact Subtype.ext (Sum.inl_injective h2).symm
  let τ : Equiv.Perm B := (Equiv.ofInjective τ0 hτi).extendSubtype
  have hτ : ∀ i (hi : p i), τ i = τ0 ⟨i, hi⟩ := fun i hi => Equiv.extendSubtype_apply_of_mem (Equiv.ofInjective τ0 hτi) i hi
  let e' : B → B →₀ ℝ := e1 ∘ τ
  have he' : Function.Injective e' := he1.comp τ.injective
  have himg : univ.image e' = univ.image e1 := by
    ext x; simp only [mem_image, mem_univ, true_and, e', Function.comp]
    exact ⟨fun ⟨i, h⟩ => ⟨τ i, h⟩, fun ⟨i, h⟩ => ⟨τ.symm i, by rw [τ.apply_symm_apply]; exact h⟩⟩
  have hC' : IsCluster χ (univ.image e') := by rw [himg]; exact hC1
  have hr : SheetAdj cs χ ω k (univ.image e) (univ.image e') r := by rw [himg]; exact hr1
  let X : B → XiVtx B := fun i => sheetVtx cs χ u r e e' (Sum.inl i)
  let Y : B → XiVtx B := fun i => sheetVtx cs χ u r e e' (Sum.inr i)
  have hXF : ∀ x ∈ F, x.half = false → ∃ i, X i = x := by
    intro x hx hh
    obtain ⟨s, rfl⟩ := (hFm x).1 hx
    rcases s with i | j
    · exact ⟨i, rfl⟩
    · exact absurd (show true = false from hh) (by decide)
  have hYF : ∀ x ∈ F, x.half = true → ∃ i, Y i = x := by
    intro x hx hh
    obtain ⟨s, rfl⟩ := (hFm x).1 hx
    rcases s with i | j
    · exact absurd (show false = true from hh) (by decide)
    · refine ⟨τ.symm j, ?_⟩
      change sheetVtx cs χ u r e e1 (Sum.inr (τ (τ.symm j))) = _
      rw [τ.apply_symm_apply]
  have hXi : Function.Injective X := fun i j h => Sum.inl_injective (F79.Kit.sheetVtx_injective cs χ u r e e' he he' h)
  have hYi : Function.Injective Y := fun i j h => Sum.inr_injective (F79.Kit.sheetVtx_injective cs χ u r e e' he he' h)
  have hXY : ∀ i, p i → Y i = Γ (X i) := by
    intro i hi
    change sheetVtx cs χ u r e e1 (Sum.inr (τ i)) = _
    rw [hτ i hi, hτ0]; rfl
  have hYm : ∀ i, p i → Y i ∈ c0 := fun i hi => by rw [hXY i hi]; exact hΓm hi
  have hmem : ∀ x, x ∈ c0 ↔ (∃ i : {i // p i}, X i = x) ∨ ∃ i : {i // p i}, Y i = x := by
    intro x
    constructor
    · intro hx
      rcases hh : x.half with _ | _
      · obtain ⟨i, hi⟩ := hXF x (hF2 hx) hh
        exact Or.inl ⟨⟨i, by change X i ∈ c0; rw [hi]; exact hx⟩, hi⟩
      · have hx' := hx
        rw [← hΓc] at hx'
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
        have h1 := hΓh y
        rw [hh] at h1
        obtain ⟨i, hi⟩ := hXF y (hF2 hy) (by revert h1; cases y.half <;> simp)
        have hpi : p i := by change X i ∈ c0; rw [hi]; exact hy
        exact Or.inr ⟨⟨i, hpi⟩, by rw [hXY i hpi, hi]⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact i.2
      · exact hYm _ i.2
  -- the permutation of `g ^ 2`
  have hσ : ∀ i : {i // p i}, ∃ j : {i // p i}, X j = Γ (Y i) := by
    intro i
    have h1 := hΓm (hYm _ i.2)
    obtain ⟨j, hj⟩ := hXF _ (hF2 h1) (by rw [hΓh]; rfl)
    exact ⟨⟨j, by change X j ∈ c0; rw [hj]; exact h1⟩, hj⟩
  choose σ0 hσ0 using hσ
  have hσi : Function.Injective σ0 := by
    intro i j hij
    have h1 := hσ0 i
    rw [hij, hσ0 j] at h1
    exact Subtype.ext (hYi (hΓi (hYm _ j.2) (hYm _ i.2) h1)).symm
  let σ : Equiv.Perm {i // p i} := Equiv.ofBijective σ0 (Finite.injective_iff_bijective.1 hσi)
  have hrY : ∀ i : {i // p i}, xiRay χ k (Y i) = gL cs χ w n (xiRay χ k (X i)) := fun i => by rw [hXY _ i.2]; exact hΓ2 c0 hc0 _ i.2
  have hrX : ∀ i : {i // p i}, xiRay χ k (X (σ i)) = gL cs χ w n (xiRay χ k (Y i)) := fun i => by
    change xiRay χ k (X (σ0 i)) = _; rw [hσ0]; exact hΓ2 c0 hc0 _ (hYm _ i.2)
  -- the real points
  obtain ⟨lb, hlb⟩ := F79.Kit.exists_labelBasis cs hM χ e hC
  have hposC : ∀ i, e i ∈ aPos cs := fun i => HXT80.mem_aPos_of_isCluster hC (mem_image_of_mem e (mem_univ i))
  have hposC' : ∀ i, e' i ∈ aPos cs := fun i => HXT80.mem_aPos_of_isCluster hC' (mem_image_of_mem e' (mem_univ i))
  let vv : B → B →₀ ℝ := fun i => ρ cs u (xv χ (e i))
  have hvv : LinearIndependent ℝ vv := by
    have h1 := lb.linearIndependent.map' (ρ cs u) (LinearMap.ker_eq_bot.2 (F16.Glue.geometricRepresentation_apply_injective cs u))
    have h2 : (ρ cs u) ∘ lb = vv := funext fun i => by simp only [Function.comp, hlb, vv]
    rwa [h2] at h1
  let αα : B → ℝ := fun i => Real.pi * (levIdx χ (e i) : ℝ) / ((χ.order : ℝ) + 2)
  have hXr : ∀ i, xiRay χ k (X i) = rayOf (αα i) (vv i) := fun i => by
    change xiRay χ k ⟨false, ⟨e i, ρ cs u (xv χ (e i))⟩⟩ = _
    rw [F79.Rays.xiRay_eq_rayOf, F79.Rays.xiAngle_of_isDecoration cs hM χ k hk false _ (hposC i)]
    simp [αα, vv]
  have hYr : ∀ i, xiRay χ k (Y i) = rayOf (Real.pi * ((levIdx χ (e' i) : ℝ) + 1) / ((χ.order : ℝ) + 2)) (ρ cs (u * r) (xv χ (e' i))) := fun i => by
    change xiRay χ k ⟨true, ⟨e' i, ρ cs (u * r) (xv χ (e' i))⟩⟩ = _
    rw [F79.Rays.xiRay_eq_rayOf, F79.Rays.xiAngle_of_isDecoration cs hM χ k hk true _ (hposC' i)]
    simp
  let v : {i // p i} → B →₀ ℝ := fun i => vv i
  have hv : LinearIndependent ℝ v := hvv.comp _ Subtype.val_injective
  let x : {i // p i} → (B →₀ ℝ) × (B →₀ ℝ) := fun i => xiRay χ k (X i)
  have hxr : x = fun i : {i // p i} => rayOf (αα i) (v i) := funext fun i => hXr i
  have hx : LinearIndependent ℂ x := by rw [hxr]; exact cli hv _
  have hs : ∀ i, gC cs χ w n (gC cs χ w n (x i)) = x (σ i) := fun i => by
    rw [gC_apply, gC_apply]; change gL cs χ w n (gL cs χ w n (xiRay χ k (X i))) = xiRay χ k (X (σ i)); rw [hrX, hrY]
  have hxg : LinearIndependent ℝ (Sum.elim x (fun i => gC cs χ w n (x i))) := by
    let q : {i // p i} ⊕ {i // p i} → c0 := Sum.elim (fun i => ⟨X i, i.2⟩) (fun i => ⟨Y i, hYm _ i.2⟩)
    have hq : Function.Injective q := by
      rintro (i | i) (j | j) h
      · exact congrArg _ (Subtype.ext (hXi (congrArg Subtype.val h)))
      · exact absurd (congrArg (fun y : c0 => (y : XiVtx B).half) h) (show ¬ (false = true) by decide)
      · exact absurd (congrArg (fun y : c0 => (y : XiVtx B).half) h) (show ¬ (true = false) by decide)
      · exact congrArg _ (Subtype.ext (hYi (congrArg Subtype.val h)))
    have h1 := (hF.2.2.1 c0 hc0).comp q hq
    have h2 : (fun a : c0 => xiRay χ k (a : XiVtx B)) ∘ q = Sum.elim x (fun i => gC cs χ w n (x i)) := by
      funext i; rcases i with i | i
      · rfl
      · exact hrY i
    rwa [h2] at h1
  have hspc : ∀ y ∈ coneOf (xiRay χ k) c0, y ∈ Submodule.span ℝ (Set.range (Sum.elim x (fun i => gC cs χ w n (x i)))) := by
    rintro _ ⟨l, -, rfl⟩
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rcases (hmem a).1 ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, (hrY i).symm⟩
  have hsp : ∀ y ∈ E, ∃ l l' : {i // p i} → ℝ, y = ∑ i, l i • x i + ∑ i, l' i • gC cs χ w n (x i) := by
    intro y hy
    have h1 := (Submodule.span_le.2 hspc) (hsub y hy)
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    rw [Fintype.sum_sum_type] at hm
    exact ⟨fun i => m (Sum.inl i), fun i => m (Sum.inr i), hm.symm⟩
  obtain ⟨hEC, hEmC⟩ := E_span (gC cs χ w n) x hx hxg σ hs E Em hE hEm hsp b hb b' hb'
  -- an element of `W` that fixes the real points of colour 1 of `c0` fixes the cone
  have hstab : ∀ t : W, (∀ i, ρ cs t (v i) = v i) → ∀ i : {i // p i}, ρ cs t (ρ cs (u * r) (xv χ (e' i))) = ρ cs (u * r) (xv χ (e' i)) := by
    intro t ht i
    have hray : ∀ a : XiVtx B, xiRay χ k (ROTCM.liftXi (act cs t) a) = gL cs χ t 0 (xiRay χ k a) := fun a => by
      change xiRay χ k ⟨a.half, act cs t a.vtx⟩ = _
      rw [F79.Rays.xiRay_act]
      change LinearMap.prodMap (ρ cs t) (ρ cs t) _ = LinearMap.prodMap (ρ cs t) (ρ cs t) (ROTCM.rotL B _ _)
      rw [ROTCM.rotL_apply]; simp
    have hfx : ∀ y ∈ Submodule.span ℂ (Set.range x), gC cs χ t 0 y = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [hxr, gC_apply, gL_ray, ht]; simp
      | zero => exact map_zero _
      | add y z _ _ h1 h2 => rw [map_add, h1, h2]
      | smul c y _ h1 => rw [map_smul, h1]
    have h1 := hsmall (ROTCM.liftXi (act cs t)) (gL cs χ t 0) (fun a _ => hray a) (ROTCM.Xi_act cs χ ω k t hc0) (fun y hy => hfx y (hEC y hy))
    have h2 : ROTCM.liftXi (act cs t) (Y i) ∈ c0 := by rw [← h1]; exact mem_image_of_mem _ (hYm _ i.2)
    obtain ⟨j, hj⟩ := hYF _ (hF2 h2) rfl
    have h3 : e' j = e' i := congrArg (fun a : XiVtx B => a.vtx.root) hj
    have h4 := congrArg (fun a : XiVtx B => a.vtx.pt) hj
    rw [he' h3] at h4
    exact h4.symm
  -- the window matrix
  have hT77 : F79.HX77 := ⟨fun {_ _} _ {_} _ _ => HXT77.window_coeffs_exist, fun {_ _} _ {_} _ _ => HXT77.window_form⟩
  obtain ⟨Gm, hG⟩ := F79.Kit.exists_window hT77 cs hM χ e e' he hC
  have hP := pair_of cs hM χ e e' he he' hC hC' Gm hG
  have hdual : ∀ i : B, ∃ t : W, (∀ j, j ≠ i → ρ cs t (vv j) = vv j) ∧ ρ cs t (vv i) ≠ vv i := by
    intro i
    obtain ⟨t, h1, h2⟩ := dual_refl cs hM χ hC (mem_image_of_mem e (mem_univ i))
    have h3 : ∀ y, ρ cs (u * t * u⁻¹) (ρ cs u y) = ρ cs u (ρ cs t y) := fun y => by
      rw [ROTCM.rho_mul, ROTCM.rho_mul, F16.Glue.geometricRepresentation_inv_apply_apply]
    refine ⟨u * t * u⁻¹, fun j hj => ?_, fun h => ?_⟩
    · simp only [vv]; rw [h3, h1 _ (mem_image_of_mem e (mem_univ j)) (fun h => hj (he h))]
    · simp only [vv] at h; rw [h3] at h
      exact h2 (F16.Glue.geometricRepresentation_apply_injective cs u h)
  -- a combination of the `vv` that such an element fixes has the coefficient zero
  have hcoef : ∀ (m : B → ℝ) (i : B) (t : W), (∀ j, j ≠ i → ρ cs t (vv j) = vv j) → ρ cs t (vv i) ≠ vv i → ρ cs t (∑ j, m j • vv j) = ∑ j, m j • vv j → m i = 0 := by
    intro m i t h1 h2 h3
    rw [map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at h3
    · rw [map_smul, ← smul_sub] at h3
      exact (smul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)
    · intro j _ hj; rw [map_smul, h1 j hj, sub_self]
    · intro h; exact absurd (mem_univ i) h
  have hz : ∀ i, ¬ p i → ∀ j, p j → Gm i j = 0 := by
    intro i hi j hj
    obtain ⟨t, h1, h2⟩ := hdual i
    have h3 := hstab t (fun i' => h1 _ (fun h => hi (h ▸ i'.2))) ⟨j, hj⟩
    have h4 : ρ cs (u * r) (xv χ (e' j)) = ∑ i, (winSign χ (levIdx χ (e' j) + 1) (e i) * Gm i j) • vv i := by
      rw [ROTCM.rho_mul, pt_coord cs hM χ hω k hk e e' he hC hC' r hr Gm hG j, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    change ρ cs t (ρ cs (u * r) (xv χ (e' j))) = ρ cs (u * r) (xv χ (e' j)) at h3
    rw [h4] at h3
    have h5 := hcoef _ i t h1 h2 h3
    refine (mul_eq_zero.1 h5).resolve_left ?_
    unfold winSign; split_ifs <;> norm_num
  -- the matrix of `g`
  let Gb : Matrix {i // p i} {i // p i} ℝ := Matrix.of fun i j => Gm i j
  let Eb : {i // p i} → {i // p i} → ℕ := fun i j => Et cs hM χ e e' i j
  let K : Matrix {i // p i} {i // p i} ℂ := pw (Gb.map (fun x => (x : ℂ))) Eb (zt (χ.order + 2))
  have hgx : ∀ j, gC cs χ w n (x j) = ∑ i, K i j • x i := by
    intro j
    have h1 := ray_coord cs hM χ hω k hk e e' he he' hC hC' u r hr Gm hG j
    change xiRay χ k (Y j) = _ at h1
    rw [gC_apply]; change gL cs χ w n (xiRay χ k (X j)) = _
    rw [← hrY, h1, ← Finset.sum_filter_add_sum_filter_not univ p]
    rw [Finset.sum_eq_zero (s := univ.filter fun i => ¬ p i), add_zero]
    · exact (Finset.sum_subtype (univ.filter p) (by simp) _)
    · intro i hi
      rw [hz i (mem_filter.1 hi).2 j j.2, Complex.ofReal_zero, mul_zero]; exact czero _
  have hKK := sq_eq_pm (gC cs χ w n) x hx σ hs K hgx
  -- the times
  have hv0 : ∀ i, vv i ≠ 0 := fun i => hvv.ne_zero i
  have hw0 : ∀ (t : W) (y : B →₀ ℝ), y ≠ 0 → ρ cs t y ≠ 0 := fun t y hy h => hy (F16.Glue.geometricRepresentation_apply_injective cs t (by rw [h, map_zero]))
  have hy0 : ∀ i, ρ cs (u * r) (xv χ (e' i)) ≠ 0 := by
    intro i
    obtain ⟨lb', hlb'⟩ := F79.Kit.exists_labelBasis cs hM χ e' hC'
    refine hw0 _ _ ?_
    rw [← hlb']; exact lb'.ne_zero i
  have hLr : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  have t1 : ∀ i : {i // p i}, ∃ m : ℤ, (levIdx χ (e' i) : ℤ) + 1 = levIdx χ (e i) + n + m * (χ.order + 2) := by
    intro i
    have h1 := hrY i
    rw [hYr, hXr, gL_ray] at h1
    obtain ⟨m, hm⟩ := ray_phase h1 (hy0 i)
    refine ⟨m, ?_⟩
    simp only [αα] at hm
    have h2 : (levIdx χ (e' i) : ℝ) + 1 = levIdx χ (e i) + n + m * (χ.order + 2) := by
      have hpi := Real.pi_ne_zero
      field_simp at hm
      push_cast at hm
      linarith
    exact_mod_cast h2
  have t2 : ∀ i : {i // p i}, ∃ m : ℤ, (levIdx χ (e (σ i)) : ℤ) = levIdx χ (e' i) + 1 + n + m * (χ.order + 2) := by
    intro i
    have h1 := hrX i
    rw [hXr, hYr, gL_ray] at h1
    obtain ⟨m, hm⟩ := ray_phase h1 (hv0 _)
    refine ⟨m, ?_⟩
    simp only [αα] at hm
    have h2 : (levIdx χ (e (σ i)) : ℝ) = levIdx χ (e' i) + 1 + n + m * (χ.order + 2) := by
      have hpi := Real.pi_ne_zero
      field_simp at hm
      push_cast at hm
      linarith
    exact_mod_cast h2
  have hEr : ∀ i j : B, 0 ≤ SGAL.Gal.Ew (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (e i) (e' j) ∧
      SGAL.Gal.Ew (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (e i) (e' j) ≤ χ.order + 1 := fun i j =>
    SGAL.Gal.Ew_range (G := SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
  have hEt : ∀ i j : B, ∃ m : ℤ, (Et cs hM χ e e' i j : ℤ) = levIdx χ (e' j) + 1 - levIdx χ (e i) + m * (χ.order + 2) := by
    intro i j
    refine ⟨-SGAL.Gal.kap (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (e i) (e' j), ?_⟩
    rw [Et, Int.toNat_of_nonneg (hEr i j).1, SGAL.Gal.Ew, SGINST.gal_h]; ring
  have hEpos : ∀ i j : B, Gm i j ≠ 0 → 1 ≤ Et cs hM χ e e' i j := by
    intro i j h
    by_contra h0
    have h1 := (hEr i j).1
    have h2 : SGAL.Gal.Ew (SGINST.gal cs χ hM) (fun v => (levIdx χ v : ℤ)) (e i) (e' j) = 0 := by unfold Et at h0; omega
    exact h (hP.G_late (by omega) (Or.inl h2))
  have hEle : ∀ i j : B, Et cs hM χ e e' i j ≤ χ.order + 1 := fun i j => by have := hEr i j; unfold Et; omega
  have hEE : ∀ i j : {i // p i}, Gb j i ≠ 0 → Gb (σ i) j ≠ 0 → Eb j i + Eb (σ i) j = χ.order + 2 := by
    intro i j h1 h2
    obtain ⟨m1, e1⟩ := hEt j i
    obtain ⟨m2, e2⟩ := hEt (σ i) j
    obtain ⟨m3, e3⟩ := t1 j
    obtain ⟨m4, e4⟩ := t2 i
    have a1 : 1 ≤ Eb j i := hEpos _ _ h1
    have a2 : 1 ≤ Eb (σ i) j := hEpos _ _ h2
    have a3 : Eb j i ≤ χ.order + 1 := hEle j i
    have a4 : Eb (σ i) j ≤ χ.order + 1 := hEle (σ i) j
    have h3 : ((Eb j i + Eb (σ i) j : ℕ) : ℤ) = (m1 + m2 + m3 - m4) * (χ.order + 2) := by
      push_cast
      change (Et cs hM χ e e' j i : ℤ) + (Et cs hM χ e e' (σ i) j : ℤ) = _
      rw [e1, e2]; linear_combination e3 - e4
    have h4 : (0 : ℤ) < (m1 + m2 + m3 - m4) * (χ.order + 2) := by rw [← h3]; exact_mod_cast (by omega : 0 < Eb j i + Eb (σ i) j)
    have h5 : (m1 + m2 + m3 - m4) * ((χ.order : ℤ) + 2) < 2 * (χ.order + 2) := by rw [← h3]; exact_mod_cast (by omega : Eb j i + Eb (σ i) j < 2 * (χ.order + 2))
    have h6 : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
    have h7 : 0 < m1 + m2 + m3 - m4 := (mul_pos_iff_of_pos_right h6).1 h4
    have h8 : m1 + m2 + m3 - m4 < 2 := lt_of_mul_lt_mul_right h5 h6.le
    have h9 : m1 + m2 + m3 - m4 = 1 := by omega
    rw [h9, one_mul] at h3
    exact_mod_cast h3

  obtain ⟨pv, δ, Δ, hcost⟩ := SGINST.clock cs χ hM
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have hcov := SGINST.cov cs χ hM
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi ?_)
    push_cast; linarith
  have hcos : 0 < 2 * Real.cos (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) := by
    have : 0 < Real.cos (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 < Real.pi / ((χ.order + 2 : ℕ) : ℝ) := by positivity
        linarith
      · exact div_lt_div_of_pos_left hpi (by norm_num) (by push_cast; linarith)
    linarith
  have hm0 : 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < 2 * Real.cos (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / ((χ.order + 2 : ℕ) : ℝ)) (y := Real.pi / ((χ.order : ℝ) + 1)) (by positivity)
      (div_le_self hpi.le (by linarith)) (div_lt_div_of_pos_left hpi (by positivity) (by push_cast; linarith))
    linarith
  have hposdet := ORIB.posdet σ (L := χ.order + 2) (by omega) Gb Eb hKK hEE
    (fun v0 hv0 => hP.block_ne_zeroC p hcov hcost hz hv0)
    (hP.block_sign p hcov hcost Φ hΦ hz hsin hm0 hcos)
  refine ⟨⟨{i // p i}, inferInstance, inferInstance, v, fun i => αα i, fun i => X i, fun i => Y i, fun _ => rfl, fun _ => rfl,
    hXi.comp Subtype.val_injective, hYi.comp Subtype.val_injective, hmem, σ, hv, fun i => hXr i, fun _ => rfl, fun i j h => Subtype.ext (he h), hrY, fun i => by rw [← hrY, ← hrX], hxg, K, hgx, hposdet,
    fun u hu => hEC u ((hE u).2 hu), fun u hu => hEmC u ((hEm u).2 hu), ?_⟩⟩
  -- the common fixed space
  intro y hy
  have hNe : Nonempty B := hM.1
  let lbu : Module.Basis B ℝ (B →₀ ℝ) := Module.Basis.mk hvv (by
    have h1 : ⊤ = Submodule.span ℝ (Set.range vv) := (hvv.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_finsupp_self])).symm
    exact h1.le)
  have hlbu : ∀ i, lbu i = vv i := fun i => Module.Basis.mk_apply _ _ i
  have h1 : y = ∑ i, lbu.repr y i • vv i := by
    conv_lhs => rw [← lbu.sum_repr y]
    exact Finset.sum_congr rfl fun i _ => by rw [hlbu]
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : p i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · obtain ⟨t, h2, h3⟩ := hdual i
    have h4 := hy t (fun j => h2 _ (fun h => hi (h ▸ j.2)))
    rw [h1] at h4
    rw [hcoef _ i t h2 h3 h4, zero_smul]; exact Submodule.zero_mem _

end ORIH

end PartH

section PartI

open Matrix Finset Polynomial

namespace ORII

open ORIB ORIC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the matrix `C` and its complex conjugate: `det (t - C) det (t - C~) = det (t - C) det (t + C)` -/
theorem char_mul (K P : Matrix ι ι ℂ) (hKK : K * K = P) (hreal : P.map (starRingEnd ℂ) = P) (hne : (K.map (starRingEnd ℂ) - K).det ≠ 0) (t : ℂ) :
    (t • (1 : Matrix ι ι ℂ) - K).det * (t • (1 : Matrix ι ι ℂ) - K.map (starRingEnd ℂ)).det = (t • (1 : Matrix ι ι ℂ) - K).det * (t • (1 : Matrix ι ι ℂ) - -K).det := by
  set Kb := K.map (starRingEnd ℂ) with hKb
  have hKKb : Kb * Kb = P := by
    have := congrArg (fun X : Matrix ι ι ℂ => X.map (starRingEnd ℂ)) hKK
    simpa only [Matrix.map_mul, hreal] using this
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks 1 K 1 Kb
  let N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks (t • 1) (-P) (-1) (t • 1)
  have hS : S.det ≠ 0 := by
    change (fromBlocks 1 K 1 Kb).det ≠ 0
    rw [det_fromBlocks_one₁₁, one_mul]; exact hne
  have h1 : fromBlocks (t • 1 - K) 0 0 (t • 1 - Kb) * S = S * N := by
    simp only [S, N, fromBlocks_multiply]
    congr 1
    · simp; abel
    · simp only [Matrix.zero_mul, add_zero, one_mul, sub_mul, hKK, smul_mul_assoc, mul_smul_comm, mul_one]; abel
    · simp; abel
    · simp only [Matrix.zero_mul, zero_add, one_mul, sub_mul, hKKb, smul_mul_assoc, mul_smul_comm, mul_one]; abel
  have h2 : N.det = ((t * t) • (1 : Matrix ι ι ℂ) - P).det := by
    have h3 : fromBlocks 1 (t • (1 : Matrix ι ι ℂ)) 0 1 * N = fromBlocks 0 ((t * t) • (1 : Matrix ι ι ℂ) - P) (-1) (t • 1) := by
      simp only [N, fromBlocks_multiply]
      congr 1
      · simp
      · simp only [one_mul, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]; abel
      · simp
      · simp
    have h4 := congrArg Matrix.det h3
    rw [Matrix.det_mul, det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, one_mul, det_zero₁₁, Matrix.det_neg, Matrix.det_one, mul_one] at h4
    rw [h4, mul_left_comm, ← mul_pow]; norm_num
  have h5 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, det_fromBlocks_zero₂₁, mul_comm S.det] at h5
  rw [mul_right_cancel₀ hS h5, h2, ← Matrix.det_mul]
  congr 1
  rw [sub_mul, mul_sub, mul_sub, ← hKK]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul, mul_neg, smul_neg]
  abel

theorem eval_char (K : Matrix ι ι ℂ) (t : ℂ) : K.charpoly.eval t = (t • (1 : Matrix ι ι ℂ) - K).det := by
  rw [Matrix.eval_charpoly]; congr 2; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- the characteristic polynomials of `C~` and `-C` are equal -/
theorem char_conj (K P : Matrix ι ι ℂ) (hKK : K * K = P) (hreal : P.map (starRingEnd ℂ) = P) (hne : (K.map (starRingEnd ℂ) - K).det ≠ 0) :
    (K.map (starRingEnd ℂ)).charpoly = (-K).charpoly := by
  refine mul_left_cancel₀ K.charpoly_monic.ne_zero (Polynomial.funext fun t => ?_)
  rw [eval_mul, eval_mul, eval_char, eval_char, eval_char]
  exact char_mul K P hKK hreal hne t

theorem char_smul (A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) : (c • A).charpoly = A.charpoly.scaleRoots c := by
  refine Polynomial.funext fun t => ?_
  have h : t = c * (t / c) := by field_simp
  rw [h, Polynomial.scaleRoots_eval_mul, Matrix.charpoly_natDegree_eq_dim, eval_char, eval_char, ← Matrix.det_smul]
  congr 1
  rw [smul_sub, smul_smul]

theorem roots_smul (A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) : (c • A).charpoly.roots = A.charpoly.roots.map (fun x => c * x) := by
  rw [char_smul A hc, Polynomial.roots_scaleRoots _ (isUnit_iff_ne_zero.2 hc)]

/-- the multiset of the eigenvalues is closed under `λ ↦ -conj λ` -/
theorem roots_closed (K P : Matrix ι ι ℂ) (hKK : K * K = P) (hreal : P.map (starRingEnd ℂ) = P) (hne : (K.map (starRingEnd ℂ) - K).det ≠ 0) :
    K.charpoly.roots.map (fun x => -(starRingEnd ℂ x)) = K.charpoly.roots := by
  have h1 := congrArg Polynomial.roots (char_conj K P hKK hreal hne)
  rw [show -K = (-1 : ℂ) • K by simp, roots_smul K (by norm_num), show K.map (starRingEnd ℂ) = K.map ⇑(starRingEnd ℂ) from rfl, Matrix.charpoly_map,
    (IsAlgClosed.splits K.charpoly).roots_map] at h1
  have h2 := congrArg (Multiset.map fun x : ℂ => -x) h1
  rw [Multiset.map_map, Multiset.map_map] at h2
  have h3 : ((fun x : ℂ => -x) ∘ fun x => (-1 : ℂ) * x) = id := by funext x; simp
  rw [h3, Multiset.map_id] at h2
  exact h2

/-- `C = Δ⁻¹ (c A) Δ` with a real matrix `A` and `Δ = diag (e^(i α))` -/
theorem roots_real (K : Matrix ι ι ℂ) (A : Matrix ι ι ℝ) (α : ι → ℝ) (θ : ℝ)
    (h : ∀ i j, K i j = (A i j : ℂ) * Complex.exp (((θ + α j - α i : ℝ) : ℂ) * Complex.I)) :
    K.charpoly.roots = (A.charpoly.map Complex.ofRealHom).roots.map (fun x => Complex.exp ((θ : ℂ) * Complex.I) * x) := by
  let D : (Matrix ι ι ℂ)ˣ := ⟨Matrix.diagonal fun i => Complex.exp ((-(α i) : ℂ) * Complex.I), Matrix.diagonal fun i => Complex.exp ((α i : ℂ) * Complex.I),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring⟩
  have h1 : K = D.val * (Complex.exp ((θ : ℂ) * Complex.I) • A.map Complex.ofRealHom) * (D⁻¹).val := by
    ext i j
    change K i j = (Matrix.diagonal (fun i => Complex.exp ((-(α i) : ℂ) * Complex.I)) * (Complex.exp ((θ : ℂ) * Complex.I) • A.map Complex.ofRealHom) *
      Matrix.diagonal (fun i => Complex.exp ((α i : ℂ) * Complex.I))) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [show ((θ + α j - α i : ℝ) : ℂ) * Complex.I = (-(α i) : ℂ) * Complex.I + (θ : ℂ) * Complex.I + (α j : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_add]
    simp only [Complex.ofRealHom_eq_coe]; ring
  have h2 : K.charpoly = (Complex.exp ((θ : ℂ) * Complex.I) • A.map Complex.ofRealHom).charpoly := by
    conv_lhs => rw [h1]
    rw [Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj D _
  rw [h2, roots_smul _ (Complex.exp_ne_zero _), Matrix.charpoly_map]

end ORII

end PartI

section PartJ

/-! Part J: the map `D`, complex bases, ORI-ALL. -/

open Matrix Finset

namespace ORI

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

open ORIF ORIG ORIH
open F79 (rayOf)
open ORIB (pm)

attribute [local instance] cMod tower

section Pf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem J_eq (u : (B →₀ ℝ) × (B →₀ ℝ)) : J u = Complex.I • u := (I_smul u).symm

theorem mem_Ep (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) (u : (B →₀ ℝ) × (B →₀ ℝ)) : u ∈ Ep cs χ w n ↔ gL cs χ w n u = u := by
  rw [Ep, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

theorem mem_En (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) (u : (B →₀ ℝ) × (B →₀ ℝ)) : u ∈ En cs χ w n ↔ gL cs χ w n u = -u := by
  rw [En, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg]

theorem fan (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) :=
  SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk

/-! ### The map `D` -/

theorem restr {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {r : ι → U} {c t : Finset ι} (hI : LinearIndependent ℝ fun a : c => r (a : ι)) (ht : t ⊆ c)
    {l m : ι → ℝ} (h : ∑ a ∈ c, l a • r a = ∑ a ∈ t, m a • r a) : ∀ a ∈ c, l a = if a ∈ t then m a else 0 := by
  intro a ha
  refine ROTCM.eq_of hI (g := fun a => if a ∈ t then m a else 0) ?_ ha
  rw [h]
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ht]

theorem restr_sum {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {r : ι → U} {c t : Finset ι} (hI : LinearIndependent ℝ fun a : c => r (a : ι)) (ht : t ⊆ c)
    {l m : ι → ℝ} (h : ∑ a ∈ c, l a • r a = ∑ a ∈ t, m a • r a) (q : ι → Bool) :
    ∑ a ∈ c, (if q a then -(l a) else l a) • r a = ∑ a ∈ t, (if q a then -(m a) else m a) • r a := by
  have h1 := restr hI ht h
  rw [← Finset.sum_subset ht (f := fun a => (if q a then -(l a) else l a) • r a)]
  · exact Finset.sum_congr rfl fun a ha => by rw [h1 a (ht ha), if_pos ha]
  · intro a ha hat; rw [h1 a ha, if_neg hat]; simp

theorem exists_D (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) : ∃! D, IsD cs χ ω k D := by
  classical
  have hF := fan cs hM χ hω k hk
  choose C hC l hl hu using fun u : (B →₀ ℝ) × (B →₀ ℝ) => hF.2.2.2.2 u trivial
  refine ⟨fun u => ∑ a ∈ C u, (if a.half then -(l u a) else l u a) • xiRay χ k a, ?_, ?_⟩
  · intro c hc m hm
    set u := ∑ a ∈ c, m a • xiRay χ k a with hudef
    have h1 : u ∈ coneOf (xiRay χ k) (C u ∩ c) := by
      rw [← hF.2.2.2.1 _ (hC u) _ hc]
      exact ⟨⟨l u, hl u, hu u⟩, ⟨m, hm, hudef⟩⟩
    obtain ⟨m', -, hm'⟩ := h1
    change ∑ a ∈ C u, (if a.half then -(l u a) else l u a) • xiRay χ k a = _
    rw [restr_sum (hF.2.2.1 _ (hC u)) Finset.inter_subset_left ((hu u).symm.trans hm') (fun a => a.half),
      restr_sum (hF.2.2.1 _ hc) Finset.inter_subset_right (hudef.symm.trans hm') (fun a => a.half)]
  · intro D hD
    funext u
    have h1 := hD (C u) (hC u) (l u) (hl u)
    rw [← hu u] at h1
    exact h1

/-! ### Complex bases -/

theorem exists_cbasis (F : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (hJ : ∀ u ∈ F, J u ∈ F) :
    ∃ e : ℕ, Module.finrank ℝ F = 2 * e ∧ ∃ b : Module.Basis (Fin e ⊕ Fin e) ℝ F, IsCBasis b := by
  let F' : Submodule ℂ ((B →₀ ℝ) × (B →₀ ℝ)) :=
    { carrier := F
      add_mem' := fun h1 h2 => F.add_mem h1 h2
      zero_mem' := F.zero_mem
      smul_mem' := fun z u hu => by
        have h1 : z • u = z.re • u + z.im • J u := by rw [csmul, J]; refine Prod.ext ?_ ?_ <;> simp <;> module
        rw [h1]; exact F.add_mem (F.smul_mem _ hu) (F.smul_mem _ (hJ u hu)) }
  have : FiniteDimensional ℂ ((B →₀ ℝ) × (B →₀ ℝ)) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : Module.Free ℂ F' := Module.Free.of_divisionRing ℂ F'
  let β := Module.finBasis ℂ F'
  let L : F' ≃ₗ[ℝ] F := { toFun := fun u => ⟨u, u.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, invFun := fun u => ⟨u, u.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let q : Fin 2 × Fin (Module.finrank ℂ F') ≃ Fin (Module.finrank ℂ F') ⊕ Fin (Module.finrank ℂ F') :=
    (Equiv.prodCongr finTwoEquiv (Equiv.refl _)).trans (Equiv.boolProdEquivSum _)
  let b : Module.Basis (Fin (Module.finrank ℂ F') ⊕ Fin (Module.finrank ℂ F')) ℝ F := ((Complex.basisOneI.smulTower β).reindex q).map L
  refine ⟨Module.finrank ℂ F', ?_, b, fun i => ?_⟩
  · rw [Module.finrank_eq_card_basis b]; simp; ring
  · have h1 : ∀ s, (b s : (B →₀ ℝ) × (B →₀ ℝ)) = Complex.basisOneI (q.symm s).1 • (β (q.symm s).2 : (B →₀ ℝ) × (B →₀ ℝ)) := fun s => by
      simp only [b, Module.Basis.map_apply, Module.Basis.reindex_apply, Module.Basis.smulTower_apply]; rfl
    have h2 : q.symm (Sum.inl i) = (0, i) := by rw [Equiv.symm_apply_eq]; rfl
    have h3 : q.symm (Sum.inr i) = (1, i) := by rw [Equiv.symm_apply_eq]; rfl
    rw [h1, h1, h2, h3, J_eq]; simp

theorem J_Ep (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) : ∀ u ∈ Ep cs χ w n, J u ∈ Ep cs χ w n := fun u hu => by
  rw [mem_Ep] at hu ⊢
  rw [J_eq, ← gC_apply, map_smul, gC_apply, hu]

theorem J_En (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (n : ℤ) : ∀ u ∈ En cs χ w n, J u ∈ En cs χ w n := fun u hu => by
  rw [mem_En] at hu ⊢
  rw [J_eq, ← gC_apply, map_smul, gC_apply, hu, smul_neg]

/-- an odd integer exponent can be replaced by an odd natural number -/
theorem to_nat (cs : CoxeterSystem M W) (χ : Bicolouring cs) {n : ℤ} (hn : Odd n) : ∃ m : ℕ, Odd m ∧ (∀ w, gL cs χ w n = gL cs χ w (m : ℤ)) ∧
    Complex.exp ((((n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I) = Complex.exp (((((m : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I) := by
  have hL : (0 : ℤ) < 2 * (χ.order + 2) := by positivity
  have h0 := Int.emod_nonneg n hL.ne'
  have h1 := Int.emod_add_mul_ediv n (2 * (χ.order + 2))
  set q := n / (2 * (χ.order + 2)) with hq
  refine ⟨(n % (2 * (χ.order + 2))).toNat, ?_, ?_⟩
  · have h2 : (((n % (2 * (χ.order + 2))).toNat : ℕ) : ℤ) = n % (2 * (χ.order + 2)) := Int.toNat_of_nonneg h0
    have h3 : Odd (n % (2 * ((χ.order : ℤ) + 2))) := by
      obtain ⟨j, hj⟩ := hn
      exact ⟨j - (χ.order + 2) * q, by linear_combination h1 + hj⟩
    rw [← h2] at h3; exact_mod_cast h3
  · have h2 : ((((n % (2 * (χ.order + 2))).toNat : ℕ) : ℤ) : ℝ) = (n : ℝ) - 2 * ((χ.order : ℝ) + 2) * q := by
      rw [Int.toNat_of_nonneg h0]
      have h3 : (n % (2 * ((χ.order : ℤ) + 2))) = n - 2 * (χ.order + 2) * q := by linear_combination h1
      rw [h3]; push_cast; ring
    have hLr : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
    have h4 : (n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = ((((n % (2 * (χ.order + 2))).toNat : ℕ) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) + q * (2 * Real.pi) := by
      rw [h2]; field_simp; ring
    refine ⟨fun w => ?_, ?_⟩
    · refine LinearMap.ext fun u => ?_
      change LinearMap.prodMap (ρ cs w) (ρ cs w) (ROTCM.rotL B _ u) = LinearMap.prodMap (ρ cs w) (ρ cs w) (ROTCM.rotL B _ u)
      rw [ROTCM.rotL_apply, ROTCM.rotL_apply, h4, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rw [h4]
      rw [show (((((((n % (2 * (χ.order + 2))).toNat : ℕ) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) + q * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I =
        ((((((n % (2 * (χ.order + 2))).toNat : ℕ) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I + q * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### ORI-ALL -/

theorem sum_c0 {cs : CoxeterSystem M W} {χ : Bicolouring cs} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {w : W} {n : ℕ} {c0 : Finset (XiVtx B)} (d : Dat cs χ k w n c0)
    {A : Type} [AddCommMonoid A] (F : XiVtx B → A) : letI := d.f; ∑ a ∈ c0, F a = ∑ i, F (d.a i) + ∑ i, F (d.a' i) := by
  classical
  let _ := d.f
  have h1 : c0 = univ.image d.a ∪ univ.image d.a' := by
    ext x; rw [d.mem]; simp
  have h2 : Disjoint (univ.image d.a) (univ.image d.a') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, hj⟩ := mem_image.1 hx'
    have := congrArg XiVtx.half hj
    rw [d.ha, d.ha'] at this
    exact absurd this (by decide)
  refine (Finset.sum_congr h1 fun _ _ => rfl).trans ?_
  rw [Finset.sum_union h2, Finset.sum_image d.ainj.injOn, Finset.sum_image d.ainj'.injOn]

set_option maxHeartbeats 1600000 in
theorem ori (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {D : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)} (hD : IsD cs χ ω k D)
    (w : W) (n : ℕ) (hn : Odd n) (e : ℕ) {E Em : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))} (hE : ∀ u, u ∈ E ↔ gL cs χ w n u = u) (hEm : ∀ u, u ∈ Em ↔ gL cs χ w n u = -u)
    (b : Module.Basis (Fin e ⊕ Fin e) ℝ E) (b' : Module.Basis (Fin e ⊕ Fin e) ℝ Em) (hb : IsCBasis b) (hb' : IsCBasis b') {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k)
    (hspan : Submodule.span ℝ (coneOf (xiRay χ k) c ∩ (E : Set ((B →₀ ℝ) × (B →₀ ℝ)))) = E) :
    ∃ T : E →ₗ[ℝ] Em, (∀ T' : E →ₗ[ℝ] Em, (∀ u : E, (u : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) c → (T' u : (B →₀ ℝ) × (B →₀ ℝ)) = D u) ↔ T' = T) ∧
      SignType.sign (LinearMap.toMatrix b b' T).det = (-1) ^ e := by
  classical
  have hF := fan cs hM χ hω k hk
  obtain ⟨c0, hc0, -, hin, hsmall⟩ := exists_small hF hc E
  have hsub : ∀ u ∈ E, u ∈ Submodule.span ℝ (coneOf (xiRay χ k) c0) := fun u hu => by
    rw [← hspan] at hu
    exact Submodule.span_mono (show coneOf (xiRay χ k) c ∩ (E : Set ((B →₀ ℝ) × (B →₀ ℝ))) ⊆ coneOf (xiRay χ k) c0 from fun y hy => hin y hy.1 hy.2) hu
  obtain ⟨d⟩ := exists_dat cs hM χ hω k hk w n hn E Em hE hEm hc0 hsub hsmall b (fun i => (hb i).trans (J_eq _)) b' (fun i => (hb' i).trans (J_eq _))
  let _ := d.f
  let _ := d.d
  let x : d.ι → (B →₀ ℝ) × (B →₀ ℝ) := fun i => xiRay χ k (d.a i)
  let g := gC cs χ w n
  have hx : LinearIndependent ℂ x := by
    have : x = fun i => rayOf (d.α i) (d.v i) := funext d.hx
    rw [this]; exact cli d.hv _
  have hxg : LinearIndependent ℝ (Sum.elim x (fun i => g (x i))) := d.hxg
  have hs : ∀ i, g (g (x i)) = x (d.s i) := d.hgg
  -- the points of the cone and of its span
  let S0 := Submodule.span ℝ (Set.range (Sum.elim x (fun i => g (x i))))
  have hES : E ≤ S0 := by
    intro u hu
    refine (Submodule.span_le.2 ?_) (hsub u hu)
    rintro _ ⟨l, -, rfl⟩
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rcases (d.mem a).1 ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, (d.hg i).symm⟩
  have hsp : ∀ u ∈ E, ∃ l l' : d.ι → ℝ, u = ∑ i, l i • x i + ∑ i, l' i • g (x i) := by
    intro y hy
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hES hy)
    rw [Fintype.sum_sum_type] at hm
    exact ⟨fun i => m (Sum.inl i), fun i => m (Sum.inr i), hm.symm⟩
  let β := Module.Basis.span hxg
  have hβ : ∀ i, (β i : (B →₀ ℝ) × (B →₀ ℝ)) = Sum.elim x (fun i => g (x i)) i := fun i => congrArg Subtype.val (Module.Basis.span_apply hxg i)
  let D0 : S0 →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) := β.constr ℝ (Sum.elim x (fun i => -g (x i)))
  have hD0 : ∀ (u : S0) (l l' : d.ι → ℝ), (u : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ i, l i • x i + ∑ i, l' i • g (x i) → D0 u = ∑ i, l i • x i - ∑ i, l' i • g (x i) := by
    intro u l l' h
    have h1 : u = ∑ i, l i • β (Sum.inl i) + ∑ i, l' i • β (Sum.inr i) := by
      apply Subtype.ext
      rw [h, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul, hβ, Sum.elim_inl, Sum.elim_inr]
    rw [h1, map_add, map_sum, map_sum]
    simp only [map_smul, D0, Module.Basis.constr_basis, Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hgs : ∀ (f : d.ι → ℝ) (y : d.ι → (B →₀ ℝ) × (B →₀ ℝ)), g (∑ i, f i • y i) = ∑ i, f i • g (y i) := fun f y => by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (gL cs χ w n).map_smul (f i) (y i)
  have hmem : ∀ u : E, D0 (Submodule.inclusion hES u) ∈ Em := by
    intro u
    obtain ⟨l, l', h⟩ := hsp u u.2
    obtain ⟨h1, h2⟩ := coord_inv g x hxg d.s hs ((hE u).1 u.2) h
    rw [hD0 (Submodule.inclusion hES u) l l' h, h1, hEm]
    change g _ = _
    rw [map_sub, hgs, hgs]
    have h3 : ∑ i, l i • g (g (x i)) = ∑ i, l i • x i := by
      rw [← Equiv.sum_comp d.s (fun i => l i • x i)]
      exact Finset.sum_congr rfl fun i _ => by rw [hs, h2]
    rw [h3, neg_sub]
  let T : E →ₗ[ℝ] Em := LinearMap.codRestrict Em (D0 ∘ₗ Submodule.inclusion hES) hmem
  have hT : ∀ (u : E) (l l' : d.ι → ℝ), (u : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ i, l i • x i + ∑ i, l' i • g (x i) →
      (T u : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ i, l i • x i - ∑ i, l' i • g (x i) := fun u l l' h => hD0 (Submodule.inclusion hES u) l l' h
  have hag : ∀ u : E, (u : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) c → (T u : (B →₀ ℝ) × (B →₀ ℝ)) = D u := by
    intro u hu
    obtain ⟨l, hl, h⟩ := hin u hu u.2
    have h1 := hD c0 hc0 l hl
    rw [← h, sum_c0 d] at h1
    rw [h1]
    have h2 := h
    rw [sum_c0 d] at h2
    have hg : ∀ i, xiRay χ k (d.a' i) = g (x i) := d.hg
    simp only [hg] at h2
    rw [hT u _ _ h2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [d.ha]; rfl
    · exact Finset.sum_congr rfl fun i _ => by rw [d.ha', if_pos rfl, hg]; exact (neg_smul (l (d.a' i)) (gL cs χ w n (xiRay χ k (d.a i)))).symm
  refine ⟨T, fun T' => ⟨fun h => ?_, fun h => h ▸ hag⟩, ?_⟩
  · let S : Set E := {u | (u : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) c}
    have hS : Submodule.span ℝ S = ⊤ := by
      apply Submodule.map_injective_of_injective E.injective_subtype
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      have h2 : E.subtype '' S = coneOf (xiRay χ k) c ∩ (E : Set ((B →₀ ℝ) × (B →₀ ℝ))) := by
        ext y
        exact ⟨fun ⟨u, hu, hy⟩ => hy ▸ ⟨hu, u.2⟩, fun hy => ⟨⟨y, hy.2⟩, hy.1, rfl⟩⟩
      rw [h2]; exact hspan
    exact LinearMap.ext_on hS fun u hu => Subtype.ext ((h u hu).trans (hag u hu).symm)
  · have h := ORID.sign_core g x hx hxg d.s hs d.K d.hgx d.hpos E Em hE hEm hsp b (fun i => (hb i).trans (J_eq _)) b' (fun i => (hb' i).trans (J_eq _)) T hT
    rw [Fintype.card_fin] at h
    rcases Nat.even_or_odd e with he | he
    · rw [he.neg_one_pow, one_mul] at h; rw [he.neg_one_pow, sign_pos h]
    · rw [he.neg_one_pow] at h; rw [he.neg_one_pow, sign_neg (by linarith)]

end Pf

end ORI

end PartJ

section PartK

open Matrix Finset

namespace ORI

open F1 F16 F74
open ORIF ORIG ORIH
open F79 (rayOf)
open ORIB (pm)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] cMod tower
attribute [local instance] freeSub

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-! ### A maximal cone of the fan on `E` exists -/

theorem exists_max (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) :
    ∃ c ∈ Xi cs χ ω k, Submodule.span ℝ (coneOf (xiRay χ k) c ∩ (E : Set ((B →₀ ℝ) × (B →₀ ℝ)))) = E := by
  have hF := fan cs hM χ hω k hk
  let p : {c // c ∈ Xi cs χ ω k} → Subspace ℝ E := fun c => Submodule.span ℝ {u : E | (u : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) c.1}
  have hp : ⋃ c, (p c : Set E) = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    obtain ⟨c, hc, hu⟩ := hF.2.2.2.2 (u : (B →₀ ℝ) × (B →₀ ℝ)) trivial
    exact Set.mem_iUnion.2 ⟨⟨c, hc⟩, Submodule.subset_span hu⟩
  obtain ⟨⟨c, hc⟩, h1⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (k := ℝ) (E := E) (p := p) hp
  refine ⟨c, hc, ?_⟩
  have h2 : E.subtype '' {u : E | (u : (B →₀ ℝ) × (B →₀ ℝ)) ∈ coneOf (xiRay χ k) c} = coneOf (xiRay χ k) c ∩ (E : Set ((B →₀ ℝ) × (B →₀ ℝ))) := by
    ext y
    exact ⟨fun ⟨u, hu, hy⟩ => hy ▸ ⟨hu, u.2⟩, fun hy => ⟨⟨y, hy.2⟩, hy.1, rfl⟩⟩
  have h3 := congrArg (Submodule.map E.subtype) h1
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, h2] at h3
  exact h3

theorem mem_flat (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) (y : B →₀ ℝ) :
    y ∈ flat cs z ↔ ∀ t, (ρ cs t z.1 = z.1 ∧ ρ cs t z.2 = z.2) → ρ cs t y = y := by
  simp [flat, ROTCM.fixSet, Submodule.mem_iInf, sub_eq_zero]

theorem gL_zero (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : gL cs χ t 0 z = (ρ cs t z.1, ρ cs t z.2) := by
  change LinearMap.prodMap (ρ cs t) (ρ cs t) (ROTCM.rotL B _ z) = _
  rw [ROTCM.rotL_apply]; simp

theorem lift_ray (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (t : W) (a : XiVtx B) :
    xiRay χ k (ROTCM.liftXi (act cs t) a) = gL cs χ t 0 (xiRay χ k a) := by
  change xiRay χ k ⟨a.half, act cs t a.vtx⟩ = _
  rw [F79.Rays.xiRay_act]
  change LinearMap.prodMap (ρ cs t) (ρ cs t) _ = LinearMap.prodMap (ρ cs t) (ρ cs t) (ROTCM.rotL B _ _)
  rw [ROTCM.rotL_apply]; simp

theorem lift_inv (cs : CoxeterSystem M W) (t : W) (a : XiVtx B) : ROTCM.liftXi (act cs t⁻¹) (ROTCM.liftXi (act cs t) a) = a := by
  rcases a with ⟨h, r, p⟩
  change (⟨h, ⟨r, ρ cs t⁻¹ (ρ cs t p)⟩⟩ : XiVtx B) = _
  rw [F16.Glue.geometricRepresentation_inv_apply_apply]

/-- an element of `W` that fixes a point in the open cone of `c` maps `c` to itself -/
theorem open_stab (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {l : XiVtx B → ℝ} (hl : ∀ a ∈ c, 0 < l a)
    (t : W) (ht : gL cs χ t 0 (∑ a ∈ c, l a • xiRay χ k a) = ∑ a ∈ c, l a • xiRay χ k a) : ∀ a ∈ c, ∃ b ∈ c, ROTCM.liftXi (act cs t) b = a := by
  classical
  have hF := fan cs hM χ hω k hk
  have hc' := ROTCM.Xi_act cs χ ω k t hc
  have hinj : Function.Injective (ROTCM.liftXi (act cs t)) := Function.LeftInverse.injective (lift_inv cs t)
  have h1 : (∑ a ∈ c, l a • xiRay χ k a) ∈ coneOf (xiRay χ k) (c.image (ROTCM.liftXi (act cs t))) := by
    refine ⟨fun b => l (ROTCM.liftXi (act cs t⁻¹) b), ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      dsimp only
      rw [lift_inv]; exact (hl a ha).le
    · rw [Finset.sum_image hinj.injOn, ← ht, map_sum]
      exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [lift_inv, lift_ray, map_smul]
  have h2 : (∑ a ∈ c, l a • xiRay χ k a) ∈ coneOf (xiRay χ k) (c ∩ c.image (ROTCM.liftXi (act cs t))) := by
    rw [← hF.2.2.2.1 _ hc _ hc']
    exact ⟨⟨l, fun a ha => (hl a ha).le, rfl⟩, h1⟩
  obtain ⟨m, -, hm⟩ := h2
  have h3 := restr (hF.2.2.1 _ hc) Finset.inter_subset_left hm
  intro a ha
  by_contra h4
  have h5 := h3 a ha
  rw [if_neg (fun h => h4 (by simpa using mem_image.1 (mem_inter.1 h).2))] at h5
  exact (hl a ha).ne' h5

theorem smul_prod (M' : Submodule ℝ (B →₀ ℝ)) (z : ℂ) {u : (B →₀ ℝ) × (B →₀ ℝ)} (hu : u ∈ M'.prod M') : z • u ∈ M'.prod M' := by
  rw [Submodule.mem_prod] at hu ⊢
  rw [csmul]
  exact ⟨M'.sub_mem (M'.smul_mem _ hu.1) (M'.smul_mem _ hu.2), M'.add_mem (M'.smul_mem _ hu.1) (M'.smul_mem _ hu.2)⟩

theorem span_prod (M' : Submodule ℝ (B →₀ ℝ)) {ι : Type} {x : ι → (B →₀ ℝ) × (B →₀ ℝ)} (hx : ∀ i, x i ∈ M'.prod M') :
    ∀ u ∈ Submodule.span ℂ (Set.range x), u ∈ M'.prod M' := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
  | zero => exact Submodule.zero_mem _
  | add y z _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul z y _ h1 => exact smul_prod M' z h1

theorem ray_prod {M' : Submodule ℝ (B →₀ ℝ)} {α : ℝ} {y : B →₀ ℝ} : rayOf α y ∈ M'.prod M' ↔ y ∈ M' := by
  rw [Submodule.mem_prod]
  constructor
  · rintro ⟨h1, h2⟩
    change Real.cos α • y ∈ M' at h1
    change Real.sin α • y ∈ M' at h2
    have h3 : y = Real.cos α • (Real.cos α • y) + Real.sin α • (Real.sin α • y) := by
      rw [smul_smul, smul_smul, ← add_smul, ← pow_two, ← pow_two, Real.cos_sq_add_sin_sq, one_smul]
    rw [h3]; exact M'.add_mem (M'.smul_mem _ h1) (M'.smul_mem _ h2)
  · exact fun h => ⟨M'.smul_mem _ h, M'.smul_mem _ h⟩

set_option maxHeartbeats 1600000 in
theorem flatcone (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (w : W) (n : ℕ) (hn : Odd n) (e : ℕ) {E Em : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))} (hE : ∀ u, u ∈ E ↔ gL cs χ w n u = u) (hEm : ∀ u, u ∈ Em ↔ gL cs χ w n u = -u)
    (b : Module.Basis (Fin e ⊕ Fin e) ℝ E) (b' : Module.Basis (Fin e ⊕ Fin e) ℝ Em) (hb : IsCBasis b) (hb' : IsCBasis b') {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k)
    {l : XiVtx B → ℝ} (hl : ∀ a ∈ c, 0 < l a) (hxE : (∑ a ∈ c, l a • xiRay χ k a) ∈ E)
    (hspan : Submodule.span ℝ (coneOf (xiRay χ k) c ∩ (E : Set ((B →₀ ℝ) × (B →₀ ℝ)))) = E) :
    let M' := flat cs (∑ a ∈ c, l a • xiRay χ k a)
    ((∀ a ∈ c, xiRay χ k a ∈ M'.prod M') ∧ (c.filter fun a => a.half = false).card = Module.finrank ℝ M' ∧
      (c.filter fun a => a.half = true).card = Module.finrank ℝ M') ∧
    (E ≤ M'.prod M' ∧ Em ≤ M'.prod M') ∧
    ∃ h : ∀ y ∈ M', ρ cs w y ∈ M', (eig cs χ w n M' h).map (fun x => -(starRingEnd ℂ x)) = eig cs χ w n M' h := by
  classical
  intro M'
  have hF := fan cs hM χ hω k hk
  obtain ⟨c0, hc0, hcc, hin, hsmall⟩ := exists_small hF hc E
  have hcc' : c0 = c := by
    refine Finset.Subset.antisymm hcc fun a ha => ?_
    obtain ⟨m, -, hm⟩ := hin _ ⟨l, fun a ha => (hl a ha).le, rfl⟩ hxE
    have h1 := restr (hF.2.2.1 _ hc) hcc hm a ha
    by_contra h2
    rw [if_neg h2] at h1
    exact (hl a ha).ne' h1
  subst hcc'
  have hsub : ∀ u ∈ E, u ∈ Submodule.span ℝ (coneOf (xiRay χ k) c0) := fun u hu => by
    rw [← hspan] at hu
    exact Submodule.span_mono Set.inter_subset_left hu
  obtain ⟨d⟩ := exists_dat cs hM χ hω k hk w n hn E Em hE hEm hc0 hsub hsmall b (fun i => (hb i).trans (J_eq _)) b' (fun i => (hb' i).trans (J_eq _))
  let _ := d.f
  let _ := d.d
  let z := ∑ a ∈ c0, l a • xiRay χ k a
  let x : d.ι → (B →₀ ℝ) × (B →₀ ℝ) := fun i => xiRay χ k (d.a i)
  have hx : LinearIndependent ℂ x := by
    have : x = fun i => rayOf (d.α i) (d.v i) := funext d.hx
    rw [this]; exact cli d.hv _
  -- the elements that fix the point fix the real points of colour 1
  have hst : ∀ t : W, gL cs χ t 0 z = z → ∀ i, ρ cs t (d.v i) = d.v i := by
    intro t ht i
    obtain ⟨y, hy, h1⟩ := open_stab cs hM χ hω k hk hc hl t ht (d.a i) ((d.mem _).2 (Or.inl ⟨i, rfl⟩))
    have h2 : y.half = false := by rw [← d.ha i, ← h1]; rfl
    have h3 : y.vtx.root = (d.a i).vtx.root := by rw [← h1]; rfl
    rcases (d.mem y).1 hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h4 := d.rinj j i h3
      subst h4
      have h5 := congrArg (fun a : XiVtx B => a.vtx.pt) h1
      change ρ cs t (d.a j).vtx.pt = (d.a j).vtx.pt at h5
      rwa [d.hpt] at h5
    · rw [d.ha'] at h2; exact absurd h2 (by decide)
  have hM' : M' = Submodule.span ℝ (Set.range d.v) := by
    apply le_antisymm
    · intro y hy
      refine d.fix y fun t ht => (mem_flat cs z y).1 hy t ?_
      have hfx : ∀ y ∈ Submodule.span ℂ (Set.range x), gC cs χ t 0 y = y := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          change gL cs χ t 0 (xiRay χ k (d.a j)) = xiRay χ k (d.a j)
          rw [d.hx, gL_ray, ht]; simp
        | zero => exact map_zero _
        | add y z _ _ h1 h2 => rw [map_add, h1, h2]
        | smul c y _ h1 => rw [map_smul, h1]
      have h1 := hfx z (d.hEC z ((hE z).1 hxE))
      rw [gC_apply, gL_zero] at h1
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine (mem_flat cs z _).2 fun t ht => hst t ?_ i
      rw [gL_zero, ht.1, ht.2]
  have hvM : ∀ i, d.v i ∈ M' := fun i => by rw [hM']; exact Submodule.subset_span ⟨i, rfl⟩
  have hxP : ∀ i, x i ∈ M'.prod M' := fun i => by
    change xiRay χ k (d.a i) ∈ _; rw [d.hx]; exact ray_prod.2 (hvM i)
  have hCP := span_prod M' hxP
  have hgP : ∀ i, gL cs χ w n (x i) ∈ M'.prod M' := fun i => hCP _ (by
    rw [← gC_apply]; change gC cs χ w n (xiRay χ k (d.a i)) ∈ _
    rw [d.hgx]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hfr : Module.finrank ℝ M' = Fintype.card d.ι := by rw [hM']; exact finrank_span_eq_card d.hv
  have hrng : ∀ a ∈ c0, xiRay χ k a ∈ M'.prod M' := by
    intro a ha
    rcases (d.mem a).1 ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hxP i
    · rw [d.hg]; exact hgP i
  have hwv : ∀ i, ρ cs w (d.v i) ∈ M' := fun i => by
    have h1 := hgP i
    change gL cs χ w n (xiRay χ k (d.a i)) ∈ _ at h1
    rw [d.hx, gL_ray] at h1
    exact ray_prod.1 h1
  have hw : ∀ y ∈ M', ρ cs w y ∈ M' := by
    have h1 : Submodule.span ℝ (Set.range d.v) ≤ M'.comap (ρ cs w) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hwv i
    intro y hy
    rw [hM'] at hy
    exact h1 hy
  refine ⟨⟨hrng, ?_, ?_⟩, ⟨fun u hu => hCP u (d.hEC u ((hE u).1 hu)), fun u hu => hCP u (d.hEmC u ((hEm u).1 hu))⟩, hw, ?_⟩
  · have h1 : (c0.filter fun a => a.half = false) = univ.image d.a := by
      ext y; rw [mem_filter, d.mem, mem_image]
      constructor
      · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, h⟩
        · exact ⟨i, mem_univ _, rfl⟩
        · rw [d.ha'] at h; exact absurd h (by decide)
      · rintro ⟨i, -, rfl⟩; exact ⟨Or.inl ⟨i, rfl⟩, d.ha i⟩
    rw [h1, Finset.card_image_of_injective _ d.ainj, hfr, Finset.card_univ]
  · have h1 : (c0.filter fun a => a.half = true) = univ.image d.a' := by
      ext y; rw [mem_filter, d.mem, mem_image]
      constructor
      · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, h⟩
        · rw [d.ha] at h; exact absurd h (by decide)
        · exact ⟨i, mem_univ _, rfl⟩
      · rintro ⟨i, -, rfl⟩; exact ⟨Or.inr ⟨i, rfl⟩, d.ha' i⟩
    rw [h1, Finset.card_image_of_injective _ d.ainj', hfr, Finset.card_univ]
  -- the eigenvalues
  · let v' : d.ι → M' := fun i => ⟨d.v i, hvM i⟩
    have hli : LinearIndependent ℝ v' := LinearIndependent.of_comp M'.subtype d.hv
    have htop : ⊤ ≤ Submodule.span ℝ (Set.range v') := by
      refine (Submodule.map_injective_of_injective M'.injective_subtype ?_).ge
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      exact hM'.symm
    let vb : Module.Basis d.ι ℝ M' := Module.Basis.mk hli htop
    have hvb : ∀ i, (vb i : B →₀ ℝ) = d.v i := fun i => congrArg Subtype.val (Module.Basis.mk_apply hli htop i)
    let f : M' →ₗ[ℝ] M' := (ρ cs w).restrict hw
    let A : Matrix d.ι d.ι ℝ := LinearMap.toMatrix vb vb f
    have hA : ∀ j, ρ cs w (d.v j) = ∑ i, A i j • d.v i := by
      intro j
      have h1 := vb.sum_repr (f (vb j))
      have h2 := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h2
      have h3 : ((f (vb j) : M') : B →₀ ℝ) = ρ cs w (d.v j) := by rw [← hvb]; rfl
      rw [← h3, ← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : A i j = vb.repr (f (vb j)) i := LinearMap.toMatrix_apply vb vb f i j
      rw [Submodule.coe_smul, hvb, h4]
    let θ : ℝ := ((n : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2))
    have hK : ∀ i j, d.K i j = (A i j : ℂ) * Complex.exp (((θ + d.α j - d.α i : ℝ) : ℂ) * Complex.I) := by
      intro i j
      have h1 : ∑ i, d.K i j • x i = ∑ i, ((A i j : ℂ) * Complex.exp (((θ + d.α j - d.α i : ℝ) : ℂ) * Complex.I)) • x i := by
        rw [← d.hgx j, gC_apply, d.hx, gL_ray, hA, ray_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = _ • xiRay χ k (d.a i)
        rw [d.hx, mul_smul, exp_ray, ofReal_ray]
        congr 1; ring
      have h2 : ∑ i, (d.K i j - (A i j : ℂ) * Complex.exp (((θ + d.α j - d.α i : ℝ) : ℂ) * Complex.I)) • x i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]; rw [h1, sub_self]
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hx _ h2 i)
    have he : eig cs χ w n M' hw = d.K.charpoly.roots := by
      rw [ORII.roots_real d.K A d.α θ hK]
      unfold eig
      rw [← LinearMap.charpoly_toMatrix (R := ℝ) (M := M') f vb]
    have hKK := sq_eq_pm (gC cs χ w n) x hx d.s d.hgg d.K d.hgx
    have hreal : (pm d.s : Matrix d.ι d.ι ℂ).map (starRingEnd ℂ) = pm d.s := by
      ext i j; simp only [pm, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have hne : (d.K.map (starRingEnd ℂ) - d.K).det ≠ 0 := by
      obtain ⟨r, hr, h1⟩ := d.hpos
      rw [← hKK, ← sub_mul, Matrix.det_mul] at h1
      intro h2
      rw [h2, zero_mul] at h1
      exact hr.ne (by exact_mod_cast h1)
    rw [he]
    exact ORII.roots_closed d.K _ hKK hreal hne

theorem unitProof_ORI : UNIT_ORI := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  refine ⟨exists_D cs hM χ hω k hk, fun D hD w n hn => ?_⟩
  obtain ⟨m, hm, hg, hz⟩ := to_nat cs χ hn
  have hE : ∀ u, u ∈ Ep cs χ w n ↔ gL cs χ w (m : ℤ) u = u := fun u => by rw [mem_Ep, hg]
  have hEm : ∀ u, u ∈ En cs χ w n ↔ gL cs χ w (m : ℤ) u = -u := fun u => by rw [mem_En, hg]
  refine ⟨fun h => ?_, fun e b b' hb hb' => ⟨exists_max cs hM χ hω k hk _,
    fun c hc hs => ori cs hM χ hω k hk hD w m hm e hE hEm b b' hb hb' hc hs, fun c hc l hl hx hs => ?_⟩⟩
  · obtain ⟨e, h1, b, hb⟩ := exists_cbasis _ (J_Ep cs χ w n)
    obtain ⟨e', h2, b', hb'⟩ := exists_cbasis _ (J_En cs χ w n)
    have h3 : e' = e := by omega
    subst h3
    exact ⟨e', h1, ⟨b, hb⟩, b', hb'⟩
  · obtain ⟨h1, h2, h3, h4⟩ := flatcone cs hM χ hω k hk w m hm e hE hEm b b' hb hb' hc hl hx hs
    refine ⟨h1, h2, h3, ?_⟩
    have h5 : eig cs χ w n _ h3 = eig cs χ w (m : ℤ) _ h3 := by unfold eig; rw [hz]
    rw [h5]; exact h4

end ORI

end PartK
