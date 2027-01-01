/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base016.Main
public import Library.Base016.OrbitApi
public import Library.Steps.Ltj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FCHSIX
open F1 F16 F16.OrbitApi MvPolynomial

attribute [local instance] F16.AtomOf.linearOrder

/-! ### Graded parts of a quotient of a polynomial ring, and the trace of a permutation of the variables -/

section Graded
variable {V : Type} [Fintype V] {k : Type} [Field k]

/-- The degree `d` part of the quotient of the polynomial ring by the ideal `I`. -/
noncomputable def piece (I : Ideal (MvPolynomial V k)) (d : ℕ) : Submodule k (MvPolynomial V k ⧸ I) :=
  (homogeneousSubmodule V k d).map (Ideal.Quotient.mkₐ k I).toLinearMap

/-- `I` is stable under the permutation `π` of the variables. -/
def Stable (π : Equiv.Perm V) (I : Ideal (MvPolynomial V k)) : Prop :=
  I ≤ I.comap (rename π : MvPolynomial V k →ₐ[k] MvPolynomial V k)

/-- The algebra map of the quotient that `X v ↦ X (π v)` gives. -/
noncomputable def act (π : Equiv.Perm V) (I : Ideal (MvPolynomial V k)) (h : Stable π I) :
    (MvPolynomial V k ⧸ I) →ₐ[k] (MvPolynomial V k ⧸ I) :=
  Ideal.quotientMapₐ I (rename π) h

theorem mem_piece {I : Ideal (MvPolynomial V k)} {d : ℕ} {x : MvPolynomial V k ⧸ I} :
    x ∈ piece I d ↔ ∃ f, f.IsHomogeneous d ∧ Ideal.Quotient.mk I f = x := Iff.rfl

theorem act_piece (π : Equiv.Perm V) (I : Ideal (MvPolynomial V k)) (h : Stable π I) (d : ℕ) :
    ∀ x ∈ piece I d, (act π I h).toLinearMap x ∈ piece I d := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
  exact mem_piece.2 ⟨rename π f, hf.rename_isHomogeneous, rfl⟩

/-- The trace of the permutation `π` on the degree `d` part of the quotient. -/
noncomputable def gtr (π : Equiv.Perm V) (I : Ideal (MvPolynomial V k)) (h : Stable π I) (d : ℕ) : k :=
  LinearMap.trace k (piece I d) ((act π I h).toLinearMap.restrict (act_piece π I h d))

/-- The graded trace as a power series. -/
noncomputable def gser (π : Equiv.Perm V) (I : Ideal (MvPolynomial V k)) (h : Stable π I) : PowerSeries k :=
  PowerSeries.mk (gtr π I h)

/-- The face ideal (Stanley-Reisner ideal) of `Φ`: the ideal of the squarefree monomials of the nonfaces. -/
noncomputable def faceIdeal (k : Type) [Field k] (Φ : Finset (Finset V)) : Ideal (MvPolynomial V k) :=
  Ideal.span {m | ∃ F : Finset V, F ∉ Φ ∧ m = ∏ v ∈ F, X v}

end Graded

/-! ### `det(1 - t g)` and the action on homology -/

/-- `det(1 - t g)` as a polynomial in `t`: the reversed characteristic polynomial. -/
noncomputable def detRev {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (g : U →ₗ[ℂ] U) : Polynomial ℂ := (LinearMap.charpoly g).reverse

/-- `φ` is the action of `π` on the reduced rational homology of `Φ`. -/
def IsHomAct {V : Type} [Fintype V] [LinearOrder V] (Φ : Finset (Finset V)) (π : Equiv.Perm V) (φ : (k : ℕ) → (LCTRO.H V Φ k →ₗ[ℚ] LCTRO.H V Φ k)) : Prop :=
  ∀ (k : ℕ) (z z' : LCTRO.Z V Φ k), (z' : LCTRO.Fc V Φ k → ℚ) = LCTRO.gC Φ π k z → φ k (LCTRO.hcls V Φ k z) = LCTRO.hcls V Φ k z'

/-- `Φ` is a finite complex on the vertices `V`, `ρ` gives vectors in the complex space `U`,
independent over `ℂ` on each face, the linear map `g` and the permutation `π` agree on the vertices, and `π` keeps `Φ`. With `n = dim_ℂ U`:
`det(1 - t g)` times the series of the traces of `π` on the face ring is a polynomial of degree at most `n`. Its coefficient at `t^n` is
`(-1)^n det(g)` times the sum of `(-1)^(number of orbits)` over the fixed faces, and also `(-1)^n det(g)` times the alternating sum of the traces on
the reduced rational homology. If this homology is only in dimension `n - 1`, the coefficient is `det(g) tr(π on H_(n-1))`. -/
def H6_GEN : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (V : Type) [Fintype V] [LinearOrder V] (Φ : Finset (Finset V)) (ρ : V → U)
    (g : U →ₗ[ℂ] U) (π : Equiv.Perm V), IsComplex Φ → (∀ F ∈ Φ, LinearIndependent ℂ (fun v : F => ρ v)) →
    (∀ F ∈ Φ, ∀ v ∈ F, ρ (π v) = g (ρ v)) → (∀ F ∈ Φ, F.image π ∈ Φ) →
    (∃ φ, IsHomAct Φ π φ) ∧ ∃ hs : Stable π (faceIdeal ℂ Φ), ∃ Q : Polynomial ℂ, Q.natDegree ≤ Module.finrank ℂ U ∧
      (detRev g : PowerSeries ℂ) * gser π (faceIdeal ℂ Φ) hs = (Q : PowerSeries ℂ) ∧
      Q.coeff (Module.finrank ℂ U) = (-1) ^ Module.finrank ℂ U * LinearMap.det g * ∑ A ∈ orbitC Φ π, (-1) ^ A.card ∧
      ∀ φ, IsHomAct Φ π φ →
        Q.coeff (Module.finrank ℂ U) = (-1) ^ Module.finrank ℂ U * LinearMap.det g *
          ∑ k ∈ Finset.range (Fintype.card V + 1), (-1) ^ k * ((LinearMap.trace ℚ (LCTRO.H V Φ k) (φ k) : ℚ) : ℂ) ∧
        ((∀ k, k ≠ Module.finrank ℂ U → Subsingleton (LCTRO.H V Φ k)) →
          Q.coeff (Module.finrank ℂ U) = LinearMap.det g * ((LinearMap.trace ℚ _ (φ (Module.finrank ℂ U)) : ℚ) : ℂ))

/-- `detRev g` is `det(1 - t g)`. -/
def DETREV : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (g : U →ₗ[ℂ] U) (t : ℂ), (detRev g).eval t = LinearMap.det (1 - t • g)

/-- The faces of the orbit complex are the fixed faces: the union of the orbits is a bijection from `orbitC Φ π` to the fixed faces of `Φ`,
and the elements of a member of `orbitC Φ π` are the orbits of `π` on the face. -/
def ORBITS : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (Φ : Finset (Finset V)) (π : Equiv.Perm V), IsComplex Φ →
    (orbitC Φ π).image (fun A => A.biUnion AtomOf.val) = Φ.filter (fun s => s.image π = s) ∧
      Set.InjOn (fun A : Finset (AtomOf V) => A.biUnion AtomOf.val) (orbitC Φ π) ∧
      ∀ A ∈ orbitC Φ π, ∀ a ∈ A, ∀ v ∈ a.val, ∀ u, u ∈ a.val ↔ π.SameCycle v u

def UNIT_FCHSIX : Prop := H6_GEN ∧ DETREV ∧ ORBITS

end FCHSIX

/-! ## Proof part 1 -/

namespace FCHSIX
open MvPolynomial

/-- The trace is additive on a short exact sequence, with a scalar on the first map. -/
theorem trace_ses {k X Y Z : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k X] [FiniteDimensional k Y] [FiniteDimensional k Z]
    (f : X →ₗ[k] Y) (p : Y →ₗ[k] Z) (hf : Function.Injective f) (hp : Function.Surjective p)
    (hfp : LinearMap.ker p = LinearMap.range f) (a : X →ₗ[k] X) (b : Y →ₗ[k] Y) (c : Z →ₗ[k] Z) (μ : k)
    (h1 : ∀ x, b (f x) = μ • f (a x)) (h2 : ∀ y, p (b y) = c (p y)) :
    LinearMap.trace k Y b = μ * LinearMap.trace k X a + LinearMap.trace k Z c := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have hps : ∀ z, p (s z) = z := fun z => LinearMap.congr_fun hs z
  have hrf : ∀ x, r (f x) = x := fun x => LinearMap.congr_fun hr x
  have hpf : ∀ x, p (f x) = 0 := fun x => by
    rw [← LinearMap.mem_ker, hfp]; exact ⟨x, rfl⟩
  -- the retraction that is zero on the section
  let r' : Y →ₗ[k] X := r ∘ₗ (LinearMap.id - s ∘ₗ p)
  have hr' : ∀ y, f (r' y) + s (p y) = y := by
    intro y
    have : y - s (p y) ∈ LinearMap.range f := by
      rw [← hfp, LinearMap.mem_ker, map_sub, hps, sub_self]
    obtain ⟨x, hx⟩ := this
    have : r' y = x := by
      change r (y - s (p y)) = x
      rw [← hx, hrf]
    rw [this, hx, sub_add_cancel]
  have hr'f : ∀ x, r' (f x) = x := by
    intro x
    change r (f x - s (p (f x))) = x
    rw [hpf, map_zero, sub_zero, hrf]
  have hb : b = (b ∘ₗ f) ∘ₗ r' + (b ∘ₗ s) ∘ₗ p := by
    ext y
    change b y = b (f (r' y)) + b (s (p y))
    rw [← map_add, hr']
  have e1 : LinearMap.trace k Y ((b ∘ₗ f) ∘ₗ r') = μ * LinearMap.trace k X a := by
    rw [LinearMap.trace_comp_comm' r' (b ∘ₗ f), ← smul_eq_mul, ← map_smul]
    congr 1
    ext x
    change r' (b (f x)) = μ • a x
    rw [h1, map_smul, hr'f]
  have e2 : LinearMap.trace k Y ((b ∘ₗ s) ∘ₗ p) = LinearMap.trace k Z c := by
    rw [LinearMap.trace_comp_comm' p (b ∘ₗ s)]
    congr 1
    ext z
    change p (b (s z)) = c z
    rw [h2, hps]
  rw [hb, map_add, e1, e2]

section Graded
variable {V : Type} [Fintype V] {k : Type} [Field k]

theorem act_mk (π : Equiv.Perm V) (I : Ideal (MvPolynomial V k)) (h : Stable π I) (f : MvPolynomial V k) :
    act π I h (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (rename π f) := rfl

instance (d : ℕ) : FiniteDimensional k (homogeneousSubmodule V k d) := by
  have : homogeneousSubmodule V k d ≤ restrictTotalDegree V k d := by
    intro f hf
    rw [mem_restrictTotalDegree]
    exact hf.totalDegree_le
  exact Submodule.finiteDimensional_of_le this

instance (I : Ideal (MvPolynomial V k)) (d : ℕ) : FiniteDimensional k (piece I d) := by
  unfold piece; infer_instance

/-- `I` contains the homogeneous components of its elements. -/
def Homog (I : Ideal (MvPolynomial V k)) : Prop := ∀ d : ℕ, ∀ f ∈ I, homogeneousComponent d f ∈ I

theorem comp_mul (θ q : MvPolynomial V k) (hθ : θ.IsHomogeneous 1) (d : ℕ) :
    homogeneousComponent (d + 1) (θ * q) = θ * homogeneousComponent d q := by
  classical
  have h := sum_homogeneousComponent q
  conv_lhs => rw [← h, Finset.mul_sum, map_sum]
  have h2 : ∀ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent (d + 1) (θ * homogeneousComponent i q) =
      if i = d then θ * homogeneousComponent d q else 0 := by
    intro i _
    have h3 : (θ * homogeneousComponent i q).IsHomogeneous (i + 1) := by
      rw [add_comm]; exact hθ.mul (homogeneousComponent_isHomogeneous i q)
    rw [homogeneousComponent_of_mem h3]
    by_cases hi : i = d
    · rw [if_pos (by omega), if_pos hi, hi]
    · rw [if_neg (by omega), if_neg hi]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  by_cases hd : d ∈ Finset.range (q.totalDegree + 1)
  · rw [if_pos hd]
  · rw [if_neg hd, homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hd; omega), mul_zero]

theorem comp_mul_zero (θ q : MvPolynomial V k) (hθ : θ.IsHomogeneous 1) :
    homogeneousComponent 0 (θ * q) = 0 := by
  have h1 : constantCoeff θ = 0 := by
    rw [constantCoeff_eq]
    exact hθ.coeff_eq_zero (by simp)
  have h2 : (θ * q).coeff 0 = 0 := by
    have : constantCoeff (θ * q) = 0 := by rw [map_mul, h1, zero_mul]
    rwa [constantCoeff_eq] at this
  rw [homogeneousComponent_zero, h2, C_0]

theorem gtr_step (π : Equiv.Perm V) (I I' : Ideal (MvPolynomial V k)) (h : Stable π I) (h' : Stable π I')
    (hhom : Homog I) (θ : MvPolynomial V k) (hθ : θ.IsHomogeneous 1)
    (hI' : I' = I ⊔ Ideal.span {θ}) (μ : k) (hμ : rename π θ - C μ * θ ∈ I)
    (hreg : ∀ f, θ * f ∈ I → f ∈ I) (d : ℕ) :
    gtr π I h (d + 1) = μ * gtr π I h d + gtr π I' h' (d + 1) := by
  have hle : I ≤ I' := hI' ▸ le_sup_left
  have hθI' : θ ∈ I' := by
    rw [hI']; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self θ)
  let f0 : (MvPolynomial V k ⧸ I) →ₗ[k] (MvPolynomial V k ⧸ I) := LinearMap.mulLeft k (Ideal.Quotient.mk I θ)
  have hf0 : ∀ x ∈ piece I d, f0 x ∈ piece I (d + 1) := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    refine mem_piece.2 ⟨θ * f, ?_, map_mul _ _ _⟩
    rw [add_comm]; exact hθ.mul hf
  let p0 : (MvPolynomial V k ⧸ I) →ₗ[k] (MvPolynomial V k ⧸ I') := (Ideal.Quotient.factorₐ k hle).toLinearMap
  have hp0 : ∀ x ∈ piece I (d + 1), p0 x ∈ piece I' (d + 1) := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    exact mem_piece.2 ⟨f, hf, rfl⟩
  refine trace_ses (f0.restrict hf0) (p0.restrict hp0) ?_ ?_ ?_ _ _ _ μ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    have h1 : Ideal.Quotient.mk I (θ * f) = 0 := by
      rw [map_mul]; exact congrArg Subtype.val h0
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 (hreg f (Ideal.Quotient.eq_zero_iff_mem.1 h1)))
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    exact ⟨⟨Ideal.Quotient.mk I f, mem_piece.2 ⟨f, hf, rfl⟩⟩, rfl⟩
  · apply le_antisymm
    · rintro ⟨x, hx⟩ h0
      obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
      have h1 : Ideal.Quotient.mk I' f = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 h0)
      rw [Ideal.Quotient.eq_zero_iff_mem, hI', Submodule.mem_sup] at h1
      obtain ⟨i, hi, q, hq, hiq⟩ := h1
      obtain ⟨q', rfl⟩ := Ideal.mem_span_singleton.1 hq
      have h2 : homogeneousComponent (d + 1) f = f := by
        rw [homogeneousComponent_of_mem hf, if_pos rfl]
      have h3 := comp_mul θ q' hθ d
      have h4 : homogeneousComponent (d + 1) i ∈ I := hhom (d + 1) i hi
      rw [← hiq, map_add, h3] at h2
      refine ⟨⟨Ideal.Quotient.mk I (homogeneousComponent d q'), mem_piece.2 ⟨_, homogeneousComponent_isHomogeneous d q', rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk I θ * Ideal.Quotient.mk I (homogeneousComponent d q') = Ideal.Quotient.mk I f
      rw [← map_mul, ← hiq, ← h2, map_add, Ideal.Quotient.eq_zero_iff_mem.2 h4, zero_add]
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Ideal.Quotient.mk I' (θ * f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (I'.mul_mem_right _ hθI')
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    apply Subtype.ext
    change Ideal.Quotient.mk I (rename π (θ * f)) = μ • (Ideal.Quotient.mk I θ * Ideal.Quotient.mk I (rename π f))
    have hμ' : Ideal.Quotient.mk I (rename π θ) = Ideal.Quotient.mk I (C μ * θ) := Ideal.Quotient.eq.2 hμ
    rw [map_mul (rename π), map_mul (Ideal.Quotient.mk I) (rename π θ), hμ', ← map_mul (Ideal.Quotient.mk I), mul_assoc,
      map_mul (Ideal.Quotient.mk I) (C μ), ← map_mul (Ideal.Quotient.mk I) θ]
    exact (Algebra.smul_def μ (Ideal.Quotient.mk I (θ * rename π f))).symm
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    rfl

theorem gtr_zero_step (π : Equiv.Perm V) (I I' : Ideal (MvPolynomial V k)) (h : Stable π I) (h' : Stable π I')
    (hhom : Homog I) (θ : MvPolynomial V k) (hθ : θ.IsHomogeneous 1)
    (hI' : I' = I ⊔ Ideal.span {θ}) :
    gtr π I h 0 = gtr π I' h' 0 := by
  have hle : I ≤ I' := hI' ▸ le_sup_left
  let p0 : (MvPolynomial V k ⧸ I) →ₗ[k] (MvPolynomial V k ⧸ I') := (Ideal.Quotient.factorₐ k hle).toLinearMap
  have hp0 : ∀ x ∈ piece I 0, p0 x ∈ piece I' 0 := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    exact mem_piece.2 ⟨f, hf, rfl⟩
  have hz := trace_ses (X := (⊥ : Submodule k (MvPolynomial V k ⧸ I))) (0 : _ →ₗ[k] piece I 0) (p0.restrict hp0)
    (fun a b _ => Subsingleton.elim a b) ?_ ?_ 0 ((act π I h).toLinearMap.restrict (act_piece π I h 0))
    ((act π I' h').toLinearMap.restrict (act_piece π I' h' 0)) 0 ?_ ?_
  · unfold gtr
    rw [hz, zero_mul, zero_add]
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    exact ⟨⟨Ideal.Quotient.mk I f, mem_piece.2 ⟨f, hf, rfl⟩⟩, rfl⟩
  · rw [LinearMap.range_zero, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    have h1 : Ideal.Quotient.mk I' f = 0 := congrArg Subtype.val h0
    rw [Ideal.Quotient.eq_zero_iff_mem, hI', Submodule.mem_sup] at h1
    obtain ⟨i, hi, q, hq, hiq⟩ := h1
    obtain ⟨q', rfl⟩ := Ideal.mem_span_singleton.1 hq
    have h2 : homogeneousComponent 0 f = f := by
      rw [homogeneousComponent_of_mem hf, if_pos rfl]
    have h3 := comp_mul_zero θ q' hθ
    have h4 : homogeneousComponent 0 i ∈ I := hhom 0 i hi
    apply Subtype.ext
    change Ideal.Quotient.mk I f = 0
    rw [← h2, ← hiq, map_add, h3, add_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h4
  · intro x
    rw [LinearMap.zero_apply, map_zero, zero_smul]
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    rfl

theorem gser_step (π : Equiv.Perm V) (I I' : Ideal (MvPolynomial V k)) (h : Stable π I) (h' : Stable π I')
    (hhom : Homog I) (θ : MvPolynomial V k) (hθ : θ.IsHomogeneous 1)
    (hI' : I' = I ⊔ Ideal.span {θ}) (μ : k) (hμ : rename π θ - C μ * θ ∈ I)
    (hreg : ∀ f, θ * f ∈ I → f ∈ I) :
    gser π I' h' = (1 - PowerSeries.C μ * PowerSeries.X) * gser π I h := by
  ext d
  unfold gser
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  cases d with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, gtr_zero_step π I I' h h' hhom θ hθ hI']
  | succ d =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, gtr_step π I I' h h' hhom θ hθ hI' μ hμ hreg d]
    ring

end Graded
end FCHSIX

/-! ## Proof part 2 -/

namespace FCHSIX
open MvPolynomial

section FaceIdeal
variable {V : Type} [Fintype V] {k : Type} [Field k]

theorem prod_X_eq (F : Finset V) : (∏ v ∈ F, X v : MvPolynomial V k) = monomial (∑ v ∈ F, Finsupp.single v 1) 1 := by
  rw [monomial_sum_one]
  rfl

theorem sum_single_le (F : Finset V) (m : V →₀ ℕ) : (∑ v ∈ F, Finsupp.single v 1) ≤ m ↔ F ⊆ m.support := by
  classical
  have h : ∀ w, (∑ v ∈ F, Finsupp.single v 1 : V →₀ ℕ) w = if w ∈ F then 1 else 0 := by
    intro w
    rw [Finset.sum_apply']
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  rw [Finsupp.le_def]
  constructor
  · intro hle w hw
    have := hle w
    rw [h, if_pos hw] at this
    rw [Finsupp.mem_support_iff]; omega
  · intro hs w
    rw [h]
    by_cases hw : w ∈ F
    · rw [if_pos hw]
      have := Finsupp.mem_support_iff.1 (hs hw)
      omega
    · rw [if_neg hw]; exact Nat.zero_le _

/-- A polynomial is in the face ideal iff the support of each of its monomials is a nonface. -/
theorem mem_faceIdeal {Φ : Finset (Finset V)} (hΦ : ∀ s ∈ Φ, ∀ t ⊆ s, t ∈ Φ) (f : MvPolynomial V k) :
    f ∈ faceIdeal k Φ ↔ ∀ m ∈ f.support, m.support ∉ Φ := by
  have h0 : faceIdeal k Φ = Ideal.span ((fun s => monomial s (1 : k)) '' {m | ∃ F : Finset V, F ∉ Φ ∧ m = ∑ v ∈ F, Finsupp.single v 1}) := by
    unfold faceIdeal
    congr 1
    ext m
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨_, ⟨F, hF, rfl⟩, (prod_X_eq F).symm⟩
    · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      exact ⟨F, hF, (prod_X_eq F).symm⟩
  rw [h0, mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ => ?_
  constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, hle⟩ hm
    exact hF (hΦ _ hm _ ((sum_single_le F m).1 hle))
  · intro hm
    exact ⟨_, ⟨m.support, hm, rfl⟩, (sum_single_le _ m).2 (Finset.Subset.refl _)⟩

theorem homog_faceIdeal {Φ : Finset (Finset V)} (hΦ : ∀ s ∈ Φ, ∀ t ⊆ s, t ∈ Φ) : Homog (faceIdeal k Φ) := by
  classical
  intro d f hf
  rw [mem_faceIdeal hΦ] at hf ⊢
  intro m hm
  apply hf m
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  rw [mem_support_iff]
  intro h
  rw [h, ite_self] at hm
  exact hm rfl

theorem stable_faceIdeal [DecidableEq V] {Φ : Finset (Finset V)} (hΦ : ∀ s ∈ Φ, ∀ t ⊆ s, t ∈ Φ) (π : Equiv.Perm V)
    (hπ : ∀ s : Finset V, s.image π ∈ Φ ↔ s ∈ Φ) : Stable π (faceIdeal k Φ) := by
  unfold Stable faceIdeal
  rw [Ideal.span_le]
  rintro _ ⟨F, hF, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, map_prod]
  apply Ideal.subset_span
  refine ⟨F.image π, fun h => hF ((hπ F).1 h), ?_⟩
  rw [Finset.prod_image (fun a _ b _ h => π.injective h)]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact rename_X π v

/-- The monomials of degree `d` with support in `Φ`. -/
def mons (Φ : Finset (Finset V)) (d : ℕ) : Set (V →₀ ℕ) := {m | m.degree = d ∧ m.support ∈ Φ}

instance (Φ : Finset (Finset V)) (d : ℕ) : Finite (mons Φ d) := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet ((Finset.univ : Finset V).finsuppAntidiag d)) ?_
  intro m hm
  rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  rw [← hm.1, Finsupp.degree_eq_sum]

/-- The coefficients at the monomials with support in `Φ` are coordinates of the degree `d` part. -/
noncomputable def coordK (k : Type) [Field k] (Φ : Finset (Finset V)) (hΦ : ∀ s ∈ Φ, ∀ t ⊆ s, t ∈ Φ) (d : ℕ) :
    (MvPolynomial V k ⧸ (faceIdeal k Φ).restrictScalars k) →ₗ[k] (mons Φ d → k) :=
  Submodule.liftQ _ (LinearMap.pi fun m => lcoeff k m.1) (by
    intro f hf
    rw [LinearMap.mem_ker]
    funext m
    change f.coeff m.1 = 0
    by_contra h
    exact (mem_faceIdeal hΦ f).1 hf m.1 (mem_support_iff.2 h) m.2.2)

theorem coordK_mk (Φ : Finset (Finset V)) (hΦ : ∀ s ∈ Φ, ∀ t ⊆ s, t ∈ Φ) (d : ℕ) (f : MvPolynomial V k) (m : mons Φ d) :
    coordK k Φ hΦ d (Ideal.Quotient.mk (faceIdeal k Φ) f) m = f.coeff m.1 := rfl

theorem gtr_faceIdeal [DecidableEq V] {Φ : Finset (Finset V)} (hΦ : ∀ s ∈ Φ, ∀ t ⊆ s, t ∈ Φ) (π : Equiv.Perm V)
    (h : Stable π (faceIdeal k Φ)) (d : ℕ) :
    gtr π (faceIdeal k Φ) h d = (Nat.card {m : mons Φ d // m.1.mapDomain π = m.1} : k) := by
  classical
  haveI : Fintype (mons Φ d) := Fintype.ofFinite _
  let e0 : piece (faceIdeal k Φ) d →ₗ[k] (mons Φ d → k) := (coordK k Φ hΦ d).comp (piece (faceIdeal k Φ) d).subtype
  have hbij : Function.Bijective e0 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, hx⟩ h0
      obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
      apply Subtype.ext
      change Ideal.Quotient.mk _ f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_faceIdeal hΦ]
      intro m hm hmΦ
      have hd : m.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact hf (mem_support_iff.1 hm)
      exact (mem_support_iff.1 hm) (congrFun h0 ⟨m, hd, hmΦ⟩)
    · intro c
      refine ⟨⟨Ideal.Quotient.mk _ (∑ m : mons Φ d, monomial m.1 (c m)), mem_piece.2 ⟨_, ?_, rfl⟩⟩, ?_⟩
      · apply IsHomogeneous.sum
        intro m _
        apply isHomogeneous_monomial
        exact m.2.1
      · funext m
        change (∑ m : mons Φ d, monomial m.1 (c m)).coeff m.1 = c m
        rw [coeff_sum, Finset.sum_eq_single m]
        · rw [coeff_monomial, if_pos rfl]
        · intro m' _ hm'
          rw [coeff_monomial, if_neg (fun h => hm' (Subtype.ext h))]
        · intro h; exact absurd (Finset.mem_univ m) h
  let e := LinearEquiv.ofBijective e0 hbij
  let b := Module.Basis.ofEquivFun e
  unfold gtr
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  have hdiag : ∀ m : mons Φ d, Matrix.diag (LinearMap.toMatrix b b
      ((act π (faceIdeal k Φ) h).toLinearMap.restrict (act_piece π (faceIdeal k Φ) h d))) m =
      if m.1.mapDomain π = m.1 then 1 else 0 := by
    intro m
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hbm : b m = ⟨Ideal.Quotient.mk _ (monomial m.1 1), mem_piece.2 ⟨_, isHomogeneous_monomial _ m.2.1, rfl⟩⟩ := by
      apply e.injective
      have : e (b m) = Pi.single m 1 := by
        have := b.equivFun_self m
        rw [show b.equivFun = e from Module.Basis.equivFun_ofEquivFun e] at this
        funext j
        rw [this, Pi.single_apply]
        simp only [eq_comm]
      rw [this]
      funext j
      change _ = (monomial m.1 (1 : k)).coeff j.1
      rw [coeff_monomial, Pi.single_apply]
      simp only [Subtype.ext_iff, eq_comm]
    rw [hbm]
    change e _ m = _
    change (rename π (monomial m.1 (1 : k))).coeff m.1 = _
    rw [rename_monomial, coeff_monomial]
  rw [Finset.sum_congr rfl (fun m _ => hdiag m), Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end FaceIdeal
end FCHSIX

/-! ## Proof part 3 -/

namespace FCHSIX
open F1 F16

section Weighted
variable {J : Type} [Fintype J] [DecidableEq J] {k : Type} [Field k]

/-- The number of functions with support in `K` and weight `d`. -/
noncomputable def wcount (K : Finset (Finset J)) (w : J → ℕ) (d : ℕ) : ℕ :=
  Nat.card {c : J →₀ ℕ // c.support ∈ K ∧ ∑ a ∈ c.support, c a * w a = d}

noncomputable def useries (k : Type) [Field k] (w : ℕ) : PowerSeries k :=
  PowerSeries.mk fun n => if w ∣ n ∧ n ≠ 0 then 1 else 0

theorem useries_mul (w : ℕ) (hw : 0 < w) :
    useries k w * (1 - PowerSeries.X ^ w) = PowerSeries.X ^ w := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow]
  unfold useries
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h1 : n = w
  · subst h1
    rw [if_pos ⟨dvd_rfl, by omega⟩, if_pos le_rfl, if_neg (by simp), if_pos rfl, sub_zero]
  · rw [if_neg h1]
    by_cases h2 : w ≤ n
    · rw [if_pos h2]
      by_cases h3 : w ∣ n
      · rw [if_pos ⟨h3, by omega⟩, if_pos ⟨Nat.dvd_sub h3 dvd_rfl, by omega⟩, sub_self]
      · rw [if_neg (fun h => h3 h.1), if_neg, sub_self]
        rintro ⟨h, -⟩
        apply h3
        have := Nat.dvd_add h (dvd_refl w)
        rwa [Nat.sub_add_cancel h2] at this
    · rw [if_neg h2, sub_zero, if_neg]
      rintro ⟨h, h0⟩
      exact h2 (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)

theorem coeff_prod_useries (w : J → ℕ) (F : Finset J) (d : ℕ) :
    PowerSeries.coeff d (∏ a ∈ F, useries k (w a)) =
      (((Finset.univ : Finset J).finsuppAntidiag d).filter (fun l => l.support = F ∧ ∀ a, w a ∣ l a)).card := by
  rw [PowerSeries.coeff_prod]
  have h : ∀ l ∈ F.finsuppAntidiag d, ∏ a ∈ F, PowerSeries.coeff (l a) (useries k (w a)) =
      if l.support = F ∧ ∀ a, w a ∣ l a then 1 else 0 := by
    intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    unfold useries
    simp only [PowerSeries.coeff_mk]
    by_cases h1 : l.support = F ∧ ∀ a, w a ∣ l a
    · rw [if_pos h1]
      refine Finset.prod_eq_one fun a ha => if_pos ⟨h1.2 a, ?_⟩
      rw [← h1.1] at ha
      exact Finsupp.mem_support_iff.1 ha
    · rw [if_neg h1]
      by_contra h2
      apply h1
      have h3 : ∀ a ∈ F, w a ∣ l a ∧ l a ≠ 0 := by
        intro a ha
        by_contra h4
        exact h2 (Finset.prod_eq_zero ha (if_neg h4))
      refine ⟨Finset.Subset.antisymm hl.2 fun a ha => Finsupp.mem_support_iff.2 (h3 a ha).2, fun a => ?_⟩
      by_cases ha : a ∈ F
      · exact (h3 a ha).1
      · have : l a = 0 := by
          by_contra h5
          exact ha (hl.2 (Finsupp.mem_support_iff.2 h5))
        rw [this]; exact dvd_zero _
  rw [Finset.sum_congr rfl h, Finset.sum_boole]
  congr 2
  ext l
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, Finset.subset_univ _⟩, h3⟩
    rw [← h1]
    refine (Finset.sum_subset (Finset.subset_univ F) fun a _ ha => ?_).symm
    by_contra h5
    exact ha (h2 (Finsupp.mem_support_iff.2 h5))
  · rintro ⟨⟨h1, -⟩, h3⟩
    refine ⟨⟨?_, h3.1.le⟩, h3⟩
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ F) fun a _ ha => ?_
    by_contra h5
    rw [← h3.1] at ha
    exact ha (Finsupp.mem_support_iff.2 h5)

theorem wcount_eq (K : Finset (Finset J)) (w : J → ℕ) (hw : ∀ a, 0 < w a) (d : ℕ) :
    wcount K w d = ∑ F ∈ K, (((Finset.univ : Finset J).finsuppAntidiag d).filter
      (fun l => l.support = F ∧ ∀ a, w a ∣ l a)).card := by
  have h1 : ∑ F ∈ K, (((Finset.univ : Finset J).finsuppAntidiag d).filter
      (fun l => l.support = F ∧ ∀ a, w a ∣ l a)).card =
      (((Finset.univ : Finset J).finsuppAntidiag d).filter (fun l => l.support ∈ K ∧ ∀ a, w a ∣ l a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun l => l.support) (t := K)
      (fun l hl => (Finset.mem_filter.1 hl).2.1)]
    refine Finset.sum_congr rfl fun F hF => ?_
    congr 1
    ext l
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h, h2, h3⟩; exact ⟨⟨h, by rw [h2]; exact hF, h3⟩, h2⟩
    · rintro ⟨⟨h, -, h3⟩, h2⟩; exact ⟨h, h2, h3⟩
  rw [h1]
  unfold wcount
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun c => ⟨Finsupp.equivFunOnFinite.symm (fun a => w a * c.1 a), ?_⟩) ⟨?_, ?_⟩
  · have hs : (Finsupp.equivFunOnFinite.symm (fun a => w a * c.1 a)).support = c.1.support := by
      ext a
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply]
      have := hw a
      constructor
      · intro h h'; exact h (by rw [h', mul_zero])
      · intro h h'
        rcases Nat.mul_eq_zero.1 h' with h2 | h2
        · omega
        · exact h h2
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag, hs]
    refine ⟨⟨?_, Finset.subset_univ _⟩, c.2.1, fun a => ⟨c.1 a, rfl⟩⟩
    refine Eq.trans ?_ c.2.2
    refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ c.1.support) (fun a ha => ?_) (fun a _ => ?_)).symm
    · have h : c.1 a = 0 := by
        by_contra h5
        exact (Finset.mem_sdiff.1 ha).2 (Finsupp.mem_support_iff.2 h5)
      rw [Finsupp.equivFunOnFinite_symm_apply_apply, h, mul_zero]
    · rw [Finsupp.equivFunOnFinite_symm_apply_apply, mul_comm]
  · intro c c' h
    apply Subtype.ext
    ext a
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h) a
    exact Nat.eq_of_mul_eq_mul_left (hw a) h1
  · rintro ⟨l, hl⟩
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hl
    have hs : (Finsupp.equivFunOnFinite.symm (fun a => l a / w a)).support = l.support := by
      ext a
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply]
      obtain ⟨q, hq⟩ := h3 a
      rw [hq, Nat.mul_div_cancel_left _ (hw a)]
      have := hw a
      constructor
      · intro h h'
        rcases Nat.mul_eq_zero.1 h' with h2 | h2
        · omega
        · exact h h2
      · intro h h'; exact h (by rw [h', mul_zero])
    refine ⟨⟨Finsupp.equivFunOnFinite.symm (fun a => l a / w a), by rw [hs]; exact h2, ?_⟩, ?_⟩
    · rw [hs, ← h1]
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ l.support) (fun a ha => ?_) (fun a _ => ?_)
      · by_contra h5
        exact (Finset.mem_sdiff.1 ha).2 (Finsupp.mem_support_iff.2 h5)
      · rw [Finsupp.equivFunOnFinite_symm_apply_apply, Nat.div_mul_cancel (h3 a)]
    · apply Subtype.ext
      ext a
      exact Nat.mul_div_cancel' (h3 a)

/-- The generating function of the weighted count. -/
theorem wseries (K : Finset (Finset J)) (w : J → ℕ) (hw : ∀ a, 0 < w a) :
    PowerSeries.mk (fun d => (wcount K w d : k)) * ∏ a, (1 - PowerSeries.X ^ w a) =
      ∑ F ∈ K, (∏ a ∈ F, PowerSeries.X ^ w a) * ∏ a ∈ Fᶜ, (1 - PowerSeries.X ^ w a) := by
  have h : PowerSeries.mk (fun d => (wcount K w d : k)) = ∑ F ∈ K, ∏ a ∈ F, useries k (w a) := by
    ext d
    rw [PowerSeries.coeff_mk, map_sum, wcount_eq K w hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun F _ => (coeff_prod_useries w F d).symm
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.prod_mul_prod_compl F, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun a _ => useries_mul (w a) (hw a)

end Weighted
end FCHSIX

/-! ## Proof part 4 -/

namespace FCHSIX
open F1 F16 F16.OrbitApi

section Atoms
variable {V : Type} [Fintype V] [LinearOrder V]

attribute [local instance] F16.AtomOf.linearOrder

noncomputable instance : Fintype (AtomOf V) :=
  Fintype.ofInjective (fun a => a.val) (fun a b h => by cases a; cases b; exact congrArg AtomOf.mk h)

/-- The size of an atom, with the value 1 for the empty set (which is not an atom). -/
def wt (a : AtomOf V) : ℕ := max 1 a.val.card

theorem wt_pos (a : AtomOf V) : 0 < wt a := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

variable {Φ : Finset (Finset V)} (hY : IsComplex Φ) (π : Equiv.Perm V)

theorem mem_atom {A : Finset (AtomOf V)} (hA : A ∈ orbitC Φ π) {a : AtomOf V} (ha : a ∈ A) : a.val ∈ atoms Φ π := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ((mem_orbitC_iff.1 hA).1 ha)
  exact hb

theorem wt_eq {A : Finset (AtomOf V)} (hA : A ∈ orbitC Φ π) {a : AtomOf V} (ha : a ∈ A) : wt a = a.val.card := by
  have := (mem_atoms_iff.1 (mem_atom π hA ha)).2.1
  exact max_eq_right (Finset.card_pos.2 this)

/-- The monomial of a function on the atoms. -/
noncomputable def glue (c : AtomOf V →₀ ℕ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => ∑ a ∈ c.support, if v ∈ a.val then c a else 0)

theorem glue_apply (c : AtomOf V →₀ ℕ) (v : V) : glue c v = ∑ a ∈ c.support, if v ∈ a.val then c a else 0 := rfl

include hY in
theorem glue_of_mem {c : AtomOf V →₀ ℕ} (hc : c.support ∈ orbitC Φ π) {a : AtomOf V} (ha : a ∈ c.support) {v : V}
    (hv : v ∈ a.val) : glue c v = c a := by
  rw [glue_apply, Finset.sum_eq_single a]
  · rw [if_pos hv]
  · intro b hb hba
    rw [if_neg]
    intro hvb
    apply hba
    have := atom_eq_of_mem hY (mem_atom π hc hb) (mem_atom π hc ha) hvb hv
    cases a; cases b; exact congrArg AtomOf.mk this
  · intro h; exact absurd ha h

theorem glue_support (c : AtomOf V →₀ ℕ) : (glue c).support = c.support.biUnion AtomOf.val := by
  ext v
  rw [Finsupp.mem_support_iff, Finset.mem_biUnion, glue_apply]
  constructor
  · intro h
    obtain ⟨a, ha, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨a, ha, ?_⟩
    by_contra h3
    exact h2 (if_neg h3)
  · rintro ⟨a, ha, hv⟩ h
    have := Finset.sum_eq_zero_iff.1 h a ha
    rw [if_pos hv] at this
    exact (Finsupp.mem_support_iff.1 ha) this

theorem mapDomain_at (m : V →₀ ℕ) (v : V) : m.mapDomain π (π v) = m v := by
  have h : m.mapDomain π = m.equivMapDomain π := (Finsupp.equivMapDomain_eq_mapDomain π m).symm
  rw [h, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]

theorem mapDomain_fix (m : V →₀ ℕ) : m.mapDomain π = m ↔ ∀ v, m (π v) = m v := by
  constructor
  · intro h v
    conv_lhs => rw [← h]
    exact mapDomain_at π m v
  · intro h
    ext v
    obtain ⟨u, rfl⟩ := π.surjective v
    rw [mapDomain_at, h]

theorem glue_degree {c : AtomOf V →₀ ℕ} (hc : c.support ∈ orbitC Φ π) :
    (glue c).degree = ∑ a ∈ c.support, c a * wt a := by
  rw [Finsupp.degree_eq_sum]
  simp only [glue_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_filter, Finset.sum_const, wt_eq π hc ha, smul_eq_mul, mul_comm]
  congr 2
  ext v; simp

include hY in
theorem count_atoms (d : ℕ) :
    Nat.card {m : mons Φ d // m.1.mapDomain π = m.1} = wcount (orbitC Φ π) wt d := by
  symm
  unfold wcount
  refine Nat.card_eq_of_bijective (fun c => ⟨⟨glue c.1, ?_, ?_⟩, ?_⟩) ⟨?_, ?_⟩
  · rw [glue_degree π c.2.1]; exact c.2.2
  · rw [glue_support]; exact (mem_orbitC_iff.1 c.2.1).2
  · rw [mapDomain_fix]
    intro v
    rw [glue_apply, glue_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h1 := (mem_atoms_iff.1 (mem_atom π c.2.1 ha)).2.2.1
    have h2 : π v ∈ a.val ↔ v ∈ a.val := by
      constructor
      · intro h
        rw [← h1] at h
        obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 h
        rwa [π.injective huv] at hu
      · intro h
        rw [← h1]; exact Finset.mem_image_of_mem π h
    simp only [h2]
  · intro c c' h
    have h1 : glue c.1 = glue c'.1 := congrArg (fun x => x.1.1) h
    have h2 : c.1.support = c'.1.support := by
      apply (F16.orbitC_faces Φ π hY).2 c.2.1 c'.2.1
      change c.1.support.biUnion AtomOf.val = c'.1.support.biUnion AtomOf.val
      rw [← glue_support, ← glue_support, h1]
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ c.1.support
    · obtain ⟨v, hv⟩ := (mem_atoms_iff.1 (mem_atom π c.2.1 ha)).2.1
      rw [← glue_of_mem hY π c.2.1 ha hv, h1]
      exact glue_of_mem hY π c'.2.1 (h2 ▸ ha) hv
    · have ha' : a ∉ c'.1.support := h2 ▸ ha
      rw [Finsupp.notMem_support_iff.1 ha, Finsupp.notMem_support_iff.1 ha']
  · rintro ⟨⟨m, hmd, hmΦ⟩, hm⟩
    have hfix := (mapDomain_fix π m).1 hm
    have hstab : m.support.image π = m.support := by
      ext v
      obtain ⟨u, rfl⟩ := π.surjective v
      rw [Finsupp.mem_support_iff, hfix, ← Finsupp.mem_support_iff]
      constructor
      · intro h
        obtain ⟨u', hu', h2⟩ := Finset.mem_image.1 h
        rwa [π.injective h2] at hu'
      · exact fun h => Finset.mem_image_of_mem π h
    have h1 : m.support ∈ (orbitC Φ π).image (fun A => A.biUnion AtomOf.val) := by
      rw [(F16.orbitC_faces Φ π hY).1]
      exact Finset.mem_filter.2 ⟨hmΦ, hstab⟩
    obtain ⟨A, hA, hAm⟩ := Finset.mem_image.1 h1
    have hne : ∀ a ∈ A, a.val.Nonempty := fun a ha => (mem_atoms_iff.1 (mem_atom π hA ha)).2.1
    -- the exponent is constant on an atom
    have hconst : ∀ a ∈ A, ∀ u ∈ a.val, ∀ v ∈ a.val, m u = m v := by
      intro a ha u hu v hv
      obtain ⟨haY, -, haT, hmin⟩ := mem_atoms_iff.1 (mem_atom π hA ha)
      have ht : a.val.filter (fun x => m x = m u) = a.val := by
        refine hmin (a.val.filter (fun x => m x = m u)) (hY.2 _ haY _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
          ⟨u, Finset.mem_filter.2 ⟨hu, rfl⟩⟩ ?_
        apply image_eq_of_subset haT (Finset.filter_subset _ _)
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨mem_of_image_eq haT hx.1, by rw [hfix]; exact hx.2⟩
      rw [← ht] at hv
      exact (Finset.mem_filter.1 hv).2.symm
    let c : AtomOf V →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun a => if h : a ∈ A then m (hne a h).choose else 0)
    have hcA : ∀ a (h : a ∈ A), c a = m (hne a h).choose := fun a h => dif_pos h
    have hcs : c.support = A := by
      ext a
      rw [Finsupp.mem_support_iff]
      constructor
      · intro h
        by_contra h2
        exact h (dif_neg h2)
      · intro h h2
        rw [hcA a h] at h2
        have : (hne a h).choose ∈ m.support := by
          rw [← hAm]
          exact Finset.mem_biUnion.2 ⟨a, h, (hne a h).choose_spec⟩
        exact (Finsupp.mem_support_iff.1 this) h2
    have hcO : c.support ∈ orbitC Φ π := hcs.symm ▸ hA
    have hglue : glue c = m := by
      ext v
      by_cases hv : v ∈ m.support
      · have hv2 := hv
        rw [← hAm] at hv2
        obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv2
        rw [glue_of_mem hY π hcO (hcs.symm ▸ ha) hva, hcA a ha]
        exact hconst a ha _ (hne a ha).choose_spec v hva
      · have : v ∉ (glue c).support := by
          rw [glue_support, hcs]; rw [← hAm] at hv; exact hv
        rw [Finsupp.notMem_support_iff.1 hv, Finsupp.notMem_support_iff.1 this]
    refine ⟨⟨c, hcO, ?_⟩, ?_⟩
    · rw [← glue_degree π hcO, hglue]; exact hmd
    · apply Subtype.ext; apply Subtype.ext; exact hglue

end Atoms
end FCHSIX

/-! ## Proof part 5 -/

namespace FCHSIX

section Sym
variable {U : Type} [AddCommGroup U] [Module ℝ U] {V : Type} [Fintype V] [LinearOrder V] {ρ : V → U} {Φ : Finset (Finset V)}

/-- The data of a symmetry of the fan: a linear map and a permutation of the rays that agree on the rays of the
cones; the permutation keeps the set of cones. -/
def IsSymm (ρ : V → U) (Φ : Finset (Finset V)) (σ : U →ₗ[ℝ] U) (π : Equiv.Perm V) : Prop :=
  (∀ c ∈ Φ, ∀ a ∈ c, ρ (π a) = σ (ρ a)) ∧ ∀ c ∈ Φ, c.image π ∈ Φ

theorem symm_iff {σ : U →ₗ[ℝ] U} {π : Equiv.Perm V} (h : IsSymm ρ Φ σ π) (s : Finset V) : s.image π ∈ Φ ↔ s ∈ Φ := by
  constructor
  · intro hs
    have h1 : ∀ n : ℕ, (s.image π).image (π ^ n : Equiv.Perm V) ∈ Φ := by
      intro n
      induction n with
      | zero => rw [pow_zero]; change (s.image π).image id ∈ Φ; rw [Finset.image_id]; exact hs
      | succ n ih =>
        have := h.2 _ ih
        rw [Finset.image_image] at this
        rwa [pow_succ']
    have h2 := h1 (orderOf π - 1)
    rw [Finset.image_image] at h2
    have h3 : ((π ^ (orderOf π - 1) : Equiv.Perm V) : V → V) ∘ π = id := by
      have h4 : (π ^ (orderOf π - 1)) * π = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one]
      funext x
      exact Equiv.congr_fun h4 x
    rwa [h3, Finset.image_id] at h2
  · exact h.2 s

end Sym
end FCHSIX

/-! ## Proof part 6 -/

namespace FCHSIX
open F1 F16 F16.OrbitApi

attribute [local instance] F16.AtomOf.linearOrder

/-! ### The cycle matrix -/

/-- The matrix of a cycle of length `L`. -/
def cyc (L : ℕ) : Matrix (Fin L) (Fin L) ℂ := fun i j => if i.val = (j.val + 1) % L then 1 else 0

theorem det_cyc (L : ℕ) (hL : 0 < L) (t : ℂ) : (1 - t • cyc L).det = 1 - t ^ L := by
  haveI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω L := ⟨_, Complex.isPrimitiveRoot_exp L hL.ne'⟩
  let R := Matrix.vandermonde (fun k : Fin L => ω ^ k.val)
  have hR : R.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Fin.ext (hω.pow_inj i.isLt j.isLt hij)
  have h1 : R * cyc L = Matrix.diagonal (fun k : Fin L => ω ^ k.val) * R := by
    ext k j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    have hj : (j.val + 1) % L < L := Nat.mod_lt _ hL
    rw [Finset.sum_eq_single (⟨(j.val + 1) % L, hj⟩ : Fin L)]
    · change (ω ^ k.val) ^ ((j.val + 1) % L) * (if (j.val + 1) % L = (j.val + 1) % L then 1 else 0) = ω ^ k.val * (ω ^ k.val) ^ j.val
      rw [if_pos rfl, mul_one]
      have h2 : (ω ^ k.val) ^ L = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [← pow_mod_orderOf, Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one h2), pow_mod_orderOf, pow_succ']
    · intro i _ hi
      have : ¬ i.val = (j.val + 1) % L := fun h => hi (Fin.ext h)
      unfold cyc
      rw [if_neg this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : R * (1 - t • cyc L) = Matrix.diagonal (fun k : Fin L => 1 - t * ω ^ k.val) * R := by
    have : Matrix.diagonal (fun k : Fin L => 1 - t * ω ^ k.val) = 1 - t • Matrix.diagonal (fun k : Fin L => ω ^ k.val) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]; rfl
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, h1]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h3
  rw [mul_right_cancel₀ hR h3]
  have h4 := hω.pow_sub_pow_eq_prod_sub_mul 1 t hL
  rw [one_pow] at h4
  rw [h4]
  refine Finset.prod_bij (fun k _ => ω ^ k.val) ?_ ?_ ?_ ?_
  · intro k _
    rw [Polynomial.mem_nthRootsFinset hL, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · intro i _ j _ hij; exact Fin.ext (hω.pow_inj i.isLt j.isLt hij)
  · intro z hz
    rw [Polynomial.mem_nthRootsFinset hL] at hz
    obtain ⟨i, hi, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  · intro k _; rw [mul_comm]

/-! ### Atoms are cycles -/

section Atoms
variable {V : Type} [Fintype V] [LinearOrder V] {Φ : Finset (Finset V)} (hY : IsComplex Φ) (π : Equiv.Perm V)

include hY in
theorem atom_cycle {a : Finset V} (ha : a ∈ atoms Φ π) {v : V} (hv : v ∈ a) :
    (∀ i : ℕ, π^[i] v ∈ a) ∧ Set.InjOn (fun i => π^[i] v) (Set.Iio a.card) ∧ π^[a.card] v = v ∧
      a = (Finset.range a.card).image (fun i => π^[i] v) := by
  obtain ⟨haΦ, -, hst, hmin⟩ := mem_atoms_iff.1 ha
  have h1 : ∀ i : ℕ, π^[i] v ∈ a := by
    intro i
    induction i with
    | zero => exact hv
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← hst]; exact Finset.mem_image_of_mem _ ih
  let p := Function.minimalPeriod π v
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (by
    have := (π.injective.mem_periodicPts v); exact this)
  have hinj : Set.InjOn (fun i => π^[i] v) (Set.Iio p) := Function.iterate_injOn_Iio_minimalPeriod
  have hper : π^[p] v = v := Function.iterate_minimalPeriod
  let S := (Finset.range p).image (fun i => π^[i] v)
  have hSa : S ⊆ a := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact h1 i
  have hSne : S.Nonempty := ⟨v, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp, rfl⟩⟩
  have hSst : S.image π = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      change π (π^[i] v) ∈ S
      rw [← Function.iterate_succ_apply' π i v]
      by_cases h : i + 1 < p
      · exact Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 h, rfl⟩
      · have : i + 1 = p := by have := Finset.mem_range.1 hi; omega
        rw [Nat.succ_eq_add_one, this, hper]
        exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp, rfl⟩
    · rw [Finset.card_image_of_injective _ π.injective]
  have hS : S = a := hmin S (hY.2 a haΦ S hSa) hSa hSne hSst
  have hcard : a.card = p := by
    rw [← hS, Finset.card_image_of_injOn (by rw [Finset.coe_range]; exact hinj), Finset.card_range]
  rw [hcard]
  exact ⟨h1, hinj, hper, hS.symm⟩

include hY in
theorem atom_eq {A : Finset (AtomOf V)} (hA : A ∈ orbitC Φ π) {a b : AtomOf V} (ha : a ∈ A) (hb : b ∈ A) {v : V} (hva : v ∈ a.val) (hvb : v ∈ b.val) : a = b := by
  have h1 := atom_cycle hY π (mem_atom π hA ha) hva
  have h2 := atom_cycle hY π (mem_atom π hA hb) hvb
  have hsub : ∀ {x y : Finset V}, x ∈ atoms Φ π → y ∈ atoms Φ π → v ∈ x → v ∈ y → x ⊆ y := by
    intro x y hx hy hvx hvy u hu
    rw [(atom_cycle hY π hx hvx).2.2.2] at hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    exact (atom_cycle hY π hy hvy).1 i
  have h3 : a.val = b.val := (hsub (mem_atom π hA ha) (mem_atom π hA hb) hva hvb).antisymm (hsub (mem_atom π hA hb) (mem_atom π hA ha) hvb hva)
  cases a; cases b; exact congrArg AtomOf.mk h3

end Atoms

/-! ### Coefficients -/

theorem prod_top {ι : Type} (A : Finset ι) (w : ι → ℕ) :
    (∏ a ∈ A, (1 - Polynomial.X ^ w a : Polynomial ℂ)).natDegree ≤ ∑ a ∈ A, w a ∧
      ((∀ a ∈ A, 0 < w a) → (∏ a ∈ A, (1 - Polynomial.X ^ w a : Polynomial ℂ)).coeff (∑ a ∈ A, w a) = (-1) ^ A.card) := by
  classical
  have hd : ∀ m : ℕ, (1 - Polynomial.X ^ m : Polynomial ℂ).natDegree ≤ m := fun m => by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact max_le (Nat.zero_le _) le_rfl
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add (hd _) ih.1), fun h => ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hd _) ih.1, ih.2 fun b hb => h b (Finset.mem_insert_of_mem hb), Finset.card_insert_of_notMem ha, pow_succ',
      Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one, if_neg (h a (Finset.mem_insert_self _ _)).ne']
    ring

theorem eval_rev {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℂ) (t : ℂ) : D.charpolyRev.eval t = (1 - t • D).det := by
  unfold Matrix.charpolyRev
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]
  exact mul_comm _ _

section Det
variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

theorem detRev_matrix {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ U) (g : U →ₗ[ℂ] U) : detRev g = (LinearMap.toMatrix b b g).charpolyRev := by
  unfold detRev
  rw [← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix]

theorem detRev_top (g : U →ₗ[ℂ] U) : (detRev g).natDegree ≤ Module.finrank ℂ U ∧ (detRev g).coeff (Module.finrank ℂ U) = (-1) ^ Module.finrank ℂ U * LinearMap.det g := by
  unfold detRev
  have h := LinearMap.charpoly_natDegree g
  refine ⟨(Polynomial.reverse_natDegree_le _).trans h.le, ?_⟩
  rw [Polynomial.coeff_reverse, h, Polynomial.revAt_le le_rfl, Nat.sub_self, LinearMap.det_eq_sign_charpoly_coeff, ← mul_assoc, ← mul_pow]
  norm_num

theorem detRev_eval (g : U →ₗ[ℂ] U) (t : ℂ) : (detRev g).eval t = LinearMap.det (1 - t • g) := by
  let b := Module.finBasis ℂ U
  rw [detRev_matrix b, eval_rev, ← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_one]

end Det
end FCHSIX

/-! ## Proof part 7 -/

namespace FCHSIX
open F1 F16 F16.OrbitApi

attribute [local instance] F16.AtomOf.linearOrder

theorem det_bd {o : Type} [Fintype o] [LinearOrder o] {m : o → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (M : ∀ i, Matrix (m i) (m i) ℂ) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : m k ≃ {x : Σ i, m i // x.1 = k} :=
    { toFun := fun y => ⟨⟨k, y⟩, rfl⟩, invFun := fun x => x.2 ▸ x.1.2, left_inv := fun y => rfl, right_inv := by rintro ⟨⟨i, y⟩, rfl⟩; rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  exact Matrix.blockDiagonal'_apply_eq M k i j

theorem det_bd' {o : Type} [Fintype o] [DecidableEq o] {m : o → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (M : ∀ i, Matrix (m i) (m i) ℂ) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  letI L : LinearOrder o := LinearOrder.lift' (Fintype.equivFin o) (Fintype.equivFin o).injective
  have h := det_bd M
  convert h

section Face
variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {V : Type} [Fintype V] [LinearOrder V] {Φ : Finset (Finset V)} {ρ : V → U} {g : U →ₗ[ℂ] U} {π : Equiv.Perm V}

/-- The factor of `det(1 - t g)` that belongs to a fixed face. -/
theorem face_det (hY : IsComplex Φ) (hind : ∀ F ∈ Φ, LinearIndependent ℂ (fun v : F => ρ v)) (hρ : ∀ F ∈ Φ, ∀ v ∈ F, ρ (π v) = g (ρ v))
    {A : Finset (AtomOf V)} (hA : A ∈ orbitC Φ π) :
    ∑ a ∈ A, wt a ≤ Module.finrank ℂ U ∧ ∃ q : Polynomial ℂ, q.natDegree ≤ Module.finrank ℂ U - ∑ a ∈ A, wt a ∧
      detRev g = (∏ a ∈ A, (1 - Polynomial.X ^ wt a)) * q ∧
      q.coeff (Module.finrank ℂ U - ∑ a ∈ A, wt a) = (-1) ^ A.card * ((-1) ^ Module.finrank ℂ U * LinearMap.det g) := by
  classical
  have hF := (mem_orbitC_iff.1 hA).2
  have hat : ∀ a : A, a.1.val ∈ atoms Φ π := fun a => mem_atom π hA a.2
  have hne : ∀ a : A, a.1.val.Nonempty := fun a => (mem_atoms_iff.1 (hat a)).2.1
  let v : A → V := fun a => (hne a).choose
  have hv : ∀ a : A, v a ∈ a.1.val := fun a => (hne a).choose_spec
  have hw : ∀ a : A, wt a.1 = a.1.val.card := fun a => wt_eq π hA a.2
  let ι := Σ a : A, Fin (wt a.1)
  have hcyc := fun a : A => atom_cycle hY π (hat a) (hv a)
  have hmem : ∀ x : ι, π^[x.2.val] (v x.1) ∈ A.biUnion AtomOf.val := fun x =>
    Finset.mem_biUnion.2 ⟨x.1.1, x.1.2, (hcyc x.1).1 _⟩
  let e : ι → (A.biUnion AtomOf.val : Finset V) := fun x => ⟨π^[x.2.val] (v x.1), hmem x⟩
  have he : Function.Injective e := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hab
    have h1 : π^[i.val] (v a) = π^[j.val] (v b) := congrArg Subtype.val hab
    have h2 : a = b := by
      apply Subtype.ext
      exact atom_eq hY π hA a.2 b.2 ((hcyc a).1 i.val) (h1 ▸ (hcyc b).1 j.val)
    subst h2
    have h3 : i.val = j.val := (hcyc a).2.1 (Set.mem_Iio.2 ((hw a) ▸ i.isLt)) (Set.mem_Iio.2 ((hw a) ▸ j.isLt)) h1
    rw [Fin.ext h3]
  let z : ι → U := fun x => ρ (π^[x.2.val] (v x.1))
  have hz : LinearIndependent ℂ z := (hind _ hF).comp e he
  have hwpos : ∀ a : A, 0 < wt a.1 := fun a => wt_pos _
  have hgz : ∀ (a : A) (i : Fin (wt a.1)), g (z ⟨a, i⟩) = z ⟨a, ⟨(i.val + 1) % wt a.1, Nat.mod_lt _ (hwpos a)⟩⟩ := by
    intro a i
    change g (ρ (π^[i.val] (v a))) = ρ (π^[(i.val + 1) % wt a.1] (v a))
    rw [← hρ _ hF _ (hmem ⟨a, i⟩), ← Function.iterate_succ_apply' π]
    by_cases h : i.val + 1 < wt a.1
    · rw [Nat.mod_eq_of_lt h]
    · have h1 : i.val + 1 = wt a.1 := by have := i.isLt; omega
      rw [h1, Nat.mod_self, Nat.succ_eq_add_one, h1, hw a, (hcyc a).2.2.1]; rfl
  let b := Module.Basis.sumExtend hz
  have hbl : ∀ x, b (Sum.inl x) = z x := fun x => by simp [b, Module.Basis.sumExtend]; rfl
  haveI : Finite (ι ⊕ Module.Basis.sumExtendIndex hz) := Module.Finite.finite_basis b
  haveI : Finite (Module.Basis.sumExtendIndex hz) := Finite.of_injective (Sum.inr : _ → ι ⊕ Module.Basis.sumExtendIndex hz) Sum.inr_injective
  letI : Fintype (Module.Basis.sumExtendIndex hz) := Fintype.ofFinite _
  let M := LinearMap.toMatrix b b g
  let K : Matrix ι ι ℂ := Matrix.blockDiagonal' fun a : A => cyc (wt a.1)
  let D := M.toBlocks₂₂
  have hcol : ∀ (a : A) (i : Fin (wt a.1)) y, M y (Sum.inl ⟨a, i⟩) = if (Sum.inl ⟨a, ⟨(i.val + 1) % wt a.1, Nat.mod_lt _ (hwpos a)⟩⟩ : ι ⊕ _) = y then 1 else 0 := by
    intro a i y
    change LinearMap.toMatrix b b g y (Sum.inl ⟨a, i⟩) = _
    rw [LinearMap.toMatrix_apply, hbl, hgz, ← hbl, b.repr_self, Finsupp.single_apply]
  have hM : M = Matrix.fromBlocks K M.toBlocks₁₂ 0 D := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    congr 1
    · ext ⟨c, j⟩ ⟨a, i⟩
      change M (Sum.inl ⟨c, j⟩) (Sum.inl ⟨a, i⟩) = _
      rw [hcol]
      change _ = Matrix.blockDiagonal' (fun a : A => cyc (wt a.1)) ⟨c, j⟩ ⟨a, i⟩
      by_cases hac : c = a
      · subst hac
        rw [Matrix.blockDiagonal'_apply_eq]
        unfold cyc
        refine if_congr ?_ rfl rfl
        constructor
        · intro h
          have h1 := Sum.inl_injective h
          have h2 := eq_of_heq (Sigma.mk.inj h1).2
          exact (congrArg Fin.val h2).symm
        · intro h
          congr 2
          exact Fin.ext h.symm
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hac, if_neg]
        intro h
        exact hac (congrArg Sigma.fst (Sum.inl_injective h)).symm
    · ext y ⟨a, i⟩
      change M (Sum.inr y) (Sum.inl ⟨a, i⟩) = 0
      rw [hcol, if_neg]; exact fun h => by cases h
  have hprod : detRev g = (∏ a ∈ A, (1 - Polynomial.X ^ wt a)) * D.charpolyRev := by
    apply Polynomial.funext
    intro t
    rw [detRev_matrix b, eval_rev, Polynomial.eval_mul, eval_rev, Polynomial.eval_prod]
    change (1 - t • M).det = _
    have h1 : 1 - t • M = Matrix.fromBlocks (1 - t • K) (-(t • M.toBlocks₁₂)) 0 (1 - t • D) := by
      conv_lhs => rw [hM]
      rw [Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [h1, Matrix.det_fromBlocks_zero₂₁]
    congr 1
    have h2 : 1 - t • K = Matrix.blockDiagonal' fun a : A => 1 - t • cyc (wt a.1) := by
      change 1 - t • Matrix.blockDiagonal' (fun a : A => cyc (wt a.1)) = _
      rw [← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_sub]; rfl
    rw [h2, det_bd', ← Finset.prod_coe_sort A (fun a => Polynomial.eval t (1 - Polynomial.X ^ wt a))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [det_cyc _ (hwpos a)]; simp
  have hcard : Module.finrank ℂ U = ∑ a ∈ A, wt a + Fintype.card (Module.Basis.sumExtendIndex hz) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort A wt]
  have hDdeg : D.charpolyRev.natDegree ≤ Fintype.card (Module.Basis.sumExtendIndex hz) := by
    rw [← Matrix.reverse_charpoly]
    exact (Polynomial.reverse_natDegree_le _).trans (Matrix.charpoly_natDegree_eq_dim D).le
  have hsub : Module.finrank ℂ U - ∑ a ∈ A, wt a = Fintype.card (Module.Basis.sumExtendIndex hz) := by omega
  refine ⟨by omega, D.charpolyRev, by rw [hsub]; exact hDdeg, hprod, ?_⟩
  have h1 := (detRev_top g).2
  have h2 := prod_top A wt
  have h3 : (detRev g).coeff (Module.finrank ℂ U) = (-1) ^ A.card * D.charpolyRev.coeff (Fintype.card (Module.Basis.sumExtendIndex hz)) := by
    rw [hprod, hcard, Polynomial.coeff_mul_add_eq_of_natDegree_le h2.1 hDdeg, h2.2 fun a _ => wt_pos a]
  rw [h1] at h3
  rw [hsub, h3, ← mul_assoc, ← mul_pow]
  norm_num

/-- The product of `det(1 - t g)` with the trace series of the face ring. -/
theorem h6_series (hY : IsComplex Φ) (hind : ∀ F ∈ Φ, LinearIndependent ℂ (fun v : F => ρ v)) (hρ : ∀ F ∈ Φ, ∀ v ∈ F, ρ (π v) = g (ρ v))
    (hs : Stable π (faceIdeal ℂ Φ)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ Module.finrank ℂ U ∧ (detRev g : PowerSeries ℂ) * gser π (faceIdeal ℂ Φ) hs = (Q : PowerSeries ℂ) ∧
      Q.coeff (Module.finrank ℂ U) = (-1) ^ Module.finrank ℂ U * LinearMap.det g * ∑ A ∈ orbitC Φ π, (-1) ^ A.card := by
  classical
  set n := Module.finrank ℂ U with hn
  have h1 : ∀ A : orbitC Φ π, ∃ q : Polynomial ℂ, ∑ a ∈ A.1, wt a ≤ n ∧ q.natDegree ≤ n - ∑ a ∈ A.1, wt a ∧ detRev g = (∏ a ∈ A.1, (1 - Polynomial.X ^ wt a)) * q ∧
      q.coeff (n - ∑ a ∈ A.1, wt a) = (-1) ^ A.1.card * ((-1) ^ n * LinearMap.det g) := fun A => by
    obtain ⟨h, q, h2⟩ := face_det hY hind hρ A.2
    exact ⟨q, h, h2⟩
  choose q hq1 hq2 hq3 hq4 using h1
  refine ⟨∑ A : orbitC Φ π, Polynomial.X ^ (∑ a ∈ A.1, wt a) * q A, ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun A _ => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := hq1 A; have := hq2 A; omega
  · have hne : (∏ a : AtomOf V, (1 - PowerSeries.X ^ wt a) : PowerSeries ℂ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun a _ h => ?_
      have := congrArg (PowerSeries.coeff 0) h
      rw [map_sub, PowerSeries.coeff_X_pow, if_neg (wt_pos a).ne, sub_zero] at this
      simp at this
    apply mul_right_cancel₀ hne
    have h2 : gser π (faceIdeal ℂ Φ) hs = PowerSeries.mk (fun d => (wcount (orbitC Φ π) wt d : ℂ)) := by
      unfold gser
      congr 1; funext d
      rw [gtr_faceIdeal (fun s hs t ht => hY.2 s hs t ht) π hs d, count_atoms hY π d]
    rw [mul_assoc, h2, wseries _ _ wt_pos, Finset.mul_sum]
    have hcoe : ((∑ A : orbitC Φ π, Polynomial.X ^ (∑ a ∈ A.1, wt a) * q A : Polynomial ℂ) : PowerSeries ℂ) =
        ∑ A : orbitC Φ π, PowerSeries.X ^ (∑ a ∈ A.1, wt a) * (q A : PowerSeries ℂ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp
    rw [hcoe, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h3 : (detRev g : PowerSeries ℂ) = (∏ a ∈ A.1, (1 - PowerSeries.X ^ wt a)) * (q A : PowerSeries ℂ) := by
      conv_lhs => rw [hq3 A]
      rw [Polynomial.coe_mul]
      congr 1
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp
    rw [h3, ← Finset.prod_mul_prod_compl A.1 (fun a => (1 - PowerSeries.X ^ wt a : PowerSeries ℂ)), Finset.prod_pow_eq_pow_sum]
    ring
  · rw [Polynomial.finsetSum_coeff, Finset.mul_sum, ← Finset.sum_coe_sort (orbitC Φ π)]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h2 : n = (n - ∑ a ∈ A.1, wt a) + ∑ a ∈ A.1, wt a := by have := hq1 A; omega
    conv_lhs => rw [h2]
    rw [Polynomial.coeff_X_pow_mul, hq4]; ring

end Face
end FCHSIX

/-! ## Proof part 8 -/

namespace FCHSIX
open F1 F16 F16.OrbitApi

attribute [local instance] F16.AtomOf.linearOrder

section Trace
variable {V : Type} [Fintype V] [LinearOrder V] {Φ : Finset (Finset V)} {π : Equiv.Perm V}

theorem mem_lat (O : Finset V) : O ∈ LCTRO.atoms Φ π ↔ (∃ v, LCTRO.orbit π v = O) ∧ O ∈ Φ := by
  unfold LCTRO.atoms; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]

theorem mem_lorb (u v : V) : u ∈ LCTRO.orbit π v ↔ π.SameCycle v u := by
  unfold LCTRO.orbit; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_lK (A : Finset (Finset V)) : A ∈ LCTRO.K Φ π ↔ A ⊆ LCTRO.atoms Φ π ∧ LCTRO.U A ∈ Φ := by
  unfold LCTRO.K; simp only [Finset.mem_filter, Finset.mem_powerset]

theorem lU_image (A : Finset (AtomOf V)) (B : Finset (Finset V)) (h : ∀ O, O ∈ B ↔ ∃ a ∈ A, a.val = O) : LCTRO.U B = A.biUnion AtomOf.val := by
  unfold LCTRO.U
  ext v
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨O, hO, hv⟩
    obtain ⟨a, ha, rfl⟩ := (h O).1 hO
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩; exact ⟨a.val, (h _).2 ⟨a, ha, rfl⟩, hv⟩

theorem atoms_same (hY : IsComplex Φ) (O : Finset V) : O ∈ LCTRO.atoms Φ π ↔ O ∈ atoms Φ π := by
  rw [mem_lat]
  constructor
  · rintro ⟨⟨v, rfl⟩, hO⟩
    have hmem : ∀ u, u ∈ LCTRO.orbit π v ↔ π.SameCycle v u := fun u => mem_lorb u v
    refine mem_atoms_iff.2 ⟨hO, ⟨v, (hmem v).2 (Equiv.Perm.SameCycle.refl _ _)⟩, ?_, ?_⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact (hmem _).2 (Equiv.Perm.sameCycle_apply_right.2 ((hmem y).1 hy))
      · rw [Finset.card_image_of_injective _ π.injective]
    · intro t _ hts ⟨u, hu⟩ hst
      apply hts.antisymm
      intro w hw
      have h1 : π.SameCycle u w := ((hmem u).1 (hts hu)).symm.trans ((hmem w).1 hw)
      obtain ⟨i, hi⟩ := h1.exists_nat_pow_eq
      rw [← hi]
      have h2 : ∀ i : ℕ, (π ^ i) u ∈ t := by
        intro i
        induction i with
        | zero => exact hu
        | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hst]; exact Finset.mem_image_of_mem _ ih
      exact h2 i
  · intro hO
    obtain ⟨hOΦ, ⟨v, hv⟩, -, -⟩ := mem_atoms_iff.1 hO
    refine ⟨⟨v, ?_⟩, hOΦ⟩
    obtain ⟨h1, -, -, h4⟩ := atom_cycle hY π hO hv
    ext u
    rw [mem_lorb]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow]; exact h1 i
    · intro h
      rw [h4] at h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨(i : ℤ), ?_⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow]

theorem rchi_same (hY : IsComplex Φ) : LCTRO.rchiK Φ π = -∑ A ∈ orbitC Φ π, (-1 : ℚ) ^ A.card := by
  unfold LCTRO.rchiK
  rw [Finset.sum_neg_distrib]
  congr 1
  symm
  have hval : Function.Injective (AtomOf.val : AtomOf V → Finset V) := fun a b h => by cases a; cases b; exact congrArg AtomOf.mk h
  have hmk : Function.Injective (AtomOf.mk : Finset V → AtomOf V) := fun a b h => congrArg AtomOf.val h
  refine Finset.sum_bij (fun A _ => A.image AtomOf.val) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_lK, lU_image A _ fun O => Finset.mem_image]
    refine ⟨fun O hO => ?_, (mem_orbitC_iff.1 hA).2⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hO
    exact (atoms_same hY _).2 (mem_atom π hA ha)
  · intro A _ A' _ h; exact Finset.image_injective hval h
  · intro B hB
    rw [mem_lK] at hB
    have h1 : (B.image AtomOf.mk).image AtomOf.val = B := by
      rw [Finset.image_image]; exact Finset.image_id
    refine ⟨B.image AtomOf.mk, mem_orbitC_iff.2 ⟨?_, ?_⟩, h1⟩
    · intro a ha
      obtain ⟨O, hO, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_map.2 ⟨O, (atoms_same hY O).1 (hB.1 hO), rfl⟩
    · rw [← lU_image (B.image AtomOf.mk) B fun O => ?_]
      · exact hB.2
      · constructor
        · intro hO; exact ⟨⟨O⟩, Finset.mem_image_of_mem _ hO, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨O, hO, rfl⟩ := Finset.mem_image.1 ha
          exact hO
  · intro A _; rw [Finset.card_image_of_injective _ hval]

end Trace

theorem trace_sub {H : Type} [AddCommGroup H] [Module ℚ H] [Subsingleton H] (f : H →ₗ[ℚ] H) : LinearMap.trace ℚ H f = 0 := by
  rw [Subsingleton.elim f 0, map_zero]

theorem h6P : H6_GEN := by
  intro U _ _ _ V _ _ Φ ρ g π hY hind hρ hst
  have hX : LCTRO.IsCx Φ := fun s hs t ht => hY.2 s hs t ht
  have hmap : ∀ s ∈ Φ, s.map π.toEmbedding ∈ Φ := fun s hs => by
    have := hst s hs
    rwa [show s.map π.toEmbedding = s.image π from Finset.map_eq_image _ _]
  obtain ⟨hex, htr⟩ := LCTRO.unitProof_TRO V Φ π hX hmap
  have hs : Stable π (faceIdeal ℂ Φ) := stable_faceIdeal (fun s hs t ht => hY.2 s hs t ht) π
    (symm_iff (ρ := fun _ : V => (0 : ℝ)) (σ := 0) ⟨fun _ _ _ _ => rfl, hst⟩)
  obtain ⟨Q, h1, h2, h3⟩ := h6_series hY hind hρ hs
  refine ⟨hex, hs, Q, h1, h2, h3, fun φ hφ => ?_⟩
  have h4 := htr φ hφ
  rw [rchi_same hY] at h4
  have h5 : ∑ A ∈ orbitC Φ π, (-1 : ℚ) ^ A.card = ∑ k ∈ Finset.range (Fintype.card V + 1), (-1) ^ k * LinearMap.trace ℚ (LCTRO.H V Φ k) (φ k) := by
    rw [← neg_inj, ← h4, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h6 : (∑ A ∈ orbitC Φ π, (-1 : ℂ) ^ A.card) = ∑ k ∈ Finset.range (Fintype.card V + 1), (-1) ^ k * ((LinearMap.trace ℚ (LCTRO.H V Φ k) (φ k) : ℚ) : ℂ) := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h5
  refine ⟨by rw [h3, h6], fun hc => ?_⟩
  set n := Module.finrank ℂ U
  have h7 : ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℂ) ^ k * ((LinearMap.trace ℚ (LCTRO.H V Φ k) (φ k) : ℚ) : ℂ) =
      (-1) ^ n * ((LinearMap.trace ℚ _ (φ n) : ℚ) : ℂ) := by
    refine Finset.sum_eq_single n (fun k _ hk => ?_) (fun hn => ?_)
    · haveI := hc k hk
      rw [trace_sub, Rat.cast_zero, mul_zero]
    · have hlt : Fintype.card V < n := by rw [Finset.mem_range] at hn; omega
      haveI : IsEmpty (LCTRO.Fc V Φ n) := ⟨fun s => by have := Finset.card_le_univ s.1; have := s.2.2; omega⟩
      haveI : Subsingleton (LCTRO.H V Φ n) := by
        unfold LCTRO.H
        haveI : Subsingleton (LCTRO.Z V Φ n) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
        exact (Submodule.Quotient.mk_surjective _).subsingleton
      rw [trace_sub, Rat.cast_zero, mul_zero]
  rw [h3, h6, h7]
  have : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (LinearMap.det g * ((LinearMap.trace ℚ _ (φ n) : ℚ) : ℂ)) * this

end FCHSIX

namespace FCHSIX
open F1 F16 F16.OrbitApi

attribute [local instance] F16.AtomOf.linearOrder

theorem orbitsP : ORBITS := by
  intro V _ _ Φ π hY
  refine ⟨(F16.orbitC_faces Φ π hY).1, (F16.orbitC_faces Φ π hY).2, fun A hA a ha v hv u => ?_⟩
  obtain ⟨h1, -, -, h4⟩ := atom_cycle hY π (mem_atom π hA ha) hv
  constructor
  · intro h
    rw [h4] at h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow]
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow]; exact h1 i

theorem unitProof_FCHSIX : UNIT_FCHSIX := ⟨h6P, fun _ _ _ _ g t => detRev_eval g t, orbitsP⟩

end FCHSIX
