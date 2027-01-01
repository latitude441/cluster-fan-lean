/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussray
public import Library.Steps.Fchsix
public import Library.Steps.G1d

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-! ### The complex on its vertex type -/

open Classical in
/-- The vertex set of `CPF^(m)(W)`. -/
noncomputable def vts (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Finset (FussVtx Q.B) := (cpfL Q.cs χ m).biUnion id

/-- The vertex type of `CPF^(m)(W)`. -/
abbrev Vt (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Type := {v : FussVtx Q.B // v ∈ vts Q χ m}

noncomputable instance instFintypeVt (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Fintype (Vt Q χ m) := Fintype.ofFinite _

noncomputable instance instLinearOrderVt (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : LinearOrder (Vt Q χ m) := Subtype.instLinearOrder _

open Classical in
/-- The faces of `CPF^(m)(W)` as sets of elements of the vertex type. -/
noncomputable def Xm (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Finset (Finset (Vt Q χ m)) :=
  (Finset.univ : Finset (Finset (Vt Q χ m))).filter fun s => s.map (Function.Embedding.subtype _) ∈ cpfL Q.cs χ m

/-! ### The linear map -/

/-- `V × V → V ⊗ ℂ = ℂ^B`, `(x, y) ↦ x + i y`. -/
noncomputable def toC {B : Type} (z : (B →₀ ℝ) × (B →₀ ℝ)) : B → ℂ := fun b => (z.1 b : ℂ) + (z.2 b : ℂ) * Complex.I

/-- The linear map `exp(-2πi j/(mh + 2)) w` of `ℂ^B`; the matrix of `w` is the matrix of the geometric representation in the basis of the simple roots. -/
noncomputable def gC (Q : CoxFactor) (χ : Bicolouring Q.cs) (m j : ℕ) (w : Q.G) : (Q.B → ℂ) →ₗ[ℂ] (Q.B → ℂ) :=
  Complex.exp (-(((2 * Real.pi * (j : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) •
    Matrix.toLin' ((LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))).map (fun x : ℝ => (x : ℂ)))

/-- `det_ℝ(1 - t g)` as a polynomial in `t`, `g` a complex linear map seen as a real one. -/
noncomputable def detRevR {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (g : U →ₗ[ℂ] U) : Polynomial ℝ :=
  haveI : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  (LinearMap.charpoly (g.restrictScalars ℝ)).reverse

def H6At (Q : CoxFactor) (χ : Bicolouring Q.cs) (m j : ℕ) (w : Q.G) : Prop :=
    ∃ (π : Equiv.Perm (Vt Q χ m)) (hs : FCHSIX.Stable π (FCHSIX.faceIdeal ℂ (Xm Q χ m)))
      (φ : (k : ℕ) → (LCTRO.H (Vt Q χ m) (Xm Q χ m) k →ₗ[ℚ] LCTRO.H (Vt Q χ m) (Xm Q χ m) k)) (P P2 : Polynomial ℂ),
      (∀ v, (π v : FussVtx Q.B) = rotT χ m (j, w) v) ∧ FCHSIX.IsHomAct (Xm Q χ m) π φ ∧
      (∀ k, k ≠ Fintype.card Q.B → Subsingleton (LCTRO.H (Vt Q χ m) (Xm Q χ m) k)) ∧
      (P.natDegree ≤ Fintype.card Q.B ∧
        (FCHSIX.detRev (gC Q χ m j w) : PowerSeries ℂ) * FCHSIX.gser π (FCHSIX.faceIdeal ℂ (Xm Q χ m)) hs = (P : PowerSeries ℂ) ∧
        P.coeff (Fintype.card Q.B) = LinearMap.det (gC Q χ m j w) * ((LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) : ℚ) : ℂ)) ∧
      (P2.natDegree ≤ 2 * Fintype.card Q.B ∧
        (((detRevR (gC Q χ m j w)).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) * FCHSIX.gser π (FCHSIX.faceIdeal ℂ (Xm Q χ m)) hs = (P2 : PowerSeries ℂ) ∧
        P2.coeff (2 * Fintype.card Q.B) = (-1) ^ Fintype.card Q.B * ((LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) : ℚ) : ℂ))

/-- every finite irreducible Coxeter system, every bicolouring, every `m ≥ 1`, every `R^j w`. -/
def H6_CPF : Prop := ∀ (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ), 1 ≤ m → ∀ (j : ℕ) (w : Q.G), H6At Q χ m j w

/-- `detRevR g` is `det_ℝ(1 - t g)`. -/
def DETR : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (g : U →ₗ[ℂ] U) (t : ℝ),
    (detRevR g).eval t = LinearMap.det (1 - t • (g.restrictScalars ℝ : U →ₗ[ℝ] U))

/-- What the linear map is: with `θ = 2πj/(mh + 2)`, `gC` takes `x + i y` to `exp(-iθ)(w x + i w y)`; its determinant is `exp(-iθ)^n det(w)`; -/
def GMAP : Prop :=
  ∀ (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ), 1 ≤ m →
    (∀ (j : ℕ) (w : Q.G),
      (∀ z, gC Q χ m j w (toC z) =
        Complex.exp (-(((2 * Real.pi * (j : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) • toC (wL Q.cs w z)) ∧
      LinearMap.det (gC Q χ m j w) = Complex.exp (-(((2 * Real.pi * (j : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) ^ Fintype.card Q.B *
        ((LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) : ℝ) : ℂ) ∧
      ∀ v ∈ vts Q χ m, toC (ray χ m false (rotT χ m (j, w) v)) = gC Q χ m j w (toC (ray χ m false v))) ∧
    ∀ F ∈ Xm Q χ m, LinearIndependent ℂ fun v : F => toC (ray χ m false ((v : Vt Q χ m) : FussVtx Q.B))

def UNIT_FCHSIXW : Prop := H6_CPF ∧ DETR ∧ GMAP

end FCHSIXW

/-! ## Proof part 1 -/

namespace FCHSIXW

open F1 F16 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section RFace
open Classical

variable (Q : CoxFactor) {m : ℕ}

/-- For `m = 1` the rotation is two half-steps. -/
theorem RR_one {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q 1 d v.1) : RR Q 1 d v = hit Q 1 2 d v := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  change _ = HS Q 1 (!d) (HS Q 1 d ((b, c), p))
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    obtain rfl : c = 1 := by omega
    by_cases hf : P1MK.Fst Q d b
    · obtain ⟨j, hj, rfl⟩ := hf
      rw [RR_fst_m ⟨j, hj, rfl⟩ le_rfl, HS_fst hj le_rfl, ite_eq_right (by omega), HS_zero]
    · rw [RR_ord_m hf le_rfl, HS_ord hf le_rfl]
      by_cases hs : Sn Q d (col Q (!d) b)
      · rw [ite_eq_left hs]
        obtain ⟨i, hi, he⟩ := hs
        rw [he, HS_fst (by rw [hi]; cases d <;> simp) le_rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right hs, HS_ord (fun h => hs (fst_bb.1 h)) le_rfl, Bool.not_not]
  · dsimp only at h0 he
    subst h0 he
    rw [RR_zero, HS_zero, HS_fst (by rw [hi]; cases d <;> simp) (by omega), ite_eq_right (by omega)]
  · dsimp only at h0 he
    subst h0 he
    rw [RR_fst_last ⟨j, hj, rfl⟩, HS_fst hj (by omega), ite_eq_right (by omega), HS_ord _ (by omega), Bool.not_not]
    rintro ⟨k, hk, he⟩
    rw [simple_inj Q he] at hj
    exact hk (ne_iff.1 hj)

/-- The opposition involution keeps the faces. -/
theorem eo_face {d : Bool} {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : Face Q m d g) : Face Q m (fr d (hh Q)) (g.image fun x => (eo Q x.1, x.2)) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact RO_lab (v := (x, 0)) (hg.1 x hx)
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    have h := hg.2 x hx x' hx' (fun h => hne (by rw [h]))
    unfold P1MK.Rel at h ⊢
    simp only [eo_E]
    exact h

/-- The rotation of a placed face, frame by frame. -/
theorem RR_placed (hm : 1 ≤ m) {d : Bool} {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : Face Q m d g) (z : Q.G) :
    ∃ g' z', Face Q m d g' ∧ g.image (fun y => RR Q m d (y, grp Q z (vec Q m d y))) = g'.image fun y => (y, grp Q z' (vec Q m d y)) := by
  rcases Nat.lt_or_ge 1 m with h2 | h2
  · obtain ⟨e, he⟩ : ∃ e, fr e (hh Q) = d := ⟨fr d (hh Q), fr_fr _ _⟩
    subst he
    obtain ⟨h, hh1, rfl⟩ := Hl_surj Q m (hh Q) e g hg
    obtain ⟨-, Ξ, hΞ⟩ := Hl_face Q m hm (hh Q) e h hh1
    refine ⟨h.image fun x => (eo Q x.1, x.2), z * Ξ * (W0 Q)⁻¹, eo_face Q hh1, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply]
    have h3 : (Hl Q m (hh Q) e x, grp Q z (vec Q m (fr e (hh Q)) (Hl Q m (hh Q) e x))) = hit Q m (hh Q) e (x, grp Q (z * Ξ) (vec Q m e x)) := by
      rw [hit_eq, hΞ x hx, map_smul, grp_mul]
    rw [h3, RHh' h2 (hh1.1 x hx)]
    unfold RO
    refine Prod.ext rfl ?_
    dsimp only
    have h4 : vec Q m (fr e (hh Q)) (eo Q x.1, x.2) = eo Q (vec Q m e x) := by
      unfold vec
      dsimp only
      rw [eo_L]
      split_ifs
      · rfl
      · rw [map_neg]
    rw [h4, eo_apply, map_neg, ← grp_mul]
    congr 3
    group
  · obtain rfl : m = 1 := by omega
    obtain ⟨h1, Ξ, hΞ⟩ := Hl_face Q 1 hm 2 d g hg
    have hfr : fr d 2 = d := by simp [fr]
    rw [hfr] at h1 hΞ
    refine ⟨g.image (Hl Q 1 2 d), z * Ξ⁻¹, h1, ?_⟩
    rw [Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply]
    rw [RR_one Q (hg.1 x hx), hit_eq, hΞ x hx]
    refine Prod.ext rfl ?_
    dsimp only
    rw [map_smul, ← grp_mul, inv_mul_cancel_right]

variable {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

include hχ hm in
/-- **The rotation keeps the faces of `CPF^(m)(W)`.** -/
theorem R_face {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ P1OF.cpfL Q.cs χ m) : t.image (R3EVEN.fuR χ m) ∈ P1OF.cpfL Q.cs χ m := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm t).1 ht
  obtain ⟨g', z', hg', h⟩ := RR_placed Q hm hg z
  refine (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨g', z', hg', ?_⟩
  have h2 := congrArg (Finset.image (cv Q m)) h
  rw [Finset.image_image, Finset.image_image] at h2
  rw [Finset.image_image]
  refine (Finset.image_congr fun y hy => ?_).trans h2
  simp only [Function.comp_apply]
  exact fuR_cv (rl Q hχ) hm (v := (y, _)) (hg.1 y hy)

include hχ hm in
/-- The group keeps the faces. -/
theorem W_face (w : Q.G) {t : Finset (FUSS.FussVtx Q.B)} (ht : t ∈ P1OF.cpfL Q.cs χ m) : t.image (R3EVEN.fuAct Q.cs w) ∈ P1OF.cpfL Q.cs χ m := by
  obtain ⟨g, z, hg, rfl⟩ := (mem_cpfL_d Q m (rl Q hχ) hm t).1 ht
  refine (mem_cpfL_d Q m (rl Q hχ) hm _).2 ⟨g, w * z, hg, ?_⟩
  rw [Finset.image_image]
  refine Finset.image_congr fun y _ => ?_
  simp only [Function.comp_apply]
  unfold R3EVEN.fuAct cv
  dsimp only
  rw [grp_mul]
  rfl

end RFace
end FCHSIXW

/-! ## Proof part 2 -/

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem toC_inj {B : Type} {z z' : (B →₀ ℝ) × (B →₀ ℝ)} (h : toC z = toC z') : z = z' := by
  have h1 : ∀ b, z.1 b = z'.1 b ∧ z.2 b = z'.2 b := fun b => by
    have := congrFun h b
    unfold toC at this
    exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
  exact Prod.ext (Finsupp.ext fun b => (h1 b).1) (Finsupp.ext fun b => (h1 b).2)

theorem toC_add {B : Type} (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : toC (z + z') = toC z + toC z' := by
  funext b; unfold toC; simp only [Prod.fst_add, Prod.snd_add, Finsupp.add_apply, Pi.add_apply]; push_cast; ring

theorem toC_smul {B : Type} (r : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : toC (r • z) = (r : ℂ) • toC z := by
  funext b; unfold toC; simp only [Prod.smul_fst, Prod.smul_snd, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem toC_zero {B : Type} : toC (0 : (B →₀ ℝ) × (B →₀ ℝ)) = 0 := by funext b; simp [toC]

theorem toC_sum {B ι : Type} (s : Finset ι) (f : ι → (B →₀ ℝ) × (B →₀ ℝ)) : toC (∑ i ∈ s, f i) = ∑ i ∈ s, toC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toC_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toC_add, ih]

theorem toC_rot {B : Type} (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : toC (ROTCM.rotL B θ z) = Complex.exp ((θ : ℂ) * Complex.I) • toC z := by
  funext b
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [ROTCM.rotL_apply]
  unfold toC
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (Complex.sin (θ : ℂ) * (z.2 b : ℂ)) * (-Complex.I_mul_I)

theorem toC_w (Q : CoxFactor) (w : Q.G) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :
    Matrix.toLin' ((LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))).map (fun x : ℝ => (x : ℂ))) (toC z) = toC (wL Q.cs w z) := by
  have key : ∀ (x : Q.B →₀ ℝ) (b : Q.B), (F16.CoxeterSystem.geometricRepresentation Q.cs w x) b =
      ∑ c, LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) b c * x c := by
    intro x b
    have h := congrFun (LinearMap.toMatrix_mulVec_repr Finsupp.basisSingleOne Finsupp.basisSingleOne
      (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) x) b
    exact h.symm
  funext b
  unfold toC wL
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.prodMap_apply]
  rw [show ((F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) z.1) b = _ from key z.1 b,
    show ((F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) z.2) b = _ from key z.2 b]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Complex independence from real independence of the vectors and their products with `i`. -/
theorem indC {B : Type} {ι : Type} [Fintype ι] (r : ι → (B →₀ ℝ) × (B →₀ ℝ))
    (h : LinearIndependent ℝ (Sum.elim r fun v => ROTCM.rotL B (Real.pi / 2) (r v))) : LinearIndependent ℂ fun v => toC (r v) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  have h1 := h (Sum.elim (fun v => (c v).re) fun v => (c v).im) (by
    apply toC_inj
    rw [Fintype.sum_sum_type, toC_add, toC_sum, toC_sum, toC_zero, ← hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [toC_smul, toC_smul, toC_rot, show (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I,
      smul_smul, ← add_smul, Complex.re_add_im])
  intro v
  exact Complex.ext (h1 (Sum.inl v)) (h1 (Sum.inr v))

section Vanish
open Classical P1MK HXR3EVENAux

variable (Q : CoxFactor) {m : ℕ} {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

include hχ hm in
theorem shell : SHL.Shellable (cpfL Q.cs χ m) ∧ (Fintype.card Q.B : ℤ) = dim (cpfL Q.cs χ m) + 1 := by
  have hkey : KeySys Q (gammaM Q.chi m) fun a => -HXRF.lam Q a.1 := by
    have h := whole_key Q m hm
    unfold KeySys at h ⊢
    simpa only [bf_neg, neg_eq_zero] using h
  obtain ⟨h1, h2⟩ := sheets Q _ _ hkey (cpfL Q.cs χ m) (fun s => by
    letI : Fintype Q.G := Fintype.ofFinite Q.G
    have hf (f : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : sheetFace Q (fun a => -HXRF.lam Q a.1) z f = pf χ f z := by
      rw [← Finset.coe_inj, sheet_coe]
      unfold pf
      rw [Finset.coe_image]
      refine Set.image_congr fun a _ => congrArg (FussVtx.mk a.1 a.2) ?_
      have h := L_lam Q hχ a.1 hm
      have h3 : L Q true a.1 = -HXRF.lam Q a.1 := by unfold L sg; simp
      rw [h3] at h
      rw [h]
      rfl
    unfold cpfL
    rw [Finset.mem_image, gammaP_eq Q hχ]
    constructor
    · rintro ⟨⟨f, z⟩, hp, rfl⟩
      exact ⟨f, (Finset.mem_product.1 hp).1, z, (hf f z).symm⟩
    · rintro ⟨f, hf1, z, rfl⟩
      exact ⟨(f, z), Finset.mem_product.2 ⟨hf1, Finset.mem_univ _⟩, (hf f z).symm⟩)
  exact HXSHCMAux.interval_shellable _ _ _ h1 h2

end Vanish

end FCHSIXW

/-! ## Proof part 3 -/

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Core
open Classical

variable (Q : CoxFactor) {m : ℕ} {χ : Bicolouring Q.cs}

theorem mem_vts {v : FussVtx Q.B} : v ∈ vts Q χ m ↔ ∃ t ∈ cpfL Q.cs χ m, v ∈ t := by unfold vts; simp

theorem mem_Xm {s : Finset (Vt Q χ m)} : s ∈ Xm Q χ m ↔ s.map (Function.Embedding.subtype _) ∈ cpfL Q.cs χ m := by unfold Xm; simp

theorem push_Xm : (Xm Q χ m).image (Finset.map (Function.Embedding.subtype _)) = cpfL Q.cs χ m := by
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact (mem_Xm Q).1 hs
  · intro ht
    have he : (t.subtype fun x => x ∈ vts Q χ m).map (Function.Embedding.subtype _) = t :=
      Finset.subtype_map_of_mem fun x hx => (mem_vts Q).2 ⟨t, ht, hx⟩
    exact ⟨_, (mem_Xm Q).2 (by rw [he]; exact ht), he⟩

variable (hχ : Q.chi = P1MKB.swapC χ) (hm : 1 ≤ m)

include hχ hm in
theorem cpfL_complex : IsComplex (cpfL Q.cs χ m) := (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ (shell Q hχ hm).1).1

include hχ hm in
theorem Xm_complex : IsComplex (Xm Q χ m) := by
  have h := cpfL_complex Q hχ hm
  refine ⟨(mem_Xm Q).2 (by rw [Finset.map_empty]; exact h.1), fun s hs t ht => (mem_Xm Q).2 (h.2 _ ((mem_Xm Q).1 hs) _ (Finset.map_subset_map.2 ht))⟩

include hχ hm in
theorem vanish (k : ℕ) (hk : k ≠ Fintype.card Q.B) : Subsingleton (LCTRO.H (Vt Q χ m) (Xm Q χ m) k) := by
  let e : Vt Q χ m ↪o FussVtx Q.B := { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
  obtain ⟨iso⟩ := HXSHCMAux.push_homology_equiv e (Xm Q χ m) ((k : ℤ) - 1)
  have he : (Xm Q χ m).image (Finset.map e.toEmbedding) = cpfL Q.cs χ m := push_Xm Q
  obtain ⟨h1, h2⟩ := shell Q hχ hm
  have hZ := HXG1DAux.homology_ne_dim _ (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ h1) ((k : ℤ) - 1) (by omega)
  have : Subsingleton (F1.homology ((Xm Q χ m).image (Finset.map e.toEmbedding)) ((k : ℤ) - 1)) := he.symm ▸ hZ
  exact HXG1DAux.hq_of_hz (Xm Q χ m) k iso.symm.injective.subsingleton

include hχ hm in
/-- `R^j w` keeps the faces. -/
theorem rot_face (p : ℕ × Q.G) {t : Finset (FussVtx Q.B)} (ht : t ∈ cpfL Q.cs χ m) : t.image (rotT χ m p) ∈ cpfL Q.cs χ m := by
  obtain ⟨j, w⟩ := p
  have h : ∀ j : ℕ, t.image (rotT χ m (j, w)) ∈ cpfL Q.cs χ m := by
    intro j
    induction j with
    | zero => exact W_face Q hχ hm w ht
    | succ j ih =>
      have h2 := R_face Q hχ hm ih
      rw [Finset.image_image] at h2
      have h3 : R3EVEN.fuR χ m ∘ rotT χ m (j, w) = rotT χ m (j + 1, w) := by
        funext v
        unfold rotT
        exact (Function.iterate_succ_apply' _ _ _).symm
      rw [h3] at h2
      exact h2
  exact h j

/-- The complex ray vector `ρ₁(v)` in `ℂ^B`. -/
noncomputable def rho (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (v : FussVtx Q.B) : Q.B → ℂ := toC (ray χ m false v)

include hχ hm in
theorem rho_rot (j : ℕ) (w : Q.G) {v : FussVtx Q.B} (hv : v ∈ vts Q χ m) : rho Q χ m (rotT χ m (j, w) v) = gC Q χ m j w (rho Q χ m v) := by
  have hv' : v ∈ verts (cpfL Q.cs χ m) := by
    obtain ⟨t, ht, h⟩ := (mem_vts Q).1 hv
    exact face_vert Q hχ hm ht h
  have h := congrArg toC (ray_row Q hχ hm (j, w) hv')
  rw [toC_rot, ← toC_w] at h
  unfold gC rho
  rw [LinearMap.smul_apply, ← h, smul_smul, ← Complex.exp_add]
  simp

include hχ hm in
theorem rot_inj (j : ℕ) (w : Q.G) {v v' : FussVtx Q.B} (hv : v ∈ vts Q χ m) (hv' : v' ∈ vts Q χ m) (h : rotT χ m (j, w) v = rotT χ m (j, w) v') : v = v' := by
  have conv : ∀ {v}, v ∈ vts Q χ m → v ∈ verts (cpfL Q.cs χ m) := fun hv => by
    obtain ⟨t, ht, h⟩ := (mem_vts Q).1 hv
    exact face_vert Q hχ hm ht h
  have h1 := ray_row Q hχ hm (j, w) (conv hv)
  have h2 := ray_row Q hχ hm (j, w) (conv hv')
  rw [h, h2] at h1
  have h3 : ray χ m false v' = ray χ m false v := by
    unfold wL at h1
    simp only [LinearMap.prodMap_apply] at h1
    exact Prod.ext (F16.Glue.geometricRepresentation_apply_injective Q.cs w (congrArg Prod.fst h1))
      (F16.Glue.geometricRepresentation_apply_injective Q.cs w (congrArg Prod.snd h1))
  exact (ray_inj Q hχ hm (conv hv) (conv hv') one_pos (by rw [one_smul]; exact h3.symm)).2

include hχ hm in
theorem perm (j : ℕ) (w : Q.G) : ∃ π : Equiv.Perm (Vt Q χ m), ∀ v, (π v : FussVtx Q.B) = rotT χ m (j, w) v := by
  have hmem : ∀ v : Vt Q χ m, rotT χ m (j, w) (v : FussVtx Q.B) ∈ vts Q χ m := by
    intro v
    obtain ⟨t, ht, h⟩ := (mem_vts Q).1 v.2
    exact (mem_vts Q).2 ⟨_, rot_face Q hχ hm (j, w) ht, Finset.mem_image_of_mem _ h⟩
  have hf : Function.Injective fun v : Vt Q χ m => (⟨_, hmem v⟩ : Vt Q χ m) := fun u v huv =>
    Subtype.ext (rot_inj Q hχ hm j w u.2 v.2 (congrArg Subtype.val huv))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hf), fun v => rfl⟩

end Core
end FCHSIXW

/-! ## Proof part 4 -/

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem eval_rev' {K κ : Type} [Field K] [Fintype κ] [DecidableEq κ] (D : Matrix κ κ K) (t : K) : D.charpolyRev.eval t = (1 - t • D).det := by
  unfold Matrix.charpolyRev
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite]
  exact mul_comm _ _

theorem rev_eval {K U : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U] (g : U →ₗ[K] U) (t : K) :
    (LinearMap.charpoly g).reverse.eval t = LinearMap.det (1 - t • g) := by
  classical
  let b := Module.finBasis K U
  have h1 : (LinearMap.charpoly g).reverse = (LinearMap.toMatrix b b g).charpolyRev := by
    rw [← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix]
  rw [h1, eval_rev', ← LinearMap.det_toMatrix b, map_sub, map_smul, LinearMap.toMatrix_one]

section Real
variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

theorem detRevR_map (g : U →ₗ[ℂ] U) :
    (detRevR g).map Complex.ofRealHom = FCHSIX.detRev g * (FCHSIX.detRev g).map (starRingEnd ℂ) := by
  haveI : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := Set.range fun t : ℝ => (t : ℂ)) ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
  rintro _ ⟨t, rfl⟩
  change Polynomial.eval (t : ℂ) _ = Polynomial.eval (t : ℂ) _
  rw [Polynomial.eval_mul]
  have h1 : Polynomial.eval (t : ℂ) ((detRevR g).map Complex.ofRealHom) = (((detRevR g).eval t : ℝ) : ℂ) :=
    Polynomial.eval_map_apply (f := Complex.ofRealHom) t
  have h2 : Polynomial.eval (t : ℂ) ((FCHSIX.detRev g).map (starRingEnd ℂ)) = starRingEnd ℂ ((FCHSIX.detRev g).eval (t : ℂ)) := by
    have := Polynomial.eval_map_apply (p := FCHSIX.detRev g) (f := starRingEnd ℂ) (t : ℂ)
    rwa [Complex.conj_ofReal] at this
  rw [h1, h2, FCHSIX.detRev_eval, Complex.mul_conj]
  congr 1
  unfold detRevR
  rw [rev_eval]
  have h3 : (1 : U →ₗ[ℝ] U) - t • g.restrictScalars ℝ = (1 - (t : ℂ) • g).restrictScalars ℝ := by
    ext x
    simp [LinearMap.sub_apply]
  rw [h3, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- The real form: `det_ℝ(1 - t g)` times the trace series. -/
theorem real_form (g : U →ₗ[ℂ] U) (hdet : ‖LinearMap.det g‖ = 1) (S : PowerSeries ℂ) (P : Polynomial ℂ) (hP : P.natDegree ≤ Module.finrank ℂ U)
    (h : (FCHSIX.detRev g : PowerSeries ℂ) * S = (P : PowerSeries ℂ)) (T : ℂ) (hT : P.coeff (Module.finrank ℂ U) = LinearMap.det g * T) :
    ∃ P2 : Polynomial ℂ, P2.natDegree ≤ 2 * Module.finrank ℂ U ∧ (((detRevR g).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) * S = (P2 : PowerSeries ℂ) ∧
      P2.coeff (2 * Module.finrank ℂ U) = (-1) ^ Module.finrank ℂ U * T := by
  obtain ⟨h1, h2⟩ := FCHSIX.detRev_top g
  have h3 : ((FCHSIX.detRev g).map (starRingEnd ℂ)).natDegree ≤ Module.finrank ℂ U := Polynomial.natDegree_map_le.trans h1
  refine ⟨P * (FCHSIX.detRev g).map (starRingEnd ℂ), ?_, ?_, ?_⟩
  · exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP h3)).trans (by omega)
  · rw [detRevR_map, Polynomial.coe_mul, Polynomial.coe_mul, ← h]
    ring
  · rw [two_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hP h3, hT, Polynomial.coeff_map, h2, map_mul, map_pow, map_neg, map_one]
    have h4 : LinearMap.det g * starRingEnd ℂ (LinearMap.det g) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hdet]; norm_num
    linear_combination ((-1) ^ Module.finrank ℂ U * T) * h4

end Real

section Det
variable (Q : CoxFactor) (χ : Bicolouring Q.cs) (m j : ℕ) (w : Q.G)

theorem det_gC : LinearMap.det (gC Q χ m j w) =
    Complex.exp (-(((2 * Real.pi * (j : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) ^ Fintype.card Q.B *
      ((LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) : ℝ) : ℂ) := by
  unfold gC
  rw [LinearMap.det_smul, LinearMap.det_toLin', Module.finrank_fintype_fun_eq_card]
  congr 1
  rw [← LinearMap.det_toMatrix Finsupp.basisSingleOne (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))]
  exact (RingHom.map_det Complex.ofRealHom _).symm

theorem det_w : ‖LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))‖ = 1 := by
  have h1 : LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs w : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) ^ orderOf w = 1 := by
    have hG : (F16.CoxeterSystem.geometricRepresentation Q.cs w) ^ orderOf w = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    have h2 := congrArg (fun f => LinearMap.det (f : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))) hG
    simpa using h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos w).ne').1 (by rw [← norm_pow, h1, norm_one])

theorem det_norm : ‖LinearMap.det (gC Q χ m j w)‖ = 1 := by
  rw [det_gC, norm_mul, norm_pow, Complex.norm_real, det_w, mul_one, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_pow]

end Det

theorem core_gen {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] {V : Type} [Fintype V] [LinearOrder V] {Φ : Finset (Finset V)} {ρ : V → U}
    {g : U →ₗ[ℂ] U} {π : Equiv.Perm V} (hY : IsComplex Φ) (hi : ∀ F ∈ Φ, LinearIndependent ℂ (fun v : F => ρ v))
    (he : ∀ F ∈ Φ, ∀ v ∈ F, ρ (π v) = g (ρ v)) (hst : ∀ F ∈ Φ, F.map π.toEmbedding ∈ Φ) (hdet : ‖LinearMap.det g‖ = 1) {n : ℕ} (hn : Module.finrank ℂ U = n)
    (hvan : ∀ k, k ≠ n → Subsingleton (LCTRO.H V Φ k)) :
    ∃ (hs : FCHSIX.Stable π (FCHSIX.faceIdeal ℂ Φ)) (φ : (k : ℕ) → (LCTRO.H V Φ k →ₗ[ℚ] LCTRO.H V Φ k)) (P P2 : Polynomial ℂ),
      FCHSIX.IsHomAct Φ π φ ∧
      (P.natDegree ≤ n ∧ (FCHSIX.detRev g : PowerSeries ℂ) * FCHSIX.gser π (FCHSIX.faceIdeal ℂ Φ) hs = (P : PowerSeries ℂ) ∧
        P.coeff n = LinearMap.det g * ((LinearMap.trace ℚ _ (φ n) : ℚ) : ℂ)) ∧
      (P2.natDegree ≤ 2 * n ∧
        (((detRevR g).map Complex.ofRealHom : Polynomial ℂ) : PowerSeries ℂ) * FCHSIX.gser π (FCHSIX.faceIdeal ℂ Φ) hs = (P2 : PowerSeries ℂ) ∧
        P2.coeff (2 * n) = (-1) ^ n * ((LinearMap.trace ℚ _ (φ n) : ℚ) : ℂ)) := by
  subst hn
  obtain ⟨⟨φ, hφ⟩, hs, P, h1, h2, -, h4⟩ := FCHSIX.unitProof_FCHSIX.1 U V Φ ρ g π hY hi he (fun F hF => by have h := hst F hF; rw [Finset.map_eq_image] at h; exact h)
  have h5 := (h4 φ hφ).2 hvan
  obtain ⟨P2, k1, k2, k3⟩ := real_form g hdet _ P h1 h2 _ h5
  exact ⟨hs, φ, P, P2, hφ, ⟨h1, h2, h5⟩, k1, k2, k3⟩

section Final
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (w : Q.G)

include hχ hm in
theorem stab {π : Equiv.Perm (Vt Q χ m)} (hπ : ∀ v, (π v : FussVtx Q.B) = rotT χ m (j, w) v) : ∀ F ∈ Xm Q χ m, F.map π.toEmbedding ∈ Xm Q χ m := by
  classical
  intro F hF
  rw [mem_Xm] at hF ⊢
  have h := rot_face Q hχ hm (j, w) hF
  convert h using 1
  ext v
  simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.subtype_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, ⟨u, hu, rfl⟩, (hπ u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨π u, ⟨u, hu, rfl⟩, hπ u⟩

include hχ hm in
theorem ind : ∀ F ∈ Xm Q χ m, LinearIndependent ℂ fun v : F => rho Q χ m (v : Vt Q χ m) := by
  classical
  intro F hF
  have h := indC _ (face_ind Q hχ hm ((mem_Xm Q).1 hF) false)
  let e : F → (F.map (Function.Embedding.subtype _) : Finset (FussVtx Q.B)) := fun v => ⟨v.1.1, Finset.mem_map.2 ⟨v.1, v.2, rfl⟩⟩
  exact h.comp e fun u v huv => Subtype.ext (Subtype.ext (congrArg (fun x => (x.1 : FussVtx Q.B)) huv))

include hχ hm in
theorem core : H6At Q χ m j w := by
  obtain ⟨π, hπ⟩ := perm Q hχ hm j w
  obtain ⟨hs, φ, P, P2, hφ, h1, h2⟩ := core_gen (ρ := fun v : Vt Q χ m => rho Q χ m v) (g := gC Q χ m j w) (Xm_complex Q hχ hm) (ind Q hχ hm)
    (fun F _ v _ => (congrArg (rho Q χ m) (hπ v)).trans (rho_rot Q hχ hm j w v.2)) (stab Q hχ hm j w hπ) (det_norm Q χ m j w)
    (Module.finrank_fintype_fun_eq_card ℂ) (vanish Q hχ hm)
  exact ⟨π, hs, φ, P, P2, hπ, hφ, vanish Q hχ hm, h1, h2⟩

end Final

theorem h6cpf : H6_CPF := fun Q χ _ hm j w => core (CoxFactor.mk Q.B Q.M Q.G Q.cs (P1MKB.swapC χ) Q.irr) (χ := χ) rfl hm j w

end FCHSIXW

namespace FCHSIXW

open F1 F16 F18 FUSS P1OF FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem detr : DETR := fun U _ _ _ g t => by
  haveI : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  exact rev_eval (g.restrictScalars ℝ) t

theorem gmap : GMAP := fun Q χ m hm => by
  let Q' : CoxFactor := CoxFactor.mk Q.B Q.M Q.G Q.cs (P1MKB.swapC χ) Q.irr
  refine ⟨fun j w => ⟨fun z => ?_, det_gC Q χ m j w, fun v hv => rho_rot Q' (χ := χ) rfl hm j w hv⟩, ind Q' (χ := χ) rfl hm⟩
  unfold gC
  rw [LinearMap.smul_apply, toC_w]

theorem unitProof_FCHSIXW : UNIT_FCHSIXW := ⟨h6cpf, detr, gmap⟩

end FCHSIXW
