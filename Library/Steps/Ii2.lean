/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Carter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace II2

open F1 F16 FUSS PRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The complex of the bridge lemma: the faces `{(a, w λ(a)) : -/
noncomputable def lamC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Finset (Finset (CPFVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  ((gammaC χ) ×ˢ (Finset.univ : Finset W)).image fun p =>
    p.1.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs p.2 (TWU.lamV χ a)⟩ : CPFVtx B)

end Defs

/-- Lemma (i), first identity: `(c_w - c_b) λ(v) = v` for every `v`. -/
def LAM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (v : B →₀ ℝ),
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ v) -
      CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ v) = v

/-- The bridge lemma, first two sentences: for every face `f` of `Δ` (`m = 1`) and every `p` as in [4, Prop. 2.17]
(`prodF`), `Fix(f̄)` is spanned by the `λ(a)`, `a ∈ f`, and `W_f̄` is the pointwise stabiliser of `{λ(a) : a ∈ f}`. -/
def FIXSPAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)), f ∈ gammaM χ 1 → ∀ p ∈ prodF cs χ f,
    fixSp cs (kreweras χ p) = Submodule.span ℝ ((fun a => TWU.lamV χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ))) ∧
    ∀ u : W, u ∈ ncPar cs (kreweras χ p) ↔
      ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs u (TWU.lamV χ a.1) = TWU.lamV χ a.1

open Classical in
/-- The bridge lemma, the isomorphism: `(w W_f̄, f) ↦ {(a, w λ(a)) : a ∈ f}` is a bijection of the printed `CPF`
(`m = 1`) onto `lamC`, and `Φ x ⊆ Φ y ↔ x ≤ y`. -/
def ISO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
    ∃ Φ : Set W × Finset ((B →₀ ℝ) × ℕ) → Finset (CPFVtx B),
      (∀ f ∈ gammaM χ 1, ∀ p ∈ prodF cs χ f, ∀ w : W,
        Φ (coset w (ncPar cs (kreweras χ p)), f) =
          f.image fun a => (⟨a.1, CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a.1)⟩ : CPFVtx B)) ∧
      Set.BijOn Φ (cpfP cs χ 1) (↑(lamC cs χ) : Set (Finset (CPFVtx B))) ∧
      (∀ x ∈ cpfP cs χ 1, ∀ y ∈ cpfP cs χ 1, (Φ x ⊆ Φ y ↔ LeP x y))

def SAMEC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), lamC cs χ = cpf cs χ

def UNIT_II2 : Prop := LAM ∧ FIXSPAN ∧ (AT23 → ISO) ∧ SAMEC

end II2

namespace HXII2Aux

open F1 F16 FUSS PRINTBR HXPRINTBR

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder

section A

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_gammaM [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) :
    f ∈ gammaM χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatM χ m a b := by
  unfold gammaM
  simp only [Finset.mem_filter, Finset.mem_powerset]

theorem rot_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (n : ℕ) (a : B →₀ ℝ) : (rotM χ 1)^[n] (a, 1) = ((Rphi χ)^[n] a, 1) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    exact ite_eq_right fun h => lt_irrefl _ h.2

theorem compat_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : CompatM χ 1 (a, 1) (b, 1) ↔ Compat χ a b := by
  unfold CompatM Compat
  simp only [rot_one, Prod.mk.injEq, and_true]

theorem label_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : (B →₀ ℝ) × ℕ) : a ∈ labelsM cs 1 ↔ a.1 ∈ aPos cs ∧ a.2 = 1 := by
  unfold labelsM
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, _⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega, by omega⟩, Or.inr h2⟩

open Classical in
theorem gamma_one [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : gammaM χ 1 = (gammaC χ).image (fun f => f.image fun a => (a, 1)) := by
  ext f
  rw [mem_gammaM, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' (a) (ha : a ∈ f) : a.1 ∈ aPos cs ∧ a = (a.1, 1) := by
      have := (label_one cs a).1 (h1 ha)
      exact ⟨this.1, Prod.ext rfl this.2⟩
    refine ⟨f.image Prod.fst, (CpfApi.mem_gammaC_iff χ _).2 ⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact (h1' a ha).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
      have := h2 a ha a' ha' (fun h => hne (h ▸ rfl))
      rw [(h1' a ha).2, (h1' a' ha').2, compat_one] at this
      exact this
    · rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := f)]
      exact Finset.image_congr fun a ha => (h1' a ha).2.symm
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := (CpfApi.mem_gammaC_iff χ g).1 hg
    refine ⟨fun a ha => ?_, fun a ha b hb hne => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      exact (label_one cs _).2 ⟨h1 hc, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hb
      exact (compat_one χ c c').2 (h2 c hc c' hc' fun h => hne (h ▸ rfl))

/-! The map `λ`. -/

theorem g_mul (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (a * b) v =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b v) := by
  rw [map_mul]; rfl

theorem lam_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    TWU.lamV χ a = CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) :=
  LD1Aux.lam_eq_cw_xv cs χ a

theorem lam_pt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (a : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a) =
      CoxeterSystem.geometricRepresentation cs (w * χ.prod false) (xv χ a) := by
  rw [lam_eq, g_mul]

theorem lam_back [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W) (a : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (u * χ.prod false) (TWU.lamV χ a) =
      CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
  have h : χ.prod false * χ.prod false = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) false
  rw [lam_pt, mul_assoc, h, mul_one]

end A

theorem partLAM : II2.LAM := by
  intro B W _ _ M _ _ cs χ v
  have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ v) = xv χ v := by
    rw [lam_eq]; exact invol cs χ false (xv χ v)
  have h2 : CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ v) =
      sg cs (coxC χ) (xv χ v) := by
    rw [lam_eq, ← g_mul]; rfl
  rw [h1, h2]
  exact xv_eq cs χ v

theorem partFIX : II2.FIXSPAN := by
  intro B W _ _ M _ _ cs χ f hf p hp
  have hC := CARTER.unitProof_CARTER.1
  refine ⟨?_, fun u => ?_⟩
  · ext v
    rw [fix_kre cs χ p v, keyfix hC cs χ hp]
    have himg : (fun a : (B →₀ ℝ) × ℕ => TWU.lamV χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ)) =
        (sg cs (χ.prod false)) '' ((fun a : (B →₀ ℝ) × ℕ => xv χ a.1) '' (f : Set ((B →₀ ℝ) × ℕ))) := by
      rw [Set.image_image]
      exact Set.image_congr fun a _ => lam_eq cs χ a.1
    rw [himg, Submodule.span_image, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨_, h, invol cs χ false v⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [invol cs χ false y]
  · rw [ncPar_iff hC cs χ hp u]
    constructor
    · intro h a ha
      rw [lam_eq cs χ]
      exact h a ha
    · intro h a ha
      have h' := h a ha
      rw [lam_eq cs χ] at h'
      exact h'

theorem partSAME : II2.SAMEC := by
  intro B W _ _ M _ _ cs χ
  ext s
  unfold II2.lamC cpf
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨g, z, hg, rfl⟩
    refine ⟨g, z * χ.prod false, hg, ?_⟩
    apply Finset.image_congr
    intro a _
    simp only
    rw [lam_pt]
  · rintro ⟨g, u, hg, rfl⟩
    refine ⟨g, u * χ.prod false, hg, ?_⟩
    apply Finset.image_congr
    intro a _
    simp only
    rw [lam_back]

theorem partISO : AT23 → II2.ISO := by
  intro hA B W _ _ M _ _ cs hirr χ
  classical
  have hC := CARTER.unitProof_CARTER.1
  let Φ : Set W × Finset ((B →₀ ℝ) × ℕ) → Finset (CPFVtx B) := fun x =>
    x.2.image fun a => (⟨a.1, CoxeterSystem.geometricRepresentation cs (rep x.1) (TWU.lamV χ a.1)⟩ : CPFVtx B)
  have hform : ∀ f ∈ gammaM χ 1, ∀ p ∈ prodF cs χ f, ∀ w : W,
      Φ (coset w (ncPar cs (kreweras χ p)), f) =
        f.image fun a => (⟨a.1, CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a.1)⟩ : CPFVtx B) := by
    intro f hf p hp w
    have hrep : rep (coset w (ncPar cs (kreweras χ p))) ∈ coset w (ncPar cs (kreweras χ p)) :=
      @Classical.epsilon_spec W (· ∈ coset w (ncPar cs (kreweras χ p))) ⟨w, self_mem_coset w (one_mem_ncPar cs _)⟩
    obtain ⟨y, hy, hyw⟩ := hrep
    have hfix := ((partFIX B W M cs χ f hf p hp).2 y).1 hy
    apply Finset.image_congr
    intro a ha
    show (⟨a.1, CoxeterSystem.geometricRepresentation cs (rep (coset w (ncPar cs (kreweras χ p)))) (TWU.lamV χ a.1)⟩ :
      CPFVtx B) = ⟨a.1, CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a.1)⟩
    rw [hyw, g_mul, hfix a ha]
  have hsub : ∀ f ∈ gammaM χ 1, ∀ f' ∈ gammaM χ 1, ∀ (P P' : (B →₀ ℝ) → (B →₀ ℝ)),
      (f.image fun a => (⟨a.1, P a.1⟩ : CPFVtx B)) ⊆ (f'.image fun a => (⟨a.1, P' a.1⟩ : CPFVtx B)) ↔
        f ⊆ f' ∧ ∀ a ∈ f, P' a.1 = P a.1 := by
    intro f hf f' hf' P P'
    have h1 : ∀ a ∈ f, a.2 = 1 := fun a ha => ((label_one cs a).1 (((mem_gammaM χ 1 f).1 hf).1 ha)).2
    have h1' : ∀ a ∈ f', a.2 = 1 := fun a ha => ((label_one cs a).1 (((mem_gammaM χ 1 f').1 hf').1 ha)).2
    constructor
    · intro h
      have key : ∀ a ∈ f, a ∈ f' ∧ P' a.1 = P a.1 := by
        intro a ha
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem (fun a => (⟨a.1, P a.1⟩ : CPFVtx B)) ha))
        have hr : b.1 = a.1 := congrArg CPFVtx.root hbe
        have hp : P' b.1 = P a.1 := congrArg CPFVtx.pt hbe
        have hba : b = a := Prod.ext hr (by rw [h1' b hb, h1 a ha])
        subst hba
        exact ⟨hb, hp⟩
      exact ⟨fun a ha => (key a ha).1, fun a ha => (key a ha).2⟩
    · rintro ⟨hs, hP⟩ v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_image.2 ⟨a, hs ha, by rw [hP a ha]⟩
  have hord : ∀ x ∈ cpfP cs χ 1, ∀ y ∈ cpfP cs χ 1, (Φ x ⊆ Φ y ↔ LeP x y) := by
    rintro _ ⟨f, hf, p, hp, w, rfl⟩ _ ⟨f', hf', p', hp', w', rfl⟩
    rw [hform f hf p hp w, hform f' hf' p' hp' w',
      hsub f hf f' hf' (fun b => CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ b))
        (fun b => CoxeterSystem.geometricRepresentation cs w' (TWU.lamV χ b)),
      LeP_iff hC cs χ hp hp']
    simp only [lam_pt cs χ]
  have hinj : ∀ x ∈ cpfP cs χ 1, ∀ y ∈ cpfP cs χ 1, Φ x = Φ y → x = y := by
    intro x hx y hy he
    have h1 := (hord x hx y hy).1 he.le
    have h2 := (hord y hy x hx).1 he.ge
    exact Prod.ext (Set.Subset.antisymm h2.1 h1.1) (Finset.Subset.antisymm h1.2 h2.2)
  refine ⟨Φ, hform, ⟨?_, hinj, ?_⟩, hord⟩
  · rintro _ ⟨f, hf, p, hp, w, rfl⟩
    rw [hform f hf p hp w]
    rw [gamma_one] at hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    rw [Finset.mem_coe, Finset.image_image]
    unfold II2.lamC
    exact Finset.mem_image.2 ⟨(g, w), Finset.mem_product.2 ⟨hg, @Finset.mem_univ W (Fintype.ofFinite W) _⟩, rfl⟩
  · intro s hs
    rw [Finset.mem_coe] at hs
    unfold II2.lamC at hs
    obtain ⟨⟨g, z⟩, hgz, rfl⟩ := Finset.mem_image.1 hs
    have hg : g ∈ gammaC χ := (Finset.mem_product.1 hgz).1
    have hf : g.image (fun a => (a, 1)) ∈ gammaM χ 1 := by
      rw [gamma_one]; exact Finset.mem_image_of_mem _ hg
    obtain ⟨p, hp⟩ := prodF_of_AT cs χ (hA B W M cs hirr χ 1 le_rfl _ hf)
    refine ⟨(coset z (ncPar cs (kreweras χ p)), g.image (fun a => (a, 1))), ⟨_, hf, p, hp, z, rfl⟩, ?_⟩
    rw [hform _ hf p hp z, Finset.image_image]
    rfl

end HXII2Aux

theorem II2.unitProof_II2 : II2.UNIT_II2 :=
  ⟨HXII2Aux.partLAM, HXII2Aux.partFIX, HXII2Aux.partISO, HXII2Aux.partSAME⟩
