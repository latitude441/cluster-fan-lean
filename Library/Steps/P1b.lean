/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1B

open F1 F16 FUSS PRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The complex of cluster parking functions of [1]: the pairs `(f, v W_f̄)`, `f` a face of JV's complex,
`f̄ = (∏ f)⁻¹ c`, `v ∈ W`. -/
def cpfJV [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set (Finset (B →₀ ℝ) × Set W) :=
  {x | ∃ f ∈ F48.gammaJV χ, ∃ v : W,
    x = (f, coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))))}

/-- The face order of [1]'s complex: `x` is a face of `y` if `f_x ⊆ f_y` and `v_y W_y ⊆ v_x W_x`. -/
def LeJV (x y : Finset (B →₀ ℝ) × Set W) : Prop := x.1 ⊆ y.1 ∧ y.2 ⊆ x.2

open Classical in
/-- `(f, v W_f̄) ↦ {(b, v x_b) : b ∈ f}` is an isomorphism of [1]'s complex onto `CPF(W)` that
commutes with `W`. -/
def ISOJV : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
    ∃ Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B),
      (∀ f ∈ F48.gammaJV χ, ∀ v : W,
        Φ (f, coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) =
          f.image fun b => (⟨b, CoxeterSystem.geometricRepresentation cs v (xv χ b)⟩ : CPFVtx B)) ∧
      Set.BijOn Φ (cpfJV cs χ) (↑(cpf cs χ) : Set (Finset (CPFVtx B))) ∧
      (∀ x ∈ cpfJV cs χ, ∀ y ∈ cpfJV cs χ, (Φ x ⊆ Φ y ↔ LeJV x y)) ∧
      (∀ (u : W), ∀ x ∈ cpfJV cs χ, (x.1, coset u x.2) ∈ cpfJV cs χ ∧
        Φ (x.1, coset u x.2) =
          (Φ x).image fun z => (⟨z.root, CoxeterSystem.geometricRepresentation cs u z.pt⟩ : CPFVtx B))

def UNIT_P1B : Prop := ISOJV

end P1B

namespace HXP1BAux

open F1 F16 FUSS PRINTBR HXPRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

section A

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem g_mul (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (a * b) v =
      CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs b v) := by
  rw [map_mul]; rfl

end A

open Classical in
theorem iso : P1B.ISOJV := by
  intro B W _ _ M _ _ cs hirr χ
  classical
  have hfC : ∀ f ∈ F48.gammaJV χ, f ∈ gammaC χ := fun f hf => by
    rw [← P1A.unitProof_P1A.1 B W M cs hirr χ]; exact hf
  have hCf : ∀ f ∈ gammaC χ, f ∈ F48.gammaJV χ := fun f hf => by
    rw [P1A.unitProof_P1A.1 B W M cs hirr χ]; exact hf

  have hnc : ∀ f ∈ F48.gammaJV χ, ∀ u : W,
      u ∈ ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) ↔ ∀ b ∈ f, sg cs u (xv χ b) = xv χ b := by
    intro f hf u
    have hspan := P1A.unitProof_P1A.2.1 B W M cs hirr χ f (hfC f hf)
    show fixSp cs _ ≤ fixSp cs u ↔ _
    rw [hspan, Submodule.span_le]
    constructor
    · intro h b hb
      exact mem_fix.1 (SetLike.mem_coe.1 (h (Set.mem_image_of_mem (xv χ) (Finset.mem_coe.2 hb))))
    · rintro h _ ⟨b, hb, rfl⟩
      exact SetLike.mem_coe.2 (mem_fix.2 (h b (Finset.mem_coe.1 hb)))
  let Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B) := fun x =>
    x.1.image fun b => (⟨b, CoxeterSystem.geometricRepresentation cs (rep x.2) (xv χ b)⟩ : CPFVtx B)
  have hform : ∀ f ∈ F48.gammaJV χ, ∀ v : W,
      Φ (f, coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) =
        f.image fun b => (⟨b, CoxeterSystem.geometricRepresentation cs v (xv χ b)⟩ : CPFVtx B) := by
    intro f hf v
    have hrep : rep (coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) ∈
        coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))) :=
      @Classical.epsilon_spec W (· ∈ coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))))
        ⟨v, self_mem_coset v (one_mem_ncPar cs _)⟩
    obtain ⟨y, hy, hyw⟩ := hrep
    have hfix := (hnc f hf y).1 hy
    apply Finset.image_congr
    intro b hb
    show (⟨b, CoxeterSystem.geometricRepresentation cs
        (rep (coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))))) (xv χ b)⟩ : CPFVtx B) =
      ⟨b, CoxeterSystem.geometricRepresentation cs v (xv χ b)⟩
    rw [hyw, g_mul, hfix b hb]
  have hsub : ∀ (f f' : Finset (B →₀ ℝ)) (Q Q' : (B →₀ ℝ) → (B →₀ ℝ)),
      (f.image fun b => (⟨b, Q b⟩ : CPFVtx B)) ⊆ (f'.image fun b => (⟨b, Q' b⟩ : CPFVtx B)) ↔
        f ⊆ f' ∧ ∀ b ∈ f, Q' b = Q b := by
    intro f f' Q Q'
    constructor
    · intro h
      have key : ∀ b ∈ f, b ∈ f' ∧ Q' b = Q b := by
        intro b hb
        obtain ⟨b', hb', he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem (fun b => (⟨b, Q b⟩ : CPFVtx B)) hb))
        have hr : b' = b := congrArg CPFVtx.root he
        subst hr
        exact ⟨hb', congrArg CPFVtx.pt he⟩
      exact ⟨fun b hb => (key b hb).1, fun b hb => (key b hb).2⟩
    · rintro ⟨hs, hQ⟩ z hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_image.2 ⟨b, hs hb, by rw [hQ b hb]⟩
  have hord : ∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, (Φ x ⊆ Φ y ↔ P1B.LeJV x y) := by
    rintro _ ⟨f, hf, v, rfl⟩ _ ⟨f', hf', v', rfl⟩
    rw [hform f hf v, hform f' hf' v',
      hsub f f' (fun b => CoxeterSystem.geometricRepresentation cs v (xv χ b))
        (fun b => CoxeterSystem.geometricRepresentation cs v' (xv χ b))]
    dsimp only [P1B.LeJV]
    constructor
    · rintro ⟨hs, hQ⟩
      refine ⟨hs, ?_⟩
      rintro z ⟨y', hy', rfl⟩
      refine ⟨v⁻¹ * (v' * y'), ?_, by group⟩
      apply (hnc f hf _).2
      intro b hb
      have e1 := (hnc f' hf' y').1 hy' b (hs hb)
      have e2 : sg cs v' (xv χ b) = sg cs v (xv χ b) := hQ b hb
      rw [sg_mul, sg_mul, e1, e2, sg_inv_sg]
    · rintro ⟨hs, hC⟩
      refine ⟨hs, fun b hb => ?_⟩
      obtain ⟨y, hy, hyw⟩ := hC (self_mem_coset v' (one_mem_ncPar cs _))
      show sg cs v' (xv χ b) = sg cs v (xv χ b)
      rw [hyw, sg_mul, (hnc f hf y).1 hy b hb]
  have hinj : ∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, Φ x = Φ y → x = y := by
    intro x hx y hy he
    have h1 := (hord x hx y hy).1 he.le
    have h2 := (hord y hy x hx).1 he.ge
    exact Prod.ext (Finset.Subset.antisymm h1.1 h2.1) (Set.Subset.antisymm h2.2 h1.2)
  refine ⟨Φ, hform, ⟨?_, hinj, ?_⟩, hord, ?_⟩
  · rintro _ ⟨f, hf, v, rfl⟩
    rw [hform f hf v, Finset.mem_coe]
    unfold cpf
    exact Finset.mem_image.2 ⟨(f, v), Finset.mem_product.2 ⟨hfC f hf, @Finset.mem_univ W (Fintype.ofFinite W) _⟩, rfl⟩
  · intro s hs
    rw [Finset.mem_coe] at hs
    unfold cpf at hs
    obtain ⟨⟨g, z⟩, hgz, rfl⟩ := Finset.mem_image.1 hs
    have hg : g ∈ gammaC χ := (Finset.mem_product.1 hgz).1
    exact ⟨(g, coset z (ncPar cs ((F48.jvProd χ g)⁻¹ * (χ.prod true * χ.prod false)))), ⟨g, hCf g hg, z, rfl⟩,
      hform g (hCf g hg) z⟩
  · rintro u _ ⟨f, hf, v, rfl⟩
    have hco : coset u (coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) =
        coset (u * v) (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))) := by
      ext z
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨v * y, ⟨y, hy, rfl⟩, by group⟩
    dsimp only
    rw [hco]
    refine ⟨⟨f, hf, u * v, rfl⟩, ?_⟩
    rw [hform f hf (u * v), hform f hf v, Finset.image_image]
    apply Finset.image_congr
    intro b _
    show (⟨b, CoxeterSystem.geometricRepresentation cs (u * v) (xv χ b)⟩ : CPFVtx B) =
      ⟨b, CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs v (xv χ b))⟩
    rw [g_mul]

end HXP1BAux

theorem P1B.unitProof_P1B : P1B.UNIT_P1B := HXP1BAux.iso
