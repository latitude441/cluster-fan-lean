/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base047.Main
public import Library.Base018.MainOpt
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT487Aux

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Geo

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `(α_i, y) = 0` iff `s_i y = y`. -/
theorem form_simple_eq_zero_iff (cs : CoxeterSystem M W) (i : B) (y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y = 0 ↔
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) y = y := by
  rw [F16.Glue.geometricRepresentation_simple_apply, sub_eq_self, smul_eq_zero]
  constructor
  · intro h
    left
    rw [h, mul_zero]
  · rintro (h | h)
    · linarith
    · exact absurd h (F16.Glue.simpleRoot_ne_zero i)

/-- Every element of the standard parabolic `Q_J` fixes `Fix(Q_J) = {y : (α_i, y) = 0, i ∈ J}` pointwise. -/
theorem parabolic_fix (cs : CoxeterSystem M W) (J : Finset B) (g : W) (hg : g ∈ F16.parabolic cs (↑J : Set B))
    (y : B →₀ ℝ) (hy : ∀ i ∈ J, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y = 0) :
    F16.CoxeterSystem.geometricRepresentation cs g y = y := by
  unfold F16.parabolic at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact (form_simple_eq_zero_iff cs i y).1 (hy i hi)
  | one => exact F16.Glue.geometricRepresentation_one_apply cs y
  | mul x z _ _ hx hz => rw [F16.Glue.geometricRepresentation_mul_apply, hz, hx]
  | inv x _ hx =>
    have h := F16.Glue.geometricRepresentation_inv_apply_apply cs x y
    rw [hx] at h
    exact h

end Geo

/-- **The diagram homomorphism**: a colour-preserving diagram automorphism `δ` of `Q` lifts to `φ : -/
theorem exists_dhom (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) :
    ∃ φ : Q.G →* Q.G, (∀ i, φ (Q.cs.simple i) = Q.cs.simple (δ i)) ∧
      ∀ (g : Q.G) (y : Q.B →₀ ℝ), Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs g y) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (φ g) (Finsupp.mapDomain δ y) := by
  have hlift : Q.M.IsLiftable (fun i => Q.cs.simple (δ i)) := by
    intro i i'
    rw [← hδ.1 i i']
    exact Q.cs.simple_mul_simple_pow (δ i) (δ i')
  have hφ : ∀ i, Q.cs.lift ⟨fun i => Q.cs.simple (δ i), hlift⟩ (Q.cs.simple i) = Q.cs.simple (δ i) :=
    fun i => Q.cs.lift_apply_simple hlift i
  have h := (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).2.2 _ hφ
  exact ⟨_, hφ, fun g y => congrArg CPFVtx.pt (h g ⟨0, y⟩)⟩

/-- The faces of `CPF(Q)`: `{(a, σ(w) x_a) : a ∈ f}` for a cluster `f` and `w ∈ Q`. -/
theorem mem_cpf_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ w : W,
      f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs w (xv χ a)⟩ : CPFVtx B)) = s := by
  unfold cpf
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, w, hf, rfl⟩
    exact ⟨f, hf, w, rfl⟩
  · rintro ⟨f, hf, w, rfl⟩
    exact ⟨f, w, hf, rfl⟩

/-- **Generic form of Lemma 2.3**: if every `T`-invariant face of `Y` consists of vertices with property `P`, and
`T = D` on such vertices, then `O_T(Y) = O_D(Y_P)`, `Y_P` = the faces of `Y` all of whose vertices have `P`. -/
theorem orbitC_eq_filter {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T D : V → V) (P : V → Prop)
    (Ps : Finset V → Prop) [DecidablePred Ps] (hPs : ∀ s, Ps s ↔ ∀ v ∈ s, P v)
    (hinv : ∀ s ∈ Y, s.image T = s → ∀ v ∈ s, P v) (hTD : ∀ v, P v → T v = D v) :
    orbitC Y T = orbitC (Y.filter Ps) D := by
  have himg : ∀ s : Finset V, (∀ v ∈ s, P v) → s.image T = s.image D := fun s hs =>
    Finset.image_congr (fun v hv => hTD v (hs v hv))
  have hatoms : atoms Y T = atoms (Y.filter Ps) D := by
    ext s
    simp only [atoms, Finset.mem_filter, hPs]
    constructor
    · rintro ⟨hsY, hne, hsT, hmin⟩
      have hP := hinv s hsY hsT
      refine ⟨⟨hsY, hP⟩, hne, by rw [← himg s hP]; exact hsT, ?_⟩
      rintro t ⟨htY, htP⟩ hts htne htD
      exact hmin t htY hts htne (by rw [himg t htP]; exact htD)
    · rintro ⟨⟨hsY, hP⟩, hne, hsD, hmin⟩
      refine ⟨hsY, hne, by rw [himg s hP]; exact hsD, ?_⟩
      intro t htY hts htne htT
      have htP : ∀ v ∈ t, P v := fun v hv => hP v (hts hv)
      exact hmin t ⟨htY, htP⟩ hts htne (by rw [← himg t htP]; exact htT)
  unfold orbitC
  rw [← hatoms]
  apply Finset.filter_congr
  intro A hA
  rw [Finset.mem_powerset] at hA
  constructor
  · intro h
    refine Finset.mem_filter.2 ⟨h, (hPs _).2 ?_⟩
    intro v hv
    obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.1 hv
    have hxa : x.val ∈ atoms Y T := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hA hx)
      exact ha
    obtain ⟨haY, -, haT⟩ := F16.atoms_spec Y T x.val hxa
    exact hinv x.val haY haT v hvx
  · intro h
    exact (Finset.mem_filter.1 h).1

end HXT487Aux
