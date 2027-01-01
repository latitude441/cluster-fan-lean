/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Base016.Main
public import Library.Base044.Bridge
public import Library.Base044.Vert
public import Library.Base044.RLift
public import Library.Base044.OptApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6A1

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Theorem S at rank one: for every finite irreducible Coxeter system with a bicolouring (`Q`) and exactly one node
(`W = A_1`), both `F ∈ {S, SR}` and every `u`: `K(F, u)` has no face with two or more vertices and has two vertices or
none; its reduced Euler characteristic is `1` or `-1`; and `N_F(u) = 1`. -/
def UNIT_P6A1 : Prop :=
  ∀ (Q : CoxFactor), Fintype.card Q.B = 1 → ∀ (F : Refl) (u : Q.G),
    (∀ A ∈ Kfw Q.cs Q.chi F u, A.card ≤ 1) ∧
    ((verts (Kfw Q.cs Q.chi F u)).card = 2 ∨ (verts (Kfw Q.cs Q.chi F u)).card = 0) ∧
    (LCTRE.rchi (Kfw Q.cs Q.chi F u) = 1 ∨ LCTRE.rchi (Kfw Q.cs Q.chi F u) = -1) ∧
    SG3N.NF Q F u = 1

end P6A1

namespace HXP6A1Aux

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section RankOne

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]

theorem vtx_ext {v w : CPFVtx B} (h1 : v.root = w.root) (h2 : v.pt = w.pt) : v = w := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  simp only at h1 h2
  subst h1
  subst h2
  rfl

theorem negEqZero {a : B →₀ ℝ} (h : -a = a) : a = 0 := by
  ext j
  have := congrArg (fun v : B →₀ ℝ => v j) h
  simp only [Finsupp.coe_neg, Pi.neg_apply] at this
  rw [Finsupp.zero_apply]
  linarith

/-- At rank one, `W = {1, s_i}`. -/
theorem elem (cs : CoxeterSystem M W) (i : B) (hi : ∀ j : B, j = i) (w : W) : w = 1 ∨ w = cs.simple i := by
  refine cs.simple_induction (p := fun w => w = 1 ∨ w = cs.simple i) w ?_ (Or.inl rfl) ?_
  · intro j
    exact Or.inr (by rw [hi j])
  · rintro w w' (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (cs.simple_mul_simple_self i)

/-- At rank one every vector is a multiple of `α_i`. -/
theorem vec_eq (i : B) (hi : ∀ j : B, j = i) (y : B →₀ ℝ) : y = y i • simpleRoot i := by
  ext j
  rw [hi j, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, smul_eq_mul, mul_one]

/-- `σ(s_i) y = -y` at rank one. -/
theorem sig_s (cs : CoxeterSystem M W) (i : B) (hi : ∀ j : B, j = i) (y : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) y = -y := by
  rw [vec_eq i hi y, map_smul, F16.Glue.geometricRepresentation_simple_simpleRoot, smul_neg]

/-- `σ(c_b)`, `σ(c_w)` at rank one: `-1` on the class of the node, `1` on the other. -/
theorem sig_prod (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i) (b : Bool)
    (y : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) y = if χ.colour i = b then -y else y := by
  rw [F44.Bridge.prod_apply]
  split_ifs with h
  · have hs : (Finset.univ.filter fun j => χ.colour j = b) = {i} := by
      ext j
      simp [hi j, h]
    rw [hs, Finset.sum_singleton]
    have hB : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := by
      have h1 := F16.Glue.geometricForm_root_self cs 1 i
      rwa [F16.Glue.geometricRepresentation_one_apply] at h1
    conv_lhs => rw [vec_eq i hi y]
    rw [map_smul, hB, smul_eq_mul, mul_one, mul_smul, two_smul]
    conv_rhs => rw [vec_eq i hi y]
    abel
  · have hs : (Finset.univ.filter fun j => χ.colour j = b) = ∅ := by
      ext j
      simp [hi j, h]
    rw [hs, Finset.sum_empty, sub_zero]

/-- `σ(c) y = -y`, `c = c_b c_w`, at rank one. -/
theorem sig_c (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i) (y : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = -y := by
  rw [F16.Glue.geometricRepresentation_mul_apply, sig_prod cs χ i hi false, sig_prod cs χ i hi true]
  cases h : χ.colour i <;> simp

/-- `x_a = a / 2` at rank one. -/
theorem xv_half (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i) (a : B →₀ ℝ) :
    xv χ a = (2 : ℝ)⁻¹ • a := by
  rw [F44.Bridge.xv_eq_iff, sig_c cs χ i hi, sub_neg_eq_add, ← add_smul,
    show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]

/-- At rank one the almost positive roots are `±α_i`. -/
theorem aPos_cases (cs : CoxeterSystem M W) (i : B) (hi : ∀ j : B, j = i) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    a = simpleRoot i ∨ a = -simpleRoot i := by
  obtain ⟨w, j, hw⟩ := F44.Vert.mem_roots_of_mem_aPos cs ha
  rw [hi j] at hw
  rcases elem cs i hi w with rfl | rfl
  · left
    rw [← hw, F16.Glue.geometricRepresentation_one_apply]
  · right
    rw [← hw, F16.Glue.geometricRepresentation_simple_simpleRoot]

theorem root_ne_zero (cs : CoxeterSystem M W) (i : B) (hi : ∀ j : B, j = i) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    a ≠ 0 := by
  have h1 : simpleRoot i ≠ (0 : B →₀ ℝ) := by
    intro h
    have := congrArg (fun v : B →₀ ℝ => v i) h
    norm_num [F16.Glue.simpleRoot_apply_self] at this
  rcases aPos_cases cs i hi ha with rfl | rfl
  · exact h1
  · exact neg_ne_zero.2 h1

theorem not_compat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hirr : IsIrreducible M) :
    ¬ Compat χ (-simpleRoot i) (simpleRoot i) := by
  intro hc
  rcases (F44.Bridge.mem_aPos cs _).1 (F44.Vert.simpleRoot_mem_aPos cs i) with hpos | ⟨j, hj⟩
  · have h0 := (F44.Bridge.compat_neg_simpleRoot cs hirr χ i hpos).1 hc
    rw [F16.Glue.simpleRoot_apply_self] at h0
    exact one_ne_zero h0
  · exact F44.Vert.simpleRoot_ne_neg i j hj

/-- At rank one every face of `CPF(W)` has at most one vertex. -/
theorem face_card (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hirr : IsIrreducible M)
    (hi : ∀ j : B, j = i) {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) : s.card ≤ 1 := by
  obtain ⟨f, hf, u, hmem⟩ := (F44.Bridge.mem_cpf_iff cs χ s).1 hs
  rw [F44.Bridge.mem_gammaC_iff] at hf
  have hf1 : f.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hc := hf.2 a ha b hb hab
    have hc' := hf.2 b hb a ha (Ne.symm hab)
    rcases aPos_cases cs i hi (hf.1 ha) with rfl | rfl <;>
      rcases aPos_cases cs i hi (hf.1 hb) with rfl | rfl
    · exact hab rfl
    · exact not_compat cs χ i hirr hc'
    · exact not_compat cs χ i hirr hc
    · exact hab rfl
  have hs' : s = f.image
      (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) := by
    ext v
    rw [hmem v, Finset.mem_image]
  rw [hs']
  exact Finset.card_image_le.trans hf1

theorem pt_ne_zero (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : v.pt ≠ 0 := by
  obtain ⟨ha, w, hw⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  rw [hw, xv_half cs χ i hi]
  intro h
  have h2 : (2 : ℝ)⁻¹ • v.root = 0 :=
    F16.Glue.geometricRepresentation_apply_injective cs w
      (h.trans (map_zero (F16.CoxeterSystem.geometricRepresentation cs w)).symm)
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact root_ne_zero cs i hi ha h3

/-- If `T` fixes exactly the vertices with root `a0 = ±α_i`, it fixes exactly two vertices. -/
theorem fixed_two (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    {T : CPFVtx B → CPFVtx B} {a0 : B →₀ ℝ} (ha0 : a0 = simpleRoot i ∨ a0 = -simpleRoot i)
    (hfix : ∀ v ∈ verts (cpf cs χ), T v = v ↔ v.root = a0) :
    ((verts (cpf cs χ)).filter fun v => T v = v).card = 2 := by
  have hA : a0 ∈ aPos cs := by
    rcases ha0 with rfl | rfl
    · exact F44.Vert.simpleRoot_mem_aPos cs i
    · exact F44.Vert.neg_simpleRoot_mem_aPos cs i
  have hne0 : a0 ≠ 0 := root_ne_zero cs i hi hA
  have hv1 : (⟨a0, (2 : ℝ)⁻¹ • a0⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
    refine (F44.Vert.mem_verts_cpf cs χ _).2 ⟨hA, 1, ?_⟩
    show (2 : ℝ)⁻¹ • a0 = F16.CoxeterSystem.geometricRepresentation cs 1 (xv χ a0)
    rw [xv_half cs χ i hi, F16.Glue.geometricRepresentation_one_apply]
  have hv2 : (⟨a0, -((2 : ℝ)⁻¹ • a0)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
    refine (F44.Vert.mem_verts_cpf cs χ _).2 ⟨hA, cs.simple i, ?_⟩
    show -((2 : ℝ)⁻¹ • a0) = F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (xv χ a0)
    rw [xv_half cs χ i hi, sig_s cs i hi]
  have hset : ((verts (cpf cs χ)).filter fun v => T v = v) =
      {(⟨a0, (2 : ℝ)⁻¹ • a0⟩ : CPFVtx B), ⟨a0, -((2 : ℝ)⁻¹ • a0)⟩} := by
    ext v
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hT⟩
      have hr := (hfix v hv).1 hT
      obtain ⟨_, w, hw⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
      rw [hr, xv_half cs χ i hi] at hw
      rcases elem cs i hi w with rfl | rfl
      · left
        refine vtx_ext hr ?_
        show v.pt = (2 : ℝ)⁻¹ • a0
        rw [hw, F16.Glue.geometricRepresentation_one_apply]
      · right
        refine vtx_ext hr ?_
        show v.pt = -((2 : ℝ)⁻¹ • a0)
        rw [hw, sig_s cs i hi]
    · rintro (rfl | rfl)
      · exact ⟨hv1, (hfix _ hv1).2 rfl⟩
      · exact ⟨hv2, (hfix _ hv2).2 rfl⟩
  rw [hset, Finset.card_pair]
  intro h
  have h1 : (2 : ℝ)⁻¹ • a0 = -((2 : ℝ)⁻¹ • a0) := congrArg CPFVtx.pt h
  have h2 : (2 : ℝ)⁻¹ • a0 = 0 := negEqZero h1.symm
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact hne0 h3

/-- A vertex map that keeps the root, with sign `+` exactly on the root `-α_i`, fixes exactly two vertices. -/
theorem rootfix (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i) (u : W)
    {T : CPFVtx B → CPFVtx B}
    (hT : ∀ v ∈ verts (cpf cs χ), (T v).root = v.root ∧
      (v.root = -simpleRoot i → (T v).pt = F16.CoxeterSystem.geometricRepresentation cs u v.pt) ∧
      (v.root ≠ -simpleRoot i → (T v).pt = -F16.CoxeterSystem.geometricRepresentation cs u v.pt)) :
    ((verts (cpf cs χ)).filter fun v => T v = v).card = 2 := by
  rcases elem cs i hi u with rfl | rfl
  · apply fixed_two cs χ i hi (Or.inr rfl)
    intro v hv
    obtain ⟨hr, hp1, hp2⟩ := hT v hv
    have hy := pt_ne_zero cs χ i hi hv
    constructor
    · intro h
      by_contra hne
      have h2 := hp2 hne
      rw [h, F16.Glue.geometricRepresentation_one_apply] at h2
      exact hy (negEqZero h2.symm)
    · intro h
      exact vtx_ext hr (by rw [hp1 h, F16.Glue.geometricRepresentation_one_apply])
  · apply fixed_two cs χ i hi (Or.inl rfl)
    intro v hv
    obtain ⟨hr, hp1, hp2⟩ := hT v hv
    have hy := pt_ne_zero cs χ i hi hv
    constructor
    · intro h
      rcases aPos_cases cs i hi ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1 with h3 | h3
      · exact h3
      · exfalso
        have h2 := hp1 h3
        rw [h, sig_s cs i hi] at h2
        exact hy (negEqZero h2.symm)
    · intro h
      have hne : v.root ≠ -simpleRoot i := by
        rw [h]
        exact F44.Vert.simpleRoot_ne_neg i i
      exact vtx_ext hr (by rw [hp2 hne, sig_s cs i hi, neg_neg])

/-- A vertex map that negates every root fixes no vertex. -/
theorem rootswap (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    {T : CPFVtx B → CPFVtx B} (hT : ∀ v ∈ verts (cpf cs χ), (T v).root = -v.root) :
    ((verts (cpf cs χ)).filter fun v => T v = v).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv h
  have h1 := hT v hv
  rw [h] at h1
  exact root_ne_zero cs i hi ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1 (negEqZero h1.symm)

theorem sphi_alpha_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    (hc : χ.colour i = false) : Sphi χ (simpleRoot i) = simpleRoot i := by
  rw [F44.Vert.sphi_other (a := simpleRoot i) χ (fun ⟨j, _, hj⟩ => F44.Vert.simpleRoot_ne_neg i j hj)
      (fun ⟨j, hj, _⟩ => by rw [hi j, hc] at hj; exact absurd hj (by decide)),
    sig_prod cs χ i hi, if_neg (by rw [hc]; decide)]

theorem rphi_neg_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    (hc : χ.colour i = false) : Rphi χ (-simpleRoot i) = simpleRoot i := by
  rw [F44.Vert.rphi_other (a := -simpleRoot i) χ
      (fun ⟨j, _, hj⟩ => F44.Vert.simpleRoot_ne_neg j i hj.symm)
      (fun ⟨j, hj, _⟩ => by rw [hi j, hc] at hj; exact absurd hj (by decide)),
    sig_c cs χ i hi, neg_neg]

theorem rphi_alpha_black (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    (hc : χ.colour i = true) : Rphi χ (simpleRoot i) = -simpleRoot i := by
  rw [F44.Vert.rphi_other (a := simpleRoot i) χ
      (fun ⟨j, hj, _⟩ => by rw [hi j, hc] at hj; exact absurd hj (by decide))
      (fun ⟨j, _, hj⟩ => F44.Vert.simpleRoot_ne_neg i j hj),
    sig_c cs χ i hi]

theorem caseS_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    (hc : χ.colour i = false) (u : W) :
    ∀ v ∈ verts (cpf cs χ), (Tmap χ Refl.S u v).root = v.root ∧
      (v.root = -simpleRoot i →
        (Tmap χ Refl.S u v).pt = F16.CoxeterSystem.geometricRepresentation cs u v.pt) ∧
      (v.root ≠ -simpleRoot i →
        (Tmap χ Refl.S u v).pt = -F16.CoxeterSystem.geometricRepresentation cs u v.pt) := by
  intro v hv
  have hr := aPos_cases cs i hi ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have h := F44.SLift.slift cs χ (act cs u v) (F44.Vert.act_mem_verts cs χ u hv)
  have hT : Tmap χ Refl.S u v = Sx χ (act cs u v) := rfl
  rw [hT, h]
  dsimp only [act]
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_⟩
  · rcases hr with hr | hr <;> rw [hr]
    · exact sphi_alpha_white cs χ i hi hc
    · exact F44.Vert.sphi_white χ hc
  · exact if_pos (show ∃ j, χ.colour j = false ∧ v.root = -simpleRoot j from ⟨i, hc, h1⟩)
  · exact if_neg (show ¬∃ j, χ.colour j = false ∧ v.root = -simpleRoot j from
      fun ⟨j, _, hj⟩ => h1 (by rw [hi j] at hj; exact hj))

theorem caseSR_black (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    (hirr : IsIrreducible M) (hc : χ.colour i = true) (u : W) :
    ∀ v ∈ verts (cpf cs χ), (Tmap χ Refl.SR u v).root = v.root ∧
      (v.root = -simpleRoot i →
        (Tmap χ Refl.SR u v).pt = F16.CoxeterSystem.geometricRepresentation cs u v.pt) ∧
      (v.root ≠ -simpleRoot i →
        (Tmap χ Refl.SR u v).pt = -F16.CoxeterSystem.geometricRepresentation cs u v.pt) := by
  intro v hv
  have hr := aPos_cases cs i hi ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have h := (F44.RLift.rlift cs χ (F44.OptApi.levelsL1_at cs hirr χ) (act cs u v)
    (F44.Vert.act_mem_verts cs χ u hv)).2
  have hT : Tmap χ Refl.SR u v = SRx χ (act cs u v) := rfl
  rw [hT, h]
  dsimp only [act]
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_⟩
  · rcases hr with hr | hr <;> rw [hr]
    · rw [rphi_alpha_black cs χ i hi hc, F44.Vert.sphi_black_neg χ hc]
    · rw [F44.Vert.rphi_black χ hc, F44.Vert.sphi_black_pos χ hc]
  · exact if_pos (show ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j from ⟨i, hc, h1⟩)
  · exact if_neg (show ¬∃ j, χ.colour j = true ∧ v.root = -simpleRoot j from
      fun ⟨j, _, hj⟩ => h1 (by rw [hi j] at hj; exact hj))

theorem caseS_black (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    (hc : χ.colour i = true) (u : W) :
    ∀ v ∈ verts (cpf cs χ), (Tmap χ Refl.S u v).root = -v.root := by
  intro v hv
  have hr := aPos_cases cs i hi ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  show Sphi χ v.root = -v.root
  rcases hr with hr | hr <;> rw [hr]
  · exact F44.Vert.sphi_black_pos χ hc
  · rw [F44.Vert.sphi_black_neg χ hc, neg_neg]

theorem caseSR_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hi : ∀ j : B, j = i)
    (hc : χ.colour i = false) (u : W) :
    ∀ v ∈ verts (cpf cs χ), (Tmap χ Refl.SR u v).root = -v.root := by
  intro v hv
  have hr := aPos_cases cs i hi ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  show Sphi χ (Rphi χ v.root) = -v.root
  rcases hr with hr | hr <;> rw [hr]
  · rw [F44.Vert.rphi_white χ hc, F44.Vert.sphi_white χ hc]
  · rw [rphi_neg_white cs χ i hi hc, sphi_alpha_white cs χ i hi hc, neg_neg]

/-- At rank one `F ∘ u` fixes two vertices of `CPF(W)` or none. -/
theorem fixed_count (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (hirr : IsIrreducible M)
    (hi : ∀ j : B, j = i) (F : Refl) (u : W) :
    ((verts (cpf cs χ)).filter fun v => Tmap χ F u v = v).card = 2 ∨
      ((verts (cpf cs χ)).filter fun v => Tmap χ F u v = v).card = 0 := by
  cases F <;> cases hc : χ.colour i
  · exact Or.inl (rootfix cs χ i hi u (caseS_white cs χ i hi hc u))
  · exact Or.inr (rootswap cs χ i hi (caseS_black cs χ i hi hc u))
  · exact Or.inr (rootswap cs χ i hi (caseSR_white cs χ i hi hc u))
  · exact Or.inl (rootfix cs χ i hi u (caseSR_black cs χ i hi hirr hc u))

end RankOne

section Complexes

theorem card_verts_Kfw {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (u : W) :
    (verts (Kfw cs χ F u)).card = (atoms (cpf cs χ) (Tmap χ F u)).card := by
  unfold Kfw
  rw [verts_orbitC, Finset.card_map]

open Classical in
theorem card_atoms_of_singletons {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (h : ∀ a ∈ atoms Y T, a.card = 1) :
    (atoms Y T).card = ((verts Y).filter fun v => T v = v).card := by
  have hset : atoms Y T = ((verts Y).filter fun v => T v = v).map
      ⟨fun v => ({v} : Finset V), Finset.singleton_injective⟩ := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · intro ha
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h a ha)
      have hs := atoms_spec Y T {v} ha
      refine ⟨v, ⟨?_, ?_⟩, rfl⟩
      · unfold verts
        rw [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨⟨{v}, hs.1, Finset.mem_singleton_self v⟩, hs.1⟩
      · have h2 := hs.2.2
        rw [Finset.image_singleton, Finset.singleton_inj] at h2
        exact h2
    · rintro ⟨v, ⟨hv, hT⟩, rfl⟩
      unfold verts at hv
      rw [Finset.mem_filter] at hv
      unfold atoms
      rw [Finset.mem_filter]
      refine ⟨hv.2, Finset.singleton_nonempty v, ?_, ?_⟩
      · rw [Finset.image_singleton, hT]
      · intro t _ hts htn _
        exact (Finset.Nonempty.subset_singleton_iff htn).mp hts
  rw [hset, Finset.card_map]

theorem fixed_of_singleton_atom {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) (v : V)
    (hv : ({v} : Finset V) ∈ atoms Y T) : T v = v := by
  have h2 := (atoms_spec Y T {v} hv).2.2
  rw [Finset.image_singleton, Finset.singleton_inj] at h2
  exact h2

theorem no_two_face {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (h : ∀ a ∈ atoms Y T, a.card = 1)
    (hne : ∀ v w : V, v ≠ w → T v = v → T w = w → ({v, w} : Finset V) ∉ Y) :
    ∀ s ∈ orbitC Y T, s.card ≠ 2 := by
  intro s hs hcard
  unfold orbitC at hs
  rw [Finset.mem_filter, Finset.mem_powerset] at hs
  obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hcard
  have hA : A ∈ (atoms Y T).map (AtomOf.emb V) := hs.1 (Finset.mem_insert_self A {B})
  have hB : B ∈ (atoms Y T).map (AtomOf.emb V) :=
    hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  rw [Finset.mem_map] at hA hB
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h a ha)
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (h b hb)
  have hvw : v ≠ w := by
    rintro rfl
    exact hAB rfl
  have hu : (({AtomOf.emb V {v}, AtomOf.emb V {w}} : Finset (AtomOf V)).biUnion AtomOf.val) =
      ({v, w} : Finset V) := by
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    rfl
  have hY := hs.2
  rw [hu] at hY
  exact hne v w hvw (fixed_of_singleton_atom Y T v ha) (fixed_of_singleton_atom Y T w hb) hY

theorem rchi_of_no_edge {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (he : ∀ A ∈ X, A.card ≠ 2) :
    LCTRE.rchi X = ((verts X).card : ℤ) - 1 := by
  classical
  let s : V ↪ Finset V := ⟨fun v => {v}, Finset.singleton_injective⟩
  have hem : (∅ : Finset V) ∉ (verts X).map s := by
    simp [s]
  have hx : X = insert ∅ ((verts X).map s) := by
    ext A
    simp only [Finset.mem_insert, Finset.mem_map]
    constructor
    · intro hA
      have hsmall : A.card ≤ 1 := by
        by_contra! h
        obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq (show 2 ≤ A.card by omega)
        exact he T (hX.2 A hA T hT) ht
      rcases (show A.card = 0 ∨ A.card = 1 by omega) with h | h
      · exact Or.inl (Finset.card_eq_zero.mp h)
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
        exact Or.inr ⟨v, (F16.RkTable.tbl_mem_verts X v).2 hA, rfl⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact hX.1
      · exact (F16.RkTable.tbl_mem_verts X v).1 hv
  unfold LCTRE.rchi
  conv_lhs => rw [hx]
  rw [Finset.sum_insert hem, Finset.sum_map]
  simp [s]
  ring

end Complexes

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem rank_one (Q : F18.CoxFactor) (h1 : Fintype.card Q.B = 1) (F : Refl) (u : Q.G) :
    (∀ A ∈ Kfw Q.cs Q.chi F u, A.card ≤ 1) ∧
    ((verts (Kfw Q.cs Q.chi F u)).card = 2 ∨ (verts (Kfw Q.cs Q.chi F u)).card = 0) ∧
    (LCTRE.rchi (Kfw Q.cs Q.chi F u) = 1 ∨ LCTRE.rchi (Kfw Q.cs Q.chi F u) = -1) ∧
    SG3N.NF Q F u = 1 := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp h1
  have hface : ∀ s ∈ cpf Q.cs Q.chi, s.card ≤ 1 := fun s hs => face_card Q.cs Q.chi i Q.irr hi hs
  have hat : ∀ a ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F u), a.card = 1 := by
    intro a ha
    obtain ⟨haY, hne, _⟩ := atoms_spec _ _ a ha
    have h2 := hface a haY
    have h3 := hne.card_pos
    omega
  have hno2 : ∀ s ∈ Kfw Q.cs Q.chi F u, s.card ≠ 2 :=
    no_two_face _ _ hat (fun v w hvw _ _ hY => by
      have h2 := hface _ hY
      rw [Finset.card_pair hvw] at h2
      omega)
  have hle : ∀ A ∈ Kfw Q.cs Q.chi F u, A.card ≤ 1 := by
    intro A hA
    by_contra! h
    obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq (show 2 ≤ A.card by omega)
    exact hno2 T ((Kfw_isComplex Q.cs Q.chi F u).2 A hA T hT) ht
  have hcount : (verts (Kfw Q.cs Q.chi F u)).card = 2 ∨ (verts (Kfw Q.cs Q.chi F u)).card = 0 := by
    rw [card_verts_Kfw, card_atoms_of_singletons _ _ hat]
    exact fixed_count Q.cs Q.chi i Q.irr hi F u
  have hr := rchi_of_no_edge _ (Kfw_isComplex Q.cs Q.chi F u) hno2
  have hrchi : LCTRE.rchi (Kfw Q.cs Q.chi F u) = 1 ∨ LCTRE.rchi (Kfw Q.cs Q.chi F u) = -1 := by
    rcases hcount with h | h <;> rw [hr, h] <;> norm_num
  refine ⟨hle, hcount, hrchi, ?_⟩
  have hs : SG3N.NF Q F u ^ 2 = ((LCTRE.rchi (Kfw Q.cs Q.chi F u) : ℤ) : ℚ) ^ 2 := by
    unfold SG3N.NF
    rw [mul_pow, pow_two (LTJ.sg _), HXLTJAux.sg_sq, one_mul]
  have hsq : SG3N.NF Q F u ^ 2 = 1 := by
    rw [hs]
    rcases hrchi with h | h <;> rw [h] <;> norm_num
  have h0 := SG3N.unitProof_SG3N.2 Q F u
  have hm : (SG3N.NF Q F u - 1) * (SG3N.NF Q F u + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 hm with h | h <;> linarith

end HXP6A1Aux

theorem P6A1.unitProof_P6A1 : P6A1.UNIT_P6A1 := by
  exact HXP6A1Aux.rank_one
