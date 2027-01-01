/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Main
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base044.Main
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT31

open F1 F2 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

/-- The ray of the Coxeter vertex `(t, z W_{B \ {t}})`: `σ(z) ω_t` for the chosen representative `z`. -/
noncomputable def coxRay (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (v : CoxVertex cs) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs v.2.out (ω v.1)

/-- The diagram automorphism `δ` of `W`: `δ (s_i) = s_{d i}` (`CoxeterSystem.lift`; `d` preserves `M`). -/
noncomputable def diagHom (cs : CoxeterSystem M W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) :
    W →* W :=
  cs.lift ⟨fun i => cs.simple (d i), by
    intro i j
    have h := cs.simple_mul_simple_pow (d i) (d j)
    rwa [hd i j] at h⟩

/-- `(t, z W_{B \ {t}}) ↦ (d t, u δ(z) W_{B \ {d t}})` for the chosen
representative `z` (`coxAct_mk`: any representative). -/
noncomputable def coxAct (cs : CoxeterSystem M W) (u : W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (v : CoxVertex cs) : CoxVertex cs :=
  ⟨d v.1, (QuotientGroup.mk (u * diagHom cs d hd v.2.out) : W ⧸ maxParabolic cs (d v.1))⟩

/-- `AF χ S = -Π_w`, the negative white simple roots;
`AF χ SR = -Π_b`, the negative black simple roots (`true` = black). -/
def AF {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Refl → Set (B →₀ ℝ)
  | Refl.S => {a | ∃ i, χ.colour i = false ∧ a = -simpleRoot i}
  | Refl.SR => {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i}

/-- The index of the negative simple root that matches a Coxeter vertex of type `t`: `t` for S, `ι t` for SR
(`ι = opp cs univ`, the opposition involution). -/
noncomputable def jF (cs : CoxeterSystem M W) : Refl → B → B
  | Refl.S => fun t => t
  | Refl.SR => fun t => opp cs Set.univ t

/-- the `t` with `-α_{jF t} ∈ A_F` (the white types for S; the `t` with `ι t` black for SR). -/
def Jtype (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) : Set B :=
  {t | -simpleRoot (jF cs F t) ∈ AF χ F}

/-- `(t, z W_{B \ {t}}) ↦ (-α_{jF t}, σ(z) ω_t / 2)` (the ray halved). -/
noncomputable def cpfOfCox (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (F : Refl) (x : CoxVertex cs) : CPFVtx B :=
  ⟨-simpleRoot (jF cs F x.1), (1 / 2 : ℝ) • coxRay cs ω x⟩

end Defs

section Core

/-- `x_{-α_i} = σ(c_w) ω_i / 2` for `i` white. -/
theorem xv_neg_white (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundamentalWeights Q.M ω) (i : Q.B)
    (hi : Q.chi.colour i = false) :
    xv Q.chi (-simpleRoot i) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω i) := by
  apply (F44.Bridge.xv_eq_iff Q.cs Q.chi _ _).mpr
  have hww : CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false)
      (CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω i)) = ω i := by
    rw [← Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      Glue.geometricRepresentation_one_apply]
  have hb : CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) (ω i) = ω i :=
    F44.Orth.prod_weight_ne Q.cs Q.chi hω (by simp [hi])
  simp only [map_smul, Glue.geometricRepresentation_mul_apply, hww, hb]
  rw [F44.Orth.prod_weight_eq Q.cs Q.chi hω hi]
  module

/-- `x_{-α_k} = -ω_k / 2` for `k` black. -/
theorem xv_neg_black (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundamentalWeights Q.M ω) (k : Q.B)
    (hk : Q.chi.colour k = true) :
    xv Q.chi (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) := by
  apply (F44.Bridge.xv_eq_iff Q.cs Q.chi _ _).mpr
  have hw : CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω k) = ω k :=
    F44.Orth.prod_weight_ne Q.cs Q.chi hω (by simp [hk])
  simp only [map_neg, map_smul, Glue.geometricRepresentation_mul_apply, hw]
  rw [F44.Orth.prod_weight_eq Q.cs Q.chi hω hk]
  module

lemma opp_invol (Q : CoxFactor) : Function.Involutive (opp Q.cs Set.univ) :=
  (F9.opp_univ_involutive Q.cs).1

lemma longest_square (Q : CoxFactor) :
    longest Q.cs Set.univ * longest Q.cs Set.univ = 1 := F9.Glue.longest_mul_self Q.cs

lemma longest_form (Q : CoxFactor) (v w : Q.B →₀ ℝ) :
    CoxeterMatrix.geometricForm Q.M v (CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) w) =
      CoxeterMatrix.geometricForm Q.M
        (CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) v) w := by
  rw [← Glue.geometricForm_geometricRepresentation Q.cs (longest Q.cs Set.univ) v
    (CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) w)]
  rw [← Glue.geometricRepresentation_mul_apply, longest_square, Glue.geometricRepresentation_one_apply]

/-- `σ(w₀) ω_t = -ω_{ι t}`. -/
theorem longest_fundamentalWeight (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundamentalWeights Q.M ω)
    (t : Q.B) :
    CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (ω t) = -ω (opp Q.cs Set.univ t) := by
  let ω' : Q.B → Q.B →₀ ℝ := fun i =>
    -CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (ω (opp Q.cs Set.univ i))
  have hω' : IsFundamentalWeights Q.M ω' := by
    intro i j
    have hroot : CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (simpleRoot j) =
        -simpleRoot (opp Q.cs Set.univ j) := F9.longest_simpleRoot Q.cs j
    change CoxeterMatrix.geometricForm Q.M (simpleRoot j)
      (-CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (ω (opp Q.cs Set.univ i))) = _
    rw [map_neg, longest_form, hroot, map_neg, LinearMap.neg_apply, neg_neg, hω]
    simp only [(opp_invol Q).injective.eq_iff]
  have heq : ω' = ω := F9.Glue.isFundamentalWeights_unique Q.cs hω' hω
  have h := congrFun heq (opp Q.cs Set.univ t)
  change -CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ)
    (ω (opp Q.cs Set.univ (opp Q.cs Set.univ t))) = ω (opp Q.cs Set.univ t) at h
  rw [opp_invol Q t] at h
  exact neg_eq_iff_eq_neg.mp h

lemma cpf_ext (Q : CoxFactor) {v w : CPFVtx Q.B} (hr : v.root = w.root) (hp : v.pt = w.pt) : v = w := by
  cases v
  cases w
  cases hr
  cases hp
  rfl

lemma neg_simple_inj (Q : CoxFactor) : Function.Injective (fun i : Q.B => -simpleRoot i) := by
  intro i j h
  have hh := neg_inj.mp h
  by_contra hij
  have he := congrArg (fun v : Q.B →₀ ℝ => v i) hh
  simp [simpleRoot, hij] at he

lemma jF_invol (Q : CoxFactor) (F : Refl) : Function.Involutive (jF Q.cs F) := by
  cases F with
  | S => exact fun _ => rfl
  | SR => exact opp_invol Q

lemma Jtype_colour (Q : CoxFactor) (F : Refl) (t : Q.B) (ht : t ∈ Jtype Q.cs Q.chi F) :
    Q.chi.colour (jF Q.cs F t) = (match F with | Refl.S => false | Refl.SR => true) := by
  cases F with
  | S =>
    obtain ⟨i, hi, heq⟩ := ht
    have hit := neg_simple_inj Q heq
    exact hit ▸ hi
  | SR =>
    obtain ⟨i, hi, heq⟩ := ht
    have hit := neg_simple_inj Q heq
    exact hit ▸ hi

noncomputable def aligner (Q : CoxFactor) : Refl → Q.G
  | Refl.S => Q.chi.prod false
  | Refl.SR => longest Q.cs Set.univ

lemma aligner_square (Q : CoxFactor) (F : Refl) : aligner Q F * aligner Q F = 1 := by
  cases F with
  | S => exact F44.Bridge.prod_mul_self Q.cs Q.chi false
  | SR => exact longest_square Q

lemma aligned_weight (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ)
    (hω : IsFundamentalWeights Q.M ω) (t : Q.B) (ht : t ∈ Jtype Q.cs Q.chi F) :
    CoxeterSystem.geometricRepresentation Q.cs (aligner Q F) (xv Q.chi (-simpleRoot (jF Q.cs F t))) =
      (1 / 2 : ℝ) • ω t := by
  have hc := Jtype_colour Q F t ht
  cases F with
  | S =>
    change CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot t)) = _
    rw [xv_neg_white Q ω hω t hc, map_smul, ← Glue.geometricRepresentation_mul_apply,
      F44.Bridge.prod_mul_self, Glue.geometricRepresentation_one_apply]
  | SR =>
    change CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ)
      (xv Q.chi (-simpleRoot (opp Q.cs Set.univ t))) = _
    rw [xv_neg_black Q ω hω (opp Q.cs Set.univ t) hc, map_neg, map_smul, longest_fundamentalWeight Q ω hω,
      opp_invol Q t, smul_neg, neg_neg]

lemma base_weight (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ)
    (hω : IsFundamentalWeights Q.M ω) (t : Q.B) (ht : t ∈ Jtype Q.cs Q.chi F) :
    xv Q.chi (-simpleRoot (jF Q.cs F t)) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation Q.cs (aligner Q F) (ω t) := by
  have h := congrArg (CoxeterSystem.geometricRepresentation Q.cs (aligner Q F))
    (aligned_weight Q F ω hω t ht)
  simpa only [← Glue.geometricRepresentation_mul_apply, aligner_square,
    Glue.geometricRepresentation_one_apply, map_smul] using h

lemma transport_point (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ)
    (hω : IsFundamentalWeights Q.M ω) (t : Q.B) (ht : t ∈ Jtype Q.cs Q.chi F) (w : Q.G) :
    CoxeterSystem.geometricRepresentation Q.cs (w * aligner Q F) (xv Q.chi (-simpleRoot (jF Q.cs F t))) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation Q.cs w (ω t) := by
  rw [Glue.geometricRepresentation_mul_apply, aligned_weight Q F ω hω t ht, map_smul]

lemma transport_ray (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ)
    (hω : IsFundamentalWeights Q.M ω) (t : Q.B) (ht : t ∈ Jtype Q.cs Q.chi F) (w : Q.G) :
    (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation Q.cs (w * aligner Q F) (ω t) =
      CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi (-simpleRoot (jF Q.cs F t))) := by
  rw [base_weight Q F ω hω t ht, map_smul, Glue.geometricRepresentation_mul_apply]

lemma cpf_vertex_iff (Q : CoxFactor) (v : CPFVtx Q.B) :
    v ∈ verts (cpf Q.cs Q.chi) ↔
      v.root ∈ aPos Q.cs ∧ ∃ u : Q.G, v.pt = CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi v.root) := by
  constructor
  · intro hv
    exact (singleton_mem_cpf Q.cs Q.chi v).mp (Finset.mem_filter.mp hv).2
  · intro hv
    exact cpf_face_subset_verts Q.cs Q.chi {v} ((singleton_mem_cpf Q.cs Q.chi v).mpr hv)
      (Finset.mem_singleton_self v)

/-- A Coxeter vertex of type `J(F)` goes to a vertex of CPF (its root is in `A_F` by `Jtype`). -/
theorem cpfOfCox_mem_verts (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundamentalWeights Q.M ω)
    (x : CoxVertex Q.cs) (hx : x.1 ∈ Jtype Q.cs Q.chi F) :
    cpfOfCox Q.cs ω F x ∈ verts (cpf Q.cs Q.chi) := by
  apply (cpf_vertex_iff Q _).mpr
  refine ⟨(F16.CpfApi.mem_aPos Q.cs _).mpr (Or.inr ⟨jF Q.cs F x.1, rfl⟩), x.2.out * aligner Q F, ?_⟩
  exact (transport_point Q F ω hω x.1 hx x.2.out).symm

lemma half_inj (Q : CoxFactor) {a b : Q.B →₀ ℝ} (h : (1 / 2 : ℝ) • a = (1 / 2 : ℝ) • b) : a = b := by
  have hh := congrArg (fun v : Q.B →₀ ℝ => (2 : ℝ) • v) h
  simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using hh

theorem cpfOfCox_injective (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ)
    (hinj : Function.Injective (coxRay Q.cs ω)) :
    Function.Injective (cpfOfCox Q.cs ω F) := by
  intro x y h
  exact hinj (half_inj Q (congrArg CPFVtx.pt h))

theorem cpfOfCox_surj (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundamentalWeights Q.M ω)
    (hmk : ∀ (t : Q.B) (z : Q.G),
      coxRay Q.cs ω ⟨t, (QuotientGroup.mk z : Q.G ⧸ maxParabolic Q.cs t)⟩ =
        CoxeterSystem.geometricRepresentation Q.cs z (ω t)) :
    ∀ v ∈ verts (cpf Q.cs Q.chi), v.root ∈ AF Q.chi F →
      ∃ x : CoxVertex Q.cs, x.1 ∈ Jtype Q.cs Q.chi F ∧ cpfOfCox Q.cs ω F x = v := by
  intro v hv hAF
  obtain ⟨_, u, hu⟩ := (cpf_vertex_iff Q v).mp hv
  have hex : ∃ i : Q.B, v.root = -simpleRoot i := by
    cases F with
    | S => obtain ⟨i, _, hi⟩ := hAF; exact ⟨i, hi⟩
    | SR => obtain ⟨i, _, hi⟩ := hAF; exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  let t := jF Q.cs F i
  have hj : jF Q.cs F t = i := jF_invol Q F i
  have ht : t ∈ Jtype Q.cs Q.chi F := by
    change -simpleRoot (jF Q.cs F t) ∈ AF Q.chi F
    rw [hj, ← hi]
    exact hAF
  refine ⟨⟨t, QuotientGroup.mk (u * aligner Q F)⟩, ht, ?_⟩
  apply cpf_ext Q
  · exact (congrArg (fun j => -simpleRoot j) hj).trans hi.symm
  · change (1 / 2 : ℝ) • coxRay Q.cs ω ⟨t, QuotientGroup.mk (u * aligner Q F)⟩ = v.pt
    rw [hmk, transport_ray Q F ω hω t ht, hj, ← hi, hu]

lemma negative_set_cluster (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ))
    (hf : ∀ a ∈ f, ∃ i : Q.B, a = -simpleRoot i) : f ∈ gammaC Q.chi := by
  apply (F16.CpfApi.mem_gammaC_iff Q.chi f).mpr
  refine ⟨fun a ha => (F16.CpfApi.mem_aPos Q.cs a).mpr (Or.inr (hf a ha)), ?_⟩
  intro a ha b hb hab
  obtain ⟨i, rfl⟩ := hf a ha
  obtain ⟨j, rfl⟩ := hf b hb
  have hij : i ≠ j := fun h => hab (h ▸ rfl)
  refine ⟨0, i, rfl, ?_⟩
  simp [simpleRoot, hij]

lemma ray_from_common (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ)
    (hmk : ∀ (t : Q.B) (z : Q.G),
      coxRay Q.cs ω ⟨t, (QuotientGroup.mk z : Q.G ⧸ maxParabolic Q.cs t)⟩ =
        CoxeterSystem.geometricRepresentation Q.cs z (ω t))
    (w : Q.G) (x : CoxVertex Q.cs) (hx : (QuotientGroup.mk w : Q.G ⧸ maxParabolic Q.cs x.1) = x.2) :
    coxRay Q.cs ω x = CoxeterSystem.geometricRepresentation Q.cs w (ω x.1) := by
  rcases x with ⟨t, q⟩
  dsimp only at hx ⊢
  subst q
  exact hmk t w

lemma cpfOfCox_common (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ)
    (hω : IsFundamentalWeights Q.M ω) (w : Q.G) (x : CoxVertex Q.cs)
    (hx : x.1 ∈ Jtype Q.cs Q.chi F)
    (hr : coxRay Q.cs ω x = CoxeterSystem.geometricRepresentation Q.cs w (ω x.1)) :
    cpfOfCox Q.cs ω F x =
      ⟨-simpleRoot (jF Q.cs F x.1),
        CoxeterSystem.geometricRepresentation Q.cs (w * aligner Q F) (xv Q.chi (-simpleRoot (jF Q.cs F x.1)))⟩ := by
  apply cpf_ext Q
  · rfl
  · change (1 / 2 : ℝ) • coxRay Q.cs ω x = _
    rw [hr, transport_point Q F ω hω x.1 hx]

/-- a set of Coxeter vertices of type `J(F)` is a face of the Coxeter complex iff its image is a face of
CPF. -/
theorem cpfOfCox_face_iff (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundamentalWeights Q.M ω)
    (hinj : Function.Injective (coxRay Q.cs ω))
    (hmk : ∀ (t : Q.B) (z : Q.G),
      coxRay Q.cs ω ⟨t, (QuotientGroup.mk z : Q.G ⧸ maxParabolic Q.cs t)⟩ =
        CoxeterSystem.geometricRepresentation Q.cs z (ω t))
    (s : Finset (CoxVertex Q.cs)) (hs : ∀ x ∈ s, x.1 ∈ Jtype Q.cs Q.chi F) :
    s ∈ coxeterComplex Q.cs ↔ s.image (cpfOfCox Q.cs ω F) ∈ cpf Q.cs Q.chi := by
  classical
  constructor
  · intro hface
    obtain ⟨w, hw⟩ := (F2.CoxLinks.mem_coxeterComplex_iff_common Q.cs s).mp hface
    let f : Finset (Q.B →₀ ℝ) := s.image fun x => -simpleRoot (jF Q.cs F x.1)
    have hf : f ∈ gammaC Q.chi := by
      apply negative_set_cluster Q f
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨jF Q.cs F x.1, rfl⟩
    apply (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mpr
    refine ⟨f, hf, w * aligner Q F, ?_⟩
    intro v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨-simpleRoot (jF Q.cs F x.1), Finset.mem_image_of_mem _ hx, ?_⟩
      exact (cpfOfCox_common Q F ω hω w x (hs x hx) (ray_from_common Q ω hmk w x (hw x hx))).symm
    · rintro ⟨a, ha, hav⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_image.mpr
      refine ⟨x, hx, ?_⟩
      exact (cpfOfCox_common Q F ω hω w x (hs x hx) (ray_from_common Q ω hmk w x (hw x hx))).trans hav
  · intro hface
    obtain ⟨f, hf, w, hw⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mp hface
    apply (F2.CoxLinks.mem_coxeterComplex_iff_common Q.cs s).mpr
    refine ⟨w * aligner Q F, ?_⟩
    intro x hx
    obtain ⟨a, ha, hav⟩ := (hw (cpfOfCox Q.cs ω F x)).mp (Finset.mem_image_of_mem _ hx)
    have haroot : a = -simpleRoot (jF Q.cs F x.1) := congrArg CPFVtx.root hav
    have hapt : CoxeterSystem.geometricRepresentation Q.cs w (xv Q.chi a) =
        (1 / 2 : ℝ) • coxRay Q.cs ω x := congrArg CPFVtx.pt hav
    rw [haroot, ← transport_ray Q F ω hω x.1 (hs x hx)] at hapt
    have hr := half_inj Q hapt
    have heq : (⟨x.1, QuotientGroup.mk (w * aligner Q F)⟩ : CoxVertex Q.cs) = x := by
      apply hinj
      rw [hmk]
      exact hr
    rcases x with ⟨t, q⟩
    exact eq_of_heq (Sigma.mk.inj heq).2

theorem cpfOfCox_equivariant (Q : CoxFactor) (F : Refl) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundamentalWeights Q.M ω)
    (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hiota : ∀ i, opp Q.cs Set.univ (d i) = d (opp Q.cs Set.univ i))
    (hray : ∀ v : CoxVertex Q.cs,
      coxRay Q.cs ω (coxAct Q.cs u d hd.1 v) =
        CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d (coxRay Q.cs ω v)))
    (hsign : ∀ v : CPFVtx Q.B, v ∈ verts (cpf Q.cs Q.chi) → v.root ∈ AF Q.chi F →
      pieceT Q (some F) u d v =
        ⟨Finsupp.mapDomain d v.root,
          F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt)⟩)
    (x : CoxVertex Q.cs) (hx : x.1 ∈ Jtype Q.cs Q.chi F) :
    cpfOfCox Q.cs ω F (coxAct Q.cs u d hd.1 x) = pieceT Q (some F) u d (cpfOfCox Q.cs ω F x) := by
  have hv := cpfOfCox_mem_verts Q F ω hω x hx
  have haf : (cpfOfCox Q.cs ω F x).root ∈ AF Q.chi F := hx
  rw [hsign _ hv haf]
  have hj : jF Q.cs F (d x.1) = d (jF Q.cs F x.1) := by
    cases F with
    | S => rfl
    | SR => exact hiota x.1
  apply cpf_ext Q
  · change -simpleRoot (jF Q.cs F (d x.1)) = Finsupp.mapDomain d (-simpleRoot (jF Q.cs F x.1))
    rw [hj]
    simp only [simpleRoot, ← Finsupp.single_neg, Finsupp.mapDomain_single]
  · change (1 / 2 : ℝ) • coxRay Q.cs ω (coxAct Q.cs u d hd.1 x) =
      CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d ((1 / 2 : ℝ) • coxRay Q.cs ω x))
    rw [hray, Finsupp.mapDomain_smul, map_smul]

end Core

end HXT31
