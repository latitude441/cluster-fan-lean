/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base002.Main
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT29

open F1 F2 F16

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

end Defs

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `δ (s_i) = s_{d i}`. -/
theorem diagHom_simple (cs : CoxeterSystem M W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) (i : B) :
    diagHom cs d hd (cs.simple i) = cs.simple (d i) := by
  exact cs.lift_apply_simple _ i

lemma inv_preserves (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) :
    ∀ i j, M (d.symm i) (d.symm j) = M i j := by
  intro i j
  simpa only [Equiv.apply_symm_apply] using (hd (d.symm i) (d.symm j)).symm

lemma diagHom_inv (cs : CoxeterSystem M W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (z : W) :
    diagHom cs d.symm (inv_preserves d hd) (diagHom cs d hd z) = z := by
  have h : (diagHom cs d.symm (inv_preserves d hd)).comp (diagHom cs d hd) = MonoidHom.id W := by
    apply cs.ext_simple
    intro i
    simp only [MonoidHom.comp_apply, diagHom_simple, Equiv.symm_apply_apply, MonoidHom.id_apply]
  exact DFunLike.congr_fun h z

lemma diagHom_mem (cs : CoxeterSystem M W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (t : B) (z : W) (hz : z ∈ maxParabolic cs t) :
    diagHom cs d hd z ∈ maxParabolic cs (d t) := by
  change z ∈ Subgroup.closure (cs.simple '' {t}ᶜ) at hz
  induction hz using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    rw [diagHom_simple]
    apply Subgroup.subset_closure
    exact ⟨d i, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, d.injective.eq_iff] using hi, rfl⟩
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul a b ha hb iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
  | inv a ha ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

/-- `δ` maps `W_{B \ {t}}` onto `W_{B \ {d t}}`. -/
theorem diagHom_mem_maxParabolic_iff (cs : CoxeterSystem M W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (t : B) (z : W) :
    diagHom cs d hd z ∈ maxParabolic cs (d t) ↔ z ∈ maxParabolic cs t := by
  constructor
  · intro hz
    have h := diagHom_mem cs d.symm (inv_preserves d hd) (d t) (diagHom cs d hd z) hz
    simpa only [diagHom_inv, Equiv.symm_apply_apply] using h
  · exact diagHom_mem cs d hd t z

lemma form_mapDomain (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (x y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.mapDomain d x) (Finsupp.mapDomain d y) =
      CoxeterMatrix.geometricForm M x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hx, hx']
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [Finsupp.mapDomain_add, map_add, hy, hy']
    | single j b =>
      simp only [Finsupp.mapDomain_single, Glue.geometricForm_single_single, hd]

lemma mapDomain_simple (d : Equiv.Perm B) (i : B) :
    Finsupp.mapDomain d (simpleRoot i) = simpleRoot (d i) := by
  simp only [simpleRoot, Finsupp.mapDomain_single]

/-- `σ(δ z) ∘ d = d ∘ σ(z)` on `V = B →₀ ℝ` (`d` permutes the basis). -/
theorem geometricRepresentation_diagHom (cs : CoxeterSystem M W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (z : W) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (diagHom cs d hd z) (Finsupp.mapDomain d x) =
      Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x) := by
  have hz : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs (diagHom cs d hd z) (Finsupp.mapDomain d x) =
        Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x) := by
    induction z using cs.simple_induction_left with
    | one => intro x; simp only [map_one, Module.End.one_apply]
    | mul_simple_left w i ih =>
      intro x
      rw [map_mul, Glue.geometricRepresentation_mul_apply, diagHom_simple,
        Glue.geometricRepresentation_mul_apply, ih, Glue.geometricRepresentation_simple_apply,
        Glue.geometricRepresentation_simple_apply, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul,
        mapDomain_simple]
      rw [← mapDomain_simple d i, form_mapDomain d hd]
  exact hz x

lemma form_eq_coord (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) (i : B) :
    CoxeterMatrix.geometricForm M v (ω i) = v i := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, LinearMap.sum_apply]
  have hs (j : B) : CoxeterMatrix.geometricForm M (Finsupp.single j (v j)) (ω i) =
      v j * (if j = i then 1 else 0) := by
    rw [← Finsupp.smul_single_one j (v j), map_smul, LinearMap.smul_apply]
    change v j * CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = _
    rw [hω i j]
  simp_rw [hs]
  simp

lemma weights_unique (ω ω' : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hω' : IsFundamentalWeights M ω') : ω = ω' := by
  funext i
  apply sub_eq_zero.mp
  have hv (j : B) : CoxeterMatrix.geometricForm M (simpleRoot j) (ω i - ω' i) = 0 := by
    rw [map_sub, hω i j, hω' i j, sub_self]
  ext k
  rw [← form_eq_coord ω hω, Glue.geometricForm_comm]
  conv_lhs => rw [← Finsupp.univ_sum_single (ω k)]
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finsupp.smul_single_one j ((ω k) j), map_smul, LinearMap.smul_apply]
  change (ω k) j * CoxeterMatrix.geometricForm M (simpleRoot j) (ω i - ω' i) = 0
  rw [hv, mul_zero]

/-- `d` permutes the fundamental weights: `d ω_t = ω_{d t}`. -/
theorem mapDomain_fundamentalWeights (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (t : B) :
    Finsupp.mapDomain d (ω t) = ω (d t) := by
  let ω' : B → B →₀ ℝ := fun i => Finsupp.mapDomain d (ω (d.symm i))
  have hω' : IsFundamentalWeights M ω' := by
    intro i j
    change CoxeterMatrix.geometricForm M (simpleRoot j) (Finsupp.mapDomain d (ω (d.symm i))) = _
    rw [← Equiv.apply_symm_apply d j, ← mapDomain_simple, form_mapDomain d hd, hω]
    simp only [Equiv.apply_symm_apply, d.symm.injective.eq_iff]
  have h := congrFun (weights_unique ω' ω hω' hω) (d t)
  simpa only [ω', Equiv.symm_apply_apply] using h

/-- The action does not depend on the representative. -/
theorem coxAct_mk (cs : CoxeterSystem M W) (u : W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (t : B) (z : W) :
    coxAct cs u d hd ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      ⟨d t, (QuotientGroup.mk (u * diagHom cs d hd z) : W ⧸ maxParabolic cs (d t))⟩ := by
  obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul (s := maxParabolic cs t) z
  apply congrArg (fun q : W ⧸ maxParabolic cs (d t) => (⟨d t, q⟩ : CoxVertex cs))
  rw [hp, map_mul, ← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ (diagHom_mem cs d hd t p p.property)

lemma coxRay_rep (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (t : B) (z : W) :
    coxRay cs ω ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      CoxeterSystem.geometricRepresentation cs z (ω t) := by
  obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul (s := maxParabolic cs t) z
  change CoxeterSystem.geometricRepresentation cs (QuotientGroup.mk z : W ⧸ maxParabolic cs t).out (ω t) = _
  rw [hp, Glue.geometricRepresentation_mul_apply]
  have hfix := (F9.Glue.fixer_fundamentalWeights cs hω {t} p).mpr p.property
  have hfix' : CoxeterSystem.geometricRepresentation cs p (ω t) = ω t := hfix t (by simp)
  rw [hfix']

theorem coxAct_ray (cs : CoxeterSystem M W) (u : W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (v : CoxVertex cs) :
    coxRay cs ω (coxAct cs u d hd v) =
      CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d (coxRay cs ω v)) := by
  rcases v with ⟨t, q⟩
  refine Quotient.inductionOn q ?_
  intro z
  rw [coxAct_mk, coxRay_rep cs ω hω, coxRay_rep cs ω hω,
    Glue.geometricRepresentation_mul_apply, ← mapDomain_fundamentalWeights d hd ω hω t,
    geometricRepresentation_diagHom]

lemma mem_coxeterComplex_iff (cs : CoxeterSystem M W) (c : Finset (CoxVertex cs)) :
    c ∈ coxeterComplex cs ↔ IsCosetFace (maxParabolic cs) c := by
  classical
  simp only [coxeterComplex, cosetComplex, Finset.mem_filter, Finset.mem_univ, true_and]

lemma coxAct_colour (cs : CoxeterSystem M W) (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (v : CoxVertex cs) :
    (coxAct cs u d hd v).1 = d v.1 := rfl

/-- faces of the Coxeter complex go to faces. -/
theorem coxAct_face (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)] (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) :
    ∀ c ∈ coxeterComplex cs, c.image (coxAct cs u d hd) ∈ coxeterComplex cs := by
  classical
  letI : DecidableEq (CoxVertex cs) := (inferInstance : LinearOrder (CoxVertex cs)).toDecidableEq
  intro c hc
  obtain ⟨hcol, w, hw⟩ := (mem_coxeterComplex_iff cs c).mp hc
  apply (mem_coxeterComplex_iff cs _).mpr
  constructor
  · intro a ha b hb hab
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.mp hb
    have h : a0.1 = b0.1 := d.injective hab
    rw [hcol a0 ha0 b0 hb0 h]
  · refine ⟨u * diagHom cs d hd w, ?_⟩
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    have hrep : v = ⟨v.1, (QuotientGroup.mk w : W ⧸ maxParabolic cs v.1)⟩ := by
      exact Sigma.ext rfl (heq_of_eq (hw v hv).symm)
    rw [hrep, coxAct_mk]

theorem coxAct_bijective (cs : CoxeterSystem M W) (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) :
    Function.Bijective (coxAct cs u d hd) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨t, q⟩ ⟨t', q'⟩ h
  have ht : t = t' := d.injective (congrArg Sigma.fst h)
  subst t'
  have hq : (QuotientGroup.mk (u * diagHom cs d hd q.out) : W ⧸ maxParabolic cs (d t)) =
      QuotientGroup.mk (u * diagHom cs d hd q'.out) := eq_of_heq (Sigma.mk.inj h).2
  have hm := QuotientGroup.eq.mp hq
  have hm' : diagHom cs d hd (q.out⁻¹ * q'.out) ∈ maxParabolic cs (d t) := by
    simpa only [map_mul, map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hm
  have heq : (QuotientGroup.mk q.out : W ⧸ maxParabolic cs t) = QuotientGroup.mk q'.out :=
    QuotientGroup.eq.mpr ((diagHom_mem_maxParabolic_iff cs d hd t _).mp hm')
  have hh : q = q' := by simpa only [Quotient.out_eq] using heq
  rw [hh]

/-- every atom of the action is one fixed vertex. -/
theorem atoms_coxAct (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)] (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hinj : Function.Injective (coxRay cs ω)) (hdd : d * d = 1)
    (hneg : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d x) = -x → x = 0) :
    ∀ s ∈ atoms (coxeterComplex cs) (coxAct cs u d hd), ∃ v, s = {v} ∧ coxAct cs u d hd v = v := by
  classical
  letI : DecidableEq (CoxVertex cs) := (inferInstance : LinearOrder (CoxVertex cs)).toDecidableEq
  intro s hs
  obtain ⟨hsY, hsne, hsT, hsmin⟩ := F16.OrbitApi.mem_atoms_iff.mp hs
  obtain ⟨v, hv⟩ := hsne
  let T := coxAct cs u d hd
  have hmem (a : CoxVertex cs) (ha : a ∈ s) : T a ∈ s := by
    rw [← hsT]
    exact Finset.mem_image_of_mem _ ha
  have hTv : T v ∈ s := hmem v hv
  have hTTv : T (T v) = v := by
    apply coxeterComplex_colour_injective cs s hsY _ (hmem _ hTv) _ hv
    change d (d v.1) = v.1
    have hh := DFunLike.congr_fun hdd v.1
    exact hh
  let r := coxRay cs ω v
  let r' := coxRay cs ω (T v)
  have hr : CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d r) = r' :=
    (coxAct_ray cs u d hd ω hω v).symm
  have hr' : CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d r') = r := by
    rw [← coxAct_ray cs u d hd ω hω (T v)]
    change coxRay cs ω (T (T v)) = r
    rw [hTTv]
  have hz : r - r' = 0 := by
    apply hneg
    rw [Finsupp.mapDomain_sub, map_sub, hr, hr']
    abel
  have hfix : T v = v := hinj (sub_eq_zero.mp hz).symm
  have hsingle : ({v} : Finset (CoxVertex cs)) ∈ coxeterComplex cs :=
    (coxeterComplex_isComplex cs).2 s hsY {v} (Finset.singleton_subset_iff.mpr hv)
  have himage : ({v} : Finset (CoxVertex cs)).image (coxAct cs u d hd) = {v} := by
    rw [Finset.image_singleton]
    change {T v} = {v}
    rw [hfix]
  have heq := hsmin {v} hsingle (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v) himage
  exact ⟨v, heq.symm, hfix⟩

end Core

end HXT29
