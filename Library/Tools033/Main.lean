/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Main
public import Library.Base016.Main
public import Library.Base007.Main
public import Library.Base013.Main
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT33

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

lemma ridge_extras {V : Type*} [DecidableEq V] (s t : Finset V)
    (he : s.card = t.card) (hr : (s ∩ t).card + 1 = s.card) :
    ∃ a b, a ∉ s ∩ t ∧ b ∉ s ∩ t ∧ a ≠ b ∧
      s = insert a (s ∩ t) ∧ t = insert b (s ∩ t) := by
  have ha : (s \ t).card = 1 := by
    have := Finset.card_sdiff_add_card_inter s t
    omega
  have hb : (t \ s).card = 1 := by
    have := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm t s] at this
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ha
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hb
  have has : a ∈ s ∧ a ∉ t := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have hbt : b ∈ t ∧ b ∉ s := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => has.2 (Finset.mem_inter.mp h).2
  · exact fun h => hbt.2 (Finset.mem_inter.mp h).1
  · intro h; exact has.2 (h ▸ hbt.1)
  · have h := Finset.sdiff_union_inter s t
    simpa only [ha, Finset.singleton_union] using h.symm
  · have h := Finset.sdiff_union_inter t s
    simpa only [hb, Finset.singleton_union, Finset.inter_comm t s] using h.symm

lemma atom_singleton_of_face {V : Type*} [LinearOrder V] [LinearOrder (AtomOf V)]
    (Y : Finset (Finset V)) (T : V → V)
    (hat : ∀ a ∈ atoms Y T, ∃ v, a = {v} ∧ T v = v)
    {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) {a : AtomOf V} (ha : a ∈ s) :
    ∃ v, a.val = {v} ∧ T v = v := by
  obtain ⟨a', ha', he⟩ := Finset.mem_map.mp ((F16.OrbitApi.mem_orbitC_iff.mp hs).1 ha)
  subst a
  exact hat a' ha'

noncomputable def atomPoint {V : Type*} [Nonempty V] (a : AtomOf V) : V :=
  Classical.epsilon (fun v => a.val = {v})

lemma atomPoint_spec {V : Type*} [Nonempty V] (a : AtomOf V)
    (ha : ∃ v, a.val = {v}) : a.val = {atomPoint a} :=
  Classical.epsilon_spec ha

lemma atomPoint_inj {V : Type*} [Nonempty V] {a b : AtomOf V}
    (ha : a.val = {atomPoint a}) (hb : b.val = {atomPoint b})
    (h : atomPoint a = atomPoint b) : a = b := by
  have he : a.val = b.val := by rw [ha, hb, h]
  cases a; cases b
  exact congrArg AtomOf.mk he

lemma atomPoint_mem {V : Type*} [Nonempty V] [DecidableEq V]
    {s : Finset (AtomOf V)} {a : AtomOf V} (ha : a ∈ s)
    (h : a.val = {atomPoint a}) : atomPoint a ∈ s.biUnion AtomOf.val := by
  apply Finset.mem_biUnion.mpr
  exact ⟨a, ha, by rw [h]; exact Finset.mem_singleton_self _⟩

lemma fixed_kernel_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A G L : E →ₗ[ℝ] E) (hL : Function.Bijective L)
    (h : ∀ x, A (L x) = L (G x)) :
    Module.finrank ℝ (LinearMap.ker (G - LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (A - LinearMap.id)) := by
  have mem (Q : E →ₗ[ℝ] E) (x : E) :
      x ∈ LinearMap.ker (Q - LinearMap.id) ↔ Q x = x := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  let f : LinearMap.ker (G - LinearMap.id) →ₗ[ℝ] LinearMap.ker (A - LinearMap.id) :=
    { toFun := fun x => ⟨L x, (mem A _).mpr (by rw [h, (mem G _).mp x.property])⟩
      map_add' := by intro x y; apply Subtype.ext; exact L.map_add _ _
      map_smul' := by intro r x; apply Subtype.ext; exact L.map_smul r _ }
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      exact hL.1 (congrArg Subtype.val he)
    · intro y
      obtain ⟨x, hx⟩ := hL.2 (y : E)
      have hG : G x = x := hL.1 (by rw [← h, hx, (mem A _).mp y.property])
      exact ⟨⟨x, (mem G _).mpr hG⟩, Subtype.ext hx⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

lemma ray_in_chamber (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hrmk : ∀ t z, coxRay cs ω ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      CoxeterSystem.geometricRepresentation cs z (ω t))
    (z : W) (v : CoxVertex cs) (hv : v ∈ chamber cs z) :
    coxRay cs ω v = CoxeterSystem.geometricRepresentation cs z (ω v.1) := by
  have he := (F2.CoxLinks.mem_chamber_iff cs z v).mp hv
  have hv' : v = ⟨v.1, (QuotientGroup.mk z : W ⧸ maxParabolic cs v.1)⟩ :=
    Sigma.ext rfl (heq_of_eq he.symm)
  conv_lhs => rw [hv']
  exact hrmk _ _

lemma ray_action_from_mk (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (u : W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (hrmk : ∀ t z, coxRay cs ω ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      CoxeterSystem.geometricRepresentation cs z (ω t))
    (hmk : ∀ t z, coxAct cs u d hd ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      ⟨d t, (QuotientGroup.mk (u * diagHom cs d hd z) : W ⧸ maxParabolic cs (d t))⟩)
    (hgd : ∀ z x, CoxeterSystem.geometricRepresentation cs (diagHom cs d hd z) (Finsupp.mapDomain d x) =
      Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x))
    (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t)) (v : CoxVertex cs) :
    coxRay cs ω (coxAct cs u d hd v) =
      CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d (coxRay cs ω v)) := by
  rcases v with ⟨t, q⟩
  refine Quotient.inductionOn q ?_
  intro z
  rw [hmk, hrmk, hrmk, F16.Glue.geometricRepresentation_mul_apply, ← hmap, hgd]

lemma twisted_intertwine (cs : CoxeterSystem M W) (u z : W)
    (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (hgd : ∀ z x, CoxeterSystem.geometricRepresentation cs (diagHom cs d hd z) (Finsupp.mapDomain d x) =
      Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x)) (x : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs u
        (Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x)) =
      CoxeterSystem.geometricRepresentation cs z
        (CoxeterSystem.geometricRepresentation cs (z⁻¹ * u * diagHom cs d hd z) (Finsupp.mapDomain d x)) := by
  rw [← hgd, ← F16.Glue.geometricRepresentation_mul_apply,
    ← F16.Glue.geometricRepresentation_mul_apply]
  congr 1
  group

theorem ridge_transport (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)]
    [LinearOrder (AtomOf (CoxVertex cs))] [Fintype (AtomOf (CoxVertex cs))] (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j)
    (hinj : Function.Injective (coxRay cs ω))
    (hrmk : ∀ (t : B) (z : W), coxRay cs ω ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      CoxeterSystem.geometricRepresentation cs z (ω t))
    (hmk : ∀ (t : B) (z : W), coxAct cs u d hd ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      ⟨d t, (QuotientGroup.mk (u * diagHom cs d hd z) : W ⧸ maxParabolic cs (d t))⟩)
    (hgd : ∀ (z : W) (x : B →₀ ℝ),
      CoxeterSystem.geometricRepresentation cs (diagHom cs d hd z) (Finsupp.mapDomain d x) =
        Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x))
    (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hatoms : ∀ s ∈ atoms (coxeterComplex cs) (coxAct cs u d hd), ∃ v, s = {v} ∧ coxAct cs u d hd v = v)
    (hneg : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d x) = -x → x = 0)
    (hsph : IsHomologySphere (orbitC (coxeterComplex cs) (coxAct cs u d hd))
      ((Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) : ℤ) - 1))
    (s t : Finset (AtomOf (CoxVertex cs)))
    (hs : s ∈ facets (orbitC (coxeterComplex cs) (coxAct cs u d hd)))
    (ht : t ∈ facets (orbitC (coxeterComplex cs) (coxAct cs u d hd)))
    (hr : (s ∩ t).card + 1 = s.card) :
    ∃ (K : Finset B) (z g y : W) (ta tb : B), g = z⁻¹ * u * diagHom cs d hd z ∧
      g ∈ F2.parabolic cs (K : Set B) ∧ (∀ i, i ∉ K → d i = i) ∧
      (∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d x) = -x → x = 0) ∧
      Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) =
        Kᶜ.card + 1 ∧
      ta ∈ K ∧ tb ∈ K ∧ y ∈ F2.parabolic cs (K : Set B) ∧
      CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d (ω ta)) = ω ta ∧
      CoxeterSystem.geometricRepresentation cs g
        (Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs y (ω tb))) =
        CoxeterSystem.geometricRepresentation cs y (ω tb) ∧
      CoxeterSystem.geometricRepresentation cs y (ω tb) ≠ ω ta ∧
      ∀ c : Bool,
        (s.filter (fun a => ∃ v ∈ a.val, χ.colour v.1 = c)).card + (if χ.colour tb = c then 1 else 0) =
          (t.filter (fun a => ∃ v ∈ a.val, χ.colour v.1 = c)).card + (if χ.colour ta = c then 1 else 0) := by
  classical
  letI : DecidableEq (CoxVertex cs) := (inferInstance : LinearOrder (CoxVertex cs)).toDecidableEq
  letI : DecidableEq (AtomOf (CoxVertex cs)) :=
    (inferInstance : LinearOrder (AtomOf (CoxVertex cs))).toDecidableEq
  let H := (CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d)
  have hsc : s.card = Module.finrank ℝ (LinearMap.ker (H - LinearMap.id)) := by
    have h := F2.CsContract.card_facet_of_sphere _ _ hsph s hs
    dsimp [H]
    omega
  have htc : t.card = s.card := by
    have h := F2.CsContract.card_facet_of_sphere _ _ hsph t ht
    dsimp [H] at hsc
    omega
  have hsface := (F1.Glue.mem_facets_iff.mp hs).1
  have htface := (F1.Glue.mem_facets_iff.mp ht).1
  have hsf := (F16.OrbitApi.mem_orbitC_iff.mp hsface).2
  have htf := (F16.OrbitApi.mem_orbitC_iff.mp htface).2
  obtain ⟨a, b, har, hbr, hab, hsa, htb⟩ := ridge_extras s t htc.symm hr
  have has : a ∈ s := by rw [hsa]; exact Finset.mem_insert_self _ _
  have hbt : b ∈ t := by rw [htb]; exact Finset.mem_insert_self _ _
  obtain ⟨v0, hv0, -⟩ := atom_singleton_of_face _ _ hatoms hsface has
  letI : Nonempty (CoxVertex cs) := ⟨v0⟩
  have hsing : ∀ q : Finset (AtomOf (CoxVertex cs)),
      q ∈ orbitC (coxeterComplex cs) (coxAct cs u d hd) →
      ∀ A ∈ q, A.val = {atomPoint A} ∧ coxAct cs u d hd (atomPoint A) = atomPoint A := by
    intro q hq A hA
    obtain ⟨v, hv, hfix⟩ := atom_singleton_of_face _ _ hatoms hq hA
    have he := atomPoint_spec A ⟨v, hv⟩
    have hv' : v = atomPoint A := Finset.singleton_injective (hv.symm.trans he)
    exact ⟨he, hv' ▸ hfix⟩
  let f : AtomOf (CoxVertex cs) → B := fun A => (atomPoint A).1
  have hfi : ∀ q : Finset (AtomOf (CoxVertex cs)),
      q ∈ orbitC (coxeterComplex cs) (coxAct cs u d hd) → Set.InjOn f (q : Set _) := by
    intro q hq A hA C hC he
    have hA' := (hsing q hq A hA).1
    have hC' := (hsing q hq C hC).1
    apply atomPoint_inj hA' hC'
    exact F2.coxeterComplex_colour_injective cs _ (F16.OrbitApi.mem_orbitC_iff.mp hq).2
      _ (atomPoint_mem hA hA') _ (atomPoint_mem hC hC') he
  let J := (s ∩ t).image f
  let K := Jᶜ
  have hJcard : J.card = (s ∩ t).card := Finset.card_image_of_injOn (by
    intro A hA C hC he
    exact hfi s hsface (Finset.mem_inter.mp hA).1 (Finset.mem_inter.mp hC).1 he)
  have hta : f a ∈ K := by
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨A, hA, he⟩ := Finset.mem_image.mp h
    have he' := hfi s hsface (Finset.mem_inter.mp hA).1 has he
    exact har (he' ▸ hA)
  have htb' : f b ∈ K := by
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨A, hA, he⟩ := Finset.mem_image.mp h
    have he' := hfi t htface (Finset.mem_inter.mp hA).2 hbt he
    exact hbr (he' ▸ hA)
  obtain ⟨z, hz⟩ := F2.CoxLinks.exists_subset_chamber cs hsf
  obtain ⟨z', hz'⟩ := F2.CoxLinks.exists_subset_chamber cs htf
  let g := z⁻¹ * u * diagHom cs d hd z
  let y := z⁻¹ * z'
  let G := (CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d)
  let L := CoxeterSystem.geometricRepresentation cs z
  have hL : Function.Bijective L := by
    constructor
    · exact F16.Glue.geometricRepresentation_apply_injective cs z
    · intro x
      exact ⟨CoxeterSystem.geometricRepresentation cs z⁻¹ x,
        F16.Glue.geometricRepresentation_apply_inv_apply cs z x⟩
  have hconj : ∀ x, H (L x) = L (G x) := twisted_intertwine cs u z d hd hgd
  have hGneg : ∀ x, G x = -x → x = 0 := by
    intro x hx
    apply hL.1
    rw [map_zero]
    apply hneg
    change H (L x) = -L x
    rw [hconj, hx, map_neg]
  have hGdim : Module.finrank ℝ (LinearMap.ker (G - LinearMap.id)) = Kᶜ.card + 1 := by
    rw [fixed_kernel_finrank H G L hL hconj, ← hsc]
    simpa only [K, compl_compl, hJcard] using hr.symm
  have hfixed : ∀ q : Finset (AtomOf (CoxVertex cs)),
      q ∈ orbitC (coxeterComplex cs) (coxAct cs u d hd) → ∀ A ∈ q,
      H (coxRay cs ω (atomPoint A)) = coxRay cs ω (atomPoint A) := by
    intro q hq A hA
    change CoxeterSystem.geometricRepresentation cs u
      (Finsupp.mapDomain d (coxRay cs ω (atomPoint A))) = _
    rw [← ray_action_from_mk cs ω u d hd hrmk hmk hgd hmap, (hsing q hq A hA).2]
  have hsz : ∀ A ∈ s, coxRay cs ω (atomPoint A) = L (ω (f A)) := by
    intro A hA
    exact ray_in_chamber cs ω hrmk z _ (hz (atomPoint_mem hA (hsing s hsface A hA).1))
  have htz : ∀ A ∈ t, coxRay cs ω (atomPoint A) =
      CoxeterSystem.geometricRepresentation cs z' (ω (f A)) := by
    intro A hA
    exact ray_in_chamber cs ω hrmk z' _ (hz' (atomPoint_mem hA (hsing t htface A hA).1))
  have hyz : ∀ x, L (CoxeterSystem.geometricRepresentation cs y x) =
      CoxeterSystem.geometricRepresentation cs z' x := by
    intro x
    change CoxeterSystem.geometricRepresentation cs z
      (CoxeterSystem.geometricRepresentation cs (z⁻¹ * z') x) = _
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
  have hJd : ∀ i ∈ J, d i = i := by
    intro i hi
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hi
    exact congrArg Sigma.fst (hsing s hsface A (Finset.mem_inter.mp hA).1).2
  have hJg : ∀ i ∈ J, CoxeterSystem.geometricRepresentation cs g (ω i) = ω i := by
    intro i hi
    obtain ⟨A, hA, he⟩ := Finset.mem_image.mp hi
    have hAs := (Finset.mem_inter.mp hA).1
    have hfix := hfixed s hsface A hAs
    rw [hsz A hAs, hconj] at hfix
    have hfix' := hL.1 hfix
    change CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d (ω (f A))) = ω (f A) at hfix'
    rw [he, hmap, hJd i hi] at hfix'
    exact hfix'
  have hgK : g ∈ F2.parabolic cs (K : Set B) := by
    have h := (F9.Glue.fixer_fundamentalWeights cs hω (J : Set B) g).mp hJg
    simpa only [K, Finset.coe_compl, F9.parabolic, F2.parabolic] using h
  have hyK : y ∈ F2.parabolic cs (K : Set B) := by
    have hyfix : ∀ i ∈ J, CoxeterSystem.geometricRepresentation cs y (ω i) = ω i := by
      intro i hi
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hi
      apply hL.1
      rw [hyz, ← htz A (Finset.mem_inter.mp hA).2, hsz A (Finset.mem_inter.mp hA).1]
    have h := (F9.Glue.fixer_fundamentalWeights cs hω (J : Set B) y).mp hyfix
    simpa only [K, Finset.coe_compl, F9.parabolic, F2.parabolic] using h
  have haFix : G (ω (f a)) = ω (f a) := by
    apply hL.1
    rw [← hconj, ← hsz a has]
    exact hfixed s hsface a has
  have hbFix : G (CoxeterSystem.geometricRepresentation cs y (ω (f b))) =
      CoxeterSystem.geometricRepresentation cs y (ω (f b)) := by
    apply hL.1
    rw [← hconj, hyz, ← htz b hbt]
    exact hfixed t htface b hbt
  have habRay : CoxeterSystem.geometricRepresentation cs y (ω (f b)) ≠ ω (f a) := by
    intro he
    have he' := congrArg L he
    rw [hyz, ← htz b hbt, ← hsz a has] at he'
    have hba := hinj he'
    exact hab (atomPoint_inj (hsing s hsface a has).1 (hsing t htface b hbt).1 hba.symm)
  refine ⟨K, z, g, y, f a, f b, rfl, hgK, ?_, hGneg, hGdim, hta, htb', hyK,
    haFix, hbFix, habRay, ?_⟩
  · intro i hi
    exact hJd i (Finset.notMem_compl.mp hi)
  · intro c
    let P : AtomOf (CoxVertex cs) → Prop := fun A => ∃ v ∈ A.val, χ.colour v.1 = c
    have hPa : P a ↔ χ.colour (f a) = c := by
      simp only [P, (hsing s hsface a has).1, Finset.mem_singleton, exists_eq_left, f]
    have hPb : P b ↔ χ.colour (f b) = c := by
      simp only [P, (hsing t htface b hbt).1, Finset.mem_singleton, exists_eq_left, f]
    have count (A : AtomOf (CoxVertex cs)) (hA : A ∉ s ∩ t) :
        ((insert A (s ∩ t)).filter P).card = ((s ∩ t).filter P).card + if P A then 1 else 0 := by
      by_cases hP : P A
      · rw [Finset.filter_insert, if_pos hP, Finset.card_insert_of_notMem,
          if_pos hP]
        exact fun h => hA (Finset.mem_filter.mp h).1
      · rw [Finset.filter_insert, if_neg hP, if_neg hP, add_zero]
    change (s.filter P).card + (if χ.colour (f b) = c then 1 else 0) =
      (t.filter P).card + (if χ.colour (f a) = c then 1 else 0)
    have hcs := (congrArg (fun q : Finset (AtomOf (CoxVertex cs)) => (q.filter P).card) hsa).trans (count a har)
    have hct := (congrArg (fun q : Finset (AtomOf (CoxVertex cs)) => (q.filter P).card) htb).trans (count b hbr)
    rw [hcs, hct]
    simp only [hPa, hPb]
    omega

/-- two facets of
`Sg` through a ridge have equally many atoms of each colour. -/
theorem fixedFan_ridge_colour (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)]
    [LinearOrder (AtomOf (CoxVertex cs))] [Fintype (AtomOf (CoxVertex cs))] (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j)
    (hinj : Function.Injective (coxRay cs ω))
    (hrmk : ∀ (t : B) (z : W), coxRay cs ω ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      CoxeterSystem.geometricRepresentation cs z (ω t))
    (hmk : ∀ (t : B) (z : W), coxAct cs u d hd ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      ⟨d t, (QuotientGroup.mk (u * diagHom cs d hd z) : W ⧸ maxParabolic cs (d t))⟩)
    (hgd : ∀ (z : W) (x : B →₀ ℝ),
      CoxeterSystem.geometricRepresentation cs (diagHom cs d hd z) (Finsupp.mapDomain d x) =
        Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x))
    (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hatoms : ∀ s ∈ atoms (coxeterComplex cs) (coxAct cs u d hd), ∃ v, s = {v} ∧ coxAct cs u d hd v = v)
    (hneg : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d x) = -x → x = 0)
    (hsph : IsHomologySphere (orbitC (coxeterComplex cs) (coxAct cs u d hd))
      ((Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) : ℤ) - 1))
    (hT32 : ∀ (K : Finset B) (g : W), g ∈ F2.parabolic cs (K : Set B) → (∀ i, i ∉ K → d i = i) →
      (∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d x) = -x → x = 0) →
      Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) =
        Kᶜ.card + 1 →
      ∀ (ta tb : B), ta ∈ K → tb ∈ K → ∀ (y : W), y ∈ F2.parabolic cs (K : Set B) →
      CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d (ω ta)) = ω ta →
      CoxeterSystem.geometricRepresentation cs g
        (Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs y (ω tb))) =
        CoxeterSystem.geometricRepresentation cs y (ω tb) →
      CoxeterSystem.geometricRepresentation cs y (ω tb) ≠ ω ta →
      χ.colour ta = χ.colour tb)
    (s t : Finset (AtomOf (CoxVertex cs)))
    (hs : s ∈ facets (orbitC (coxeterComplex cs) (coxAct cs u d hd)))
    (ht : t ∈ facets (orbitC (coxeterComplex cs) (coxAct cs u d hd)))
    (hr : (s ∩ t).card + 1 = s.card) (c : Bool) :
    (s.filter (fun a => ∃ v ∈ a.val, χ.colour v.1 = c)).card =
      (t.filter (fun a => ∃ v ∈ a.val, χ.colour v.1 = c)).card := by
  obtain ⟨K, z, g, y, ta, tb, hg, hgK, hdK, hng, hdim, hta, htb, hy, ha, hb, hab, hc⟩ :=
    ridge_transport cs χ ω hω u d hd hinj hrmk hmk hgd hmap hatoms hneg hsph s t hs ht hr
  have he := hT32 K g hgK hdK hng hdim ta tb hta htb y hy ha hb hab
  have h := hc c
  rw [he] at h
  exact Nat.add_right_cancel h

/-- every facet of the fixed sphere `Sg` has the same number of atoms of colour `c`. -/
theorem fixedFan_balanced (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)]
    [LinearOrder (AtomOf (CoxVertex cs))] [Fintype (AtomOf (CoxVertex cs))] (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j)
    (hinj : Function.Injective (coxRay cs ω))
    (hrmk : ∀ (t : B) (z : W), coxRay cs ω ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      CoxeterSystem.geometricRepresentation cs z (ω t))
    (hmk : ∀ (t : B) (z : W), coxAct cs u d hd ⟨t, (QuotientGroup.mk z : W ⧸ maxParabolic cs t)⟩ =
      ⟨d t, (QuotientGroup.mk (u * diagHom cs d hd z) : W ⧸ maxParabolic cs (d t))⟩)
    (hgd : ∀ (z : W) (x : B →₀ ℝ),
      CoxeterSystem.geometricRepresentation cs (diagHom cs d hd z) (Finsupp.mapDomain d x) =
        Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs z x))
    (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hatoms : ∀ s ∈ atoms (coxeterComplex cs) (coxAct cs u d hd), ∃ v, s = {v} ∧ coxAct cs u d hd v = v)
    (hneg : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain d x) = -x → x = 0)
    (hsph : IsHomologySphere (orbitC (coxeterComplex cs) (coxAct cs u d hd))
      ((Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) : ℤ) - 1))
    (hT32 : ∀ (K : Finset B) (g : W), g ∈ F2.parabolic cs (K : Set B) → (∀ i, i ∉ K → d i = i) →
      (∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d x) = -x → x = 0) →
      Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) =
        Kᶜ.card + 1 →
      ∀ (ta tb : B), ta ∈ K → tb ∈ K → ∀ (y : W), y ∈ F2.parabolic cs (K : Set B) →
      CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d (ω ta)) = ω ta →
      CoxeterSystem.geometricRepresentation cs g
        (Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs y (ω tb))) =
        CoxeterSystem.geometricRepresentation cs y (ω tb) →
      CoxeterSystem.geometricRepresentation cs y (ω tb) ≠ ω ta →
      χ.colour ta = χ.colour tb)
    (c : Bool) :
    ∃ j : ℕ, ∀ s ∈ facets (orbitC (coxeterComplex cs) (coxAct cs u d hd)),
      (s.filter (fun a => ∃ v ∈ a.val, χ.colour v.1 = c)).card = j := by
  let f : Finset (AtomOf (CoxVertex cs)) → ℕ :=
    fun s => (s.filter (fun a => ∃ v ∈ a.val, χ.colour v.1 = c)).card
  have hconn := (F7.isHomologySphere_stronglyConnected _ _ hsph).2
  have heq := F7.eq_of_stronglyConnected _ hconn f (by
    intro s t hst
    exact fixedFan_ridge_colour cs χ ω hω u d hd hinj hrmk hmk hgd hmap hatoms hneg hsph hT32
      s t hst.1 hst.2.1 hst.2.2.1 c)
  classical
  by_cases h : (facets (orbitC (coxeterComplex cs) (coxAct cs u d hd))).Nonempty
  · obtain ⟨s, hs⟩ := h
    exact ⟨f s, fun t ht => heq t ht s hs⟩
  · exact ⟨0, fun s hs => False.elim (h ⟨s, hs⟩)⟩

end Core

end HXT33
