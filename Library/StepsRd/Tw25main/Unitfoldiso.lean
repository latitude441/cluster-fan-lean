/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs
public import Library.StepsRd.Tw25main.Unitfoldroot
public import Library.StepsRd.Tw25main.Unitfoldonto
public import Library.StepsRd.Tw25main.Unitfoldorb
public import Library.StepsRd.Tw25main.Unitfoldxv
public import Library.StepsRd.Tw25main.Unitfoldclus
public import Library.StepsRd.Tw25main.Unitfoldstab
public import Library.StepsRd.Tw25main.Unitfoldinvf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_isoAux

variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B}
    {orb : Q'.B → Finset Q.B} {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)}
    {ψ : Q'.G →* Q.G}

theorem diagram_form (hδ : IsColDiag Q δ) (i : Q.B) (y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot (δ i)) (dV δ y) =
      F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) y := by
  change F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot (δ i))
      (Finsupp.lmapDomain ℝ ℝ δ y) = _
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single j x =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    simp only [F16.simpleRoot, F16.Glue.geometricForm_single_single, hδ.1]

theorem pulled_form (hF : IsFold Q δ Q' orb Lm ψ) (b : Q'.B) (z : Q'.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (Lm (F16.simpleRoot b)) (Lm z) =
      F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b) z *
        F16.CoxeterMatrix.geometricForm Q.M (Lm (F16.simpleRoot b)) (Lm (F16.simpleRoot b)) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs (ψ (Q'.cs.simple b))
    (Lm (F16.simpleRoot b)) (Lm z)
  change F16.CoxeterMatrix.geometricForm Q.M (sig Q (ψ (Q'.cs.simple b)) (Lm (F16.simpleRoot b)))
    (sig Q (ψ (Q'.cs.simple b)) (Lm z)) = _ at h
  rw [← hF.equivar, ← hF.equivar] at h
  unfold sig at h
  rw [F16.Glue.geometricRepresentation_simple_simpleRoot,
    F16.Glue.geometricRepresentation_simple_apply] at h
  simp only [map_neg, map_sub, map_smul, LinearMap.neg_apply, smul_eq_mul] at h
  linarith

theorem flat_iff (hδ : IsColDiag Q δ) (hF : IsFold Q δ Q' orb Lm ψ)
    (J : Finset Q.B) (hJ : J.image δ = J) (z : Q'.B →₀ ℝ) :
    (∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) = 0) ↔
      ∀ b ∈ foldJ orb J, F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b) z = 0 := by
  have hFixed := (hF.lm_range (Lm z)).1 ⟨z, rfl⟩
  have hOrbit (b : Q'.B) (i : Q.B) (hi : i ∈ orb b) :
      (F16.CoxeterMatrix.geometricForm Q.M (Lm (F16.simpleRoot b)) (Lm z) = 0) ↔
        F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) = 0 := by
    have hc (j : Q.B) (hj : j ∈ orb b) :
        F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot j) (Lm z) =
          F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) := by
      rw [hF.orb_eq b i hi] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · rfl
      · simpa only [hFixed] using diagram_form hδ i (Lm z)
    have hn : (0 : ℝ) < (orb b).card := by
      exact_mod_cast (hF.orb_ne b).card_pos
    rw [hF.lm_simple, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum]
    simp only [LinearMap.sum_apply]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    simp [ne_of_gt hn, Real.sqrt_ne_zero'.2 hn]
  have hCompare (b : Q'.B) (i : Q.B) (hi : i ∈ orb b) :
      (F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (Lm z) = 0) ↔
        F16.CoxeterMatrix.geometricForm Q'.M (F16.simpleRoot b) z = 0 := by
    have hne : Lm (F16.simpleRoot b) ≠ 0 := by
      intro h
      exact F16.Glue.simpleRoot_ne_zero b (hF.lm_inj (h.trans Lm.map_zero.symm))
    have hp := F16.Glue.geometricForm_pos Q.cs (Lm (F16.simpleRoot b)) hne
    rw [← hOrbit b i hi, pulled_form hF]
    simp [ne_of_gt hp]
  constructor
  · intro h b hb
    obtain ⟨i, hi⟩ := hF.orb_ne b
    exact (hCompare b i hi).1 (h i ((Finset.mem_filter.1 hb).2 hi))
  · intro h i hi
    obtain ⟨b, hib⟩ := hF.orb_cover i
    have hb : b ∈ foldJ orb J := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hF.orb_eq b i hib]
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hi
      · rw [← hJ]
        exact Finset.mem_image_of_mem δ hi
    exact (hCompare b i hib).2 (h b hb)

theorem diagram_invol (hδ2 : δ * δ = 1) : Function.Involutive (dV δ) := by
  intro y
  unfold dV
  rw [← Finsupp.mapDomain_comp]
  have hh : (⇑δ ∘ ⇑δ) = id := by
    funext i
    change (δ * δ) i = i
    rw [hδ2]
    rfl
  rw [hh, Finsupp.mapDomain_id]

theorem diagram_xv (hδ : IsColDiag Q δ) (a : Q.B →₀ ℝ) :
    dV δ (xv Q.chi a) = xv Q.chi (dV δ a) :=
  (F47.diag_cpf Q.cs Q.chi δ hδ.1 hδ.2).1 a

theorem diagram_aPos (hδ : IsColDiag Q δ) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    dV δ a ∈ aPos Q.cs := by
  have h := (F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) δ hδ.1 hδ.2).1
  change dV δ a ∈ (F20.aPos Q.cs : Set (Q.B →₀ ℝ))
  rw [← h]
  exact ⟨a, ha, HXT488Aux.thetaV_eq_mapDomain δ a⟩

theorem projection_diagram (hδ2 : δ * δ = 1) (y : Q.B →₀ ℝ) :
    piD δ (dV δ y) = piD δ y := by
  rw [piD, piD, diagram_invol hδ2 y, add_comm]

theorem ray_diagram (hδ2 : δ * δ = 1) {a : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ}
    (hr : OnRay δ Lm a' a) : OnRay δ Lm a' (dV δ a) := by
  obtain ⟨t, ht, he⟩ := hr
  exact ⟨t, ht, by rwa [projection_diagram hδ2]⟩

theorem diagram_vtx (hδ : IsColDiag Q δ) (hF : IsFold Q δ Q' orb Lm ψ)
    (g : Q'.G) (a : Q.B →₀ ℝ) :
    dact δ (vtx Q (ψ g) a) = vtx Q (ψ g) (dV δ a) := by
  have hcomm := (hF.psi_range (ψ g)).1 ⟨g, rfl⟩
  change CPFVtx.mk (dV δ a) (dV δ (sig Q (ψ g) (xv Q.chi a))) = _
  rw [hcomm, diagram_xv hδ]
  rfl

theorem projection_vtx (hF : IsFold Q δ Q' orb Lm ψ) (g : Q'.G)
    (a : Q.B →₀ ℝ) (a' : Q'.B →₀ ℝ) (t : ℝ) (hr : Lm a' = t • piD δ a)
    (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) :
    Lm (vtx Q' g a').pt = t • piD δ (vtx Q (ψ g) a).pt := by
  have hcomm := (hF.psi_range (ψ g)).1 ⟨g, rfl⟩
  change Lm (sig Q' g (xv Q'.chi a')) = t • piD δ (sig Q (ψ g) (xv Q.chi a))
  rw [hF.equivar, fold_xv Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a a' t hr, map_smul]
  congr 1
  simp only [piD, map_smul, map_add, hcomm]

def InFlat (Q : CoxFactor) (J : Finset Q.B) (y : Q.B →₀ ℝ) : Prop :=
  ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) y = 0

theorem diagram_flat (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1)
    {J : Finset Q.B} (hJ : J.image δ = J) {y : Q.B →₀ ℝ} (hy : InFlat Q J y) :
    InFlat Q J (dV δ y) := by
  intro i hi
  have hi' : δ i ∈ J := by
    rw [← hJ]
    exact Finset.mem_image_of_mem δ hi
  have hii : δ (δ i) = i := by
    change (δ * δ) i = i
    rw [hδ2]
    rfl
  rw [← hy (δ i) hi', ← diagram_form hδ (δ i), hii]

theorem folded_point_flat (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (hF : IsFold Q δ Q' orb Lm ψ)
    {J : Finset Q.B} (hJ : J.image δ = J) (g : Q'.G)
    {a : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hr : OnRay δ Lm a' a) :
    InFlat Q J (vtx Q (ψ g) a).pt ↔ InFlat Q' (foldJ orb J) (vtx Q' g a').pt := by
  obtain ⟨t, ht, he⟩ := hr
  change _ ↔ ∀ i ∈ foldJ orb J, _
  rw [← flat_iff hδ hF J hJ, projection_vtx hF g a a' t he hδ hδ2 hδ1]
  simp only [map_smul, smul_eq_mul, mul_eq_zero, ne_of_gt ht, false_or]
  constructor
  · intro h i hi
    rw [piD, map_smul, smul_eq_mul, map_add, h i hi, diagram_flat hδ hδ2 hJ h i hi, add_zero, mul_zero]
  · intro h i hi
    have hsum := h i hi
    change F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i)
      (piD δ (sig Q (ψ g) (xv Q.chi a))) = 0 at hsum
    have hcomm := (hF.psi_range (ψ g)).1 ⟨g, rfl⟩ (xv Q.chi a)
    rw [piD, map_smul, smul_eq_mul, mul_eq_zero] at hsum
    have hz := hsum.resolve_left (by norm_num)
    rw [hcomm, diagram_xv hδ, ← map_add] at hz
    let β := sig Q (ψ g)⁻¹ (F16.simpleRoot i)
    have hβ : β ∈ roots Q.cs :=
      F16.Glue.geometricRepresentation_mem_roots Q.cs (ψ g)⁻¹
        (F16.Glue.simpleRoot_mem_roots Q.cs i)
    have hpres (y : Q.B →₀ ℝ) :
        F16.CoxeterMatrix.geometricForm Q.M β y =
          F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) (sig Q (ψ g) y) := by
      have heq := F16.Glue.geometricForm_geometricRepresentation Q.cs (ψ g)
        β y
      unfold β sig at *
      rw [F16.Glue.geometricRepresentation_apply_inv_apply] at heq
      exact heq.symm
    have htw := (HXT488.twSC Q δ hδ hδ2 hδ1 a ha β hβ (by rwa [hpres])).1
    exact (hpres _).symm ▸ htw

theorem ke_complex (Q : CoxFactor) (J : Finset Q.B) : IsComplex (KE Q J) := by
  have hc := F16.cpf_isComplex Q.cs Q.chi
  refine ⟨Finset.mem_filter.2 ⟨hc.1, by simp⟩, ?_⟩
  intro s hs t ht
  obtain ⟨hsC, hsE⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨hc.2 s hsC t ht, fun v hv => hsE v (ht hv)⟩

theorem gamma_roots {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi) : T ⊆ aPos Q.cs := by
  classical
  letI : DecidableEq Q.B := fun a b => Classical.propDecidable (a = b)
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1

theorem gamma_subset {T S : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi) (hS : S ⊆ T) :
    S ∈ gammaC Q.chi := by
  classical
  letI : DecidableEq Q.B := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hR, hC⟩ := Finset.mem_filter.1 hT
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS.trans (Finset.mem_powerset.1 hR)),
    fun a ha b hb hab => hC a (hS ha) b (hS hb) hab⟩

theorem ke_face {J : Finset Q.B} {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (g : Q.G) (hflat : ∀ a ∈ T, InFlat Q J (vtx Q g a).pt) :
    T.image (vtx Q g) ∈ KE Q J := by
  refine Finset.mem_filter.2 ⟨(HXT487Aux.mem_cpf_iff Q.cs Q.chi _).2 ⟨T, hT, g, rfl⟩, ?_⟩
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  exact hflat a ha

theorem image_invariant (hδ : IsColDiag Q δ) (hF : IsFold Q δ Q' orb Lm ψ)
    {T : Finset (Q.B →₀ ℝ)} (hTδ : T.image (dV δ) = T) (g : Q'.G) :
    (T.image (vtx Q (ψ g))).image (dact δ) = T.image (vtx Q (ψ g)) := by
  calc
    _ = (T.image (dV δ)).image (vtx Q (ψ g)) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr (fun a _ => diagram_vtx hδ hF g a)
    _ = _ := by rw [hTδ]

theorem root_image_invariant {T : Finset (Q.B →₀ ℝ)} {w : Q.G}
    (hinv : (T.image (vtx Q w)).image (dact δ) = T.image (vtx Q w)) :
    T.image (dV δ) = T := by
  have h := congrArg (Finset.image CPFVtx.root) hinv
  rw [Finset.image_image, Finset.image_image, Finset.image_image] at h
  change T.image (dV δ) = T.image id at h
  simpa only [Finset.image_id] using h

section OrbitPairs

variable {V : Type*} [LinearOrder V] {X : Finset (Finset V)} {D : V → V}

theorem atom_pair (hX : IsComplex X) (hD : Function.Involutive D)
    {A : Finset V} (hA : A ∈ atoms X D) {v : V} (hv : v ∈ A) :
    A = {v, D v} := by
  obtain ⟨hAX, -, hAD, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hA
  have hsub : ({v, D v} : Finset V) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact F16.OrbitApi.mem_of_image_eq hAD hv
  have hinv : ({v, D v} : Finset V).image D = {v, D v} := by
    ext x
    simp [hD v, or_comm]
  exact (hmin _ (hX.2 _ hAX _ hsub) hsub ⟨v, Finset.mem_insert_self _ _⟩ hinv).symm

theorem face_atoms {s : Finset (AtomOf V)} (hs : s ∈ orbitC X D) {A : AtomOf V} (hA : A ∈ s) :
    A.val ∈ atoms X D := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hs).1 hA)
  exact hB

omit [LinearOrder V] in
theorem atom_val_injective : Function.Injective (@AtomOf.val V) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact congrArg AtomOf.mk h

end OrbitPairs

theorem dact_invol (hδ2 : δ * δ = 1) : Function.Involutive (dact δ) := by
  rintro ⟨a, y⟩
  change CPFVtx.mk (dV δ (dV δ a)) (dV δ (dV δ y)) = CPFVtx.mk a y
  rw [diagram_invol hδ2 a, diagram_invol hδ2 y]

theorem dact_one (v : CPFVtx Q.B) : dact (1 : Equiv.Perm Q.B) v = v := by
  obtain ⟨a, y⟩ := v
  simp [dact, Equiv.Perm.coe_one, Finsupp.mapDomain_id]

def Rel (Q : CoxFactor) (δ : Equiv.Perm Q.B) (Q' : CoxFactor)
    (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (A : AtomOf (CPFVtx Q.B)) (A' : AtomOf (CPFVtx Q'.B)) : Prop :=
  ∃ (a : Q.B →₀ ℝ) (a' : Q'.B →₀ ℝ) (g : Q'.G),
    a ∈ aPos Q.cs ∧ a' ∈ aPos Q'.cs ∧ OnRay δ Lm a' a ∧
    A.val = {vtx Q (ψ g) a, vtx Q (ψ g) (dV δ a)} ∧ A'.val = {vtx Q' g a'}

theorem align_pair {a b : Q.B →₀ ℝ} {k : Q'.G} (hδ2 : δ * δ = 1)
    (hb : b = a ∨ b = dV δ a) :
    ({vtx Q (ψ k) b, vtx Q (ψ k) (dV δ b)} : Finset _) =
      {vtx Q (ψ k) a, vtx Q (ψ k) (dV δ a)} := by
  rcases hb with rfl | rfl
  · rfl
  · rw [diagram_invol hδ2 a]
    ext v
    simp [or_comm]

theorem aligned_ray (hδ2 : δ * δ = 1) {a b : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ}
    (hb : b = a ∨ b = dV δ a) (h : OnRay δ Lm a' b) : OnRay δ Lm a' a := by
  rcases hb with rfl | rfl
  · exact h
  · simpa only [diagram_invol hδ2 a] using ray_diagram hδ2 h

theorem projected_eq_iff (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (hF : IsFold Q δ Q' orb Lm ψ) (g k : Q'.G) {a : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ}
    (hr : OnRay δ Lm a' a) :
    (vtx Q' g a').pt = (vtx Q' k a').pt ↔
      piD δ (vtx Q (ψ g) a).pt = piD δ (vtx Q (ψ k) a).pt := by
  obtain ⟨t, ht, he⟩ := hr
  constructor
  · intro h
    have hh := congrArg Lm h
    rw [projection_vtx hF g a a' t he hδ hδ2 hδ1, projection_vtx hF k a a' t he hδ hδ2 hδ1] at hh
    have hh' := congrArg (fun y : Q.B →₀ ℝ => t⁻¹ • y) hh
    simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] using hh'
  · intro h
    apply hF.lm_inj
    rw [projection_vtx hF g a a' t he hδ hδ2 hδ1, projection_vtx hF k a a' t he hδ hδ2 hδ1, h]

theorem rel_right_unique (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (hF : IsFold Q δ Q' orb Lm ψ) {A : AtomOf (CPFVtx Q.B)} {B C : AtomOf (CPFVtx Q'.B)}
    (hB : Rel Q δ Q' Lm ψ A B) (hC : Rel Q δ Q' Lm ψ A C) : B = C := by
  obtain ⟨a, a', g, ha, ha', hr, hA, hB⟩ := hB
  obtain ⟨b, b', k, hb, hb', hs, hA', hC⟩ := hC
  have hm : vtx Q (ψ k) b ∈ A.val := by rw [hA']; exact Finset.mem_insert_self _ _
  rw [hA, Finset.mem_insert, Finset.mem_singleton] at hm
  have hab : b = a ∨ b = dV δ a := hm.imp (congrArg CPFVtx.root) (congrArg CPFVtx.root)
  have hs' := aligned_ray hδ2 hab hs
  obtain ⟨r, _, hu⟩ := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a ha
  have he : b' = a' := (hu b' ⟨hb', hs'⟩).trans (hu a' ⟨ha', hr⟩).symm
  subst b'
  rw [align_pair hδ2 hab] at hA'
  have hm' : vtx Q (ψ k) a ∈ A.val := by rw [hA']; exact Finset.mem_insert_self _ _
  rw [hA, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hv : vtx Q (ψ k) a = vtx Q (ψ g) a := by
    rcases hm' with h | h
    · exact h
    · have hroot : a = dV δ a := congrArg CPFVtx.root h
      rwa [← hroot] at h
  have hpt := (projected_eq_iff hδ hδ2 hδ1 hF k g hr).2
    (congrArg (fun v : CPFVtx Q.B => piD δ v.pt) hv)
  have hv' : vtx Q' g a' = vtx Q' k a' := by
    change CPFVtx.mk a' _ = CPFVtx.mk a' _
    exact congrArg (CPFVtx.mk a') hpt.symm
  apply atom_val_injective
  rw [hB, hC, hv']

theorem rel_left_unique (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (hF : IsFold Q δ Q' orb Lm ψ) {J : Finset Q.B}
    {A B : AtomOf (CPFVtx Q.B)} {C : AtomOf (CPFVtx Q'.B)}
    (hAX : A.val ∈ KE Q J)
    (hA : Rel Q δ Q' Lm ψ A C) (hB : Rel Q δ Q' Lm ψ B C) : A = B := by
  obtain ⟨a, a', g, ha, ha', hr, hAv, hC⟩ := hA
  obtain ⟨b, b', k, hb, hb', hs, hBv, hC'⟩ := hB
  have hv : vtx Q' g a' = vtx Q' k b' := Finset.singleton_inj.1 (hC.symm.trans hC')
  have hroot : a' = b' := congrArg CPFVtx.root hv
  subst b'
  have hab := fold_orb Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a b ha hb a' hr hs
  have hBv' := hBv.trans (align_pair hδ2 hab)
  let T : Finset (Q.B →₀ ℝ) := {a, dV δ a}
  have hTδ : T.image (dV δ) = T := by
    ext x
    simp [T, diagram_invol hδ2 a, or_comm]
  have hT : T ∈ gammaC Q.chi := by
    obtain ⟨S, hS, w, hw⟩ :=
      (HXT487Aux.mem_cpf_iff Q.cs Q.chi A.val).1 (Finset.mem_filter.1 hAX).1
    apply gamma_subset hS
    intro x hx
    have hm : vtx Q (ψ g) x ∈ A.val := by
      rw [hAv]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      exact hx.imp (congrArg _) (congrArg _)
    rw [← hw] at hm
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hm
    have he' : y = x := congrArg CPFVtx.root he
    exact he' ▸ hy
  have hProj (x : Q.B →₀ ℝ) (hx : x ∈ T) :
      piD δ (vtx Q (ψ g) x).pt = piD δ (vtx Q (ψ k) x).pt := by
    have hRay : OnRay δ Lm a' x := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr
      · exact ray_diagram hδ2 hr
    exact (projected_eq_iff hδ hδ2 hδ1 hF g k hRay).1 (congrArg CPFVtx.pt hv)
  have cancel_apply (x : Q.B →₀ ℝ) :
      sig Q ((ψ g)⁻¹ * ψ k) x = sig Q (ψ g)⁻¹ (sig Q (ψ k) x) :=
    F16.Glue.geometricRepresentation_mul_apply Q.cs _ _ x
  have comm_apply (j : Q'.G) (y : Q.B →₀ ℝ) :
      piD δ (sig Q (ψ j) y) = sig Q (ψ j) (piD δ y) := by
    have hc := (hF.psi_range (ψ j)).1 ⟨j, rfl⟩
    simp only [piD, map_smul, map_add, hc]
  have hf : ∀ x ∈ T, sig Q ((ψ g)⁻¹ * ψ k) (piD δ (xv Q.chi x)) =
      piD δ (xv Q.chi x) := by
    intro x hx
    have h := hProj x hx
    change piD δ (sig Q (ψ g) (xv Q.chi x)) = piD δ (sig Q (ψ k) (xv Q.chi x)) at h
    rw [comm_apply, comm_apply] at h
    rw [cancel_apply, ← h]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs _ _
  have hfix := (fold_stab Q δ hδ hδ2 hδ1 T hT hTδ ((ψ g)⁻¹ * ψ k)).1 hf
  have hvtx (x : Q.B →₀ ℝ) (hx : x ∈ T) : vtx Q (ψ g) x = vtx Q (ψ k) x := by
    have h := hfix x hx
    rw [cancel_apply] at h
    have hh := congrArg (sig Q (ψ g)) h
    change _ = sig Q (ψ g) (xv Q.chi x) at hh
    rw [show sig Q (ψ g) (sig Q (ψ g)⁻¹ (sig Q (ψ k) (xv Q.chi x))) = _ from
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs _ _] at hh
    exact congrArg (CPFVtx.mk x) hh.symm
  apply atom_val_injective
  rw [hAv, hBv', hvtx a (Finset.mem_insert_self _ _),
    hvtx (dV δ a) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]

section FaceRelations

variable {V W : Type} [LinearOrder V] [LinearOrder W]

def FaceMatch (R : V → W → Prop) (s : Finset V) (t : Finset W) : Prop :=
  (∀ x ∈ s, ∃ y ∈ t, R x y) ∧ (∀ y ∈ t, ∃ x ∈ s, R x y)

theorem face_subset_verts {X : Finset (Finset V)} (hX : IsComplex X) {s : Finset V} (hs : s ∈ X) :
    s ⊆ verts X := by
  intro x hx
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hx⟩, ?_⟩
  exact hX.2 s hs _ (Finset.singleton_subset_iff.2 hx)

theorem simplex_of_vertex {X : Finset (Finset V)} {x : V} (hx : x ∈ verts X) :
    ({x} : Finset V) ∈ X :=
  (Finset.mem_filter.1 hx).2

theorem iso_of_face_match {X : Finset (Finset V)} {Y : Finset (Finset W)}
    (hX : IsComplex X) (hY : IsComplex Y) (R : V → W → Prop)
    (hL : ∀ x ∈ verts X, ∀ x' ∈ verts X, ∀ y, R x y → R x' y → x = x')
    (hR : ∀ x, ∀ y y', R x y → R x y' → y = y')
    (hXY : ∀ s ∈ X, ∃ t ∈ Y, FaceMatch R s t)
    (hYX : ∀ t ∈ Y, ∃ s ∈ X, FaceMatch R s t) : SimpIso X Y := by
  classical
  have hex (x : verts X) : ∃ y : verts Y, R x.val y.val := by
    obtain ⟨t, ht, hm⟩ := hXY {x.val} (simplex_of_vertex x.property)
    obtain ⟨y, hy, hr⟩ := hm.1 x.val (Finset.mem_singleton_self _)
    exact ⟨⟨y, face_subset_verts hY ht hy⟩, hr⟩
  let f (x : verts X) : verts Y := (hex x).choose
  have hf (x : verts X) : R x.val (f x).val := (hex x).choose_spec
  let e : verts X ≃ verts Y := Equiv.ofBijective f ⟨by
    intro x x' he
    exact Subtype.ext (hL x.val x.property x'.val x'.property (f x').val (by rw [← he]; exact hf x)
      (hf x')), by
    intro y
    obtain ⟨s, hs, hm⟩ := hYX {y.val} (simplex_of_vertex y.property)
    obtain ⟨x, hx, hr⟩ := hm.2 y.val (Finset.mem_singleton_self _)
    let u : verts X := ⟨x, face_subset_verts hX hs hx⟩
    exact ⟨u, Subtype.ext (hR x (f u).val y.val (hf u) hr)⟩⟩
  refine ⟨e, fun _ hs => face_subset_verts hX hs, fun _ ht => face_subset_verts hY ht, ?_⟩
  intro s
  let s₀ : Finset V := s.map (Function.Embedding.subtype (· ∈ verts X))
  let t₀ : Finset W := (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y))
  change s₀ ∈ X ↔ t₀ ∈ Y
  have hS (x : V) : x ∈ s₀ ↔ ∃ u ∈ s, u.val = x := Finset.mem_map
  have hT (y : W) : y ∈ t₀ ↔ ∃ u ∈ s, (f u).val = y := by
    rw [show t₀ = s.map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ verts Y))) from
      (Finset.map_map _ _ _)]
    exact Finset.mem_map
  constructor
  · intro hs
    obtain ⟨t, ht, hm⟩ := hXY s₀ hs
    suffices heq : t₀ = t by rwa [heq]
    ext y
    constructor
    · intro hy
      obtain ⟨u, hu, rfl⟩ := (hT y).1 hy
      obtain ⟨z, hz, hr⟩ := hm.1 u.val ((hS u.val).2 ⟨u, hu, rfl⟩)
      exact (hR u.val z (f u).val hr (hf u)) ▸ hz
    · intro hy
      obtain ⟨x, hx, hr⟩ := hm.2 y hy
      obtain ⟨u, hu, rfl⟩ := (hS x).1 hx
      exact (hT y).2 ⟨u, hu, hR u.val (f u).val y (hf u) hr⟩
  · intro ht
    obtain ⟨b, hb, hm⟩ := hYX t₀ ht
    suffices heq : s₀ = b by rwa [heq]
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := (hS x).1 hx
      obtain ⟨z, hz, hr⟩ := hm.2 (f u).val ((hT _).2 ⟨u, hu, rfl⟩)
      exact (hL z (face_subset_verts hX hb hz) u.val u.property (f u).val hr (hf u)) ▸ hz
    · intro hx
      obtain ⟨y, hy, hr⟩ := hm.1 x hx
      obtain ⟨u, hu, rfl⟩ := (hT y).1 hy
      exact (hS x).2 ⟨u, hu, hL u.val u.property x (face_subset_verts hX hb hx) _ (hf u) hr⟩

end FaceRelations

theorem faces_match (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (hF : IsFold Q δ Q' orb Lm ψ) {J : Finset Q.B}
    {T : Finset (Q.B →₀ ℝ)} {U : Finset (Q'.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (hU : ∀ b, b ∈ U ↔ b ∈ aPos Q'.cs ∧ ∃ a ∈ T, OnRay δ Lm b a)
    (g : Q'.G) {s : Finset (AtomOf (CPFVtx Q.B))} {t : Finset (AtomOf (CPFVtx Q'.B))}
    (hs : s ∈ orbitC (KE Q J) (dact δ)) (ht : t ∈ KEo Q' (foldJ orb J))
    (hun : s.biUnion AtomOf.val = T.image (vtx Q (ψ g)))
    (hun' : t.biUnion AtomOf.val = U.image (vtx Q' g)) :
    FaceMatch (Rel Q δ Q' Lm ψ) s t := by
  have hsource (A : AtomOf (CPFVtx Q.B)) (hA : A ∈ s) (a : Q.B →₀ ℝ)
      (ha : vtx Q (ψ g) a ∈ A.val) :
      A.val = {vtx Q (ψ g) a, vtx Q (ψ g) (dV δ a)} := by
    rw [atom_pair (ke_complex Q J) (dact_invol hδ2) (face_atoms hs hA) ha, diagram_vtx hδ hF]
  have htarget (A : AtomOf (CPFVtx Q'.B)) (hA : A ∈ t) (b : Q'.B →₀ ℝ)
      (hb : vtx Q' g b ∈ A.val) : A.val = {vtx Q' g b} := by
    rw [atom_pair (ke_complex Q' (foldJ orb J)) (fun v => by rw [dact_one, dact_one])
      (face_atoms ht hA) hb, dact_one]
    ext v
    simp
  constructor
  · intro A hA
    obtain ⟨v, hv⟩ := (F16.OrbitApi.mem_atoms_iff.1 (face_atoms hs hA)).2.1
    have hv' : v ∈ T.image (vtx Q (ψ g)) := hun ▸ Finset.mem_biUnion.2 ⟨A, hA, hv⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨b, hb, _⟩ := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a (gamma_roots hT ha)
    have hbu : b ∈ U := (hU b).2 ⟨hb.1, a, ha, hb.2⟩
    have hmem : vtx Q' g b ∈ t.biUnion AtomOf.val := by
      rw [hun']
      exact Finset.mem_image_of_mem _ hbu
    obtain ⟨B, hB, hv⟩ := Finset.mem_biUnion.1 hmem
    exact ⟨B, hB, a, b, g, gamma_roots hT ha, hb.1, hb.2, hsource A hA a (by assumption),
      htarget B hB b hv⟩
  · intro B hB
    obtain ⟨v, hv⟩ := (F16.OrbitApi.mem_atoms_iff.1 (face_atoms ht hB)).2.1
    have hv' : v ∈ U.image (vtx Q' g) := hun' ▸ Finset.mem_biUnion.2 ⟨B, hB, hv⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨hb', a, ha, hr⟩ := (hU b).1 hb
    have hmem : vtx Q (ψ g) a ∈ s.biUnion AtomOf.val := by
      rw [hun]
      exact Finset.mem_image_of_mem _ ha
    obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.1 hmem
    exact ⟨A, hA, a, b, g, gamma_roots hT ha, hb', hr, hsource A hA a hv,
      htarget B hB b (by assumption)⟩

theorem forward_faces (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (hF : IsFold Q δ Q' orb Lm ψ) {J : Finset Q.B} (hJ : J.image δ = J)
    (s : Finset (AtomOf (CPFVtx Q.B))) (hs : s ∈ orbitC (KE Q J) (dact δ)) :
    ∃ t ∈ KEo Q' (foldJ orb J), FaceMatch (Rel Q δ Q' Lm ψ) s t := by
  classical
  have hx := (F16.OrbitApi.orbitC_faces (KE Q J) (dact δ) (ke_complex Q J)).1
  have hm : s.biUnion AtomOf.val ∈ (KE Q J).filter (fun S => S.image (dact δ) = S) := by
    rw [← hx]
    exact Finset.mem_image_of_mem _ hs
  obtain ⟨hKE, hinv⟩ := Finset.mem_filter.1 hm
  obtain ⟨hcpf, hflat⟩ := Finset.mem_filter.1 hKE
  obtain ⟨T, hT, w, hun⟩ := (HXT487Aux.mem_cpf_iff Q.cs Q.chi _).1 hcpf
  change T.image (vtx Q w) = s.biUnion AtomOf.val at hun
  rw [← hun] at hinv
  have hTd := root_image_invariant hinv
  obtain ⟨g, hg⟩ := fold_invf Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF T hT hTd w hinv
  have hUnion := hun.symm.trans hg
  let U := (aPos Q'.cs).filter fun b => ∃ a ∈ T, OnRay δ Lm b a
  have hU (b : Q'.B →₀ ℝ) : b ∈ U ↔ b ∈ aPos Q'.cs ∧ ∃ a ∈ T, OnRay δ Lm b a := Finset.mem_filter
  have hUΓ := (fold_clus Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF T (gamma_roots hT) hTd U hU).1 hT
  have hKU : U.image (vtx Q' g) ∈ KE Q' (foldJ orb J) := by
    apply ke_face hUΓ
    intro b hb
    obtain ⟨-, a, ha, hr⟩ := (hU b).1 hb
    apply (folded_point_flat hδ hδ2 hδ1 hF hJ g (gamma_roots hT ha) hr).1
    apply hflat
    rw [hUnion]
    exact Finset.mem_image_of_mem _ ha
  have hI : (U.image (vtx Q' g)).image (dact (1 : Equiv.Perm Q'.B)) = U.image (vtx Q' g) := by
    rw [show dact (1 : Equiv.Perm Q'.B) = id from funext dact_one, Finset.image_id]
  have hY := (F16.OrbitApi.orbitC_faces (KE Q' (foldJ orb J)) (dact 1)
    (ke_complex Q' (foldJ orb J))).1
  have hmem : U.image (vtx Q' g) ∈
      (KEo Q' (foldJ orb J)).image (fun t => t.biUnion AtomOf.val) := by
    change _ ∈ (orbitC (KE Q' (foldJ orb J)) (dact 1)).image _
    rw [hY]
    exact Finset.mem_filter.2 ⟨hKU, hI⟩
  obtain ⟨t, ht, hun'⟩ := Finset.mem_image.1 hmem
  exact ⟨t, ht, faces_match hδ hδ2 hδ1 hF hT hU g hs ht hUnion hun'⟩

theorem reverse_faces (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (hF : IsFold Q δ Q' orb Lm ψ) {J : Finset Q.B} (hJ : J.image δ = J)
    (t : Finset (AtomOf (CPFVtx Q'.B))) (ht : t ∈ KEo Q' (foldJ orb J)) :
    ∃ s ∈ orbitC (KE Q J) (dact δ), FaceMatch (Rel Q δ Q' Lm ψ) s t := by
  classical
  have hKE := (F16.OrbitApi.mem_orbitC_iff.1 ht).2
  obtain ⟨hcpf, hflat⟩ := Finset.mem_filter.1 hKE
  obtain ⟨U, hU, g, hun'⟩ := (HXT487Aux.mem_cpf_iff Q'.cs Q'.chi _).1 hcpf
  change U.image (vtx Q' g) = t.biUnion AtomOf.val at hun'
  let T := (aPos Q.cs).filter fun a => ∃ b ∈ U, OnRay δ Lm b a
  have hroot : T ⊆ aPos Q.cs := Finset.filter_subset _ _
  have hTd : T.image (dV δ) = T := by
    have hm : ∀ a ∈ T, dV δ a ∈ T := by
      intro a ha
      obtain ⟨ha, b, hb, hr⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨diagram_aPos hδ ha, b, hb, ray_diagram hδ2 hr⟩
    apply Finset.Subset.antisymm (Finset.image_subset_iff.2 hm)
    intro a ha
    exact Finset.mem_image.2 ⟨dV δ a, hm a ha, diagram_invol hδ2 a⟩
  have hCorr (b : Q'.B →₀ ℝ) : b ∈ U ↔ b ∈ aPos Q'.cs ∧ ∃ a ∈ T, OnRay δ Lm b a := by
    constructor
    · intro hb
      have hb' := gamma_roots hU hb
      obtain ⟨a, ha, hr⟩ := fold_onto Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF b hb'
      exact ⟨hb', a, Finset.mem_filter.2 ⟨ha, b, hb, hr⟩, hr⟩
    · rintro ⟨hb, a, ha, hr⟩
      obtain ⟨ha, b', hb', hr'⟩ := Finset.mem_filter.1 ha
      obtain ⟨r, _, hu⟩ := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a ha
      have he := (hu b' ⟨gamma_roots hU hb', hr'⟩).trans (hu b ⟨hb, hr⟩).symm
      exact he ▸ hb'
  have hT := (fold_clus Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF T hroot hTd U hCorr).2 hU
  have hKT : T.image (vtx Q (ψ g)) ∈ KE Q J := by
    apply ke_face hT
    intro a ha
    obtain ⟨ha, b, hb, hr⟩ := Finset.mem_filter.1 ha
    apply (folded_point_flat hδ hδ2 hδ1 hF hJ g ha hr).2
    apply hflat
    rw [← hun']
    exact Finset.mem_image_of_mem _ hb
  have hX := (F16.OrbitApi.orbitC_faces (KE Q J) (dact δ) (ke_complex Q J)).1
  have hmem : T.image (vtx Q (ψ g)) ∈
      (orbitC (KE Q J) (dact δ)).image (fun s => s.biUnion AtomOf.val) := by
    rw [hX]
    exact Finset.mem_filter.2 ⟨hKT, image_invariant hδ hF hTd g⟩
  obtain ⟨s, hs, hun⟩ := Finset.mem_image.1 hmem
  exact ⟨s, hs, faces_match hδ hδ2 hδ1 hF hT hCorr g hs ht hun hun'.symm⟩

end fold_isoAux

/-- for `δ(J) = J`,
`O_δ(K(E)) ≅ K_{Q'}(E')`, `E = Fix(Q_J)`, `E' = Fix(Q'_{J'})`, `J'` = the orbits inside `J`. -/
theorem fold_iso (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (J : Finset Q.B) (hJ : J.image δ = J) :
    SimpIso (orbitC (KE Q J) (dact δ)) (KEo Q' (foldJ orb J)) := by
  classical
  apply fold_isoAux.iso_of_face_match
    (F16.OrbitApi.orbitC_isComplex _ _ (fold_isoAux.ke_complex Q J))
    (F16.OrbitApi.orbitC_isComplex _ _ (fold_isoAux.ke_complex Q' (foldJ orb J)))
    (fold_isoAux.Rel Q δ Q' Lm ψ)
  · intro A hA B _ C hAC hBC
    have hAf := fold_isoAux.simplex_of_vertex hA
    have ha := fold_isoAux.face_atoms hAf (Finset.mem_singleton_self A)
    exact fold_isoAux.rel_left_unique hδ hδ2 hδ1 hF (F16.OrbitApi.mem_atoms_iff.1 ha).1 hAC hBC
  · intro A B C
    exact fold_isoAux.rel_right_unique hδ hδ2 hδ1 hF
  · exact fold_isoAux.forward_faces hδ hδ2 hδ1 hF hJ
  · exact fold_isoAux.reverse_faces hδ hδ2 hδ1 hF hJ

end HXTW25
