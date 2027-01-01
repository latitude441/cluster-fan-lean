/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Steps.P5p91
public import Library.Base051.IsoApiAux11

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4P47

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `W = I_2(k)` with `k ≥ 3` odd: rank 2 and off-diagonal Coxeter matrix entry `k`. -/
def IsOddDihedral (Q : CoxFactor) (k : ℕ) : Prop :=
  Fintype.card Q.B = 2 ∧ 3 ≤ k ∧ Odd k ∧ ∀ i j : Q.B, i ≠ j → Q.M i j = k

open Classical in
/-- **Proposition 4.7 of the fourth paper (odd dihedral groups)**, whole. -/
def UNIT_P4P47 : Prop :=
  ∀ (Q : CoxFactor) (k : ℕ), IsOddDihedral Q k → ∀ F : Refl,
    SG3N.NF Q F 1 = (k : ℚ) - 1 ∧
    (∀ w : Q.G, Q.cs.IsReflection w → SG3N.NF Q F w = 2) ∧
    (∀ w : Q.G, w ≠ 1 → Even (Q.cs.length w) → SG3N.NF Q F w = 1) ∧
    (∀ (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q)), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
      ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
          if w = 1 then (k : ℚ) - 1 else if Q.cs.IsReflection w then 2 else -1) ∧
    ∀ w : Q.G, 0 < SG3N.NF Q F w

end P4P47

namespace HXP4P47Aux

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem otherColour (Q : CoxFactor) {k : ℕ} (h : P4P47.IsOddDihedral Q k) (F : Refl) :
    LTJ.nJ' Q F = 1 := by
  classical
  have hinj : Function.Injective Q.chi.colour := by
    intro i j hc
    by_contra hij
    have h₂ := F16.Glue.coxeterMatrix_eq_two_of_colour_eq Q.chi hij hc
    rw [h.2.2.2 i j hij] at h₂
    have := h.2.1
    omega
  have hbij : Function.Bijective Q.chi.colour :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simpa using h.1⟩
  have hb (b : Bool) : (univ.filter fun i => Q.chi.colour i = b).card = 1 := by
    obtain ⟨i, rfl⟩ := hbij.2 b
    rw [show (univ.filter fun j => Q.chi.colour j = Q.chi.colour i) = {i} by
      ext j; simp [hinj.eq_iff]]
    simp
  cases F <;> simp [LTJ.nJ', LTJ.InJ, hb]

private theorem eulerOfPoints {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (he : ∅ ∈ X) (hd : ∀ s ∈ X, s.card ≤ 1) :
    LCTRE.rchi X = ((verts X).card : ℤ) - 1 := by
  classical
  let f : V → Finset V := fun v => {v}
  have hf : Function.Injective f := Finset.singleton_injective
  have hn : ∅ ∉ (verts X).image f := by simp [f]
  have hx : X = insert ∅ ((verts X).image f) := by
    ext s
    constructor
    · intro hs
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · exact mem_insert_self _ _
      · have h₁ : s.card = 1 := Nat.le_antisymm (hd s hs) hs'.card_pos
        obtain ⟨a, ha⟩ := card_eq_one.mp h₁
        subst s
        exact mem_insert_of_mem (mem_image_of_mem f ((JoinApi.mem_verts_iff X a).2 hs))
    · intro hs
      rcases mem_insert.mp hs with rfl | hs
      · exact he
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
        exact (JoinApi.mem_verts_iff X a).1 ha
  unfold LCTRE.rchi
  conv_lhs => rw [hx, sum_insert hn, sum_image (fun a _ b _ hab => hf hab)]
  simp [f]
  ring

private theorem magnitude (Q : CoxFactor) (F : Refl) (w : Q.G) :
    SG3N.NF Q F w = |((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ)| := by
  have hs := HXLTJAux.sg_sq (SG3N.rJ Q F w - 1)
  have hu : |LTJ.sg (SG3N.rJ Q F w - 1)| = 1 := by
    have hc : (LTJ.sg (SG3N.rJ Q F w - 1) - 1) * (LTJ.sg (SG3N.rJ Q F w - 1) + 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hc with hp | hn
    · rw [show LTJ.sg (SG3N.rJ Q F w - 1) = 1 by linarith]; norm_num
    · rw [show LTJ.sg (SG3N.rJ Q F w - 1) = -1 by linarith]; norm_num
  calc
    _ = |SG3N.NF Q F w| := (abs_of_nonneg (SG3N.unitProof_SG3N.2 Q F w)).symm
    _ = _ := by rw [SG3N.NF, abs_mul, hu, one_mul]

private theorem traceEuler (Q : CoxFactor) {k : ℕ} (h : P4P47.IsOddDihedral Q k)
    (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v)
    (φ : (i : ℕ) → (LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) i →ₗ[ℚ] LCTRO.H (LTJ.Vt Q) (LTJ.Xc Q) i))
    (hφ : LTJ.Induced Q g φ) :
    LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
      ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) := by
  have hh := HXSG2Aux.lam_eq Q F w g hg φ hφ
  rw [h.1] at hh ⊢
  rw [otherColour Q h F, mul_comm]
  simpa [LTJ.sg] using hh

private noncomputable def vertexEmbedding {B D : Type} (e : B ≃ D) : CPFVtx B ↪ CPFVtx D where
  toFun v := ⟨Finsupp.mapDomain e v.root, Finsupp.mapDomain e v.pt⟩
  inj' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have hi := Finsupp.mapDomain_injective (M := ℝ) e.injective
    exact congrArg₂ CPFVtx.mk (hi (congrArg CPFVtx.root h)) (hi (congrArg CPFVtx.pt h))

private theorem faceWitness {B W : Type} [Group W] [Fintype B] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ u : W,
      (f.image fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)) = s := by
  classical
  unfold cpf
  simp only [mem_image, Prod.exists, mem_product, mem_univ, and_true]
  constructor
  · rintro ⟨f, u, hf, hs⟩
    exact ⟨f, hf, u, hs⟩
  · rintro ⟨f, hf, u, hs⟩
    exact ⟨f, u, hf, hs⟩

section Relabelling

variable (Q : CoxFactor) {D : Type} [Fintype D] {N : CoxeterMatrix D}
    (cs : CoxeterSystem N Q.G) (χ : Bicolouring cs) (e : Q.B ≃ D)
    (hm : ∀ i j, Q.M i j = N (e i) (e j))
    (hs : ∀ i, cs.simple (e i) = Q.cs.simple i)
    (hc : ∀ i, Q.chi.colour i = χ.colour (e i))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

include hm hs in
omit [Fintype D] in
private theorem relabelAction (u : Q.G) (a : Q.B →₀ ℝ) :
    Finsupp.mapDomain e (ρ Q.cs u a) = ρ cs u (Finsupp.mapDomain e a) := by
  revert a
  refine Q.cs.simple_induction (p := fun u => ∀ a, Finsupp.mapDomain e (ρ Q.cs u a) =
    ρ cs u (Finsupp.mapDomain e a)) u ?_ ?_ ?_
  · intro i a
    simpa only [hs] using F47.ResApi.simple_transfer Q.cs cs e hm i a
  · intro a
    simp only [F16.Glue.geometricRepresentation_one_apply]
  · intro u v hu hv a
    simp only [F16.Glue.geometricRepresentation_mul_apply, hu, hv]

include hm hc in
private theorem relabelPoint (a : Q.B →₀ ℝ) :
    xv χ (Finsupp.mapDomain e a) = Finsupp.mapDomain e (xv Q.chi a) := by
  apply (F44.Bridge.xv_eq_iff cs χ _ _).2
  have hclass (b : Bool) (v : Q.B →₀ ℝ) :=
    F47.ResApi.class_restrict cs χ Q e e.injective hm hc b
      (fun j _ hj => False.elim (hj (e.surjective j))) v
  rw [F16.Glue.geometricRepresentation_mul_apply, hclass, hclass,
    ← Finsupp.mapDomain_sub, ← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.xv_sub]

include hm hs hc in
private theorem relabelFaces (hirr : IsIrreducible N) (s : Finset (CPFVtx Q.B)) :
    s ∈ cpf Q.cs Q.chi ↔ s.map (vertexEmbedding e) ∈ cpf cs χ := by
  classical
  let d : (Q.B →₀ ℝ) ≃ (D →₀ ℝ) := Equiv.ofBijective (Finsupp.mapDomain e)
    ⟨Finsupp.mapDomain_injective e.injective, Finsupp.mapDomain_surjective e.surjective⟩
  have hγ := F51.IsoApiAux11.diag_giso Q.irr hirr Q.chi χ e (fun i j => (hm i j).symm)
  have hface (f : Finset (Q.B →₀ ℝ)) : f ∈ gammaC Q.chi ↔ f.image d ∈ gammaC χ := by
    constructor
    · intro hf
      exact (hγ.2 f ((CpfApi.mem_gammaC_iff _ _).1 hf).1).1 hf
    · intro hf
      have hsub := ((CpfApi.mem_gammaC_iff _ _).1 hf).1
      apply (hγ.2 f ?_).2 hf
      intro x hx
      obtain ⟨y, hy, he⟩ := hγ.1.2.2 (hsub (mem_image_of_mem d hx))
      exact (d.injective he) ▸ hy
  have lift (f : Finset (Q.B →₀ ℝ)) (u : Q.G) :
      (f.image fun a => (⟨a, ρ Q.cs u (xv Q.chi a)⟩ : CPFVtx Q.B)).map (vertexEmbedding e) =
        (f.image d).image fun a => (⟨a, ρ cs u (xv χ a)⟩ : CPFVtx D) := by
    rw [map_eq_image, image_image, image_image]
    apply image_congr
    intro a _
    change CPFVtx.mk (Finsupp.mapDomain e a) (Finsupp.mapDomain e (ρ Q.cs u (xv Q.chi a))) =
      CPFVtx.mk _ (ρ cs u (xv χ (Finsupp.mapDomain e a)))
    rw [relabelPoint Q cs χ e hm hc, relabelAction Q cs e hm hs]
    rfl
  rw [faceWitness, faceWitness]
  constructor
  · rintro ⟨f, hf, u, rfl⟩
    exact ⟨f.image d, (hface f).1 hf, u, (lift f u).symm⟩
  · rintro ⟨t, ht, u, hu⟩
    let f := t.image d.symm
    have hp : f.image d = t := by simp [f, image_image]
    refine ⟨f, (hface f).2 (hp.symm ▸ ht), u, (map_injective (vertexEmbedding e)) ?_⟩
    rw [lift, hp, hu]

include hm hs hc in
private theorem orbitIso (hirr : IsIrreducible N) (F : Refl) (w : Q.G) :
    SimpIso (Kfw Q.cs Q.chi F w) (Kfw cs χ F w) := by
  classical
  have hvtx (v : CPFVtx Q.B) : v ∈ verts (cpf Q.cs Q.chi) ↔
      vertexEmbedding e v ∈ verts (cpf cs χ) := by
    rw [JoinApi.mem_verts_iff, JoinApi.mem_verts_iff]
    simpa only [map_singleton] using relabelFaces Q cs χ e hm hs hc hirr {v}
  have hFx (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
      Fx χ F (vertexEmbedding e v) = vertexEmbedding e (Fx Q.chi F v) := by
    have ha := ((F44.Vert.mem_verts_cpf _ _ _).1 hv).1
    have hr (b : Bool) := F47.ResApi.res_factor cs χ Q e e.injective hm hc b ∅
      (by simp) (by simp) (fun i j _ hj => False.elim (hj (e.surjective j))) v.root ha
    have hside (b : Bool) :
        (∃ j, χ.colour j = b ∧ (vertexEmbedding e v).root = -simpleRoot j) ↔
        ∃ i, Q.chi.colour i = b ∧ v.root = -simpleRoot i := by
      change (∃ j, χ.colour j = b ∧ Finsupp.mapDomain e v.root = -simpleRoot j) ↔ _
      constructor
      · rintro ⟨j, hj, ha⟩
        obtain ⟨i, rfl⟩ := e.surjective j
        refine ⟨i, (hc i).trans hj, Finsupp.mapDomain_injective e.injective ?_⟩
        simpa only [F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot] using ha
      · rintro ⟨i, hi, ha⟩
        refine ⟨e i, (hc i).symm.trans hi, ?_⟩
        rw [ha, F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot]
    have hv' := (hvtx v).1 hv
    have hcoord : (vertexEmbedding e v).pt = Finsupp.mapDomain e v.pt := rfl
    cases F with
    | S =>
      change Sx χ _ = vertexEmbedding e (Sx Q.chi v)
      rw [F44.sx_eq cs χ _ hv', F44.sx_eq Q.cs Q.chi _ hv]
      refine congrArg₂ CPFVtx.mk ((hr false).2.1 rfl) ?_
      by_cases hi : ∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i
      · simpa only [ite_eq_left hi, ite_eq_left ((hside false).2 hi)] using hcoord
      · simpa only [ite_eq_right hi, ite_eq_right (mt (hside false).1 hi), F47.Shared.mapDomain_neg]
          using congrArg Neg.neg hcoord
    | SR =>
      change SRx χ _ = vertexEmbedding e (SRx Q.chi v)
      rw [(F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) _ hv').2,
        (F44.rx_eq Q.cs Q.chi (F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi) _ hv).2]
      refine congrArg₂ CPFVtx.mk ((hr true).2.2 rfl) ?_
      by_cases hi : ∃ i, Q.chi.colour i = true ∧ v.root = -simpleRoot i
      · simpa only [ite_eq_left hi, ite_eq_left ((hside true).2 hi)] using hcoord
      · simpa only [ite_eq_right hi, ite_eq_right (mt (hside true).1 hi), F47.Shared.mapDomain_neg]
          using congrArg Neg.neg hcoord
  apply JoinApi.orbitC_transport_full (cpf Q.cs Q.chi) (Tmap Q.chi F w) (cpf cs χ) (Tmap χ F w)
    (F16.cpf_isComplex _ _) (F16.cpf_isComplex _ _) (vertexEmbedding e)
    (relabelFaces Q cs χ e hm hs hc hirr)
  · rintro ⟨a, y⟩ hv
    obtain ⟨b, rfl⟩ := Finsupp.mapDomain_surjective (M := ℝ) e.surjective a
    obtain ⟨x, rfl⟩ := Finsupp.mapDomain_surjective (M := ℝ) e.surjective y
    exact ⟨⟨b, x⟩, (hvtx _).2 hv, rfl⟩
  · intro v hv
    change Fx χ F (act cs w (vertexEmbedding e v)) = vertexEmbedding e (Fx Q.chi F (act Q.cs w v))
    have hact : act cs w (vertexEmbedding e v) = vertexEmbedding e (act Q.cs w v) :=
      congrArg (CPFVtx.mk (Finsupp.mapDomain e v.root)) (relabelAction Q cs e hm hs w v.pt).symm
    rw [hact]
    exact hFx _ (F44.Vert.act_mem_verts Q.cs Q.chi w hv)

end Relabelling

open Classical in
private theorem standardCount {W : Type} [Group W] [Finite W] {k : ℕ}
    (hk : 3 ≤ k) (ho : Odd k) {M : CoxeterMatrix (Fin 2)} (hM : M = CoxeterMatrix.I (k - 2))
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) (w : W) :
    (∀ s ∈ Kfw cs χ F w, s.card ≤ 1) ∧
    (verts (Kfw cs χ F w)).card = (if w = 1 then k else if cs.IsReflection w then 3 else 0) := by
  subst M
  exact HXP5P91Aux.odd_dihedral cs χ hk (by rcases ho with ⟨a, ha⟩; rintro ⟨b, hb⟩; omega) F w

open Classical in
private theorem orbitPoints (Q : CoxFactor) {k : ℕ} (h : P4P47.IsOddDihedral Q k) (F : Refl) (w : Q.G) :
    (∀ s ∈ Kfw Q.cs Q.chi F w, s.card ≤ 1) ∧
    (verts (Kfw Q.cs Q.chi F w)).card = (if w = 1 then k else if Q.cs.IsReflection w then 3 else 0) := by
  classical
  let e := Fintype.equivFinOfCardEq h.1
  let cs := Q.cs.reindex e
  let χ : Bicolouring cs := ⟨fun j => Q.chi.colour (e.symm j), fun i j hij => Q.chi.comm _ _ hij⟩
  have hM : Q.M.reindex e = CoxeterMatrix.I (k - 2) := by
    ext i j
    change Q.M (e.symm i) (e.symm j) = (CoxeterMatrix.I (k - 2)) i j
    by_cases hij : i = j
    · subst j; simp
    · rw [h.2.2.2 _ _ (e.symm.injective.ne hij), HXP5P91Aux.I_apply_ne _ hij]
      have := h.2.1
      omega
  have hm (i j) : Q.M i j = (Q.M.reindex e) (e i) (e j) := by simp [CoxeterMatrix.reindex_apply]
  have hs (i) : cs.simple (e i) = Q.cs.simple i := by simp [cs]
  have hc (i) : Q.chi.colour i = χ.colour (e i) := by simp [χ]
  have hr : cs.IsReflection w ↔ Q.cs.IsReflection w := by
    constructor
    · rintro ⟨u, j, hw⟩
      exact ⟨u, e.symm j, hw⟩
    · rintro ⟨u, i, hw⟩
      exact ⟨u, e i, by simpa only [hs] using hw⟩
  have hirr : IsIrreducible (Q.M.reindex e) := hM ▸ HXP5P91Aux.irred h.2.1
  obtain ⟨hd, hverts⟩ := standardCount h.2.1 h.2.2.1 hM cs χ F w
  obtain ⟨p, hp⟩ := orbitIso Q cs χ e hm hs hc hirr F w
  refine ⟨?_, ?_⟩
  · intro s hsf
    obtain ⟨hmem, hcard⟩ := (F11.isSimpIsoMap_faces _ _ p hp).1 s hsf
    rw [← hcard]
    exact hd _ hmem
  · calc
      _ = (verts (Kfw cs χ F w)).card := by simpa only [Fintype.card_coe] using Fintype.card_congr p
      _ = _ := by simpa only [hr] using hverts

open Classical in
private theorem oddEuler (Q : CoxFactor) {k : ℕ} (h : P4P47.IsOddDihedral Q k) (F : Refl) (w : Q.G) :
    ((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ) =
      (if w = 1 then (k : ℚ) - 1 else if Q.cs.IsReflection w then 2 else -1) := by
  obtain ⟨hd, hv⟩ := orbitPoints Q h F w
  rw [eulerOfPoints _ (F16.Kfw_isComplex Q.cs Q.chi F w).1 hd, hv]
  split_ifs <;> push_cast <;> norm_num

end HXP4P47Aux

attribute [local instance] F18.CoxFactor.instGroup in
theorem P4P47.unitProof_P4P47 : P4P47.UNIT_P4P47 := by
  classical
  intro Q k h F
  have hχ := HXP4P47Aux.oddEuler Q h F
  have hn (w : Q.G) := (HXP4P47Aux.magnitude Q F w).trans (congrArg abs (hχ w))
  have hk : 0 < (k : ℚ) - 1 := by
    have h₃ : (3 : ℚ) ≤ k := by exact_mod_cast h.2.1
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [abs_of_pos hk] using hn 1
  · intro w hr
    have hw : w ≠ 1 := by
      rintro rfl
      have ho := hr.odd_length
      simp at ho
    simpa [hw, hr] using hn w
  · intro w hw he
    have hr : ¬ Q.cs.IsReflection w := by
      intro hr
      obtain ⟨a, ha⟩ := he
      obtain ⟨b, hb⟩ := hr.odd_length
      omega
    simpa [hw, hr] using hn w
  · intro w g hg φ hφ
    exact (HXP4P47Aux.traceEuler Q h F w g hg φ hφ).trans (hχ w)
  · intro w
    rw [hn]
    split_ifs <;> simp [abs_of_pos hk, hk]
