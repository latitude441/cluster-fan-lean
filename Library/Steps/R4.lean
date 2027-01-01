/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0b
public import Library.Steps.R1
public import Library.Steps.G3
public import Library.Steps.G4
public import Library.Steps.W2
public import Library.Steps.F2a
public import Library.Steps.W3
public import Library.Steps.Lyr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R4

open F26

/--
(2) in this case every root of `Φ_q` orthogonal to `v` is in `Φ_S`, and every element of `G` that fixes `v` fixes all `λ_b`,
`b ∈ S`. -/
def UNIT_R4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ v ∈ R0.C0 χ e, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S →
    ∀ g ∈ R0B.Stab cs q, CoxeterSystem.geometricRepresentation cs (R0B.conj u g) v = -v →
      (R0B.IsRealised χ e u g S ↔ ∀ b ∈ S, ∀ δ ∈ R0.PhiQ cs q, E1.formP M δ (R1.Po χ e b) = 0) ∧
      (R0B.IsRealised χ e u g S →
        (∀ γ ∈ R0.PhiQ cs q, E1.formP M γ v = 0 → γ ∈ G3.PhiS χ e S) ∧
        (∀ w ∈ R0B.Stab cs q, CoxeterSystem.geometricRepresentation cs w v = v →
          ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs w (E1.lamP (Glue.toF16 χ) e b) = E1.lamP (Glue.toF16 χ) e b))

end R4

namespace HXR4Aux

open F26

section Gen

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem formP_comm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x :=
  congrArg (fun r : ℝ => 2 * r) (F26.Glue.geometricForm_comm (M := M) x y)

theorem formP_inv (w : W) (x y : B →₀ ℝ) :
    E1.formP M (CoxeterSystem.geometricRepresentation cs w x) (CoxeterSystem.geometricRepresentation cs w y) =
      E1.formP M x y :=
  congrArg (fun r : ℝ => 2 * r) (F26.Glue.geometricForm_geometricRepresentation cs w x y)

theorem formP_neg_right (x y : B →₀ ℝ) : E1.formP M x (-y) = -E1.formP M x y := by
  unfold E1.formP
  rw [map_neg]
  ring

theorem formP_neg_left (x y : B →₀ ℝ) : E1.formP M (-x) y = -E1.formP M x y := by
  rw [formP_comm, formP_neg_right, formP_comm]

theorem formP_sum_right {ι : Type} (s : Finset ι) (x : B →₀ ℝ) (f : ι → B →₀ ℝ) :
    E1.formP M x (∑ i ∈ s, f i) = ∑ i ∈ s, E1.formP M x (f i) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]

theorem stab_inv {q : B →₀ ℝ} {g : W} (hg : g ∈ R0B.Stab cs q) : g⁻¹ ∈ R0B.Stab cs q := by
  have h : CoxeterSystem.geometricRepresentation cs g q = q := hg
  show CoxeterSystem.geometricRepresentation cs g⁻¹ q = q
  calc CoxeterSystem.geometricRepresentation cs g⁻¹ q
      = CoxeterSystem.geometricRepresentation cs g⁻¹ (CoxeterSystem.geometricRepresentation cs g q) := by rw [h]
    _ = q := F26.Glue.geometricRepresentation_inv_apply_apply cs g q

theorem stab_mul {q : B →₀ ℝ} {g h : W} (hg : g ∈ R0B.Stab cs q) (hh : h ∈ R0B.Stab cs q) :
    g * h ∈ R0B.Stab cs q := by
  have h1 : CoxeterSystem.geometricRepresentation cs h q = q := hh
  have h2 : CoxeterSystem.geometricRepresentation cs g q = q := hg
  show CoxeterSystem.geometricRepresentation cs (g * h) q = q
  rw [F26.Glue.geometricRepresentation_mul_apply, h1, h2]

theorem phiq_perm {q : B →₀ ℝ} {g : W} (hg : g ∈ R0B.Stab cs q) {δ : B →₀ ℝ} (hδ : δ ∈ R0.PhiQ cs q) :
    CoxeterSystem.geometricRepresentation cs g δ ∈ R0.PhiQ cs q := by
  obtain ⟨h1, h2⟩ := hδ
  refine ⟨F26.Glue.geometricRepresentation_mem_roots cs g h1, ?_⟩
  have h : CoxeterSystem.geometricRepresentation cs g q = q := hg
  have h3 := formP_inv (cs := cs) g δ q
  rw [h] at h3
  exact h3.trans h2

theorem fix_conj {q : B →₀ ℝ} {u g : W} (hu : R0B.IsElliptic cs q u) (hg : g ∈ R0B.Stab cs q) (y : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (R0B.conj u g) y = y ↔
      ∀ δ ∈ R0.PhiQ cs q, E1.formP M δ y = 0 := by
  obtain ⟨_, hu2⟩ := hu
  have hconj : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) y =
      CoxeterSystem.geometricRepresentation cs g⁻¹
        (CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs g y)) := by
    unfold R0B.conj
    rw [F26.Glue.geometricRepresentation_mul_apply, F26.Glue.geometricRepresentation_mul_apply]
  have key : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) y = y ↔
      CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs g y) =
        CoxeterSystem.geometricRepresentation cs g y := by
    rw [hconj]
    constructor
    · intro h
      have h' := congrArg (CoxeterSystem.geometricRepresentation cs g) h
      rwa [F26.Glue.geometricRepresentation_apply_inv_apply] at h'
    · intro h
      rw [h, F26.Glue.geometricRepresentation_inv_apply_apply]
  rw [key, hu2]
  constructor
  · intro H δ hδ
    have h1 := H (CoxeterSystem.geometricRepresentation cs g δ) (phiq_perm hg hδ)
    rwa [formP_inv] at h1
  · intro H δ hδ
    have h1 := H (CoxeterSystem.geometricRepresentation cs g⁻¹ δ) (phiq_perm (stab_inv hg) hδ)
    have h2 := formP_inv (cs := cs) g⁻¹ δ (CoxeterSystem.geometricRepresentation cs g y)
    rw [F26.Glue.geometricRepresentation_inv_apply_apply] at h2
    rw [← h2]
    exact h1

theorem cJ_neg (χ : Bicolouring cs) (e : Bool) {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v = -v := by
  obtain ⟨s, hs, rfl⟩ := hv
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [map_smul, F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ (Finset.mem_filter.mp hj).2, smul_neg]

theorem cJ_stab (χ : Bicolouring cs) (e : Bool) {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) :
    χ.prod e ∈ R0B.Stab cs q := by
  show CoxeterSystem.geometricRepresentation cs (χ.prod e) q = q
  rw [F26.Glue.prod_apply, sub_eq_self]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have h : E1.formP M (simpleRoot i) q = 0 := hq i (Finset.mem_filter.mp hi).2
  have h2 : 2 * CoxeterMatrix.geometricForm M (simpleRoot i) q = 0 := h
  rw [h2, zero_smul]

theorem C0_form_nonneg (χ : Bicolouring cs) (e : Bool) {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) {j : B}
    (hj : χ.colour j = e) : 0 ≤ E1.formP M (simpleRoot j) v := by
  obtain ⟨s, hs, rfl⟩ := hv
  rw [formP_sum_right]
  refine Finset.sum_nonneg (fun k hk => ?_)
  rw [HXR1Aux.formP_smul_right]
  by_cases hkj : k = j
  · subst hkj
    have h : CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 1 :=
      F26.Glue.geometricForm_simpleRoot_self k
    have h2 : E1.formP M (simpleRoot k) (simpleRoot k) = 2 := by
      show 2 * CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 2
      rw [h]
      norm_num
    rw [h2]
    have := hs k
    linarith
  · have h0 : CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = 0 :=
      F26.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (fun h => hkj h.symm)
        (hj.trans (Finset.mem_filter.mp hk).2.symm)
    have h2 : E1.formP M (simpleRoot j) (simpleRoot k) = 0 := by
      show 2 * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = 0
      rw [h0]
      norm_num
    rw [h2]
    simp

theorem gammaC_sub {χ : F16.Bicolouring cs} {S : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ) :
    S ⊆ F16.aPos cs := by
  classical
  unfold F16.gammaC at hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact hS.1

theorem gammaC_compat {χ : F16.Bicolouring cs} {S : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat χ a b := by
  classical
  unfold F16.gammaC at hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact hS.2

theorem gammaC_mk {χ : F16.Bicolouring cs} {S : Finset (B →₀ ℝ)} (h1 : S ⊆ F16.aPos cs)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat χ a b) : S ∈ F16.gammaC χ := by
  classical
  unfold F16.gammaC
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨h1, h2⟩

theorem Flab_mem (χ16 : F16.Bicolouring cs) (e : Bool) {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    E3A.Flab χ16 e a ∈ F16.aPos cs := by
  rw [HXE3AAux.flab_eq]
  exact HXE3AAux.tau_mem χ16 _ ha

theorem Flab_invol (χ16 : F16.Bicolouring cs) (e : Bool) {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    E3A.Flab χ16 e (E3A.Flab χ16 e a) = a := by
  rw [HXE3AAux.flab_eq, HXE3AAux.flab_eq]
  exact (F49.BaseApi.tau_eq16 cs χ16).2.2.2 (!e) a ha

theorem no_negJ (χ : Bicolouring cs) (e : Bool) {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) {S : Finset (B →₀ ℝ)}
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) {t : (B →₀ ℝ) → ℝ} (ht : ∀ b ∈ S, 0 < t b)
    (hsum : v = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b) {j : B} (hj : χ.colour j = e) :
    -simpleRoot j ∉ S := by
  intro hmem
  obtain ⟨-, -, -, -, -, -, -, hform, -⟩ := W3.unitProof_W3 B W M cs (Glue.toF16 χ) e
  have hf : ∀ x : B →₀ ℝ, E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e x) = x j :=
    fun x => hform x j hj
  have hsub := gammaC_sub hS
  have hn : (-simpleRoot j) j = -1 := by simp [simpleRoot]
  have e1 : E1.formP M (simpleRoot j) v = - t (-simpleRoot j) := by
    rw [hsum, formP_sum_right, Finset.sum_eq_single (-simpleRoot j)]
    · rw [HXR1Aux.formP_smul_right, hf, hn]
      ring
    · intro b hb hne
      have hc := gammaC_compat hS _ hmem b hb (Ne.symm hne)
      have h0 := ((HXE3AAux.exists_part (Glue.toF16 χ) e).2.2.2 j b (hsub hb) hne).mp hc
      rw [HXR1Aux.formP_smul_right, hf, h0, mul_zero]
    · intro h
      exact absurd hmem h
  have h0 := C0_form_nonneg χ e hv hj
  rw [e1] at h0
  have := ht _ hmem
  linarith

theorem lamF (χ : Bicolouring cs) (e : Bool) {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) {S : Finset (B →₀ ℝ)}
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) {t : (B →₀ ℝ) → ℝ} (ht : ∀ b ∈ S, 0 < t b)
    (hsum : v = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b) {b : B →₀ ℝ} (hb : b ∈ S) :
    E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP (Glue.toF16 χ) e b) := by
  obtain ⟨-, -, -, -, -, hF, -⟩ := W3.unitProof_W3 B W M cs (Glue.toF16 χ) e
  have hnoj : ¬ ∃ j : B, χ.colour j = e ∧ b = -simpleRoot j := by
    rintro ⟨j, hj, rfl⟩
    exact no_negJ χ e hv hS ht hsum hj hb
  exact hF b (gammaC_sub hS hb) hnoj

end Gen

end HXR4Aux

namespace HXR4Aux

open F26

section Gen2

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem F_mem (χ : Bicolouring cs) (e : Bool) {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) {S : Finset (B →₀ ℝ)}
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) {t : (B →₀ ℝ) → ℝ} (ht : ∀ b ∈ S, 0 < t b)
    (hsum : v = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b) :
    ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S := by
  classical
  have hsub := gammaC_sub hS
  have hinv : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b :=
    fun b hb => Flab_invol (Glue.toF16 χ) e (hsub hb)
  have hS' : S.image (E3A.Flab (Glue.toF16 χ) e) ∈ F16.gammaC (Glue.toF16 χ) := by
    refine gammaC_mk ?_ ?_
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
      exact Flab_mem (Glue.toF16 χ) e (hsub hb)
    · intro c hc d hd hcd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      have hab : a ≠ b := fun h => hcd (by rw [h])
      rw [HXE3AAux.flab_eq, HXE3AAux.flab_eq]
      exact (HXE3AAux.tau_compat (Glue.toF16 χ) (!e) (hsub ha) (hsub hb)).mpr (gammaC_compat hS a ha b hb hab)
  have hinj : Set.InjOn (E3A.Flab (Glue.toF16 χ) e) (S : Set (B →₀ ℝ)) := by
    intro a ha b hb h
    calc a = E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e a) := (hinv a ha).symm
      _ = E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) := by rw [h]
      _ = b := hinv b hb
  have h1 : ∑ c ∈ S.image (E3A.Flab (Glue.toF16 χ) e),
      t (E3A.Flab (Glue.toF16 χ) e c) • E1.lamP (Glue.toF16 χ) e c =
      ∑ b ∈ S, t (E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) •
        E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) :=
    Finset.sum_image (f := fun c => t (E3A.Flab (Glue.toF16 χ) e c) • E1.lamP (Glue.toF16 χ) e c) hinj
  have h2 : ∑ b ∈ S, t (E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) •
        E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = v := by
    have hterm : ∀ b ∈ S, t (E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) •
        E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) =
        -(CoxeterSystem.geometricRepresentation cs (χ.prod e) (t b • E1.lamP (Glue.toF16 χ) e b)) := by
      intro b hb
      rw [hinv b hb, lamF χ e hv hS ht hsum hb, map_smul, smul_neg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← map_sum, ← hsum, cJ_neg χ e hv, neg_neg]
  have hrep : v = ∑ c ∈ S.image (E3A.Flab (Glue.toF16 χ) e),
      t (E3A.Flab (Glue.toF16 χ) e c) • E1.lamP (Glue.toF16 χ) e c := by
    rw [h1, h2]
  have hpos' : ∀ c ∈ S.image (E3A.Flab (Glue.toF16 χ) e), 0 < t (E3A.Flab (Glue.toF16 χ) e c) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    rw [hinv b hb]
    exact ht b hb
  have hF2A := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).2 S hS (S.image (E3A.Flab (Glue.toF16 χ) e)) hS' t
    (fun c => t (E3A.Flab (Glue.toF16 χ) e c)) ht hpos' (hsum.symm.trans hrep)
  intro b hb
  have hmem : E3A.Flab (Glue.toF16 χ) e b ∈ S.image (E3A.Flab (Glue.toF16 χ) e) := Finset.mem_image_of_mem _ hb
  rwa [← hF2A.1] at hmem

theorem no_negJ' (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)}
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (hFS : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S) {i : B}
    (hi : χ.colour i = !e) : -simpleRoot i ∉ S := by
  intro hmem
  have hno : ¬ ∃ j : B, (Glue.toF16 χ).colour j = e ∧ -simpleRoot i = -F16.simpleRoot j := by
    rintro ⟨j, hj, hji⟩
    have h' : simpleRoot i = F16.simpleRoot j := neg_inj.mp hji
    have h'' : Finsupp.single i (1 : ℝ) = Finsupp.single j 1 := h'
    have hij : i = j := (Finsupp.single_left_inj one_ne_zero).mp h''
    have hj' : χ.colour j = e := hj
    rw [← hij, hi] at hj'
    cases e <;> simp at hj'
  have hF1 : E3A.Flab (Glue.toF16 χ) e (-simpleRoot i) = simpleRoot i := by
    unfold E3A.Flab
    rw [if_neg hno, map_neg]
    have := F26.Glue.prod_apply_simpleRoot_of_colour_eq cs χ hi
    exact (congrArg Neg.neg this).trans (neg_neg _)
  have hmem2 : simpleRoot i ∈ S := by
    have := hFS _ hmem
    rwa [hF1] at this
  have hsub := gammaC_sub hS
  have hne : -simpleRoot i ≠ simpleRoot i := by
    intro h
    have h1 := congrArg (fun x : B →₀ ℝ => x i) h
    norm_num [simpleRoot] at h1
  have hc := gammaC_compat hS _ hmem _ hmem2 hne
  have h0 := ((HXE3AAux.exists_part (Glue.toF16 χ) e).2.2.2 i (simpleRoot i) (hsub hmem2) (Ne.symm hne)).mp hc
  simp [simpleRoot] at h0

theorem pos_of_aPos {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) (hne : ∀ i, b ≠ -simpleRoot i) :
    b ∈ positiveRoots cs := by
  classical
  unfold F16.aPos at hb
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hb
  rcases hb with ⟨⟨p, hp⟩, hn⟩ | ⟨i, hi⟩
  · exact ⟨⟨p.1, p.2, hp⟩, hn⟩
  · exact absurd hi.symm (hne i)

theorem S_pos (χ : Bicolouring cs) (e : Bool) {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) {S : Finset (B →₀ ℝ)}
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) {t : (B →₀ ℝ) → ℝ} (ht : ∀ b ∈ S, 0 < t b)
    (hsum : v = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b) :
    ∀ b ∈ S, b ∈ positiveRoots cs := by
  intro b hb
  refine pos_of_aPos (gammaC_sub hS hb) (fun i hi => ?_)
  have hcase : χ.colour i = e ∨ χ.colour i = !e := by
    cases e <;> cases hc : χ.colour i <;> simp
  rcases hcase with h | h
  · rw [hi] at hb
    exact no_negJ χ e hv hS ht hsum h hb
  · rw [hi] at hb
    exact no_negJ' χ e hS (F_mem χ e hv hS ht hsum) h hb

theorem orth_zero (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {v : B →₀ ℝ} {S : Finset (B →₀ ℝ)} {t : (B →₀ ℝ) → ℝ} (ht : ∀ b ∈ S, 0 < t b)
    (hsum : v = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b)
    (hFS : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S) (hpos : ∀ b ∈ S, b ∈ positiveRoots cs)
    {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) (HP : ∀ b ∈ S, E1.formP M γ (R1.Po χ e b) = 0)
    (hγv : E1.formP M γ v = 0) : ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 := by
  obtain ⟨s, hs⟩ := ((LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 γ hγ).exists
  have hR1 := fun (b : B →₀ ℝ) (hb : b ∈ S) =>
    R1.unitProof_R1 B W M cs hirr hcard χ e b (hpos b hb) (hpos _ (hFS b hb)) γ hγ (HP b hb) s hs
  have hdec : ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = E1.formP M γ (R1.Mo χ e b) := by
    intro b hb
    have h : E1.lamP (Glue.toF16 χ) e b = R1.Mo χ e b + R1.Po χ e b := by
      ext i
      simp only [R1.Mo, R1.Po, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    rw [h, HXR1Aux.formP_add_right, HP b hb, add_zero]
  have hv0 : ∑ b ∈ S, t b * E1.formP M γ (R1.Mo χ e b) = 0 := by
    have h := hγv
    rw [hsum, formP_sum_right] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [HXR1Aux.formP_smul_right, hdec b hb]
  by_cases hsm : s ≤ χ.order / 2
  · have hle : ∀ b ∈ S, t b * E1.formP M γ (R1.Mo χ e b) ≤ 0 :=
      fun b hb => mul_nonpos_of_nonneg_of_nonpos (ht b hb).le ((hR1 b hb).1 hsm)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hv0
    intro b hb
    rw [hdec b hb]
    rcases mul_eq_zero.mp (hz b hb) with h | h
    · exact absurd h (ht b hb).ne'
    · exact h
  · have hgt : χ.order / 2 < s := not_le.mp hsm
    have hge : ∀ b ∈ S, 0 ≤ t b * E1.formP M γ (R1.Mo χ e b) :=
      fun b hb => mul_nonneg (ht b hb).le ((hR1 b hb).2 hgt)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hv0
    intro b hb
    rw [hdec b hb]
    rcases mul_eq_zero.mp (hz b hb) with h | h
    · exact absurd h (ht b hb).ne'
    · exact h

theorem phiS_of_orth (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q v : B →₀ ℝ} {S : Finset (B →₀ ℝ)} {t : (B →₀ ℝ) → ℝ} (ht : ∀ b ∈ S, 0 < t b)
    (hsum : v = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b)
    (hFS : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S) (hpos : ∀ b ∈ S, b ∈ positiveRoots cs)
    (HP : ∀ b ∈ S, ∀ δ ∈ R0.PhiQ cs q, E1.formP M δ (R1.Po χ e b) = 0)
    {γ : B →₀ ℝ} (hγ : γ ∈ R0.PhiQ cs q) (hγv : E1.formP M γ v = 0) : γ ∈ G3.PhiS χ e S := by
  obtain ⟨hγr, hγq⟩ := hγ
  rcases (F26.Glue.root_nonneg_or_nonpos cs γ hγr).1 with hnn | hnp
  · exact ⟨hγr, orth_zero hirr hcard χ e ht hsum hFS hpos ⟨hγr, hnn⟩ (fun b hb => HP b hb γ ⟨hγr, hγq⟩) hγv⟩
  · have hneg : -γ ∈ roots cs := (F26.Glue.neg_mem_roots_iff cs γ).2 hγr
    have hpos' : -γ ∈ positiveRoots cs := ⟨hneg, fun i => by simpa using hnp i⟩
    have hq' : -γ ∈ R0.PhiQ cs q := ⟨hneg, by rw [formP_neg_left, hγq, neg_zero]⟩
    refine ⟨hγr, fun b hb => ?_⟩
    have h := orth_zero hirr hcard χ e ht hsum hFS hpos hpos' (fun b hb => HP b hb (-γ) hq')
      (by rw [formP_neg_left, hγv, neg_zero]) b hb
    rw [formP_neg_left] at h
    exact neg_eq_zero.mp h

theorem fix_lam (χ : Bicolouring cs) (e : Bool) {q v : B →₀ ℝ} {S : Finset (B →₀ ℝ)}
    (HΦ : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ v = 0 → ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0)
    {w : W} (hwq : CoxeterSystem.geometricRepresentation cs w q = q)
    (hwv : CoxeterSystem.geometricRepresentation cs w v = v) :
    ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs w (E1.lamP (Glue.toF16 χ) e b) =
      E1.lamP (Glue.toF16 χ) e b := by
  classical
  have hW2 := W2.unitProof_W2 B W M cs
  have hmem := (hW2.2 ({q, v} : Set (B →₀ ℝ)) w).mp (by
    intro x hx
    rcases hx with rfl | hx
    · exact hwq
    · rcases hx with rfl
      exact hwv)
  refine Subgroup.closure_induction
    (p := fun w _ => ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs w (E1.lamP (Glue.toF16 χ) e b) =
      E1.lamP (Glue.toF16 χ) e b) ?_ ?_ ?_ ?_ hmem
  · intro t ht b hb
    obtain ⟨γ, hγ, hrefl, hx⟩ := ht
    have hq0 : W2.formP M γ q = 0 := hx q (Set.mem_insert _ _)
    have hv0 : W2.formP M γ v = 0 := hx v (Set.mem_insert_of_mem _ rfl)
    have hΦq : γ ∈ R0.PhiQ cs q := ⟨hγ, hq0⟩
    have h0 : E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 := HΦ γ hΦq hv0 b hb
    have h1 : CoxeterSystem.geometricRepresentation cs t (E1.lamP (Glue.toF16 χ) e b) =
        E1.lamP (Glue.toF16 χ) e b - W2.formP M γ (E1.lamP (Glue.toF16 χ) e b) • γ :=
      hW2.1 γ t hγ hrefl _
    have h2 : W2.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 := h0
    rw [h1, h2, zero_smul, sub_zero]
  · intro b hb
    exact F26.Glue.geometricRepresentation_one_apply cs _
  · intro x y hx hy ihx ihy b hb
    show CoxeterSystem.geometricRepresentation cs (x * y) (E1.lamP (Glue.toF16 χ) e b) = _
    rw [F26.Glue.geometricRepresentation_mul_apply, ihy b hb, ihx b hb]
  · intro x hx ih b hb
    show CoxeterSystem.geometricRepresentation cs x⁻¹ (E1.lamP (Glue.toF16 χ) e b) = _
    have h := ih b hb
    calc CoxeterSystem.geometricRepresentation cs x⁻¹ (E1.lamP (Glue.toF16 χ) e b)
        = CoxeterSystem.geometricRepresentation cs x⁻¹
            (CoxeterSystem.geometricRepresentation cs x (E1.lamP (Glue.toF16 χ) e b)) := by rw [h]
      _ = E1.lamP (Glue.toF16 χ) e b := F26.Glue.geometricRepresentation_inv_apply_apply cs x _

end Gen2

end HXR4Aux

open F26

theorem R4.unitProof_R4 : R4.UNIT_R4 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu v hv S hS g hg hgv
  obtain ⟨hSg, t, ht, hsum⟩ := hS
  have hsub := HXR4Aux.gammaC_sub hSg
  have hFS := HXR4Aux.F_mem χ e hv hSg ht hsum
  have hpos := HXR4Aux.S_pos χ e hv hSg ht hsum
  have hinvS : ∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b :=
    fun b hb => HXR4Aux.Flab_invol (Glue.toF16 χ) e (hsub hb)
  have hreal_HP : R0B.IsRealised χ e u g S →
      ∀ b ∈ S, ∀ δ ∈ R0.PhiQ cs q, E1.formP M δ (R1.Po χ e b) = 0 := by
    intro hr b hb δ hδ
    have h1 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (E1.lamP (Glue.toF16 χ) e b) =
        -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) := hr b hb
    have h2 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g)
        (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) =
        -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) :=
      hr _ (hFS b hb)
    rw [hinvS b hb] at h2
    have hfix : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (R1.Po χ e b) = R1.Po χ e b := by
      unfold R1.Po
      rw [map_smul, map_sub, h1, h2]
      ext i
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.neg_apply, smul_eq_mul]
      ring
    exact (HXR4Aux.fix_conj hu hg _).mp hfix δ hδ
  have hreal_of : (∀ b ∈ S, ∀ δ ∈ R0.PhiQ cs q, E1.formP M δ (R1.Po χ e b) = 0) →
      R0B.IsRealised χ e u g S := by
    intro HP
    have hΦ : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ v = 0 →
        ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 :=
      fun γ hγ hγv => (HXR4Aux.phiS_of_orth hirr hcard χ e ht hsum hFS hpos HP hγ hγv).2
    intro b hb
    have hzs : R0B.conj u g ∈ R0B.Stab cs q :=
      HXR4Aux.stab_mul (HXR4Aux.stab_mul (HXR4Aux.stab_inv hg) hu.1) hg
    have hwst : χ.prod e * R0B.conj u g ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.cJ_stab χ e hq) hzs
    have hwv : CoxeterSystem.geometricRepresentation cs (χ.prod e * R0B.conj u g) v = v := by
      rw [F26.Glue.geometricRepresentation_mul_apply, hgv, map_neg, HXR4Aux.cJ_neg χ e hv, neg_neg]
    have h1 := HXR4Aux.fix_lam χ e hΦ hwst hwv b hb
    rw [F26.Glue.geometricRepresentation_mul_apply] at h1
    have h2 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (E1.lamP (Glue.toF16 χ) e b) =
        CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP (Glue.toF16 χ) e b) := by
      have h3 := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod e)) h1
      rwa [← F26.Glue.geometricRepresentation_mul_apply, F26.Glue.prod_mul_self,
        F26.Glue.geometricRepresentation_one_apply] at h3
    show CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (E1.lamP (Glue.toF16 χ) e b) = _
    rw [h2, HXR4Aux.lamF χ e hv hSg ht hsum hb, neg_neg]
  refine ⟨⟨hreal_HP, hreal_of⟩, fun hr => ?_⟩
  have HP := hreal_HP hr
  have hΦ : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ v = 0 →
      ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 :=
    fun γ hγ hγv => (HXR4Aux.phiS_of_orth hirr hcard χ e ht hsum hFS hpos HP hγ hγv).2
  exact ⟨fun γ hγ hγv => HXR4Aux.phiS_of_orth hirr hcard χ e ht hsum hFS hpos HP hγ hγv,
    fun w hw hwv b hb => HXR4Aux.fix_lam χ e hΦ hw hwv b hb⟩
