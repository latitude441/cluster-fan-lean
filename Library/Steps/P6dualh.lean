/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6thaout
public import Library.Steps.P6ori

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6DUALH

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

/-- The map on `n`-chains induced by a vertex map `g`: `[s] ↦ vsign g s · [g s]`. -/
noncomputable def push {B : Type} (Δ : Finset (Finset (CPFVtx B))) (g : CPFVtx B → CPFVtx B) (n : ℤ) :
    F1.Chains Δ n →ₗ[ℤ] F1.Chains Δ n :=
  Matrix.mulVecLin (Matrix.of fun t s : F1.faces Δ n => if s.1.image g = t.1 then P6THAW.vsign g s.1 else 0)

/-- An `n`-cochain read as a function on finite vertex sets: its value on the basis chain of an `n`-face, `0` elsewhere. -/
noncomputable def coch {B : Type} (Δ : Finset (Finset (CPFVtx B))) (n : ℤ) (φ : F1.Cochains Δ n)
    (s : Finset (CPFVtx B)) : ℤ :=
  if h : s ∈ F1.faces Δ n then φ (Pi.single (⟨s, h⟩ : F1.faces Δ n) 1) else 0

/-- Theorem 5.9, second sentence, on the homology and cohomology groups, with the orientation supplied. -/
def DUAL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (e : ℤ), e = (Fintype.card B : ℤ) - 1 →
      -- an orientation exists
      (∃ o : Finset (B →₀ ℝ) → ℤ, P6V.IsTopCycle χ o ∧ (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1)) ∧
      -- and for every orientation:
      ∀ o : Finset (B →₀ ℝ) → ℤ, P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
        ∃ (Φ : F1.cohomology (cpf cs χ) e ≃ₗ[ℤ] F1.homology (cpf cs χ) e)
          (AS : W → (F1.homology (cpf cs χ) e ≃ₗ[ℤ] F1.homology (cpf cs χ) e))
          (ASR : W → (F1.cohomology (cpf cs χ) e ≃ₗ[ℤ] F1.cohomology (cpf cs χ) e)),
          -- uS and uSR act bijectively on the chains
          (∀ (u : W) (R : F16.Refl), Function.Bijective (push (cpf cs χ) (act cs u ∘ Fx χ R) e)) ∧
          -- Φ is induced by the link map of the orientation o
          (∀ φ : LinearMap.ker (F1.cobd (cpf cs χ) e (e + 1)),
            ∃ z : LinearMap.ker (F1.bd (cpf cs χ) e (e - 1)),
              (∀ t : F1.faces (cpf cs χ) e, z.1 t = P6THAW.Phi χ o (coch (cpf cs χ) e φ.1) t.1) ∧
              Φ (Submodule.Quotient.mk φ) = Submodule.Quotient.mk z) ∧
          -- AS u is the action of uS on homology
          (∀ (u : W) (z : LinearMap.ker (F1.bd (cpf cs χ) e (e - 1))),
            ∃ z' : LinearMap.ker (F1.bd (cpf cs χ) e (e - 1)),
              z'.1 = push (cpf cs χ) (act cs u ∘ Fx χ F16.Refl.S) e z.1 ∧
              AS u (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧
          -- ASR u is the action of uSR on cohomology, g·φ = φ ∘ g⁻¹
          (∀ (u : W) (φ : LinearMap.ker (F1.cobd (cpf cs χ) e (e + 1))),
            ∃ φ' : LinearMap.ker (F1.cobd (cpf cs χ) e (e + 1)),
              φ'.1 ∘ₗ push (cpf cs χ) (act cs u ∘ Fx χ F16.Refl.SR) e = φ.1 ∧
              ASR u (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ') ∧
          -- uS Φ = (-1)^n Φ uSR
          (∀ (u : W) (x : F1.cohomology (cpf cs χ) e),
            AS u (Φ x) = (-1 : ℤ) ^ Fintype.card B • Φ (ASR u x))

end P6DUALH

namespace HXP6DUALHAux

open F1 F16 Classical P6DUALH

attribute [local instance] F16.CPFVtx.linearOrder

set_option maxHeartbeats 1000000

noncomputable section

section Signs

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

private def imageEquiv (s : Finset α) (f : α → β) (hf : Set.InjOn f s) : s ≃ s.image f :=
  Equiv.ofBijective (fun a => ⟨f a, Finset.mem_image_of_mem f a.2⟩) ⟨
    fun a b hab => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val hab)),
    fun ⟨_, hb⟩ => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private def invSign (f : α → β) (s : Finset α) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter fun p => p.1 < p.2 ∧ f p.2 < f p.1).card

private theorem invSign_sq (f : α → β) (s : Finset α) : invSign f s * invSign f s = 1 := by
  unfold invSign
  rw [← mul_pow]
  norm_num

private theorem invSign_target (e : β ↪o γ) (f : α → β) (s : Finset α) :
    invSign (e ∘ f) s = invSign f s := by
  simp [invSign]

private theorem invSign_source (e : α ↪o β) (f : β → γ) (s : Finset α) :
    invSign (f ∘ e) s = invSign f (s.image e) := by
  unfold invSign
  congr 1
  apply Finset.card_nbij (Prod.map e e)
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Function.comp_apply] at hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem e hab.1.1, Finset.mem_image_of_mem e hab.1.2⟩,
      e.strictMono hab.2.1, hab.2.2⟩
  · intro p _ q _ hpq
    exact Prod.ext (e.injective (congrArg Prod.fst hpq)) (e.injective (congrArg Prod.snd hpq))
  · rintro ⟨c, d⟩ hcd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hcd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hcd.1.1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hcd.1.2
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      e.lt_iff_lt.mp hcd.2.1, hcd.2.2⟩, rfl⟩

private theorem sign_orderEmb (e : α ↪o β) (s : Finset α) (a : α) :
    F1.sign (s.image e) (e a) = F1.sign s a := by
  unfold F1.sign
  congr 1
  symm
  apply Finset.card_nbij e
  · intro x hx
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e hs, e.strictMono hl⟩
  · exact e.injective.injOn
  · intro y hy
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, e.lt_iff_lt.mp hl⟩, rfl⟩

private theorem image_erase_of_injOn {A B' : Type*} [DecidableEq A] [DecidableEq B']
    {s : Finset A} {f : A → B'} (hf : Set.InjOn f s)
    {a : A} (ha : a ∈ s) : (s.erase a).image f = (s.image f).erase (f a) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
    exact ⟨fun h => hne (hf hx ha h), x, hx, rfl⟩
  · rintro ⟨hne, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hne (congrArg f h), hx⟩, rfl⟩

private theorem invSign_erase {s : Finset α} {f : α → β} (hf : Set.InjOn f s)
    {a : α} (ha : a ∈ s) :
    invSign f s * F1.sign (s.image f) (f a) = F1.sign s a * invSign f (s.erase a) := by
  letI : DecidableEq s := (inferInstance : LinearOrder s).toDecidableEq
  let e := imageEquiv s f hf
  let p : s ↪o α := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  let q : (s.image f) ↪o β := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  let a₀ : s := ⟨a, ha⟩
  have hp : (Finset.univ : Finset s).image p = s := by ext x; simp [p]
  have hq : ((Finset.univ : Finset s).map e.toEmbedding).image q = s.image f := by
    ext x
    rw [Finset.mem_image]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, e.surjective _, rfl⟩⟩
  have hp' : ((Finset.univ : Finset s).erase a₀).image p = s.erase a := by
    rw [Finset.image_erase p.injective, hp]
    rfl
  have hs (t : Finset s) : F4.RelChain.relSign e t = invSign f (t.image p) := by
    change invSign e t = _
    rw [← invSign_target q, ← invSign_source p]
    rfl
  have h := F4.RelChain.relSign_sign e Finset.univ a₀ (Finset.mem_univ _)
  have h₁ := sign_orderEmb p Finset.univ a₀
  have h₂ := sign_orderEmb q (Finset.univ.map e.toEmbedding) (e a₀)
  rw [hp] at h₁
  rw [hq] at h₂
  rw [hs, hs, hp, hp', ← h₁, ← h₂] at h
  exact h

end Signs

/-! ### Face automorphisms and the induced chain maps (reusable: any complex on the parking vertices) -/

section Aut

variable {B : Type} {Δ : Finset (Finset (CPFVtx B))} {g h : CPFVtx B → CPFVtx B} {n m : ℤ}

/-- `g` maps faces to faces, with the face-level inverse `h`. -/
structure FaceAut (Δ : Finset (Finset (CPFVtx B))) (g h : CPFVtx B → CPFVtx B) : Prop where
  map : ∀ s ∈ Δ, s.image g ∈ Δ
  map' : ∀ s ∈ Δ, s.image h ∈ Δ
  left : ∀ s ∈ Δ, (s.image g).image h = s
  right : ∀ s ∈ Δ, (s.image h).image g = s
  down : ∀ s ∈ Δ, ∀ t ⊆ s, t ∈ Δ

theorem FaceAut.injOn (a : FaceAut Δ g h) {s : Finset (CPFVtx B)} (hs : s ∈ Δ) : Set.InjOn g s := by
  apply Finset.card_image_iff.mp
  refine le_antisymm Finset.card_image_le ?_
  calc s.card = ((s.image g).image h).card := by rw [a.left s hs]
    _ ≤ (s.image g).card := Finset.card_image_le

theorem FaceAut.mem_faces (a : FaceAut Δ g h) {s : Finset (CPFVtx B)} (hs : s ∈ faces Δ n) :
    s.image g ∈ faces Δ n := by
  obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp hs
  refine F1.Glue.mem_faces_iff.mpr ⟨a.map s hs, ?_⟩
  rwa [Finset.card_image_of_injOn (a.injOn hs)]

theorem FaceAut.symm (a : FaceAut Δ g h) : FaceAut Δ h g := ⟨a.map', a.map, a.right, a.left, a.down⟩

/-- the image face -/
def img (a : FaceAut Δ g h) (s : faces Δ n) : faces Δ n := ⟨s.1.image g, a.mem_faces s.2⟩

theorem img_img (a : FaceAut Δ g h) (t : faces Δ n) : img a (img a.symm t) = t :=
  Subtype.ext (a.right t.1 (F1.Glue.mem_faces_iff.mp t.2).1)

theorem push_apply_img (a : FaceAut Δ g h) (c : Chains Δ n) (s : faces Δ n) :
    push Δ g n c (img a s) = P6THAW.vsign g s.1 * c s := by
  simp only [push, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single s]
  · rw [if_pos]; rfl
  · intro x _ hx
    rw [if_neg, zero_mul]
    intro hxs
    apply hx
    apply Subtype.ext
    have h1 := a.left x.1 (F1.Glue.mem_faces_iff.mp x.2).1
    have h2 := a.left s.1 (F1.Glue.mem_faces_iff.mp s.2).1
    have h3 : x.1.image g = s.1.image g := by
      change _ = (img a s).1
      convert hxs
    rw [h3, h2] at h1
    exact h1.symm
  · intro hs
    exact absurd (Finset.mem_univ _) hs

theorem vsign_sq (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) : P6THAW.vsign g s * P6THAW.vsign g s = 1 :=
  invSign_sq g s

theorem push_bij (a : FaceAut Δ g h) : Function.Bijective (push Δ g n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext s
    have := push_apply_img a c s
    rw [hc, Pi.zero_apply] at this
    have h2 := congrArg (fun z => P6THAW.vsign g s.1 * z) this
    simp only [mul_zero, ← mul_assoc, vsign_sq, one_mul] at h2
    simpa using h2.symm
  · intro d
    refine ⟨fun s => P6THAW.vsign g s.1 * d (img a s), ?_⟩
    funext t
    have := push_apply_img a (fun s => P6THAW.vsign g s.1 * d (img a s)) (img a.symm t)
    rw [img_img] at this
    rw [this, ← mul_assoc, vsign_sq, one_mul]

theorem push_single (a : FaceAut Δ g h) (s : faces Δ n) :
    push Δ g n (Pi.single s 1) = P6THAW.vsign g s.1 • Pi.single (img a s) 1 := by
  funext t
  obtain ⟨t', rfl⟩ : ∃ t', t = img a t' := ⟨img a.symm t, (img_img a t).symm⟩
  rw [push_apply_img, Pi.smul_apply, smul_eq_mul]
  by_cases hts : t' = s
  · subst hts; rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : img a t' ≠ img a s := by
      intro he
      have := congrArg (img a.symm) he
      rw [show img a.symm (img a t') = t' from img_img a.symm t',
        show img a.symm (img a s) = s from img_img a.symm s] at this
      exact hts this
    rw [Pi.single_eq_of_ne hts, Pi.single_eq_of_ne hne, mul_zero, mul_zero]

theorem bd_single_apply (s : faces Δ m) (t : faces Δ n) :
    bd Δ m n (Pi.single s 1) t = ∑ v ∈ s.1, if s.1.erase v = t.1 then F1.sign s.1 v else 0 := by
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, bdMatrix]

/-- `g` commutes with the boundary. -/
theorem bd_push (a : FaceAut Δ g h) (c : Chains Δ m) :
    bd Δ m n (push Δ g m c) = push Δ g n (bd Δ m n c) := by
  suffices H : bd Δ m n ∘ₗ push Δ g m = push Δ g n ∘ₗ bd Δ m n from LinearMap.congr_fun H c
  refine (Pi.basisFun ℤ (faces Δ m)).ext fun s => ?_
  simp only [LinearMap.comp_apply, Pi.basisFun_apply]
  funext t
  obtain ⟨t', rfl⟩ : ∃ t', t = img a t' := ⟨img a.symm t, (img_img a t).symm⟩
  have hsΔ := (F1.Glue.mem_faces_iff.mp s.2).1
  have htΔ := (F1.Glue.mem_faces_iff.mp t'.2).1
  have hinj := a.injOn hsΔ
  rw [push_apply_img, push_single a, map_smul, Pi.smul_apply, smul_eq_mul, bd_single_apply, bd_single_apply]
  change P6THAW.vsign g s.1 * (∑ w ∈ s.1.image g, if (s.1.image g).erase w = t'.1.image g then F1.sign (s.1.image g) w else 0) = _
  rw [Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have herase : (s.1.image g).erase (g v) = (s.1.erase v).image g := (image_erase_of_injOn hinj hv).symm
  have hmem : s.1.erase v ∈ Δ := a.down _ hsΔ _ (Finset.erase_subset v s.1)
  by_cases hc : s.1.erase v = t'.1
  · rw [if_pos hc, if_pos (by rw [herase, hc])]
    have := invSign_erase hinj hv
    rw [← hc]
    exact this.trans (mul_comm _ _)
  · have hc' : (s.1.image g).erase (g v) ≠ t'.1.image g := by
      intro he
      rw [herase] at he
      apply hc
      have := congrArg (Finset.image h) he
      rwa [a.left _ hmem, a.left _ htΔ] at this
    rw [if_neg hc, if_neg hc', mul_zero, mul_zero]

end Aut

end

end HXP6DUALHAux

namespace HXP6DUALHAux

open F1 F16 Classical P6DUALH

attribute [local instance] F16.CPFVtx.linearOrder

set_option maxHeartbeats 1000000

noncomputable section

/-! ### The reflections and the W-action are face automorphisms of the parking complex -/

section Parking

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem fx_aut (hirr : IsIrreducible M) (R : F16.Refl) :
    F18.IsSimpAut (cpf cs χ) (Fx χ R) ∧ ∀ v ∈ F16.verts (cpf cs χ), Fx χ R (Fx χ R v) = v := by
  cases R
  · have h := F44.JvS.jvS_amb cs hirr χ
    exact ⟨h.1, h.2.2⟩
  · have h := F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)
    exact ⟨h.1, h.2.2⟩

/-- `g = u ∘ R` with face-level inverse `R ∘ u⁻¹`. -/
theorem uR_aut (hirr : IsIrreducible M) (u : W) (R : F16.Refl) :
    FaceAut (cpf cs χ) (act cs u ∘ Fx χ R) (Fx χ R ∘ act cs u⁻¹) := by
  have hcomplex := F16.cpf_isComplex cs χ
  have hsub : ∀ s ∈ cpf cs χ, s ⊆ F16.verts (cpf cs χ) := F16.cpf_face_subset_verts cs χ
  have hfx : ∀ s ∈ cpf cs χ, s.image (Fx χ R) ∈ cpf cs χ := fun s hs =>
    ((fx_aut hirr R (χ := χ)).1.2 s (hsub s hs)).mp hs
  have hact : ∀ (w : W), ∀ s ∈ cpf cs χ, s.image (act cs w) ∈ cpf cs χ := fun w s hs => by
    have := F16.act_mem_cpf cs χ s hs w
    convert this
  have hinv : ∀ (w : W) (v : CPFVtx B), act cs w⁻¹ (act cs w v) = v := fun w v => F18.OptApi.act_inv_act cs w v
  have hinv' : ∀ (w : W) (v : CPFVtx B), act cs w (act cs w⁻¹ v) = v := fun w v => by
    have := hinv w⁻¹ v
    rwa [inv_inv] at this
  have hff : ∀ s ∈ cpf cs χ, ∀ v ∈ s, Fx χ R (Fx χ R v) = v := fun s hs v hv =>
    (fx_aut hirr R (χ := χ)).2 v (hsub s hs hv)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← Finset.image_image]
    exact hact u _ (hfx s hs)
  · intro s hs
    rw [← Finset.image_image]
    exact hfx _ (hact u⁻¹ s hs)
  · intro s hs
    rw [Finset.image_image]
    refine (Finset.image_congr fun v hv => ?_).trans Finset.image_id
    show Fx χ R (act cs u⁻¹ (act cs u (Fx χ R v))) = v
    rw [hinv]
    exact hff s hs v hv
  · intro s hs
    rw [Finset.image_image]
    refine (Finset.image_congr fun v hv => ?_).trans Finset.image_id
    show act cs u (Fx χ R (Fx χ R (act cs u⁻¹ v))) = v
    rw [hff _ (hact u⁻¹ s hs) _ (Finset.mem_image_of_mem _ hv), hinv']
  · intro s hs t ht
    exact hcomplex.2 s hs t ht

theorem face_card_le {s : Finset (CPFVtx B)} (hs : s ∈ cpf cs χ) : s.card ≤ Fintype.card B := by
  letI : Fintype W := Fintype.ofFinite W
  unfold cpf at hs
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hp, -⟩ := Finset.mem_product.mp hp
  exact Finset.card_image_le.trans (F60.gamma_pure cs χ p.1 hp).1

end Parking

/-! ### Cochains as functions on vertex sets -/

section Cochain

variable {B : Type} {Δ : Finset (Finset (CPFVtx B))} {n m : ℤ}

theorem coch_of_mem (φ : Cochains Δ n) (s : faces Δ n) : coch Δ n φ s.1 = φ (Pi.single s 1) := by
  simp [coch, s.2]

theorem cochain_ext {φ ψ : Cochains Δ n} (H : ∀ s : faces Δ n, coch Δ n φ s.1 = coch Δ n ψ s.1) : φ = ψ := by
  refine (Pi.basisFun ℤ (faces Δ n)).ext fun s => ?_
  have := H s
  rw [coch_of_mem, coch_of_mem] at this
  simpa only [Pi.basisFun_apply] using this

/-- the cochain with prescribed values on the faces -/
def ofFun (Δ : Finset (Finset (CPFVtx B))) (n : ℤ) (ψ : Finset (CPFVtx B) → ℤ) : Cochains Δ n :=
  ∑ t : faces Δ n, ψ t.1 • LinearMap.proj t

theorem coch_ofFun (ψ : Finset (CPFVtx B) → ℤ) (s : faces Δ n) : coch Δ n (ofFun Δ n ψ) s.1 = ψ s.1 := by
  rw [coch_of_mem, ofFun, LinearMap.sum_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    simp [Pi.single_eq_of_ne ht]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coch_cobd (hΔ : ∀ s ∈ Δ, ∀ t ⊆ s, t ∈ Δ) (hnm : n + 1 = m) (θ : Cochains Δ n) (s : faces Δ m) :
    coch Δ m (cobd Δ n m θ) s.1 = P6THAW.cob (coch Δ n θ) s.1 := by
  have hmem : ∀ v ∈ s.1, s.1.erase v ∈ faces Δ n := by
    intro v hv
    obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp s.2
    refine F1.Glue.mem_faces_iff.mpr ⟨hΔ _ hs _ (Finset.erase_subset _ _), ?_⟩
    have := Finset.card_erase_add_one hv
    omega
  have hbd : bd Δ m n (Pi.single s 1) =
      ∑ v ∈ s.1.attach, F1.sign s.1 v.1 • (Pi.single (⟨s.1.erase v.1, hmem v.1 v.2⟩ : faces Δ n) 1 : Chains Δ n) := by
    funext t
    rw [bd_single_apply, Finset.sum_apply, ← Finset.sum_attach s.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : s.1.erase v.1 = t.1
    · rw [if_pos h, if_pos (Subtype.ext h.symm), mul_one]
    · rw [if_neg h, if_neg (fun he => h (congrArg Subtype.val he).symm), mul_zero]
  rw [coch_of_mem]
  change θ (bd Δ m n (Pi.single s 1)) = _
  rw [hbd, map_sum, P6THAW.cob]
  rw [← Finset.sum_attach s.1 (fun v => F1.sign s.1 v * coch Δ n θ (s.1.erase v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  exact (coch_of_mem θ ⟨s.1.erase v.1, hmem v.1 v.2⟩).symm

end Cochain

/-! ### The link map is additive -/

section Linear

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem phi_add (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (a b : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) :
    P6THAW.Phi χ o (a + b) s = P6THAW.Phi χ o a s + P6THAW.Phi χ o b s := by
  unfold P6THAW.Phi
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem phi_smul (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (k : ℤ) (a : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) :
    P6THAW.Phi χ o (k • a) s = k * P6THAW.Phi χ o a s := by
  unfold P6THAW.Phi
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem coch_add {Δ : Finset (Finset (CPFVtx B))} {n : ℤ} (φ ψ : Cochains Δ n) : coch Δ n (φ + ψ) = coch Δ n φ + coch Δ n ψ := by
  funext s
  simp only [coch, Pi.add_apply]
  split_ifs <;> simp

theorem coch_smul {Δ : Finset (Finset (CPFVtx B))} {n : ℤ} (k : ℤ) (φ : Cochains Δ n) : coch Δ n (k • φ) = k • coch Δ n φ := by
  funext s
  simp only [coch, Pi.smul_apply]
  split_ifs <;> simp

/-- the link map on cochains of degree `n`, with values in the chains of degree `n` -/
def linkMap (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (Δ : Finset (Finset (CPFVtx B))) (n : ℤ) :
    Cochains Δ n →ₗ[ℤ] Chains Δ n where
  toFun φ t := P6THAW.Phi χ o (coch Δ n φ) t.1
  map_add' φ ψ := by
    funext t
    change P6THAW.Phi χ o (coch Δ n (φ + ψ)) t.1 = P6THAW.Phi χ o (coch Δ n φ) t.1 + P6THAW.Phi χ o (coch Δ n ψ) t.1
    rw [coch_add, phi_add]
  map_smul' k φ := by
    funext t
    change P6THAW.Phi χ o (coch Δ n (k • φ)) t.1 = k * P6THAW.Phi χ o (coch Δ n φ) t.1
    rw [coch_smul, phi_smul]

end Linear

/-! ### Theorem A on the quotient groups -/

theorem dual : P6DUALH.DUAL := by
  intro B W _ _ M _ _ cs hirr hcr hn χ e he
  refine ⟨P6ORI.unitProof_P6ORI B W M cs hirr hcr hn χ, fun o ho hsign => ?_⟩
  obtain ⟨hcyc, hker, honto, hequiv⟩ := P6THAOUT.unitProof_P6THAOUT B W M cs hirr hcr hn χ o ho hsign
  have h2 : (Fintype.card B : ℤ) - 2 = e - 1 := by omega
  rw [h2, ← he] at hcyc honto
  rw [← he] at hker hequiv
  have hΔ : ∀ s ∈ cpf cs χ, ∀ t ⊆ s, t ∈ cpf cs χ := (F16.cpf_isComplex cs χ).2
  -- no faces above the top degree
  have htop : IsEmpty (faces (cpf cs χ) (e + 1)) := by
    refine ⟨fun s => ?_⟩
    obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp s.2
    have := face_card_le hs
    omega
  have hbd0 : bd (cpf cs χ) (e + 1) e = 0 := by
    refine LinearMap.ext fun c => ?_
    have : c = 0 := funext fun x => (htop.false x).elim
    rw [this, map_zero, LinearMap.zero_apply]
  have hcocycle : ∀ φ : Cochains (cpf cs χ) e, φ ∈ LinearMap.ker (cobd (cpf cs χ) e (e + 1)) := by
    intro φ
    rw [LinearMap.mem_ker]
    change φ ∘ₗ bd (cpf cs χ) (e + 1) e = 0
    rw [hbd0, LinearMap.comp_zero]
  have hbdry : (LinearMap.range (bd (cpf cs χ) (e + 1) e)).comap
      (LinearMap.ker (bd (cpf cs χ) e (e - 1))).subtype = ⊥ := by
    rw [hbd0, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  -- the link map
  let f := linkMap χ o (cpf cs χ) e
  have hf : ∀ φ, f φ ∈ LinearMap.ker (bd (cpf cs χ) e (e - 1)) := fun φ =>
    LinearMap.mem_ker.mpr (hcyc (coch (cpf cs χ) e φ))
  have hfzero : ∀ φ, f φ = 0 ↔ φ ∈ LinearMap.range (cobd (cpf cs χ) (e - 1) e) := by
    intro φ
    have h1 : f φ = 0 ↔ ∀ s ∈ faces (cpf cs χ) e, P6THAW.Phi χ o (coch (cpf cs χ) e φ) s = 0 :=
      ⟨fun H s hs => congrFun H ⟨s, hs⟩, fun H => funext fun t => H t.1 t.2⟩
    rw [h1, hker]
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨ofFun _ (e - 1) ψ, cochain_ext fun s => ?_⟩
      rw [coch_cobd hΔ (by omega), hψ s.1 s.2]
      unfold P6THAW.cob
      refine Finset.sum_congr rfl fun v hv => ?_
      have hm : s.1.erase v ∈ faces (cpf cs χ) (e - 1) := by
        obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp s.2
        refine F1.Glue.mem_faces_iff.mpr ⟨hΔ _ hs _ (Finset.erase_subset _ _), ?_⟩
        have := Finset.card_erase_add_one hv
        omega
      rw [coch_ofFun ψ ⟨_, hm⟩]
    · rintro ⟨θ, rfl⟩
      exact ⟨coch (cpf cs χ) (e - 1) θ, fun s hs => coch_cobd hΔ (by omega) θ ⟨s, hs⟩⟩
  have hfonto : ∀ c ∈ LinearMap.ker (bd (cpf cs χ) e (e - 1)), ∃ φ, f φ = c := by
    intro c hc
    let c0 : Finset (CPFVtx B) → ℤ := fun s => if h : s ∈ faces (cpf cs χ) e then c ⟨s, h⟩ else 0
    have hc0 : (fun s : faces (cpf cs χ) e => c0 s.1) = c := funext fun s => by simp [c0, s.2]
    obtain ⟨φ, hφ⟩ := honto c0 (by rw [hc0]; exact LinearMap.mem_ker.mp hc)
    refine ⟨ofFun _ e φ, funext fun t => ?_⟩
    have hz : f (ofFun (cpf cs χ) e φ - ofFun (cpf cs χ) e φ) = 0 := by rw [sub_self, map_zero]
    have hagree : ∀ s ∈ faces (cpf cs χ) e,
        P6THAW.Phi χ o (coch (cpf cs χ) e (ofFun _ e φ)) s = P6THAW.Phi χ o φ s := by
      intro s hs
      have H : ∀ s' ∈ faces (cpf cs χ) e, P6THAW.Phi χ o (coch (cpf cs χ) e (ofFun _ e φ) - φ) s' = 0 := by
        refine (hker _).mpr ⟨0, fun s' hs' => ?_⟩
        rw [Pi.sub_apply, coch_ofFun φ ⟨s', hs'⟩, sub_self]
        simp [P6THAW.cob]
      have := phi_add χ o (coch (cpf cs χ) e (ofFun _ e φ) - φ) φ s
      rw [sub_add_cancel, H s hs, zero_add] at this
      exact this
    change P6THAW.Phi χ o (coch (cpf cs χ) e (ofFun _ e φ)) t.1 = c t
    rw [hagree t.1 t.2, ← hφ t.1 t.2]
    exact congrFun hc0 t
  -- the induced isomorphism
  let Z := LinearMap.ker (bd (cpf cs χ) e (e - 1))
  let BZ := (LinearMap.range (bd (cpf cs χ) (e + 1) e)).comap Z.subtype
  let C := LinearMap.ker (cobd (cpf cs χ) e (e + 1))
  let BC := (LinearMap.range (cobd (cpf cs χ) (e - 1) e)).comap C.subtype
  let F : C →ₗ[ℤ] (Z ⧸ BZ) := BZ.mkQ ∘ₗ (f.codRestrict Z hf) ∘ₗ C.subtype
  have hFker : ∀ φ : C, F φ = 0 ↔ φ ∈ BC := by
    intro φ
    change Submodule.Quotient.mk (⟨f φ.1, hf φ.1⟩ : Z) = (0 : Z ⧸ BZ) ↔ φ.1 ∈ LinearMap.range (cobd (cpf cs χ) (e - 1) e)
    rw [Submodule.Quotient.mk_eq_zero, ← hfzero]
    change (⟨f φ.1, hf φ.1⟩ : Z) ∈ BZ ↔ _
    rw [show BZ = ⊥ from hbdry, Submodule.mem_bot, Submodule.mk_eq_zero]
  have hBC : BC ≤ LinearMap.ker F := fun φ hφ => LinearMap.mem_ker.mpr ((hFker φ).mpr hφ)
  let Φ0 : (C ⧸ BC) →ₗ[ℤ] (Z ⧸ BZ) := BC.liftQ F hBC
  have hΦ0 : Function.Bijective Φ0 := by
    constructor
    · rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot BC F hBC fun φ hφ => (hFker φ).mp (LinearMap.mem_ker.mp hφ)
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective BZ y
      obtain ⟨φ, hφ⟩ := hfonto z.1 z.2
      refine ⟨Submodule.Quotient.mk ⟨φ, hcocycle φ⟩, ?_⟩
      change Submodule.Quotient.mk (⟨f φ, hf φ⟩ : Z) = Submodule.Quotient.mk z
      exact congrArg _ (Subtype.ext hφ)
  let Φ : (C ⧸ BC) ≃ₗ[ℤ] (Z ⧸ BZ) := LinearEquiv.ofBijective Φ0 hΦ0
  -- the actions
  have aut : ∀ (u : W) (R : F16.Refl), FaceAut (cpf cs χ) (act cs u ∘ Fx χ R) (Fx χ R ∘ act cs u⁻¹) :=
    fun u R => uR_aut hirr u R
  let P : ∀ (u : W) (R : F16.Refl) (k : ℤ), Chains (cpf cs χ) k ≃ₗ[ℤ] Chains (cpf cs χ) k :=
    fun u R k => LinearEquiv.ofBijective (push (cpf cs χ) (act cs u ∘ Fx χ R) k) (push_bij (aut u R))
  have hcomm : ∀ (u : W) (R : F16.Refl) (k l : ℤ) (c : Chains (cpf cs χ) k),
      bd (cpf cs χ) k l (P u R k c) = P u R l (bd (cpf cs χ) k l c) := fun u R k l c => bd_push (aut u R) c
  have hZ : ∀ (u : W), ∀ c ∈ Z, P u F16.Refl.S e c ∈ Z := by
    intro u c hc
    rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp hc, map_zero]
  have hZsymm : ∀ (u : W), ∀ c ∈ Z, (P u F16.Refl.S e).symm c ∈ Z := by
    intro u c hc
    rw [LinearMap.mem_ker]
    apply (P u F16.Refl.S (e - 1)).injective
    rw [← hcomm, LinearEquiv.apply_symm_apply, map_zero, LinearMap.mem_ker.mp hc]
  let PZ : W → (Z ≃ₗ[ℤ] Z) := fun u =>
    LinearEquiv.ofLinear ((P u F16.Refl.S e).toLinearMap.restrict (hZ u))
      ((P u F16.Refl.S e).symm.toLinearMap.restrict (hZsymm u))
      (LinearMap.ext fun z => Subtype.ext ((P u F16.Refl.S e).apply_symm_apply z.1))
      (LinearMap.ext fun z => Subtype.ext ((P u F16.Refl.S e).symm_apply_apply z.1))
  have hBZmap : ∀ u, BZ.map (PZ u).toLinearMap = BZ := by
    intro u
    rw [show BZ = ⊥ from hbdry, Submodule.map_bot]
  let AS : W → ((Z ⧸ BZ) ≃ₗ[ℤ] (Z ⧸ BZ)) := fun u => Submodule.Quotient.equiv BZ BZ (PZ u) (hBZmap u)
  let D : W → (Cochains (cpf cs χ) e ≃ₗ[ℤ] Cochains (cpf cs χ) e) := fun u => (P u F16.Refl.SR e).symm.dualMap
  let PC : W → (C ≃ₗ[ℤ] C) := fun u =>
    LinearEquiv.ofLinear ((D u).toLinearMap.restrict fun φ _ => hcocycle _)
      ((D u).symm.toLinearMap.restrict fun φ _ => hcocycle _)
      (LinearMap.ext fun z => Subtype.ext ((D u).apply_symm_apply z.1))
      (LinearMap.ext fun z => Subtype.ext ((D u).symm_apply_apply z.1))
  have hDpush : ∀ (u : W) (φ : Cochains (cpf cs χ) e), (D u φ) ∘ₗ push (cpf cs χ) (act cs u ∘ Fx χ F16.Refl.SR) e = φ := by
    intro u φ
    refine LinearMap.ext fun c => ?_
    change φ ((P u F16.Refl.SR e).symm (P u F16.Refl.SR e c)) = φ c
    rw [LinearEquiv.symm_apply_apply]
  have hBCmap : ∀ u, BC.map (PC u).toLinearMap = BC := by
    intro u
    apply le_antisymm
    · rintro ψ ⟨φ, ⟨θ, hθ⟩, rfl⟩
      refine ⟨(P u F16.Refl.SR (e - 1)).symm.dualMap θ, LinearMap.ext fun c => ?_⟩
      change θ ((P u F16.Refl.SR (e - 1)).symm (bd (cpf cs χ) e (e - 1) c)) =
        φ.1 ((P u F16.Refl.SR e).symm c)
      have hφ : φ.1 = θ ∘ₗ bd (cpf cs χ) e (e - 1) := hθ.symm
      rw [hφ]
      change _ = θ (bd (cpf cs χ) e (e - 1) ((P u F16.Refl.SR e).symm c))
      congr 1
      apply (P u F16.Refl.SR (e - 1)).injective
      rw [LinearEquiv.apply_symm_apply, ← hcomm, LinearEquiv.apply_symm_apply]
    · rintro ψ ⟨θ, hθ⟩
      refine ⟨(PC u).symm ψ, ?_, (PC u).apply_symm_apply ψ⟩
      refine ⟨(P u F16.Refl.SR (e - 1)).dualMap θ, LinearMap.ext fun c => ?_⟩
      change θ (P u F16.Refl.SR (e - 1) (bd (cpf cs χ) e (e - 1) c)) = ψ.1 (P u F16.Refl.SR e c)
      have hψ : ψ.1 = θ ∘ₗ bd (cpf cs χ) e (e - 1) := hθ.symm
      rw [hψ, ← hcomm]
      rfl
  let ASR : W → ((C ⧸ BC) ≃ₗ[ℤ] (C ⧸ BC)) := fun u => Submodule.Quotient.equiv BC BC (PC u) (hBCmap u)
  refine ⟨Φ, AS, ASR, fun u R => push_bij (aut u R), ?_, ?_, ?_, ?_⟩
  · intro φ
    exact ⟨⟨f φ.1, hf φ.1⟩, fun t => rfl, rfl⟩
  · intro u z
    exact ⟨PZ u z, rfl, rfl⟩
  · intro u φ
    exact ⟨PC u φ, hDpush u φ.1, rfl⟩
  · intro u x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective BC x
    change Submodule.Quotient.mk (PZ u ⟨f φ.1, hf φ.1⟩) =
      (-1 : ℤ) ^ Fintype.card B • Submodule.Quotient.mk (⟨f (PC u φ).1, hf _⟩ : Z)
    rw [← Submodule.Quotient.mk_smul]
    refine congrArg _ (Subtype.ext ?_)
    change push (cpf cs χ) (act cs u ∘ Fx χ F16.Refl.S) e (f φ.1) = (-1 : ℤ) ^ Fintype.card B • f (PC u φ).1
    have aR := aut u F16.Refl.SR
    have aS := aut u F16.Refl.S
    have hrel : ∀ s ∈ faces (cpf cs χ) e,
        coch (cpf cs χ) e (PC u φ).1 (s.image (act cs u ∘ Fx χ F16.Refl.SR)) =
          P6THAW.vsign (act cs u ∘ Fx χ F16.Refl.SR) s * coch (cpf cs χ) e φ.1 s := by
      intro s hs
      have h1 := LinearMap.congr_fun (hDpush u φ.1) (Pi.single ⟨s, hs⟩ 1)
      rw [LinearMap.comp_apply, push_single aR, map_smul, smul_eq_mul] at h1
      have h3 := coch_of_mem (PC u φ).1 (img aR ⟨s, hs⟩)
      have h4 := coch_of_mem φ.1 ⟨s, hs⟩
      change coch (cpf cs χ) e (PC u φ).1 (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = _ at h3
      change P6THAW.vsign (act cs u ∘ Fx χ F16.Refl.SR) s * (PC u φ).1 (Pi.single (img aR ⟨s, hs⟩) 1) = _ at h1
      rw [h3, h4, ← h1, ← mul_assoc, vsign_sq, one_mul]
    funext t
    obtain ⟨s, rfl⟩ : ∃ s, t = img aS s := ⟨img aS.symm t, (img_img aS t).symm⟩
    rw [push_apply_img aS, Pi.smul_apply, smul_eq_mul]
    change P6THAW.vsign (act cs u ∘ Fx χ F16.Refl.S) s.1 * P6THAW.Phi χ o (coch (cpf cs χ) e φ.1) s.1 =
      (-1 : ℤ) ^ Fintype.card B *
        P6THAW.Phi χ o (coch (cpf cs χ) e (PC u φ).1) (s.1.image (act cs u ∘ Fx χ F16.Refl.S))
    have key := hequiv u (coch (cpf cs χ) e φ.1) (coch (cpf cs χ) e (PC u φ).1) (fun s hs => by
      convert hrel s hs) s.1 s.2
    have key' : P6THAW.Phi χ o (coch (cpf cs χ) e (PC u φ).1) (s.1.image (act cs u ∘ Fx χ F16.Refl.S)) =
        (-1 : ℤ) ^ Fintype.card B * (P6THAW.vsign (act cs u ∘ Fx χ F16.Refl.S) s.1 *
          P6THAW.Phi χ o (coch (cpf cs χ) e φ.1) s.1) := by
      convert key
    rw [key', ← mul_assoc, ← mul_pow]
    norm_num

end

end HXP6DUALHAux

theorem P6DUALH.unitProof_P6DUALH : P6DUALH.DUAL := by
  exact HXP6DUALHAux.dual
