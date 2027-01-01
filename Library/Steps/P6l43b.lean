/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6ju
public import Library.Steps.P6s3
public import Library.Steps.P6l41a
public import Library.Steps.P6rdg
public import Library.Steps.P6deg
public import Library.Steps.P6s1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6L43B

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The link map on a top cochain `φ`: the sum over the facets `(D, z)` of the coordinate of `φ` on `o[D, z]` times `LK(D, z)`. -/
noncomputable def Phi [Finite W] (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (φ : Finset (CPFVtx B) → ℤ)
    (s : Finset (CPFVtx B)) : ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ D ∈ P6V.clusters χ, ∑ z : W, (o D * P6V.osign χ D z * φ (P6V.cfacet χ D z)) * P6V.LKc χ o D z s

/-- The coboundary of a cochain `ψ` on the ridges, evaluated on a face `s`. -/
noncomputable def cob (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  ∑ v ∈ s, F1.sign s v * ψ (s.erase v)

/-- The sign of the re-sorting of the vertices of `s` under the vertex map `g`. -/
noncomputable def vsign (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

/-- The degree of `F ∈ {S, SR}`: `(-1)` to the number of nodes of the colour of `F` (`S`: `true`; `SR`: `false`). -/
noncomputable def degF (χ : Bicolouring cs) (F : F16.Refl) : ℤ :=
  (-1) ^ (Finset.univ.filter fun j => χ.colour j = (match F with | .S => true | .SR => false)).card

/-- Lemma 4.3 (2), (3) with the bridge between the two joined relations. -/
def UNIT_P6L43B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ),
      P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      -- bridge
      (∀ (C D : Finset (B →₀ ℝ)) (z₁ z₂ : W),
        P6S1.joined χ (P6V.cfacet χ C z₁) (P6V.cfacet χ D z₂) ↔ P6V.joinedAt χ C z₁ D z₂) ∧
      -- (2a)
      (∀ (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)), Phi χ o (cob ψ) s = 0) ∧
      -- (2b)
      (P6V.UNIT_P6S4C → ∀ φ : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => Phi χ o φ s.1) = 0) ∧
      -- (3a)
      (∀ u : W, ∀ D ∈ P6V.clusters χ, ∀ z : W, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        P6V.LKc χ o D (u * z) (s.image (act cs u)) = vsign (act cs u) s * P6V.LKc χ o D z s) ∧
      -- (3b)
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ' (s.image (act cs u)) = vsign (act cs u) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Phi χ o φ' (s.image (act cs u)) = vsign (act cs u) s * Phi χ o φ s) ∧
      -- (3c)
      (∀ F : F16.Refl, ∀ C ∈ P6V.clusters χ, ∀ w : W, ∃ C' ∈ P6V.clusters χ, ∃ w' : W,
        (P6V.cfacet χ C w).image (Fx χ F) = P6V.cfacet χ C' w' ∧
          o C * P6V.osign χ C w * vsign (Fx χ F) (P6V.cfacet χ C w) = degF χ F * (o C' * P6V.osign χ C' w')) ∧
      -- (3d)
      (∀ D ∈ P6V.clusters χ, ∀ z : W, ∀ D' ∈ P6V.clusters χ, ∀ z' : W,
        (P6V.cfacet χ D z).image (Fx χ F16.Refl.SR) = P6V.cfacet χ D' z' →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          vsign (Fx χ F16.Refl.S) s * P6V.LKc χ o D z s =
            degF χ F16.Refl.S * P6V.LKc χ o D' z' (s.image (Fx χ F16.Refl.S))) ∧
      -- (3e)
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ F16.Refl.S) s * Phi χ o φ s))

end P6L43B

namespace HXP6L43BAux

open F1 F16 P6V P6L43B Classical

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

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

private theorem invSign_congr {s : Finset α} {f g : α → β} (h : Set.EqOn f g s) :
    invSign f s = invSign g s := by
  unfold invSign
  congr 2
  exact Finset.filter_congr fun p hp => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    rw [h h₁, h h₂]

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

private def sortPerm (s : Finset α) (f : α → β) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) : Equiv.Perm (Fin n) :=
  ((s.orderIsoOfFin hn).toEquiv.trans (imageEquiv s f hf)).trans
    ((s.image f).orderIsoOfFin ((Finset.card_image_of_injOn hf).trans hn)).symm.toEquiv

private theorem sortPerm_apply (s : Finset α) (f : α → β) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) (i : Fin n) :
    (s.image f).orderEmbOfFin ((Finset.card_image_of_injOn hf).trans hn) (sortPerm s f hf hn i) =
      f (s.orderEmbOfFin hn i) := by
  let h : (s.image f).card = n := (Finset.card_image_of_injOn hf).trans hn
  change (↑((s.image f).orderIsoOfFin h (((s.image f).orderIsoOfFin h).symm
    (imageEquiv s f hf (s.orderIsoOfFin hn i)))) : β) = _
  rw [OrderIso.apply_symm_apply]
  rfl

private theorem permSign_fin {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign p = Equiv.Perm.signAux p := by
  change Equiv.Perm.signAux3 p Finset.mem_univ = _
  have h (t : Multiset (Fin n)) : ∀ (ht : ∀ x, x ∈ t),
      Equiv.Perm.signAux3 p ht = Equiv.Perm.signAux p := by
    induction t using Quotient.inductionOn with
    | _ l =>
      intro ht
      change Equiv.Perm.signAux2 l p = _
      simpa using (Equiv.Perm.signAux_eq_signAux2 l p (Equiv.refl _) (fun i _ => ht i)).symm
  exact h _ _

private theorem invSign_eq_perm (s : Finset α) (f : α → β) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) : invSign f s = (Equiv.Perm.sign (sortPerm s f hf hn) : ℤ) := by
  let p := sortPerm s f hf hn
  let e := s.orderEmbOfFin hn
  have hmem (i : Fin n) : e i ∈ s := Finset.orderEmbOfFin_mem s hn i
  have hlt (i j : Fin n) : p i ≤ p j ↔ f (e i) ≤ f (e j) := by
    rw [← sortPerm_apply s f hf hn i, ← sortPerm_apply s f hf hn j]
    exact ((s.image f).orderEmbOfFin _).le_iff_le.symm
  let a := (Equiv.Perm.finPairsLT n).filter (fun x => p x.1 ≤ p x.2)
  have hc : a.card = ((s ×ˢ s).filter fun x => x.1 < x.2 ∧ f x.2 < f x.1).card := by
    apply Finset.card_nbij (fun (x : Σ _ : Fin n, Fin n) => (e x.2, e x.1))
    · rintro ⟨i, j⟩ hx
      have hx' : j < i ∧ p i ≤ p j := by simpa [a, Equiv.Perm.mem_finPairsLT] using hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem _, hmem _⟩,
        e.strictMono hx'.1, lt_of_le_of_ne ((hlt i j).mp hx'.2)
          (fun h => hx'.1.ne (e.injective (hf (hmem i) (hmem j) h)).symm)⟩
    · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
      have hi := e.injective (congrArg Prod.snd h)
      have hj := e.injective (congrArg Prod.fst h)
      change i = i' at hi
      change j = j' at hj
      subst i'
      subst j'
      rfl
    · rintro ⟨x, y⟩ hx
      obtain ⟨hh, hxy, hyx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hh
      obtain ⟨i, hi⟩ := (s.orderIsoOfFin hn).surjective ⟨x, hx⟩
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin hn).surjective ⟨y, hy⟩
      have hi' : e i = x := congrArg Subtype.val hi
      have hj' : e j = y := congrArg Subtype.val hj
      refine ⟨⟨j, i⟩, ?_, Prod.ext hi' hj'⟩
      simp only [a, Finset.mem_coe, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
      rw [hlt, hi', hj']
      exact ⟨e.lt_iff_lt.mp (hi'.symm ▸ hj'.symm ▸ hxy), hyx.le⟩
  change invSign f s = (Equiv.Perm.sign p : ℤ)
  rw [permSign_fin, Equiv.Perm.signAux, ← Finset.prod_filter, Finset.prod_const]
  change invSign f s = ((-1 : ℤˣ) ^ a.card : ℤ)
  simp [invSign, hc]

private theorem invSign_comp_order {s : Finset α} {f : α → β} {g : β → γ}
    (hf : Set.InjOn f s) (hg : Set.InjOn g (s.image f)) :
    invSign (g ∘ f) s = invSign f s * invSign g (s.image f) := by
  have hgf : Set.InjOn (g ∘ f) s :=
    fun _ ha _ hb h => hf ha hb (hg (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) h)
  let n := s.card
  have ht : (s.image f).card = n := Finset.card_image_of_injOn hf
  rw [invSign_eq_perm _ _ hgf (rfl : s.card = n), invSign_eq_perm _ _ hf (rfl : s.card = n),
    invSign_eq_perm _ _ hg ht]
  have he : sortPerm s (g ∘ f) hgf (rfl : s.card = n) =
      (sortPerm s f hf (rfl : s.card = n)).trans (sortPerm (s.image f) g hg ht) := by
    apply Equiv.ext
    intro i
    apply ((s.image (g ∘ f)).orderEmbOfFin ((Finset.card_image_of_injOn hgf).trans rfl)).injective
    rw [sortPerm_apply, Equiv.trans_apply]
    have hh : (s.image (g ∘ f)).orderEmbOfFin ((Finset.card_image_of_injOn hgf).trans rfl) =
        ((s.image f).image g).orderEmbOfFin ((Finset.card_image_of_injOn hg).trans ht) := by
      congr 1
      exact Finset.image_image.symm
    rw [hh, sortPerm_apply, sortPerm_apply]
    rfl
  rw [he, Equiv.Perm.sign_trans, Units.val_mul, mul_comm]

private theorem invSign_comp [DecidableEq β] {s : Finset α} {f : α → β} {g : β → γ}
    (hf : Set.InjOn f s) (hg : Set.InjOn g (s.image f)) :
    invSign (g ∘ f) s = invSign f s * invSign g (s.image f) := by
  have h : @Finset.image _ _ (inferInstance : LinearOrder β).toDecidableEq f s = s.image f := by
    ext b
    simp only [Finset.mem_image]
  have hh := invSign_comp_order hf (h.symm ▸ hg)
  rwa [h] at hh

private theorem image_order_list [DecidableEq α] (s : Finset α) {n : ℕ} (hn : s.card = n) :
    Finset.univ.image (s.orderEmbOfFin hn) = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.orderEmbOfFin_mem s hn i
  · rw [Finset.card_image_of_injective _ (s.orderEmbOfFin hn).injective, Finset.card_univ, Fintype.card_fin, hn]

end Signs

section Facets

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem bridge (C D : Finset (B →₀ ℝ)) (w z : W) :
    P6S1.joined χ (cfacet χ C w) (cfacet χ D z) ↔ joinedAt χ C w D z := by
  constructor
  · intro h b hb a ha
    exact h (vtx χ w b) (Finset.mem_image_of_mem _ hb) (vtx χ z a) (Finset.mem_image_of_mem _ ha)
  · intro h vb hvb va hva
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hva
    exact h b hb a ha

private theorem vtx_inj (z : W) : Function.Injective (vtx χ z) :=
  fun _ _ h => congrArg CPFVtx.root h

private theorem cfacet_root (C : Finset (B →₀ ℝ)) (z : W) :
    (cfacet χ C z).image CPFVtx.root = C := by
  simp [cfacet, Finset.image_image, Function.comp_def, vtx]

private theorem cfacet_card (C : Finset (B →₀ ℝ)) (z : W) :
    (cfacet χ C z).card = C.card := Finset.card_image_of_injective _ (vtx_inj z)

private theorem cluster_iff {C : Finset (B →₀ ℝ)} :
    C ∈ clusters χ ↔ C ∈ gammaC χ ∧ C.card = Fintype.card B := by
  change (C ∈ F1.facets (gammaC χ)) ↔ _
  constructor
  · intro hC
    exact ⟨(F1.Glue.mem_facets_iff.mp hC).1, HXP6S3Aux.card_of_mem_clusters hC⟩
  · rintro ⟨hC, hc⟩
    apply F1.Glue.mem_facets_iff.mpr
    refine ⟨hC, fun D hD hsub => ?_⟩
    exact Finset.eq_of_subset_of_card_le hsub (hc ▸ (F60.gamma_pure cs χ D hD).1)

private theorem cpf_iff {s : Finset (CPFVtx B)} :
    s ∈ cpf cs χ ↔ ∃ C ∈ gammaC χ, ∃ z : W, cfacet χ C z = s := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨C, hC, w, hw⟩
    refine ⟨C, hC, w * (χ.prod false)⁻¹, ?_⟩
    ext v
    simpa [cfacet, Finset.mem_image, vtx, lpt, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply] using (hw v).symm
  · rintro ⟨C, hC, z, rfl⟩
    refine ⟨C, hC, z * χ.prod false, fun v => ?_⟩
    simp [cfacet, Finset.mem_image, vtx, lpt, F16.Glue.geometricRepresentation_mul_apply]

private theorem cfacet_mem_top {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (z : W) :
    cfacet χ C z ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  rw [F1.Glue.mem_faces_iff, cfacet_card, (cluster_iff.mp hC).2]
  exact ⟨cpf_iff.mpr ⟨C, (cluster_iff.mp hC).1, z, rfl⟩, by omega⟩

private theorem top_cfacet {s : Finset (CPFVtx B)}
    (hs : s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    ∃ C ∈ clusters χ, ∃ z : W, cfacet χ C z = s := by
  obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp hs
  obtain ⟨C, hC, z, rfl⟩ := cpf_iff.mp hs
  rw [cfacet_card] at hc
  exact ⟨C, cluster_iff.mpr ⟨hC, by omega⟩, z, rfl⟩

private theorem cfacet_mem_facets {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (z : W) :
    cfacet χ C z ∈ facets (cpf cs χ) := by
  refine F1.Glue.mem_facets_iff.mpr ⟨(F1.Glue.mem_faces_iff.mp (cfacet_mem_top hC z)).1, ?_⟩
  intro s hs hsub
  obtain ⟨D, hD, w, rfl⟩ := cpf_iff.mp hs
  apply Finset.eq_of_subset_of_card_le hsub
  rw [cfacet_card, cfacet_card, (cluster_iff.mp hC).2]
  exact (F60.gamma_pure cs χ D hD).1

private theorem cfacet_inj (hirr : IsIrreducible M) {C D : Finset (B →₀ ℝ)} {w z : W}
    (hC : C ∈ clusters χ) (h : cfacet χ C w = cfacet χ D z) : C = D ∧ w = z := by
  have hCD : C = D := by simpa only [cfacet_root] using congrArg (fun s => s.image CPFVtx.root) h
  subst D
  refine ⟨rfl, HXP6JUAux.eq_of_action_on_cluster hirr hC fun a ha => ?_⟩
  have hmem : vtx χ w a ∈ cfacet χ C z := h ▸ Finset.mem_image_of_mem _ ha
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
  have hba : b = a := congrArg CPFVtx.root hb
  subst b
  exact (congrArg CPFVtx.pt hb).symm

private theorem act_vtx (u w : W) (a : B →₀ ℝ) : act cs u (vtx χ w a) = vtx χ (u * w) a := by
  simp [act, vtx, F16.Glue.geometricRepresentation_mul_apply]

private theorem act_cfacet (u : W) (C : Finset (B →₀ ℝ)) (w : W) :
    (cfacet χ C w).image (act cs u) = cfacet χ C (u * w) := by
  simp [cfacet, Finset.image_image, Function.comp_def, act_vtx]

private theorem act_vertex_injective (u : W) : Function.Injective (act cs u) :=
  (show Function.LeftInverse (act cs u⁻¹) (act cs u) from F18.OptApi.act_inv_act cs u).injective

private theorem osign_act (u : W) (C : Finset (B →₀ ℝ)) (w : W) :
    osign χ C (u * w) = osign χ C w * vsign (act cs u) (cfacet χ C w) := by
  change invSign (vtx χ (u * w)) C = invSign (vtx χ w) C * invSign (act cs u) (C.image (vtx χ w))
  rw [← invSign_comp (vtx_inj w).injOn (act_vertex_injective u).injOn]
  exact invSign_congr (fun _ _ => (act_vtx u w _).symm)

private theorem partner_exists (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) :
    ∃ ρ : W, Partner χ C D ρ :=
  (P6V.unitProof_P6S3 B W M cs hirr hcr χ).1 C hC D hD

private theorem lk_sheet (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ : W}
    (hρ : Partner χ C D ρ) (z : W) (s : Finset (CPFVtx B)) :
    letI : Fintype W := Fintype.ofFinite W
    (∑ q ∈ (Finset.univ : Finset W).filter (fun q => Partner χ C D q),
      if cfacet χ C (z * q⁻¹) = s then o C * osign χ C (z * q⁻¹) else 0) =
      if cfacet χ C (z * ρ⁻¹) = s then o C * osign χ C (z * ρ⁻¹) else 0 := by
  letI : Fintype W := Fintype.ofFinite W
  have hsing : (Finset.univ : Finset W).filter (fun q => Partner χ C D q) = {ρ} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hq => HXP6JUAux.partner_unique hirr hC hD hq hρ, fun h => h.symm ▸ hρ⟩
  rw [hsing, Finset.sum_singleton]

private theorem lk_at (hirr : IsIrreducible M) (hcr : IsCryst M) (o : Finset (B →₀ ℝ) → ℤ)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (w z : W) :
    LKc χ o D z (cfacet χ C w) =
      if joinedAt χ C w D z then o C * osign χ C w else 0 := by
  classical
  unfold LKc
  rw [Finset.sum_eq_single_of_mem C hC]
  · obtain ⟨ρ, hρ⟩ := partner_exists hirr hcr hC hD
    rw [lk_sheet hirr o hC hD hρ]
    have h : joinedAt χ C w D z ↔ z * ρ⁻¹ = w := by
      rw [HXP6JUAux.joinedAt_iff_partner]
      constructor
      · intro hw
        have he := HXP6JUAux.partner_unique hirr hC hD hw hρ
        rw [← he, mul_inv_rev]
        group
      · intro hw
        rw [← hw, mul_inv_rev]
        simpa [mul_assoc] using hρ
    rw [h]
    by_cases he : z * ρ⁻¹ = w
    · simp [he]
    · have hn : cfacet χ C (z * ρ⁻¹) ≠ cfacet χ C w := fun hh => he (cfacet_inj hirr hC hh).2
      simp [he, hn]
  · intro E hE hne
    apply Finset.sum_eq_zero
    intro ρ _
    have hn : cfacet χ E (z * ρ⁻¹) ≠ cfacet χ C w := fun h => hne (cfacet_inj hirr hE h).1
    simp [hn]

private theorem lk_act (hirr : IsIrreducible M) (hcr : IsCryst M) (o : Finset (B →₀ ℝ) → ℤ)
    (u : W) {D : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (z : W) {s : Finset (CPFVtx B)}
    (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    LKc χ o D (u * z) (s.image (act cs u)) = vsign (act cs u) s * LKc χ o D z s := by
  obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
  rw [act_cfacet, lk_at hirr hcr o hC hD, lk_at hirr hcr o hC hD]
  have hj : joinedAt χ C (u * w) D (u * z) ↔ joinedAt χ C w D z := by
    simp only [HXP6JUAux.joinedAt_iff_partner, mul_inv_rev]
    congr 1
    group
  rw [hj]
  split_ifs
  · rw [osign_act]; ring
  · simp

private theorem phi_act (hirr : IsIrreducible M) (hcr : IsCryst M) (o : Finset (B →₀ ℝ) → ℤ)
    (u : W) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ' (s.image (act cs u)) = vsign (act cs u) s * φ s)
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    Phi χ o φ' (s.image (act cs u)) = vsign (act cs u) s * Phi χ o φ s := by
  classical
  unfold Phi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  rw [← (Equiv.mulLeft u).sum_comp, Finset.mul_sum] <;> try simp only [Finset.coe_univ, Set.subset_univ]
  apply Finset.sum_congr rfl
  intro z _
  change (o D * osign χ D (u * z) * φ' (cfacet χ D (u * z))) *
      LKc χ o D (u * z) (s.image (act cs u)) = _
  rw [lk_act hirr hcr o u hD z hs, ← act_cfacet u D z, hφ _ (cfacet_mem_top hD z), osign_act]
  have hsq : vsign (act cs u) (cfacet χ D z) * vsign (act cs u) (cfacet χ D z) = 1 := invSign_sq _ _
  calc
    _ = (vsign (act cs u) (cfacet χ D z) * vsign (act cs u) (cfacet χ D z)) *
        (vsign (act cs u) s * ((o D * osign χ D z * φ (cfacet χ D z)) * LKc χ o D z s)) := by ring
    _ = _ := by rw [hsq, one_mul]

private theorem phi_cycle (hirr : IsIrreducible M) (hcr : IsCryst M) {o : Finset (B →₀ ℝ) → ℤ}
    (ho : IsTopCycle χ o) (hlink : UNIT_P6S4C) (φ : Finset (CPFVtx B) → ℤ) :
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
      (fun s => Phi χ o φ s.1) = 0 := by
  letI : Fintype W := Fintype.ofFinite W
  have hφ : (fun s : faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => Phi χ o φ s.1) =
      ∑ D ∈ clusters χ, ∑ z : W, (o D * osign χ D z * φ (cfacet χ D z)) •
        (fun s : faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => LKc χ o D z s.1) := by
    funext s
    simp only [Phi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hφ]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun z _ => ?_
  rw [hlink B W M cs hirr hcr χ o ho D hD, smul_zero]

section Ridges

private theorem exists_erase {α : Type*} [DecidableEq α] {s r : Finset α}
    (hr : r ⊆ s) (hc : r.card + 1 = s.card) : ∃ a ∈ s, s.erase a = r := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (s \ r).card = 1 by
    rw [Finset.card_sdiff_of_subset hr]; omega)
  have has : a ∈ s \ r := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.mp has).1, ?_⟩
  apply Finset.eq_of_subset_of_card_le (s := r) (t := s.erase a) ?_ ?_ |>.symm
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp has).2 (he ▸ hx), hr hx⟩
  · have he := Finset.card_erase_add_one (Finset.mem_sdiff.mp has).1
    omega

private theorem sum_erase_coeff {α : Type*} [LinearOrder α] [DecidableEq α] {s r : Finset α} {a : α}
    (ha : a ∈ s) (he : s.erase a = r) :
    (∑ b ∈ s, if s.erase b = r then F1.sign s b else 0) = F1.sign s a := by
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [he]
  · intro b _ hba
    have hn : s.erase b ≠ r := by
      intro hh
      have hm : a ∈ s.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
      rw [hh, ← he] at hm
      exact Finset.notMem_erase a s hm
    simp [hn]

private theorem ridge_labels_card {E : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ)
    (hcard : E.card + 1 = Fintype.card B) :
    ((clusters χ).filter fun C => E ⊆ C).card = 2 := by
  have he : (clusters χ).filter (fun C => E ⊆ C) =
      (gammaC χ).filter (fun C => E ⊆ C ∧ C.card = Fintype.card B) := by
    ext C
    simp only [Finset.mem_filter, cluster_iff]
    tauto
  rw [he]
  have h := F60.gamma_ridge2 cs χ E hE hcard
  convert h using 2 <;> ext C <;> simp only [Finset.mem_filter]

private theorem ridge_labels {E D D' : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ)
    (hcard : E.card + 1 = Fintype.card B) (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ)
    (hne : D ≠ D') (hED : E ⊆ D) (hED' : E ⊆ D') :
    (clusters χ).filter (fun C => E ⊆ C) = {D, D'} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact Finset.mem_filter.mpr ⟨hD, hED⟩
    · rw [Finset.mem_singleton] at hC
      subst C
      exact Finset.mem_filter.mpr ⟨hD', hED'⟩
  · rw [ridge_labels_card hE hcard, Finset.card_pair hne]

private theorem ridge_clusters {E : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ)
    (hcard : E.card + 1 = Fintype.card B) :
    ∃ D ∈ clusters χ, ∃ D' ∈ clusters χ, D ≠ D' ∧ D ∩ D' = E := by
  obtain ⟨D, D', hne, hpair⟩ := Finset.card_eq_two.mp (ridge_labels_card hE hcard)
  have hD : D ∈ (clusters χ).filter (fun C => E ⊆ C) := by rw [hpair]; simp
  have hD' : D' ∈ (clusters χ).filter (fun C => E ⊆ C) := by rw [hpair]; simp
  obtain ⟨hD, hED⟩ := Finset.mem_filter.mp hD
  obtain ⟨hD', hED'⟩ := Finset.mem_filter.mp hD'
  refine ⟨D, hD, D', hD', hne, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_inter hED hED')
  have hlt : (D ∩ D').card < Fintype.card B := by
    rw [← (cluster_iff.mp hD).2]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    intro h
    apply hne
    apply Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_right)
    rw [(cluster_iff.mp hD).2, (cluster_iff.mp hD').2]
  omega

private theorem cluster_faces : faces (gammaC χ) ((Fintype.card B : ℤ) - 1) = clusters χ := by
  ext C
  rw [F1.Glue.mem_faces_iff, cluster_iff]
  exact and_congr_right fun _ => ⟨fun h => by omega, fun h => by omega⟩

private theorem ridge_opposite {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    {E D D' : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ) (hcard : E.card + 1 = Fintype.card B)
    (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ) (hne : D ≠ D')
    {a a' : B →₀ ℝ} (ha : a ∈ D) (ha' : a' ∈ D') (he : D.erase a = E) (he' : D'.erase a' = E) :
    o D * F1.sign D a + o D' * F1.sign D' a' = 0 := by
  have hmem : E ∈ faces (gammaC χ) ((Fintype.card B : ℤ) - 2) :=
    F1.Glue.mem_faces_iff.mpr ⟨hE, by omega⟩
  have ht := congrFun ho (⟨E, hmem⟩ : faces (gammaC χ) ((Fintype.card B : ℤ) - 2))
  rw [F1.Bridge.bd_apply'] at ht
  simp only [F1.bdMatrix, Pi.zero_apply] at ht
  let term (d : DecidableEq (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) : ℤ :=
    letI := d
    (∑ b ∈ C, if C.erase b = E then F1.sign C b else 0) * o C
  let f := term inferInstance
  have hsum : ∑ C ∈ clusters χ, f C = 0 := by
    rw [← cluster_faces, Finset.sum_subtype _ (fun _ => Iff.rfl) f]
    have hh : ∑ x : faces (gammaC χ) ((Fintype.card B : ℤ) - 1),
        term (P6V.rootOrder B).toDecidableEq x.1 = 0 := ht
    rw [show (P6V.rootOrder B).toDecidableEq = (inferInstance : DecidableEq (B →₀ ℝ)) from Subsingleton.elim _ _] at hh
    exact hh
  have hfilter : (∑ C ∈ (clusters χ).filter (fun C => E ⊆ C), f C) = ∑ C ∈ clusters χ, f C := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hnot
    have hn : ¬ E ⊆ C := fun h => hnot (Finset.mem_filter.mpr ⟨hC, h⟩)
    have hz : (∑ b ∈ C, if C.erase b = E then F1.sign C b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      exact if_neg (fun (h : C.erase b = E) => hn (h ▸ Finset.erase_subset b C))
    simp [f, term, hz]
  rw [← hfilter, ridge_labels hE hcard hD hD' hne
    (he ▸ Finset.erase_subset a D) (he' ▸ Finset.erase_subset a' D'), Finset.sum_pair hne] at hsum
  simpa only [f, term, sum_erase_coeff ha he, sum_erase_coeff ha' he', mul_comm (F1.sign D a),
    mul_comm (F1.sign D' a')] using hsum

private theorem ridge_reflection {D E : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ)
    {a : B →₀ ℝ} (ha : a ∈ D) (he : D.erase a = E) :
    ∃ t : W, cs.IsReflection t ∧ ∀ u : W,
      (∀ b ∈ E, CoxeterSystem.geometricRepresentation cs u (lpt χ b) = lpt χ b) ↔ u = 1 ∨ u = t := by
  obtain ⟨t₀, htr, hfix⟩ := (F60.cluster_stab cs χ D (cluster_iff.mp hD).1 (cluster_iff.mp hD).2).2 a ha
  let k := χ.prod false
  let t := k * t₀ * k⁻¹
  have ht : cs.IsReflection t := by
    obtain ⟨w, i, h⟩ := htr
    refine ⟨k * w, i, ?_⟩
    change k * t₀ * k⁻¹ = _
    rw [h]
    group
  refine ⟨t, ht, fun u => ?_⟩
  have hErase (d : DecidableEq (B →₀ ℝ)) : @Finset.erase _ d D a = E := by
    convert he using 2
  have hfix' := hfix (k⁻¹ * u * k)
  rw [hErase] at hfix'
  have htransport : (∀ b ∈ E, CoxeterSystem.geometricRepresentation cs u (lpt χ b) = lpt χ b) ↔
      ∀ b ∈ E, CoxeterSystem.geometricRepresentation cs (k⁻¹ * u * k) (xv χ b) = xv χ b := by
    apply forall_congr'
    intro b
    apply forall_congr'
    intro _
    unfold lpt
    change CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs k (xv χ b)) =
      CoxeterSystem.geometricRepresentation cs k (xv χ b) ↔ _
    simp only [F16.Glue.geometricRepresentation_mul_apply]
    constructor
    · intro hb
      rw [hb, F16.Glue.geometricRepresentation_inv_apply_apply]
    · intro hb
      have hh := congrArg (CoxeterSystem.geometricRepresentation cs k) hb
      rwa [F16.Glue.geometricRepresentation_apply_inv_apply] at hh
  rw [htransport, hfix']
  constructor
  · rintro (h | h)
    · left
      calc
        u = k * (k⁻¹ * u * k) * k⁻¹ := by group
        _ = 1 := by rw [h]; group
    · right
      calc
        u = k * (k⁻¹ * u * k) * k⁻¹ := by group
        _ = t := by rw [h]
  · rintro (rfl | rfl)
    · left; group
    · right; dsimp [t]; group

private theorem cfacet_subset {E D : Finset (B →₀ ℝ)} {z w : W} :
    cfacet χ E z ⊆ cfacet χ D w ↔ E ⊆ D ∧ Set.EqOn (vtx χ z) (vtx χ w) E := by
  constructor
  · intro h
    have h' (a : B →₀ ℝ) (ha : a ∈ E) : a ∈ D ∧ vtx χ z a = vtx χ w a := by
      obtain ⟨b, hb, hv⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem (vtx χ z) ha))
      have hba : b = a := congrArg CPFVtx.root hv
      subst b
      exact ⟨hb, hv.symm⟩
    exact ⟨fun {_} ha => (h' _ ha).1, fun _ ha => (h' _ ha).2⟩
  · rintro ⟨hsub, heq⟩ v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    rw [heq ha]
    exact Finset.mem_image_of_mem _ (hsub ha)

private theorem ridge_sheets {E : Finset (B →₀ ℝ)} {t : W}
    (hf : ∀ u : W, (∀ b ∈ E, CoxeterSystem.geometricRepresentation cs u (lpt χ b) = lpt χ b) ↔
      u = 1 ∨ u = t) (z w : W) : Set.EqOn (vtx χ z) (vtx χ w) E ↔ w = z ∨ w = z * t := by
  have hsub : Set.EqOn (vtx χ z) (vtx χ w) E ↔
      ∀ b ∈ E, CoxeterSystem.geometricRepresentation cs (z⁻¹ * w) (lpt χ b) = lpt χ b := by
    constructor
    · intro h b hb
      have he := congrArg CPFVtx.pt (h hb)
      change CoxeterSystem.geometricRepresentation cs z (lpt χ b) =
        CoxeterSystem.geometricRepresentation cs w (lpt χ b) at he
      rw [F16.Glue.geometricRepresentation_mul_apply, ← he, F16.Glue.geometricRepresentation_inv_apply_apply]
    · intro h b hb
      have he := congrArg (CoxeterSystem.geometricRepresentation cs z) (h b hb)
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply] at he
      change CPFVtx.mk b _ = CPFVtx.mk b _
      rw [he]
  rw [hsub, hf]
  constructor
  · rintro (h | h)
    · left; rw [← mul_inv_cancel_left z w, h, mul_one]
    · right; rw [← mul_inv_cancel_left z w, h]
  · rintro (rfl | rfl) <;> simp

private theorem lk_ridge_pair (hirr : IsIrreducible M) (hcr : IsCryst M) (o : Finset (B →₀ ℝ) → ℤ)
    {D D' : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ)
    {r : B →₀ ℝ} (hw : IsWall χ D D' r) {t : W} (ht : IsRootReflection cs r t)
    (z : W) (s : Finset (CPFVtx B)) :
    LKc χ o D z s + LKc χ o D (z * t) s = LKc χ o D' z s + LKc χ o D' (z * t) s := by
  have hti : t⁻¹ = t := (show cs.IsReflection t from by obtain ⟨w, i, _, h⟩ := ht; exact ⟨w, i, h⟩).inv
  have htt : t * t = 1 := by
    calc
      t * t = t * t⁻¹ := congrArg (t * ·) hti.symm
      _ = 1 := mul_inv_cancel t
  unfold LKc
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨ρ, hρ⟩ := partner_exists hirr hcr hC hD
  obtain ⟨ρ', hρ'⟩ := partner_exists hirr hcr hC hD'
  have hc := (P6L41A.unitProof_P6L41A B W M cs hirr hcr χ C hC D hD D' hD' r hw ρ ρ' hρ hρ').2
  have hh : ρ' = ρ ∨ ρ' = ρ * t := by
    rcases hc with h | h
    · exact Or.inl (inv_mul_eq_one.mp h).symm
    · have hu := ((F16.Glue.rootReflection_bijective cs).1 r hw.2.2.1).unique h ht
      exact Or.inr (by rw [← hu, mul_inv_cancel_left])
  rw [lk_sheet hirr o hC hD hρ, lk_sheet hirr o hC hD hρ,
    lk_sheet hirr o hC hD' hρ', lk_sheet hirr o hC hD' hρ']
  rcases hh with h | h
  · simp only [h]
  · rw [h, mul_inv_rev, hti, ← mul_assoc z t ρ⁻¹, ← mul_assoc (z * t) t ρ⁻¹, mul_assoc z t t, htt, mul_one, add_comm]

private theorem cob_at_ridge (hirr : IsIrreducible M) (hcr : IsCryst M)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    {E : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ) (hcard : E.card + 1 = Fintype.card B)
    (z : W) (s : Finset (CPFVtx B)) :
    Phi χ o (cob (fun r => if r = cfacet χ E z then 1 else 0)) s = 0 := by
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨D, hD, D', hD', hne, hDD⟩ := ridge_clusters hE hcard
  have hED : E ⊆ D := hDD ▸ Finset.inter_subset_left
  have hED' : E ⊆ D' := hDD ▸ Finset.inter_subset_right
  obtain ⟨a, ha, he⟩ := exists_erase hED (hcard.trans (cluster_iff.mp hD).2.symm)
  obtain ⟨a', ha', he'⟩ := exists_erase hED' (hcard.trans (cluster_iff.mp hD').2.symm)
  obtain ⟨t, ht, hfix⟩ := ridge_reflection hD ha he
  obtain ⟨r, ⟨hr, hrt⟩, _⟩ := (F16.Glue.rootReflection_bijective cs).2 t ht
  have hmember (b : B →₀ ℝ) : b ∈ E ↔ b ∈ D ∧ b ∈ D' := by
    rw [← hDD, Finset.mem_inter]
  have hInter (d : DecidableEq (B →₀ ℝ)) : (letI := d; D ∩ D') = E := by
    ext b
    exact (@Finset.mem_inter _ d b D D').trans (hmember b).symm
  have hw : IsWall χ D D' r := by
    refine ⟨hne, by rw [hInter, hcard, (cluster_iff.mp hD).2], hr, ?_⟩
    rw [hInter]
    intro b hb
    have hh := (hfix t).mpr (Or.inr rfl) b hb
    rw [F73.RootApi.rootRefl_eq_of_isRootReflection cs hrt] at hh
    rw [F16.Glue.geometricForm_comm]
    exact (F73.RootApi.rootRefl_fix_iff cs (F73.RootApi.mem_positiveRoots_iff cs _ |>.mp hr).1 _).mp hh
  have hzt : z ≠ z * t := fun h => (F60.StabFacAux.isReflection_ne_one cs ht)
    (mul_left_cancel (show z * t = z * 1 by simpa using h.symm))
  have hzEq (w : W) (hz : w = z ∨ w = z * t) : Set.EqOn (vtx χ z) (vtx χ w) E :=
    (ridge_sheets hfix z w).mpr hz
  let δ (r : Finset (CPFVtx B)) : ℤ := if r = cfacet χ E z then 1 else 0
  let term (C : Finset (B →₀ ℝ)) (w : W) :=
    o C * osign χ C w * cob δ (cfacet χ C w) * LKc χ o C w s
  have term_eq (C : Finset (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ C) (heC : C.erase b = E)
      (w : W) (hw : w = z ∨ w = z * t) :
      term C w = (o C * F1.sign C b) * invSign (vtx χ z) E * LKc χ o C w s := by
    have hface : cfacet χ E w = cfacet χ E z := by
      unfold cfacet
      exact Finset.image_congr (hzEq w hw).symm
    have herase : (cfacet χ C w).erase (vtx χ w b) = cfacet χ E z := by
      calc
        _ = (C.erase b).image (vtx χ w) := (image_erase_of_injOn (vtx_inj w).injOn hb).symm
        _ = cfacet χ E w := congrArg (fun t => t.image (vtx χ w)) heC
        _ = _ := hface
    have hδ : cob δ (cfacet χ C w) = F1.sign (cfacet χ C w) (vtx χ w b) := by
      simp only [cob, δ, mul_ite, mul_one, mul_zero]
      have hm : vtx χ w b ∈ cfacet χ C w := Finset.mem_image_of_mem _ hb
      have heq (d : DecidableEq (CPFVtx B)) : @Finset.erase _ d (cfacet χ C w) (vtx χ w b) = cfacet χ E z := by
        convert herase using 2
      rw [Finset.sum_eq_single_of_mem (vtx χ w b) hm]
      · rw [if_pos (heq _)]
      · intro v _ hn
        apply if_neg
        intro h
        have hx : vtx χ w b ∈ (cfacet χ C w).erase v := Finset.mem_erase.mpr ⟨Ne.symm hn, hm⟩
        have h' : (cfacet χ C w).erase v = cfacet χ E z := by convert h using 2
        rw [h', ← herase] at hx
        exact Finset.notMem_erase _ _ hx
    have hsign := invSign_erase (vtx_inj (χ := χ) w).injOn hb
    change osign χ C w * F1.sign (cfacet χ C w) (vtx χ w b) = _ at hsign
    have heC' : @Finset.erase _ (P6V.rootOrder B).toDecidableEq C b = E := by
      rw [show (P6V.rootOrder B).toDecidableEq = (inferInstance : DecidableEq (B →₀ ℝ)) from
        Subsingleton.elim _ _]
      exact heC
    rw [heC', invSign_congr (hzEq w hw).symm] at hsign
    unfold term
    rw [hδ, mul_assoc (o C), hsign, ← mul_assoc]
  have hoff (p : Finset (B →₀ ℝ) × W) (hp : p ∈ clusters χ ×ˢ (Finset.univ : Finset W))
      (hn : p ∉ ({D, D'} : Finset (Finset (B →₀ ℝ))) ×ˢ ({z, z * t} : Finset W)) :
      term p.1 p.2 = 0 := by
    have hsub : ¬ cfacet χ E z ⊆ cfacet χ p.1 p.2 := by
      intro hh
      obtain ⟨h, heq⟩ := cfacet_subset.mp hh
      apply hn
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [← ridge_labels hE hcard hD hD' hne hED hED']
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, h⟩
      · simpa using (ridge_sheets hfix z p.2).mp heq
    have hz : cob δ (cfacet χ p.1 p.2) = 0 := by
      unfold cob
      apply Finset.sum_eq_zero
      intro v _
      have hn' : (cfacet χ p.1 p.2).erase v ≠ cfacet χ E z := fun h =>
        hsub (h ▸ Finset.erase_subset _ _)
      simp [δ, hn']
    simp [term, hz]
  change (∑ C ∈ clusters χ, ∑ w : W, term C w) = 0
  rw [← Finset.sum_product' _ _ term]
  have hsub : ({D, D'} : Finset (Finset (B →₀ ℝ))) ×ˢ ({z, z * t} : Finset W) ⊆
      clusters χ ×ˢ (Finset.univ : Finset W) := by
    intro p hp
    apply Finset.mem_product.mpr
    have hh := (Finset.mem_product.mp hp).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    exact ⟨hh.elim (fun h => h.symm ▸ hD) (fun h => h.symm ▸ hD'), Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub hoff, Finset.sum_product', Finset.sum_pair hne]
  simp only [Finset.sum_pair hzt, term_eq D a ha he z (Or.inl rfl), term_eq D a ha he (z * t) (Or.inr rfl),
    term_eq D' a' ha' he' z (Or.inl rfl), term_eq D' a' ha' he' (z * t) (Or.inr rfl)]
  rw [← mul_add, ← mul_add, lk_ridge_pair hirr hcr o hD hD' hw hrt]
  rw [← add_mul, ← add_mul, ridge_opposite ho hE hcard hD hD' hne ha ha' he he', zero_mul, zero_mul]

private theorem phi_cob (hirr : IsIrreducible M) (hcr : IsCryst M)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) :
    Phi χ o (cob ψ) s = 0 := by
  let T := faces (cpf cs χ) ((Fintype.card B : ℤ) - 2)
  letI : Fintype W := Fintype.ofFinite W
  have hexpand (D : Finset (B →₀ ℝ)) (hD : D ∈ clusters χ) (z : W) :
      cob ψ (cfacet χ D z) = ∑ r ∈ T, ψ r * cob (fun v => if v = r then 1 else 0) (cfacet χ D z) := by
    have hh (v : CPFVtx B) (hv : v ∈ cfacet χ D z) : (cfacet χ D z).erase v ∈ T := by
      apply F1.Glue.mem_faces_iff.mpr
      have hs := (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hD z)).1
      refine ⟨(F16.cpf_isComplex cs χ).2 _ hs _ (Finset.erase_subset _ _), ?_⟩
      have hc := Finset.card_erase_add_one hv
      rw [cfacet_card, (cluster_iff.mp hD).2] at hc
      omega
    unfold cob
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_eq_single_of_mem ((cfacet χ D z).erase v) (hh v hv)]
    · simp
      ring
    · intro r _ hr
      simp [Ne.symm hr]
  unfold Phi
  calc
    _ = ∑ D ∈ clusters χ, ∑ z : W, ∑ r ∈ T, ψ r *
        ((o D * osign χ D z * cob (fun v => if v = r then 1 else 0) (cfacet χ D z)) * LKc χ o D z s) := by
      refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => ?_
      rw [hexpand D hD z, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ r ∈ T, ψ r * Phi χ o (cob (fun v => if v = r then 1 else 0)) s := by
      simp only [Phi, Finset.mul_sum]
      rw [Finset.sum_comm (s := T)]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      obtain ⟨hr, hcard⟩ := F1.Glue.mem_faces_iff.mp hr
      obtain ⟨E, hE, z, rfl⟩ := cpf_iff.mp hr
      rw [cfacet_card] at hcard
      rw [cob_at_ridge hirr hcr ho hE (by omega), mul_zero]

end Ridges

section Reflections

private def reflColour : F16.Refl → Bool
  | .S => true
  | .SR => false

private theorem fx_aut (hirr : IsIrreducible M) (F : F16.Refl) :
    F18.IsSimpAut (cpf cs χ) (Fx χ F) ∧
      ∀ v ∈ F16.verts (cpf cs χ), Fx χ F (Fx χ F v) = v := by
  cases F
  · have h := F44.JvS.jvS_amb cs hirr χ
    exact ⟨h.1, h.2.2⟩
  · have h := F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)
    exact ⟨h.1, h.2.2⟩

private theorem fx_injOn (hirr : IsIrreducible M) (F : F16.Refl) {s : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) : Set.InjOn (Fx χ F) s :=
  (fx_aut hirr F (χ := χ)).1.1.injOn.mono (F16.cpf_face_subset_verts cs χ s hs)

private theorem fx_top (hirr : IsIrreducible M) (F : F16.Refl) {s : Finset (CPFVtx B)}
    (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    s.image (Fx χ F) ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp hs
  refine F1.Glue.mem_faces_iff.mpr ⟨((fx_aut hirr F (χ := χ)).1.2 s
    (F16.cpf_face_subset_verts cs χ s hs)).mp hs, ?_⟩
  rwa [Finset.card_image_of_injOn (fx_injOn hirr F hs)]

private theorem fx_invol_face (hirr : IsIrreducible M) (F : F16.Refl) {s : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) : (s.image (Fx χ F)).image (Fx χ F) = s := by
  rw [Finset.image_image]
  calc
    _ = s.image id := Finset.image_congr fun v hv =>
      (fx_aut hirr F (χ := χ)).2 v (F16.cpf_face_subset_verts cs χ s hs hv)
    _ = _ := Finset.image_id

private theorem fx_root (F : F16.Refl) (v : CPFVtx B) (hv : v.root ∈ aPos cs) :
    (Fx χ F v).root = F49.tauC χ (reflColour F) v.root := by
  cases F
  · exact (F49.BaseApi.tau_eq16 cs χ).1 v.root
  · exact (F49.BaseApi.tau_eq16 cs χ).2.2.1 v.root hv

private theorem fx_labels (F : F16.Refl) {C C' : Finset (B →₀ ℝ)} {w w' : W}
    (hC : C ∈ clusters χ) (h : (cfacet χ C w).image (Fx χ F) = cfacet χ C' w') :
    C.image (F49.tauC χ (reflColour F)) = C' := by
  calc
    _ = ((cfacet χ C w).image (Fx χ F)).image CPFVtx.root := by
      symm
      simp only [cfacet, Finset.image_image]
      exact Finset.image_congr fun a ha => fx_root F (vtx χ w a)
        (((F16.CpfApi.mem_gammaC_iff χ C).mp (cluster_iff.mp hC).1).1 ha)
    _ = _ := by rw [h, cfacet_root]

private theorem fx_osign (hirr : IsIrreducible M) (F : F16.Refl) {C C' : Finset (B →₀ ℝ)} {w w' : W}
    (hC : C ∈ clusters χ) (h : (cfacet χ C w).image (Fx χ F) = cfacet χ C' w') :
    osign χ C w * vsign (Fx χ F) (cfacet χ C w) =
      invSign (F49.tauC χ (reflColour F)) C * osign χ C' w' := by
  let f := F49.tauC χ (reflColour F)
  have hlabel : C.image f = C' := fx_labels F hC h
  have hcf := (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hC w)).1
  have heq : Set.EqOn (Fx χ F ∘ vtx χ w) (vtx χ w' ∘ f) C := by
    intro a ha
    have hm := Finset.mem_image_of_mem (Fx χ F) (Finset.mem_image_of_mem (vtx χ w) ha)
    change Fx χ F (vtx χ w a) ∈ (cfacet χ C w).image (Fx χ F) at hm
    rw [h] at hm
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm
    have hh : b = f a := (congrArg CPFVtx.root hb).trans (fx_root F (vtx χ w a)
      (((F16.CpfApi.mem_gammaC_iff χ C).mp (cluster_iff.mp hC).1).1 ha))
    exact (hh ▸ hb).symm
  have hf : Set.InjOn f C := by
    intro a ha b hb hab
    apply vtx_inj w
    apply fx_injOn hirr F hcf (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    exact (heq ha).trans ((congrArg (vtx χ w') hab).trans (heq hb).symm)
  change invSign (vtx χ w) C * invSign (Fx χ F) (C.image (vtx χ w)) = invSign f C * invSign (vtx χ w') C'
  rw [← invSign_comp (vtx_inj w).injOn (fx_injOn hirr F hcf), ← hlabel,
    ← invSign_comp hf (vtx_inj w').injOn, invSign_congr heq]

private theorem sign_cases {a : ℤ} (h : a * a = 1) : a = 1 ∨ a = -1 := by
  have hz : (a - 1) * (a + 1) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with h | h <;> omega

private def dsign (x : ℝ) : ℤ := if 0 < x then 1 else -1

private theorem dsign_sq (x : ℝ) : dsign x * dsign x = 1 := by
  unfold dsign
  split <;> norm_num

private theorem dsign_neg {x : ℝ} (hx : x ≠ 0) : dsign (-x) = -dsign x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [dsign, h.not_gt, neg_pos.mpr h]
  · simp [dsign, h, (neg_lt_zero.mpr h).not_gt]

private theorem dsign_mul {k : ℤ} (hk : k * k = 1) {x : ℝ} (hx : x ≠ 0) :
    dsign ((k : ℝ) * x) = k * dsign x := by
  rcases sign_cases hk with rfl | rfl
  · simp
  · simpa using dsign_neg hx

local notation "I" => Fin (Fintype.card B)

private def listedMatrix (χ : Bicolouring cs) (f : I → (B →₀ ℝ)) : Matrix B B ℝ :=
  Matrix.of fun i j => TWU.lamV χ (f (Fintype.equivFin B j)) i

private def listEquiv {C : Finset (B →₀ ℝ)} {f : I → (B →₀ ℝ)}
    (hf : Function.Injective f) (hC : Finset.univ.image f = C) : I ≃ C :=
  Equiv.ofBijective (fun i => ⟨f i, hC ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hC.symm ▸ ha)
      exact ⟨i, Subtype.ext hi⟩⟩

private theorem listed_det_ne {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {f : I → (B →₀ ℝ)} (hf : Function.Injective f) (hr : Finset.univ.image f = C) :
    (listedMatrix χ f).det ≠ 0 := by
  let e := (Fintype.equivFin B).trans (listEquiv hf hr)
  have hli := (HXP1L34Aux.face_independent χ (cluster_iff.mp hC).1).comp e e.injective
  have hcols : LinearIndependent ℝ (listedMatrix χ f).col := by
    have h := hli.map' (Finsupp.lcoeFun : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ))
      (LinearMap.ker_eq_bot.mpr fun _ _ h => Finsupp.ext fun a => congrFun h a)
    exact h
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_col_iff_isUnit.mp hcols)).ne_zero

private theorem sign_perm_univ {n : ℕ} (p : Equiv.Perm (Fin n)) :
    invSign p Finset.univ = (Equiv.Perm.sign p : ℤ) := by
  let U : Finset (Fin n) := Finset.univ
  have hU : U.card = n := by simp [U]
  have hI : U.image p = U := Finset.image_univ_of_surjective p.surjective
  have hId : (U.orderEmbOfFin hU : Fin n → Fin n) = id :=
    (Finset.orderEmbOfFin_unique hU (fun _ => Finset.mem_univ _) strictMono_id).symm
  have hId' : ((U.image p).orderEmbOfFin ((Finset.card_image_of_injOn p.injective.injOn).trans hU) :
      Fin n → Fin n) = id := by
    simpa only [hI] using hId
  rw [invSign_eq_perm U p p.injective.injOn hU]
  have he : sortPerm U p p.injective.injOn hU = p := by
    apply Equiv.ext
    intro i
    have h := sortPerm_apply U p p.injective.injOn hU i
    change (((U.image p).orderEmbOfFin _ : Fin n → Fin n) _) = p ((U.orderEmbOfFin hU : Fin n → Fin n) i) at h
    rw [hId, hId'] at h
    exact h
  rw [he]

private theorem listed_det_perm (p : Equiv.Perm I) (f : I → (B →₀ ℝ)) :
    (listedMatrix χ (f ∘ p)).det = ((invSign p Finset.univ : ℤ) : ℝ) * (listedMatrix χ f).det := by
  let q := (Fintype.equivFin B).symm.permCongr p
  have h : (listedMatrix χ f).submatrix id q = listedMatrix χ (f ∘ p) := by
    ext i j
    simp [q, listedMatrix, Matrix.submatrix_apply]
  rw [← h, Matrix.det_permute', sign_perm_univ, Equiv.Perm.sign_permCongr]

private def clusterOrientation (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (C : Finset (B →₀ ℝ)) : ℤ :=
  if h : C.card = Fintype.card B then
    o C * invSign (C.orderEmbOfFin h) Finset.univ * dsign (listedMatrix χ (C.orderEmbOfFin h)).det
  else 0

private theorem orientation_listing (o : Finset (B →₀ ℝ) → ℤ) {C : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) {f : I → (B →₀ ℝ)} (hf : Function.Injective f) (himage : Finset.univ.image f = C) :
    clusterOrientation χ o C = o C * invSign f Finset.univ * dsign (listedMatrix χ f).det := by
  have hc := (cluster_iff.mp hC).2
  let g := C.orderEmbOfFin hc
  have hg : Finset.univ.image g = C := image_order_list C hc
  let p := (listEquiv hf himage).trans (listEquiv g.injective hg).symm
  have hp : g ∘ p = f := by
    funext i
    exact congrArg Subtype.val ((listEquiv g.injective hg).apply_symm_apply (listEquiv hf himage i))
  have hpar := invSign_comp (s := Finset.univ) (f := p) (g := g) p.injective.injOn g.injective.injOn
  rw [Finset.image_univ_of_surjective p.surjective, hp] at hpar
  unfold clusterOrientation
  rw [dif_pos hc]
  change _ * invSign g Finset.univ * dsign (listedMatrix χ g).det = _
  rw [← hp, listed_det_perm, dsign_mul (invSign_sq _ _) (listed_det_ne hC g.injective hg), hp, hpar]
  calc
    _ = (invSign p Finset.univ * invSign p Finset.univ) *
          (o C * invSign g Finset.univ * dsign (listedMatrix χ g).det) := by rw [invSign_sq, one_mul]
    _ = _ := by ring

private theorem orientation_across (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) {D D' : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ) (hc : (D ∩ D').card + 1 = Fintype.card B) :
    clusterOrientation χ o D = clusterOrientation χ o D' := by
  let E := D ∩ D'
  have hne : D ≠ D' := by
    intro h
    subst D'
    rw [Finset.inter_self, (cluster_iff.mp hD).2] at hc
    omega
  have hE := (F16.gammaC_isComplex cs χ).2 D (cluster_iff.mp hD).1 E Finset.inter_subset_left
  obtain ⟨a, ha, he⟩ := exists_erase (show E ⊆ D from Finset.inter_subset_left) (hc.trans (cluster_iff.mp hD).2.symm)
  obtain ⟨a', ha', he'⟩ := exists_erase (show E ⊆ D' from Finset.inter_subset_right) (hc.trans (cluster_iff.mp hD').2.symm)
  have haE : a ∉ E := he ▸ Finset.notMem_erase a D
  have ha'E : a' ∉ E := he' ▸ Finset.notMem_erase a' D'
  let f := D.orderEmbOfFin (cluster_iff.mp hD).2
  have hf : Finset.univ.image f = D := image_order_list D _
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hf.symm ▸ ha)
  let g := Function.update (⇑f) i a'
  let U : Finset I := Finset.univ
  have hiU : i ∈ U := Finset.mem_univ _
  have hgi : g i = a' := Function.update_self _ _ _
  have hfg : Set.EqOn g f (U.erase i) := fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have huf : (U.erase i).image f = E := by
    rw [image_erase_of_injOn f.injective.injOn hiU, hf, hi, he]
  have hug : (U.erase i).image g = E := (Finset.image_congr hfg).trans huf
  have hg : U.image g = D' := by
    calc
      _ = (insert i (U.erase i)).image g := congrArg (fun t => t.image g) (Finset.insert_erase hiU).symm
      _ = insert a' E := by rw [Finset.image_insert, hgi, hug]
      _ = _ := by rw [← he', Finset.insert_erase ha']
  have hginj : Function.Injective g := by
    have h : Set.InjOn g U := Finset.injOn_of_card_image_eq (by rw [hg, (cluster_iff.mp hD').2]; simp [U])
    exact fun _ _ hfg => h (Finset.mem_univ _) (Finset.mem_univ _) hfg
  let e := Fintype.equivFin B
  have hdet : (listedMatrix χ f).det * (listedMatrix χ g).det < 0 := by
    have hai : f (e (e.symm i)) ∈ D \ D' := by
      rw [Equiv.apply_symm_apply, hi]
      exact Finset.mem_sdiff.mpr ⟨ha, fun h => haE (Finset.mem_inter.mpr ⟨ha, h⟩)⟩
    have hother (j : B) (hj : j ≠ e.symm i) : f (e j) ∈ E := by
      rw [← huf]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h => hj (by simpa using congrArg e.symm h), Finset.mem_univ _⟩)
    have ha'' : a' ∈ D' \ D := Finset.mem_sdiff.mpr ⟨ha', fun h => ha'E (Finset.mem_inter.mpr ⟨h, ha'⟩)⟩
    have hh := (P6RDG.unitProof_P6RDG B W M cs hirr hn χ D D'
      (cluster_iff.mp hD).1 (cluster_iff.mp hD).2 (cluster_iff.mp hD').1 (cluster_iff.mp hD').2 hc).2
      (e.symm i) (f ∘ e) (f.injective.comp e.injective) hai hother a' ha''
    have heq : Function.update (⇑f ∘ ⇑e) (e.symm i) a' = g ∘ e := by
      funext j
      by_cases hj : j = e.symm i
      · subst j; simp [g]
      · have hj' : e j ≠ i := fun h => hj (by simpa using congrArg e.symm h)
        simp [g, Function.update_of_ne hj, Function.update_of_ne hj']
    rwa [heq] at hh
  have hds : dsign (listedMatrix χ g).det = -dsign (listedMatrix χ f).det := by
    rcases mul_neg_iff.mp hdet with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [dsign, h, h'.not_gt]
    · simp [dsign, h.not_gt, h']
  have hpar (l : I → (B →₀ ℝ)) (hl : Function.Injective l) {C : Finset (B →₀ ℝ)}
      (hC : U.image l = C) (b : B →₀ ℝ) (hb : l i = b) :
      o C * invSign l U = o C * F1.sign C b * (F1.sign U i * invSign l (U.erase i)) := by
    have hh := invSign_erase hl.injOn hiU
    have hC' : @Finset.image _ _ (P6V.rootOrder B).toDecidableEq l U = C := by convert hC using 2
    rw [hC', hb] at hh
    calc
      _ = (o C * invSign l U) * (F1.sign C b * F1.sign C b) := by rw [F1.Chain.sign_mul_self, mul_one]
      _ = _ := by rw [← hh]; ring
  rw [orientation_listing o hD f.injective hf, orientation_listing o hD' hginj hg,
    hpar f f.injective hf a hi, hpar g hginj hg a' hgi, invSign_congr hfg, hds]
  have ho' := ridge_opposite ho hE hc hD hD' hne ha ha' he he'
  have hneg : o D * F1.sign D a = -(o D' * F1.sign D' a') := by omega
  rw [hneg]
  ring

private theorem orientation_connected (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) {C D : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) : clusterOrientation χ o C = clusterOrientation χ o D := by
  have hh := F60.gamma_strongConn cs χ C (cluster_iff.mp hC).1 D (cluster_iff.mp hD).1
    (cluster_iff.mp hC).2 (cluster_iff.mp hD).2
  clear hC hD
  induction hh with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hA, hA', hAc, hAc', h⟩ := h
    apply ih.trans
    apply orientation_across hirr hn ho (cluster_iff.mpr ⟨hA, hAc⟩) (cluster_iff.mpr ⟨hA', hAc'⟩)
    convert h using 4
    exact congrArg (fun d : DecidableEq (B →₀ ℝ) => @Finset.instInter _ d) (Subsingleton.elim _ _)

private theorem deg_sq (F : F16.Refl) : degF χ F * degF χ F = 1 := by
  unfold degF
  rw [← mul_pow]
  norm_num

private theorem deg_mul (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) :
    degF χ Refl.S * degF χ Refl.SR = (-1) ^ Fintype.card B := by
  exact_mod_cast (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).2

private theorem fx_orientation (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (F : F16.Refl)
    {C C' : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) (w w' : W)
    (h : (cfacet χ C w).image (Fx χ F) = cfacet χ C' w') :
    o C * osign χ C w * vsign (Fx χ F) (cfacet χ C w) = degF χ F * (o C' * osign χ C' w') := by
  let f := C.orderEmbOfFin (cluster_iff.mp hC).2
  let t := F49.tauC χ (reflColour F)
  have hf : Finset.univ.image f = C := image_order_list C _
  have hCt : C.image t = C' := fx_labels F hC h
  have hdeg := (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).1 (reflColour F)
  have ht : Set.InjOn t C := hdeg.2.1.mono ((F16.CpfApi.mem_gammaC_iff χ C).mp (cluster_iff.mp hC).1).1
  have htf : Function.Injective (t ∘ f) := fun i j h => f.injective (ht
    (Finset.orderEmbOfFin_mem C _ i) (Finset.orderEmbOfFin_mem C _ j) h)
  have him : Finset.univ.image (t ∘ f) = C' := by rw [← Finset.image_image, hf, hCt]
  have hr := orientation_connected hirr hn ho hC hC'
  rw [orientation_listing o hC f.injective hf, orientation_listing o hC' htf him] at hr
  have hsign := invSign_comp (s := Finset.univ) (f := f) (g := t) f.injective.injOn (hf.symm ▸ ht)
  rw [hf] at hsign
  let σ : B ≃ C := (Fintype.equivFin B).trans (listEquiv f.injective hf)
  have hσ (j : B) : (σ j : B →₀ ℝ) = f (Fintype.equivFin B j) := rfl
  have hdet := hdeg.2.2.2 C (cluster_iff.mp hC).1 (cluster_iff.mp hC).2 σ
  have hdet' : (listedMatrix χ (t ∘ f)).det = (degF χ F : ℝ) * (listedMatrix χ f).det := by
    have hm : (Matrix.of fun (i j : B) => TWU.lamV χ (t (σ j : B →₀ ℝ)) i) = listedMatrix χ (t ∘ f) := by
      ext i j
      simp [hσ, listedMatrix]
    have hm' : (Matrix.of fun (i j : B) => TWU.lamV χ (σ j : B →₀ ℝ) i) = listedMatrix χ f := by
      ext i j
      simp [hσ, listedMatrix]
    have hcast : (degF χ F : ℝ) = (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = reflColour F).card := by
      cases F <;> simp only [degF, reflColour, Int.cast_pow, Int.cast_neg, Int.cast_one] <;>
        apply congrArg (fun n : ℕ => (-1 : ℝ) ^ n) <;>
        apply congrArg Finset.card <;>
        exact @Finset.filter_congr_decidable B Finset.univ _ _ _
    change (Matrix.of fun (i j : B) => TWU.lamV χ (t (σ j : B →₀ ℝ)) i).det = _ at hdet
    rw [hm, hm'] at hdet
    rwa [hcast]
  rw [hsign, hdet', dsign_mul (deg_sq F) (listed_det_ne hC f.injective hf)] at hr
  have hr' : o C = o C' * invSign t C * degF χ F := by
    let a := invSign f Finset.univ
    let b := dsign (listedMatrix χ f).det
    have h₁ : a * a = 1 := invSign_sq _ _
    have h₂ : b * b = 1 := dsign_sq _
    change o C * a * b = o C' * (a * invSign t C) * (degF χ F * b) at hr
    calc
      o C = (o C * a * b) * (a * b) := by
        calc
          _ = o C * (a * a) * (b * b) := by rw [h₁, h₂, mul_one, mul_one]
          _ = _ := by ring
      _ = (o C' * (a * invSign t C) * (degF χ F * b)) * (a * b) := by rw [hr]
      _ = _ := by
        calc
          _ = (a * a) * (b * b) * (o C' * invSign t C * degF χ F) := by ring
          _ = _ := by rw [h₁, h₂, one_mul, one_mul]
  have hrel : o C * invSign t C = degF χ F * o C' := by
    rw [hr']
    calc
      _ = (invSign t C * invSign t C) * (degF χ F * o C') := by ring
      _ = _ := by rw [invSign_sq, one_mul]
  rw [mul_assoc, fx_osign hirr F hC h, ← mul_assoc, hrel, mul_assoc]

private theorem joined_reflect_iff (hirr : IsIrreducible M)
    {C C' D D' : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ)
    (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ) {w w' z z' : W}
    (hS : (cfacet χ C w).image (Fx χ Refl.S) = cfacet χ C' w')
    (hSR : (cfacet χ D z).image (Fx χ Refl.SR) = cfacet χ D' z') :
    joinedAt χ C w D z ↔ joinedAt χ C' w' D' z' := by
  rw [← bridge C D w z, ← bridge C' D' w' z']
  have hJ := P6S1.unitProof_P6S1 B W M cs hirr χ
  constructor
  · intro h
    simpa only [hS, hSR] using (hJ _ (cfacet_mem_facets hC w) _ (cfacet_mem_facets hD z) h).1
  · intro h
    have hh := (hJ _ (cfacet_mem_facets hC' w') _ (cfacet_mem_facets hD' z') h).1
    rw [← hS, ← hSR, fx_invol_face hirr Refl.S (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hC w)).1,
      fx_invol_face hirr Refl.SR (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hD z)).1] at hh
    exact hh

private theorem lk_reflect (hirr : IsIrreducible M) (hcr : IsCryst M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) {D D' : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (z : W) (hD' : D' ∈ clusters χ) (z' : W)
    (hSR : (cfacet χ D z).image (Fx χ Refl.SR) = cfacet χ D' z')
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    vsign (Fx χ Refl.S) s * LKc χ o D z s = degF χ Refl.S * LKc χ o D' z' (s.image (Fx χ Refl.S)) := by
  obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
  obtain ⟨C', hC', w', hS⟩ := top_cfacet (fx_top hirr Refl.S hs)
  have hj := joined_reflect_iff hirr hC hC' hD hD' hS.symm hSR
  rw [← hS, lk_at hirr hcr o hC hD, lk_at hirr hcr o hC' hD', hj]
  split_ifs
  · rw [mul_comm (vsign (Fx χ Refl.S) (cfacet χ C w))]
    exact fx_orientation hirr hn ho Refl.S hC hC' w w' hS.symm
  · simp

private theorem phi_reflect (hirr : IsIrreducible M) (hcr : IsCryst M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ' (s.image (Fx χ Refl.SR)) = vsign (Fx χ Refl.SR) s * φ s)
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    Phi χ o φ' (s.image (Fx χ Refl.S)) = (-1) ^ Fintype.card B * (vsign (Fx χ Refl.S) s * Phi χ o φ s) := by
  letI : Fintype W := Fintype.ofFinite W
  let P := clusters χ ×ˢ (Finset.univ : Finset W)
  let top (p : Finset (B →₀ ℝ) × W) := cfacet χ p.1 p.2
  let term (ψ : Finset (CPFVtx B) → ℤ) (u : Finset (CPFVtx B)) (p : Finset (B →₀ ℝ) × W) :=
    (o p.1 * osign χ p.1 p.2 * ψ (top p)) * LKc χ o p.1 p.2 u
  have reached (p : Finset (B →₀ ℝ) × W) (hp : p ∈ P) :
      ∃ q ∈ P, (top p).image (Fx χ Refl.SR) = top q := by
    obtain ⟨C, hC, w, hw⟩ := top_cfacet (fx_top hirr Refl.SR
      (cfacet_mem_top (Finset.mem_product.mp hp).1 p.2))
    exact ⟨(C, w), Finset.mem_product.mpr ⟨hC, Finset.mem_univ _⟩, hw.symm⟩
  let f (p) (hp : p ∈ P) := (reached p hp).choose
  have fm (p) (hp : p ∈ P) : f p hp ∈ P := (reached p hp).choose_spec.1
  have fe (p) (hp : p ∈ P) : (top p).image (Fx χ Refl.SR) = top (f p hp) := (reached p hp).choose_spec.2
  have ff (p) (hp : p ∈ P) : f (f p hp) (fm p hp) = p := by
    have h := fe (f p hp) (fm p hp)
    rw [← fe p hp, fx_invol_face hirr Refl.SR
      (F1.Glue.mem_faces_iff.mp (cfacet_mem_top (Finset.mem_product.mp hp).1 p.2)).1] at h
    exact Prod.ext (cfacet_inj hirr (Finset.mem_product.mp hp).1 h).1
      (cfacet_inj hirr (Finset.mem_product.mp hp).1 h).2 |>.symm
  have hsum : Phi χ o φ s = ∑ p ∈ P, term φ s p := (Finset.sum_product' _ _ _).symm
  have hsum' : Phi χ o φ' (s.image (Fx χ Refl.S)) = ∑ p ∈ P, term φ' (s.image (Fx χ Refl.S)) p :=
    (Finset.sum_product' _ _ _).symm
  rw [hsum, hsum', Finset.mul_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij f fm ?_ ?_ ?_
  · intro p hp q hq h
    have e := congrArg (fun x : P => f x.1 x.2)
      (show (⟨f p hp, fm p hp⟩ : P) = ⟨f q hq, fm q hq⟩ from Subtype.ext h)
    exact (ff p hp).symm.trans (e.trans (ff q hq))
  · intro p hp
    exact ⟨f p hp, fm p hp, ff p hp⟩
  · intro p hp
    let q := f p hp
    have hp' := (Finset.mem_product.mp hp).1
    have hq' := (Finset.mem_product.mp (fm p hp)).1
    let a := o p.1 * osign χ p.1 p.2
    let b := o q.1 * osign χ q.1 q.2
    let c := vsign (Fx χ Refl.SR) (top p)
    let d := degF χ Refl.SR
    have hsig : a * c = d * b := fx_orientation hirr hn ho Refl.SR hp' hq' p.2 q.2 (fe p hp)
    have hc : c * c = 1 := invSign_sq _ _
    have hd : d * d = 1 := deg_sq Refl.SR
    have hh : b * c = d * a := by
      calc
        _ = d * (d * b) * c := by rw [← mul_assoc, hd, one_mul]
        _ = d * a * (c * c) := by rw [← hsig]; ring
        _ = _ := by rw [hc, mul_one]
    let l := LKc χ o p.1 p.2 s
    let l' := LKc χ o q.1 q.2 (s.image (Fx χ Refl.S))
    let v := vsign (Fx χ Refl.S) s
    let k := degF χ Refl.S
    have hL : v * l = k * l' := lk_reflect hirr hcr hn ho hp' p.2 hq' q.2 (fe p hp) s hs
    have hk : k * k = 1 := deg_sq Refl.S
    have hl : l' = k * (v * l) := by rw [hL, ← mul_assoc, hk, one_mul]
    have hkd : k * d = (-1 : ℤ) ^ Fintype.card B := deg_mul hirr hn
    symm
    change (b * φ' (top q)) * l' = (-1) ^ Fintype.card B * (v * ((a * φ (top p)) * l))
    rw [← fe p hp, hφ _ (cfacet_mem_top hp' p.2), hl, ← hkd]
    change b * (c * φ (top p)) * (k * (v * l)) = _
    rw [← mul_assoc b c, hh]
    ring

private theorem phi_act_reflect (hirr : IsIrreducible M) (hcr : IsCryst M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (u : W) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ' (s.image (act cs u ∘ Fx χ Refl.SR)) = vsign (act cs u ∘ Fx χ Refl.SR) s * φ s)
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    Phi χ o φ' (s.image (act cs u ∘ Fx χ Refl.S)) =
      (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ Refl.S) s * Phi χ o φ s) := by
  let ψ (t : Finset (CPFVtx B)) := vsign (act cs u) t * φ' (t.image (act cs u))
  have hsign (F : F16.Refl) {t : Finset (CPFVtx B)} (ht : t ∈ cpf cs χ) :
      vsign (act cs u ∘ Fx χ F) t = vsign (Fx χ F) t * vsign (act cs u) (t.image (Fx χ F)) :=
    invSign_comp (fx_injOn hirr F ht) (act_vertex_injective u).injOn
  have hψ (t : Finset (CPFVtx B)) (ht : t ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
      ψ (t.image (Fx χ Refl.SR)) = vsign (Fx χ Refl.SR) t * φ t := by
    have hk : vsign (act cs u) (t.image (Fx χ Refl.SR)) * vsign (act cs u) (t.image (Fx χ Refl.SR)) = 1 :=
      invSign_sq _ _
    unfold ψ
    rw [Finset.image_image, hφ t ht, hsign Refl.SR (F1.Glue.mem_faces_iff.mp ht).1]
    calc
      _ = (vsign (act cs u) (t.image (Fx χ Refl.SR)) * vsign (act cs u) (t.image (Fx χ Refl.SR))) *
        (vsign (Fx χ Refl.SR) t * φ t) := by ring
      _ = _ := by rw [hk, one_mul]
  have hact (t : Finset (CPFVtx B)) (_ : t ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
      φ' (t.image (act cs u)) = vsign (act cs u) t * ψ t := by
    unfold ψ
    rw [← mul_assoc, show vsign (act cs u) t * vsign (act cs u) t = 1 from invSign_sq _ _, one_mul]
  rw [← Finset.image_image, phi_act hirr hcr o u ψ φ' hact _ (fx_top hirr Refl.S hs),
    phi_reflect hirr hcr hn ho φ ψ hψ s hs, hsign Refl.S (F1.Glue.mem_faces_iff.mp hs).1]
  ring

end Reflections

end Facets

end

end HXP6L43BAux

theorem P6L43B.unitProof_P6L43B : P6L43B.UNIT_P6L43B := by
  classical
  intro B W _ _ M _ _ cs hirr hcr hn χ o ho _
  refine ⟨fun C D z w => HXP6L43BAux.bridge C D z w, HXP6L43BAux.phi_cob hirr hcr ho,
    HXP6L43BAux.phi_cycle hirr hcr ho, ?_, HXP6L43BAux.phi_act hirr hcr o, ?_, ?_,
    HXP6L43BAux.phi_act_reflect hirr hcr hn ho⟩
  · intro u D hD z s hs
    exact HXP6L43BAux.lk_act hirr hcr o u hD z hs
  · intro F C hC w
    obtain ⟨C', hC', w', h⟩ := HXP6L43BAux.top_cfacet
      (HXP6L43BAux.fx_top hirr F (HXP6L43BAux.cfacet_mem_top hC w))
    exact ⟨C', hC', w', h.symm, HXP6L43BAux.fx_orientation hirr hn ho F hC hC' w w' h.symm⟩
  · intro D hD z D' hD' z' h s hs
    exact HXP6L43BAux.lk_reflect hirr hcr hn ho hD z hD' z' h s hs
