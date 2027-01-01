/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.O2a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1P36H

open F1 F16 P1OD3

attribute [local instance] F16.CPFVtx.linearOrder

open Classical in

def HFORM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (b : Bool) (Γ : Finset (Finset (B →₀ ℝ)))
    (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop),
    Γ ⊆ gammaC χ → Γ.Nonempty → (∀ f ∈ Γ, ∀ g, g ⊆ f → g ∈ Γ) →
    ((∀ C, ¬ lt C C) ∧ (∀ C₁ C₂ C₃, lt C₁ C₂ → lt C₂ C₃ → lt C₁ C₃) ∧
      (∀ C ∈ Γ, ∀ C' ∈ Γ, C.card = Fintype.card B → C'.card = Fintype.card B → C ≠ C' → lt C C' ∨ lt C' C)) →

    (∀ f ∈ Γ, ∃! C, (C ∈ Γ ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧
      ∀ a ∈ C, a ∉ f → wallSign cs (yM χ b) C a = 1) →
    (∀ f ∈ Γ, ∀ C ∈ Γ, C.card = Fintype.card B → f ⊆ C → (∀ a ∈ C, a ∉ f → wallSign cs (yM χ b) C a = 1) →
      (↑((C \ f).image (wallR cs (yM χ b) C)) : Set (B →₀ ℝ)) = PiY cs (yM χ b) f) →

    (∀ C ∈ Γ, C.card = Fintype.card B → ∀ a ∈ C, wallSign cs (yM χ b) C a = -1 →
      ∃ C' ∈ Γ, C'.card = Fintype.card B ∧ lt C' C ∧ C.erase a ⊂ C') →
    -- (hform)
    hX (Xc cs (yM χ b) Γ) (Fintype.card B) =
      ∑ C ∈ Γ.filter (fun C => C.card = Fintype.card B),
        Polynomial.X ^ (DY cs (yM χ b) C).card *
          (((Nat.card W / (WY cs (yM χ b) (DY cs (yM χ b) C)).card : ℕ) : Polynomial ℤ) *
            DesY cs (yM χ b) (DY cs (yM χ b) C))

def UNIT_P1P36H : Prop :=
  P1O2A.L35I → P1O2A.L35II → P1O2A.WALLY → P1O2A.POSY → P1O2A.DICH → HFORM

end P1P36H

namespace HXP1P36HAux

open F1 F16 P1OD3 P1O2A Classical

attribute [local instance] F16.CPFVtx.linearOrder

local notation "q" => (Polynomial.X : Polynomial ℤ)
local notation "ρ" => CoxeterSystem.geometricRepresentation

/-- The contribution of a Boolean interval of faces. -/
theorem interval_weight {α : Type*} [DecidableEq α] (C t : Finset α) (ht : t ⊆ C) :
    (∑ f ∈ C.powerset.filter (t ⊆ ·),
      q ^ f.card * (1 - q) ^ (C.card - f.card)) = q ^ t.card := by
  classical
  have expn := Finset.prod_add (fun _ : α => q) (fun _ => 1 - q) (C \ t)
  have hone : q + (1 - q) = 1 := by ring
  simp only [hone, Finset.prod_const_one, Finset.prod_const] at expn
  calc
    _ = ∑ s ∈ (C \ t).powerset,
          q ^ t.card * (q ^ s.card * (1 - q) ^ ((C \ t) \ s).card) := by
      apply Finset.sum_bij' (fun f _ => f \ t) (fun s _ => s ∪ t)
      · intro f hf
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1) (Finset.Subset.refl _))
      · intro s hs
        have h := Finset.mem_powerset.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (h.trans Finset.sdiff_subset) ht), Finset.subset_union_right⟩
      · intro f hf
        exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hf).2
      · intro s hs
        have h := Finset.mem_powerset.mp hs
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun p => p.1.resolve_right p.2, fun hx => ⟨Or.inl hx, (Finset.mem_sdiff.mp (h hx)).2⟩⟩
      · intro f hf
        obtain ⟨hfC, htf⟩ := Finset.mem_filter.mp hf
        have hfc := Finset.mem_powerset.mp hfC
        have hdiff : (C \ t) \ (f \ t) = C \ f := by
          ext x
          simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hx, hxt⟩, hn⟩
            exact ⟨hx, fun hxf => hn ⟨hxf, hxt⟩⟩
          · rintro ⟨hx, hn⟩
            exact ⟨⟨hx, fun hxt => hn (htf hxt)⟩, fun h => hn h.1⟩
        rw [hdiff, Finset.card_sdiff_of_subset hfc, ← mul_assoc, ← pow_add]
        have hc := Finset.card_sdiff_add_card_eq_card htf
        rw [Nat.add_comm t.card, hc]
    _ = _ := by rw [← Finset.mul_sum, ← expn, mul_one]

section Faces

variable {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (y : (B →₀ ℝ) → B →₀ ℝ)

theorem same_face {f : Finset (B →₀ ℝ)} {z u : W} :
    faceX cs y f z = faceX cs y f u ↔ u⁻¹ * z ∈ WY cs y f := by
  rw [mem_WY]
  constructor
  · intro h x hx
    have hp := (faceX_sub_inv cs y f f u z h.symm.subset).2 x hx
    rw [map_mul]
    change ρ cs u⁻¹ (ρ cs z (y x)) = y x
    rw [hp, geo_inv]
  · intro h
    have hp (x) (hx : x ∈ f) : ρ cs z (y x) = ρ cs u (y x) := by
      calc
        _ = ρ cs (u * (u⁻¹ * z)) (y x) := by rw [mul_inv_cancel_left]
        _ = _ := by
          rw [map_mul]
          change ρ cs u (ρ cs (u⁻¹ * z) (y x)) = _
          rw [h x hx]
    exact Finset.Subset.antisymm
      (faceX_sub_of cs y f f z u (Finset.Subset.refl _) (fun x hx => (hp x hx).symm))
      (faceX_sub_of cs y f f u z (Finset.Subset.refl _) hp)

theorem orbit_multiplicity (f : Finset (B →₀ ℝ)) (A : Finset W)
    (hA : ∀ u ∈ A, ∀ g ∈ WY cs y f, u * g ∈ A) :
    A.card = (A.image (faceX cs y f)).card * (WY cs y f).card := by
  classical
  calc
    _ = ∑ F ∈ A.image (faceX cs y f), (A.filter (fun z => faceX cs y f z = F)).card :=
      Finset.card_eq_sum_card_image _ _
    _ = ∑ _F ∈ A.image (faceX cs y f), (WY cs y f).card := by
      apply Finset.sum_congr rfl
      intro F hF
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hF
      symm
      refine Finset.card_bij (fun g _ => u * g) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
      · intro g hg
        exact Finset.mem_filter.mpr ⟨hA u hu g hg, (same_face cs y).2 (by simpa using hg)⟩
      · intro z hz
        exact ⟨u⁻¹ * z, (same_face cs y).1 (Finset.mem_filter.mp hz).2, mul_inv_cancel_left _ _⟩
    _ = _ := by simp

theorem stabilizer_card_pos (f : Finset (B →₀ ℝ)) : 0 < (WY cs y f).card := by
  apply Finset.card_pos.mpr
  exact ⟨1, (mem_WY cs y f 1).2 (fun _ _ => by rw [map_one]; rfl)⟩

theorem sum_label_orbits (Γ : Finset (Finset (B →₀ ℝ))) (p : ℕ → Polynomial ℤ) :
    ∑ F ∈ Xc cs y Γ, p F.card = ∑ f ∈ Γ,
      ((Nat.card W / (WY cs y f).card : ℕ) : Polynomial ℤ) * p f.card := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let O (f : Finset (B →₀ ℝ)) := Finset.univ.image (faceX cs y f)
  have hXc : Xc cs y Γ = Γ.biUnion O := by
    ext F
    simp [Xc, O, Finset.mem_image, Finset.mem_product]
  have labels (f : Finset (B →₀ ℝ)) (z : W) :
      (faceX cs y f z).image CPFVtx.root = f := by
    simp [faceX, Finset.image_image, Function.comp_def]
  have hdis : Set.PairwiseDisjoint (↑Γ) O := by
    intro f _ g _ hfg
    apply Finset.disjoint_left.mpr
    intro F hf hg
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hg
    exact hfg (by simpa only [labels] using (congrArg (Finset.image CPFVtx.root) hv).symm)
  rw [hXc, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro f hf
  have hm := orbit_multiplicity cs y f Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have hcard : Nat.card W = (O f).card * (WY cs y f).card := by
    simpa [O, Nat.card_eq_fintype_card] using hm
  rw [hcard, Nat.mul_div_cancel _ (stabilizer_card_pos cs y f)]
  calc
    _ = ∑ _F ∈ O f, p f.card := by
      apply Finset.sum_congr rfl
      intro F hF
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hF
      congr 1
      apply Finset.card_image_of_injOn
      intro a _ b _ h
      exact congrArg CPFVtx.root h
    _ = _ := by simp [nsmul_eq_mul]

omit [Finite W] in
theorem sign_condition (C f : Finset (B →₀ ℝ)) :
    (∀ a ∈ C, a ∉ f → wallSign cs y C a = 1) ↔ DY cs y C ⊆ f := by
  constructor
  · intro h a ha
    obtain ⟨haC, hs⟩ := Finset.mem_filter.mp ha
    by_contra hn
    have := h a haC hn
    omega
  · intro h a ha hn
    exact (wallSign_cases' cs y C a).resolve_right
      (fun hs => hn (h (Finset.mem_filter.mpr ⟨ha, hs⟩)))

omit [Finite W] in
theorem negative_subset (z : W) (C : Finset (B →₀ ℝ)) :
    DY cs y C ⊆ tY cs y z C := by
  intro a ha
  obtain ⟨h, hs⟩ := Finset.mem_filter.mp ha
  exact (mem_tY cs y z C a).2 ⟨h, Or.inl hs⟩

end Faces

section Roots

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)

local notation "Y" => yM χ b

theorem restriction_positivity (hW : WALLY) (hP : POSY) (hD : DICH)
    {C f : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B)
    (hdf : DY cs Y C ⊆ f)
    (hw : (↑((C \ f).image (wallR cs Y C)) : Set (B →₀ ℝ)) = PiY cs Y f)
    (u : W) :
    tY cs Y u C ⊆ f ↔ ∀ r ∈ PhiY cs Y f, ρ cs u r ∈ positiveRoots cs := by
  classical
  constructor
  · intro ht r hr
    obtain ⟨s, c, hs, hc₀, hrs⟩ := hP B W M cs χ b f r hr
    have hterm (x) (hx : x ∈ s) : ρ cs u x ∈ positiveRoots cs := by
      have hsx := hs hx
      rw [← hw] at hsx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsx
      obtain ⟨haC, haf⟩ := Finset.mem_sdiff.mp ha
      apply (hD B W M cs _ u (hW B W M cs χ b C hC hc a haC).1).2
      exact fun hn => haf (ht ((mem_tY cs Y u C a).2 ⟨haC, Or.inr hn⟩))
    refine ⟨root_image cs u hr.1.1, fun j => ?_⟩
    have happ : ∀ v : B →₀ ℝ, v j = Finsupp.applyAddHom j v := fun _ => rfl
    rw [hrs, map_sum, happ, map_sum]
    apply Finset.sum_nonneg
    intro x hx
    rw [← happ, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc₀ x hx) ((hterm x hx).2 j)
  · intro h a ha
    obtain ⟨haC, hn | hn⟩ := (mem_tY cs Y u C a).1 ha
    · exact hdf (Finset.mem_filter.mpr ⟨haC, hn⟩)
    · by_contra haf
      have hp : wallR cs Y C a ∈ PiY cs Y f := by
        rw [← hw]
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨haC, haf⟩)
      exact ((hD B W M cs _ u hp.1.1).1 (h _ hp.1)) hn

/-- Count the shortest representatives in a stabilizer of a smaller face. -/
theorem relative_index (h1 : L35I) (h2 : L35II) (hD : DICH)
    (d f : Finset (B →₀ ℝ)) (hdf : d ⊆ f) (p : W → Prop) [DecidablePred p]
    (hp : ∀ u, p u ↔ ∀ r ∈ PhiY cs Y f, ρ cs u r ∈ positiveRoots cs) :
    Nat.card W / (WY cs Y f).card =
      (Nat.card W / (WY cs Y d).card) * ((WY cs Y d).filter p).card := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let A := WY cs Y d
  let U := A.filter p
  let F := faceX cs Y f
  have closed (u) (hu : u ∈ A) (g) (hg : g ∈ WY cs Y f) : u * g ∈ A := by
    apply (mem_WY cs Y d _).2
    intro a ha
    rw [map_mul]
    change ρ cs u (ρ cs g (Y a)) = _
    rw [(mem_WY cs Y f g).1 hg a (hdf ha), (mem_WY cs Y d u).1 hu a ha]
  have shorter {u v : W} (hu : p u) (he : F v = F u) (hne : v ≠ u) :
      cs.length u < cs.length v := by
    have hg := (same_face cs Y).1 he
    have hg1 : u⁻¹ * v ≠ 1 := by
      intro h
      apply hne
      calc
        v = u * (u⁻¹ * v) := (mul_inv_cancel_left _ _).symm
        _ = u := by rw [h, mul_one]
    simpa only [mul_inv_cancel_left] using h2 B W M cs χ b f u ((hp u).1 hu) _ hg hg1
  have hinj : Set.InjOn F (↑U) := by
    intro u hu v hv he
    by_contra hn
    exact (lt_asymm (shorter (Finset.mem_filter.mp hu).2 he.symm (Ne.symm hn)))
      (shorter (Finset.mem_filter.mp hv).2 he hn)
  have himage : U.image F = A.image F := by
    apply Finset.Subset.antisymm (Finset.image_mono F (Finset.filter_subset _ _))
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    let S := A.filter (fun v => F v = F w)
    have hne : S.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image S cs.length hne
    obtain ⟨huA, he⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huA, (hp u).2 ?_⟩, he⟩
    intro r hr
    apply (hD B W M cs r u hr.1).2
    intro hn
    obtain ⟨s, hs, hlen⟩ := h1 B W M cs r hr.1
    have hsf := (mem_WY cs Y f s).2 (fun a ha => hs _ (hr.2 a ha))
    have he' : F (u * s) = F u := (same_face cs Y).2 (by simpa using hsf)
    have hus : u * s ∈ S := Finset.mem_filter.mpr ⟨closed u huA s hsf, he'.trans he⟩
    exact (not_lt_of_ge (hmin _ hus)) (hlen u hn)
  have hcount : A.card = U.card * (WY cs Y f).card := by
    rw [← Finset.card_image_of_injOn hinj, himage]
    exact orbit_multiplicity cs Y f A closed
  have htotal : Nat.card W = (Finset.univ.image (faceX cs Y d)).card * A.card := by
    simpa [Nat.card_eq_fintype_card, A] using
      orbit_multiplicity cs Y d Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  change Nat.card W / _ = (Nat.card W / A.card) * U.card
  rw [htotal, Nat.mul_div_cancel _ (stabilizer_card_pos cs Y d), hcount, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (stabilizer_card_pos cs Y f)]

/-- The negative walls outside the forced labels are counted without
multiplicity by the simple roots in the descent polynomial. -/
theorem restriction_card (hW : WALLY) {C : Finset (B →₀ ℝ)}
    (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B)
    (hw : (↑((C \ DY cs Y C).image (wallR cs Y C)) : Set (B →₀ ℝ)) = PiY cs Y (DY cs Y C))
    (v : W) :
    (tY cs Y v C).card = (DY cs Y C).card +
      ((aPos cs).filter fun r => r ∈ PiY cs Y (DY cs Y C) ∧ IsNegRoot cs (ρ cs v r)).card := by
  classical
  let d := DY cs Y C
  let t := tY cs Y v C
  have outside {a} (ha : a ∈ t \ d) : a ∈ C \ d := by
    obtain ⟨hat, had⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨((mem_tY cs Y v C a).1 hat).1, had⟩
  have hinj : Set.InjOn (wallR cs Y C) (↑(t \ d)) := by
    intro a ha a' ha' he
    by_contra hn
    obtain ⟨haC, _⟩ := Finset.mem_sdiff.mp (outside ha)
    obtain ⟨ha'C, ha'd⟩ := Finset.mem_sdiff.mp (outside ha')
    have hz := (hW B W M cs χ b C hC hc a haC).2 a' ha'C (Ne.symm hn)
    rw [he] at hz
    have hs := (sign_condition cs Y C d).2 (Finset.Subset.refl _) a' ha'C ha'd
    simp [wallSign, hz] at hs
  have he : (t \ d).image (wallR cs Y C) =
      (aPos cs).filter (fun r => r ∈ PiY cs Y d ∧ IsNegRoot cs (ρ cs v r)) := by
    ext r
    constructor
    · intro hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      have hp : wallR cs Y C a ∈ PiY cs Y d := by
        rw [← hw]
        exact Finset.mem_image_of_mem _ (outside ha)
      obtain ⟨hat, had⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨haC, hn⟩ := (mem_tY cs Y v C a).1 hat
      exact Finset.mem_filter.mpr ⟨(F16.mem_aPos cs _).2 (Or.inl hp.1.1), hp,
        hn.resolve_left (fun hs => had (Finset.mem_filter.mpr ⟨haC, hs⟩))⟩
    · intro hr
      obtain ⟨_, hp, hn⟩ := Finset.mem_filter.mp hr
      rw [← hw] at hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨haC, had⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr
        ⟨(mem_tY cs Y v C a).2 ⟨haC, Or.inr hn⟩, had⟩, rfl⟩
  have hn := Finset.card_sdiff_add_card_eq_card (negative_subset cs Y v C)
  change (t \ d).card + d.card = t.card at hn
  change t.card = d.card + _
  rw [← he, Finset.card_image_of_injOn hinj, Nat.add_comm, hn]

/-- Sum the contributions of the label faces assigned to one cluster. -/
theorem cluster_weight (h1 : L35I) (h2 : L35II) (hW : WALLY) (hP : POSY) (hD : DICH)
    {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B)
    (walls : ∀ f ⊆ C, DY cs Y C ⊆ f →
      (↑((C \ f).image (wallR cs Y C)) : Set (B →₀ ℝ)) = PiY cs Y f) :
    (∑ f ∈ C.powerset.filter (DY cs Y C ⊆ ·),
      ((Nat.card W / (WY cs Y f).card : ℕ) : Polynomial ℤ) *
        (q ^ f.card * (1 - q) ^ (C.card - f.card))) =
      q ^ (DY cs Y C).card * (((Nat.card W / (WY cs Y (DY cs Y C)).card : ℕ) : Polynomial ℤ) *
        DesY cs Y (DY cs Y C)) := by
  classical
  let d := DY cs Y C
  let G := WY cs Y d
  let k := Nat.card W / G.card
  let I := C.powerset.filter (d ⊆ ·)
  let w (f : Finset (B →₀ ℝ)) := q ^ f.card * (1 - q) ^ (C.card - f.card)
  let t (v : W) := tY cs Y v C
  have ht (v : W) : t v ⊆ C := Finset.filter_subset _ _
  have hdC : d ⊆ C := Finset.filter_subset _ _
  have hw := walls d hdC (Finset.Subset.refl _)
  calc
    _ = (k : Polynomial ℤ) * ∑ f ∈ I, ∑ _v ∈ G.filter (fun v => t v ⊆ f), w f := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      obtain ⟨hfC, hdf⟩ := Finset.mem_filter.mp hf
      have hp := restriction_positivity cs χ b hW hP hD hC hc hdf
        (walls f (Finset.mem_powerset.mp hfC) hdf)
      have hi := relative_index cs χ b h1 h2 hD d f hdf (fun v => t v ⊆ f) hp
      rw [hi]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      rfl
    _ = (k : Polynomial ℤ) * ∑ v ∈ G, ∑ f ∈ C.powerset.filter (t v ⊆ ·), w f := by
      congr 1
      apply Finset.sum_comm' (f := fun f _v => w f)
      intro f v
      simp only [I, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hf, _⟩, hv, htf⟩
        exact ⟨⟨hf, htf⟩, hv⟩
      · rintro ⟨⟨hf, htf⟩, hv⟩
        exact ⟨⟨hf, (negative_subset cs Y v C).trans htf⟩, hv, htf⟩
    _ = (k : Polynomial ℤ) * ∑ v ∈ G, q ^ (t v).card := by
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      refine Eq.trans ?_ (interval_weight C (t v) (ht v))
      exact Finset.sum_congr (Finset.filter_congr (fun _ _ => Iff.rfl)) (fun _ _ => rfl)
    _ = (k : Polynomial ℤ) * (q ^ d.card * DesY cs Y d) := by
      congr 1
      unfold DesY
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      change q ^ (tY cs Y v C).card = _
      rw [restriction_card cs χ b hW hC hc hw v, pow_add]
    _ = _ := by change (k : Polynomial ℤ) * (q ^ d.card * _) = q ^ d.card * (k * _); ring

end Roots

/-- Regroup a face sum by the unique interval containing each face. -/
theorem sum_cluster_intervals {α : Type*} [DecidableEq α] (Γ K : Finset (Finset α))
    (d : Finset α → Finset α) (w : Finset α → Polynomial ℤ)
    (hdown : ∀ C ∈ K, ∀ f, f ⊆ C → f ∈ Γ)
    (huniq : ∀ f ∈ Γ, ∃! C, C ∈ K ∧ f ⊆ C ∧ d C ⊆ f) :
    ∑ f ∈ Γ, w f = ∑ C ∈ K, ∑ f ∈ C.powerset.filter (d C ⊆ ·), w f := by
  classical
  let I (C : Finset α) := C.powerset.filter (d C ⊆ ·)
  have hi {f C} : f ∈ I C ↔ f ⊆ C ∧ d C ⊆ f := by simp [I]
  have hΓ : K.biUnion I = Γ := by
    ext f
    constructor
    · intro h
      obtain ⟨C, hC, hf⟩ := Finset.mem_biUnion.mp h
      exact hdown C hC f (hi.mp hf).1
    · intro h
      obtain ⟨C, hC, hf⟩ := (huniq f h).exists
      exact Finset.mem_biUnion.mpr ⟨C, hC, hi.mpr hf⟩
  have hdis : Set.PairwiseDisjoint (↑K) I := by
    intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro f hf hf'
    have h := hi.mp hf
    exact hne ((huniq f (hdown C hC f h.1)).unique ⟨hC, h⟩ ⟨hD, hi.mp hf'⟩)
  rw [← hΓ, Finset.sum_biUnion hdis]

end HXP1P36HAux

theorem P1P36H.unitProof_P1P36H : P1P36H.UNIT_P1P36H := by
  classical
  intro h1 h2 hW hP hD B W _ _ M _ _ cs χ b Γ lt hΓ _ hdown _ hH1 hPi _
  let y := P1OD3.yM χ b
  let K := Γ.filter (fun C => C.card = Fintype.card B)
  let d := P1OD3.DY cs y
  let p (j : ℕ) := (Polynomial.X : Polynomial ℤ) ^ j * (1 - Polynomial.X) ^ (Fintype.card B - j)
  let w (f : Finset (B →₀ ℝ)) :=
    ((Nat.card W / (P1OD3.WY cs y f).card : ℕ) : Polynomial ℤ) * p f.card
  have huniq (f) (hf : f ∈ Γ) : ∃! C, C ∈ K ∧ f ⊆ C ∧ d C ⊆ f := by
    obtain ⟨C, hC, hu⟩ := hH1 f hf
    refine ⟨C, ⟨Finset.mem_filter.mpr hC.1, hC.2.1,
      (HXP1P36HAux.sign_condition cs y C f).1 hC.2.2⟩, ?_⟩
    rintro D ⟨hD', hfD, hdD⟩
    exact hu D ⟨Finset.mem_filter.mp hD', hfD, (HXP1P36HAux.sign_condition cs y D f).2 hdD⟩
  calc
    _ = ∑ f ∈ Γ, w f := HXP1P36HAux.sum_label_orbits cs y Γ p
    _ = ∑ C ∈ K, ∑ f ∈ C.powerset.filter (d C ⊆ ·), w f :=
      HXP1P36HAux.sum_cluster_intervals Γ K d w
        (fun C hC => hdown C (Finset.mem_filter.mp hC).1) huniq
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C hC
      obtain ⟨hCΓ, hc⟩ := Finset.mem_filter.mp hC
      have hw (f) (hf : f ⊆ C) (hd : d C ⊆ f) :=
        hPi f (hdown C hCΓ f hf) C hCΓ hc hf ((HXP1P36HAux.sign_condition cs y C f).2 hd)
      simpa only [w, p, d, y, hc] using
        HXP1P36HAux.cluster_weight cs χ b h1 h2 hW hP hD (hΓ hCΓ) hc hw
