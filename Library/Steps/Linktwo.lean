/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Linkg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LINKC

open Classical LINKG

section Gen

variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C]

/-- The facets of `X` (the simplices with `n` vertices). -/
def topX (X : Finset (Finset V)) (n : ℕ) : Finset (Finset V) := F1.faces X ((n : ℤ) - 1)

/-- `z` is a top cycle of `X`. -/
def CycX (X : Finset (Finset V)) (n : ℕ) (z : Finset V → ℤ) : Prop := F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 2) (fun s => z s.1) = 0

/-- `φ` is a coboundary on the facets of `X`. -/
def CobX (X : Finset (Finset V)) (n : ℕ) (φ : Finset V → ℤ) : Prop := ∃ η : Finset V → ℤ, ∀ s ∈ topX X n, φ s = ∑ v ∈ s, F1.sign s v * η (s.erase v)

/-- Transport along a vertex map `g`, with the sign of the re-sorting of the vertices: on chains `g_*`, on cochains and for an automorphism `g` it is `φ ↦ φ ∘ g⁻¹`. -/
def pushX (X : Finset (Finset V)) (n : ℕ) (g : V → V) (c : Finset V → ℤ) (s : Finset V) : ℤ := ∑ t ∈ (topX X n).filter (fun t => t.image g = s), vs g t * c t

/-- The joining map of `X`: at the facet `s` the sum of `e(s, t) φ(t)` over the facets `t` for which the first copy of `s` and the second copy of `t` span a cone. -/
noncomputable def PhiX (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (mk : Bool → V → C) (ρ : C → U) (X : Finset (Finset V)) (Φ : Finset (Finset C)) (φ : Finset V → ℤ) (s : Finset V) : ℤ :=
  ∑ t ∈ topX X n, if s.image (mk false) ∪ t.image (mk true) ∈ Φ then sgJ β ρ (s.image (mk false)) (t.image (mk true)) * φ t else 0

/-- The form `B(φ, ψ) = <φ, Φ ψ>`. -/
noncomputable def formX (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (mk : Bool → V → C) (ρ : C → U) (X : Finset (Finset V)) (Φ : Finset (Finset C)) (φ ψ : Finset V → ℤ) : ℤ :=
  ∑ s ∈ topX X n, φ s * PhiX n β mk ρ X Φ ψ s

/-- Two copies of the complex `X` in one complete simplicial fan. -/
structure TwoCopies (n : ℕ) (mk : Bool → V → C) (ρ : C → U) (X : Finset (Finset V)) (Φ : Finset (Finset C)) : Prop where
  fan : F75.IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ
  face : ∀ (b : Bool) (s : Finset V), s.image (mk b) ∈ Φ ↔ s ∈ X
  card : ∀ s ∈ X, s.card ≤ n
  mono : ∀ b, StrictMono (mk b)
  ne : ∀ v w, mk false v ≠ mk true w
  all : ∀ a : C, ∃ b v, a = mk b v

/-- the rays of the copy `b` -/
def AX (mk : Bool → V → C) (X : Finset (Finset V)) (b : Bool) : Finset C := (X.biUnion id).image (mk b)

/-- a chain of `X` read on a copy -/
noncomputable def lfX (mk : Bool → V → C) (x : Finset V → ℤ) (c : Finset C) : ℤ := if h : ∃ (b : Bool) (s : Finset V), s.image (mk b) = c then x h.choose_spec.choose else 0

variable {n : ℕ} {β : Module.Basis (Fin (n + n)) ℝ U} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

theorem mk_ne (H : TwoCopies n mk ρ X Φ) {b b' : Bool} {v w : V} (h : mk b v = mk b' w) : b = b' ∧ v = w := by
  cases b <;> cases b'
  · exact ⟨rfl, (H.mono _).injective h⟩
  · exact absurd h (H.ne _ _)
  · exact absurd h.symm (H.ne _ _)
  · exact ⟨rfl, (H.mono _).injective h⟩

theorem lfX_mk (H : TwoCopies n mk ρ X Φ) (x : Finset V → ℤ) (b : Bool) (s : Finset V) : lfX mk x (s.image (mk b)) = x s := by
  have h : ∃ (b' : Bool) (s' : Finset V), s'.image (mk b') = s.image (mk b) := ⟨b, s, rfl⟩
  unfold lfX
  rw [dif_pos h]
  have h1 := h.choose_spec.choose_spec
  congr 1
  set b' := h.choose
  set s' := h.choose_spec.choose
  ext v
  constructor
  · intro hv
    have h2 : mk b' v ∈ s.image (mk b) := h1 ▸ Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, h3⟩ := Finset.mem_image.1 h2
    rwa [← (mk_ne H h3).2]
  · intro hv
    have h2 : mk b v ∈ s'.image (mk b') := by rw [h1]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, h3⟩ := Finset.mem_image.1 h2
    rwa [← (mk_ne H h3).2]

theorem mem_AX (H : TwoCopies n mk ρ X Φ) {b b' : Bool} {v : V} : mk b v ∈ AX mk X b' ↔ b = b' ∧ v ∈ X.biUnion id := by
  unfold AX
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, h⟩; obtain ⟨h1, h2⟩ := mk_ne H h; exact ⟨h1.symm, h2 ▸ hw⟩
  · rintro ⟨rfl, h⟩; exact ⟨v, h, rfl⟩

theorem face_sub {s : Finset V} (hs : s ∈ X) : s ⊆ X.biUnion id := fun _ hv => Finset.mem_biUnion.2 ⟨s, hs, hv⟩

theorem part (H : TwoCopies n mk ρ X Φ) {c : Finset C} (hc : c ∈ Φ) (b : Bool) : ∃ s ∈ X, c ∩ AX mk X b = s.image (mk b) := by
  have h1 : c ∩ AX mk X b = ((X.biUnion id).filter (fun v => mk b v ∈ c)).image (mk b) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, AX]
    constructor
    · rintro ⟨h, v, hv, rfl⟩; exact ⟨v, ⟨hv, h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact ⟨h, v, hv, rfl⟩
  refine ⟨_, ?_, h1⟩
  rw [← H.face b, ← h1]
  exact H.fan.1.2 c hc _ Finset.inter_subset_left

theorem cover (H : TwoCopies n mk ρ X Φ) {c : Finset C} (hc : c ∈ Φ) : c ⊆ AX mk X false ∪ AX mk X true := by
  intro a ha
  obtain ⟨b, v, rfl⟩ := H.all a
  have h1 : ({v} : Finset V) ∈ X := by
    rw [← H.face b, Finset.image_singleton]
    exact H.fan.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)
  have h2 : v ∈ X.biUnion id := face_sub h1 (Finset.mem_singleton_self v)
  cases b
  · exact Finset.mem_union_left _ ((mem_AX H).2 ⟨rfl, h2⟩)
  · exact Finset.mem_union_right _ ((mem_AX H).2 ⟨rfl, h2⟩)

theorem disjAX (H : TwoCopies n mk ρ X Φ) : Disjoint (AX mk X false) (AX mk X true) := by
  refine Finset.disjoint_left.2 fun a ha ha' => ?_
  obtain ⟨b, v, rfl⟩ := H.all a
  exact absurd (((mem_AX H).1 ha).1.symm.trans ((mem_AX H).1 ha').1) (by decide)

include β in
/-- Two copies of `X` in one fan are in the setting (H) of Theorem G. -/
theorem twoClass (H : TwoCopies n mk ρ X Φ) : TwoClass n ρ Φ (AX mk X false) (AX mk X true) := by
  have key : ∀ c ∈ F1.facets Φ, (c ∩ AX mk X false).card = n ∧ (c ∩ AX mk X true).card = n := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨q, hq⟩ := exists_gen β ρ (AX mk X false ∪ AX mk X true)
    obtain ⟨d, hd, hcd, hd2, -⟩ := into_exists β H.fan (fun c hc => cover H hc) hc1 hq
    have h3 : c.card = n + n := by rw [hc2 d hd hcd, hd2]
    have h4 : ∀ b, (c ∩ AX mk X b).card ≤ n := fun b => by
      obtain ⟨s, hs, h5⟩ := part H hc1 b
      rw [h5, Finset.card_image_of_injective _ (H.mono b).injective]
      exact H.card s hs
    have h5 : (c ∩ AX mk X false).card + (c ∩ AX mk X true).card = c.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right (Finset.disjoint_of_subset_right Finset.inter_subset_right (disjAX H))),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 (cover H hc1)]
    have := h4 false
    have := h4 true
    omega
  exact ⟨H.fan, disjAX H, fun c hc => cover H hc, fun c hc => (key c hc).1, fun c hc => (key c hc).2⟩

theorem topX_card {s : Finset V} (hs : s ∈ topX X n) : s.card = n := by have := (Finset.mem_filter.1 hs).2; omega

theorem mem_topX {s : Finset V} : s ∈ topX X n ↔ s ∈ X ∧ s.card = n := by
  unfold topX F1.faces
  rw [Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem tp_eq (H : TwoCopies n mk ρ X Φ) (b : Bool) : tp Φ (AX mk X b) n = (topX X n).image (fun s => s.image (mk b)) := by
  ext c
  rw [mem_tp, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨s, hs, h4⟩ := part H h1 b
    rw [Finset.inter_eq_left.2 h2] at h4
    refine ⟨s, mem_topX.2 ⟨hs, ?_⟩, h4.symm⟩
    rw [← h3, h4, Finset.card_image_of_injective _ (H.mono b).injective]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := mem_topX.1 hs
    exact ⟨(H.face b s).2 h1, Finset.image_subset_image (face_sub h1), by rw [Finset.card_image_of_injective _ (H.mono b).injective, h2]⟩

theorem img_inj (H : TwoCopies n mk ρ X Φ) (b : Bool) : Function.Injective (fun s : Finset V => s.image (mk b)) := Finset.image_injective (H.mono b).injective

theorem sum_tp (H : TwoCopies n mk ρ X Φ) (b : Bool) (f : Finset C → ℤ) : ∑ c ∈ tp Φ (AX mk X b) n, f c = ∑ s ∈ topX X n, f (s.image (mk b)) := by
  rw [tp_eq H, Finset.sum_image (img_inj H b).injOn]

theorem FF_eq (H : TwoCopies n mk ρ X Φ) (φ : Finset C → ℤ) (s : Finset V) :
    FF β ρ Φ (AX mk X true) φ (s.image (mk false)) = PhiX n β mk ρ X Φ (fun t => φ (t.image (mk true))) s := by
  unfold FF PhiX; rw [sum_tp H]

theorem sign_mono {f : V → C} (hf : StrictMono f) (s : Finset V) (v : V) : F1.sign (s.image f) (f v) = F1.sign s v := by
  unfold F1.sign
  congr 1
  rw [← Finset.card_image_of_injective _ hf.injective]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩; exact ⟨w, ⟨hw, hf.lt_iff_lt.1 h⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hf h⟩

theorem inner_eq (H : TwoCopies n mk ρ X Φ) (b : Bool) (s : Finset V) (g : Finset C → ℤ) :
    ∑ a ∈ s.image (mk b), F1.sign (s.image (mk b)) a * g ((s.image (mk b)).erase a) = ∑ v ∈ s, F1.sign s v * g ((s.erase v).image (mk b)) := by
  rw [Finset.sum_image (H.mono b).injective.injOn]
  exact Finset.sum_congr rfl fun v _ => by rw [sign_mono (H.mono b), Finset.image_erase (H.mono b).injective]

theorem isComplex (H : TwoCopies n mk ρ X Φ) : F1.IsComplex X :=
  ⟨(H.face false ∅).1 (by rw [Finset.image_empty]; exact H.fan.1.1), fun s hs t ht => (H.face false t).1 (H.fan.1.2 _ ((H.face false s).2 hs) _ (Finset.image_subset_image ht))⟩

include β in
theorem cyc_iff (H : TwoCopies n mk ρ X Φ) (b : Bool) (z : Finset C → ℤ) : IsTop Φ (AX mk X b) n z ↔ CycX X n (fun s => z (s.image (mk b))) := by
  rw [isTop_iff (twoClass (β := β) H)]
  refine Iff.trans ?_ (bd_iff (isComplex H) _ _ (by ring) (fun s => z (s.image (mk b)))).symm
  constructor
  · intro h g
    have h1 := h (lfX mk g)
    rw [sum_tp H] at h1
    simp only [inner_eq H, lfX_mk H] at h1
    exact h1
  · intro h g
    rw [sum_tp H]
    simp only [inner_eq H]
    exact h fun r => g (r.image (mk b))

/-- `Φ` is an isomorphism `H^(n-1)(X; ℤ) → H_(n-1)(X; ℤ)`. -/
theorem iso (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) : (∀ φ, CycX X n (PhiX n β mk ρ X Φ φ)) ∧
    (∀ c, CycX X n c → ∃ φ, ∀ s ∈ topX X n, c s = PhiX n β mk ρ X Φ φ s) ∧
    ∀ φ, (∀ s ∈ topX X n, PhiX n β mk ρ X Φ φ s = 0) ↔ CobX X n φ := by
  have H2 := twoClass (β := β) H
  have e1 : ∀ φ : Finset V → ℤ, (fun t : Finset V => lfX mk φ (t.image (mk true))) = φ := fun φ => funext fun t => lfX_mk H φ true t
  refine ⟨fun φ => ?_, fun c hc => ?_, fun φ => ?_⟩
  · have h1 := (cyc_iff (β := β) H false _).1 ((isTop_iff H2 _ _).2 (FF_cycle hn β H2 (lfX mk φ)))
    simp only [FF_eq H, e1] at h1
    exact h1
  · obtain ⟨φ, hφ⟩ := FF_onto hn β H2 ((isTop_iff H2 _ _).1 ((cyc_iff (β := β) H false (lfX mk c)).2 (by simp only [lfX_mk H]; exact hc)))
    refine ⟨fun t => φ (t.image (mk true)), fun s hs => ?_⟩
    rw [← FF_eq H, ← hφ _ (by rw [tp_eq H]; exact Finset.mem_image_of_mem _ hs), lfX_mk H]
  · have h1 := FF_cob' hn β H2 (lfX mk φ)
    rw [tp_eq H, tp_eq H, Finset.forall_mem_image] at h1
    simp only [FF_eq H, e1] at h1
    rw [h1]
    constructor
    · rintro ⟨η, hη⟩
      refine ⟨fun r => η (r.image (mk true)), fun s hs => ?_⟩
      rw [← inner_eq H, ← hη _ (Finset.mem_image_of_mem _ hs), lfX_mk H]
    · rintro ⟨η, hη⟩
      refine ⟨lfX mk η, Finset.forall_mem_image.2 fun s hs => ?_⟩
      rw [lfX_mk H, hη s hs, inner_eq H]
      simp only [lfX_mk H]

end Gen

section Laws

variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C]
  {n : ℕ} {β : Module.Basis (Fin (n + n)) ℝ U} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

theorem vs_mk (H : TwoCopies n mk ρ X Φ) (γ : C → C) (b b' : Bool) (T : V → V) (s : Finset V) (h : ∀ v ∈ s, γ (mk b v) = mk b' (T v)) :
    vs γ (s.image (mk b)) = vs T s := by
  unfold vs
  congr 1
  have h1 : ((s.image (mk b)) ×ˢ (s.image (mk b))).filter (fun p => p.1 < p.2 ∧ γ p.2 < γ p.1) =
      ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ T p.2 < T p.1)).image (fun p => (mk b p.1, mk b p.2)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨⟨v, hv, rfl⟩, w, hw, rfl⟩, h2, h3⟩
      rw [h v hv, h w hw] at h3
      exact ⟨v, w, ⟨⟨hv, hw⟩, (H.mono b).lt_iff_lt.1 h2, (H.mono b').lt_iff_lt.1 h3⟩, rfl, rfl⟩
    · rintro ⟨v, w, ⟨⟨hv, hw⟩, h2, h3⟩, rfl, rfl⟩
      exact ⟨⟨⟨v, hv, rfl⟩, w, hw, rfl⟩, H.mono b h2, by rw [h v hv, h w hw]; exact H.mono b' h3⟩
  rw [h1, Finset.card_image_of_injective]
  rintro ⟨a, b1⟩ ⟨c, d⟩ h2
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  exact Prod.ext ((H.mono b).injective h3) ((H.mono b).injective h4)

theorem vs_id (s : Finset V) : vs (fun v : V => v) s = 1 := by
  unfold vs
  rw [Finset.filter_eq_empty_iff.2 (fun p _ h => lt_asymm h.1 h.2), Finset.card_empty, pow_zero]

/-- an injective vertex map that keeps the fan reflects the cones -/
theorem img_iff {A : Finset C} (hcov : ∀ c ∈ Φ, c ⊆ A) (γ : C → C) (hγ : Set.InjOn γ A) (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ) {c : Finset C} (hc : c ⊆ A) :
    c.image γ ∈ Φ ↔ c ∈ Φ := by
  have key : ∀ c ⊆ A, ∀ c' ⊆ A, c.image γ = c'.image γ → c ⊆ c' := by
    intro c hc c' hc' h v hv
    have h3 : γ v ∈ c'.image γ := by rw [← h]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h3
    rwa [← hγ (hc' hw) (hc hv) hwv]
  have hinj : ∀ c ⊆ A, ∀ c' ⊆ A, c.image γ = c'.image γ → c = c' := fun c hc c' hc' h => Finset.Subset.antisymm (key c hc c' hc' h) (key c' hc' c hc h.symm)
  have hs : Φ.image (fun c => c.image γ) = Φ := Finset.eq_of_subset_of_card_le (fun d hd => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd; exact hΦ c hc) (by
    rw [Finset.card_image_of_injOn (fun c hc c' hc' h => hinj c (hcov c hc) c' (hcov c' hc') h)])
  refine ⟨fun h => ?_, hΦ c⟩
  rw [← hs] at h
  obtain ⟨c', hc', h3⟩ := Finset.mem_image.1 h
  rwa [← hinj c' (hcov c' hc') c hc h3]

theorem push_image {T : V → V} (hT : Set.InjOn T (X.biUnion id : Finset V)) (c : Finset V → ℤ) {t : Finset V} (ht : t ∈ topX X n) :
    pushX X n T c (t.image T) = vs T t * c t := by
  unfold pushX
  refine Finset.sum_eq_single_of_mem t (Finset.mem_filter.2 ⟨ht, rfl⟩) ?_
  intro t' ht' hne
  exfalso
  apply hne
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht'
  have hs := face_sub (mem_topX.1 ht).1
  have hs' := face_sub (mem_topX.1 h1).1
  have key : ∀ a ⊆ X.biUnion id, ∀ b ⊆ X.biUnion id, a.image T = b.image T → a ⊆ b := by
    intro a ha b hb h v hv
    have h3 : T v ∈ b.image T := by rw [← h]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h3
    rwa [← hT (hb hw) (ha hv) hwv]
  exact Finset.Subset.antisymm (key _ hs' _ hs h2) (key _ hs _ hs' h2.symm)

/-- each facet of `X` is the image of a facet under an injective simplicial vertex map -/
theorem top_surj {T : V → V} (hT : Set.InjOn T (X.biUnion id : Finset V)) (hX : ∀ s ∈ X, s.image T ∈ X) : (topX X n).image (fun s => s.image T) = topX X n := by
  have key : ∀ a ⊆ X.biUnion id, ∀ b ⊆ X.biUnion id, a.image T = b.image T → a ⊆ b := by
    intro a ha b hb h v hv
    have h3 : T v ∈ b.image T := by rw [← h]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h3
    rwa [← hT (hb hw) (ha hv) hwv]
  refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2⟩ := mem_topX.1 hs
    exact mem_topX.2 ⟨hX s h1, by rw [Finset.card_image_of_injOn (hT.mono fun v hv => face_sub h1 hv), h2]⟩
  · rw [Finset.card_image_of_injOn]
    intro s hs s' hs' h
    have h1 := face_sub (mem_topX.1 hs).1
    have h2 := face_sub (mem_topX.1 hs').1
    exact Finset.Subset.antisymm (key _ h1 _ h2 h) (key _ h2 _ h1 h.symm)

/-- **The equivariance law.** Vertex maps `T b` on the two copies that come from one invertible linear map `g` and keep the fan: `Φ (T true)_* = sign(det g) (T false)_* Φ`. -/
theorem equi (H : TwoCopies n mk ρ X Φ) (hρ : Set.InjOn ρ (AX mk X false ∪ AX mk X true : Finset C)) (g : U →ₗ[ℝ] U) (hg : Function.Injective g) (γ : C → C) (T : Bool → V → V)
    (hγ : ∀ b v, γ (mk b v) = mk b (T b v)) (hr : ∀ b, ∀ v ∈ X.biUnion id, ρ (mk b (T b v)) = g (ρ (mk b v))) (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ)
    (φ : Finset V → ℤ) {s : Finset V} (hs : s ∈ topX X n) :
    PhiX n β mk ρ X Φ (pushX X n (T true) φ) s = (SignType.sign (LinearMap.det g) : ℤ) * pushX X n (T false) (PhiX n β mk ρ X Φ φ) s := by
  have hin : ∀ b, ∀ v ∈ X.biUnion id, mk b v ∈ AX mk X false ∪ AX mk X true := fun b v hv => by
    cases b
    · exact Finset.mem_union_left _ ((mem_AX H).2 ⟨rfl, hv⟩)
    · exact Finset.mem_union_right _ ((mem_AX H).2 ⟨rfl, hv⟩)
  have himg : ∀ (b : Bool) (s : Finset V), (s.image (mk b)).image γ = (s.image (T b)).image (mk b) := fun b s => by
    rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun v _ => hγ b v
  have hX : ∀ b, ∀ s ∈ X, s.image (T b) ∈ X := fun b s hs => by
    rw [← H.face b, ← himg]; exact hΦ _ ((H.face b s).2 hs)
  have hTv : ∀ b, ∀ v ∈ X.biUnion id, T b v ∈ X.biUnion id := fun b v hv => by
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.1 hv
    exact face_sub (hX b s hs) (Finset.mem_image_of_mem _ hv)
  have hTi : ∀ b, Set.InjOn (T b) (X.biUnion id : Finset V) := fun b v hv w hw h => by
    have h1 : g (ρ (mk b v)) = g (ρ (mk b w)) := by rw [← hr b v hv, ← hr b w hw, h]
    exact (H.mono b).injective (hρ (hin b v hv) (hin b w hw) (hg h1))
  have hmem : ∀ a ∈ AX mk X false ∪ AX mk X true, ∃ b, ∃ v ∈ X.biUnion id, a = mk b v := fun a ha => by
    rcases Finset.mem_union.1 ha with h | h <;> (obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact ⟨_, v, hv, rfl⟩)
  rw [← top_surj (hTi false) (hX false)] at hs
  obtain ⟨r, hr', rfl⟩ := Finset.mem_image.1 hs
  beta_reduce
  rw [push_image (hTi false) _ hr']
  have h1 := FF_aut β (twoClass (β := β) H) g γ (fun a ha a' ha' h => by
      obtain ⟨b, v, hv, rfl⟩ := hmem a ha
      obtain ⟨b', v', hv', rfl⟩ := hmem a' ha'
      rw [hγ, hγ] at h
      obtain ⟨rfl, h2⟩ := mk_ne H h
      rw [hTi b hv hv' h2])
    (fun a ha => by obtain ⟨b, v, hv, rfl⟩ := hmem a ha; rw [hγ, hr b v hv])
    (Finset.image_subset_iff.2 fun a ha => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha; rw [hγ]; exact Finset.mem_image_of_mem _ (hTv _ v hv))
    (Finset.image_subset_iff.2 fun a ha => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha; rw [hγ]; exact Finset.mem_image_of_mem _ (hTv _ v hv))
    hΦ (lfX mk φ) (lfX mk (pushX X n (T true) φ)) (by
      rw [tp_eq H, Finset.forall_mem_image]
      intro t ht
      rw [himg, lfX_mk H, lfX_mk H, push_image (hTi true) _ ht, vs_mk H γ true true (T true) t fun v _ => hγ true v])
    (r.image (mk false)) (by rw [tp_eq H]; exact Finset.mem_image_of_mem _ hr')
  rw [himg, FF_eq H, FF_eq H, vs_mk H γ false false (T false) r fun v _ => hγ false v] at h1
  simp only [lfX_mk H] at h1
  rw [h1, mul_assoc]

/-- **The rotation law.** An invertible linear map `g` with `det g > 0` that carries `ρ₁(v)` to `ρ₂(v)` and `ρ₂(v)` to `ρ₁(R v)`, and keeps the fan: `B(φ, ψ) = (-1)^n B(R ψ, φ)`. -/
theorem rot_law (H : TwoCopies n mk ρ X Φ) (hρ : Set.InjOn ρ (AX mk X false ∪ AX mk X true : Finset C)) (g : U →ₗ[ℝ] U) (hg : 0 < LinearMap.det g)
    (hgi : Function.Injective g) (γ : C → C) (R : V → V) (hγ0 : ∀ v, γ (mk false v) = mk true v) (hγ1 : ∀ v, γ (mk true v) = mk false (R v))
    (hr0 : ∀ v ∈ X.biUnion id, ρ (mk true v) = g (ρ (mk false v))) (hr1 : ∀ v ∈ X.biUnion id, ρ (mk false (R v)) = g (ρ (mk true v)))
    (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ) (φ ψ : Finset V → ℤ) : formX n β mk ρ X Φ φ ψ = (-1) ^ n * formX n β mk ρ X Φ (pushX X n R ψ) φ := by
  have hin : ∀ b, ∀ v ∈ X.biUnion id, mk b v ∈ AX mk X false ∪ AX mk X true := fun b v hv => by
    cases b
    · exact Finset.mem_union_left _ ((mem_AX H).2 ⟨rfl, hv⟩)
    · exact Finset.mem_union_right _ ((mem_AX H).2 ⟨rfl, hv⟩)
  have himg0 : ∀ s : Finset V, (s.image (mk false)).image γ = s.image (mk true) := fun s => by
    rw [Finset.image_image]; exact Finset.image_congr fun v _ => hγ0 v
  have himg1 : ∀ s : Finset V, (s.image (mk true)).image γ = (s.image R).image (mk false) := fun s => by
    rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun v _ => hγ1 v
  have hX : ∀ s ∈ X, s.image R ∈ X := fun s hs => by
    rw [← H.face false, ← himg1]; exact hΦ _ ((H.face true s).2 hs)
  have hTv : ∀ v ∈ X.biUnion id, R v ∈ X.biUnion id := fun v hv => by
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.1 hv
    exact face_sub (hX s hs) (Finset.mem_image_of_mem _ hv)
  have hTi : Set.InjOn R (X.biUnion id : Finset V) := fun v hv w hw h => by
    have h1 : g (ρ (mk true v)) = g (ρ (mk true w)) := by rw [← hr1 v hv, ← hr1 w hw, h]
    exact (H.mono true).injective (hρ (hin true v hv) (hin true w hw) (hgi h1))
  have hmem : ∀ a ∈ AX mk X false ∪ AX mk X true, ∃ b, ∃ v ∈ X.biUnion id, a = mk b v := fun a ha => by
    rcases Finset.mem_union.1 ha with h | h <;> (obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact ⟨_, v, hv, rfl⟩)
  have hγi : Set.InjOn γ (AX mk X false ∪ AX mk X true : Finset C) := fun a ha a' ha' h => by
    obtain ⟨b, v, hv, rfl⟩ := hmem a ha
    obtain ⟨b', v', hv', rfl⟩ := hmem a' ha'
    cases b <;> cases b' <;> simp only [hγ0, hγ1] at h
    · rw [(mk_ne H h).2]
    · exact absurd (mk_ne H h).1 (by decide)
    · exact absurd (mk_ne H h).1 (by decide)
    · rw [hTi hv hv' (mk_ne H h).2]
  have hsub : ∀ b, ∀ {s : Finset V}, s ∈ topX X n → s.image (mk b) ⊆ AX mk X false ∪ AX mk X true := fun b s hs a ha => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact hin b v (face_sub (mem_topX.1 hs).1 hv)
  have hcard : ∀ b, ∀ {s : Finset V}, s ∈ topX X n → (s.image (mk b)).card = n := fun b s hs => by
    rw [Finset.card_image_of_injective _ (H.mono b).injective, topX_card hs]
  have key : ∀ s ∈ topX X n, ∀ t ∈ topX X n,
      (if s.image (mk false) ∪ t.image (mk true) ∈ Φ then sgJ β ρ (s.image (mk false)) (t.image (mk true)) else 0) =
        (-1) ^ n * vs R t * (if (t.image R).image (mk false) ∪ s.image (mk true) ∈ Φ then sgJ β ρ ((t.image R).image (mk false)) (s.image (mk true)) else 0) := by
    intro s hs t ht
    have h1 : (t.image R).image (mk false) ∪ s.image (mk true) ∈ Φ ↔ s.image (mk false) ∪ t.image (mk true) ∈ Φ := by
      rw [← img_iff (fun c hc => cover H hc) γ hγi hΦ (Finset.union_subset (hsub false hs) (hsub true ht)), Finset.image_union, himg0, himg1, Finset.union_comm]
    by_cases h : s.image (mk false) ∪ t.image (mk true) ∈ Φ
    · rw [if_pos h, if_pos (h1.2 h)]
      have h2 := sgJ_aut (ρ := ρ) β g γ (hcard false hs) (hcard true ht) (hγi.mono fun x hx => hsub false hs hx) (hγi.mono fun x hx => hsub true ht hx)
        (fun a ha => by obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha; rw [hγ0]; exact hr0 v (face_sub (mem_topX.1 hs).1 hv))
        (fun a ha => by obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha; rw [hγ1]; exact hr1 v (face_sub (mem_topX.1 ht).1 hv))
      have h3 : (SignType.sign (LinearMap.det g) : ℤ) = 1 := by rw [sign_pos hg]; rfl
      rw [himg0, himg1, vs_mk H γ false true (fun v => v) s fun v _ => hγ0 v, vs_mk H γ true false R t fun v _ => hγ1 v, vs_id, h3, one_mul, one_mul] at h2
      have h4 := sgJ_swap β ρ ((t.image R).image (mk false)) (s.image (mk true))
      rw [h2] at h4
      have h5 : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      linear_combination vs R t * h4 - sgJ β ρ (s.image (mk false)) (t.image (mk true)) * vs_sq R t
    · rw [if_neg h, if_neg (fun h' => h (h1.1 h')), mul_zero]
  have key' : ∀ s ∈ topX X n, ∀ t ∈ topX X n, ∀ x : ℤ,
      (if s.image (mk false) ∪ t.image (mk true) ∈ Φ then sgJ β ρ (s.image (mk false)) (t.image (mk true)) * x else 0) =
        (-1) ^ n * vs R t * (if (t.image R).image (mk false) ∪ s.image (mk true) ∈ Φ then sgJ β ρ ((t.image R).image (mk false)) (s.image (mk true)) * x else 0) := by
    intro s hs t ht x
    have h1 := key s hs t ht
    rw [← ite_zero_mul, h1, ← ite_zero_mul]; ring
  unfold formX PhiX
  conv_rhs => rw [← top_surj (n := n) hTi hX]
  have hinj : Set.InjOn (fun s : Finset V => s.image R) (topX X n) := by
    have h1 := top_surj (n := n) hTi hX
    exact Finset.card_image_iff.1 (by rw [h1])
  rw [Finset.sum_image hinj, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [push_image hTi _ ht, top_surj hTi hX]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [key' s hs t ht]
  split_ifs <;> ring

end Laws

section Link

variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C]
  {n : ℕ} {β : Module.Basis (Fin (n + n)) ℝ U} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

/-- The linking form `V(x, z) = lk(ρ₁ x, ρ₂ z)` of the two copies of `X`. -/
noncomputable def VX (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (mk : Bool → V → C) (ρ : C → U) (X : Finset (Finset V)) (Φ : Finset (Finset C)) (x z : Finset V → ℤ) : ℤ :=
  lk β ρ Φ (AX mk X false) (AX mk X true) (lfX mk x) (lfX mk z)

theorem lk_cg {A1 A2 : Finset C} {x x' z z' : Finset C → ℤ} (h1 : ∀ s ∈ tp Φ A1 n, x s = x' s) (h2 : ∀ t ∈ tp Φ A2 n, z t = z' t) :
    lk β ρ Φ A1 A2 x z = lk β ρ Φ A1 A2 x' z' := by
  unfold lk lkAt
  split_ifs
  · exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => by rw [h1 s hs, h2 t ht]
  · rfl

theorem VX_congr (H : TwoCopies n mk ρ X Φ) {x x' z z' : Finset V → ℤ} (h1 : ∀ s ∈ topX X n, x s = x' s) (h2 : ∀ s ∈ topX X n, z s = z' s) :
    VX n β mk ρ X Φ x z = VX n β mk ρ X Φ x' z' := by
  unfold VX
  refine lk_cg ?_ ?_ <;> rw [tp_eq H, Finset.forall_mem_image] <;> intro s hs <;> rw [lfX_mk H, lfX_mk H]
  · exact h1 s hs
  · exact h2 s hs

theorem VX_phi (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (φ : Finset V → ℤ) {z : Finset V → ℤ} (hz : CycX X n z) :
    VX n β mk ρ X Φ (PhiX n β mk ρ X Φ φ) z = (-1) ^ n * ∑ s ∈ topX X n, φ s * z s := by
  have H2 := twoClass (β := β) H
  have h1 := lk_F hn β H2 (lfX mk φ) ((isTop_iff H2 _ _).1 ((cyc_iff (β := β) H true (lfX mk z)).2 (by simp only [lfX_mk H]; exact hz)))
  rw [sum_tp H] at h1
  simp only [lfX_mk H] at h1
  rw [← h1]
  unfold VX
  refine lk_cg ?_ fun _ _ => rfl
  rw [tp_eq H, Finset.forall_mem_image]
  intro s hs
  rw [lfX_mk H, FF_eq H]
  simp only [lfX_mk H]

/-- The linking form is perfect. -/
theorem VX_perfect (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (l : LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 2)) →ₗ[ℤ] ℤ) :
    ∃ x, CycX X n x ∧ (∀ (z : Finset V → ℤ) (hz : CycX X n z), VX n β mk ρ X Φ x z = l ⟨fun s => z s.1, hz⟩) ∧
      ∀ y, CycX X n y → (∀ (z : Finset V → ℤ) (hz : CycX X n z), VX n β mk ρ X Φ y z = l ⟨fun s => z s.1, hz⟩) → ∀ s ∈ topX X n, y s = x s := by
  have H2 := twoClass (β := β) H
  have hsq : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨L, hL⟩ := extend_fun _ l
  let φ : Finset V → ℤ := fun s => if h : s ∈ topX X n then (-1) ^ n * L (fun j => if (⟨s, h⟩ : F1.faces X ((n : ℤ) - 1)) = j then 1 else 0) else 0
  have h1 : ∀ z : Finset V → ℤ, L (fun s => z s.1) = (-1) ^ n * ∑ t ∈ topX X n, φ t * z t := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ L, Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_coe_sort (topX X n) (fun t => (-1) ^ n * (φ t * z t)))
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : φ s.1 = (-1) ^ n * L (fun j => if s = j then 1 else 0) := dif_pos s.2
    rw [h2, smul_eq_mul]
    linear_combination (-(z s.1 * L (fun j => if s = j then 1 else 0))) * hsq
  have h4 : ∀ (z : Finset V → ℤ) (hz : CycX X n z), VX n β mk ρ X Φ (PhiX n β mk ρ X Φ φ) z = l ⟨fun s => z s.1, hz⟩ := fun z hz => by
    rw [VX_phi hn H φ hz, ← hL, ← h1]
  have hc := (iso (β := β) hn H).1 φ
  refine ⟨PhiX n β mk ρ X Φ φ, hc, h4, fun y hy hyl s hs => ?_⟩
  have hp : ∀ (b : Bool) (z : Finset V → ℤ), CycX X n z → PC (tp Φ (AX mk X b) n) (lfX mk z) := fun b z hz =>
    (isTop_iff H2 _ _).1 ((cyc_iff (β := β) H b (lfX mk z)).2 (by simp only [lfX_mk H]; exact hz))
  have h5 := lk_ext hn β H2 (hp false y hy) (hp false _ hc) 1 (fun z hz => by
    have h7 : CycX X n (fun t => z (t.image (mk true))) := (cyc_iff (β := β) H true z).1 ((isTop_iff H2 _ _).2 hz)
    have h6 : ∀ x : Finset V → ℤ, lk β ρ Φ (AX mk X false) (AX mk X true) (lfX mk x) z = VX n β mk ρ X Φ x (fun t => z (t.image (mk true))) := fun x => by
      unfold VX
      refine lk_cg (fun _ _ => rfl) ?_
      rw [tp_eq H, Finset.forall_mem_image]
      intro t _
      rw [lfX_mk H]
    rw [h6, h6, hyl _ h7, h4 _ h7, one_mul]) (s.image (mk false)) (by rw [tp_eq H]; exact Finset.mem_image_of_mem _ hs)
  rw [lfX_mk H, lfX_mk H, one_mul] at h5
  exact h5

/-- **The rotation law of the linking form.** -/
theorem VX_rot (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (hρ : Set.InjOn ρ (AX mk X false ∪ AX mk X true : Finset C)) (g : U →ₗ[ℝ] U) (hg : 0 < LinearMap.det g)
    (hgi : Function.Injective g) (γ : C → C) (R : V → V) (hγ0 : ∀ v, γ (mk false v) = mk true v) (hγ1 : ∀ v, γ (mk true v) = mk false (R v))
    (hRv : ∀ v ∈ X.biUnion id, R v ∈ X.biUnion id)
    (hr0 : ∀ v ∈ X.biUnion id, ρ (mk true v) = g (ρ (mk false v))) (hr1 : ∀ v ∈ X.biUnion id, ρ (mk false (R v)) = g (ρ (mk true v)))
    (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ) {x z : Finset V → ℤ} (hx : CycX X n x) (hz : CycX X n z) :
    VX n β mk ρ X Φ x z = (-1) ^ n * VX n β mk ρ X Φ (pushX X n R z) x := by
  have hsq : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have I := iso (β := β) hn H
  obtain ⟨φ, hφ⟩ := I.2.1 x hx
  obtain ⟨ψ, hψ⟩ := I.2.1 z hz
  have hcomm : ∀ s ∈ topX X n, pushX X n R z s = PhiX n β mk ρ X Φ (pushX X n R ψ) s := fun s hs => by
    have h1 := equi (β := β) H hρ (g ∘ₗ g) (hgi.comp hgi) (γ ∘ γ) (fun _ => R)
      (fun b v => by cases b <;> simp only [Function.comp_apply, hγ0, hγ1])
      (fun b v hv => by
        cases b
        · rw [LinearMap.comp_apply, ← hr0 v hv, hr1 v hv]
        · rw [LinearMap.comp_apply, ← hr1 v hv, hr0 _ (hRv v hv)])
      (fun c hc => by have h2 := hΦ _ (hΦ c hc); rwa [Finset.image_image] at h2) ψ hs
    rw [LinearMap.det_comp, sign_pos (mul_pos hg hg), SignType.coe_one, one_mul] at h1
    rw [h1]
    unfold pushX
    exact Finset.sum_congr rfl fun t ht => by rw [hψ t (Finset.mem_filter.1 ht).1]
  have e1 : VX n β mk ρ X Φ x z = (-1) ^ n * formX n β mk ρ X Φ φ ψ := by
    rw [VX_congr H hφ hψ, VX_phi hn H φ (I.1 ψ)]; rfl
  have e2 : VX n β mk ρ X Φ (pushX X n R z) x = (-1) ^ n * formX n β mk ρ X Φ (pushX X n R ψ) φ := by
    rw [VX_congr H hcomm hφ, VX_phi hn H _ (I.1 φ)]; rfl
  rw [e1, e2, rot_law (β := β) H hρ g hg hgi γ R hγ0 hγ1 hr0 hr1 hΦ φ ψ]

end Link

/-- The form is not zero. -/
theorem form_ne {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C] {n : ℕ} (β : Module.Basis (Fin (n + n)) ℝ U) {mk : Bool → V → C}
    {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)} (H : TwoCopies n mk ρ X Φ) : ∃ φ ψ, formX n β mk ρ X Φ φ ψ ≠ 0 := by
  have H2 := twoClass (β := β) H
  obtain ⟨q, hq⟩ := exists_gen β ρ (AX mk X false ∪ AX mk X true)
  obtain ⟨c, hc, -, hc2, -⟩ := into_exists β H.fan (fun c hc => cover H hc) H.fan.1.1 hq
  obtain ⟨h1, h2⟩ := H2.facet β hc hc2
  obtain ⟨s, hs, h3⟩ := part H hc false
  obtain ⟨t, ht, h4⟩ := part H hc true
  have h5 : s.image (mk false) ∪ t.image (mk true) = c := by
    rw [← h3, ← h4, ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 (cover H hc)]
  have hs' : s ∈ topX X n := mem_topX.2 ⟨hs, by rw [← h1, h3, Finset.card_image_of_injective _ (H.mono _).injective]⟩
  have ht' : t ∈ topX X n := mem_topX.2 ⟨ht, by rw [← h2, h4, Finset.card_image_of_injective _ (H.mono _).injective]⟩
  refine ⟨fun r => if r = s then 1 else 0, fun r => if r = t then 1 else 0, ?_⟩
  have h6 : formX n β mk ρ X Φ (fun r => if r = s then 1 else 0) (fun r => if r = t then 1 else 0) = sgJ β ρ (s.image (mk false)) (t.image (mk true)) := by
    unfold formX PhiX
    rw [Finset.sum_eq_single_of_mem s hs' (fun r _ hr => by beta_reduce; rw [if_neg hr, zero_mul])]
    beta_reduce
    rw [if_pos rfl, one_mul, Finset.sum_eq_single_of_mem t ht' (fun r _ hr => by rw [if_neg hr, mul_zero, ite_self]), h5, if_pos hc, if_pos rfl, mul_one]
  rw [h6]
  have h7 := sgJ_sq β (det_ne β H2 (s := s.image (mk false)) (t := t.image (mk true)) (by rw [tp_eq H]; exact Finset.mem_image_of_mem _ hs')
    (by rw [tp_eq H]; exact Finset.mem_image_of_mem _ ht') (by rw [h5]; exact hc))
  intro h8
  rw [h8] at h7
  norm_num at h7

section PullDefs

variable {U C0 V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder C0] [LinearOrder V]

/-- the vertex `v` of the copy `b`; the order is lexicographic: first the first copy, then the second copy -/
def mkL (b : Bool) (v : V) : Bool ×ₗ V := toLex (b, v)

/-- the name in the fan of a vertex of a copy -/
def ee (e : Bool → V ↪ C0) (c : Bool ×ₗ V) : C0 := e (ofLex c).1 (ofLex c).2

/-- the ray of a vertex of a copy, as a vector of the subspace `E` -/
noncomputable def rhoE (E : Submodule ℝ U) (σ : C0 → U) (e : Bool → V ↪ C0) (c : Bool ×ₗ V) : E := if h : σ (ee e c) ∈ E then ⟨σ (ee e c), h⟩ else 0

/-- the fan `Ψ`, with the vertices of the two copies of `K` as the names of the rays -/
noncomputable def pullF (Ψ : Finset (Finset C0)) (e : Bool → V ↪ C0) (K : Finset (Finset V)) : Finset (Finset (Bool ×ₗ V)) :=
  (((K.biUnion id).image (mkL false) ∪ (K.biUnion id).image (mkL true)).powerset).filter (fun c => c.image (ee e) ∈ Ψ)

end PullDefs

section Pull

variable {U C0 V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder C0] [LinearOrder V] {E : Submodule ℝ U} {σ : C0 → U} {e : Bool → V ↪ C0}
  {Ψ : Finset (Finset C0)} {K : Finset (Finset V)} {n : ℕ}

theorem ee_inj (dis : ∀ v w, ∀ d ∈ Ψ, e false v ∈ d → e false v ≠ e true w) {a b : Bool ×ₗ V} {d : Finset C0} (hd : d ∈ Ψ) (ha : ee e a ∈ d) (h : ee e a = ee e b) : a = b := by
  obtain ⟨⟨b1, v⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨b2, w⟩, rfl⟩ := toLex.surjective b
  change e b1 v = e b2 w at h
  change e b1 v ∈ d at ha
  cases b1 <;> cases b2
  · rw [(e _).injective h]
  · exact absurd h (dis _ _ d hd ha)
  · exact absurd h.symm (dis _ _ d hd (h ▸ ha))
  · rw [(e _).injective h]

theorem img_mkL (b : Bool) (s : Finset V) : (s.image (mkL b)).image (ee e) = s.image (e b) := by
  rw [Finset.image_image]; exact Finset.image_congr fun _ _ => rfl

theorem mem_names (hcx : F1.IsComplex Ψ) (face : ∀ (b : Bool) (s : Finset V), s.image (e b) ∈ Ψ ↔ s ∈ K) {b : Bool} {v : V} {d : Finset C0} (hd : d ∈ Ψ) (h : e b v ∈ d) :
    mkL b v ∈ (K.biUnion id).image (mkL false) ∪ (K.biUnion id).image (mkL true) := by
  have h1 : ({v} : Finset V) ∈ K := by
    rw [← face b, Finset.image_singleton]; exact hcx.2 d hd _ (Finset.singleton_subset_iff.2 h)
  have h2 : v ∈ K.biUnion id := Finset.mem_biUnion.2 ⟨_, h1, Finset.mem_singleton_self v⟩
  cases b
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h2)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h2)

theorem mem_pullF (hcx : F1.IsComplex Ψ) (face : ∀ (b : Bool) (s : Finset V), s.image (e b) ∈ Ψ ↔ s ∈ K) {c : Finset (Bool ×ₗ V)} : c ∈ pullF Ψ e K ↔ c.image (ee e) ∈ Ψ := by
  unfold pullF
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun a ha => ?_, h⟩⟩
  obtain ⟨⟨b, v⟩, rfl⟩ := toLex.surjective a
  exact mem_names hcx face (b := b) (v := v) h (Finset.mem_image_of_mem (ee e) ha)

theorem pull_surj (hcx : F1.IsComplex Ψ) (face : ∀ (b : Bool) (s : Finset V), s.image (e b) ∈ Ψ ↔ s ∈ K) (cov : ∀ a, {a} ∈ Ψ → ∃ b v, e b v = a) {d : Finset C0} (hd : d ∈ Ψ) :
    ∃ c ∈ pullF Ψ e K, c.image (ee e) = d := by
  have h1 : (((K.biUnion id).image (mkL false) ∪ (K.biUnion id).image (mkL true)).filter (fun x => ee e x ∈ d)).image (ee e) = d := by
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.1 hx).2
    · intro ha
      obtain ⟨b, v, rfl⟩ := cov a (hcx.2 d hd _ (Finset.singleton_subset_iff.2 ha))
      exact ⟨mkL b v, Finset.mem_filter.2 ⟨mem_names hcx face hd ha, ha⟩, rfl⟩
  exact ⟨_, (mem_pullF hcx face).2 (by rw [h1]; exact hd), h1⟩

theorem rhoE_val (hF : F75.IsCompleteFan E σ Ψ) {c : Finset (Bool ×ₗ V)} (hc : c.image (ee e) ∈ Ψ) {a : Bool ×ₗ V} (ha : a ∈ c) : (rhoE E σ e a : U) = σ (ee e a) := by
  have h : σ (ee e a) ∈ E := hF.2.1 _ hc _ (Finset.mem_image_of_mem _ ha)
  unfold rhoE
  rw [dif_pos h]

theorem cone_pull (dis : ∀ v w, ∀ d ∈ Ψ, e false v ∈ d → e false v ≠ e true w) (hF : F75.IsCompleteFan E σ Ψ) {c : Finset (Bool ×ₗ V)} (hc : c.image (ee e) ∈ Ψ) (x : E) :
    x ∈ F75.coneOf (rhoE E σ e) c ↔ (x : U) ∈ F75.coneOf σ (c.image (ee e)) := by
  have hin : ∀ a ∈ c, ∀ b, ee e a = ee e b → a = b := fun a ha b h => ee_inj dis hc (Finset.mem_image_of_mem _ ha) h
  have hinj : Set.InjOn (ee e) c := fun a ha b _ h => hin a ha b h
  constructor
  · rintro ⟨l, hl, rfl⟩
    let l' : C0 → ℝ := fun y => if h : ∃ a ∈ c, ee e a = y then l h.choose else 0
    have hl' : ∀ a ∈ c, l' (ee e a) = l a := fun a ha => by
      have h : ∃ a' ∈ c, ee e a' = ee e a := ⟨a, ha, rfl⟩
      change (if h : ∃ a' ∈ c, ee e a' = ee e a then l h.choose else 0) = l a
      rw [dif_pos h, hin _ h.choose_spec.1 a h.choose_spec.2]
    refine ⟨l', Finset.forall_mem_image.2 fun a ha => by rw [hl' a ha]; exact hl a ha, ?_⟩
    rw [Finset.sum_image hinj, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [hl' a ha, Submodule.coe_smul, rhoE_val hF hc ha]
  · rintro ⟨l, hl, hx⟩
    refine ⟨fun a => l (ee e a), fun a ha => hl _ (Finset.mem_image_of_mem _ ha), Subtype.ext ?_⟩
    rw [hx, Finset.sum_image hinj, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [Submodule.coe_smul, rhoE_val hF hc ha]

/-- A complete simplicial fan in a subspace `E` whose rays are two copies of the vertices of `K`, as a fan with two copies of `K`. -/
theorem pull_copies (hF : F75.IsCompleteFan E σ Ψ) (face : ∀ (b : Bool) (s : Finset V), s.image (e b) ∈ Ψ ↔ s ∈ K) (hcard : ∀ s ∈ K, s.card ≤ n)
    (dis : ∀ v w, ∀ d ∈ Ψ, e false v ∈ d → e false v ≠ e true w) (cov : ∀ a, {a} ∈ Ψ → ∃ b v, e b v = a) : TwoCopies n mkL (rhoE E σ e) K (pullF Ψ e K) := by
  have hcx := hF.1
  refine ⟨⟨⟨?_, ?_⟩, fun _ _ _ _ => Submodule.mem_top, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩, fun b s => ?_, hcard, fun b v w h => ?_, fun v w h => ?_, fun a => ?_⟩
  · rw [mem_pullF hcx face, Finset.image_empty]; exact hcx.1
  · intro c hc t ht
    rw [mem_pullF hcx face] at hc ⊢
    exact hcx.2 _ hc _ (Finset.image_subset_image ht)
  · rw [mem_pullF hcx face] at hc
    refine LinearIndependent.of_comp E.subtype ?_
    have h1 := (hF.2.2.1 _ hc).comp (fun a : c => (⟨ee e a.1, Finset.mem_image_of_mem _ a.2⟩ : c.image (ee e))) (fun a b h => Subtype.ext (ee_inj dis hc (Finset.mem_image_of_mem _ a.2) (congrArg Subtype.val h)))
    convert h1 using 1
    funext a
    exact rhoE_val hF hc a.2
  · rw [mem_pullF hcx face] at hc hc'
    have h3 : (c ∩ c').image (ee e) = c.image (ee e) ∩ c'.image (ee e) := Finset.image_inter_of_injOn _ _ (fun a ha b _ h => by
      rcases ha with ha | ha
      · exact ee_inj dis hc (Finset.mem_image_of_mem _ ha) h
      · exact ee_inj dis hc' (Finset.mem_image_of_mem _ ha) h)
    have h4 : (c ∩ c').image (ee e) ∈ Ψ := hcx.2 _ hc _ (Finset.image_subset_image Finset.inter_subset_left)
    ext x
    rw [Set.mem_inter_iff, cone_pull dis hF hc, cone_pull dis hF hc', cone_pull dis hF h4, h3, ← hF.2.2.2.1 _ hc _ hc', Set.mem_inter_iff]
  · obtain ⟨d, hd, hx⟩ := hF.2.2.2.2 x x.2
    obtain ⟨c, hc, rfl⟩ := pull_surj hcx face cov hd
    exact ⟨c, hc, (cone_pull dis hF hd x).2 hx⟩
  · rw [mem_pullF hcx face, img_mkL, face]
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)
  · exact absurd (congrArg (fun a : Bool ×ₗ V => (ofLex a).1) h) (by simp [mkL])
  · exact ⟨(ofLex a).1, (ofLex a).2, rfl⟩

end Pull

section RayInj

variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C] {n : ℕ} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

/-- different rays of a fan have different vectors -/
theorem ray_injC (H : TwoCopies n mk ρ X Φ) : Set.InjOn ρ (AX mk X false ∪ AX mk X true : Finset C) := by
  have h1 : ∀ a ∈ AX mk X false ∪ AX mk X true, ({a} : Finset C) ∈ Φ := fun a ha => by
    rcases Finset.mem_union.1 ha with h | h <;>
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.1 hv
      exact H.fan.1.2 _ ((H.face _ s).2 hs) _ (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hv))
  have h2 : ∀ a, ρ a ∈ F75.coneOf ρ {a} := fun a => ⟨fun _ => 1, fun _ _ => zero_le_one, by rw [Finset.sum_singleton, one_smul]⟩
  intro a ha b hb h
  by_contra hne
  have h3 : ρ a ∈ F75.coneOf ρ ({a} ∩ {b}) := by
    rw [← H.fan.2.2.2.1 _ (h1 a ha) _ (h1 b hb)]
    exact ⟨h2 a, h ▸ h2 b⟩
  rw [Finset.singleton_inter_of_notMem (by simpa using hne)] at h3
  obtain ⟨l, -, h4⟩ := h3
  rw [Finset.sum_empty] at h4
  exact (H.fan.2.2.1 _ (h1 a ha)).ne_zero (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset C)) h4

end RayInj

section Trace

/-- Two endomorphisms of a lattice that are intertwined, up to a sign or a factor `ε`, by an injective endomorphism. -/
theorem trace_twist {Z : Type} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] (A B G : Z →ₗ[ℤ] Z) (ε : ℤ) (hG : Function.Injective G)
    (h : ∀ z, A (G z) = ε • G (B z)) : LinearMap.trace ℤ Z A = ε * LinearMap.trace ℤ Z B := by
  let b := Module.Free.chooseBasis ℤ Z
  let a' := LinearMap.toMatrix b b A
  let b' := LinearMap.toMatrix b b B
  let g' := LinearMap.toMatrix b b G
  have h1 : a' * g' = ε • (g' * b') := by
    change LinearMap.toMatrix b b A * LinearMap.toMatrix b b G = ε • (LinearMap.toMatrix b b G * LinearMap.toMatrix b b B)
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_smul]
    congr 1
    exact LinearMap.ext fun z => h z
  have h2 : g'.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, h3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    have h4 : G (b.equivFun.symm v) = 0 := by
      apply b.equivFun.injective
      rw [map_zero, ← h3]
      have h5 := LinearMap.toMatrix_mulVec_repr b b G (b.equivFun.symm v)
      have h6 : (b.repr (b.equivFun.symm v) : _ → ℤ) = v := b.equivFun.apply_symm_apply v
      rw [h6] at h5
      exact h5.symm
    have h7 := hG (h4.trans (map_zero G).symm)
    exact b.equivFun.symm.injective (h7.trans (map_zero _).symm)
  have h3 : g'.det * a'.trace = g'.det * (ε * b'.trace) := by
    have e1 : (a' * g' * g'.adjugate).trace = g'.det * a'.trace := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have e2 : (ε • (g' * b') * g'.adjugate).trace = g'.det * (ε * b'.trace) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [← e1, h1, e2]
  rw [LinearMap.trace_eq_matrix_trace ℤ b A, LinearMap.trace_eq_matrix_trace ℤ b B]
  exact mul_left_cancel₀ h2 h3

variable {U V C : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V] [LinearOrder C]
  {n : ℕ} {β : Module.Basis (Fin (n + n)) ℝ U} {mk : Bool → V → C} {ρ : C → U} {X : Finset (Finset V)} {Φ : Finset (Finset C)}

/-- The lattice `H_(n-1)(X; ℤ)` of the top cycles of `X`. -/
abbrev ZX (X : Finset (Finset V)) (n : ℕ) : Submodule ℤ (F1.Chains X ((n : ℤ) - 1)) := LinearMap.ker (F1.bd X ((n : ℤ) - 1) ((n : ℤ) - 2))

/-- a chain as a function on all sets of vertices: `0` outside the facets -/
noncomputable def ex (x : F1.Chains X ((n : ℤ) - 1)) (s : Finset V) : ℤ := if h : s ∈ topX X n then x ⟨s, h⟩ else 0

theorem ex_at (x : F1.Chains X ((n : ℤ) - 1)) (s : F1.faces X ((n : ℤ) - 1)) : ex x s.1 = x s := dif_pos s.2

theorem ex_cyc (x : F1.Chains X ((n : ℤ) - 1)) : CycX X n (ex x) ↔ x ∈ ZX X n := by
  rw [LinearMap.mem_ker]
  unfold CycX
  rw [show (fun s : F1.faces X ((n : ℤ) - 1) => ex x s.1) = x from funext fun s => ex_at x s]

theorem cyc_pair (H : TwoCopies n mk ρ X Φ) {z : Finset V → ℤ} (hz : CycX X n z) {φ : Finset V → ℤ} (hφ : CobX X n φ) : ∑ s ∈ topX X n, z s * φ s = 0 := by
  obtain ⟨η, hη⟩ := hφ
  rw [← (bd_iff (isComplex H) _ _ (by ring) z).1 hz η]
  exact Finset.sum_congr rfl fun s hs => by rw [hη s hs]

theorem cyc_of_pair (H : TwoCopies n mk ρ X Φ) {z : Finset V → ℤ} (h : ∀ φ, CobX X n φ → ∑ s ∈ topX X n, z s * φ s = 0) : CycX X n z :=
  (bd_iff (isComplex H) _ _ (by ring) z).2 fun η => h _ ⟨η, fun _ _ => rfl⟩

/-- **The trace law.** For vertex maps `T false`, `T true` on the two copies that come from one invertible linear map `g` and keep the fan: the traces of `(T false)_*` and `(T true)_*` on the lattice of the
top cycles of `X` differ by the sign of `det g`. -/
theorem trace_law (hn : 1 ≤ n) (H : TwoCopies n mk ρ X Φ) (hρ : Set.InjOn ρ (AX mk X false ∪ AX mk X true : Finset C)) (g : U →ₗ[ℝ] U) (hg : Function.Injective g) (γ : C → C)
    (T : Bool → V → V) (hγ : ∀ b v, γ (mk b v) = mk b (T b v)) (hr : ∀ b, ∀ v ∈ X.biUnion id, ρ (mk b (T b v)) = g (ρ (mk b v))) (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ)
    (ε : ℤ) (hε : (SignType.sign (LinearMap.det g) : ℤ) = ε) (hε2 : ε * ε = 1) (β : Module.Basis (Fin (n + n)) ℝ U) :
    ∃ T1 T2 : ZX X n →ₗ[ℤ] ZX X n, (∀ z s, (T1 z).1 s = pushX X n (T false) (ex z.1) s.1) ∧ (∀ z s, (T2 z).1 s = pushX X n (T true) (ex z.1) s.1) ∧
      LinearMap.trace ℤ (ZX X n) T1 = ε * LinearMap.trace ℤ (ZX X n) T2 := by
  have I := iso (β := β) hn H
  have hin : ∀ b, ∀ v ∈ X.biUnion id, mk b v ∈ AX mk X false ∪ AX mk X true := fun b v hv => by
    cases b
    · exact Finset.mem_union_left _ ((mem_AX H).2 ⟨rfl, hv⟩)
    · exact Finset.mem_union_right _ ((mem_AX H).2 ⟨rfl, hv⟩)
  have hX : ∀ b, ∀ s ∈ X, s.image (T b) ∈ X := fun b s hs => by
    rw [← H.face b]
    have h1 := hΦ _ ((H.face b s).2 hs)
    rw [Finset.image_image] at h1 ⊢
    rwa [show (mk b ∘ T b) = (γ ∘ mk b) from funext fun v => (hγ b v).symm]
  have hTi : ∀ b, Set.InjOn (T b) (X.biUnion id : Finset V) := fun b v hv w hw h => by
    have h1 : g (ρ (mk b v)) = g (ρ (mk b w)) := by rw [← hr b v hv, ← hr b w hw, h]
    exact (H.mono b).injective (hρ (hin b v hv) (hin b w hw) (hg h1))
  have E : ∀ φ, ∀ s ∈ topX X n, PhiX n β mk ρ X Φ (pushX X n (T true) φ) s = ε * pushX X n (T false) (PhiX n β mk ρ X Φ φ) s := fun φ s hs => by
    rw [equi (β := β) H hρ g hg γ T hγ hr hΦ φ hs, hε]
  have pc : ∀ (R : V → V) {x y : Finset V → ℤ}, (∀ s ∈ topX X n, x s = y s) → ∀ s, pushX X n R x s = pushX X n R y s := fun R x y h s => by
    unfold pushX; exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_filter.1 ht).1]
  have fc : ∀ {x y : Finset V → ℤ}, (∀ s ∈ topX X n, x s = y s) → ∀ s, PhiX n β mk ρ X Φ x s = PhiX n β mk ρ X Φ y s := fun h s => by
    unfold PhiX; exact Finset.sum_congr rfl fun t ht => by rw [h t ht]
  have cg : ∀ {x y : Finset V → ℤ}, (∀ s ∈ topX X n, x s = y s) → CycX X n x → CycX X n y := fun h hx => by
    unfold CycX at hx ⊢
    rwa [show (fun s : F1.faces X ((n : ℤ) - 1) => _) = _ from funext fun s => (h s.1 s.2).symm]
  -- both maps keep the top cycles
  have c1 : ∀ z, CycX X n z → CycX X n (pushX X n (T false) z) := fun z hz => by
    obtain ⟨φ, hφ⟩ := I.2.1 z hz
    refine cg (fun s hs => ?_) (I.1 (fun t => ε * pushX X n (T true) φ t))
    have e1 : PhiX n β mk ρ X Φ (fun t => ε * pushX X n (T true) φ t) s = ε * PhiX n β mk ρ X Φ (pushX X n (T true) φ) s := by
      unfold PhiX; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [e1, E φ s hs, ← mul_assoc, hε2, one_mul]
    exact (pc _ hφ s).symm
  have c2 : ∀ z, CycX X n z → CycX X n (pushX X n (T true) z) := fun z hz => by
    refine cyc_of_pair H fun φ hφ => ?_
    let ψ : Finset V → ℤ := fun t => vs (T true) t * φ (t.image (T true))
    have hinj : Set.InjOn (fun s : Finset V => s.image (T true)) (topX X n) := Finset.card_image_iff.1 (by rw [top_surj (n := n) (hTi true) (hX true)])
    have h1 : ∀ s ∈ topX X n, pushX X n (T true) ψ s = φ s := fun s hs => by
      rw [← top_surj (n := n) (hTi true) (hX true)] at hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      beta_reduce
      rw [push_image (hTi true) _ ht, ← mul_assoc, vs_sq, one_mul]
    have h2 : ∀ s ∈ topX X n, PhiX n β mk ρ X Φ ψ s = 0 := fun s hs => by
      have h3 := E ψ (s.image (T false)) (mem_topX.2 ⟨hX false s (mem_topX.1 hs).1, by
        rw [Finset.card_image_of_injOn ((hTi false).mono fun v hv => face_sub (mem_topX.1 hs).1 hv), topX_card hs]⟩)
      rw [fc h1, (I.2.2 φ).2 hφ _ (mem_topX.2 ⟨hX false s (mem_topX.1 hs).1, by
        rw [Finset.card_image_of_injOn ((hTi false).mono fun v hv => face_sub (mem_topX.1 hs).1 hv), topX_card hs]⟩), push_image (hTi false) _ hs] at h3
      have h4 := vs_sq (T false) s
      linear_combination (-(ε * vs (T false) s)) * h3 - (PhiX n β mk ρ X Φ ψ s) * (vs (T false) s * vs (T false) s) * hε2 - (PhiX n β mk ρ X Φ ψ s) * h4
    have h5 := cyc_pair H hz ((I.2.2 ψ).1 h2)
    conv_lhs => rw [← top_surj (n := n) (hTi true) (hX true)]
    rw [Finset.sum_image hinj, ← h5]
    refine Finset.sum_congr rfl fun t ht => ?_
    beta_reduce
    rw [push_image (hTi true) _ ht]
    ring
  -- the linear maps
  have exa : ∀ (x y : F1.Chains X ((n : ℤ) - 1)) (s : Finset V), ex (x + y) s = ex x s + ex y s := fun x y s => by unfold ex; split_ifs <;> simp
  have exm : ∀ (c : ℤ) (x : F1.Chains X ((n : ℤ) - 1)) (s : Finset V), ex (c • x) s = c * ex x s := fun c x s => by unfold ex; split_ifs <;> simp
  have mkL' : ∀ K : (Finset V → ℤ) → Finset V → ℤ, (∀ x y s, K (fun t => x t + y t) s = K x s + K y s) → (∀ (c : ℤ) x s, K (fun t => c * x t) s = c * K x s) → (∀ z, CycX X n z → CycX X n (K z)) →
      ∃ L : ZX X n →ₗ[ℤ] ZX X n, ∀ z s, (L z).1 s = K (ex z.1) s.1 := fun K ha hm hc =>
    ⟨{ toFun := fun z => ⟨fun s => K (ex z.1) s.1, hc _ ((ex_cyc z.1).2 z.2)⟩
       map_add' := fun x y => Subtype.ext (funext fun s => by
         change K (ex (x.1 + y.1)) s.1 = K (ex x.1) s.1 + K (ex y.1) s.1
         rw [← ha]; congr 1; exact funext fun t => exa _ _ t)
       map_smul' := fun c x => Subtype.ext (funext fun s => by
         change K (ex (c • x.1)) s.1 = c * K (ex x.1) s.1
         rw [← hm]; congr 1; exact funext fun t => exm _ _ t) }, fun _ _ => rfl⟩
  have pa : ∀ R : V → V, (∀ x y s, pushX X n R (fun t => x t + y t) s = pushX X n R x s + pushX X n R y s) ∧ (∀ (c : ℤ) x s, pushX X n R (fun t => c * x t) s = c * pushX X n R x s) := fun R =>
    ⟨fun x y s => by unfold pushX; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring,
      fun c x s => by unfold pushX; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring⟩
  obtain ⟨T1, h1⟩ := mkL' (pushX X n (T false)) (pa _).1 (pa _).2 c1
  obtain ⟨T2, h2⟩ := mkL' (pushX X n (T true)) (pa _).1 (pa _).2 c2
  obtain ⟨G, hG⟩ := mkL' (PhiX n β mk ρ X Φ)
    (fun x y s => by unfold PhiX; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring)
    (fun c x s => by unfold PhiX; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring) (fun z _ => I.1 z)
  refine ⟨T1, T2, h1, h2, trace_twist T1 T2 G ε ?_ fun z => Subtype.ext (funext fun s => ?_)⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have h3 : ∀ s ∈ topX X n, PhiX n β mk ρ X Φ (ex z.1) s = 0 := fun s hs => by
      rw [← hG z ⟨s, hs⟩, hz]; rfl
    have h4 := cyc_pair H ((ex_cyc z.1).2 z.2) ((I.2.2 _).1 h3)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_self_nonneg (ex z.1 s)).1 h4
    refine Subtype.ext (funext fun s => ?_)
    have h6 := h5 s.1 s.2
    rw [ex_at] at h6
    exact mul_self_eq_zero.1 h6
  · change (T1 (G z)).1 s = ε * (G (T2 z)).1 s
    rw [h1, hG]
    have h3 : ∀ t ∈ topX X n, ex (T2 z).1 t = pushX X n (T true) (ex z.1) t := fun t ht => (ex_at _ ⟨t, ht⟩).trans (h2 z ⟨t, ht⟩)
    have h4 : ∀ t ∈ topX X n, ex (G z).1 t = PhiX n β mk ρ X Φ (ex z.1) t := fun t ht => (ex_at _ ⟨t, ht⟩).trans (hG z ⟨t, ht⟩)
    rw [fc h3, E _ s.1 s.2, ← mul_assoc, hε2, one_mul]
    exact pc _ h4 s.1

end Trace

end LINKC
