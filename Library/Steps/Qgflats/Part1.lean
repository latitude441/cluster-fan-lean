/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Hxflatb
public import Library.Steps.W2fuss
public import Library.Steps.P6lkgen
public import Library.Steps.P6thaw
public import Library.Base001.Main
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section ModDelA

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS HXFLAT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## A. Deleting vertices from a flat sheet shelling -/

section Abstract

variable {Q : CoxFactor}

local notation "Lb" => (Q.B →₀ ℝ) × ℕ

/-- Every facet with a late label has an exchange of that label with a smaller key. -/
def LateP (G : Finset (Finset Lb)) (ky : Finset Lb → ℕ) (late : Lb → Prop) : Prop :=
  ∀ C ∈ G, C.card = Fintype.card Q.B → ∀ x ∈ C, late x → ∃ C' ∈ G, C'.card = Fintype.card Q.B ∧ C.erase x ⊆ C' ∧ ky C' < ky C

/-- The sign rule at a label without a smaller exchange. -/
def SignP (G : Finset (Finset Lb)) (y : Lb → (Q.B →₀ ℝ)) (ky : Finset Lb → ℕ) (ε : Lb → ℝ) : Prop :=
  ∀ C ∈ G, C.card = Fintype.card Q.B → ∀ x ∈ C, (∀ C' ∈ G, C'.card = Fintype.card Q.B → C.erase x ⊆ C' → ky C ≤ ky C') →
    ∀ g, IsPosRoot Q g → (∀ a ∈ C, a ≠ x → bf Q g (y a) = 0) → bf Q g (y x) ≠ 0 → 0 < ε x * bf Q g (y x)

/--
What stays has an interval shelling by facets of the old size. -/
theorem flat_del (G : Finset (Finset Lb)) (y : Lb → (Q.B →₀ ℝ)) (ky : Finset Lb → ℕ) (hG0 : ∅ ∈ G)
    (hG : ∀ s ∈ G, ∀ t, t ⊆ s → t ∈ G) (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C)
    (hS' : KeyP Q G y ky) (hW : WallSys Q G y) (late : Lb → Prop) (ε : Lb → ℝ) (hl : LateP G ky late) (hs : SignP G y ky ε) (L : Finset Q.B)
    (K : Finset (Finset (FussVtx Q.B))) (hK : ∀ s, s ∈ K ↔ ∃ f ∈ G, ∃ z, s = sheetFace Q y z f ∧ InFlat Q y L z f)
    (D : Set (FussVtx Q.B)) (K' : Finset (Finset (FussVtx Q.B))) (hK' : ∀ s, s ∈ K' ↔ s ∈ K ∧ ∀ v ∈ s, v ∉ D)
    (hD : ∀ v ∈ D, (∀ i ∈ L, bf Q (simpleRoot i) v.pt = 0) → (∃ f ∈ G, (v.root, v.colour) ∈ f) →
      late (v.root, v.colour) ∨ ∀ i, ε (v.root, v.colour) * bf Q (simpleRoot i) v.pt ≤ 0) :
    IsComplex K' ∧ IvShell K' (Fintype.card Q.B - L.card) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  have hcx : IsComplex K' := by
    refine ⟨(hK' _).2 ⟨(hK _).2 ⟨∅, hG0, 1, by simp [sheetFace], fun a ha => by simp at ha⟩, by simp⟩, fun s hs t hts => ?_⟩
    obtain ⟨hs1, hs2⟩ := (hK' s).1 hs
    obtain ⟨f, hf, z, rfl, hfl⟩ := (hK s).1 hs1
    obtain ⟨g, hg, rfl⟩ := sheet_of_sub Q hts
    exact (hK' _).2 ⟨(hK _).2 ⟨g, hG f hf g hg, z, rfl, fun a ha => hfl a (hg ha)⟩, fun v hv => hs2 v (hts hv)⟩
  refine ⟨hcx, ?_⟩
  let ι := {p : Finset Lb × Q.G // p.1 ∈ G ∧ p.1.card + L.card = Fintype.card Q.B ∧ InFlat Q y L p.2 p.1 ∧ Keeps Q y p.2 p.1}
  have : Finite ι := by
    have : Finite {C : Finset Lb // C ∈ G} := inferInstance
    refine Finite.of_injective (fun i : ι => ((⟨i.1.1, i.2.1⟩, i.1.2) : {C : Finset Lb // C ∈ G} × Q.G)) ?_
    rintro ⟨⟨C, z⟩, h⟩ ⟨⟨C', z'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)
  let F (i : ι) := sheetFace Q y i.1.2 i.1.1
  let kk (i : ι) : ℕ ×ₗ ℕ := toLex (Q.cs.length i.1.2, kyL Q G ky i.1.1)
  let R (i : ι) : Finset (FussVtx Q.B) := (F i).filter fun x => ∃ j, kk j < kk i ∧ (F i).erase x ⊆ F j
  -- the ridge opposite to a deleted vertex lies in an earlier facet
  have early : ∀ i : ι, ∀ v ∈ F i, v ∈ D → ∃ j, kk j < kk i ∧ (F i).erase v ⊆ F j := by
    rintro ⟨⟨f, z⟩, hfG, hfc, hfl, hk⟩ v hv hvD
    obtain ⟨hv1, hv2⟩ := (mem_sheet Q).1 hv
    have hv1 : (v.root, v.colour) ∈ f := hv1
    have hve : v = ⟨(v.root, v.colour).1, (v.root, v.colour).2, grp Q z (y (v.root, v.colour))⟩ := by
      cases v
      simp only [FussVtx.mk.injEq, true_and]
      exact hv2
    have hd := hD v hvD (fun i hi => by rw [hv2]; exact hfl _ hv1 i hi) ⟨f, hfG, hv1⟩
    generalize hx : (v.root, v.colour) = x at hv1 hv2 hve hd
    by_contra hno
    push Not at hno
    obtain ⟨hkr, hkyr⟩ := ridge_least hS' hG hpure hW hfG hfl (Finset.erase_subset x f) (by
      intro f' z' hf' hf'c hf'l hk' hsub hag hlt
      refine hno ⟨(f', z'), hf', hf'c, hf'l, hk'⟩ hlt ?_
      rw [hve]
      exact (erase_sub hv1).trans ((sheet_sub Q).2 ⟨hsub, fun a ha => (hag a ha).symm⟩))
    obtain ⟨C, hC, hc, hfC, hCk⟩ := kyL_mem (ky := ky) (hpure f hfG)
    have hmin : ∀ C' ∈ G, C'.card = Fintype.card Q.B → C.erase x ⊆ C' → ky C ≤ ky C' := by
      intro C' hC' hc' hsub
      rw [hCk, ← hkyr]
      exact kyL_le hC' hc' ((Finset.erase_subset_erase x hfC).trans hsub)
    rcases hd with hd | hd
    · obtain ⟨C', hC', hc', hsub, hlt⟩ := hl C hC hc x (hfC hv1) hd
      exact absurd (hmin C' hC' hc' hsub) (not_le.2 hlt)
    · obtain ⟨g, hg, h1, h2⟩ := hW C hC x (hfC hv1)
      have hp := hs C hC hc x (hfC hv1) hmin g hg h1 h2
      have hzg : IsPosRoot Q (grp Q z g) := by
        refine hkr g ⟨hg.1, ?_⟩ hg
        rintro _ ⟨a, ha, rfl⟩
        exact h1 a (hfC (Finset.mem_of_mem_erase ha)) (Finset.mem_erase.1 ha).1
      rw [← bf_grp Q z, ← hv2, bf_expand, Finset.mul_sum] at hp
      refine absurd hp (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
      have := mul_nonneg (hzg.2 i) (sub_nonneg.2 (hd i))
      nlinarith
  -- so a surviving face has a surviving facet that is not later
  have down : ∀ i : ι, ∀ s, s ⊆ F i → (∀ v ∈ s, v ∉ D) → ∃ j : ι, kk j ≤ kk i ∧ s ⊆ F j ∧ ∀ v ∈ F j, v ∉ D := by
    intro i
    induction h : kk i using WellFoundedLT.induction generalizing i with
    | ind n ih =>
      subst h
      intro s hs hsD
      by_cases hall : ∀ v ∈ F i, v ∉ D
      · exact ⟨i, le_rfl, hs, hall⟩
      · push Not at hall
        obtain ⟨v, hv, hvD⟩ := hall
        obtain ⟨j, hj, hsub⟩ := early i v hv hvD
        obtain ⟨j', h1, h2⟩ := ih _ hj j rfl s (fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => hsD u hu (h ▸ hvD), hs hu⟩)) hsD
        exact ⟨j', h1.trans hj.le, h2⟩
  let ι' := {i : ι // ∀ v ∈ F i, v ∉ D}
  let : Fintype ι' := Fintype.ofFinite ι'
  refine shell_of_key K' hcx _ (fun i : ι' => F i.1) (fun i => R i.1) (fun i => kk i.1) (fun i => (sheet_card Q _ _ _).trans (by have := i.1.2.2.1; omega))
    (fun i => (hK' _).2 ⟨(hK _).2 ⟨_, i.1.2.1, _, rfl, i.1.2.2.2.1⟩, i.2⟩)
    (fun i => Finset.filter_subset _ _) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs1, hs2⟩ := (hK' s).1 hs
    obtain ⟨g, hg, z, rfl, hgl⟩ := (hK s).1 hs1
    obtain ⟨f0, x0, C, hf0, hgf0, -, -, -, -, hc0, hfl0, hag, hk0, -⟩ := complete hS' hG hpure hW hg hgl
    obtain ⟨j, -, hj, hjD⟩ := down ⟨(f0, x0), hf0, hc0, hfl0, keeps_mono hgf0 hk0⟩ _ ((sheet_sub Q).2 ⟨hgf0, fun a ha => (hag a ha).symm⟩) hs2
    exact ⟨⟨j, hjD⟩, hj⟩
  · intro i s hs hr
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.1 hr
    obtain ⟨_, j, hj, hsub⟩ := Finset.mem_filter.1 hx
    obtain ⟨j', h1, h2, h3⟩ := down j s (fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => hxs (h ▸ hu), hs hu⟩)) (fun v hv => i.2 v (hs hv))
    exact ⟨⟨j', h3⟩, h1.trans_lt hj, h2⟩
  · rintro ⟨⟨⟨f, z⟩, hfG, hfc, hfl, hk⟩, hiD⟩ s hs hr
    obtain ⟨g, hgf, rfl⟩ := sheet_of_sub Q hs
    obtain ⟨C, hC, hc, hfC, hCk⟩ := kyL_mem (ky := ky) (hpure f hfG)
    have hrid : ∀ x ∈ f, x ∉ g → Keeps Q y z (f.erase x) ∧ kyL Q G ky (f.erase x) = kyL Q G ky f := by
      intro x hx hxg
      refine ridge_least hS' hG hpure hW hfG hfl (Finset.erase_subset x f) ?_
      intro f' z' hf' hf'c hf'l hk' hsub hag hlt
      have hv : (⟨x.1, x.2, grp Q z (y x)⟩ : FussVtx Q.B) ∈ R ⟨(f, z), hfG, hfc, hfl, hk⟩ := by
        refine Finset.mem_filter.2 ⟨(mem_sheet Q).2 ⟨hx, rfl⟩, ⟨(f', z'), hf', hf'c, hf'l, hk'⟩, hlt, ?_⟩
        exact (erase_sub hx).trans ((sheet_sub Q).2 ⟨hsub, fun a ha => (hag a ha).symm⟩)
      exact hxg ((mem_sheet Q).1 (hr hv)).1
    obtain ⟨hkg, hstrict⟩ := first hS' hC hc hfC hCk hgf hk hrid
    rintro ⟨⟨⟨f', z'⟩, hf', hf'c, hf'l, hk'⟩, hjD⟩ hs'
    obtain ⟨hgf', hag⟩ := (sheet_sub Q).1 hs'
    rcases later hW hG hpure hfc hfl hC hfC hCk hgf hkg hstrict hf' hf'c hf'l hgf' hag with ⟨rfl, rfl⟩ | hlt
    · exact Or.inl rfl
    · exact Or.inr hlt

end Abstract

end QGFlats

end ModDelA

section ModDelB

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS HXFLAT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## B. The rotated windows: `k` half-steps, their frames, codes and signs -/

section Turn

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem slc_last {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : slc Q d b = hh Q) : ∃ i, Q.chi.colour i = d ∧ b = simpleRoot i := by
  obtain ⟨-, -, i, hi⟩ := slc_spec Q hb d
  rw [h] at hi
  have h0 := (SLC.unitProof_SLC.2.2.1 Q (Fr d)).2.1 (hh Q) i _ (le_refl (hh Q)) hi
  rw [Nat.sub_self] at h0
  have he : HXRF.cKb Q (Fr d) b = col Q d b := by cases d <;> rfl
  rw [he] at h0
  rcases h0 with ⟨-, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [inJ_Fr, not_not] at h1
    refine ⟨_, h1, ?_⟩
    rw [← col_col Q d b, h2, map_neg, col_simple Q h1, neg_neg]
  · omega
  · omega

/-- a label without a smaller exchange is in the first `h` positions. -/
theorem min_lt (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ), Face Q m d C → x ∈ C → Min Q m d C x →
    pos Q d x ≠ hh Q + N := by
  induction N with
  | zero =>
    intro d C x hC hx hmin hp
    have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m (hC.1 x hx)).2 h; have := hh_pos Q; omega
    have hs := slc_spec Q (lab_pos Q m (hC.1 x hx)) d
    have h1 : x.2 = 1 := by
      unfold pos at hp
      rw [ite_eq_right h0] at hp
      by_contra hne
      obtain ⟨t, ht⟩ : ∃ t, x.2 = t + 2 := ⟨x.2 - 2, by omega⟩
      rw [ht, show t + 2 - 1 = t + 1 by omega] at hp
      nlinarith [Nat.zero_le (t * hh Q)]
    have h2 : slc Q d x.1 = hh Q := by
      unfold pos at hp
      rw [ite_eq_right h0, h1] at hp
      omega
    obtain ⟨i, hi, he⟩ := slc_last Q (lab_pos Q m (hC.1 x hx)) h2
    have hx' : x = (simpleRoot i, 1) := Prod.ext he h1
    obtain ⟨g, g0, g1, g2⟩ := wall Q m hC hx
    have := sign Q m hm _ d C x g hC hx rfl hmin g0 g1 g2
    rw [hx', vec_snd Q m hi le_rfl hm] at this
    have := g0.2 i
    linarith
  | succ N ih =>
    intro d C x hC hx hmin hp
    have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m (hC.1 x hx)).2 h; omega
    refine ih (!d) _ _ ((face_H Q m hC.1).1 hC) (Finset.mem_image_of_mem _ hx) (min_H Q m hC hx h0 hmin) ?_
    have := pos_H Q m (hC.1 x hx) h0
    omega

theorem transportK (hm : 1 ≤ m) (d : Bool) (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (Lset : (Q.B →₀ ℝ) × ℕ → Prop)
    (P : (Q.B →₀ ℝ) × ℕ → Prop) (φ ψ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (hG : ∀ f, f ∈ G ↔ (∀ a ∈ f, Lset a) ∧ Face Q m d (f.image φ))
    (h1 : ∀ a, Lset a → P (φ a) ∧ ψ (φ a) = a) (h2 : ∀ x, Lab Q m d x → P x → Lset (ψ x) ∧ φ (ψ x) = x)
    (hP1 : ∀ x l, Lab Q m d x → Lab Q m d l → P x → pos Q d l < pos Q d x → P l)
    (hP2 : ∀ C, Face Q m d C → ∀ x ∈ C, Min Q m d C x → P x)
    (hy : ∀ a, Lset a → ∀ r, bf Q r (y a) = 0 ↔ bf Q r (vec Q m d (φ a)) = 0) : KeyP Q G y (fun C => key Q d (C.image φ)) := by
  have inj {a b} (ha : Lset a) (hb : Lset b) (h : φ a = φ b) : a = b := by rw [← (h1 a ha).2, h, (h1 b hb).2]
  have card {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ a ∈ f, Lset a) : (f.image φ).card = f.card :=
    Finset.card_image_of_injOn fun a ha b hb h => inj (hf a ha) (hf b hb) h
  have back {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ a ∈ f, Lset a) {a} (ha : Lset a) : φ a ∈ f.image φ ↔ a ∈ f := by
    refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h
    exact inj (hf b hb) ha he ▸ hb
  intro C hC hc f hfC hr
  obtain ⟨hl, hF⟩ := (hG C).1 hC
  have hlf : ∀ a ∈ f, Lset a := fun a ha => hl a (hfC ha)
  have hcC := (card hl).trans hc
  have hmin : ∀ x ∈ C.image φ, x ∉ f.image φ → Min Q m d (C.image φ) x := by
    intro x' hx' hxf l hlab hlC hp hFl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have hxf' : x ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
    obtain ⟨hb, hbl⟩ := h2 l hlab (hP1 _ l (hF.1 _ hx') hlab (h1 x (hl x hx)).1 hp)
    generalize ψ l = b at hb hbl
    subst hbl
    have hbC : b ∉ C := fun h => hlC (Finset.mem_image_of_mem _ h)
    have he : (insert b (C.erase x)).image φ = insert (φ b) ((C.image φ).erase (φ x)) := by
      rw [Finset.image_insert]
      congr 1
      ext z
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
        exact ⟨fun h => hne (inj (hl w hw) (hl x hx) h), w, hw, rfl⟩
      · rintro ⟨hne, w, hw, rfl⟩
        exact ⟨w, ⟨fun h => hne (h ▸ rfl), hw⟩, rfl⟩
    have hl1 : ∀ a ∈ insert b (C.erase x), Lset a := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hb
      · exact hl a (Finset.mem_of_mem_erase ha)
    obtain ⟨e1, e2⟩ := exchange Q hcC hx' hlC hp
    have := hr x hx hxf' (insert b (C.erase x)) ((hG _).2 ⟨hl1, by rw [he]; exact hFl⟩) (by rw [← card hl1, he, e1]) (Finset.subset_insert _ _)
    dsimp only at this
    rw [he] at this
    omega
  obtain ⟨k1, k2⟩ := key_lemma Q m hm hF hcC (Finset.image_subset_image hfC) hmin
  refine ⟨fun D hD hd hfD hne => ?_, fun r hrp hperp => ?_⟩
  · obtain ⟨hlD, hFD⟩ := (hG D).1 hD
    refine k1 _ hFD ((card hlD).trans hd) (Finset.image_subset_image hfD) fun he => hne ?_
    ext a
    constructor
    · exact fun ha => (back hl (hlD a ha)).1 (he ▸ Finset.mem_image_of_mem _ ha)
    · exact fun ha => (back hlD (hl a ha)).1 (he ▸ Finset.mem_image_of_mem _ ha)
  · obtain ⟨c, g, hg, he⟩ := k2 r hrp (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact (hy a (hlf a ha) r).1 (hperp a ha))
    refine ⟨c ∘ φ, g ∘ φ, fun x hx hxf => ?_, ?_⟩
    · obtain ⟨g1, g2, g3⟩ := hg (φ x) (Finset.mem_image_of_mem _ hx) (fun h => hxf ((back hlf (hl x hx)).1 h))
      refine ⟨g1, g2, fun a ha hax => (hy a (hl a ha) _).2 (g3 (φ a) (Finset.mem_image_of_mem _ ha) fun h => hax (inj (hl a ha) (hl x hx) h))⟩
    · rw [he]
      have hfil : (C.image φ).filter (fun x => x ∉ f.image φ) = (C.filter fun x => x ∉ f).image φ := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hz, hzf⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, fun h => hzf (Finset.mem_image_of_mem _ h)⟩)
        · intro hz
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨haC, haf⟩ := Finset.mem_filter.1 ha
          exact ⟨Finset.mem_image_of_mem _ haC, fun h => haf ((back hlf (hl a haC)).1 h)⟩
      rw [hfil, Finset.sum_image fun a ha b hb h => inj (hl a (Finset.mem_filter.1 ha).1) (hl b (Finset.mem_filter.1 hb).1) h]
      rfl

/-- A label at which no exchange lowers the key is a label without a smaller exchange. -/
theorem minK (d : Bool) (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (Lset : (Q.B →₀ ℝ) × ℕ → Prop)
    (φ ψ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (hG : ∀ f, f ∈ G ↔ (∀ a ∈ f, Lset a) ∧ Face Q m d (f.image φ))
    (h1 : ∀ a, Lset a → ψ (φ a) = a) (h2 : ∀ x, Lab Q m d x → Lset (ψ x) ∧ φ (ψ x) = x)
    {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : C ∈ G) (hc : C.card = Fintype.card Q.B) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C)
    (hr : ∀ C' ∈ G, C'.card = Fintype.card Q.B → C.erase x ⊆ C' → key Q d (C.image φ) ≤ key Q d (C'.image φ)) :
    Min Q m d (C.image φ) (φ x) := by
  have inj {a b} (ha : Lset a) (hb : Lset b) (h : φ a = φ b) : a = b := by rw [← h1 a ha, h, h1 b hb]
  have card {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ a ∈ f, Lset a) : (f.image φ).card = f.card :=
    Finset.card_image_of_injOn fun a ha b hb h => inj (hf a ha) (hf b hb) h
  obtain ⟨hl, hF⟩ := (hG C).1 hC
  have hcC := (card hl).trans hc
  intro l hlab hlC hp hFl
  obtain ⟨hb, hbl⟩ := h2 l hlab
  generalize ψ l = b at hb hbl
  subst hbl
  have hbC : b ∉ C := fun h => hlC (Finset.mem_image_of_mem _ h)
  have he : (insert b (C.erase x)).image φ = insert (φ b) ((C.image φ).erase (φ x)) := by
    rw [Finset.image_insert]
    congr 1
    ext z
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
      exact ⟨fun h => hne (inj (hl w hw) (hl x hx) h), w, hw, rfl⟩
    · rintro ⟨hne, w, hw, rfl⟩
      exact ⟨w, ⟨fun h => hne (h ▸ rfl), hw⟩, rfl⟩
  have hl1 : ∀ a ∈ insert b (C.erase x), Lset a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hb
    · exact hl a (Finset.mem_of_mem_erase ha)
  obtain ⟨e1, e2⟩ := exchange Q hcC (Finset.mem_image_of_mem φ hx) hlC hp
  have := hr (insert b (C.erase x)) ((hG _).2 ⟨hl1, by rw [he]; exact hFl⟩) (by rw [← card hl1, he, e1]) (Finset.subset_insert _ _)
  rw [he] at this
  omega

end Turn

section Frames

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem Yk_perp (k : ℕ) (r : Q.B →₀ ℝ) (a : (Q.B →₀ ℝ) × ℕ) : bf Q r (Yk Q m k a) = 0 ↔ bf Q r (vec Q m (fr k) (ph Q m k a)) = 0 := by
  unfold Yk
  rw [bf_smul, mul_eq_zero, or_iff_right]
  intro h
  have := ep_sq Q m k a
  rw [h] at this
  norm_num at this

/-- The key of a facet after `k` half-steps. -/
noncomputable def kk (k : ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : ℕ := key Q (fr k) (C.image (ph Q m k))

theorem key_k (hm : 1 ≤ m) (k : ℕ) : KeyP Q (gammaM Q.chi m) (Yk Q m k) (kk Q m k) :=
  transportK Q m hm (fr k) (gammaM Q.chi m) (Yk Q m k) (fun a => a ∈ labelsM Q.cs m) (fun _ => True) (ph Q m k) (ps Q m k) (face_k Q m hm k)
    (fun _ ha => ⟨trivial, (lab_k Q m hm k ha).2⟩) (fun x hx _ => lab_k' Q m hm k x hx) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun a _ r => Yk_perp Q m k r a)

theorem wall_k (hm : 1 ≤ m) (k : ℕ) : WallSys Q (gammaM Q.chi m) (Yk Q m k) := by
  intro f hf x hx
  obtain ⟨hl, hF⟩ := (face_k Q m hm k f).1 hf
  obtain ⟨g, hg, h1, h2⟩ := wall Q m hF (Finset.mem_image_of_mem (ph Q m k) hx)
  have inj : ∀ a ∈ f, ∀ b ∈ f, ph Q m k a = ph Q m k b → a = b := fun a ha b hb h => by
    rw [← (lab_k Q m hm k (hl a ha)).2, h, (lab_k Q m hm k (hl b hb)).2]
  exact ⟨g, hg, fun a ha hax => (Yk_perp Q m k g a).2 (h1 _ (Finset.mem_image_of_mem _ ha) fun h => hax (inj a ha x hx h)),
    fun h => h2 ((Yk_perp Q m k g x).1 h)⟩

theorem late_k (hm : 1 ≤ m) (k : ℕ) : LateP (gammaM Q.chi m) (kk Q m k) (fun a => hh Q ≤ pos Q (fr k) (ph Q m k a)) := by
  intro C hC hc x hx hlate
  by_contra hno
  push Not at hno
  have hmin := minK Q m (fr k) (gammaM Q.chi m) (fun a => a ∈ labelsM Q.cs m) (ph Q m k) (ps Q m k) (face_k Q m hm k)
    (fun a ha => (lab_k Q m hm k ha).2) (lab_k' Q m hm k) hC hc hx hno
  obtain ⟨-, hF⟩ := (face_k Q m hm k C).1 hC
  exact min_lt Q m hm (pos Q (fr k) (ph Q m k x) - hh Q) _ _ _ hF (Finset.mem_image_of_mem _ hx) hmin (by omega)

theorem sign_k (hm : 1 ≤ m) (k : ℕ) : SignP (gammaM Q.chi m) (Yk Q m k) (kk Q m k) (ep Q m k) := by
  intro C hC hc x hx hr g hg h1 h2
  have hmin := minK Q m (fr k) (gammaM Q.chi m) (fun a => a ∈ labelsM Q.cs m) (ph Q m k) (ps Q m k) (face_k Q m hm k)
    (fun a ha => (lab_k Q m hm k ha).2) (lab_k' Q m hm k) hC hc hx hr
  obtain ⟨-, hF⟩ := (face_k Q m hm k C).1 hC
  have hp := sign Q m hm _ _ _ _ g hF (Finset.mem_image_of_mem _ hx) rfl hmin hg (fun y hy hne => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact (Yk_perp Q m k g a).1 (h1 a ha fun h => hne (h ▸ rfl))) (fun h => h2 ((Yk_perp Q m k g x).2 h))
  unfold Yk
  rw [bf_smul, ← mul_assoc, ep_sq, one_mul]
  exact hp

/-- One half-step moves each position down by one, cyclically. -/
theorem pos_step (hm : 1 ≤ m) (k : ℕ) {a : (Q.B →₀ ℝ) × ℕ} (ha : a ∈ labelsM Q.cs m) :
    pos Q (fr (k + 1)) (ph Q m (k + 1) a) = if pos Q (fr k) (ph Q m k a) = 0 then m * hh Q + 1 else pos Q (fr k) (ph Q m k a) - 1 := by
  have hl := (lab_k Q m hm k ha).1
  have hl' := (lab_k Q m hm (k + 1) ha).1
  change pos Q (!fr k) (H Q m (fr k) (ph Q m k a)) = _
  by_cases h0 : (ph Q m k a).2 = 0
  · rw [ite_eq_left ((pos_zero Q m hl).2 h0)]
    refine pos_last Q m hl' ?_
    unfold H
    rw [ite_eq_left h0]
  · rw [ite_eq_right (fun h => h0 ((pos_zero Q m hl).1 h))]
    have := pos_H Q m hl h0
    omega

/-- The position after `k` half-steps. -/
theorem pos_k (hm : 1 ≤ m) {a : (Q.B →₀ ℝ) × ℕ} (ha : a ∈ labelsM Q.cs m) (k : ℕ) (hk : k ≤ m * hh Q + 2) :
    pos Q (fr k) (ph Q m k a) = if k ≤ pos Q true (code Q m a) then pos Q true (code Q m a) - k else pos Q true (code Q m a) + (m * hh Q + 2) - k := by
  have hle : pos Q true (code Q m a) ≤ m * hh Q + 1 := pos_le Q m (lab_k Q m hm 0 ha).1
  induction k with
  | zero => simp [fr, ph]
  | succ k ih =>
    rw [pos_step Q m hm k ha, ih (by omega)]
    split <;> split <;> split <;> omega

end Frames

end QGFlats

end ModDelB

section ModDelC

/-! # Statement: deletion of vertices from the parking complex of a flat -/

namespace QGFlats

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `{x : (r, x) = 0 for every r ∈ A}`. For `A` a set of roots this is an intersection of reflecting hyperplanes. -/
noncomputable def flatOf [Fintype B] (M : CoxeterMatrix B) (A : Set (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) :=
  ⨅ r ∈ A, LinearMap.ker (F16.CoxeterMatrix.geometricForm M r)

open Classical in
/-- `X_Y`: the faces of `CPF^(m)(W)` all of whose points lie in `Y`. -/
noncomputable def placedIn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) := (cpfM cs χ m).filter fun s => ∀ v ∈ s, v.pt ∈ Y

open Classical in
/-- `X_Y^+`: the faces of the positive part of `CPF^(m)(W)` all of whose points lie in `Y`. -/
noncomputable def placedInPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) := (cpfMPos cs χ m).filter fun s => ∀ v ∈ s, v.pt ∈ Y

/-- The deletion of the vertices in `D`: the faces without a vertex of `D`. -/
noncomputable def del {V : Type} [LinearOrder V] (K : Finset (Finset V)) (D : Finset V) : Finset (Finset V) := K.filter fun s => Disjoint s D

end Defs

/-- if `|D| ≤ 2m`, then `X_Y` without `D` is pure and shellable, it is Cohen-Macaulay over `ℤ`, and its facets still have
`dim Y` vertices. The same holds for the positive part `X_Y^+` if `|D| ≤ 2m - 1`. -/
def UNIT_DELW : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ A : Set (B →₀ ℝ), A ⊆ roots cs → ∀ D : Finset (FussVtx B),
      (D.card ≤ 2 * m → SHL.Shellable (del (placedIn cs χ m (flatOf M A)) D) ∧ IsCM (del (placedIn cs χ m (flatOf M A)) D) ∧
        dim (del (placedIn cs χ m (flatOf M A)) D) + 1 = (Module.finrank ℝ (flatOf M A) : ℤ)) ∧
      (D.card + 1 ≤ 2 * m → SHL.Shellable (del (placedInPos cs χ m (flatOf M A)) D) ∧ IsCM (del (placedInPos cs χ m (flatOf M A)) D) ∧
        dim (del (placedInPos cs χ m (flatOf M A)) D) + 1 = (Module.finrank ℝ (flatOf M A) : ℤ))

end QGFlats

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS HXFLAT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## C. A flat and a point of it in standard position -/

section Orient

variable (Q : CoxFactor)

theorem mem_flatOf {A : Set (Q.B →₀ ℝ)} {x : Q.B →₀ ℝ} : x ∈ flatOf Q.M A ↔ ∀ r ∈ A, bf Q r x = 0 := by
  unfold flatOf
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact Iff.rfl

theorem finite_roots : (roots Q.cs).Finite := by
  classical
  refine (Set.finite_range fun p : Q.G × Q.B => grp Q p.1 (simpleRoot p.2)).subset ?_
  rintro r ⟨w, i, h⟩
  exact ⟨(w, i), h⟩

/-- A point `η` of the flat near `p`: a root with `(r, p) > 0` has `(r, η) > 0`, and a root orthogonal to `η` is orthogonal to the flat. -/
theorem near_point {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) {p : Q.B →₀ ℝ} (hp : p ∈ flatOf Q.M A) :
    ∃ η ∈ flatOf Q.M A, ∀ r ∈ roots Q.cs, (0 < bf Q r p → 0 < bf Q r η) ∧ (bf Q r η = 0 → ∀ x ∈ flatOf Q.M A, bf Q r x = 0) := by
  obtain ⟨θ, hθ⟩ := HXU06.U06oAux.joint_fixer Q (flatOf Q.M A : Set (Q.B →₀ ℝ))
  have hroot (r) (hr : r ∈ roots Q.cs) (x : Q.B →₀ ℝ) : grp Q (rootRefl Q.cs r) x = x ↔ bf Q r x = 0 := by
    have h := F44.Vert.rootRefl_apply Q.cs hr x
    change grp Q _ x = x - (2 * bf Q r x) • r at h
    rw [h]
    constructor
    · intro he
      have h0 : (2 * bf Q r x) • r = 0 := by simpa using congrArg (fun t => x - t) he
      rcases smul_eq_zero.1 h0 with h0 | h0
      · linarith
      · exact absurd h0 (root_ne_zero Q.cs hr)
    · intro h0
      rw [h0]
      simp
  have hgen (r) (hr : r ∈ roots Q.cs) : bf Q r θ = 0 ↔ ∀ x ∈ flatOf Q.M A, bf Q r x = 0 := by
    rw [← hroot r hr, hθ]
    exact ⟨fun h x hx => (hroot r hr x).1 (h x hx), fun h x hx => (hroot r hr x).2 (h x hx)⟩
  have hθY : θ ∈ flatOf Q.M A := (mem_flatOf Q).2 fun r hr => (hgen r (hA hr)).2 fun x hx => (mem_flatOf Q).1 hx r hr
  have hfin := finite_roots Q
  have hev : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ r ∈ roots Q.cs, bf Q r p ≠ 0 → e * |bf Q r θ| < |bf Q r p| := by
    rw [Filter.eventually_all_finite hfin]
    intro r _
    by_cases h0 : bf Q r p = 0
    · exact Filter.Eventually.of_forall fun e h => absurd h0 h
    · have hc : Filter.Tendsto (fun e : ℝ => e * |bf Q r θ|) (nhds 0) (nhds (0 * |bf Q r θ|)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at hc
      filter_upwards [(hc.eventually (gt_mem_nhds (abs_pos.2 h0))).filter_mono nhdsWithin_le_nhds] with e he _
      exact he
  obtain ⟨e, he, hepos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hepos : 0 < e := hepos
  refine ⟨p + e • θ, Submodule.add_mem _ hp (Submodule.smul_mem _ _ hθY), fun r hr => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := he r hr h.ne'
    rw [abs_of_pos h] at h1
    rw [bf_add, bf_smul]
    have := neg_abs_le (bf Q r θ)
    nlinarith
  · rw [bf_add, bf_smul] at h
    refine (hgen r hr).1 ?_
    by_cases h0 : bf Q r p = 0
    · rw [h0, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_left hepos.ne'
    · exfalso
      have h1 := he r hr h0
      have h2 : bf Q r p = -(e * bf Q r θ) := by linarith
      rw [h2, abs_neg, abs_mul, abs_of_pos hepos] at h1
      exact lt_irrefl _ h1

/-- Every orbit meets the closed negative chamber. -/
theorem to_negative (η : Q.B →₀ ℝ) : ∃ u : Q.G, ∀ i, bf Q (simpleRoot i) (grp Q u η) ≤ 0 := by
  classical
  obtain ⟨u, hu⟩ := Finite.exists_min fun u : Q.G => bf Q (grp Q u η) (v0 Q)
  refine ⟨u, fun i => ?_⟩
  by_contra! h
  have h1 := hu (Q.cs.simple i * u)
  have h2 := F16.Glue.geometricRepresentation_simple_apply Q.cs i (grp Q u η)
  change grp Q (Q.cs.simple i) (grp Q u η) = grp Q u η - (2 * bf Q (simpleRoot i) (grp Q u η)) • simpleRoot i at h2
  have h3 (g a : Q.B →₀ ℝ) (c : ℝ) : bf Q (g - c • a) (v0 Q) = bf Q g (v0 Q) - c * bf Q a (v0 Q) := by
    rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_smul, bf_comm Q (v0 Q) a, bf_comm Q (v0 Q) g, sub_eq_add_neg]
  rw [grp_mul, h2, h3] at h1
  have := mul_pos h (v0_pos Q (simple_pos Q i))
  linarith

/-- an element of `W` carries the flat to a standard flat and the point `p` of the flat into the closed negative chamber. -/
theorem orient {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) {p : Q.B →₀ ℝ} (hp : p ∈ flatOf Q.M A) :
    ∃ (u : Q.G) (L : Finset Q.B), (∀ x, x ∈ flatOf Q.M A ↔ ∀ i ∈ L, bf Q (simpleRoot i) (grp Q u x) = 0) ∧ ∀ i, bf Q (simpleRoot i) (grp Q u p) ≤ 0 := by
  classical
  obtain ⟨η, hη, hn⟩ := near_point Q hA hp
  obtain ⟨u, hu⟩ := to_negative Q η
  have hback (r x : Q.B →₀ ℝ) : bf Q r (grp Q u x) = bf Q (grp Q u⁻¹ r) x := by
    rw [← bf_grp Q u (grp Q u⁻¹ r), grp_inv_cancel]
  have hsr (i : Q.B) : grp Q u⁻¹ (simpleRoot i) ∈ roots Q.cs := root_grp Q _ (simple_pos Q i).1
  refine ⟨u, Finset.univ.filter fun i => bf Q (simpleRoot i) (grp Q u η) = 0, fun x => ⟨fun hx i hi => ?_, fun hx => ?_⟩, fun i => ?_⟩
  · have h := (Finset.mem_filter.1 hi).2
    rw [hback] at h ⊢
    exact (hn _ (hsr i)).2 h x hx
  · refine (mem_flatOf Q).2 fun r hr => ?_
    -- a positive root orthogonal to `u η` is a sum of simple roots of `L`
    have key : ∀ s, IsPosRoot Q s → bf Q s (grp Q u η) = 0 → bf Q s (grp Q u x) = 0 := by
      intro s hs h0
      rw [bf_expand] at h0 ⊢
      have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hs.2 i) (hu i))).1 h0
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases mul_eq_zero.1 (hz i hi) with h | h
      · rw [h, zero_mul]
      · rw [hx i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), mul_zero]
    have h1 : bf Q (grp Q u r) (grp Q u η) = 0 := by
      rw [bf_grp]
      exact (mem_flatOf Q).1 hη r hr
    have h2 : bf Q (grp Q u r) (grp Q u x) = 0 := by
      rcases sign_root Q (root_grp Q u (hA hr)) with h | h
      · exact key _ h h1
      · have := key _ h (by rw [neg_bf, h1, neg_zero])
        rwa [neg_bf, neg_eq_zero] at this
    rwa [bf_grp] at h2
  · by_contra! h
    rw [hback] at h
    have := (hn _ (hsr i)).1 h
    rw [← hback] at this
    exact absurd this (not_lt.2 (hu i))

/-- The dimension of a flat in standard position. -/
theorem flat_rank {A : Set (Q.B →₀ ℝ)} {u : Q.G} {L : Finset Q.B} (h : ∀ x, x ∈ flatOf Q.M A ↔ ∀ i ∈ L, bf Q (simpleRoot i) (grp Q u x) = 0) :
    Module.finrank ℝ (flatOf Q.M A) = Fintype.card Q.B - L.card := by
  classical
  let ρ : (Q.B →₀ ℝ) →ₗ[ℝ] (L → ℝ) := LinearMap.pi fun i => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1)
  let e : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ) := LinearEquiv.ofLinearMap (grp Q u⁻¹) (grp Q u) (LinearMap.ext fun x => grp_cancel_inv u x)
    (LinearMap.ext fun x => grp_inv_cancel u x)
  have hk : flatOf Q.M A = (LinearMap.ker ρ).map (e : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) := by
    ext z
    rw [h, Submodule.mem_map]
    constructor
    · intro hz
      refine ⟨grp Q u z, ?_, grp_cancel_inv u z⟩
      rw [LinearMap.mem_ker]
      funext i
      exact hz i.1 i.2
    · rintro ⟨x, hx, rfl⟩ i hi
      have := congrFun ((LinearMap.mem_ker).1 hx) ⟨i, hi⟩
      change bf Q (simpleRoot i) (grp Q u (grp Q u⁻¹ x)) = 0
      rw [grp_inv_cancel]
      exact this
  rw [hk, LinearEquiv.finrank_map_eq]
  have := rank_flat Q L
  change Module.finrank ℝ (LinearMap.ker ρ) + L.card = _ at this
  omega

end Orient

/-! ## D. One window with at most one deletion -/

section Window

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- if at most one vertex of `D` has its label in the window of `h` positions that starts at `k`, the deletion of `D` from `X_Y` has an interval
shelling by facets with `dim Y` vertices. There is no condition on the vertices of `D` outside the window. -/
theorem window (hm : 1 ≤ m) {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) (k : ℕ) (D : Set (FussVtx Q.B)) (v0 : FussVtx Q.B)
    (h1 : ∀ v ∈ D, (v.root, v.colour) ∈ labelsM Q.cs m → pos Q (fr k) (ph Q m k (v.root, v.colour)) < hh Q → v = v0)
    (K : Finset (Finset (FussVtx Q.B))) (hK : ∀ s, s ∈ K ↔ s ∈ placedIn Q.cs Q.chi m (flatOf Q.M A) ∧ ∀ v ∈ s, v ∉ D) :
    Shellable K ∧ IsCM K ∧ dim K + 1 = (Module.finrank ℝ (flatOf Q.M A) : ℤ) := by
  let p : Q.B →₀ ℝ := if v0.pt ∈ flatOf Q.M A then ep Q m k (v0.root, v0.colour) • v0.pt else 0
  have hp : p ∈ flatOf Q.M A := by
    dsimp only [p]
    split
    · rename_i h
      exact Submodule.smul_mem _ _ h
    · exact Submodule.zero_mem _
  obtain ⟨u, L, hL, hu⟩ := orient Q hA hp
  let D' : Set (FussVtx Q.B) := {v | vmap Q u⁻¹ v ∈ D}
  let K0 := (FLAT.flatPart Q.cs Q.chi m L).filter fun s => ∀ v ∈ s, v ∉ D'
  obtain ⟨hG0, hG, hpure, -⟩ := whole_key Q m hm
  obtain ⟨hc, hiv⟩ := flat_del (Q := Q) (gammaM Q.chi m) (Yk Q m k) (kk Q m k) hG0 hG hpure (key_k Q m hm k) (wall_k Q m hm k) _ (ep Q m k)
    (late_k Q m hm k) (sign_k Q m hm k) L (FLAT.flatPart Q.cs Q.chi m L) (fun s => by
      unfold FLAT.flatPart
      rw [Finset.mem_filter, sheet_k Q m hm k]
      constructor
      · rintro ⟨⟨f, hf, z, rfl⟩, hfl⟩
        refine ⟨f, hf, z, rfl, fun a ha i hi => ?_⟩
        exact hfl ⟨a.1, a.2, grp Q z (Yk Q m k a)⟩ ((mem_sheet Q).2 ⟨ha, rfl⟩) i hi
      · rintro ⟨f, hf, z, rfl, hfl⟩
        refine ⟨⟨f, hf, z, rfl⟩, fun v hv i hi => ?_⟩
        obtain ⟨hv1, hv2⟩ := (mem_sheet Q).1 hv
        rw [hv2]
        exact hfl _ hv1 i hi) D' K0 (fun s => Finset.mem_filter) (by
      intro v hv hvL hvG
      by_cases hlate : hh Q ≤ pos Q (fr k) (ph Q m k (v.root, v.colour))
      · exact Or.inl hlate
      · right
        obtain ⟨f, hf, hvf⟩ := hvG
        have he : vmap Q u⁻¹ v = v0 := h1 _ hv (((face_k Q m hm k f).1 hf).1 _ hvf) (not_le.1 hlate)
        have hr : v0.root = v.root := by rw [← he]; rfl
        have hcl : v0.colour = v.colour := by rw [← he]; rfl
        have hpt : grp Q u v0.pt = v.pt := by rw [← he]; exact grp_inv_cancel u v.pt
        have hY : v0.pt ∈ flatOf Q.M A := (hL _).2 fun i hi => by rw [hpt]; exact hvL i hi
        intro i
        have := hu i
        dsimp only [p] at this
        rw [ite_eq_left hY, map_smul, bf_smul, hpt, hr, hcl] at this
        exact this)
  obtain ⟨hc', hiv'⟩ := ivshell_map (vmap Q u⁻¹) (vmap_inj Q u⁻¹) hc hiv
  have hKe : K0.image (Finset.image (vmap Q u⁻¹)) = K := by
    ext s
    rw [hK, Finset.mem_image]
    unfold placedIn
    rw [Finset.mem_filter]
    have hsh (z : Q.G) (f) : (sheetFace Q (fun a => lam Q a.1) z f).image (vmap Q u⁻¹) = sheetFace Q (fun a => lam Q a.1) (u⁻¹ * z) f := image_sheet Q _ _ _ _
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
      unfold FLAT.flatPart at ht1
      obtain ⟨ht3, ht4⟩ := Finset.mem_filter.1 ht1
      obtain ⟨f, hf, z, rfl⟩ := (mem_cpf_sheet Q m _).1 ht3
      refine ⟨⟨(mem_cpf_sheet Q m _).2 ⟨f, hf, u⁻¹ * z, hsh z f⟩, fun v hv => ?_⟩, fun v hv => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        refine (hL _).2 fun i hi => ?_
        change bf Q (simpleRoot i) (grp Q u (grp Q u⁻¹ w.pt)) = 0
        rw [grp_inv_cancel]
        exact ht4 w hw i hi
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        exact ht2 w hw
    · rintro ⟨⟨hs1, hs2⟩, hs3⟩
      obtain ⟨f, hf, z, rfl⟩ := (mem_cpf_sheet Q m _).1 hs1
      have he : (sheetFace Q (fun a => lam Q a.1) (u * z) f).image (vmap Q u⁻¹) = sheetFace Q (fun a => lam Q a.1) z f := by
        rw [hsh, inv_mul_cancel_left]
      refine ⟨sheetFace Q (fun a => lam Q a.1) (u * z) f, Finset.mem_filter.2 ⟨?_, fun v hv hvD => ?_⟩, he⟩
      · unfold FLAT.flatPart
        refine Finset.mem_filter.2 ⟨(mem_cpf_sheet Q m _).2 ⟨f, hf, _, rfl⟩, fun v hv i hi => ?_⟩
        have h := hs2 (vmap Q u⁻¹ v) (he ▸ Finset.mem_image_of_mem _ hv)
        have := (hL _).1 h i hi
        change bf Q (simpleRoot i) (grp Q u (grp Q u⁻¹ v.pt)) = 0 at this
        rwa [grp_inv_cancel] at this
      · exact hs3 (vmap Q u⁻¹ v) (he ▸ Finset.mem_image_of_mem _ hv) hvD
  rw [hKe] at hc' hiv'
  obtain ⟨e1, e2⟩ := HXSHCMAux.interval_shellable _ _ _ hc' hiv'
  refine ⟨e1, HXSHCMAux.shellable_cm _ _ e1, ?_⟩
  rw [← e2, flat_rank Q hL]

end Window

/-! ## E. Counting windows -/

section Count

open Classical

/-- Few points on a cycle of `ℓ = m h + 2` positions: some window of `h` positions sees at most one of them. -/
theorem sparse_window {V : Type} (D : Finset V) (p : V → ℕ) (m h : ℕ) (hp : ∀ v ∈ D, p v ≤ m * h + 1) (hD : D.card ≤ 2 * m) :
    ∃ k ≤ m * h + 2, (D.filter fun v => (if k ≤ p v then p v - k else p v + (m * h + 2) - k) < h).card ≤ 1 := by
  by_contra! hno
  have h1 : 2 * (m * h + 2) ≤ ∑ k ∈ Finset.range (m * h + 2), (D.filter fun v => (if k ≤ p v then p v - k else p v + (m * h + 2) - k) < h).card := by
    calc 2 * (m * h + 2) = ∑ _k ∈ Finset.range (m * h + 2), 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun k hk => hno k (Finset.mem_range.1 hk).le
  have h2 : ∑ k ∈ Finset.range (m * h + 2), (D.filter fun v => (if k ≤ p v then p v - k else p v + (m * h + 2) - k) < h).card =
      ∑ v ∈ D, ((Finset.range (m * h + 2)).filter fun k => (if k ≤ p v then p v - k else p v + (m * h + 2) - k) < h).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun k v => (if k ≤ p v then p v - k else p v + (m * h + 2) - k) < h
  have h3 : ∀ v ∈ D, ((Finset.range (m * h + 2)).filter fun k => (if k ≤ p v then p v - k else p v + (m * h + 2) - k) < h).card ≤ h := by
    intro v hv
    have := hp v hv
    calc _ ≤ (Finset.range h).card := by
          refine Finset.card_le_card_of_injOn (fun k => if k ≤ p v then p v - k else p v + (m * h + 2) - k) (fun k hk => ?_) ?_
          · exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
          · intro a ha b hb hab
            have ha' := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
            have hb' := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
            dsimp only at hab
            split at hab <;> split at hab <;> omega
      _ = h := Finset.card_range h
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, smul_eq_mul, ← h2] at h4
  have h5 : D.card * h ≤ 2 * m * h := Nat.mul_le_mul_right h hD
  nlinarith

/-- Fewer than `2m` points: one of the `m` blocks `[j h + 1, (j + 1) h]` has at most one of them. -/
theorem sparse_block {V : Type} (D : Finset V) (p : V → ℕ) (m h : ℕ) (hD : D.card + 1 ≤ 2 * m) :
    ∃ j < m, (D.filter fun v => j * h + 1 ≤ p v ∧ p v ≤ (j + 1) * h).card ≤ 1 := by
  by_contra! hno
  have h1 : 2 * m ≤ ∑ j ∈ Finset.range m, (D.filter fun v => j * h + 1 ≤ p v ∧ p v ≤ (j + 1) * h).card := by
    calc 2 * m = ∑ _j ∈ Finset.range m, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j hj => hno j (Finset.mem_range.1 hj)
  have h2 : ∑ j ∈ Finset.range m, (D.filter fun v => j * h + 1 ≤ p v ∧ p v ≤ (j + 1) * h).card =
      ∑ v ∈ D, ((Finset.range m).filter fun j => j * h + 1 ≤ p v ∧ p v ≤ (j + 1) * h).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun j v => j * h + 1 ≤ p v ∧ p v ≤ (j + 1) * h
  have h3 : ∀ v ∈ D, ((Finset.range m).filter fun j => j * h + 1 ≤ p v ∧ p v ≤ (j + 1) * h).card ≤ 1 := by
    intro v _
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 hb
    rcases lt_trichotomy a b with hab | hab | hab
    · have := Nat.mul_le_mul_right h (show a + 1 ≤ b from hab); omega
    · exact hab
    · have := Nat.mul_le_mul_right h (show b + 1 ≤ a from hab); omega
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, smul_eq_mul, ← h2, mul_one] at h4
  omega

end Count

section Final

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem exc {D : Finset (FussVtx Q.B)} {P : FussVtx Q.B → Prop} [DecidablePred P] (h : (D.filter P).card ≤ 1) : ∃ v0, ∀ v ∈ D, P v → v = v0 := by
  rcases (D.filter P).eq_empty_or_nonempty with h0 | ⟨v0, hv0⟩
  · refine ⟨⟨0, 0, 0⟩, fun v hv hp => ?_⟩
    have : v ∈ D.filter P := Finset.mem_filter.2 ⟨hv, hp⟩
    rw [h0] at this
    simp at this
  · exact ⟨v0, fun v hv hp => Finset.card_le_one.1 h v (Finset.mem_filter.2 ⟨hv, hp⟩) v0 hv0⟩

theorem full (hm : 1 ≤ m) {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) (D : Finset (FussVtx Q.B)) (hD : D.card ≤ 2 * m) :
    Shellable (del (placedIn Q.cs Q.chi m (flatOf Q.M A)) D) ∧ IsCM (del (placedIn Q.cs Q.chi m (flatOf Q.M A)) D) ∧
      dim (del (placedIn Q.cs Q.chi m (flatOf Q.M A)) D) + 1 = (Module.finrank ℝ (flatOf Q.M A) : ℤ) := by
  let D1 := D.filter fun v => (v.root, v.colour) ∈ labelsM Q.cs m
  obtain ⟨k, hk, hc⟩ := sparse_window D1 (fun v => pos Q true (code Q m (v.root, v.colour))) m (hh Q)
    (fun v hv => pos_le Q m (lab_k Q m hm 0 (Finset.mem_filter.1 hv).2).1) ((Finset.card_filter_le _ _).trans hD)
  obtain ⟨v0, hv0⟩ := exc Q hc
  refine window Q m hm hA k (↑D) v0 (fun v hv hl hp => hv0 v (Finset.mem_filter.2 ⟨hv, hl⟩) ?_) _ fun s => ?_
  · rwa [pos_k Q m hm hl k hk] at hp
  · unfold del
    rw [Finset.mem_filter, Finset.disjoint_left]
    simp

theorem mem_pos (s : Finset (FussVtx Q.B)) : s ∈ cpfMPos Q.cs Q.chi m ↔ s ∈ cpfM Q.cs Q.chi m ∧ ∀ v ∈ s, v.root ∈ positiveRoots Q.cs := by
  let : Fintype Q.G := Fintype.ofFinite Q.G
  unfold cpfMPos cpfM
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, w, ⟨hf, hp⟩, rfl⟩
    refine ⟨⟨f, w, hf, rfl⟩, fun v hv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact hp a ha
  · rintro ⟨⟨f, w, hf, rfl⟩, hp⟩
    exact ⟨f, w, ⟨hf, fun a ha => hp _ (Finset.mem_image_of_mem _ ha)⟩, rfl⟩

set_option maxHeartbeats 1000000 in
theorem positive (hm : 1 ≤ m) {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) (D : Finset (FussVtx Q.B)) (hD : D.card + 1 ≤ 2 * m) :
    Shellable (del (placedInPos Q.cs Q.chi m (flatOf Q.M A)) D) ∧ IsCM (del (placedInPos Q.cs Q.chi m (flatOf Q.M A)) D) ∧
      dim (del (placedInPos Q.cs Q.chi m (flatOf Q.M A)) D) + 1 = (Module.finrank ℝ (flatOf Q.M A) : ℤ) := by
  obtain ⟨j, hj, hc⟩ := sparse_block D (fun v => pos Q true (code Q m (v.root, v.colour))) m (hh Q) hD
  obtain ⟨v0, hv0⟩ := exc Q hc
  have hjm : (j + 1) * hh Q ≤ m * hh Q := Nat.mul_le_mul_right _ hj
  have hhp := hh_pos Q
  have hj1 : (j + 1) * hh Q = j * hh Q + hh Q := by ring
  refine window Q m hm hA (j * hh Q + 1) {v | v ∈ D ∨ v.root ∉ positiveRoots Q.cs} v0 (fun v hv hl hp => ?_) _ fun s => ?_
  · rw [pos_k Q m hm hl _ (by omega)] at hp
    have hle : pos Q true (code Q m (v.root, v.colour)) ≤ m * hh Q + 1 := pos_le Q m (lab_k Q m hm 0 hl).1
    rcases hv with hv | hv
    · refine hv0 v hv ?_
      split at hp <;> omega
    · exfalso
      have hcod := (mem_labels Q m hm).1 hl
      have hL := cod_lab Q m hcod
      rcases hcod with ⟨h, -⟩ | ⟨i, _, _, h⟩ | ⟨i, _, _, h⟩
      · exact hv h
      · have h0 : pos Q true (code Q m (v.root, v.colour)) = 0 := (pos_zero Q m hL).2 (by rw [h])
        rw [h0] at hp
        split at hp <;> omega
      · have h0 : pos Q true (code Q m (v.root, v.colour)) = m * hh Q + 1 := pos_last Q m hL (by rw [h])
        rw [h0] at hp
        split at hp <;> omega
  · unfold del placedInPos placedIn
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_pos, Finset.disjoint_left]
    simp only [Set.mem_ofPred_eq, not_or, not_not]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      exact ⟨⟨a, c⟩, fun v hv => ⟨d hv, b v hv⟩⟩
    · rintro ⟨⟨a, c⟩, d⟩
      exact ⟨⟨⟨a, fun v hv => (d v hv).2⟩, c⟩, fun v hv => (d v hv).1⟩

end Final

theorem unitProof_DELW : UNIT_DELW := by
  intro B W _ _ M _ _ cs hM χ m hm A hA D
  exact ⟨full ⟨B, M, W, cs, χ, hM⟩ m hm hA D, positive ⟨B, M, W, cs, χ, hM⟩ m hm hA D⟩

end QGFlats

end ModDelC

section ModDelD

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS HXFLAT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## F. A shelling by blocks with a separate direction in each block -/

/-- A set of vertices as the name of a block, with any linear well-order. -/
structure Blk (V : Type) where
  /-- The vertices of the base. -/
  s : Finset V

noncomputable instance (V : Type) : LinearOrder (Blk V) := IsWellOrder.linearOrder WellOrderingRel

instance (V : Type) : WellFoundedLT (Blk V) := ⟨fun a => (WellOrderingRel.isWellOrder (α := Blk V)).wf.apply a⟩

section Blocks

open Classical

variable {Q : CoxFactor}

/-- The labels of a cluster with an exchange that lowers the key. -/
noncomputable def low (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : Finset ((Q.B →₀ ℝ) × ℕ) :=
  C.filter fun x => ∃ C' ∈ G, C'.card = Fintype.card Q.B ∧ C.erase x ⊆ C' ∧ ky C' < ky C

/-- The least cluster over a face. -/
noncomputable def cl (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Finset ((Q.B →₀ ℝ) × ℕ) :=
  if h : ∃ D ∈ G, D.card = Fintype.card Q.B ∧ f ⊆ D ∧ ky D = kyL Q G ky f then h.choose else ∅

variable {G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))} {y : ((Q.B →₀ ℝ) × ℕ) → (Q.B →₀ ℝ)} {ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ}

theorem cl_uniq (hS : KeyP Q G y ky) {f C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : C ∈ G) (hc : C.card = Fintype.card Q.B) (hf : f ⊆ C)
    (hx : ∀ x ∈ C, x ∉ f → x ∉ low G ky C) : ∀ D ∈ G, D.card = Fintype.card Q.B → f ⊆ D → D ≠ C → ky C < ky D :=
  (hS C hC hc f hf fun x hxC hxf C' hC' hc' hsub => by
    by_contra! hlt
    exact hx x hxC hxf (Finset.mem_filter.2 ⟨hxC, C', hC', hc', hsub, hlt⟩)).1

theorem cl_spec (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : f ∈ G) :
    cl G ky f ∈ G ∧ (cl G ky f).card = Fintype.card Q.B ∧ f ⊆ cl G ky f ∧ ky (cl G ky f) = kyL Q G ky f ∧ low G ky (cl G ky f) ⊆ f := by
  have h := kyL_mem (ky := ky) (hpure f hf)
  have he : cl G ky f = h.choose := dite_eq_left h
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  rw [← he] at h1 h2 h3 h4
  refine ⟨h1, h2, h3, h4, fun x hx => ?_⟩
  obtain ⟨hxC, C', hC', hc', hsub, hlt⟩ := Finset.mem_filter.1 hx
  by_contra hxf
  have := kyL_le (ky := ky) hC' hc' (fun a ha => hsub (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ ha), h3 ha⟩))
  omega

theorem cl_eq (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) (hS : KeyP Q G y ky) {f C : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : f ∈ G)
    (hC : C ∈ G) (hc : C.card = Fintype.card Q.B) (hfC : f ⊆ C) (hle : ky C ≤ kyL Q G ky f) : C = cl G ky f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cl_spec (ky := ky) hpure hf
  by_contra hne
  have := cl_uniq hS h1 h2 h3 (fun x _ hxf h => hxf (h5 h)) C hC hc hfC hne
  omega

/-- The direction of a block: `u` puts the flat in standard position, and it makes the wall root at each deleted free vertex of the block negative. -/
def Dir (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : ((Q.B →₀ ℝ) × ℕ) → (Q.B →₀ ℝ)) (ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ) (Y : Set (Q.B →₀ ℝ)) (d : ℕ) (D : Set (FussVtx Q.B)) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (z u : Q.G)
    (L : Finset Q.B) : Prop :=
  (∀ x, x ∈ Y ↔ ∀ i ∈ L, bf Q (simpleRoot i) (grp Q u x) = 0) ∧ d + L.card = Fintype.card Q.B ∧
    ∀ z' : Q.G, (∀ a ∈ low G ky C, grp Q z' (y a) = grp Q z (y a)) → ∀ x ∈ C, x ∉ low G ky C → (⟨x.1, x.2, grp Q z' (y x)⟩ : FussVtx Q.B) ∈ D →
      grp Q z' (y x) ∈ Y → ∀ g, IsPosRoot Q g → (∀ a ∈ C, a ≠ x → bf Q g (y a) = 0) → ¬ IsPosRoot Q (grp Q (u * z') g)

theorem dir_congr {Y : Set (Q.B →₀ ℝ)} {d : ℕ} {D : Set (FussVtx Q.B)} {C : Finset ((Q.B →₀ ℝ) × ℕ)} {z z1 u : Q.G} {L : Finset Q.B}
    (h : Dir G y ky Y d D C z u L) (ha : ∀ a ∈ low G ky C, grp Q z (y a) = grp Q z1 (y a)) : Dir G y ky Y d D C z1 u L :=
  ⟨h.1, h.2.1, fun z' hz' => h.2.2 z' fun a haC => (hz' a haC).trans (ha a haC).symm⟩

theorem block_del (hG0 : ∅ ∈ G) (hG : ∀ s ∈ G, ∀ t, t ⊆ s → t ∈ G) (hpure : ∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C)
    (hS' : KeyP Q G y ky) (hW : WallSys Q G y) (Y : Set (Q.B →₀ ℝ)) (h0Y : (0 : Q.B →₀ ℝ) ∈ Y) (d : ℕ) (D : Set (FussVtx Q.B))
    (hdir : ∀ C ∈ G, C.card = Fintype.card Q.B → ∀ z : Q.G, (∀ a ∈ low G ky C, grp Q z (y a) ∈ Y) → ∃ u L, Dir G y ky Y d D C z u L)
    (K' : Finset (Finset (FussVtx Q.B))) (hK' : ∀ s, s ∈ K' ↔ (∃ f ∈ G, ∃ z, s = sheetFace Q y z f ∧ ∀ a ∈ f, grp Q z (y a) ∈ Y) ∧ ∀ v ∈ s, v ∉ D) :
    IsComplex K' ∧ IvShell K' d := by
  let : Fintype Q.G := Fintype.ofFinite Q.G
  have hcx : IsComplex K' := by
    refine ⟨(hK' _).2 ⟨⟨∅, hG0, 1, by simp [sheetFace], fun a ha => by simp at ha⟩, by simp⟩, fun s hs t hts => ?_⟩
    obtain ⟨⟨f, hf, z, rfl, hfl⟩, hs2⟩ := (hK' s).1 hs
    obtain ⟨g, hg, rfl⟩ := sheet_of_sub Q hts
    exact (hK' _).2 ⟨⟨g, hG f hf g hg, z, rfl, fun a ha => hfl a (hg ha)⟩, fun v hv => hs2 v (hts hv)⟩
  refine ⟨hcx, ?_⟩
  -- one direction for each block
  have hsame (z z1 : Q.G) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : sheetFace Q y z f = sheetFace Q y z1 f ↔ ∀ a ∈ f, grp Q z (y a) = grp Q z1 (y a) :=
    ⟨fun h => ((sheet_sub Q).1 h.subset).2, fun h => sheet_congr Q h⟩
  have hU : ∃ U : Finset ((Q.B →₀ ℝ) × ℕ) → Finset (FussVtx Q.B) → Q.G × Finset Q.B, ∀ C ∈ G, C.card = Fintype.card Q.B → ∀ z : Q.G,
      (∀ a ∈ low G ky C, grp Q z (y a) ∈ Y) → Dir G y ky Y d D C z (U C (sheetFace Q y z (low G ky C))).1 (U C (sheetFace Q y z (low G ky C))).2 := by
    have h1 : ∀ (C : Finset ((Q.B →₀ ℝ) × ℕ)) (b : Finset (FussVtx Q.B)), ∃ p : Q.G × Finset Q.B, ∀ z : Q.G, C ∈ G → C.card = Fintype.card Q.B →
        (∀ a ∈ low G ky C, grp Q z (y a) ∈ Y) → sheetFace Q y z (low G ky C) = b → Dir G y ky Y d D C z p.1 p.2 := by
      intro C b
      by_cases h : ∃ z : Q.G, C ∈ G ∧ C.card = Fintype.card Q.B ∧ (∀ a ∈ low G ky C, grp Q z (y a) ∈ Y) ∧ sheetFace Q y z (low G ky C) = b
      · obtain ⟨z0, a1, a2, a3, a4⟩ := h
        obtain ⟨u, L, hu⟩ := hdir C a1 a2 z0 a3
        exact ⟨(u, L), fun z _ _ _ hb => dir_congr hu ((hsame _ _ _).1 (a4.trans hb.symm))⟩
      · exact ⟨(1, ∅), fun z a1 a2 a3 a4 => (h ⟨z, a1, a2, a3, a4⟩).elim⟩
    choose U hU using h1
    exact ⟨U, fun C hC hc z hz => hU C _ z hC hc hz rfl⟩
  obtain ⟨U, hU⟩ := hU
  let bs (f : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset (FussVtx Q.B) := sheetFace Q y z (low G ky (cl G ky f))
  let uu (f : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Q.G := (U (cl G ky f) (bs f z)).1
  let LL (f : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset Q.B := (U (cl G ky f) (bs f z)).2
  have hUU (f : Finset ((Q.B →₀ ℝ) × ℕ)) (hf : f ∈ G) (z : Q.G) (hz : ∀ a ∈ f, grp Q z (y a) ∈ Y) : Dir G y ky Y d D (cl G ky f) z (uu f z) (LL f z) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := cl_spec (ky := ky) hpure hf
    exact hU _ h1 h2 z fun a ha => hz a (h5 ha)
  -- completion inside a block
  have comp (g : Finset ((Q.B →₀ ℝ) × ℕ)) (hg : g ∈ G) (z : Q.G) (hz : ∀ a ∈ g, grp Q z (y a) ∈ Y) : ∃ (f0 : Finset ((Q.B →₀ ℝ) × ℕ)) (z0 : Q.G), f0 ∈ G ∧ f0.card = d ∧ g ⊆ f0 ∧
      (∀ a ∈ f0, grp Q z0 (y a) ∈ Y) ∧ (∀ a ∈ g, grp Q z0 (y a) = grp Q z (y a)) ∧ cl G ky f0 = cl G ky g ∧ bs f0 z0 = bs g z ∧
      Keeps Q y (uu g z * z0) g ∧ ∀ w : Q.G, (∀ a ∈ g, grp Q w (y a) = grp Q z (y a)) → Q.cs.length (uu g z * z0) ≤ Q.cs.length (uu g z * w) := by
    obtain ⟨e1, e2, e3⟩ := hUU g hg z hz
    set u := uu g z
    set L := LL g z
    obtain ⟨f0, x0, C, hf0, hgf0, hf0C, hC, hc, hmin, hc0, hfl0, hag, hk0, hlen⟩ := complete hS' hG hpure hW hg (z := u * z) (L := L)
      (fun a ha i hi => by rw [grp_mul]; exact (e1 _).1 (hz a ha) i hi)
    have hkC : ky C ≤ kyL Q G ky g := by
      obtain ⟨E, hE, hEc, hgE, he⟩ := kyL_mem (ky := ky) (hpure g hg)
      rw [← he]
      exact hmin E hE hEc hgE
    have hCg : C = cl G ky g := cl_eq hpure hS' hg hC hc (hgf0.trans hf0C) hkC
    have hCf : C = cl G ky f0 := cl_eq hpure hS' hf0 hC hc hf0C (hkC.trans (kyL_mono hpure hf0 hgf0))
    have hx (v : Q.B →₀ ℝ) : grp Q (u⁻¹ * x0) v = grp Q u⁻¹ (grp Q x0 v) := HXFUSS.grp_mul Q _ _ _
    have hag' : ∀ a ∈ g, grp Q (u⁻¹ * x0) (y a) = grp Q z (y a) := fun a ha => by rw [hx, hag a ha, grp_mul, grp_cancel_inv]
    refine ⟨f0, u⁻¹ * x0, hf0, by omega, hgf0, fun a ha => (e1 _).2 fun i hi => ?_, hag', by rw [← hCf, hCg], ?_, by rw [mul_inv_cancel_left]; exact hk0, fun w hw => ?_⟩
    · rw [hx, grp_inv_cancel]
      exact hfl0 a ha i hi
    · change sheetFace Q y _ (low G ky (cl G ky f0)) = sheetFace Q y _ (low G ky (cl G ky g))
      rw [← hCf, hCg]
      exact (hsame _ _ _).2 fun a ha => hag' a ((cl_spec (ky := ky) hpure hg).2.2.2.2 ha)
    · rw [mul_inv_cancel_left]
      exact hlen _ fun a ha => by rw [grp_mul, hw a ha, grp_mul]
  let ι := {p : Finset ((Q.B →₀ ℝ) × ℕ) × Q.G // p.1 ∈ G ∧ p.1.card = d ∧ (∀ a ∈ p.1, grp Q p.2 (y a) ∈ Y) ∧ Keeps Q y (uu p.1 p.2 * p.2) p.1}
  have : Finite ι := by
    have : Finite {C : Finset ((Q.B →₀ ℝ) × ℕ) // C ∈ G} := inferInstance
    refine Finite.of_injective (fun i : ι => ((⟨i.1.1, i.2.1⟩, i.1.2) : {C : Finset ((Q.B →₀ ℝ) × ℕ) // C ∈ G} × Q.G)) ?_
    rintro ⟨⟨C, z⟩, h⟩ ⟨⟨C', z'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)
  let F (i : ι) := sheetFace Q y i.1.2 i.1.1
  let kk (i : ι) : ℕ ×ₗ (Blk (FussVtx Q.B) ×ₗ ℕ) := toLex (ky (cl G ky i.1.1), toLex (⟨bs i.1.1 i.1.2⟩, Q.cs.length (uu i.1.1 i.1.2 * i.1.2)))
  let R (i : ι) : Finset (FussVtx Q.B) := (F i).filter fun x => ∃ j, kk j < kk i ∧ (F i).erase x ⊆ F j
  -- a ridge that lies in no earlier facet
  have ridge (i : ι) (x : ((Q.B →₀ ℝ) × ℕ)) (hx : x ∈ i.1.1) (hno : ¬ ∃ j, kk j < kk i ∧ (F i).erase ⟨x.1, x.2, grp Q i.1.2 (y x)⟩ ⊆ F j) :
      x ∉ low G ky (cl G ky i.1.1) ∧ Keeps Q y (uu i.1.1 i.1.2 * i.1.2) (i.1.1.erase x) ∧ kyL Q G ky (i.1.1.erase x) = kyL Q G ky i.1.1 := by
    obtain ⟨⟨f, z⟩, hfG, hfc, hfl, hk⟩ := i
    dsimp only at hx hno ⊢
    have hh : f.erase x ∈ G := hG f hfG _ (Finset.erase_subset _ _)
    obtain ⟨f0, z0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := comp (f.erase x) hh z (fun a ha => hfl a (Finset.mem_of_mem_erase ha))
    obtain ⟨c1, c2, c3, c4, c5⟩ := cl_spec (ky := ky) hpure hfG
    obtain ⟨b1, b2, b3, b4, b5⟩ := cl_spec (ky := ky) hpure hh
    have hu0 : uu f0 z0 = uu (f.erase x) z := by
      change (U (cl G ky f0) (bs f0 z0)).1 = (U (cl G ky (f.erase x)) (bs (f.erase x) z)).1
      rw [a6, a7]
    have hsub0 : (sheetFace Q y z f).erase ⟨x.1, x.2, grp Q z (y x)⟩ ⊆ sheetFace Q y z0 f0 :=
      (erase_sub hx).trans ((sheet_sub Q).2 ⟨a3, fun a ha => (a5 a ha).symm⟩)
    have hn : ¬ kk ⟨(f0, z0), a1, a2, a4, by rw [hu0]; exact keeps_mono a3 a8⟩ < kk ⟨(f, z), hfG, hfc, hfl, hk⟩ := fun h => hno ⟨_, h, hsub0⟩
    have hle : ky (cl G ky (f.erase x)) ≤ ky (cl G ky f) := by
      rw [b4]
      exact kyL_le c1 c2 ((Finset.erase_subset _ _).trans c3)
    have hek : ky (cl G ky (f.erase x)) = ky (cl G ky f) := by
      by_contra hne
      refine hn (Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_))
      dsimp only
      rw [a6]
      omega
    have hce : cl G ky f = cl G ky (f.erase x) := cl_eq hpure hS' hh c1 c2 ((Finset.erase_subset _ _).trans c3) (by rw [← hek, b4])
    have hbe : bs (f.erase x) z = bs f z := by
      change sheetFace Q y z _ = sheetFace Q y z _
      rw [hce]
    have hue : uu (f.erase x) z = uu f z := by
      change (U (cl G ky (f.erase x)) (bs (f.erase x) z)).1 = (U (cl G ky f) (bs f z)).1
      rw [hbe, hce]
    refine ⟨fun hlow => ?_, ?_, by rw [← b4, hek, c4]⟩
    · rw [hce] at hlow
      exact (Finset.mem_erase.1 (b5 hlow)).1 rfl
    · have h1 := a9 z fun _ _ => rfl
      have h2 : ¬ Q.cs.length (uu (f.erase x) z * z0) < Q.cs.length (uu (f.erase x) z * z) := by
        intro hlt
        refine hn (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨?_, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨?_, ?_⟩)⟩))
        · dsimp only
          rw [a6, hce]
        · dsimp only
          rw [a7, hbe]
        · dsimp only
          rw [hu0, ← hue]
          exact hlt
      rcases coset_min Q _ (uu (f.erase x) z * z0) a8 (uu (f.erase x) z * z) (by
          rintro _ ⟨a, ha, rfl⟩
          rw [grp_mul, grp_mul, a5 a ha]) with h | h
      · rw [← hue, h]
        exact a8
      · omega
  have early : ∀ i : ι, ∀ v ∈ F i, v ∈ D → ∃ j, kk j < kk i ∧ (F i).erase v ⊆ F j := by
    intro i v hv hvD
    obtain ⟨hv1, hv2⟩ := (mem_sheet Q).1 hv
    have hve : v = ⟨(v.root, v.colour).1, (v.root, v.colour).2, grp Q i.1.2 (y (v.root, v.colour))⟩ := by
      cases v
      simp only [FussVtx.mk.injEq, true_and]
      exact hv2
    generalize (v.root, v.colour) = x at hv1 hv2 hve
    by_contra hno
    rw [hve] at hno hvD
    obtain ⟨r1, r2, -⟩ := ridge i x hv1 hno
    obtain ⟨⟨f, z⟩, hfG, hfc, hfl, hk⟩ := i
    dsimp only at hv1 r1 r2 hvD
    obtain ⟨c1, c2, c3, c4, c5⟩ := cl_spec (ky := ky) hpure hfG
    obtain ⟨g, hg, h1, h2⟩ := hW _ c1 x (c3 hv1)
    refine (hUU f hfG z hfl).2.2 z (fun _ _ => rfl) x (c3 hv1) r1 hvD (hfl x hv1) g hg h1 (r2 g ⟨hg.1, ?_⟩ hg)
    rintro _ ⟨a, ha, rfl⟩
    exact h1 a (c3 (Finset.mem_of_mem_erase ha)) (Finset.mem_erase.1 ha).1
  have down : ∀ i : ι, ∀ s, s ⊆ F i → (∀ v ∈ s, v ∉ D) → ∃ j : ι, kk j ≤ kk i ∧ s ⊆ F j ∧ ∀ v ∈ F j, v ∉ D := by
    intro i
    induction h : kk i using WellFoundedLT.induction generalizing i with
    | ind n ih =>
      subst h
      intro s hs hsD
      by_cases hall : ∀ v ∈ F i, v ∉ D
      · exact ⟨i, le_rfl, hs, hall⟩
      · push Not at hall
        obtain ⟨v, hv, hvD⟩ := hall
        obtain ⟨j, hj, hsub⟩ := early i v hv hvD
        obtain ⟨j', h1, h2⟩ := ih _ hj j rfl s (fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => hsD u hu (h ▸ hvD), hs hu⟩)) hsD
        exact ⟨j', h1.trans hj.le, h2⟩
  let ι' := {i : ι // ∀ v ∈ F i, v ∉ D}
  let : Fintype ι' := Fintype.ofFinite ι'
  refine shell_of_key K' hcx _ (fun i : ι' => F i.1) (fun i => R i.1) (fun i => kk i.1) (fun i => (sheet_card Q _ _ _).trans i.1.2.2.1)
    (fun i => (hK' _).2 ⟨⟨_, i.1.2.1, _, rfl, i.1.2.2.2.1⟩, i.2⟩) (fun i => Finset.filter_subset _ _) ?_ ?_ ?_
  · intro s hs
    obtain ⟨⟨g, hg, z, rfl, hgl⟩, hs2⟩ := (hK' s).1 hs
    obtain ⟨f0, z0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := comp g hg z hgl
    have hu0 : uu f0 z0 = uu g z := by
      change (U (cl G ky f0) (bs f0 z0)).1 = (U (cl G ky g) (bs g z)).1
      rw [a6, a7]
    obtain ⟨j, -, hj, hjD⟩ := down ⟨(f0, z0), a1, a2, a4, by rw [hu0]; exact keeps_mono a3 a8⟩ _ ((sheet_sub Q).2 ⟨a3, fun a ha => (a5 a ha).symm⟩) hs2
    exact ⟨⟨j, hjD⟩, hj⟩
  · intro i s hs hr
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.1 hr
    obtain ⟨_, j, hj, hsub⟩ := Finset.mem_filter.1 hx
    obtain ⟨j', h1, h2, h3⟩ := down j s (fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => hxs (h ▸ hu), hs hu⟩)) (fun v hv => i.2 v (hs hv))
    exact ⟨⟨j', h3⟩, h1.trans_lt hj, h2⟩
  · rintro ⟨⟨⟨f, z⟩, hfG, hfc, hfl, hk⟩, hiD⟩ s hs hr
    obtain ⟨g, hgf, rfl⟩ := sheet_of_sub Q hs
    have hrid : ∀ x ∈ f, x ∉ g → x ∉ low G ky (cl G ky f) ∧ Keeps Q y (uu f z * z) (f.erase x) ∧ kyL Q G ky (f.erase x) = kyL Q G ky f := by
      intro x hx hxg
      refine ridge ⟨(f, z), hfG, hfc, hfl, hk⟩ x hx fun hj => hxg ?_
      exact ((mem_sheet Q).1 (hr (Finset.mem_filter.2 ⟨(mem_sheet Q).2 ⟨hx, rfl⟩, hj⟩))).1
    obtain ⟨c1, c2, c3, c4, c5⟩ := cl_spec (ky := ky) hpure hfG
    obtain ⟨hkg, hstrict⟩ := first hS' c1 c2 c3 c4 hgf hk fun x hx hxg => (hrid x hx hxg).2
    have hlowg : low G ky (cl G ky f) ⊆ g := fun x hx => by
      by_contra hxg
      exact (hrid x (c5 hx) hxg).1 hx
    rintro ⟨⟨⟨f', z'⟩, hf', hf'c, hf'l, hk'⟩, hjD⟩ hs'
    obtain ⟨hgf', hag⟩ := (sheet_sub Q).1 hs'
    obtain ⟨b1, b2, b3, b4, b5⟩ := cl_spec (ky := ky) hpure hf'
    by_cases hCC : cl G ky f' = cl G ky f
    · have hbb : bs f' z' = bs f z := by
        change sheetFace Q y z' _ = sheetFace Q y z _
        rw [hCC]
        exact (hsame _ _ _).2 fun a ha => (hag a (hlowg ha)).symm
      have huu : uu f' z' = uu f z := by
        change (U (cl G ky f') (bs f' z')).1 = (U (cl G ky f) (bs f z)).1
        rw [hbb, hCC]
      obtain ⟨e1, e2, -⟩ := hUU f hfG z hfl
      rcases later hW hG hpure (L := LL f z) (by omega) (fun a ha i hi => by rw [grp_mul]; exact (e1 _).1 (hfl a ha) i hi) c1 c3 c4 hgf hkg hstrict hf' (by omega)
          (z' := uu f z * z') (fun a ha i hi => by rw [grp_mul]; exact (e1 _).1 (hf'l a ha) i hi) hgf' (fun a ha => by rw [grp_mul, grp_mul, hag a ha]) with ⟨h1, h2⟩ | hlt
      · left
        have := mul_left_cancel h2
        subst h1 this
        rfl
      · right
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by dsimp only; rw [hCC], Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by dsimp only; rw [hbb], ?_⟩)⟩)
        dsimp only
        rw [huu]
        have hky : kyL Q G ky f' = kyL Q G ky f := by rw [← b4, ← c4, hCC]
        rw [hky] at hlt
        rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨_, h⟩
        · exact h
        · exact (lt_irrefl _ h).elim
    · right
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hstrict _ b1 b2 (hgf'.trans b3) hCC))

end Blocks

end QGFlats

end ModDelD

section ModDelE

namespace QGFlats

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS HXFUSS HXFLAT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## G. Two deletions in one window -/

section Residual

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem refl_formula {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (x : Q.B →₀ ℝ) : grp Q (rootRefl Q.cs r) x = x - (2 * bf Q r x) • r := by
  have h := F44.Vert.rootRefl_apply Q.cs hr.1 x
  exact h

theorem bf_sub' (x a b : Q.B →₀ ℝ) : bf Q x (a - b) = bf Q x a - bf Q x b := by
  rw [sub_eq_add_neg, bf_add, bf_neg, sub_eq_add_neg]

theorem bf_zero (x : Q.B →₀ ℝ) : bf Q x 0 = 0 := by
  have := bf_smul Q 0 x 0
  simpa using this

theorem bf_sum' {ι : Type*} (s : Finset ι) (f : ι → Q.B →₀ ℝ) (y : Q.B →₀ ℝ) : bf Q y (∑ i ∈ s, f i) = ∑ i ∈ s, bf Q y (f i) := by
  rw [bf_comm, bf_sum]
  exact Finset.sum_congr rfl fun i _ => bf_comm Q _ _

/-- The walls of a cluster at its free labels are a simple system of the residual group: the data used below. -/
structure Residual (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (ε : (Q.B →₀ ℝ) × ℕ → ℝ) (T N : Finset ((Q.B →₀ ℝ) × ℕ)) (γ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) : Prop where
  pos : ∀ x ∈ N, IsPosRoot Q (γ x)
  perp : ∀ x ∈ N, ∀ a, (a ∈ T ∨ a ∈ N) → a ≠ x → bf Q (γ x) (y a) = 0
  sign : ∀ x ∈ N, 0 < ε x * bf Q (γ x) (y x)
  disj : ∀ x ∈ N, x ∉ T
  cone : ∀ r, IsPosRoot Q r → (∀ a ∈ T, bf Q r (y a) = 0) → ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ r = ∑ x ∈ N, c x • γ x

variable {Q} {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {T N : Finset ((Q.B →₀ ℝ) × ℕ)} {γ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)}

theorem Residual.pair (h : Residual Q y ε T N γ) (c : (Q.B →₀ ℝ) × ℕ → ℝ) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) :
    bf Q (∑ a ∈ N, c a • γ a) (y x) = c x * bf Q (γ x) (y x) := by
  rw [bf_sum, Finset.sum_eq_single x]
  · rw [smul_bf]
  · intro a ha hne
    rw [smul_bf, h.perp a ha x (Or.inr hx) hne.symm, mul_zero]
  · exact fun hn => (hn hx).elim

theorem Residual.ne (h : Residual Q y ε T N γ) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) : bf Q (γ x) (y x) ≠ 0 := by
  intro h0
  have := h.sign x hx
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- The vector of a free label, with its sign, is dominant for the residual group. -/
theorem Residual.dom (h : Residual Q y ε T N γ) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    (hp : ∀ a ∈ T, bf Q r (y a) = 0) : 0 ≤ bf Q r (ε x • y x) := by
  obtain ⟨c, hc, he⟩ := h.cone r hr hp
  rw [bf_smul, he, h.pair c hx]
  have := mul_nonneg (hc x hx) (h.sign x hx).le
  linarith

/-- Distinct walls make an obtuse angle. -/
theorem Residual.obtuse (h : Residual Q y ε T N γ) {x a : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) (ha : a ∈ N) (hne : a ≠ x) : bf Q (γ x) (γ a) ≤ 0 := by
  have hf := refl_formula Q (h.pos x hx) (γ a)
  have hroot := root_grp Q (rootRefl Q.cs (γ x)) (h.pos a ha).1
  rw [hf] at hroot
  have hT : ∀ b ∈ T, bf Q (γ a - (2 * bf Q (γ x) (γ a)) • γ x) (y b) = 0 := by
    intro b hb
    rw [bf_comm, bf_sub', bf_smul, bf_comm Q (y b), bf_comm Q (y b), h.perp a ha b (Or.inl hb) (fun he => h.disj a ha (he ▸ hb)),
      h.perp x hx b (Or.inl hb) (fun he => h.disj x hx (he ▸ hb))]
    simp
  have e1 : bf Q (γ a - (2 * bf Q (γ x) (γ a)) • γ x) (y a) = bf Q (γ a) (y a) := by
    rw [bf_comm, bf_sub', bf_smul, bf_comm Q (y a), bf_comm Q (y a), h.perp x hx a (Or.inr ha) hne]
    ring
  have e2 : bf Q (γ a - (2 * bf Q (γ x) (γ a)) • γ x) (y x) = -(2 * bf Q (γ x) (γ a)) * bf Q (γ x) (y x) := by
    rw [bf_comm, bf_sub', bf_smul, bf_comm Q (y x), bf_comm Q (y x), h.perp a ha x (Or.inr hx) hne.symm]
    ring
  rcases sign_root Q hroot with hr | hr
  · obtain ⟨c, hc, he⟩ := h.cone _ hr hT
    rw [he, h.pair c hx] at e2
    have := mul_right_cancel₀ (h.ne hx) e2
    have := hc x hx
    linarith
  · exfalso
    obtain ⟨c, hc, he⟩ := h.cone _ hr fun b hb => by rw [neg_bf, hT b hb, neg_zero]
    have h1 : bf Q (-(γ a - (2 * bf Q (γ x) (γ a)) • γ x)) (y a) = c a * bf Q (γ a) (y a) := by rw [he, h.pair c ha]
    rw [neg_bf, e1] at h1
    have h2 : c a = -1 := by
      have h3 : (c a + 1) * bf Q (γ a) (y a) = 0 := by rw [add_mul, ← h1]; ring
      have := (mul_eq_zero.1 h3).resolve_right (h.ne ha)
      linarith
    have := hc a ha
    linarith

/-- a residual dominant vector minus an element of its orbit is a nonnegative combination of the walls. -/
theorem Residual.descend (h : Residual Q y ε T N γ) {v : Q.B →₀ ℝ} (hv : ∀ r, IsPosRoot Q r → (∀ a ∈ T, bf Q r (y a) = 0) → 0 ≤ bf Q r v)
    (w : Q.G) (hw : ∀ a ∈ T, grp Q w (y a) = y a) : ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ v - grp Q w v = ∑ x ∈ N, c x • γ x := by
  by_contra hno
  have hfix_inv : ∀ u : Q.G, (∀ a ∈ T, grp Q u (y a) = y a) → ∀ r, (∀ a ∈ T, bf Q r (y a) = 0) → ∀ a ∈ T, bf Q (grp Q u r) (y a) = 0 := by
    intro u hu r hr a ha
    have := bf_grp Q u r (y a)
    rw [hu a ha] at this
    rw [this, hr a ha]
  obtain ⟨w0, ⟨hw0, hno0⟩, hmax⟩ := Set.exists_max_image {u : Q.G | (∀ a ∈ T, grp Q u (y a) = y a) ∧
    ¬ ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ v - grp Q u v = ∑ x ∈ N, c x • γ x} (fun u => bf Q (grp Q u v) (v0 Q)) (Set.toFinite _) ⟨w, hw, hno⟩
  by_cases hdom : ∀ r, IsPosRoot Q r → (∀ a ∈ T, bf Q r (y a) = 0) → 0 ≤ bf Q r (grp Q w0 v)
  · -- the orbit element is dominant: it is `v`
    obtain ⟨u, ⟨hu, huv⟩, hmin⟩ := Set.exists_min_image {u : Q.G | (∀ a ∈ T, grp Q u (y a) = y a) ∧ grp Q u v = grp Q w0 v} (fun u => Q.cs.length u) (Set.toFinite _)
      ⟨w0, hw0, rfl⟩
    have hk : ∀ x ∈ N, IsPosRoot Q (grp Q u (γ x)) := by
      intro x hx
      by_contra hn
      have hr := (sign_root Q (root_grp Q u (h.pos x hx).1)).resolve_left hn
      have hT : ∀ a ∈ T, bf Q (γ x) (y a) = 0 := fun a ha => h.perp x hx a (Or.inl ha) fun he => h.disj x hx (he ▸ ha)
      have h1 := hdom _ hr fun a ha => by rw [neg_bf, hfix_inv u hu _ hT a ha, neg_zero]
      rw [neg_bf, ← huv, bf_grp] at h1
      have h2 := hv _ (h.pos x hx) hT
      have h3 : bf Q (γ x) v = 0 := by linarith
      have h4 := hmin (u * rootRefl Q.cs (γ x)) ⟨fun a ha => by rw [grp_mul, refl_fix Q (h.pos x hx) (hT a ha), hu a ha], by
        rw [grp_mul, refl_fix Q (h.pos x hx) h3, huv]⟩
      exact absurd (shorter Q u (h.pos x hx) hn) (not_lt.2 h4)
    have hkeep : ∀ r ∈ RP Q (y '' (↑T : Set ((Q.B →₀ ℝ) × ℕ))), IsPosRoot Q r → IsPosRoot Q (grp Q u r) := by
      intro r hr hp
      refine ⟨root_grp Q u hp.1, fun i => ?_⟩
      obtain ⟨c, hc, he⟩ := h.cone r hp fun a ha => hr.2 _ ⟨a, ha, rfl⟩
      rw [he, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun x hx => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hc x hx) ((hk x hx).2 i)
    have hone (t : Q.B →₀ ℝ) : grp Q 1 t = t := geometricRepresentation_one_apply Q.cs t
    refine hno0 ⟨fun _ => 0, fun _ _ => le_rfl, ?_⟩
    rcases coset_min Q _ u hkeep 1 (by rintro _ ⟨a, ha, rfl⟩; rw [hone, hu a ha]) with h1 | h1
    · rw [← huv, ← h1, hone]
      simp
    · rw [CoxeterSystem.length_one] at h1
      exact (Nat.not_lt_zero _ h1).elim
  · push Not at hdom
    obtain ⟨r, hr, hrT, hneg⟩ := hdom
    have hw1 : ∀ a ∈ T, grp Q (rootRefl Q.cs r * w0) (y a) = y a := fun a ha => by rw [grp_mul, hw0 a ha, refl_fix Q hr (hrT a ha)]
    have he : grp Q (rootRefl Q.cs r * w0) v = grp Q w0 v - (2 * bf Q r (grp Q w0 v)) • r := by rw [grp_mul, refl_formula Q hr]
    by_cases hP : ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ x ∈ N, 0 ≤ c x) ∧ v - grp Q (rootRefl Q.cs r * w0) v = ∑ x ∈ N, c x • γ x
    · obtain ⟨c, hc, hce⟩ := hP
      obtain ⟨c', hc', hce'⟩ := h.cone r hr hrT
      refine hno0 ⟨fun x => c x + -(2 * bf Q r (grp Q w0 v)) * c' x, fun x hx => add_nonneg (hc x hx) (mul_nonneg (by linarith) (hc' x hx)), ?_⟩
      rw [he] at hce
      have : v - grp Q w0 v = (v - (grp Q w0 v - (2 * bf Q r (grp Q w0 v)) • r)) + (-(2 * bf Q r (grp Q w0 v))) • r := by
        rw [neg_smul]; abel
      rw [this, hce]
      generalize bf Q r (grp Q w0 v) = t
      rw [hce', Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [smul_smul, add_smul]
    · have h1 := hmax _ ⟨hw1, hP⟩
      rw [he, bf_comm, bf_sub', bf_smul, bf_comm Q (v0 Q) r, bf_comm Q (v0 Q)] at h1
      have := mul_pos_of_neg_of_neg hneg (neg_lt_zero.2 (v0_pos Q hr))
      nlinarith [v0_pos Q hr]

/-- The wall of one deleted ray pairs nonnegatively with the other deleted ray, if the two rays have the Gram entry of their weights. -/
theorem Residual.second (h : Residual Q y ε T N γ) {x a : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ N) (ha : a ∈ N) (hne : a ≠ x)
    (w : Q.G) (hw : ∀ b ∈ T, grp Q w (y b) = y b) (hgram : bf Q (y x) (grp Q w (y a)) = bf Q (y x) (y a)) :
    0 ≤ bf Q (γ x) (grp Q w (ε a • y a)) := by
  obtain ⟨c, hc, he⟩ := h.descend (v := ε a • y a) (fun r hr hp => h.dom ha hr hp) w hw
  have h1 : bf Q (∑ b ∈ N, c b • γ b) (y x) = 0 := by
    rw [← he, bf_comm, bf_sub', map_smul, bf_smul, bf_smul, hgram, sub_self]
  rw [h.pair c hx] at h1
  have h2 : c x = 0 := (mul_eq_zero.1 h1).resolve_right (h.ne hx)
  have h3 : grp Q w (ε a • y a) = ε a • y a - ∑ b ∈ N, c b • γ b := by rw [← he]; abel
  rw [h3, bf_sub', bf_smul, h.perp x hx a (Or.inr ha) hne, mul_zero, zero_sub, bf_sum', neg_nonneg]
  refine Finset.sum_nonpos fun b hb => ?_
  rw [bf_smul]
  by_cases hbx : b = x
  · rw [hbx, h2, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (hc b hb) (h.obtuse hx hb hbx)

end Residual

section Window2

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The free labels of an `m`-cluster give residual data. -/
theorem residual_k (hm : 1 ≤ m) (k : ℕ) {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : C ∈ gammaM Q.chi m) (hc : C.card = Fintype.card Q.B) :
    ∃ γ, Residual Q (Yk Q m k) (ep Q m k) (low (gammaM Q.chi m) (kk Q m k) C) (C \ low (gammaM Q.chi m) (kk Q m k) C) γ ∧
      ∀ x ∈ C, ∀ g, IsPosRoot Q g → (∀ a ∈ C, a ≠ x → bf Q g (Yk Q m k a) = 0) → g = γ x := by
  set T := low (gammaM Q.chi m) (kk Q m k) C with hTdef
  have hTC : T ⊆ C := Finset.filter_subset _ _
  obtain ⟨hl, hF⟩ := (face_k Q m hm k C).1 hC
  have hinj : ∀ a ∈ C, ∀ b ∈ C, ph Q m k a = ph Q m k b → a = b := fun a ha b hb h => by
    rw [← (lab_k Q m hm k (hl a ha)).2, h, (lab_k Q m hm k (hl b hb)).2]
  have hcard : (C.image (ph Q m k)).card = Fintype.card Q.B := by
    rw [Finset.card_image_of_injOn fun a ha b hb h => hinj a ha b hb h, hc]
  choose! γ g1 g2 g3 using wall_k Q m hm k C hC
  have huniq : ∀ x ∈ C, ∀ g, IsPosRoot Q g → (∀ a ∈ C, a ≠ x → bf Q g (Yk Q m k a) = 0) → g = γ x := by
    intro x hx g hg hp
    have hz : g - (bf Q g (Yk Q m k x) / bf Q (γ x) (Yk Q m k x)) • γ x = 0 := by
      refine perp_full Q m hF hcard fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      refine (Yk_perp Q m k _ a).1 ?_
      rw [bf_comm, bf_sub', bf_smul, bf_comm Q (Yk Q m k a), bf_comm Q (Yk Q m k a)]
      by_cases hax : a = x
      · rw [hax, div_mul_cancel₀ _ (g3 x hx), sub_self]
      · rw [hp a ha hax, g2 x hx a ha hax, mul_zero, sub_zero]
    exact HXWALAux.pos_eq_of_multiple Q hg (g1 x hx) _ (sub_eq_zero.1 hz)
  have hmin : ∀ x ∈ C, x ∉ T → ∀ C' ∈ gammaM Q.chi m, C'.card = Fintype.card Q.B → C.erase x ⊆ C' → kk Q m k C ≤ kk Q m k C' := by
    intro x hx hxT C' hC' hc' hsub
    by_contra! hlt
    exact hxT (Finset.mem_filter.2 ⟨hx, C', hC', hc', hsub, hlt⟩)
  refine ⟨γ, ⟨fun x hx => g1 x (Finset.mem_sdiff.1 hx).1, fun x hx a ha hne => g2 x (Finset.mem_sdiff.1 hx).1 a ?_ hne, fun x hx => ?_,
    fun x hx => (Finset.mem_sdiff.1 hx).2, fun r hr hp => ?_⟩, huniq⟩
  · rcases ha with ha | ha
    · exact hTC ha
    · exact (Finset.mem_sdiff.1 ha).1
  · obtain ⟨hxC, hxT⟩ := Finset.mem_sdiff.1 hx
    exact sign_k Q m hm k C hC hc x hxC (hmin x hxC hxT) (γ x) (g1 x hxC) (g2 x hxC) (g3 x hxC)
  · obtain ⟨-, h2⟩ := key_k Q m hm k C hC hc T hTC fun x hx hxT => hmin x hx hxT
    obtain ⟨c, g, hg, he⟩ := h2 r hr hp
    have hfil : C.filter (fun x => x ∉ T) = C \ T := by ext; simp
    refine ⟨c, fun x hx => (hg x (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2).1, ?_⟩
    rw [he, hfil]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxC, hxT⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨-, b1, b2⟩ := hg x hxC hxT
    rw [huniq x hxC (g x) b1 b2]

/-- if the only deleted vertices in a window are `v1` and `v2`, with different labels, and these labels are incompatible or the points of `v1`,
`v2` have the Gram entry of the weights of their labels, then the deletion of `D` from `X_Y` has a shelling by facets with `dim Y` vertices. -/
theorem window2 (hm : 1 ≤ m) {A : Set (Q.B →₀ ℝ)} (hA : A ⊆ roots Q.cs) (k : ℕ) (D : Set (FussVtx Q.B)) (v1 v2 : FussVtx Q.B)
    (h1 : ∀ v ∈ D, (v.root, v.colour) ∈ labelsM Q.cs m → pos Q (fr k) (ph Q m k (v.root, v.colour)) < hh Q → v = v1 ∨ v = v2)
    (hne : (v1.root, v1.colour) ≠ (v2.root, v2.colour))
    (hE : (∀ C ∈ gammaM Q.chi m, (v1.root, v1.colour) ∈ C → (v2.root, v2.colour) ∉ C) ∨
      bf Q v1.pt v2.pt = bf Q (Yk Q m k (v1.root, v1.colour)) (Yk Q m k (v2.root, v2.colour)))
    (K : Finset (Finset (FussVtx Q.B))) (hK : ∀ s, s ∈ K ↔ s ∈ placedIn Q.cs Q.chi m (flatOf Q.M A) ∧ ∀ v ∈ s, v ∉ D) :
    Shellable K ∧ IsCM K ∧ dim K + 1 = (Module.finrank ℝ (flatOf Q.M A) : ℤ) := by
  obtain ⟨hG0, hG, hpure, -⟩ := whole_key Q m hm
  set Y : Set (Q.B →₀ ℝ) := (flatOf Q.M A : Set (Q.B →₀ ℝ)) with hY
  have hdir : ∀ C ∈ gammaM Q.chi m, C.card = Fintype.card Q.B → ∀ z : Q.G, (∀ a ∈ low (gammaM Q.chi m) (kk Q m k) C, grp Q z (Yk Q m k a) ∈ Y) →
      ∃ u L, Dir (gammaM Q.chi m) (Yk Q m k) (kk Q m k) Y (Module.finrank ℝ (flatOf Q.M A)) D C z u L := by
    intro C hC hc z hz
    obtain ⟨γ, hR, hγ⟩ := residual_k Q m hm k hC hc
    set T := low (gammaM Q.chi m) (kk Q m k) C with hT
    let act (v : FussVtx Q.B) : Prop := (v.root, v.colour) ∈ C \ T ∧ v.pt ∈ flatOf Q.M A ∧
      ∃ z1 : Q.G, (∀ a ∈ T, grp Q z1 (Yk Q m k a) = grp Q z (Yk Q m k a)) ∧ grp Q z1 (Yk Q m k (v.root, v.colour)) = v.pt
    let q (v : FussVtx Q.B) : Q.B →₀ ℝ := if act v then ep Q m k (v.root, v.colour) • v.pt else 0
    have hq (v : FussVtx Q.B) : q v ∈ flatOf Q.M A := by
      dsimp only [q]
      split
      · rename_i h
        exact Submodule.smul_mem _ _ h.2.1
      · exact Submodule.zero_mem _
    obtain ⟨u, L, hL, hu⟩ := orient Q hA (Submodule.add_mem _ (hq v1) (hq v2))
    have hLn : L.card ≤ Fintype.card Q.B := Finset.card_le_univ L
    refine ⟨u, L, hL, by rw [flat_rank Q hL]; omega, fun z' hz' x hxC hxT hvD hvY g hg hgp hpos => ?_⟩
    have hxN : x ∈ C \ T := Finset.mem_sdiff.2 ⟨hxC, hxT⟩
    have hxl : x ∈ labelsM Q.cs m := ((face_k Q m hm k C).1 hC).1 x hxC
    have hge : g = γ x := hγ x hxC g hg hgp
    have hwin : pos Q (fr k) (ph Q m k x) < hh Q := by
      by_contra! hlate
      obtain ⟨C', a1, a2, a3, a4⟩ := late_k Q m hm k C hC hc x hxC hlate
      exact hxT (Finset.mem_filter.2 ⟨hxC, C', a1, a2, a3, a4⟩)
    -- the pairing of the moved wall with the direction is not positive
    have hle : bf Q (grp Q z' g) (q v1 + q v2) ≤ 0 := by
      rw [← bf_grp Q u, ← grp_mul, bf_expand]
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hpos.2 i) (hu i)
    -- and it is positive
    have main : ∀ v w : FussVtx Q.B, (⟨x.1, x.2, grp Q z' (Yk Q m k x)⟩ : FussVtx Q.B) = v → (v.root, v.colour) ≠ (w.root, w.colour) →
        ((∀ C ∈ gammaM Q.chi m, (v.root, v.colour) ∈ C → (w.root, w.colour) ∉ C) ∨
          bf Q v.pt w.pt = bf Q (Yk Q m k (v.root, v.colour)) (Yk Q m k (w.root, w.colour))) → 0 < bf Q (grp Q z' g) (q v + q w) := by
      intro v w hv hvw hE'
      have hvx : (v.root, v.colour) = x := by rw [← hv]
      have hvp : v.pt = grp Q z' (Yk Q m k x) := by rw [← hv]
      have hav : act v := ⟨by rw [hvx]; exact hxN, by rw [hvp]; exact hvY, z', hz', by rw [hvx, hvp]⟩
      have e1 : 0 < bf Q (grp Q z' g) (q v) := by
        dsimp only [q]
        rw [ite_eq_left hav, bf_smul, hvp, bf_grp, hvx, hge]
        exact hR.sign x hxN
      have e2 : 0 ≤ bf Q (grp Q z' g) (q w) := by
        dsimp only [q]
        split
        · rename_i haw
          obtain ⟨b1, b2, z2, b3, b4⟩ := haw
          have hwx : (w.root, w.colour) ≠ x := fun h => hvw (hvx.trans h.symm)
          have hgr : bf Q v.pt w.pt = bf Q (Yk Q m k (v.root, v.colour)) (Yk Q m k (w.root, w.colour)) :=
            hE'.resolve_left fun h => h C hC (by rw [hvx]; exact hxC) (Finset.mem_sdiff.1 b1).1
          have hmv (t : Q.B →₀ ℝ) : grp Q (z'⁻¹ * z2) t = grp Q z'⁻¹ (grp Q z2 t) := HXFUSS.grp_mul Q _ _ _
          have := hR.second hxN b1 hwx (z'⁻¹ * z2) (fun b hb => by rw [hmv, b3 b hb, ← hz' b hb, grp_cancel_inv]) (by
            rw [hmv, b4, ← bf_grp Q z', grp_inv_cancel, ← hvp, hgr, hvx])
          rw [map_smul, hmv, b4, ← bf_grp Q z', map_smul, grp_inv_cancel, ← hge] at this
          exact this
        · rw [bf_zero]
      rw [bf_add]
      linarith
    rcases h1 _ hvD hxl hwin with h | h
    · exact absurd (main v1 v2 h hne hE) (not_lt.2 hle)
    · refine absurd (main v2 v1 h hne.symm ?_) (not_lt.2 (by rwa [add_comm]))
      rcases hE with hE | hE
      · exact Or.inl fun C hC h2 h1 => hE C hC h1 h2
      · right
        rw [bf_comm, hE, bf_comm]
  obtain ⟨hc, hiv⟩ := block_del (Q := Q) (G := gammaM Q.chi m) (y := Yk Q m k) (ky := kk Q m k) hG0 hG hpure (key_k Q m hm k) (wall_k Q m hm k) Y
    (Submodule.zero_mem _) _ D hdir K (fun s => by
      rw [hK]
      refine and_congr_left fun _ => ?_
      unfold placedIn
      rw [Finset.mem_filter, sheet_k Q m hm k]
      constructor
      · rintro ⟨⟨f, hf, z, rfl⟩, hfl⟩
        exact ⟨f, hf, z, rfl, fun a ha => hfl ⟨a.1, a.2, grp Q z (Yk Q m k a)⟩ ((mem_sheet Q).2 ⟨ha, rfl⟩)⟩
      · rintro ⟨f, hf, z, rfl, hfl⟩
        refine ⟨⟨f, hf, z, rfl⟩, fun v hv => ?_⟩
        obtain ⟨hv1, hv2⟩ := (mem_sheet Q).1 hv
        rw [hv2]
        exact hfl _ hv1)
  obtain ⟨e1, e2⟩ := HXSHCMAux.interval_shellable _ _ _ hc hiv
  exact ⟨e1, HXSHCMAux.shellable_cm _ _ e1, e2.symm⟩

end Window2

end QGFlats

end ModDelE

section ModDelF

/-! # H. A deletion criterion: vertices that are pairwise not joined by an edge -/

namespace QGChain

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Rel

variable {V : Type} [LinearOrder V]

/-- The boundary of a function on faces, over the finite vertex set `U`. -/
def D (U : Finset V) (c : Finset V → ℤ) (t : Finset V) : ℤ := ∑ v ∈ U \ t, sign (insert v t) v * c (insert v t)

theorem D_sub (U : Finset V) (a b : Finset V → ℤ) (t : Finset V) : D U (fun s => a s - b s) t = D U a t - D U b t := by
  unfold D
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem D_add (U : Finset V) (a b : Finset V → ℤ) (t : Finset V) : D U (fun s => a s + b s) t = D U a t + D U b t := by
  unfold D
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem D_sum {ι : Type*} (S : Finset ι) (U : Finset V) (a : ι → Finset V → ℤ) (t : Finset V) :
    D U (fun s => ∑ i ∈ S, a i s) t = ∑ i ∈ S, D U (a i) t := by
  unfold D
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _

theorem D_congr {U : Finset V} {a b : Finset V → ℤ} {t : Finset V} (h : ∀ s, t ⊆ s → s.card = t.card + 1 → a s = b s) : D U a t = D U b t := by
  unfold D
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h (insert v t) (Finset.subset_insert _ _) (Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hv).2)]

theorem D_D (U : Finset V) (c : Finset V → ℤ) (t : Finset V) : D U (D U c) t = 0 := by
  unfold D
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨v, w⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h
    obtain ⟨⟨hv, hvt⟩, hw, hwv, hwt⟩ := h
    dsimp only
    rw [Finset.insert_comm v w t]
    have hs : sign (insert v t) v * sign (insert w (insert v t)) w = -(sign (insert w t) w * sign (insert v (insert w t)) v) := by
      have h1 (s : Finset V) (a : V) : sign (insert a s) a = sign s a := by
        unfold F1.sign; rw [Finset.filter_insert]; simp
      rw [h1, h1, h1, h1]
      unfold F1.sign
      rw [Finset.filter_insert, Finset.filter_insert]
      rcases lt_or_gt_of_ne hwv with h | h
      · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, Finset.card_insert_of_notMem (by simp [hwt])]
        ring
      · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), Finset.card_insert_of_notMem (by simp [hvt])]
        ring
    rw [Finset.insert_comm w v t] at hs ⊢
    rw [← mul_assoc, ← mul_assoc, hs]
    ring
  · rintro ⟨v, w⟩ h _ he
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h
    have := congrArg Sigma.fst he
    exact h.2.2.1 this
  · rintro ⟨v, w⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h ⊢
    exact ⟨⟨h.2.1, h.2.2.2⟩, h.1.1, fun he => h.2.2.1 he.symm, h.1.2⟩
  · rintro ⟨v, w⟩ _
    rfl

/-- The boundary only sees the faces of the complex. -/
theorem D_univ {K : Finset (Finset V)} {U : Finset V} (hU : ∀ s ∈ K, s ⊆ U) {c : Finset V → ℤ} (hc : ∀ s, c s ≠ 0 → s ∈ K) (m n : ℤ) (hm : m = n + 1)
    (t : faces K n) : bd K m n (fun s => c s.1) t = D U c t.1 := by
  have htc := (Finset.mem_filter.1 t.2).2
  change ∑ s : faces K m, (∑ v ∈ (s : Finset V), if (s : Finset V).erase v = (t : Finset V) then sign s v else 0) * c s.1 = _
  have h1 : ∑ s : faces K m, (∑ v ∈ (s : Finset V), if (s : Finset V).erase v = (t : Finset V) then sign s v else 0) * c s.1 =
      ∑ s ∈ faces K m, (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) * c s := Finset.sum_coe_sort (faces K m) fun s =>
        (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) * c s
  rw [h1]
  unfold D
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_sigma']
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨insert v t.1, v⟩) ?_ ?_ ?_ ?_
  · intro v hv hne
    have hvt := (Finset.mem_sdiff.1 hv).2
    have hs := hc _ (right_ne_zero_of_mul hne)
    refine Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨hs, ?_⟩, Finset.mem_insert_self _ _⟩, Finset.erase_insert hvt⟩
    rw [Finset.card_insert_of_notMem hvt]
    push_cast
    omega
  · intro a _ _ b _ _ h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨s, v⟩ h hne
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.1 h1
    dsimp only at h2 h3 h4 hne
    have hs : insert v t.1 = s := by rw [← h2, Finset.insert_erase h4]
    have hvt : v ∉ t.1 := by rw [← h2]; exact Finset.notMem_erase _ _
    refine ⟨v, Finset.mem_sdiff.2 ⟨hU _ (Finset.mem_filter.1 h3).1 h4, hvt⟩, ?_, ?_⟩
    · rw [hs]; exact hne
    · subst hs; rfl
  · intro v _ _
    rfl

/-- Acyclicity in chains with functions on faces. -/
theorem vanish_iff {K : Finset (Finset V)} {U : Finset V} (hU : ∀ s ∈ K, s ⊆ U) (hK : IsComplex K) (j : ℕ) :
    Subsingleton (homology K ((j : ℤ) - 1)) ↔ ∀ c : Finset V → ℤ, (∀ s, c s ≠ 0 → s ∈ K ∧ s.card = j) → (∀ t ∈ K, t.card + 1 = j → D U c t = 0) →
      ∃ w : Finset V → ℤ, (∀ s, w s ≠ 0 → s ∈ K ∧ s.card = j + 1) ∧ ∀ s ∈ K, s.card = j → D U w s = c s := by
  have mf {n : ℕ} {s : Finset V} : s ∈ faces K ((n : ℤ) - 1) ↔ s ∈ K ∧ s.card = n := by
    unfold faces
    rw [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    omega
  have ext {n : ℤ} (x : Chains K n) : ∃ c : Finset V → ℤ, (∀ s, c s ≠ 0 → s ∈ faces K n) ∧ x = fun s => c s.1 := by
    refine ⟨fun s => if h : s ∈ faces K n then x ⟨s, h⟩ else 0, fun s hs => ?_, ?_⟩
    · by_contra hn
      exact hs (dite_eq_right hn)
    · funext s
      simp
  constructor
  · intro hsub c hc hcy
    have hc0 : bd K ((j : ℤ) - 1) ((j : ℤ) - 1 - 1) (fun s => c s.1) = 0 := by
      funext t
      rw [D_univ hU (fun s hs => (hc s hs).1) _ _ (by ring)]
      have ht := Finset.mem_filter.1 t.2
      exact hcy t.1 ht.1 (by have := ht.2; omega)
    have hq : (Submodule.Quotient.mk ⟨fun s => c s.1, hc0⟩ : homology K ((j : ℤ) - 1)) = 0 := hsub.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨x, hx⟩ : (fun s : faces K ((j : ℤ) - 1) => c s.1) ∈ LinearMap.range (bd K ((j : ℤ) - 1 + 1) ((j : ℤ) - 1)) := hq
    obtain ⟨w, hw, rfl⟩ := ext x
    refine ⟨w, fun s hs => ?_, fun s hs hsj => ?_⟩
    · have := Finset.mem_filter.1 (hw s hs)
      exact ⟨this.1, by have := this.2; omega⟩
    · have := congrFun hx ⟨s, mf.2 ⟨hs, hsj⟩⟩
      rw [D_univ hU (fun s hs => (Finset.mem_filter.1 (hw s hs)).1) _ _ rfl] at this
      exact this
  · intro h
    refine ⟨fun a b => ?_⟩
    suffices hz : ∀ a : homology K ((j : ℤ) - 1), a = 0 by rw [hz a, hz b]
    intro a
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc, rfl⟩ := ext x
    obtain ⟨w, hw, hwc⟩ := h c (fun s hs => mf.1 (hc s hs)) (fun t ht htj => by
      have := congrFun (LinearMap.mem_ker.1 hx) ⟨t, Finset.mem_filter.2 ⟨ht, by omega⟩⟩
      rw [D_univ hU (fun s hs => (Finset.mem_filter.1 (hc s hs)).1) _ _ (by ring)] at this
      exact this)
    refine ⟨fun s => w s.1, ?_⟩
    funext s
    rw [D_univ hU (fun s hs => (hw s hs).1) _ _ rfl]
    exact hwc s.1 (mf.1 s.2).1 (mf.1 s.2).2

/-- `RV K σ j`: the chains of faces with `j` vertices that contain `σ`, modulo the faces that do not contain `σ`, are exact. -/
def RV (K : Finset (Finset V)) (U σ : Finset V) (j : ℕ) : Prop :=
  ∀ c : Finset V → ℤ, (∀ s, c s ≠ 0 → s ∈ K ∧ σ ⊆ s ∧ s.card = j) → (∀ t ∈ K, σ ⊆ t → t.card + 1 = j → D U c t = 0) →
    ∃ w : Finset V → ℤ, (∀ s, w s ≠ 0 → s ∈ K ∧ σ ⊆ s ∧ s.card = j + 1) ∧ ∀ s ∈ K, σ ⊆ s → s.card = j → D U w s = c s

theorem theta_ins (t σ : Finset V) (v : V) (hv : v ∉ t) : theta (insert v t) σ = sign σ v * theta t σ := by
  exact F1.Chain.theta_insert_left _ _ _ hv

/-- The homology of a link is the relative homology at the face. -/
theorem link_iff {K : Finset (Finset V)} {U : Finset V} (hU : ∀ s ∈ K, s ⊆ U) (hK : IsComplex K) {σ : Finset V} (hσ : σ ∈ K) (i : ℕ) :
    Subsingleton (homology (link K σ) ((i : ℤ) - 1)) ↔ RV K U σ (i + σ.card) := by
  have ml {t : Finset V} : t ∈ link K σ ↔ Disjoint t σ ∧ t ∪ σ ∈ K := by
    unfold link
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hK.2 _ h.2 _ Finset.subset_union_left, h⟩⟩
  have hLc : IsComplex (link K σ) := by
    refine ⟨ml.2 ⟨Finset.disjoint_empty_left _, by rwa [Finset.empty_union]⟩, fun s hs t ht => ?_⟩
    obtain ⟨h1, h2⟩ := ml.1 hs
    exact ml.2 ⟨h1.mono_left ht, hK.2 _ h2 _ (Finset.union_subset_union_left ht)⟩
  have hLU : ∀ s ∈ link K σ, s ⊆ U := fun s hs => Finset.subset_union_left.trans (hU _ (ml.1 hs).2)
  have hsq (t : Finset V) : theta t σ * theta t σ = 1 := by
    unfold theta
    rw [← mul_pow]
    simp
  -- the chain of the link that belongs to a relative chain, and back
  have key (c : Finset V → ℤ) (hc : ∀ s, c s ≠ 0 → s ∈ K) (t : Finset V) (ht : Disjoint t σ) :
      D U (fun s => if Disjoint s σ then theta s σ * c (s ∪ σ) else 0) t = theta t σ * D U c (t ∪ σ) := by
    unfold D
    rw [Finset.mul_sum]
    have hsub : U \ (t ∪ σ) ⊆ U \ t := Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hvU, hv2⟩ := Finset.mem_sdiff.1 hv
      rw [Finset.mem_union, not_or] at hv2
      have hd : Disjoint (insert v t) σ := Finset.disjoint_insert_left.2 ⟨hv2.2, ht⟩
      dsimp only
      rw [ite_eq_left hd, Finset.insert_union, theta_ins _ _ _ hv2.1]
      have h1 : sign (insert v (t ∪ σ)) v = sign (insert v t) v * sign σ v := by
        rw [← Finset.insert_union]
        unfold F1.sign
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd), pow_add]
      rw [h1]
      ring
    · intro v hv hv'
      have : v ∈ σ := by
        by_contra h
        exact hv' (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hv).1, fun h' => (Finset.mem_union.1 h').elim (Finset.mem_sdiff.1 hv).2 h⟩)
      dsimp only
      rw [ite_eq_right (fun h => Finset.disjoint_left.1 h (Finset.mem_insert_self _ _) this), mul_zero]
  rw [vanish_iff hLU hLc]
  constructor
  · intro h c hc hcy
    obtain ⟨w, hw, hwc⟩ := h (fun s => if Disjoint s σ then theta s σ * c (s ∪ σ) else 0) (fun s hs => by
        by_cases hd : Disjoint s σ
        · rw [ite_eq_left hd] at hs
          obtain ⟨h1, h2, h3⟩ := hc _ (right_ne_zero_of_mul hs)
          exact ⟨ml.2 ⟨hd, h1⟩, by rw [Finset.card_union_of_disjoint hd] at h3; omega⟩
        · exact (hs (ite_eq_right hd)).elim) (fun t ht hti => by
        obtain ⟨h1, h2⟩ := ml.1 ht
        rw [key c (fun s hs => (hc s hs).1) t h1, hcy _ h2 Finset.subset_union_right (by rw [Finset.card_union_of_disjoint h1]; omega), mul_zero])
    refine ⟨fun s => if σ ⊆ s then theta (s \ σ) σ * w (s \ σ) else 0, fun s hs => ?_, fun s hs hσs hsc => ?_⟩
    · dsimp only at hs
      by_cases hσs : σ ⊆ s
      · rw [ite_eq_left hσs] at hs
        obtain ⟨h1, h2⟩ := hw _ (right_ne_zero_of_mul hs)
        have h3 := (ml.1 h1).2
        rw [Finset.sdiff_union_of_subset hσs] at h3
        have := Finset.card_sdiff_add_card_eq_card hσs
        exact ⟨h3, hσs, by omega⟩
      · exact (hs (ite_eq_right hσs)).elim
    · have hd : Disjoint (s \ σ) σ := Finset.sdiff_disjoint
      have hu : s \ σ ∪ σ = s := Finset.sdiff_union_of_subset hσs
      have hcd := Finset.card_sdiff_add_card_eq_card hσs
      have h1 := key (fun s => if σ ⊆ s then theta (s \ σ) σ * w (s \ σ) else 0) (fun s hs => by
        by_cases hσs : σ ⊆ s
        · rw [ite_eq_left hσs] at hs
          have h3 := (ml.1 (hw _ (right_ne_zero_of_mul hs)).1).2
          rwa [Finset.sdiff_union_of_subset hσs] at h3
        · exact (hs (ite_eq_right hσs)).elim) (s \ σ) hd
      rw [hu] at h1
      have h2 : D U (fun s => if Disjoint s σ then theta s σ * (if σ ⊆ s ∪ σ then theta ((s ∪ σ) \ σ) σ * w ((s ∪ σ) \ σ) else 0) else 0) (s \ σ) = D U w (s \ σ) := by
        unfold D
        refine Finset.sum_congr rfl fun v hv => ?_
        congr 1
        dsimp only
        by_cases hdv : Disjoint (insert v (s \ σ)) σ
        · rw [ite_eq_left hdv, ite_eq_left Finset.subset_union_right, Finset.union_sdiff_cancel_right hdv, ← mul_assoc, hsq, one_mul]
        · rw [ite_eq_right hdv]
          by_contra hne
          exact hdv (ml.1 (hw _ (Ne.symm hne)).1).1
      rw [h2, hwc _ (ml.2 ⟨hd, by rwa [hu]⟩) (by omega), ite_eq_left hd, hu] at h1
      have := congrArg (fun x => theta (s \ σ) σ * x) h1
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul] at this
      exact this.symm
  · intro h c hc hcy
    let c' : Finset V → ℤ := fun s => if σ ⊆ s then theta (s \ σ) σ * c (s \ σ) else 0
    have hc'K : ∀ s, c' s ≠ 0 → s ∈ K ∧ σ ⊆ s ∧ s.card = i + σ.card := by
      intro s hs
      by_cases hσs : σ ⊆ s
      · dsimp only [c'] at hs
        rw [ite_eq_left hσs] at hs
        obtain ⟨h1, h2⟩ := hc _ (right_ne_zero_of_mul hs)
        have h3 := (ml.1 h1).2
        rw [Finset.sdiff_union_of_subset hσs] at h3
        have := Finset.card_sdiff_add_card_eq_card hσs
        exact ⟨h3, hσs, by omega⟩
      · exact (hs (ite_eq_right hσs)).elim
    have hback : ∀ t, Disjoint t σ → D U c t = theta t σ * D U c' (t ∪ σ) := by
      intro t ht
      rw [← key c' (fun s hs => (hc'K s hs).1) t ht]
      unfold D
      refine Finset.sum_congr rfl fun v hv => ?_
      congr 1
      dsimp only
      by_cases hdv : Disjoint (insert v t) σ
      · dsimp only [c']
        rw [ite_eq_left hdv, ite_eq_left Finset.subset_union_right, Finset.union_sdiff_cancel_right hdv, ← mul_assoc, hsq, one_mul]
      · rw [ite_eq_right hdv]
        by_contra hne
        exact hdv (ml.1 (hc _ hne).1).1
    obtain ⟨w, hw, hwc⟩ := h c' hc'K (fun t ht hσt htc => by
      have hd : Disjoint (t \ σ) σ := Finset.sdiff_disjoint
      have hu : t \ σ ∪ σ = t := Finset.sdiff_union_of_subset hσt
      have hcd := Finset.card_sdiff_add_card_eq_card hσt
      have h1 := hback (t \ σ) hd
      rw [hcy _ (ml.2 ⟨hd, by rwa [hu]⟩) (by omega), hu] at h1
      have := congrArg (fun x => theta (t \ σ) σ * x) h1
      rw [← mul_assoc, hsq, one_mul, mul_zero] at this
      exact this.symm)
    refine ⟨fun s => if Disjoint s σ then theta s σ * w (s ∪ σ) else 0, fun s hs => ?_, fun s hs hsi => ?_⟩
    · dsimp only at hs
      by_cases hd : Disjoint s σ
      · rw [ite_eq_left hd] at hs
        obtain ⟨h1, h2, h3⟩ := hw _ (right_ne_zero_of_mul hs)
        exact ⟨ml.2 ⟨hd, h1⟩, by rw [Finset.card_union_of_disjoint hd] at h3; omega⟩
      · exact (hs (ite_eq_right hd)).elim
    · obtain ⟨h1, h2⟩ := ml.1 hs
      rw [key w (fun s hs => (hw s hs).1) s h1, hwc _ h2 Finset.subset_union_right (by rw [Finset.card_union_of_disjoint h1, hsi])]
      dsimp only [c']
      rw [ite_eq_left Finset.subset_union_right, Finset.union_sdiff_cancel_right h1, ← mul_assoc, hsq, one_mul]

/-- `CMn K n`: every face lies in a face with `n` vertices, no face has more, and all relative groups below the top vanish. -/
def CMn (K : Finset (Finset V)) (U : Finset V) (n : ℕ) : Prop :=
  IsComplex K ∧ (∀ s ∈ K, s.card ≤ n) ∧ ∀ σ ∈ K, ∀ j, σ.card ≤ j → j < n → RV K U σ j

theorem CMn.pure {K : Finset (Finset V)} {U : Finset V} {n : ℕ} (h : CMn K U n) (hU : ∀ s ∈ K, s ⊆ U) : ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ t.card = n := by
  have step : ∀ k : ℕ, ∀ s ∈ K, s.card + k = n → ∃ t ∈ K, s ⊆ t ∧ t.card = n := by
    intro k
    induction k with
    | zero => exact fun s hs hk => ⟨s, hs, le_rfl, hk⟩
    | succ k ih =>
      intro s hs hk
      obtain ⟨w, hw, hwc⟩ := h.2.2 s hs s.card le_rfl (by omega) (fun t => if t = s then 1 else 0) (fun t ht => by
        have : t = s := by by_contra hn; exact ht (ite_eq_right hn)
        subst this; exact ⟨hs, le_rfl, rfl⟩) (fun t _ hst htc => by have := Finset.card_le_card hst; omega)
      have h1 := hwc s hs le_rfl rfl
      rw [ite_eq_left rfl] at h1
      obtain ⟨v, hv, hne⟩ : ∃ v ∈ U \ s, w (insert v s) ≠ 0 := by
        by_contra! hall
        have : D U w s = 0 := Finset.sum_eq_zero fun v hv => by rw [hall v hv, mul_zero]
        omega
      obtain ⟨a1, a2, a3⟩ := hw _ hne
      obtain ⟨t, ht, hst, htn⟩ := ih _ a1 (by omega)
      exact ⟨t, ht, a2.trans hst, htn⟩
  intro s hs
  exact step (n - s.card) s hs (by have := h.2.1 s hs; omega)

theorem CMn.dim_link {K : Finset (Finset V)} {U : Finset V} {n : ℕ} (h : CMn K U n) (hU : ∀ s ∈ K, s ⊆ U) {σ : Finset V} (hσ : σ ∈ K) :
    dim (link K σ) = (n : ℤ) - σ.card - 1 := by
  obtain ⟨t, ht, hst, htn⟩ := h.pure hU σ hσ
  have hsup : (link K σ).sup Finset.card = n - σ.card := by
    apply le_antisymm
    · refine Finset.sup_le fun s hs => ?_
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hs
      have := h.2.1 _ h2
      rw [Finset.card_union_of_disjoint h1] at this
      omega
    · have hm : t \ σ ∈ link K σ := Finset.mem_filter.2 ⟨h.1.2 _ ht _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hst]⟩
      have := Finset.le_sup (f := Finset.card) hm
      have := Finset.card_sdiff_add_card_eq_card hst
      omega
  unfold dim
  rw [hsup]
  have := h.2.1 σ hσ
  omega

theorem link_empty (K : Finset (Finset V)) : link K ∅ = K := by ext t; simp [link]

/-- The definition by relative groups gives Cohen-Macaulay over `ℤ`, with facets of `n` vertices. -/
theorem CMn.isCM {K : Finset (Finset V)} {U : Finset V} {n : ℕ} (h : CMn K U n) (hU : ∀ s ∈ K, s ⊆ U) : IsCM K ∧ dim K + 1 = n := by
  refine ⟨⟨h.1, fun s hs i hi => ?_⟩, ?_⟩
  · rw [h.dim_link hU hs] at hi
    by_cases h0 : i + 1 < 0
    · have : IsEmpty (faces (link K s) i) := ⟨fun t => by have := (Finset.mem_filter.1 t.2).2; omega⟩
      have : Subsingleton (Chains (link K s) i) := inferInstance
      exact Quotient.instSubsingletonQuotient _
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h0)
      have hik : i = (k : ℤ) - 1 := by omega
      rw [hik]
      exact (link_iff hU h.1 hs k).2 (h.2.2 s hs _ (by omega) (by omega))
  · have := h.dim_link hU h.1.1
    rw [link_empty] at this
    rw [this]
    simp

/-- The converse for a complex whose links have the right dimension. -/
theorem CMn.of_isCM {K : Finset (Finset V)} {U : Finset V} {n : ℕ} (hU : ∀ s ∈ K, s ⊆ U) (hK : IsCM K) (hn : ∀ s ∈ K, s.card ≤ n)
    (hp : ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ t.card = n) : CMn K U n := by
  refine ⟨hK.1, hn, fun σ hσ j hj hjn => ?_⟩
  obtain ⟨t, ht, hst, htn⟩ := hp σ hσ
  have h1 := hK.2 σ hσ ((j - σ.card : ℕ) - 1 : ℤ) (by
    have hm : t \ σ ∈ link K σ := Finset.mem_filter.2 ⟨hK.1.2 _ ht _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hst]⟩
    have := Finset.le_sup (f := Finset.card) hm
    have := Finset.card_sdiff_add_card_eq_card hst
    unfold dim
    omega)
  have := (link_iff hU hK.1 hσ (j - σ.card)).1 h1
  rwa [Nat.sub_add_cancel hj] at this

/-- `Fills X n σ E`: every top chain that is a relative cycle at `σ` agrees, on the facets through `σ`, with a top cycle that is zero on each facet that meets `E`. -/
def Fills (X : Finset (Finset V)) (U : Finset V) (n : ℕ) (σ : Finset V) (E : Set V) : Prop :=
  ∀ c : Finset V → ℤ, (∀ s, c s ≠ 0 → s ∈ X ∧ σ ⊆ s ∧ s.card = n) → (∀ t ∈ X, σ ⊆ t → t.card + 1 = n → D U c t = 0) →
    ∃ Z : Finset V → ℤ, (∀ s, Z s ≠ 0 → s ∈ X ∧ s.card = n) ∧ (∀ t ∈ X, t.card + 1 = n → D U Z t = 0) ∧ (∀ s, σ ⊆ s → Z s = c s) ∧
      ∀ s, (∃ v ∈ s, v ∈ E) → Z s = 0

/-- delete a set `E` of vertices of a Cohen-Macaulay complex, no two of them joined by an edge. If for every `x ∈ E` and every face `σ` through
`x` the relative top cycles at `σ` extend to top cycles that avoid the other vertices of `E`, the deletion is Cohen-Macaulay of the same dimension. -/
theorem delete_independent {X : Finset (Finset V)} {U : Finset V} {n : ℕ} (hX : CMn X U n) (hU : ∀ s ∈ X, s ⊆ U) (E : Finset V)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ s ∈ X, x ∈ s → y ∉ s) (hF : ∀ x ∈ E, ∀ σ ∈ X, x ∈ σ → Fills X U n σ {y | y ∈ E ∧ y ≠ x}) :
    CMn (X.filter fun s => Disjoint s E) U n := by
  classical
  have mk {s : Finset V} : s ∈ X.filter (fun s => Disjoint s E) ↔ s ∈ X ∧ ∀ x ∈ E, x ∉ s := by
    rw [Finset.mem_filter, Finset.disjoint_right]
  refine ⟨⟨mk.2 ⟨hX.1.1, by simp⟩, fun s hs t ht => ?_⟩, fun s hs => hX.2.1 s (mk.1 hs).1, fun σ hσ j hj hjn c hc hcy => ?_⟩
  · obtain ⟨h1, h2⟩ := mk.1 hs
    exact mk.2 ⟨hX.1.2 s h1 t ht, fun x hx h => h2 x hx (ht h)⟩
  obtain ⟨hσX, hσE⟩ := mk.1 hσ
  -- a filling in the whole complex
  obtain ⟨w, hw, hwc⟩ := hX.2.2 σ hσX j hj hjn c (fun s hs => by obtain ⟨a, b⟩ := hc s hs; exact ⟨(mk.1 a).1, b⟩) (fun t ht hσt htj => by
    by_cases htE : ∀ x ∈ E, x ∉ t
    · exact hcy t (mk.2 ⟨ht, htE⟩) hσt htj
    · push Not at htE
      obtain ⟨x, hx, hxt⟩ := htE
      refine Finset.sum_eq_zero fun v _ => ?_
      have : c (insert v t) = 0 := by
        by_contra hne
        exact (mk.1 (hc _ hne).1).2 x hx (Finset.mem_insert_of_mem hxt)
      rw [this, mul_zero])
  -- a correction at each deleted vertex
  have corr : ∀ x ∈ E, ∃ Z : Finset V → ℤ, (∀ s, Z s ≠ 0 → s ∈ X ∧ s.card = j + 1) ∧ (∀ t ∈ X, σ ⊆ t → t.card = j → D U Z t = 0) ∧
      (∀ s, insert x σ ⊆ s → Z s = w s) ∧ ∀ s, (∃ v ∈ s, v ∈ E ∧ v ≠ x) → Z s = 0 := by
    intro x hx
    have hxσ := hσE x hx
    by_cases hσx : insert x σ ∈ X
    swap
    · refine ⟨fun _ => 0, fun s hs => (hs rfl).elim, fun t _ _ _ => by unfold D; simp, fun s hs => ?_, fun _ _ => rfl⟩
      by_contra hne
      exact hσx (hX.1.2 s (hw s (Ne.symm hne)).1 _ hs)
    let wx : Finset V → ℤ := fun s => if insert x σ ⊆ s then w s else 0
    have hwx : ∀ s, wx s ≠ 0 → s ∈ X ∧ insert x σ ⊆ s ∧ s.card = j + 1 := by
      intro s hs
      by_cases h : insert x σ ⊆ s
      · dsimp only [wx] at hs
        rw [ite_eq_left h] at hs
        obtain ⟨a, b, d⟩ := hw s hs
        exact ⟨a, h, d⟩
      · exact (hs (ite_eq_right h)).elim
    have hwxc : ∀ t ∈ X, insert x σ ⊆ t → t.card = j → D U wx t = 0 := by
      intro t ht hxt htj
      have h1 : D U wx t = D U w t := D_congr fun s hs _ => ite_eq_left (hxt.trans hs)
      rw [h1, hwc t ht ((Finset.subset_insert _ _).trans hxt) htj]
      by_contra hne
      exact (mk.1 (hc t hne).1).2 x hx (hxt (Finset.mem_insert_self _ _))
    have hcs : (insert x σ).card = σ.card + 1 := Finset.card_insert_of_notMem hxσ
    rcases Nat.lt_or_ge (j + 1) n with hlt | hge
    · by_cases hjs : σ.card + 1 ≤ j + 1
      swap
      · omega
      obtain ⟨u, hu, huc⟩ := hX.2.2 _ hσx (j + 1) (by omega) hlt wx hwx (fun t ht hxt htj => hwxc t ht hxt (by omega))
      refine ⟨fun s => if s ∈ X ∧ s.card = j + 1 ∧ σ ⊆ s then D U u s else 0, fun s hs => ?_, fun t ht hσt htj => ?_, fun s hs => ?_, ?_⟩
      · by_contra hn
        exact hs (ite_eq_right fun h => hn ⟨h.1, h.2.1⟩)
      · have h1 : D U (fun s => if s ∈ X ∧ s.card = j + 1 ∧ σ ⊆ s then D U u s else 0) t = D U (D U u) t := by
          refine D_congr fun s hs hsc => ?_
          by_cases hsX : s ∈ X
          · exact ite_eq_left ⟨hsX, by omega, hσt.trans hs⟩
          · rw [ite_eq_right fun h => hsX h.1]
            symm
            refine Finset.sum_eq_zero fun v _ => ?_
            have : u (insert v s) = 0 := by
              by_contra hne
              exact hsX (hX.1.2 _ (hu _ hne).1 _ (Finset.subset_insert _ _))
            rw [this, mul_zero]
        rw [h1, D_D]
      · by_cases hsX : s ∈ X ∧ s.card = j + 1
        · dsimp only
          rw [ite_eq_left ⟨hsX.1, hsX.2, (Finset.subset_insert _ _).trans hs⟩, huc s hsX.1 hs hsX.2]
          exact ite_eq_left hs
        · dsimp only
          rw [ite_eq_right fun h => hsX ⟨h.1, h.2.1⟩]
          by_contra hne
          obtain ⟨a, b, d⟩ := hw s (Ne.symm hne)
          exact hsX ⟨a, d⟩
      · rintro s ⟨v, hvs, hvE, hvx⟩
        dsimp only
        split
        · refine Finset.sum_eq_zero fun v' _ => ?_
          have : u (insert v' s) = 0 := by
            by_contra hne
            obtain ⟨a, b, -⟩ := hu _ hne
            exact hE x hx v hvE hvx.symm _ a (b (Finset.mem_insert_self _ _)) (Finset.mem_insert_of_mem hvs)
          rw [this, mul_zero]
        · rfl
    · have hjn' : j + 1 = n := by omega
      obtain ⟨Z, z1, z2, z3, z4⟩ := hF x hx _ hσx (Finset.mem_insert_self _ _) wx (fun s hs => by obtain ⟨a, b, d⟩ := hwx s hs; exact ⟨a, b, by omega⟩)
        (fun t ht hxt htj => hwxc t ht hxt (by omega))
      refine ⟨Z, fun s hs => by obtain ⟨a, b⟩ := z1 s hs; exact ⟨a, by omega⟩, fun t ht _ htj => z2 t ht (by omega), fun s hs => ?_, z4⟩
      rw [z3 s hs]
      exact ite_eq_left hs
  choose! Z z1 z2 z3 z4 using corr
  refine ⟨fun s => if σ ⊆ s then w s - ∑ x ∈ E, Z x s else 0, fun s hs => ?_, fun s hs hσs hsj => ?_⟩
  · dsimp only at hs
    by_cases hσs : σ ⊆ s
    swap
    · exact (hs (ite_eq_right hσs)).elim
    rw [ite_eq_left hσs] at hs
    have hsX : s ∈ X ∧ s.card = j + 1 := by
      by_cases h0 : w s = 0
      · rw [h0, zero_sub, neg_ne_zero] at hs
        obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
        exact z1 x hx s hne
      · obtain ⟨a, _, b⟩ := hw s h0
        exact ⟨a, b⟩
    refine ⟨mk.2 ⟨hsX.1, fun x hx hxs => hs ?_⟩, hσs, hsX.2⟩
    rw [Finset.sum_eq_single x, z3 x hx s (Finset.insert_subset hxs hσs), sub_self]
    · intro y hy hyx
      exact z4 y hy s ⟨x, hxs, hx, hyx.symm⟩
    · exact fun h => (h hx).elim
  · obtain ⟨hsX, _⟩ := mk.1 hs
    have h1 : D U (fun s => if σ ⊆ s then w s - ∑ x ∈ E, Z x s else 0) s = D U (fun s => w s - ∑ x ∈ E, Z x s) s :=
      D_congr fun t ht _ => ite_eq_left (hσs.trans ht)
    rw [h1, D_sub, D_sum, Finset.sum_eq_zero fun x hx => z2 x hx s hsX hσs hsj, sub_zero, hwc s hsX hσs hsj]

/-- Prescription from a smaller face: if the deletion of `y` is Cohen-Macaulay, a relative top cycle at `σ` with `y ∈ σ` extends to one at `σ` without `y`. -/
theorem extend_one {X : Finset (Finset V)} {U : Finset V} {n : ℕ} (hX : IsComplex X) {τ : Finset V} {y : V} (hτ : τ ∈ X) (hy : y ∉ τ)
    (hdel : CMn (X.filter fun s => y ∉ s) U n) (hτn : τ.card < n) (c : Finset V → ℤ) (hc : ∀ s, c s ≠ 0 → s ∈ X ∧ insert y τ ⊆ s ∧ s.card = n)
    (hcy : ∀ t ∈ X, insert y τ ⊆ t → t.card + 1 = n → D U c t = 0) :
    ∃ c' : Finset V → ℤ, (∀ s, c' s ≠ 0 → s ∈ X ∧ τ ⊆ s ∧ s.card = n) ∧ (∀ t ∈ X, τ ⊆ t → t.card + 1 = n → D U c' t = 0) ∧ ∀ s, insert y τ ⊆ s → c' s = c s := by
  classical
  let b : Finset V → ℤ := fun t => if t ∈ X ∧ τ ⊆ t ∧ t.card + 1 = n ∧ y ∉ t then D U c t else 0
  have hb : ∀ t ∈ X, τ ⊆ t → t.card + 1 = n → D U c t = b t := by
    intro t ht hτt htn
    by_cases hyt : y ∈ t
    · rw [hcy t ht (Finset.insert_subset hyt hτt) htn]
      exact (ite_eq_right fun h => h.2.2.2 hyt).symm
    · exact (ite_eq_left ⟨ht, hτt, htn, hyt⟩).symm
  have hD : ∀ t, t ∉ X → D U c t = 0 := by
    intro t ht
    refine Finset.sum_eq_zero fun v _ => ?_
    have : c (insert v t) = 0 := by
      by_contra hne
      exact ht (hX.2 _ (hc _ hne).1 _ (Finset.subset_insert _ _))
    rw [this, mul_zero]
  obtain ⟨e, he, hec⟩ := hdel.2.2 τ (Finset.mem_filter.2 ⟨hτ, hy⟩) (n - 1) (by omega) (by omega) b (fun t ht => by
      have h : t ∈ X ∧ τ ⊆ t ∧ t.card + 1 = n ∧ y ∉ t := by by_contra hn; exact ht (ite_eq_right hn)
      exact ⟨Finset.mem_filter.2 ⟨h.1, h.2.2.2⟩, h.2.1, by omega⟩) (fun t ht hτt htn => by
      have h1 : D U b t = D U (D U c) t := by
        refine D_congr fun s hs hsc => ?_
        by_cases hsX : s ∈ X
        · exact (hb s hsX (hτt.trans hs) (by omega)).symm
        · rw [hD s hsX]
          exact ite_eq_right fun h => hsX h.1
      rw [h1, D_D])
  refine ⟨fun s => c s - e s, fun s hs => ?_, fun t ht hτt htn => ?_, fun s hs => ?_⟩
  · dsimp only at hs
    by_cases h0 : c s = 0
    · rw [h0, zero_sub, neg_ne_zero] at hs
      obtain ⟨a1, a2, a3⟩ := he s hs
      exact ⟨(Finset.mem_filter.1 a1).1, a2, by omega⟩
    · obtain ⟨a1, a2, a3⟩ := hc s h0
      exact ⟨a1, (Finset.subset_insert _ _).trans a2, a3⟩
  · rw [D_sub, hb t ht hτt htn, sub_eq_zero]
    by_cases hyt : y ∈ t
    · have h1 : b t = 0 := ite_eq_right fun h => h.2.2.2 hyt
      rw [h1]
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      have : e (insert v t) = 0 := by
        by_contra hne
        exact (Finset.mem_filter.1 (he _ hne).1).2 (Finset.mem_insert_of_mem hyt)
      rw [this, mul_zero]
    · exact (hec t (Finset.mem_filter.2 ⟨ht, hyt⟩) hτt (by omega)).symm
  · have : e s = 0 := by
      by_contra hne
      exact (Finset.mem_filter.1 (he _ hne).1).2 (hs (Finset.mem_insert_self _ _))
    dsimp only
    rw [this, sub_zero]

/-- If each single deletion is Cohen-Macaulay, it is enough to fill at the vertex. -/
theorem fills_of_vertex {X : Finset (Finset V)} {U : Finset V} {n : ℕ} (hX : IsComplex X) (hn : ∀ s ∈ X, s.card ≤ n) (hdel : ∀ y, {y} ∈ X → CMn (X.filter fun s => y ∉ s) U n)
    {x : V} {E : Set V} (hx : Fills X U n {x} E) {σ : Finset V} (hσ : σ ∈ X) (hxσ : x ∈ σ) : Fills X U n σ E := by
  classical
  suffices h : ∀ ρ : Finset V, x ∉ ρ → insert x ρ ∈ X → Fills X U n (insert x ρ) E by
    have := h (σ.erase x) (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase hxσ])
    rwa [Finset.insert_erase hxσ] at this
  intro ρ
  induction ρ using Finset.induction_on with
  | empty => intro _ _; simpa using hx
  | insert y ρ hyρ ih =>
    intro hxρ hmem c hc hcy
    rw [Finset.mem_insert, not_or] at hxρ
    have hcomm : insert x (insert y ρ) = insert y (insert x ρ) := Finset.insert_comm _ _ _
    have hsub : insert x ρ ∈ X := hX.2 _ hmem _ (by rw [hcomm]; exact Finset.subset_insert _ _)
    have hy' : y ∉ insert x ρ := by rw [Finset.mem_insert, not_or]; exact ⟨fun h => hxρ.1 h.symm, hyρ⟩
    rw [hcomm] at hc hcy hmem
    have hcard := hn _ hmem
    rw [Finset.card_insert_of_notMem hy'] at hcard
    obtain ⟨c', a1, a2, a3⟩ := extend_one hX hsub hy' (hdel y (hX.2 _ hmem _ (by simp))) (by omega) c hc hcy
    obtain ⟨Z, z1, z2, z3, z4⟩ := ih hxρ.2 hsub c' a1 a2
    refine ⟨Z, z1, z2, fun s hs => ?_, z4⟩
    rw [hcomm] at hs
    rw [z3 s ((Finset.subset_insert _ _).trans hs), a3 s hs]

end Rel

end QGChain

end ModDelF

open private gramBounds sub_pairing g_le_label g_eq_label_of_mem gram_lower crossing_changes_outgoing order support_pairing sheet_coordinates
  sheet_loss_bounds partner_dominance generation from Library.Steps.P6lkgen

section ModDelG

/-! # I. Filling through a vertex by link cycles, `m = 1` -/

namespace QGLink

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The wall inequality at a last facet, from the boundary at one ridge only. -/
theorem ridge_neg {U : Finset (CPFVtx I)} (hU : ∀ s ∈ cpf cs χ, s ⊆ U) {θ η : I →₀ ℝ} {rk : Finset (I →₀ ℝ) → ℕ}
    (hη : ∀ i, 0 < G η (Finsupp.single i 1)) (c : Finset (CPFVtx I) → ℤ) (hsup : ∀ s, c s ≠ 0 → s ∈ cpf cs χ ∧ s.card = Fintype.card I)
    {C0 C1 : Finset (I →₀ ℝ)} {z0 : W} {r : I →₀ ℝ} (hC0 : C0 ∈ clusters χ) (hC1 : C1 ∈ clusters χ)
    (hc : D U c (cfacet χ (C0 ∩ C1) z0) = 0) (hlast : IsLastFacet χ θ η rk c C0 z0) (hw : IsWall χ C0 C1 r) (hrk : rk C0 < rk C1) :
    G r (σ z0⁻¹ θ) < 0 := by
  classical
  let E := C0 ∩ C1
  obtain ⟨hC0face, hC0card⟩ := cluster_iff_full_face.mp hC0
  have hEcard : E.card + 1 = Fintype.card I := hw.2.1.trans hC0card
  obtain ⟨C, hC, z, hne, hes', hs'⟩ : ∃ C ∈ clusters χ, ∃ z : W, cfacet χ C z ≠ cfacet χ C0 z0 ∧ cfacet χ E z0 ⊆ cfacet χ C z ∧ c (cfacet χ C z) ≠ 0 := by
    have hsub : cfacet χ E z0 ⊆ cfacet χ C0 z0 := cfacet_subset_iff.mpr (fun a ha => ⟨Finset.inter_subset_left ha, rfl⟩)
    have hcE : (cfacet χ E z0).card = E.card := card_cfacet E z0
    have hcC : (cfacet χ C0 z0).card = C0.card := card_cfacet C0 z0
    obtain ⟨v0, hv0, hv0E⟩ : ∃ v ∈ cfacet χ C0 z0, v ∉ cfacet χ E z0 := by
      by_contra! hall
      have := Finset.card_le_card (show cfacet χ C0 z0 ⊆ cfacet χ E z0 from hall)
      omega
    have hins : insert v0 (cfacet χ E z0) = cfacet χ C0 z0 := by
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hv0 hsub) ?_
      rw [Finset.card_insert_of_notMem hv0E]
      omega
    have hv0U : v0 ∈ U \ cfacet χ E z0 := Finset.mem_sdiff.2 ⟨hU _ (cfacet_mem_cpf hC0face z0) hv0, hv0E⟩
    obtain ⟨v, hv, hvne, hcv⟩ : ∃ v ∈ U \ cfacet χ E z0, v ≠ v0 ∧ c (insert v (cfacet χ E z0)) ≠ 0 := by
      by_contra! hall
      have h1 : D U c (cfacet χ E z0) = F1.sign (insert v0 (cfacet χ E z0)) v0 * c (insert v0 (cfacet χ E z0)) :=
        Finset.sum_eq_single v0 (fun v hv hne => by rw [hall v hv hne, mul_zero]) (fun h => (h hv0U).elim)
      have h2 : D U c (cfacet χ E z0) = 0 := hc
      rw [h2, hins] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · unfold F1.sign at h
        exact pow_ne_zero _ (by norm_num) h
      · exact hlast.1 h
    obtain ⟨a1, a2⟩ := hsup _ hcv
    obtain ⟨C, hC, z, he⟩ := top_cfacet (F1.Glue.mem_faces_iff.mpr ⟨a1, by omega⟩)
    refine ⟨C, hC, z, fun h => hvne ?_, by rw [he]; exact Finset.subset_insert _ _, by rw [he]; exact hcv⟩
    rw [he] at h
    have hvE := (Finset.mem_sdiff.1 hv).2
    have h3 : v ∈ insert v0 (cfacet χ E z0) := by rw [hins, ← h]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.1 h3).resolve_right hvE
  have hsPair : ¬ (C = C0 ∧ z = z0) := by
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  have hlater := hlast.2 C hC z hsPair hs'
  have hsub := cfacet_subset_iff.mp hes'
  have hCcases := cluster_at_wall hC0 hC1 hC hw (fun a ha => (hsub a ha).1)
  have hfix a (ha : a ∈ E) : σ (z0⁻¹ * z) (lpt χ a) = lpt χ a := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← (hsub a ha).2,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  obtain ⟨t, ht, hu⟩ := (F16.Glue.rootReflection_bijective cs).1 r hw.2.2.1
  have hz : z = z0 ∨ z = z0 * t := by
    have hstab := HXP6S3Aux.wall_stabilizer (g := z0⁻¹ * z) hC0 hw (by
      intro a ha
      have ha' : a ∈ C0 ∧ a ∈ C1 := by simpa only [Finset.mem_inter] using ha
      apply hfix a
      simpa only [E, Finset.mem_inter] using ha')
    rcases hstab with h | h
    · exact Or.inl (inv_mul_eq_one.mp h).symm
    · exact Or.inr (by rw [← hu _ h]; simp)
  rcases hz with rfl | rfl
  · have hEq := hCcases.resolve_left (fun h => hsPair ⟨h, rfl⟩)
    subst C
    rcases hlater with h | ⟨_, h⟩
    · exact False.elim ((lt_irrefl _) h)
    · exact False.elim ((not_lt_of_ge hrk.le) h)
  · have hrη : 0 < G r η :=
      (F73.RootApi.mem_positiveRoots_iff_form_pos cs
        (fun i => by rw [F16.Glue.geometricForm_comm]; exact hη i) hw.2.2.1.1).mp hw.2.2.1
    obtain ⟨w, i, hr, htEq⟩ := ht
    have htinv : t⁻¹ = t := by rw [htEq, mul_inv_rev, mul_inv_rev, inv_inv, cs.inv_simple, mul_assoc]
    have htne : t ≠ 1 := F60.StabFacAux.isReflection_ne_one cs ⟨w, i, htEq⟩
    have hscore : G (σ (z0 * t)⁻¹ θ) η = G (σ z0⁻¹ θ) η - 2 * G r (σ z0⁻¹ θ) * G r η := by
      rw [mul_inv_rev, htinv, F16.Glue.geometricRepresentation_mul_apply, htEq,
        F16.Glue.geometricRepresentation_conj_apply, hr,
        LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left]
    by_contra! hn
    rcases hlater with h | ⟨h, _⟩
    · rw [hscore] at h
      linarith only [h, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn) hrη.le]
    · exact htne (mul_left_cancel (h.symm.trans (mul_one z0).symm))

/-- Then the last facet of a relative cycle at
`(a, p)` is the last facet of a link cycle `LK(D, z₂)` whose own facet `(D, z₂)` contains `(a, p)`. -/
theorem lead_through (hirr : IsIrreducible M) {U : Finset (CPFVtx I)} (hU : ∀ s ∈ cpf cs χ, s ⊆ U) {o : Finset (I →₀ ℝ) → ℤ}
    (hUnit : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) {a p : I →₀ ℝ} (haK : ∀ C ∈ clusters χ, a ∈ C → a ∈ P6DOM.Kset χ C)
    (θ η : (I →₀ ℝ)) (hθ : ∀ i : I, 0 < G θ (Finsupp.single i 1))
    (hθa : ∀ r ∈ positiveRoots cs, 0 < G r (lpt χ a) → ∀ z0 : W, σ z0 (lpt χ a) = p → G r (σ z0⁻¹ θ) < 0)
    (hη : ∀ i : I, 0 < G η (Finsupp.single i 1)) (hgeneric : Function.Injective (fun z : W => G (σ z⁻¹ θ) η))
    (rk : Finset (I →₀ ℝ) → ℕ) (hRank : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, rk C = rk C' → C = C')
    (hFlip : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, P6LF.flipLT χ C C' → rk C < rk C')
    (c : Finset (CPFVtx I) → ℤ) (hsup : ∀ s, c s ≠ 0 → s ∈ cpf cs χ ∧ (⟨a, p⟩ : CPFVtx I) ∈ s ∧ s.card = Fintype.card I)
    (hc : ∀ t ∈ cpf cs χ, (⟨a, p⟩ : CPFVtx I) ∈ t → t.card + 1 = Fintype.card I → D U c t = 0)
    (C0 : Finset (I →₀ ℝ)) (hC0 : C0 ∈ clusters χ) (z0 : W) (hlast : P6LF.IsLastFacet χ θ η rk c C0 z0) :
    ∃ D ∈ clusters χ, a ∈ D ∧ ∃ z₂ : W, σ z₂ (lpt χ a) = p ∧
      (LKc χ o D z₂ (cfacet χ C0 z0) = 1 ∨ LKc χ o D z₂ (cfacet χ C0 z0) = -1) ∧
      ∀ C ∈ clusters χ, ∀ z : W, ¬ (C = C0 ∧ z = z0) → LKc χ o D z₂ (cfacet χ C z) ≠ 0 → P6LF.later (cs := cs) θ η rk C0 z0 C z := by
  let _ : DecidableEq I := Classical.decEq I
  obtain ⟨haC0, hz0⟩ : a ∈ C0 ∧ σ z0 (lpt χ a) = p := by
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 (hsup _ hlast.1).2.1
    have h1 : b = a := congrArg CPFVtx.root he
    subst h1
    exact ⟨hb, congrArg CPFVtx.pt he⟩
  have hWalls : ∀ C ∈ P6V.clusters χ, ∀ r : I →₀ ℝ, P6V.IsWall χ C0 C r →
      (∀ a ∈ C0, a ∉ C → 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ a)) →
      F16.CoxeterMatrix.geometricForm M r (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) < 0 := by
    intro C hC r hw hs
    by_cases haC : a ∈ C
    · have hE : C0 ∩ C ∈ gammaC χ := (CpfApi.gammaC_isComplex cs χ).2 C0 (cluster_iff_full_face.mp hC0).1 _ Finset.inter_subset_left
      refine ridge_neg hU hη c (fun s hs => ⟨(hsup s hs).1, (hsup s hs).2.2⟩) hC0 hC (hc _ (cfacet_mem_cpf hE z0) ?_ ?_) hlast hw ?_
      · refine Finset.mem_image.2 ⟨a, Finset.mem_inter.2 ⟨haC0, haC⟩, ?_⟩
        change (⟨a, _⟩ : CPFVtx I) = _
        rw [hz0]
      · rw [card_cfacet, hw.2.1, (cluster_iff_full_face.mp hC0).2]
      · apply hFlip C0 hC0 C hC
        let _ : DecidableEq I := Classical.decEq I
        refine ⟨r, hw, fun a ha => ?_⟩
        obtain ⟨ha₀, ha₁⟩ := Finset.mem_sdiff.mp ha
        exact hs a ha₀ ha₁
    · exact hθa r hw.2.2.1 (hs a haC0 haC) z0 hz0
  let geoRep := F16.CoxeterSystem.geometricRepresentation cs
  let θ₀ := geoRep z0⁻¹ θ
  let K := P6DOM.Kset χ C0
  obtain ⟨coord, expandC0, recoverC0⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) C0
    (HXP6S3Aux.card_of_mem_clusters hC0)
    (HXP1L34Aux.face_independent χ (cluster_iff_full_face.mp hC0).1)
  have hNeg (k : I →₀ ℝ) (hk : k ∈ K) : coord θ₀ k < 0 := by
    obtain ⟨hk0, C, hC, r, hw, hkn, hp⟩ := Finset.mem_filter.mp hk
    have hwall := hWalls C hC r hw (fun b hb hbn => by
      simpa only [wall_off_label_unique hw hb hbn hk0 hkn] using hp)
    have horth (b : I →₀ ℝ) (hb : b ∈ C0) (hbk : b ≠ k) :
        F16.CoxeterMatrix.geometricForm M r (P1OD3.yM χ false b) = 0 := by
      have hbc : b ∈ C := by
        by_contra hbn
        exact hbk (wall_off_label_unique hw hb hbn hk0 hkn)
      rw [← lpt_eq_fan_point, F16.Glue.geometricForm_comm]
      let _ : DecidableEq I := Classical.decEq I
      exact hw.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbc⟩)
    have hpair := HXP1L34Aux.pair_expansion_at_wall hk0 (P1OD3.yM χ false) r horth (coord θ₀)
    rw [← expandC0 θ₀, ← lpt_eq_fan_point] at hpair
    change F16.CoxeterMatrix.geometricForm M r θ₀ < 0 at hwall
    rw [hpair] at hwall
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hn hp.le)) hwall
  have hKC0 : K ⊆ C0 := Finset.filter_subset _ _
  have expand (v : I →₀ ℝ) : v = ∑ b ∈ C0, coord v b • P6V.lpt χ b := by
    simpa only [lpt_eq_fan_point] using expandC0 v
  have hBasis (a : I →₀ ℝ) (ha : a ∈ C0) (k : I →₀ ℝ) (hk : k ∈ C0) :
      coord (P6V.lpt χ a) k = if k = a then 1 else 0 := by
    apply recoverC0 (fun b => if b = a then 1 else 0) _ ?_ k hk
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [lpt_eq_fan_point]
    · intro b _ hba
      simp [hba]
  obtain ⟨D, hD, hKD, hlink, ρ₀, hρ₀, q, hq, hSign⟩ :=
    sheet_coordinates hirr hC0 hθ z0⁻¹
  obtain ⟨labelPoint, hUpper, hLoss⟩ :=
    sheet_loss_bounds hirr hC0 hD hρ₀ hKD hlink coord expand hBasis q hSign
  have hDom :=
    partner_dominance hirr hKC0 hKD hD hρ₀ coord hBasis hNeg hq hUpper hLoss
  let z₂ := z0 * ρ₀
  have hp₀ : P6V.Partner χ C0 D (z0⁻¹ * z₂) := by simpa [z₂] using hρ₀
  have ha0 : a ∈ C0 := haC0
  have haD : a ∈ D := hKD (haK C0 hC0 ha0)
  refine ⟨D, hD, haD, z₂, by
    change F16.CoxeterSystem.geometricRepresentation cs (z0 * ρ₀) (lpt χ a) = p
    rw [F16.Glue.geometricRepresentation_mul_apply, partner_fixes_common_label hρ₀ ha0 haD, hz0], linkCoeff_unit hirr o hC0 (hUnit C0 hC0) hp₀, ?_⟩
  intro C hC z hne hnz
  let ρ := z⁻¹ * z₂
  have hp : P6V.Partner χ C D ρ := by
    by_contra hp
    exact hnz (by rw [linkCoeff_at_facet hirr o hC, ite_eq_right hp])
  obtain ⟨hCoords, hTie⟩ := hDom C hC ρ hp
  have hvec : geoRep (ρ * ρ₀⁻¹) θ₀ = geoRep z⁻¹ θ := by
    change F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹)
      (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) = geoRep z⁻¹ θ
    rw [← F16.Glue.geometricRepresentation_mul_apply]
    simp [geoRep, ρ, z₂, mul_assoc]
  refine later_of_coord_le hη hgeneric hRank hC0 hC hne (fun i => ?_) ?_
  · change θ₀ i ≤ (geoRep z⁻¹ θ) i
    rw [← hvec]
    exact hCoords i
  · intro hz
    have hEqual : geoRep (ρ * ρ₀⁻¹) θ₀ = θ₀ := by rw [hvec, hz]
    have hZero (k : I →₀ ℝ) (hk : k ∈ K) (g : I →₀ ℝ) (hg : P6DOM.IsG χ C k g) :
        P6V.lpt χ k - g = 0 := by
      have he : g = geoRep ρ (P6V.lpt χ k) :=
        HXP6JUAux.eq_of_cluster_pairings hirr hC
          (fun b hb => (hg b hb).trans (hp b hb k (hKD hk)).symm)
      rw [he]
      exact hTie hEqual k hk
    rcases order hirr C0 hC0 C hC hZero with he | hchain
    · exact (congrArg rk he).le
    · exact (rank_lt_of_flip_chain hFlip hchain).le

end Lifted

end QGLink

end ModDelG

section ModDelH

namespace QGLink

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The support of a link chain. -/
theorem link_support {o : Finset (I →₀ ℝ) → ℤ} {E : Finset (I →₀ ℝ)} {u : W} {s : Finset (CPFVtx I)} (h : LKc χ o E u s ≠ 0) :
    ∃ C ∈ clusters χ, ∃ ρ : W, Partner χ C E ρ ∧ s = cfacet χ C (u * ρ⁻¹) := by
  unfold LKc at h
  obtain ⟨C, hC, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ρ, hρ, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨C, hC, ρ, (Finset.mem_filter.1 hρ).2, ?_⟩
  by_contra hne
  exact h2 (ite_eq_right fun h => hne h.symm)

/-- a link cycle through `(a, p)` misses each vertex over a compatible label that is not joined to `(a, p)` by an edge. -/
theorem link_avoids (hirr : IsIrreducible M) {o : Finset (I →₀ ℝ) → ℤ} {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {a p : I →₀ ℝ} (haE : a ∈ E) {u : W}
    (hu : σ u (lpt χ a) = p) {y : CPFVtx I} (hy : ∃ C ∈ clusters χ, a ∈ C ∧ y.root ∈ C) (hxy : ∀ s ∈ cpf cs χ, (⟨a, p⟩ : CPFVtx I) ∈ s → y ∉ s)
    {s : Finset (CPFVtx I)} (hs : y ∈ s) : LKc χ o E u s = 0 := by
  let _ : DecidableEq I := Classical.decEq I
  by_contra hne
  obtain ⟨C, hC, ρ, hρ, rfl⟩ := link_support hne
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨C', hC', haC', hbC'⟩ := hy
  change b ∈ C' at hbC'
  obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC' hE
  have hfix : σ ρ'⁻¹ (lpt χ a) = lpt χ a := by
    have := partner_fixes_common_label hρ' haC' haE
    conv_lhs => rw [← this]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
  have hback (w : W) (x v : I →₀ ℝ) : G x (σ w⁻¹ v) = G (σ w x) v := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w x, F16.Glue.geometricRepresentation_apply_inv_apply]
  have heq : σ ρ⁻¹ (lpt χ b) = σ ρ'⁻¹ (lpt χ b) := by
    refine HXP6JUAux.eq_of_cluster_pairings hirr hE fun d hd => ?_
    rw [hback, hback, F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm (σ ρ' _)]
    exact (hρ b hb d hd).trans (hρ' b hbC' d hd).symm
  refine hxy (cfacet χ C' (u * ρ'⁻¹)) (cfacet_mem_cpf (cluster_iff_full_face.mp hC').1 _) (Finset.mem_image.2 ⟨a, haC', ?_⟩) (Finset.mem_image.2 ⟨b, hbC', ?_⟩)
  · change (⟨a, _⟩ : CPFVtx I) = _
    rw [F16.Glue.geometricRepresentation_mul_apply, hfix, hu]
  · change (⟨b, _⟩ : CPFVtx I) = ⟨b, _⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, heq]

/-- A direction near `-p`. -/
theorem near_neg {a p : I →₀ ℝ} (hp : ∀ i : I, G p (Finsupp.single i 1) ≤ 0) :
    ∃ θ η : I →₀ ℝ, (∀ i : I, 0 < G θ (Finsupp.single i 1)) ∧ (∀ i : I, 0 < G η (Finsupp.single i 1)) ∧
      Function.Injective (fun z : W => G (σ z⁻¹ θ) η) ∧
      ∀ r ∈ positiveRoots cs, 0 < G r (lpt χ a) → ∀ z0 : W, σ z0 (lpt χ a) = p → G r (σ z0⁻¹ θ) < 0 := by
  obtain ⟨θ1, h1⟩ := exists_unit_simple_pairings cs
  have hfin : (positiveRoots cs).Finite := by
    refine (Set.finite_range fun q : W × I => σ q.1 (simpleRoot q.2)).subset ?_
    rintro r ⟨⟨w, i, h⟩, _⟩
    exact ⟨(w, i), h⟩
  have hev : ∀ᶠ N : ℝ in Filter.atTop, ∀ r ∈ positiveRoots cs, ∀ z0 : W, 0 < G r (lpt χ a) → G r (σ z0⁻¹ θ1) < N * G r (lpt χ a) := by
    rw [Filter.eventually_all_finite hfin]
    intro r _
    rw [Filter.eventually_all]
    intro z0
    by_cases h0 : 0 < G r (lpt χ a)
    · filter_upwards [Filter.eventually_gt_atTop (G r (σ z0⁻¹ θ1) / G r (lpt χ a))] with N hN _
      rwa [div_lt_iff₀ h0] at hN
    · exact Filter.Eventually.of_forall fun N h => absurd h h0
  obtain ⟨N, hN, hN0⟩ := (hev.and (Filter.eventually_ge_atTop 0)).exists
  let θ : I →₀ ℝ := θ1 - N • p
  have hθ (i : I) : 0 < G θ (Finsupp.single i 1) := by
    have : G θ (Finsupp.single i 1) = G θ1 (Finsupp.single i 1) - N * G p (Finsupp.single i 1) := by
      simp only [θ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [this, h1]
    have := mul_nonneg hN0 (neg_nonneg.2 (hp i))
    linarith
  have hdom (i : I) : 0 < G (simpleRoot i) θ := by
    rw [F16.Glue.geometricForm_comm]
    exact hθ i
  have horbit : Function.Injective (fun z : W => σ z⁻¹ θ) := by
    intro z w h
    have hfix : σ (z * w⁻¹) θ = θ := by
      change σ z⁻¹ θ = σ w⁻¹ θ at h
      rw [F16.Glue.geometricRepresentation_mul_apply, ← h, F16.Glue.geometricRepresentation_apply_inv_apply]
    have hone : z * w⁻¹ = 1 := F73.Bridge.eq_one_of_mem_openChamber cs hdom (fun i => by rw [hfix]; exact hdom i)
    calc z = (z * w⁻¹) * w := by simp
      _ = w := by rw [hone, one_mul]
  let d (q : {q : W × W // q.1 ≠ q.2}) : I →₀ ℝ := σ q.1.1⁻¹ θ - σ q.1.2⁻¹ θ
  obtain ⟨η, hη, havoid⟩ := exists_dominant_avoiding cs h1 d fun q h => q.property (horbit (sub_eq_zero.mp h))
  refine ⟨θ, η, hθ, hη, fun z w h => ?_, fun r hr hpos z0 hz0 => ?_⟩
  · by_contra hne
    apply havoid ⟨(z, w), hne⟩
    change G (σ z⁻¹ θ - σ w⁻¹ θ) η = 0
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact h
  · have h2 : σ z0⁻¹ p = lpt χ a := by rw [← hz0]; exact F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
    have h3 : G r (σ z0⁻¹ θ) = G r (σ z0⁻¹ θ1) - N * G r (lpt χ a) := by
      simp only [θ, map_sub, map_smul, smul_eq_mul, h2]
    rw [h3]
    have := hN r hr z0 hpos
    linarith

/-- A label with a dominant weight is kept by every increasing flip. -/
theorem kept_of_dominant {a : I →₀ ℝ} (ha : ∀ r ∈ positiveRoots cs, 0 ≤ G r (lpt χ a)) (hirr : IsIrreducible M) : ∀ C ∈ clusters χ, a ∈ C → a ∈ P6DOM.Kset χ C := by
  classical
  intro C hC haC
  obtain ⟨E, hE, r, hw, hCE⟩ := wall_at_label hC haC
  have haE : a ∉ E := by
    have : a ∈ C \ E := by rw [hCE]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.1 this).2
  refine Finset.mem_filter.2 ⟨haC, E, hE, r, hw, haE, lt_of_le_of_ne (ha r hw.2.2.1) fun h0 => ?_⟩
  -- otherwise the wall root is orthogonal to the whole cluster
  have hz : r = 0 := by
    refine HXP6JUAux.eq_of_cluster_pairings hirr hC fun b hb => ?_
    rw [map_zero]
    by_cases hba : b = a
    · rw [hba, F16.Glue.geometricForm_comm, ← h0]
    · refine hw.2.2.2 b (Finset.mem_inter.2 ⟨hb, ?_⟩)
      by_contra hbE
      have : b ∈ C \ E := Finset.mem_sdiff.2 ⟨hb, hbE⟩
      rw [hCE] at this
      exact hba (Finset.mem_singleton.1 this)
  exact F16.Glue.root_ne_zero cs hw.2.2.1.1 hz

/-- the weight of the label `a` is dominant and the point `p` is antidominant. -/
theorem fill_initial (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) {U : Finset (CPFVtx I)} (hU : ∀ s ∈ cpf cs χ, s ⊆ U) {a p : I →₀ ℝ}
    (ha : ∀ r ∈ positiveRoots cs, 0 ≤ G r (lpt χ a)) (hp : ∀ i : I, G p (Finsupp.single i 1) ≤ 0) (E : Set (CPFVtx I))
    (hE : ∀ y ∈ E, (∃ C ∈ clusters χ, a ∈ C ∧ y.root ∈ C) ∧ ∀ s ∈ cpf cs χ, (⟨a, p⟩ : CPFVtx I) ∈ s → y ∉ s) :
    Fills (cpf cs χ) U (Fintype.card I) {(⟨a, p⟩ : CPFVtx I)} E := by
  let _ : DecidableEq I := Classical.decEq I
  intro c hsup hc
  have hsup' : ∀ s, c s ≠ 0 → s ∈ cpf cs χ ∧ (⟨a, p⟩ : CPFVtx I) ∈ s ∧ s.card = Fintype.card I := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hsup s hs
    exact ⟨h1, Finset.singleton_subset_iff.1 h2, h3⟩
  obtain ⟨o, ho, hUnit⟩ := HXP6LKGENAux.orientation hirr hn χ
  obtain ⟨θ, η, hθ, hη, hgeneric, hθa⟩ := near_neg (cs := cs) (χ := χ) (a := a) hp
  obtain ⟨rk, hrk, hflip⟩ := exists_flip_rank hirr χ hθ
  let : Fintype W := Fintype.ofFinite W
  let indices := (clusters χ ×ˢ (Finset.univ : Finset W)).filter fun q => a ∈ q.1 ∧ σ q.2 (lpt χ a) = p
  have memPair (q : Finset (I →₀ ℝ) × W) : q ∈ indices ↔ q.1 ∈ clusters χ ∧ a ∈ q.1 ∧ σ q.2 (lpt χ a) = p := by simp [indices]
  have memF (C : Finset (I →₀ ℝ)) (z : W) : (⟨a, p⟩ : CPFVtx I) ∈ cfacet χ C z ↔ a ∈ C ∧ σ z (lpt χ a) = p := by
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h
      have h1 : b = a := congrArg CPFVtx.root he
      subst h1
      exact ⟨hb, congrArg CPFVtx.pt he⟩
    · rintro ⟨h1, h2⟩
      refine Finset.mem_image.2 ⟨a, h1, ?_⟩
      change (⟨a, _⟩ : CPFVtx I) = _
      rw [h2]
  let score : W → ℝ := fun z => G (σ z⁻¹ θ) η
  have hscore : Function.Injective score := hgeneric
  let key : (Finset (I →₀ ℝ) × W) → ℝ ×ₗ ℕ := fun p => toLex (-score p.2, rk p.1)
  have hkey : Set.InjOn key (indices : Set (Finset (I →₀ ℝ) × W)) := by
    intro p hp q hq he
    have hs : -score p.2 = -score q.2 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).1) he
    have hr : rk p.1 = rk q.1 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) he
    exact Prod.ext (hrk p.1 ((memPair p).mp hp).1 q.1 ((memPair q).mp hq).1 hr) (hscore (neg_inj.mp hs))
  have horder (p q : Finset (I →₀ ℝ) × W) : key q < key p ↔ P6LF.later (cs := cs) θ η rk p.1 p.2 q.1 q.2 := by
    change toLex (-score q.2, rk q.1) < toLex (-score p.2, rk p.1) ↔ score p.2 < score q.2 ∨ (p.2 = q.2 ∧ rk q.1 < rk p.1)
    simp only [Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff, neg_inj]
    constructor
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(hscore h).symm, hr⟩
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨congrArg score h.symm, hr⟩
  let face := fun p : Finset (I →₀ ℝ) × W => cfacet χ p.1 p.2
  let chain := fun p : Finset (I →₀ ℝ) × W => LKc χ o p.1 p.2
  have hlksup (q : Finset (I →₀ ℝ) × W) (s : Finset (CPFVtx I)) (hs : chain q s ≠ 0) : s ∈ cpf cs χ ∧ s.card = Fintype.card I := by
    obtain ⟨C, hC, ρ, _, rfl⟩ := link_support hs
    obtain ⟨h1, h2⟩ := cluster_iff_full_face.mp hC
    exact ⟨cfacet_mem_cpf h1 _, by rw [card_cfacet, h2]⟩
  have hlkcyc (q : Finset (I →₀ ℝ) × W) (hq : q ∈ indices) (t : Finset (CPFVtx I)) (ht : t ∈ cpf cs χ) (htn : t.card + 1 = Fintype.card I) : D U (chain q) t = 0 := by
    have hcyc := HXP6S4CAux.cycle_of_partner_exists hirr ((memPair q).mp hq).1 (fun _ hC => HXP6S3Aux.partner_exists hirr hC ((memPair q).mp hq).1) ho q.2
    have htf : t ∈ F1.faces (cpf cs χ) ((Fintype.card I : ℤ) - 2) := F1.Glue.mem_faces_iff.mpr ⟨ht, by omega⟩
    have := congrFun hcyc ⟨t, htf⟩
    rw [D_univ hU (c := chain q) (fun s hs => (hlksup q s hs).1) _ _ (by ring) ⟨t, htf⟩] at this
    exact this
  let cycle : (Finset (CPFVtx I) → ℤ) → Prop := fun f => (∀ s, f s ≠ 0 → s ∈ cpf cs χ) ∧
    ∀ t ∈ cpf cs χ, (⟨a, p⟩ : CPFVtx I) ∈ t → t.card + 1 = Fintype.card I → D U f t = 0
  have hsub : ∀ f, cycle f → ∀ d ∈ indices, ∀ k : ℤ, cycle (fun s => f s - k * chain d s) := by
    intro f hf d hd k
    refine ⟨fun s hs => ?_, fun t ht hat htn => ?_⟩
    · by_contra hn
      have h1 : f s = 0 := by by_contra h; exact hn (hf.1 s h)
      have h2 : chain d s = 0 := by by_contra h; exact hn (hlksup d s h).1
      exact hs (by dsimp only; rw [h1, h2, mul_zero, sub_zero])
    rw [D_sub, hf.2 t ht hat htn]
    have : D U (fun s => k * chain d s) t = k * D U (chain d) t := by
      unfold D
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [this, hlkcyc d hd t ht htn, mul_zero, sub_zero]
  have hpivot : ∀ f, cycle f → ∀ q ∈ indices, f (face q) ≠ 0 → (∀ q' ∈ indices, q' ≠ q → f (face q') ≠ 0 → key q' < key q) →
      ∃ d ∈ indices, (chain d (face q) = 1 ∨ chain d (face q) = -1) ∧ ∀ q' ∈ indices, q' ≠ q → chain d (face q') ≠ 0 → key q' < key q := by
    intro f hf q hq hfq hlast
    -- cut `f` down to the facets through the vertex
    let g : Finset (CPFVtx I) → ℤ := fun s => if s ∈ cpf cs χ ∧ (⟨a, p⟩ : CPFVtx I) ∈ s ∧ s.card = Fintype.card I then f s else 0
    have hgsup : ∀ s, g s ≠ 0 → s ∈ cpf cs χ ∧ (⟨a, p⟩ : CPFVtx I) ∈ s ∧ s.card = Fintype.card I := fun s hs => by
      by_contra hn
      exact hs (ite_eq_right hn)
    obtain ⟨hq1, hq2, hq3⟩ := (memPair q).mp hq
    have hgv (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ) (z : W) (haC : a ∈ C) (hz : σ z (lpt χ a) = p) : g (cfacet χ C z) = f (cfacet χ C z) := by
      obtain ⟨h1, h2⟩ := cluster_iff_full_face.mp hC
      exact ite_eq_left ⟨cfacet_mem_cpf h1 _, (memF C z).2 ⟨haC, hz⟩, by rw [card_cfacet, h2]⟩
    have hgc : ∀ t ∈ cpf cs χ, (⟨a, p⟩ : CPFVtx I) ∈ t → t.card + 1 = Fintype.card I → D U g t = 0 := by
      intro t ht hat htn
      rw [← hf.2 t ht hat htn]
      unfold D
      refine Finset.sum_congr rfl fun v hv => ?_
      congr 1
      by_cases hX : insert v t ∈ cpf cs χ
      · exact ite_eq_left ⟨hX, Finset.mem_insert_of_mem hat, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hv).2]; exact htn⟩
      · have h1 : f (insert v t) = 0 := by by_contra h; exact hX (hf.1 _ h)
        rw [h1]
        exact ite_eq_right fun h => hX h.1
    have hqLast : P6LF.IsLastFacet χ θ η rk g q.1 q.2 := by
      refine ⟨by rw [hgv q.1 hq1 q.2 hq2 hq3]; exact hfq, ?_⟩
      intro C hC z hne hnz
      obtain ⟨haC, hz⟩ := (memF C z).1 (hgsup _ hnz).2.1
      rw [hgv C hC z haC hz] at hnz
      exact (horder q (C, z)).mp (hlast (C, z) ((memPair (C, z)).mpr ⟨hC, haC, hz⟩) (fun he => hne ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩) hnz)
    obtain ⟨E0, hE0, haE0, z, hz, hunit, hsmall⟩ := lead_through hirr hU hUnit (kept_of_dominant ha hirr) θ η hθ hθa hη hgeneric rk hrk hflip g hgsup hgc q.1 hq1 q.2 hqLast
    refine ⟨(E0, z), (memPair (E0, z)).mpr ⟨hE0, haE0, hz⟩, hunit, fun q' hq' hne hnz => ?_⟩
    exact (horder q q').mpr (hsmall q'.1 ((memPair q').mp hq').1 q'.2 (fun h => hne (Prod.ext h.1 h.2)) hnz)
  obtain ⟨k, hk⟩ := span_of_unit_last indices key face chain cycle hkey hsub hpivot c ⟨fun s hs => (hsup s hs).1, fun t ht hat htn => hc t ht (Finset.singleton_subset_iff.2 hat) htn⟩
  refine ⟨fun s => ∑ d ∈ indices, k d * chain d s, fun s hs => ?_, fun t ht htn => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨d, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact hlksup d s (right_ne_zero_of_mul hne)
  · rw [D_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : D U (fun s => k d * chain d s) t = k d * D U (chain d) t := by
      unfold D
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [this, hlkcyc d hd t ht htn, mul_zero]
  · by_cases hsX : s ∈ cpf cs χ ∧ s.card = Fintype.card I
    · obtain ⟨C, hC, z, rfl⟩ := top_cfacet (F1.Glue.mem_faces_iff.mpr ⟨hsX.1, by omega⟩)
      obtain ⟨haC, hz⟩ := (memF C z).1 (Finset.singleton_subset_iff.1 hs)
      exact (hk (C, z) ((memPair (C, z)).mpr ⟨hC, haC, hz⟩)).symm
    · have h1 : c s = 0 := by
        by_contra hne
        obtain ⟨a1, _, a3⟩ := hsup s hne
        exact hsX ⟨a1, a3⟩
      rw [h1]
      refine Finset.sum_eq_zero fun d _ => ?_
      have : chain d s = 0 := by
        by_contra hne
        exact hsX (hlksup d s hne)
      rw [this, mul_zero]
  · rintro s ⟨y, hys, hyE⟩
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨h1, h2, h3⟩ := (memPair d).mp hd
    have : chain d s = 0 := link_avoids hirr h1 h2 h3 (hE y hyE).1 (hE y hyE).2 hys
    rw [this, mul_zero]

end Lifted

end QGLink

end ModDelH

section ModDelI

/-! # J. Three deletions at `m = 1` -/

namespace QGLink

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

section Move

variable {V : Type} [LinearOrder V]

/-- The chain moved by a permutation of the vertices. -/
def psh (e : V ≃ V) (c : Finset V → ℤ) (s : Finset V) : ℤ :=
  F4.RelChain.relSign e (s.map e.symm.toEmbedding) * c (s.map e.symm.toEmbedding)

theorem D_map (e : V ≃ V) {U : Finset V} (hU : ∀ v, e v ∈ U ↔ v ∈ U) (c : Finset V → ℤ) (t : Finset V) :
    D U (psh e c) (t.map e.toEmbedding) = F4.RelChain.relSign e t * D U c t := by
  unfold D
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun v _ => e v) (fun v hv => ?_) (fun a _ b _ h => e.injective h) (fun w hw => ?_) (fun v hv => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    refine Finset.mem_sdiff.2 ⟨(hU v).2 h1, fun h => h2 ?_⟩
    obtain ⟨b, hb, he⟩ := Finset.mem_map.1 h
    exact e.injective he ▸ hb
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
    refine ⟨e.symm w, Finset.mem_sdiff.2 ⟨(hU _).1 (by rwa [Equiv.apply_symm_apply]), fun h => h2 ?_⟩, Equiv.apply_symm_apply _ _⟩
    exact Finset.mem_map.2 ⟨_, h, Equiv.apply_symm_apply _ _⟩
  · have hvt := (Finset.mem_sdiff.1 hv).2
    have hm : insert (e v) (t.map e.toEmbedding) = (insert v t).map e.toEmbedding := by rw [Finset.map_insert]; rfl
    rw [hm]
    unfold psh
    rw [F4.RelChain.map_symm_map]
    have h := F4.RelChain.relSign_sign e (insert v t) v (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hvt] at h
    calc F4.RelChain.relSign e t * (F1.sign (insert v t) v * c (insert v t)) = (F1.sign (insert v t) v * F4.RelChain.relSign e t) * c (insert v t) := by ring
      _ = _ := by rw [← h]; ring

/-- Filling is carried back along an automorphism. -/
theorem fills_back {X : Finset (Finset V)} {U : Finset V} {n : ℕ} (e : V ≃ V) (hU : ∀ v, e v ∈ U ↔ v ∈ U) (hX : ∀ s, s.map e.toEmbedding ∈ X ↔ s ∈ X) {x : V} {E E' : Set V}
    (hE : ∀ y ∈ E, e y ∈ E') (h : Fills X U n {e x} E') : Fills X U n {x} E := by
  intro c hc hcy
  have hsq (s : Finset V) : F4.RelChain.relSign e s * F4.RelChain.relSign e s = 1 := F4.RelChain.relSign_mul_self e s
  have hX' (s : Finset V) : s.map e.symm.toEmbedding ∈ X ↔ s ∈ X := by rw [← hX, F4.RelChain.map_map_symm]
  obtain ⟨Z, z1, z2, z3, z4⟩ := h (psh e c) (fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hc _ (right_ne_zero_of_mul hs)
      refine ⟨(hX' s).1 h1, ?_, by rwa [Finset.card_map] at h3⟩
      rw [Finset.singleton_subset_iff] at h2 ⊢
      obtain ⟨b, hb, he⟩ := Finset.mem_map.1 h2
      have : b = e x := by rw [← he]; exact (e.apply_symm_apply b).symm
      rwa [this] at hb) (fun t ht hxt htn => by
      have h1 := D_map e hU c (t.map e.symm.toEmbedding)
      rw [F4.RelChain.map_map_symm] at h1
      rw [h1, hcy _ ((hX' t).2 ht) ?_ (by rwa [Finset.card_map]), mul_zero]
      rw [Finset.singleton_subset_iff] at hxt ⊢
      exact Finset.mem_map.2 ⟨e x, hxt, e.symm_apply_apply x⟩)
  let Z' : Finset V → ℤ := fun s => F4.RelChain.relSign e s * Z (s.map e.toEmbedding)
  have hZ : psh e Z' = Z := by
    funext s
    unfold psh
    dsimp only [Z']
    rw [← mul_assoc, hsq, one_mul, F4.RelChain.map_map_symm]
  refine ⟨Z', fun s hs => ?_, fun t ht htn => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := z1 _ (right_ne_zero_of_mul hs)
    exact ⟨(hX s).1 h1, by rwa [Finset.card_map] at h2⟩
  · have h1 := D_map e hU Z' t
    rw [hZ, z2 _ ((hX t).2 ht) (by rwa [Finset.card_map])] at h1
    have h2 := congrArg (fun a => F4.RelChain.relSign e t * a) h1
    simp only [mul_zero, ← mul_assoc, hsq, one_mul] at h2
    exact h2.symm
  · have h1 : ({e x} : Finset V) ⊆ s.map e.toEmbedding := by
      rw [Finset.singleton_subset_iff] at hs ⊢
      exact Finset.mem_map.2 ⟨x, hs, rfl⟩
    dsimp only [Z']
    rw [z3 _ h1]
    unfold psh
    rw [F4.RelChain.map_symm_map, ← mul_assoc, hsq, one_mul]
  · rintro s ⟨y, hys, hyE⟩
    dsimp only [Z']
    rw [z4 _ ⟨e y, Finset.mem_map.2 ⟨y, hys, rfl⟩, hE y hyE⟩, mul_zero]

/-- A simplicial automorphism of the vertex set extends to a permutation. -/
theorem extend_aut {X : Finset (Finset V)} (hXc : ∀ s ∈ X, s ⊆ verts X) {T : V → V} (hT : F18.IsSimpAut X T) :
    ∃ e : V ≃ V, (∀ v ∈ verts X, e v = T v) ∧ (∀ v, e v ∈ verts X ↔ v ∈ verts X) ∧ ∀ s, s.map e.toEmbedding ∈ X ↔ s ∈ X := by
  classical
  let f : Equiv.Perm {v // v ∈ verts X} := Equiv.ofBijective (fun v => ⟨T v.1, hT.1.1 v.2⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (hT.1.2.1 a.2 b.2 (congrArg Subtype.val h))
    · rintro ⟨w, hw⟩
      obtain ⟨v, hv, he⟩ := hT.1.2.2 hw
      exact ⟨⟨v, hv⟩, Subtype.ext he⟩)
  let e : Equiv.Perm V := Equiv.Perm.ofSubtype f
  have h1 : ∀ v ∈ verts X, e v = T v := fun v hv => Equiv.Perm.ofSubtype_apply_of_mem f hv
  have h2 : ∀ v, e v ∈ verts X ↔ v ∈ verts X := by
    intro v
    by_cases hv : v ∈ verts X
    · rw [h1 v hv]
      exact ⟨fun _ => hv, fun _ => hT.1.1 hv⟩
    · rw [show e v = v from Equiv.Perm.ofSubtype_apply_of_not_mem f hv]
  refine ⟨e, h1, h2, fun s => ?_⟩
  by_cases hs : s ⊆ verts X
  · have he : s.map e.toEmbedding = s.image T := by
      rw [Finset.map_eq_image]
      exact Finset.image_congr fun v hv => h1 v (hs hv)
    rw [he]
    exact (hT.2 s hs).symm
  · refine ⟨fun h => (hs fun v hv => (h2 v).1 (hXc _ h (Finset.mem_map.2 ⟨v, hv, rfl⟩))).elim, fun h => (hs (hXc _ h)).elim⟩

end Move

/-- The filling property at a vertex, against every set of vertices over compatible labels that are not joined to it by an edge. -/
def GoodAt (χ : Bicolouring cs) (x : CPFVtx I) : Prop :=
  ∀ E : Set (CPFVtx I), (∀ y ∈ E, y ∈ verts (cpf cs χ) ∧ (∃ C ∈ clusters χ, x.root ∈ C ∧ y.root ∈ C) ∧ ∀ s ∈ cpf cs χ, x ∈ s → y ∉ s) →
    Fills (cpf cs χ) (verts (cpf cs χ)) (Fintype.card I) {x} E

theorem sub_verts {s : Finset (CPFVtx I)} (hs : s ∈ cpf cs χ) : s ⊆ verts (cpf cs χ) := fun v hv => by
  classical
  unfold verts
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_biUnion.2 ⟨s, hs, hv⟩, (CpfApi.cpf_isComplex cs χ).2 s hs _ (Finset.singleton_subset_iff.2 hv)⟩

theorem good_back {T : CPFVtx I → CPFVtx I} (hT : F18.IsSimpAut (cpf cs χ) T) (φ : (I →₀ ℝ) → (I →₀ ℝ)) (hφ : ∀ v ∈ verts (cpf cs χ), (T v).root = φ v.root)
    {x : CPFVtx I} (hx : x ∈ verts (cpf cs χ)) (h : GoodAt χ (T x)) : GoodAt χ x := by
  classical
  intro E hE
  obtain ⟨e, h1, h2, h3⟩ := extend_aut (fun s hs => sub_verts hs) hT
  refine fills_back e h2 h3 (E' := {y' | ∃ y ∈ E, y' = e y}) (fun y hy => ⟨y, hy, rfl⟩) ?_
  rw [h1 x hx]
  refine h _ ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨a1, ⟨C, hC, hxC, hyC⟩, a3⟩ := hE y hy
  refine ⟨(h2 y).2 a1, ?_, fun s hs hxs hys => ?_⟩
  · -- the image of a facet over `C`
    obtain ⟨c1, c2⟩ := cluster_iff_full_face.mp hC
    have hF := cfacet_mem_cpf (cs := cs) c1 1
    have hF' := (h3 _).2 hF
    obtain ⟨C', hC', z', he⟩ := top_cfacet (F1.Glue.mem_faces_iff.mpr ⟨hF', by rw [Finset.card_map, card_cfacet, c2]; ring⟩)
    have hmem (b : I →₀ ℝ) (hb : b ∈ C) : φ b ∈ C' := by
      have hv : vtx χ 1 b ∈ cfacet χ C (1 : W) := Finset.mem_image_of_mem _ hb
      have hv' : e (vtx χ 1 b) ∈ cfacet χ C' z' := by rw [he]; exact Finset.mem_map.2 ⟨_, hv, rfl⟩
      obtain ⟨b', hb', hbe⟩ := Finset.mem_image.1 hv'
      have h4 : b' = φ b := by
        have := congrArg CPFVtx.root hbe
        rw [h1 _ (sub_verts hF hv), hφ _ (sub_verts hF hv)] at this
        exact this
      exact h4 ▸ hb'
    exact ⟨C', hC', by rw [hφ x hx]; exact hmem _ hxC, by rw [h1 y a1, hφ y a1]; exact hmem _ hyC⟩
  · have hs' : s.map e.symm.toEmbedding ∈ cpf cs χ := by rw [← h3, F4.RelChain.map_map_symm]; exact hs
    refine a3 _ hs' (Finset.mem_map.2 ⟨T x, hxs, ?_⟩) (Finset.mem_map.2 ⟨e y, hys, e.symm_apply_apply y⟩)
    rw [← h1 x hx]
    exact e.symm_apply_apply x

theorem lpt_neg (a : I →₀ ℝ) : lpt χ (-a) = -lpt χ a := by
  have h : xv χ (-a) = -xv χ a := (F44.Bridge.xv_eq_iff cs χ (-a) (-xv χ a)).2 (by
    have := F44.Bridge.xv_sub cs χ a
    rw [map_neg, ← neg_sub', this])
  unfold lpt
  rw [h, map_neg]

/-- Every vertex over an initial label is good. -/
theorem good_initial (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) {x : CPFVtx I} (hx : x ∈ verts (cpf cs χ)) (i : I)
    (h : (χ.colour i = false ∧ x.root = -simpleRoot i) ∨ (χ.colour i = true ∧ x.root = simpleRoot i)) : GoodAt χ x := by
  classical
  have hdom : ∀ r ∈ positiveRoots cs, 0 ≤ G r (lpt χ x.root) := by
    have hterm : SUP1.Terminal χ (-x.root) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨i, h1, by rw [h2, neg_neg]⟩
      · exact Or.inr ⟨i, h1, by rw [h2]⟩
    obtain ⟨j, hj⟩ := terminal_weight hterm
    intro r hr
    have h1 := hj r
    rw [lpt_neg, map_neg, neg_inj] at h1
    rw [h1]
    have := hr.2 j
    positivity
  let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
  obtain ⟨u, hu⟩ := QGFlats.to_negative Q x.pt
  refine good_back (F18.OptApi.isSimpAut_act cs χ u) id (fun _ _ => rfl) hx ?_
  intro E hE
  have hu' : ∀ k : I, G (σ u x.pt) (Finsupp.single k 1) ≤ 0 := fun k => by
    rw [F16.Glue.geometricForm_comm]
    exact hu k
  exact fill_initial hirr hn (fun s hs => sub_verts hs) hdom hu' E fun y hy => ⟨(hE y hy).2.1, (hE y hy).2.2⟩

theorem good_all (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) : ∀ x ∈ verts (cpf cs χ), GoodAt χ x := by
  classical
  obtain ⟨hS1, _, hS3⟩ := F44.JvS.jvS_amb cs hirr χ
  obtain ⟨hR1, _, _⟩ := F44.JvSR.jvSR_amb cs hirr χ (F72.Rot.levelsL1_of cs hirr χ)
  have main : ∀ n : ℕ, ∀ x ∈ verts (cpf cs χ), ∀ i, (Rphi χ)^[n] x.root = -simpleRoot i → GoodAt χ x := by
    intro n
    induction n with
    | zero =>
      intro x hx i hi
      change x.root = _ at hi
      by_cases hc : χ.colour i = false
      · exact good_initial hirr hn hx i (Or.inl ⟨hc, hi⟩)
      · have hc' : χ.colour i = true := by simpa using hc
        refine good_back hS1 (Sphi χ) (fun _ _ => rfl) hx (good_initial hirr hn (hS1.1.1 hx) i (Or.inr ⟨hc', ?_⟩))
        change Sphi χ x.root = _
        rw [hi]
        unfold Sphi
        rw [ite_eq_right (by
          rintro ⟨j, hj, he⟩
          have : i = j := Finsupp.single_left_injective one_ne_zero (neg_injective he)
          rw [← this, hc'] at hj
          exact absurd hj (by simp)), ite_eq_left ⟨i, hc', Or.inr rfl⟩, neg_neg]
    | succ n ih =>
      intro x hx i hi
      have hy := hR1.1.1 hx
      refine good_back hR1 (fun a => Sphi χ (Rphi χ a)) (fun _ _ => rfl) hx ?_
      refine good_back hS1 (Sphi χ) (fun _ _ => rfl) hy ?_
      refine ih _ (hS1.1.1 hy) i ?_
      have : (Fx χ F16.Refl.S (Fx χ F16.Refl.SR x)).root = Rphi χ x.root := by
        change Sphi χ (Sphi χ (Rphi χ x.root)) = _
        have hroot : x.root ∈ aPos cs := ((F44.Vert.mem_verts_cpf cs χ x).mp hx).1
        have hl : (x.root, 1) ∈ FUSS.labelsM cs 1 := (HXFUSS.label_one cs _).2 ⟨hroot, rfl⟩
        have h1 := HXFUSS.cod_rot ⟨I, M, W, cs, χ, hirr⟩ 1 le_rfl ((HXFUSS.mem_labels ⟨I, M, W, cs, χ, hirr⟩ 1 le_rfl).1 hl)
        have h2 : FUSS.rotM χ 1 (x.root, 1) ∈ FUSS.labelsM cs 1 :=
          (HXFUSS.mem_labels ⟨I, M, W, cs, χ, hirr⟩ 1 le_rfl).2 (by
            have h3 := HXFUSS.cod_code ⟨I, M, W, cs, χ, hirr⟩ 1 h1
            exact h3 ▸ h1)
        have h4 := HXFUSS.rot_one χ 1 x.root
        rw [Function.iterate_one, Function.iterate_one] at h4
        rw [h4] at h2
        exact F44.Bridge.sphi_sphi cs χ ((HXFUSS.label_one cs _).1 h2).1
      rw [this]
      exact hi
  intro x hx
  let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
  have hroot : x.root ∈ aPos cs := ((F44.Vert.mem_verts_cpf cs χ x).mp hx).1
  have hl : (x.root, 1) ∈ FUSS.labelsM cs 1 := (HXFUSS.label_one cs _).2 ⟨hroot, rfl⟩
  obtain ⟨n, i, h⟩ := HXFUSS.reach Q 1 le_rfl ((HXFUSS.mem_labels Q 1 le_rfl).1 hl)
  rw [HXFUSS.rot_one] at h
  exact main n x hx i (congrArg Prod.fst h)

end Lifted

end QGLink

end ModDelI

section ModDelJ

/-! # K. The deletion theorem for three vertices at `m = 1` -/

namespace QGFlats

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

def UNIT_DEL3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (D : Finset (FussVtx B)), D.card ≤ 3 →
      IsCM (del (cpfM cs χ 1) D) ∧ dim (del (cpfM cs χ 1) D) + 1 = (Fintype.card B : ℤ)

end QGFlats

namespace QGLink

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open FUSS QGFlats

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The vertex of the Fuss complex at `m = 1`. -/
def up : CPFVtx I ↪ FussVtx I := ⟨fun v => ⟨v.root, 1, v.pt⟩, fun a b h => by
  cases a; cases b
  simp only [FussVtx.mk.injEq, true_and] at h
  simp [h.1, h.2]⟩

theorem up_image [DecidableEq I] : cpfM cs χ 1 = (cpf cs χ).image (Finset.map up) := by
  rw [HXFUSS.cpf_one cs χ]
  refine Finset.image_congr fun s _ => ?_
  rw [Finset.map_eq_image]
  rfl

theorem mem_up [DecidableEq I] {s : Finset (CPFVtx I)} : s.map up ∈ cpfM cs χ 1 ↔ s ∈ cpf cs χ := by
  rw [up_image, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, he⟩
    rwa [← Finset.map_injective up he]
  · exact fun h => ⟨s, h, rfl⟩

/-- The deletion in the two models. -/
theorem del_iso [DecidableEq I] (E : Finset (CPFVtx I)) :
    IsCM (del (cpfM cs χ 1) (E.map up)) ↔ IsCM ((cpf cs χ).filter fun s => Disjoint s E) := by
  classical
  have hc : IsComplex ((cpf cs χ).filter fun s => Disjoint s E) := by
    obtain ⟨h1, h2⟩ := CpfApi.cpf_isComplex cs χ
    refine ⟨Finset.mem_filter.2 ⟨h1, Finset.disjoint_empty_left _⟩, fun s hs t ht => ?_⟩
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨h2 s a t ht, b.mono_left ht⟩
  have he : ((cpf cs χ).filter fun s => Disjoint s E).image (Finset.map up) = del (cpfM cs χ 1) (E.map up) := by
    ext s
    unfold del
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, b⟩ := Finset.mem_filter.1 ht
      exact ⟨mem_up.2 a, (Finset.disjoint_map up).2 b⟩
    · rintro ⟨h1, h2⟩
      rw [up_image, Finset.mem_image] at h1
      obtain ⟨t, ht, rfl⟩ := h1
      exact ⟨t, Finset.mem_filter.2 ⟨ht, (Finset.disjoint_map up).1 h2⟩, rfl⟩
  have h := F11.Iso.siFacts.image _ _ up _ hc
  rw [← he]
  exact (F11.Iso.siFacts.isCM _ _ _ _ h).symm

/-- A shellable complex with facets of `n` vertices is Cohen-Macaulay in the form by relative groups. -/
theorem cmn_of_shellable {V : Type} [LinearOrder V] {K : Finset (Finset V)} {U : Finset V} {n : ℕ} (hU : ∀ s ∈ K, s ⊆ U) (h1 : SHL.Shellable K) (h2 : IsCM K)
    (h3 : dim K + 1 = n) : CMn K U n := by
  obtain ⟨N, Fc, _, hcov, hcard, _⟩ := h1
  have hp : ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ t.card = n := by
    intro s hs
    obtain ⟨i, hi, hsi⟩ := (hcov s).1 hs
    exact ⟨Fc i, (hcov _).2 ⟨i, hi, le_rfl⟩, hsi, by have := hcard i hi; omega⟩
  refine CMn.of_isCM hU h2 (fun s hs => ?_) hp
  obtain ⟨t, _, hst, htn⟩ := hp s hs
  exact (Finset.card_le_card hst).trans htn.le

theorem flat_top (A : Set (I →₀ ℝ)) (hA : A = ∅) : flatOf M A = ⊤ := by
  subst hA
  unfold flatOf
  simp

theorem placed_top (m : ℕ) : placedIn cs χ m (flatOf M ∅) = cpfM cs χ m := by
  classical
  unfold placedIn
  rw [flat_top _ rfl]
  exact Finset.filter_true_of_mem fun s _ v _ => Submodule.mem_top

/-- The deletion of at most two vertices, in the model of the link cycles. -/
theorem small_del [DecidableEq I] (hirr : IsIrreducible M) (E : Finset (CPFVtx I)) (hE : E.card ≤ 2) :
    CMn ((cpf cs χ).filter fun s => Disjoint s E) (verts (cpf cs χ)) (Fintype.card I) := by
  classical
  obtain ⟨h1, h2, h3⟩ := QGFlats.full ⟨I, M, W, cs, χ, hirr⟩ 1 le_rfl (A := ∅) (Set.empty_subset _) (E.map up) (by rw [Finset.card_map]; omega)
  change SHL.Shellable (del (placedIn cs χ 1 (flatOf M ∅)) (E.map up)) at h1
  change IsCM (del (placedIn cs χ 1 (flatOf M ∅)) (E.map up)) at h2
  change dim (del (placedIn cs χ 1 (flatOf M ∅)) (E.map up)) + 1 = (Module.finrank ℝ (flatOf M (∅ : Set (I →₀ ℝ))) : ℤ) at h3
  rw [placed_top] at h1 h2 h3
  rw [flat_top _ rfl, finrank_top, Module.finrank_finsupp_self] at h3
  -- purity, moved back
  obtain ⟨N, Fc, _, hcov, hcard, _⟩ := h1
  have hU : ∀ s ∈ (cpf cs χ).filter (fun s => Disjoint s E), s ⊆ verts (cpf cs χ) := fun s hs => sub_verts (Finset.mem_filter.1 hs).1
  have hp : ∀ s ∈ (cpf cs χ).filter (fun s => Disjoint s E), ∃ t ∈ (cpf cs χ).filter (fun s => Disjoint s E), s ⊆ t ∧ t.card = Fintype.card I := by
    intro s hs
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
    have hs' : s.map up ∈ del (cpfM cs χ 1) (E.map up) := Finset.mem_filter.2 ⟨mem_up.2 a, (Finset.disjoint_map up).2 b⟩
    obtain ⟨i, hi, hsi⟩ := (hcov _).1 hs'
    have hF := (hcov _).2 ⟨i, hi, le_rfl⟩
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hF
    rw [up_image, Finset.mem_image] at c1
    obtain ⟨t, ht, he⟩ := c1
    have hc := hcard i hi
    rw [← he] at hsi c2 hc
    rw [Finset.card_map] at hc
    exact ⟨t, Finset.mem_filter.2 ⟨ht, (Finset.disjoint_map up).1 c2⟩, Finset.map_subset_map.1 hsi, by omega⟩
  refine CMn.of_isCM hU ((del_iso E).1 h2) (fun s hs => ?_) hp
  obtain ⟨t, _, hst, htn⟩ := hp s hs
  exact (Finset.card_le_card hst).trans htn.le

/-- the deleted vertices have pairwise compatible labels, and no two of them are joined by an edge. -/
theorem hard_case [DecidableEq I] (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) (E : Finset (CPFVtx I)) (hEv : ∀ x ∈ E, x ∈ verts (cpf cs χ))
    (hE : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (∃ C ∈ clusters χ, x.root ∈ C ∧ y.root ∈ C) ∧ ∀ s ∈ cpf cs χ, x ∈ s → y ∉ s) :
    CMn ((cpf cs χ).filter fun s => Disjoint s E) (verts (cpf cs χ)) (Fintype.card I) := by
  classical
  have h0 := small_del (cs := cs) (χ := χ) hirr ∅ (by simp)
  have h0' : (cpf cs χ).filter (fun s => Disjoint s ∅) = cpf cs χ := Finset.filter_true_of_mem fun s _ => Finset.disjoint_empty_right s
  rw [h0'] at h0
  refine delete_independent h0 (fun s hs => sub_verts hs) E (fun x hx y hy hxy => (hE x hx y hy hxy).2) fun x hx τ hτ hxτ => ?_
  refine fills_of_vertex h0.1 h0.2.1 (fun y _ => ?_) (good_all hirr hn x (hEv x hx) _ ?_) hτ hxτ
  · have := small_del (cs := cs) (χ := χ) hirr {y} (by simp)
    simpa only [Finset.disjoint_singleton_right] using this
  · rintro y ⟨hy, hyx⟩
    exact ⟨hEv y hy, hE x hx y hy (Ne.symm hyx)⟩

/-- Three deletions. -/
theorem three [DecidableEq I] (hirr : IsIrreducible M) (D : Finset (FussVtx I)) (hD : D.card ≤ 3) :
    IsCM (del (cpfM cs χ 1) D) ∧ dim (del (cpfM cs χ 1) D) + 1 = (Fintype.card I : ℤ) := by
  classical
  let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
  -- only the vertices of the complex matter
  let E : Finset (CPFVtx I) := (verts (cpf cs χ)).filter fun v => up v ∈ D
  have hEv : ∀ x ∈ E, x ∈ verts (cpf cs χ) := fun x hx => (Finset.mem_filter.1 hx).1
  have hED : del (cpfM cs χ 1) D = del (cpfM cs χ 1) (E.map up) := by
    unfold del
    refine Finset.filter_congr fun s hs => ?_
    rw [up_image, Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Finset.disjoint_left, Finset.disjoint_left]
    refine forall_congr' fun v => forall_congr' fun hv => not_congr ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    refine ⟨fun h => Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨sub_verts ht hw, h⟩), fun h => ?_⟩
    obtain ⟨w', hw', he⟩ := Finset.mem_map.1 h
    rw [← he]
    exact (Finset.mem_filter.1 hw').2
  have hEc : E.card ≤ 3 := by
    have : (E.map up).card ≤ D.card := Finset.card_le_card fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      exact (Finset.mem_filter.1 hw).2
    rw [Finset.card_map] at this
    omega
  rw [hED]
  have hUU : ∀ s ∈ (cpf cs χ).filter (fun s => Disjoint s E), s ⊆ verts (cpf cs χ) := fun s hs => sub_verts (Finset.mem_filter.1 hs).1
  -- from the relative form to the statement
  have fin : CMn ((cpf cs χ).filter fun s => Disjoint s E) (verts (cpf cs χ)) (Fintype.card I) →
      IsCM (del (cpfM cs χ 1) (E.map up)) ∧ dim (del (cpfM cs χ 1) (E.map up)) + 1 = (Fintype.card I : ℤ) := by
    intro h
    refine ⟨(del_iso E).2 (h.isCM hUU).1, ?_⟩
    have h1 := (h.isCM hUU).2
    have h2 : (del (cpfM cs χ 1) (E.map up)).sup Finset.card = ((cpf cs χ).filter fun s => Disjoint s E).sup Finset.card := by
      apply le_antisymm
      · refine Finset.sup_le fun s hs => ?_
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        rw [up_image, Finset.mem_image] at a
        obtain ⟨t, ht, rfl⟩ := a
        rw [Finset.card_map]
        exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨ht, (Finset.disjoint_map up).1 b⟩)
      · refine Finset.sup_le fun s hs => ?_
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        have := Finset.le_sup (f := Finset.card) (show s.map up ∈ del (cpfM cs χ 1) (E.map up) from Finset.mem_filter.2 ⟨mem_up.2 a, (Finset.disjoint_map up).2 b⟩)
        rwa [Finset.card_map] at this
    unfold dim at h1 ⊢
    rw [h2]
    exact h1
  rcases Nat.lt_or_ge E.card 3 with hlt | hge
  · exact fin (small_del hirr E (by omega))
  obtain ⟨v1, v2, v3, h12, h13, h23, hE3⟩ := Finset.card_eq_three.1 (le_antisymm hEc hge)
  -- a window without the label of a given vertex
  have hlab (v : CPFVtx I) (hv : v ∈ E) : ((up v).root, (up v).colour) ∈ labelsM cs 1 :=
    (HXFUSS.label_one cs _).2 ⟨((F44.Vert.mem_verts_cpf cs χ v).mp (hEv v hv)).1, rfl⟩
  have hskip (v : CPFVtx I) (hv : v ∈ E) : ∃ k, ∀ a, a = ((up v).root, (up v).colour) → HXFUSS.hh Q ≤ HXFUSS.pos Q (fr k) (ph Q 1 k a) := by
    have hle : HXFUSS.pos Q true (HXFUSS.code Q 1 ((up v).root, (up v).colour)) ≤ 1 * HXFUSS.hh Q + 1 := HXFUSS.pos_le Q 1 (lab_k Q 1 le_rfl 0 (hlab v hv)).1
    refine ⟨HXFUSS.pos Q true (HXFUSS.code Q 1 ((up v).root, (up v).colour)) + 1, fun a ha => ?_⟩
    rw [ha, pos_k Q 1 le_rfl (hlab v hv) _ (by omega), ite_eq_right (by omega)]
    omega
  have hset (K : Finset (Finset (FussVtx I))) : ∀ s, s ∈ del (cpfM cs χ 1) (E.map up) ↔ s ∈ placedIn cs χ 1 (flatOf M ∅) ∧ ∀ v ∈ s, v ∉ (↑(E.map up) : Set (FussVtx I)) := by
    intro s
    rw [placed_top]
    unfold del
    rw [Finset.mem_filter, Finset.disjoint_left]
    rfl
  have hrank : (Module.finrank ℝ (flatOf M (∅ : Set (I →₀ ℝ))) : ℤ) = Fintype.card I := by rw [flat_top _ rfl, finrank_top, Module.finrank_finsupp_self]
  by_cases hpair : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (∃ C ∈ clusters χ, x.root ∈ C ∧ y.root ∈ C) ∧ (∀ s ∈ cpf cs χ, x ∈ s → y ∉ s) ∧ x.root ≠ y.root
  · -- the hard case
    refine fin (hard_case hirr ?_ E hEv fun x hx y hy hxy => ⟨(hpair x hx y hy hxy).1, (hpair x hx y hy hxy).2.1⟩)
    have m1 : v1 ∈ E := by rw [hE3]; simp
    have m2 : v2 ∈ E := by rw [hE3]; simp
    obtain ⟨⟨C, hC, a1, a2⟩, _, hne⟩ := hpair v1 m1 v2 m2 h12
    have h1 := Finset.one_lt_card.2 ⟨_, a1, _, a2, hne⟩
    rw [(cluster_iff_full_face.mp hC).2] at h1
    exact h1
  · -- one pair is harmless: use the window without the third vertex
    push Not at hpair
    obtain ⟨x, hx, y, hy, hxy, hbad⟩ := hpair
    obtain ⟨w, hw, hw3⟩ : ∃ w ∈ E, ∀ v ∈ E, v = x ∨ v = y ∨ v = w := by
      rw [hE3] at hx hy ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨v3, by simp, by tauto⟩
      · exact ⟨v2, by simp, by tauto⟩
      · exact ⟨v3, by simp, by tauto⟩
      · exact (hxy rfl).elim
      · exact ⟨v1, by simp, by tauto⟩
      · exact ⟨v2, by simp, by tauto⟩
      · exact ⟨v1, by simp, by tauto⟩
      · exact (hxy rfl).elim
    by_cases hroot : x.root = y.root
    · -- equal labels: a window without them sees one deletion at most
      obtain ⟨k, hk⟩ := hskip x hx
      obtain ⟨_, r2, r3⟩ := QGFlats.window Q 1 le_rfl (A := ∅) (Set.empty_subset _) k (↑(E.map up)) (up w) (fun v hv _ hp => by
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
        rcases hw3 v' hv' with rfl | rfl | rfl
        · exact absurd hp (not_lt.2 (hk _ rfl))
        · exact absurd hp (not_lt.2 (hk _ (Prod.ext hroot.symm rfl)))
        · rfl) _ (hset ∅)
      exact ⟨r2, r3.trans hrank⟩
    · obtain ⟨k, hk⟩ := hskip w hw
      obtain ⟨_, r2, r3⟩ := QGFlats.window2 Q 1 le_rfl (A := ∅) (Set.empty_subset _) k (↑(E.map up)) (up x) (up y) (fun v hv _ hp => by
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
        rcases hw3 v' hv' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hp (not_lt.2 (hk _ rfl))) (fun h => hroot (congrArg Prod.fst h)) (by
        by_cases hC : ∃ C ∈ clusters χ, x.root ∈ C ∧ y.root ∈ C
        · right
          -- the two vertices lie in one face
          have hs : ∃ s ∈ cpf cs χ, x ∈ s ∧ y ∈ s := by
            by_contra! hno
            exact hroot (hbad hC hno)
          obtain ⟨s, hs, hxs, hys⟩ := hs
          obtain ⟨f, _, z, he⟩ := (sheet_k Q 1 le_rfl k (s.map up)).1 (mem_up.2 hs)
          have e1 := ((HXFUSS.mem_sheet Q).1 (he ▸ Finset.mem_map_of_mem up hxs)).2
          have e2 := ((HXFUSS.mem_sheet Q).1 (he ▸ Finset.mem_map_of_mem up hys)).2
          rw [e1, e2]
          exact HXFUSS.bf_grp Q z _ _
        · left
          intro C hC' h1 h2
          have hg : C ∈ gammaM χ 1 := hC'
          rw [HXFUSS.gamma_one χ, Finset.mem_image] at hg
          obtain ⟨f, hf, rfl⟩ := hg
          obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 h1
          obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h2
          obtain ⟨C1, hC1, hsub⟩ := extend_face hf
          have e1 : a = x.root := congrArg Prod.fst hae
          have e2 : b = y.root := congrArg Prod.fst hbe
          exact hC ⟨C1, hC1, e1 ▸ hsub ha, e2 ▸ hsub hb⟩) _ (hset ∅)
      exact ⟨r2, r3.trans hrank⟩

end Lifted

end QGLink

theorem QGFlats.unitProof_DEL3 : QGFlats.UNIT_DEL3 := by
  intro B W _ _ M _ _ cs hM χ D hD
  exact QGLink.three hM D hD

end ModDelJ

section ModFanA

/-! # L. The two families of partner vectors: linear facts and one-signed coordinates -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The rotation `γ` of the weights, as a linear map. -/
noncomputable abbrev T (χ : Bicolouring cs) : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) := σ (χ.prod false * χ.prod true)

theorem G_T (x y : I →₀ ℝ) : G (T χ x) (T χ y) = G x y := F16.Glue.geometricForm_geometricRepresentation cs _ x y

theorem G_symm (x y : I →₀ ℝ) : G x y = G y x := F16.Glue.geometricForm_comm x y

theorem G_pos (cs : CoxeterSystem M W) {x : I →₀ ℝ} (hx : x ≠ 0) : 0 < G x x := F16.Glue.geometricForm_pos cs x hx

theorem eq_of_norm (cs : CoxeterSystem M W) {x y : I →₀ ℝ} (h1 : G x x = G y y) (h2 : G x y = G y y) : x = y := by
  by_contra hne
  have := G_pos cs (sub_ne_zero.2 hne)
  simp only [map_sub, LinearMap.sub_apply] at this
  rw [h1, h2, G_symm y x, h2] at this
  linarith

theorem delta_eq (x : I →₀ ℝ) : lpt χ x - T χ (lpt χ x) = σ (χ.prod false) x := by
  have h := congrArg (σ (χ.prod false)) (F44.Bridge.xv_sub cs χ x)
  rw [map_sub] at h
  rw [← h]
  simp only [lpt, T, ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc]

/-- `1 - γ` is injective. -/
theorem delta_inj {x : I →₀ ℝ} (h : x - T χ x = 0) : x = 0 := by
  have h1 : σ (χ.prod false) x - σ (χ.prod true * χ.prod false) (σ (χ.prod false) x) = 0 := by
    have h2 := congrArg (σ (χ.prod false)) h
    rw [map_sub, map_zero] at h2
    rw [← h2]
    simp only [T, ← F16.Glue.geometricRepresentation_mul_apply]
    rw [← mul_assoc, F44.Bridge.prod_mul_self, one_mul, mul_assoc, F44.Bridge.prod_mul_self, mul_one]
  have h3 : σ (χ.prod false) x = 0 := by
    refine (F16.one_sub_cox_bijective cs χ).1.1 ?_
    rw [map_zero]
    exact h1
  have h4 := congrArg (σ (χ.prod false)) h3
  rwa [map_zero, ← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply] at h4

/-- `(x - γ x, x)` is half of a square. -/
theorem delta_half (x : I →₀ ℝ) : 2 * G (x - T χ x) x = G (x - T χ x) (x - T χ x) := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [G_T, G_symm x (T χ x)]
  ring

theorem delta_pos {x : I →₀ ℝ} (hx : x ≠ 0) : 0 < G (x - T χ x) x := by
  have h1 := G_pos cs (x := x - T χ x) fun h => hx (delta_inj h)
  have h2 := delta_half (cs := cs) (χ := χ) x
  linarith

theorem lpt_ne (hirr : IsIrreducible M) {x : I →₀ ℝ} (hx : x ∈ aPos cs) : lpt χ x ≠ 0 := by
  intro h
  have h1 := delta_eq (cs := cs) (χ := χ) x
  rw [h, map_zero, sub_zero] at h1
  have h2 := congrArg (σ (χ.prod false)) h1
  rw [map_zero, ← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply] at h2
  exact F16.Glue.root_ne_zero cs (F44.Vert.mem_roots_of_mem_aPos cs hx) h2.symm

theorem compat_of_mem {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {x y : I →₀ ℝ} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : Compat χ x y :=
  ((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2 x hx y hy hne

/-- Ordered orthogonality. -/
theorem delta_orth (hirr : IsIrreducible M) {x y : I →₀ ℝ} (hx : x ∈ aPos cs) (hy : y ∈ aPos cs) (hcol : col χ x ≤ col χ y) (h : Compat χ x y) :
    G (lpt χ x - T χ (lpt χ x)) (lpt χ y) = 0 := by
  rw [delta_eq]
  exact zero_pairing_for_compat hirr hx hy hcol h

/-- An incompatible later label has a non-zero pairing. -/
theorem delta_ne (hirr : IsIrreducible M) {x y : I →₀ ℝ} (hx : x ∈ aPos cs) (hy : y ∈ aPos cs) (hcol : col χ x ≤ col χ y) (h : ¬ Compat χ x y) :
    G (lpt χ x - T χ (lpt χ x)) (lpt χ y) ≠ 0 := by
  rw [delta_eq]
  obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hy
  obtain ⟨_, hal⟩ := column_data (χ := χ) hirr hx
  intro h0
  apply h
  rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm x] at h0
  exact (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ) (F49.compat_c1 cs χ) hcol hq hal hbl).mpr h0

theorem rot_eq (hirr : IsIrreducible M) {z : I →₀ ℝ} (hz : z ∈ aPos cs) (ht : col χ z < χ.order) : lpt χ (Rphi χ z) = T χ (lpt χ z) := by
  obtain ⟨_, hl⟩ := column_data (χ := χ) hirr hz
  simp only [lpt, T, F48.Levels.Rphi_eq_of_mem_lev cs χ (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox cs χ,
    ← Glue.geometricRepresentation_mul_apply, mul_assoc]

theorem beta_eq (hirr : IsIrreducible M) {x y : I →₀ ℝ} (hx : x ∈ aPos cs) (hy : y ∈ aPos cs) :
    beta χ x y = if col χ x + 2 ≤ col χ y then G (T χ (lpt χ x)) (lpt χ y) else G (lpt χ x) (lpt χ y) := by
  unfold beta
  split
  · rename_i h
    have := (column_data (χ := χ) hirr hy).1
    rw [rot_eq hirr hx (by omega)]
  · rfl

/-- The basis expansion in a cluster. -/
theorem expand (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (v : I →₀ ℝ) : ∃ c : (I →₀ ℝ) → ℝ, v = ∑ b ∈ C, c b • lpt χ b := by
  obtain ⟨coord, h, _⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) C (HXP6S3Aux.card_of_mem_clusters hC) (HXP1L34Aux.face_independent χ (cluster_iff_full_face.mp hC).1)
  exact ⟨coord v, by simpa only [lpt_eq_fan_point] using h v⟩

theorem expand_uniq (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {c c' : (I →₀ ℝ) → ℝ}
    (h : ∑ b ∈ C, c b • lpt χ b = ∑ b ∈ C, c' b • lpt χ b) : ∀ b ∈ C, c b = c' b := by
  obtain ⟨coord, _, h2⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) C (HXP6S3Aux.card_of_mem_clusters hC) (HXP1L34Aux.face_independent χ (cluster_iff_full_face.mp hC).1)
  intro b hb
  have h3 := h2 c (∑ b ∈ C, c b • lpt χ b) (by simp only [lpt_eq_fan_point]) b hb
  have h4 := h2 c' (∑ b ∈ C, c b • lpt χ b) (by rw [h]; simp only [lpt_eq_fan_point]) b hb
  rw [← h3, h4]

theorem exists_isG (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a : I →₀ ℝ} (ha : a ∈ aPos cs) :
    ∃ g, IsG χ C a g ∧ G g g = G (lpt χ a) (lpt χ a) := by
  obtain ⟨E, hE, hsub⟩ := extend_face (χ := χ) (S := {a}) ((F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ha, by
    intro x hx y hy hne
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hne
    exact (hne rfl).elim⟩)
  obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
  exact ⟨σ ρ (lpt χ a), fun b hb => hρ b hb a (hsub (Finset.mem_singleton_self a)), F16.Glue.geometricForm_geometricRepresentation cs _ _ _⟩

theorem isG_uniq (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g g' : I →₀ ℝ} (h : IsG χ C a g) (h' : IsG χ C a g') : g = g' :=
  letI := Classical.decEq I
  HXP6JUAux.eq_of_cluster_pairings hirr hC fun b hb => (h b hb).trans (h' b hb).symm

/-- `g_a - γ l_a` is the combination of the `l_c - γ l_c` over the labels `c` of the cluster in the columns up to `col a + 1`. -/
theorem split_g (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : I →₀ ℝ} (ha : a ∈ aPos cs) (hg : IsG χ C a g)
    {x : (I →₀ ℝ) → ℝ} (hx : g = ∑ c ∈ C, x c • lpt χ c) :
    g - T χ (lpt χ a) = ∑ c ∈ C.filter (fun c => col χ c ≤ col χ a + 1), x c • (lpt χ c - T χ (lpt χ c)) := by
  set A := ∑ c ∈ C.filter (fun c => col χ c ≤ col χ a + 1), x c • lpt χ c with hA
  set U := ∑ c ∈ C.filter (fun c => ¬ col χ c ≤ col χ a + 1), x c • lpt χ c with hU
  have hgu : g = A + U := hx.trans (Finset.sum_filter_add_sum_filter_not C _ _).symm
  have hCa : ∀ c ∈ C, c ∈ aPos cs := fun c hc => cluster_labels hC hc
  have horth : G (A - T χ A) U = 0 := by
    have : A - T χ A = ∑ c ∈ C.filter (fun c => col χ c ≤ col χ a + 1), x c • (lpt χ c - T χ (lpt χ c)) := by
      rw [hA, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_sub]
    rw [hU, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [this, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [delta_orth hirr (hCa c c1) (hCa d d1) (by omega) (compat_of_mem hC c1 d1 fun h => d2 (h ▸ c2))]
    ring
  have hTU : G (T χ A) U = G A U := by
    rw [map_sub, LinearMap.sub_apply] at horth
    linarith
  obtain ⟨g', hg', hgn⟩ := exists_isG hirr hC ha
  rw [← isG_uniq hirr hC hg hg'] at hgn
  have hpa : G (lpt χ a) A = G g A := by
    rw [hA, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    rw [map_smul, map_smul, G_symm g, hg c c1, beta_eq hirr ha (hCa c c1), ite_eq_right (by omega)]
  have hpu : G (T χ (lpt χ a)) U = G g U := by
    rw [hU, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    rw [map_smul, map_smul, G_symm g, hg c c1, beta_eq hirr ha (hCa c c1), ite_eq_left (by omega)]
  have hmain : T χ A + U = T χ (lpt χ a) := by
    refine eq_of_norm cs ?_ ?_
    · rw [G_T, ← hgn]
      conv_rhs => rw [hgu]
      simp only [map_add, LinearMap.add_apply]
      rw [G_T, G_symm U (T χ A), hTU, G_symm U A]
    · rw [G_T, ← hgn, G_symm]
      rw [map_add, G_T, hpa, hpu, ← map_add, ← hgu]
  rw [← hmain, hgu]
  have : A + U - (T χ A + U) = A - T χ A := by abel
  rw [this, hA, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_sub]

/-- The data of a flip `C → C'` that goes out of `i`: the new label `j` lies at least two columns later, and `l_i + λ l_j` is a combination of the common labels with columns
between those of `i` and `j`. -/
theorem flip_data (hirr : IsIrreducible M) {C C' : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) {r i j : I →₀ ℝ} (hw : IsWall χ C C' r)
    (hi : C \ C' = {i}) (hj : C' \ C = {j}) (hri : 0 < G r (lpt χ i)) :
    G r (lpt χ j) < 0 ∧ ¬ Compat χ i j ∧ col χ i + 2 ≤ col χ j ∧ IsG χ C' i (lpt χ i - (2 * G r (lpt χ i)) • r) ∧
      ∃ (lam : ℝ) (c : (I →₀ ℝ) → ℝ), 0 < lam ∧ lpt χ i + lam • lpt χ j = ∑ d ∈ C ∩ C', c d • lpt χ d ∧
        ∀ d ∈ C ∩ C', c d ≠ 0 → col χ i ≤ col χ d ∧ col χ d ≤ col χ j := by
  classical
  obtain ⟨hiC, hiC'⟩ := Finset.mem_sdiff.1 (hi.symm ▸ Finset.mem_singleton_self i : i ∈ C \ C')
  obtain ⟨hjC', hjC⟩ := Finset.mem_sdiff.1 (hj.symm ▸ Finset.mem_singleton_self j : j ∈ C' \ C)
  have hia := cluster_labels hC hiC
  have hja := cluster_labels hC' hjC'
  obtain ⟨b, hb, hinc⟩ := exchange_labels hC hC' hw hi
  have hbj : b = j := by
    rw [hj] at hb
    exact (Finset.singleton_injective hb).symm
  subst hbj
  -- the new label is on the other side
  obtain ⟨p, s, hs⟩ := support_at_clusters hirr χ
  have hrj : G r (lpt χ b) < 0 := by
    obtain ⟨t, h1, h2⟩ := supports_diff hirr hs hC hC' hw hi
    obtain ⟨t', h1', h2'⟩ := supports_diff hirr hs hC' hC (wall_symm hC hC' hw) hj
    have h3 : (t + t') • r = 0 := by
      rw [add_smul, ← h1, ← h1']; abel
    have h4 : t' = -t := by
      have := (smul_eq_zero.1 h3).resolve_right (F16.Glue.root_ne_zero cs hw.2.2.1.1)
      linarith
    have ht : 0 < t := by
      by_contra! hn
      have := mul_nonneg (neg_nonneg.2 hn) hri.le
      linarith
    rw [h4] at h2'
    by_contra! hn
    have := mul_nonneg ht.le hn
    linarith
  have hgi := crossing_changes_outgoing hirr hC hC' hw hi (fun x hx => by rw [hj] at hx; rw [Finset.mem_singleton.1 hx]; exact hrj)
  have hcol : col χ i + 2 ≤ col χ b := by
    by_contra! hn
    have h1 := hgi b hjC'
    rw [beta_eq hirr hia hja, ite_eq_right (by omega), map_sub, map_smul, smul_eq_mul, G_symm (lpt χ b) (lpt χ i), G_symm (lpt χ b) r] at h1
    have := mul_pos_of_neg_of_neg (neg_lt_zero.2 hri) hrj
    nlinarith
  refine ⟨hrj, hinc, hcol, hgi, ?_⟩
  -- the relation
  obtain ⟨e, he⟩ := expand hirr hC (lpt χ b)
  have hCi : C = insert i (C ∩ C') := by
    ext x
    rw [Finset.mem_insert, Finset.mem_inter]
    constructor
    · intro hx
      by_cases h : x ∈ C'
      · exact Or.inr ⟨hx, h⟩
      · left
        have : x ∈ C \ C' := Finset.mem_sdiff.2 ⟨hx, h⟩
        rw [hi] at this
        exact Finset.mem_singleton.1 this
    · rintro (rfl | h)
      · exact hiC
      · exact h.1
  have hni : i ∉ C ∩ C' := fun h => hiC' (Finset.mem_inter.1 h).2
  have he' : lpt χ b = e i • lpt χ i + ∑ d ∈ C ∩ C', e d • lpt χ d := by
    have h1 : ∑ d ∈ C, e d • lpt χ d = e i • lpt χ i + ∑ d ∈ C ∩ C', e d • lpt χ d := by
      conv_lhs => rw [hCi]
      rw [Finset.sum_insert hni]
    rw [he, h1]
  have hei : e i < 0 := by
    have h1 := congrArg (G r) he'
    rw [map_add, map_smul, map_sum, smul_eq_mul, Finset.sum_eq_zero, add_zero] at h1
    · rw [h1] at hrj
      by_contra! hn
      exact absurd hrj (not_lt.2 (mul_nonneg hn hri.le))
    · intro d hd
      rw [map_smul, G_symm, hw.2.2.2 d hd, smul_zero]
  let lam : ℝ := -(e i)⁻¹
  have hlam : 0 < lam := neg_pos.2 (inv_lt_zero.2 hei)
  let c : (I →₀ ℝ) → ℝ := fun d => lam * e d
  have hrel : lpt χ i + lam • lpt χ b = ∑ d ∈ C ∩ C', c d • lpt χ d := by
    rw [he', smul_add, smul_smul, Finset.smul_sum]
    have : lam * e i = -1 := by
      dsimp only [lam]
      rw [neg_mul, inv_mul_cancel₀ hei.ne]
    rw [this, neg_one_smul, ← add_assoc, add_neg_cancel, zero_add]
    exact Finset.sum_congr rfl fun d _ => smul_smul _ _ _
  have hdC : ∀ d ∈ C ∩ C', d ∈ aPos cs := fun d hd => cluster_labels hC (Finset.mem_inter.1 hd).1
  have hself (d : I →₀ ℝ) (hd : d ∈ C ∩ C') : 0 < G (lpt χ d - T χ (lpt χ d)) (lpt χ d) := delta_pos (lpt_ne hirr (hdC d hd))
  refine ⟨lam, c, hlam, hrel, ?_⟩
  have low : ∀ d ∈ C ∩ C', c d ≠ 0 → col χ i ≤ col χ d := by
    by_contra! hex
    obtain ⟨d0, ⟨h1, h2, h3⟩, hmin⟩ := Set.exists_min_image {d | d ∈ C ∩ C' ∧ c d ≠ 0 ∧ col χ d < col χ i} (fun d => col χ d)
      ((Finset.finite_toSet (C ∩ C')).subset fun d hd => hd.1) (by obtain ⟨d, a, b, c⟩ := hex; exact ⟨d, a, b, c⟩)
    obtain ⟨m1, m2⟩ := Finset.mem_inter.1 h1
    have h4 := congrArg (G (lpt χ d0 - T χ (lpt χ d0))) hrel
    rw [map_add, map_smul, delta_orth hirr (hdC d0 h1) hia h3.le (compat_of_mem hC m1 hiC fun h => hni (h ▸ h1)),
      delta_orth hirr (hdC d0 h1) hja (by omega) (compat_of_mem hC' m2 hjC' fun h => hjC (h ▸ m1)), smul_zero, add_zero, map_sum,
      Finset.sum_eq_single_of_mem d0 h1] at h4
    · rw [map_smul, smul_eq_mul] at h4
      exact h2 ((mul_eq_zero.1 h4.symm).resolve_right (hself d0 h1).ne')
    · intro d hd hne
      rw [map_smul, smul_eq_mul]
      by_cases hcd : c d = 0
      · rw [hcd, zero_mul]
      · rw [delta_orth hirr (hdC d0 h1) (hdC d hd) ?_ (compat_of_mem hC m1 (Finset.mem_inter.1 hd).1 hne.symm), mul_zero]
        by_contra! hlt
        exact absurd (hmin d ⟨hd, hcd, by omega⟩) (not_le.2 hlt)
  have high : ∀ d ∈ C ∩ C', c d ≠ 0 → col χ d ≤ col χ b := by
    by_contra! hex
    obtain ⟨d0, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image {d | d ∈ C ∩ C' ∧ c d ≠ 0 ∧ col χ b < col χ d} (fun d => col χ d)
      ((Finset.finite_toSet (C ∩ C')).subset fun d hd => hd.1) (by obtain ⟨d, a, b, c⟩ := hex; exact ⟨d, a, b, c⟩)
    obtain ⟨m1, m2⟩ := Finset.mem_inter.1 h1
    have h4 := congrArg (fun v => G (v - T χ v) (lpt χ d0)) hrel
    have hlin (S : Finset (I →₀ ℝ)) (f : (I →₀ ℝ) → ℝ) : G ((∑ d ∈ S, f d • lpt χ d) - T χ (∑ d ∈ S, f d • lpt χ d)) (lpt χ d0) =
        ∑ d ∈ S, f d * G (lpt χ d - T χ (lpt χ d)) (lpt χ d0) := by
      rw [map_sum, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun d _ => by rw [map_smul, ← smul_sub, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hl : G ((lpt χ i + lam • lpt χ b) - T χ (lpt χ i + lam • lpt χ b)) (lpt χ d0) = 0 := by
      have : (lpt χ i + lam • lpt χ b) - T χ (lpt χ i + lam • lpt χ b) = (lpt χ i - T χ (lpt χ i)) + lam • (lpt χ b - T χ (lpt χ b)) := by
        rw [map_add, map_smul, smul_sub]; abel
      rw [this, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, delta_orth hirr hia (hdC d0 h1) (by omega) (compat_of_mem hC hiC m1 fun h => hni (h ▸ h1)),
        delta_orth hirr hja (hdC d0 h1) h3.le (compat_of_mem hC' hjC' m2 fun h => hjC (h ▸ m1)), smul_zero, add_zero]
    rw [hl, hlin, Finset.sum_eq_single_of_mem d0 h1] at h4
    · exact h2 ((mul_eq_zero.1 h4.symm).resolve_right (hself d0 h1).ne')
    · intro d hd hne
      by_cases hcd : c d = 0
      · rw [hcd, zero_mul]
      · rw [delta_orth hirr (hdC d hd) (hdC d0 h1) ?_ (compat_of_mem hC (Finset.mem_inter.1 hd).1 m1 hne), mul_zero]
        by_contra! hlt
        exact absurd (hmax d ⟨hd, hcd, by omega⟩) (not_le.2 hlt)
  exact fun d hd hcd => ⟨low d hd hcd, high d hd hcd⟩

end Lifted

end QGFan

end ModFanA

section ModFanB

/-! # M. One-signed coordinates -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem beta_near (hirr : IsIrreducible M) {x y : I →₀ ℝ} (hx : x ∈ aPos cs) (hy : y ∈ aPos cs) (h : col χ y ≤ col χ x + 1) :
    beta χ x y = G (lpt χ x) (lpt χ y) := by rw [beta_eq hirr hx hy, ite_eq_right (by omega)]

/-- For a later label that is compatible with `x`, `β_x` is also the pairing with `γ l_x`. -/
theorem beta_far (hirr : IsIrreducible M) {x y : I →₀ ℝ} (hx : x ∈ aPos cs) (hy : y ∈ aPos cs) (h : col χ x + 1 ≤ col χ y) :
    beta χ x y = G (T χ (lpt χ x)) (lpt χ y) := by
  rw [beta_eq hirr hx hy]
  split
  · rfl
  · have h1 := delta_orth (χ := χ) hirr hx hy (by omega) (compat_of_near (χ := χ) hirr hx hy (by rintro rfl; omega) (by omega) (by omega))
    rw [map_sub, LinearMap.sub_apply] at h1
    linarith

theorem refl_eq {r x y : I →₀ ℝ} (hr : r ∈ positiveRoots cs) (h : y = x - (2 * G r x) • r) : G r y = -G r x := by
  rw [h, map_sub, map_smul, smul_eq_mul, F73.RootApi.form_root_self cs hr.1]
  ring

/-- The facts on one label across a flip `C → C'` that goes out of `i` and brings in `j`. -/
theorem flip_label (hirr : IsIrreducible M) {C C' : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) {r i j : I →₀ ℝ} (hw : IsWall χ C C' r)
    (hi : C \ C' = {i}) (hj : C' \ C = {j}) (hri : 0 < G r (lpt χ i)) {b g g' : I →₀ ℝ} (hb : b ∈ aPos cs) (hg : IsG χ C b g) (hg' : IsG χ C' b g')
    (hd : g' = g ∨ g' = g - (2 * G r g) • r) :
    (col χ b + 2 ≤ col χ i → g' = g) ∧ (col χ j ≤ col χ b + 1 → g' = g) ∧
      (g' = g → col χ i < col χ b + 2 → col χ b + 2 ≤ col χ j → G r g = 0) ∧ (g' = g → col χ i < col χ b + 2 → G r g ≤ 0) ∧
      (g' = g → col χ b + 2 ≤ col χ i → 0 ≤ G r g) ∧ (g' = g - (2 * G r g) • r → 0 ≤ G r g) := by
  classical
  obtain ⟨hrj, hinc, hcol, hgi, lam, c, hlam, hrel, hc⟩ := flip_data hirr hC hC' hw hi hj hri
  obtain ⟨hiC, hiC'⟩ := Finset.mem_sdiff.1 (hi.symm ▸ Finset.mem_singleton_self i : i ∈ C \ C')
  obtain ⟨hjC', hjC⟩ := Finset.mem_sdiff.1 (hj.symm ▸ Finset.mem_singleton_self j : j ∈ C' \ C)
  have hia := cluster_labels hC hiC
  have hja := cluster_labels hC' hjC'
  have hdC : ∀ d ∈ C ∩ C', d ∈ C ∧ d ∈ C' ∧ d ∈ aPos cs := fun d hd => ⟨(Finset.mem_inter.1 hd).1, (Finset.mem_inter.1 hd).2, cluster_labels hC (Finset.mem_inter.1 hd).1⟩
  -- `g` is not changed as soon as its pairing with `l_j` has the right value
  have keep : G (lpt χ j) g = beta χ b j → g' = g := by
    intro h
    refine (isG_uniq hirr hC' (a := b) (fun d hd => ?_) hg').symm
    by_cases hdC1 : d ∈ C
    · exact hg d hdC1
    · have : d ∈ C' \ C := Finset.mem_sdiff.2 ⟨hd, hdC1⟩
      rw [hj, Finset.mem_singleton] at this
      rw [this]
      exact h
  have rel (y : I →₀ ℝ) (h1 : G y (lpt χ i) = 0) (h2 : ∀ d ∈ C ∩ C', c d ≠ 0 → G y (lpt χ d) = 0) : G y (lpt χ j) = 0 := by
    have h3 := congrArg (G y) hrel
    rw [map_add, map_smul, h1, zero_add, map_sum, Finset.sum_eq_zero, smul_eq_mul] at h3
    · exact (mul_eq_zero.1 h3).resolve_left hlam.ne'
    · intro d hd
      by_cases hcd : c d = 0
      · rw [hcd, zero_smul, map_zero]
      · rw [map_smul, h2 d hd hcd, smul_zero]
  refine ⟨fun h => ?_, fun h => ?_, fun he h1 h2 => ?_, fun he h1 => ?_, fun he h1 => ?_, fun he => ?_⟩
  · -- early labels
    apply keep
    have h1 : G (g - T χ (lpt χ b)) (lpt χ j) = 0 := by
      refine rel _ ?_ fun d hd hcd => ?_
      · rw [map_sub, LinearMap.sub_apply, G_symm g, hg i hiC, beta_far hirr hb hia (by omega), sub_self]
      · obtain ⟨d1, d2, d3⟩ := hdC d hd
        rw [map_sub, LinearMap.sub_apply, G_symm g, hg d d1, beta_far hirr hb d3 (by have := (hc d hd hcd).1; omega), sub_self]
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [G_symm, h1, beta_far hirr hb hja (by omega)]
  · -- late labels
    apply keep
    have h1 : G (g - lpt χ b) (lpt χ j) = 0 := by
      refine rel _ ?_ fun d hd hcd => ?_
      · rw [map_sub, LinearMap.sub_apply, G_symm g, hg i hiC, beta_near hirr hb hia (by omega), sub_self]
      · obtain ⟨d1, d2, d3⟩ := hdC d hd
        rw [map_sub, LinearMap.sub_apply, G_symm g, hg d d1, beta_near hirr hb d3 (by have := (hc d hd hcd).2; omega), sub_self]
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [G_symm, h1, beta_near hirr hb hja h]
  · -- the middle: the coordinate at `i` is zero
    obtain ⟨x, hx⟩ := expand hirr hC g
    have hs := split_g hirr hC hb hg hx
    have h3 : G (g - T χ (lpt χ b)) (lpt χ j) = 0 := by
      have := hg' j hjC'
      rw [he, beta_eq hirr hb hja, ite_eq_left h2] at this
      rw [map_sub, LinearMap.sub_apply, G_symm g, this, sub_self]
    have hxi : x i = 0 := by
      rw [hs, map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨hiC, by omega⟩)] at h3
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right (delta_ne hirr hia hja (by omega) hinc)
      · intro d hd hne
        obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
        have hd' : d ∈ C' := by
          by_contra hn
          have : d ∈ C \ C' := Finset.mem_sdiff.2 ⟨d1, hn⟩
          rw [hi, Finset.mem_singleton] at this
          exact hne this
        rw [map_smul, LinearMap.smul_apply, delta_orth hirr (cluster_labels hC d1) hja (by omega) (compat_of_mem hC' hd' hjC' fun h => hjC (h ▸ d1)), smul_zero]
    rw [hx, map_sum, Finset.sum_eq_single_of_mem i hiC]
    · rw [hxi, zero_smul, map_zero]
    · intro d hd hne
      have hd' : d ∈ C' := by
        by_contra hn
        have : d ∈ C \ C' := Finset.mem_sdiff.2 ⟨hd, hn⟩
        rw [hi, Finset.mem_singleton] at this
        exact hne this
      rw [map_smul, G_symm, hw.2.2.2 d (Finset.mem_inter.2 ⟨hd, hd'⟩), smul_zero]
  · have hbi : b ≠ i := by
      rintro rfl
      have h2 : g = lpt χ b := g_eq_label_of_mem hirr hC hiC hg
      have h3 : g' = lpt χ b - (2 * G r (lpt χ b)) • r := isG_uniq hirr hC' hg' hgi
      rw [he, h2] at h3
      have h4 : (2 * G r (lpt χ b)) • r = 0 := by
        have := congrArg (fun v => lpt χ b - v) h3
        simp only [sub_self, sub_sub_cancel] at this
        exact this.symm
      rcases smul_eq_zero.1 h4 with h | h
      · linarith
      · exact F16.Glue.root_ne_zero cs hw.2.2.1.1 h
    have h2 := gram_lower hirr hC' hb hia hbi hg' hgi
    have h3 := hg i hiC
    rw [beta_near hirr hb hia (by omega), G_symm] at h3
    rw [he, map_sub, map_smul, smul_eq_mul, h3, G_symm g r] at h2
    by_contra! hn
    have := mul_pos hri hn
    linarith
  · have hjh := (column_data (χ := χ) hirr hja).1
    have h2 := (gramBounds hirr C' hC' b hb i hia h1 (by omega) g' _ hg' hgi).2
    rw [rot_eq hirr hb (by omega)] at h2
    have h3 := hg i hiC
    rw [beta_eq hirr hb hia, ite_eq_left h1, G_symm] at h3
    rw [he, map_sub, map_smul, smul_eq_mul, h3, G_symm g r] at h2
    by_contra! hn
    have := mul_neg_of_pos_of_neg hri hn
    linarith
  · have h2 := support_pairing hirr hC' hb hia hg'
    have h3 := hg i hiC
    rw [G_symm] at h3
    rw [← h3, he, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    by_contra! hn
    have := mul_neg_of_pos_of_neg hri hn
    linarith

theorem isG_zero (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {r : I →₀ ℝ} (h : ∀ b ∈ C, G (lpt χ b) r = 0) : r = 0 := by
  letI := Classical.decEq I
  exact HXP6JUAux.eq_of_cluster_pairings hirr hC fun b hb => by rw [h b hb, map_zero]

/-- The sign of a pair (row label `i`, column label `b`). -/
noncomputable def rs (χ : Bicolouring cs) (i b : I →₀ ℝ) : ℝ := if col χ b + 2 ≤ col χ i then -1 else 1

/-- over the labels of one cluster `E`, the signed coordinates at `i ∈ C` of the row vectors have one sign. -/
theorem row_signed (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {i : I →₀ ℝ} (hiC : i ∈ C)
    {x : (I →₀ ℝ) → (I →₀ ℝ) → ℝ} (hx : ∀ b ∈ E, IsG χ C b (∑ d ∈ C, x b d • lpt χ d)) :
    (∀ b ∈ E, 0 ≤ rs χ i b * x b i) ∨ (∀ b ∈ E, rs χ i b * x b i ≤ 0) := by
  classical
  obtain ⟨C', hC', r, hw, hi⟩ := wall_at_label hC hiC
  obtain ⟨j, hj, hinc⟩ := exchange_labels hC hC' hw hi
  obtain ⟨hjC', hjC⟩ := Finset.mem_sdiff.1 (hj.symm ▸ Finset.mem_singleton_self j : j ∈ C' \ C)
  have hr := hw.2.2.1
  have hEa : ∀ b ∈ E, b ∈ aPos cs := fun b hb => cluster_labels hE hb
  -- the pairing with the wall root is the coordinate
  have hpair (b : I →₀ ℝ) : G r (∑ d ∈ C, x b d • lpt χ d) = x b i * G r (lpt χ i) := by
    rw [map_sum, Finset.sum_eq_single_of_mem i hiC]
    · rw [map_smul, smul_eq_mul]
    · intro d hd hne
      have hd' : d ∈ C' := by
        by_contra hn
        have : d ∈ C \ C' := Finset.mem_sdiff.2 ⟨hd, hn⟩
        rw [hi, Finset.mem_singleton] at this
        exact hne this
      rw [map_smul, G_symm, hw.2.2.2 d (Finset.mem_inter.2 ⟨hd, hd'⟩), smul_zero]
  have hri : G r (lpt χ i) ≠ 0 := by
    intro h0
    have hz : r = 0 := isG_zero hirr hC fun b hb => by
      by_cases hbi : b = i
      · rw [hbi, G_symm, h0]
      · refine hw.2.2.2 b (Finset.mem_inter.2 ⟨hb, ?_⟩)
        by_contra hn
        have : b ∈ C \ C' := Finset.mem_sdiff.2 ⟨hb, hn⟩
        rw [hi, Finset.mem_singleton] at this
        exact hbi this
    exact F16.Glue.root_ne_zero cs hr.1 hz
  obtain ⟨u, v, hu, hv, huv⟩ := across_for_face hirr hC hC' hE hw
  have hgu : ∀ b ∈ E, (∑ d ∈ C, x b d • lpt χ d) = σ u (lpt χ b) := fun b hb => isG_uniq hirr hC (hx b hb) fun d hd => hu d hd b hb
  have hgv : ∀ b ∈ E, IsG χ C' b (σ v (lpt χ b)) := fun b hb d hd => hv d hd b hb
  -- it is enough to sign the pairings with the wall root
  suffices h : (∀ b ∈ E, 0 ≤ rs χ i b * G r (σ u (lpt χ b))) ∨ (∀ b ∈ E, rs χ i b * G r (σ u (lpt χ b)) ≤ 0) by
    have h' : ∀ b ∈ E, rs χ i b * G r (σ u (lpt χ b)) = (rs χ i b * x b i) * G r (lpt χ i) := fun b hb => by rw [← hgu b hb, hpair]; ring
    rcases lt_or_gt_of_ne hri with hn | hp
    · rcases h with h | h
      · right
        intro b hb
        have := h b hb
        rw [h' b hb] at this
        by_contra! h3
        exact absurd this (not_le.2 (mul_neg_of_pos_of_neg h3 hn))
      · left
        intro b hb
        have := h b hb
        rw [h' b hb] at this
        by_contra! h3
        exact absurd this (not_le.2 (mul_pos_of_neg_of_neg h3 hn))
    · rcases h with h | h
      · left
        intro b hb
        have := h b hb
        rw [h' b hb] at this
        exact nonneg_of_mul_nonneg_left this hp
      · right
        intro b hb
        have := h b hb
        rw [h' b hb] at this
        exact nonpos_of_mul_nonpos_left this hp
  have hGu : ∀ b ∈ E, IsG χ C b (σ u (lpt χ b)) := fun b hb d hd => hu d hd b hb
  rcases lt_or_gt_of_ne hri with hn | hp
  · -- the flip `C' → C` goes out of `j` and brings in `i`
    have hrj : 0 < G r (lpt χ j) := by
      obtain ⟨p, s, hs⟩ := support_at_clusters hirr χ
      obtain ⟨t, h1, h2⟩ := supports_diff hirr hs hC hC' hw hi
      obtain ⟨t', h1', h2'⟩ := supports_diff hirr hs hC' hC (wall_symm hC hC' hw) hj
      have h3 : (t + t') • r = 0 := by rw [add_smul, ← h1, ← h1']; abel
      have h4 : t' = -t := by
        have := (smul_eq_zero.1 h3).resolve_right (F16.Glue.root_ne_zero cs hr.1)
        linarith
      have ht : t < 0 := by
        by_contra! hn'
        have := mul_nonpos_of_nonneg_of_nonpos hn' hn.le
        linarith
      rw [h4] at h2'
      by_contra! hn'
      have := mul_nonneg_of_nonpos_of_nonpos ht.le hn'
      linarith
    have hw' := wall_symm hC hC' hw
    have hcol := (flip_data hirr hC' hC hw' hj hi hrj).2.2.1
    have hinv : ∀ b, σ v b = σ u b - (2 * G r (σ u b)) • r → σ u b = σ v b - (2 * G r (σ v b)) • r := by
      intro b h
      rw [refl_eq hr h]
      conv_rhs => rw [h]
      rw [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    rcases huv with huv | huv
    · right
      intro b hb
      obtain ⟨_, _, h3, h4, h5, _⟩ := flip_label hirr hC' hC hw' hj hi hrj (hEa b hb) (hgv b hb) (hGu b hb) (Or.inl (by rw [huv]))
      have he : σ u (lpt χ b) = σ v (lpt χ b) := by rw [huv]
      unfold rs
      rw [he]
      split
      · rename_i h
        by_cases hm : col χ b + 2 ≤ col χ j
        · have := h5 he hm; linarith
        · rw [h3 he (by omega) h]; simp
      · have := h4 he (by omega); linarith
    · left
      intro b hb
      have he := hinv _ (huv (lpt χ b))
      obtain ⟨_, h2, _, _, _, h6⟩ := flip_label hirr hC' hC hw' hj hi hrj (hEa b hb) (hgv b hb) (hGu b hb) (Or.inr he)
      have h7 := refl_eq hr he
      have h8 := h6 he
      unfold rs
      split
      · linarith
      · rename_i h
        have h9 := h2 (by omega)
        rw [h9] at h7 ⊢
        linarith
  · -- the flip `C → C'` goes out of `i`
    rcases huv with huv | huv
    · right
      intro b hb
      obtain ⟨_, _, _, h4, h5, _⟩ := flip_label hirr hC hC' hw hi hj hp (hEa b hb) (hGu b hb) (hgv b hb) (Or.inl (by rw [huv]))
      have he : σ v (lpt χ b) = σ u (lpt χ b) := by rw [huv]
      unfold rs
      split
      · rename_i h
        have := h5 he h; linarith
      · have := h4 he (by omega); linarith
    · left
      intro b hb
      have he := huv (lpt χ b)
      obtain ⟨h1, _, _, _, _, h6⟩ := flip_label hirr hC hC' hw hi hj hp (hEa b hb) (hGu b hb) (hgv b hb) (Or.inr he)
      have h8 := h6 he
      unfold rs
      split
      · rename_i h
        have h9 := h1 h
        have h7 := refl_eq hr he
        rw [h9] at h7
        linarith
      · linarith

end Lifted

end QGFan

end ModFanB

section ModFanC

/-! # N. The column vectors: rotation, one-signed coordinates, monotonicity -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- A coordinate at a label in the next column is zero. -/
theorem near_zero (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {i b : I →₀ ℝ} (hiC : i ∈ C) (hb : b ∈ aPos cs) (hcol : col χ i = col χ b + 1)
    {x : (I →₀ ℝ) → ℝ} (hg : IsG χ C b (∑ d ∈ C, x d • lpt χ d)) : x i = 0 := by
  have hia := cluster_labels hC hiC
  have hs := split_g hirr hC hb hg rfl
  have h1 : G ((∑ d ∈ C, x d • lpt χ d) - T χ (lpt χ b)) (lpt χ i) = 0 := by
    rw [map_sub, LinearMap.sub_apply, G_symm (∑ d ∈ C, x d • lpt χ d), hg i hiC, beta_far hirr hb hia (by omega), sub_self]
  rw [hs, map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨hiC, by omega⟩)] at h1
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (delta_pos (lpt_ne hirr hia)).ne'
  · intro d hd hne
    obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
    rw [map_smul, LinearMap.smul_apply, delta_orth hirr (cluster_labels hC d1) hia (by omega) (compat_of_mem hC d1 hiC hne), smul_zero]

/-- The sign of a label under the rotation. -/
noncomputable def eps (χ : Bicolouring cs) (d : I →₀ ℝ) : ℝ := if SUP1.Terminal χ d then -1 else 1

theorem eps_sq (d : I →₀ ℝ) : eps χ d * eps χ d = 1 := by unfold eps; split <;> norm_num

theorem rphi_pos (hirr : IsIrreducible M) {d : I →₀ ℝ} (hd : d ∈ aPos cs) : Rphi χ d ∈ aPos cs :=
  F48.EdgeAux.Rphi_mem_aPos cs χ (F72.Rot.levelsL1_of cs hirr χ) hd

theorem rphi_lpt (hirr : IsIrreducible M) {d : I →₀ ℝ} (hd : d ∈ aPos cs) :
    (SUP1.Terminal χ d → lpt χ (Rphi χ d) = -lpt χ d ∧ col χ (Rphi χ d) + χ.order = col χ d) ∧
      (¬ SUP1.Terminal χ d → lpt χ (Rphi χ d) = T χ (lpt χ d) ∧ col χ (Rphi χ d) = col χ d + 2) := by
  have hL := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨hp, hl⟩ := column_data (χ := χ) hirr hd
  have hlev : Rphi χ d ∈ lev χ ((col χ d + 2) % (χ.order + 2)) := by
    rw [← hL.2.2 _ hp]
    exact ⟨d, hl, rfl⟩
  have hmod : (col χ d + 2) % (χ.order + 2) ≤ χ.order + 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hcol := HXP6S3Aux.col_eq_at_level hirr hmod hlev
  constructor
  · intro ht
    refine ⟨?_, ?_⟩
    · have hR : Rphi χ d = -d := by
        unfold Rphi
        rcases ht with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
        · exact ite_eq_left ⟨i, h1, h2⟩
        · split
          · rfl
          · exact ite_eq_left ⟨i, h1, h2⟩
      rw [hR, lpt_neg]
    · have := (terminal_iff hirr hd).mp ht
      rw [hcol]
      have h2 : (col χ d + 2) % (χ.order + 2) = col χ d - χ.order := by
        rw [show col χ d + 2 = (col χ d - χ.order) + (χ.order + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
        have : 2 ≤ χ.order + 1 := by
          by_contra hlt
          have h0 : χ.order = 0 := by omega
          have := orderOf_pos (χ.prod true * χ.prod false)
          unfold Bicolouring.order at h0
          omega
        omega
      rw [h2]
      omega
  · intro ht
    have := (terminal_iff hirr hd).not.mp ht
    refine ⟨rot_eq hirr hd (by omega), ?_⟩
    rw [hcol, Nat.mod_eq_of_lt (by omega)]

theorem beta_rot (hirr : IsIrreducible M) {a d : I →₀ ℝ} (ha : a ∈ aPos cs) (hd : d ∈ aPos cs) : beta χ a (Rphi χ d) = eps χ d * beta χ d a := by
  have hR := rphi_pos (χ := χ) hirr hd
  have hca := (column_data (χ := χ) hirr ha).1
  unfold eps
  by_cases ht : SUP1.Terminal χ d
  · obtain ⟨h1, h2⟩ := (rphi_lpt hirr hd).1 ht
    have h3 := (terminal_iff hirr hd).mp ht
    have h4 := (column_data (χ := χ) hirr hd).1
    rw [ite_eq_left ht, beta_near hirr ha hR (by omega), beta_near hirr hd ha (by omega), h1, map_neg, G_symm]
    ring
  · obtain ⟨h1, h2⟩ := (rphi_lpt hirr hd).2 ht
    rw [ite_eq_right ht, one_mul]
    by_cases h : col χ a ≤ col χ d
    · rw [beta_eq hirr ha hR, ite_eq_left (by omega), beta_near hirr hd ha (by omega), h1, G_T, G_symm]
    · rw [beta_near hirr ha hR (by omega), beta_far hirr hd ha (by omega), h1, G_symm]

/-- The rotated cluster, and one group element that carries the weights, up to the signs. -/
theorem rotate_cluster (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) :
    E.image (Rphi χ) ∈ clusters χ ∧ Set.InjOn (Rphi χ) E ∧ ∃ w : W, ∀ d ∈ E, σ w (lpt χ d) = eps χ d • lpt χ (Rphi χ d) := by
  classical
  have hL := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨hS1, _, hS3⟩ := F44.JvS.jvS_amb cs hirr χ
  obtain ⟨hR1, _, _⟩ := F44.JvSR.jvSR_amb cs hirr χ hL
  obtain ⟨c1, c2⟩ := cluster_iff_full_face.mp hE
  have hF := cfacet_mem_cpf (cs := cs) c1 1
  have hFv : cfacet χ E (1 : W) ⊆ verts (cpf cs χ) := sub_verts hF
  -- the rotation is a composite of the two reflections
  have hRx : ∀ v ∈ verts (cpf cs χ), Fx χ F16.Refl.S (Fx χ F16.Refl.SR v) = Rx χ v := by
    intro v hv
    refine hS3 (Rx χ v) ((F44.Vert.mem_verts_cpf cs χ _).mpr ⟨rphi_pos hirr ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1, _, rfl⟩)
  have h1 : (cfacet χ E (1 : W)).image (Fx χ F16.Refl.SR) ∈ cpf cs χ := (hR1.2 _ hFv).1 hF
  have h2 : ((cfacet χ E (1 : W)).image (Fx χ F16.Refl.SR)).image (Fx χ F16.Refl.S) ∈ cpf cs χ := (hS1.2 _ (sub_verts h1)).1 h1
  have h3 : ((cfacet χ E (1 : W)).image (Fx χ F16.Refl.SR)).image (Fx χ F16.Refl.S) = (cfacet χ E (1 : W)).image (Rx χ) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun v hv => hRx v (hFv hv)
  rw [h3] at h2
  have hinj : Set.InjOn (Rx χ) (cfacet χ E (1 : W)) := by
    intro v hv v' hv' he
    rw [← hRx v (hFv hv), ← hRx v' (hFv hv')] at he
    exact hR1.1.2.1 (hFv hv) (hFv hv') (hS1.1.2.1 (hR1.1.1 (hFv hv)) (hR1.1.1 (hFv hv')) he)
  have hc3 : ((cfacet χ E (1 : W)).image (Rx χ)).card = Fintype.card I := by
    rw [Finset.card_image_of_injOn hinj, card_cfacet, c2]
  obtain ⟨E', hE', z, he⟩ := top_cfacet (F1.Glue.mem_faces_iff.mpr ⟨h2, by rw [hc3]; ring⟩)
  have hroots : E' = E.image (Rphi χ) := by
    have h4 := congrArg (Finset.image CPFVtx.root) he
    have h5 : (cfacet χ E' z).image CPFVtx.root = E' := by simp [cfacet, Finset.image_image, Function.comp_def, vtx]
    rw [h5, Finset.image_image] at h4
    rw [h4]
    unfold cfacet
    rw [Finset.image_image]
    rfl
  subst hroots
  refine ⟨hE', ?_, z⁻¹, fun d hd => ?_⟩
  · refine Finset.injOn_of_card_image_eq ?_
    rw [(cluster_iff_full_face.mp hE').2, c2]
  · have hv : vtx χ (1 : W) d ∈ cfacet χ E (1 : W) := Finset.mem_image_of_mem _ hd
    have h5 : Rx χ (vtx χ 1 d) ∈ cfacet χ (E.image (Rphi χ)) z := by rw [he]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h5
    have h6 : b = Rphi χ d := congrArg CPFVtx.root hbe
    subst h6
    have h7 : σ z (lpt χ (Rphi χ d)) = (Rx χ (vtx χ 1 d)).pt := congrArg CPFVtx.pt hbe
    rw [(F44.RLift.rlift cs χ hL _ (hFv hv)).1] at h7
    have h8 : (vtx χ (1 : W) d).pt = lpt χ d := F16.Glue.geometricRepresentation_one_apply cs _
    have h9 : σ z (lpt χ (Rphi χ d)) = eps χ d • lpt χ d := by
      rw [h7]
      unfold eps
      by_cases ht : SUP1.Terminal χ d
      · rw [ite_eq_left ht, neg_one_smul, ← h8]
        exact ite_eq_left ht
      · rw [ite_eq_right ht, one_smul, ← h8]
        exact ite_eq_right ht
    have h10 := congrArg (σ z⁻¹) h9
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_smul] at h10
    rw [h10, smul_smul, eps_sq, one_smul]

/-- `h` is the column vector `h_a^E`: `(l_d, h) = β_d(l_a)` for `d ∈ E`. -/
def IsH (χ : Bicolouring cs) (E : Finset (I →₀ ℝ)) (a h : I →₀ ℝ) : Prop := ∀ d ∈ E, G (lpt χ d) h = beta χ d a

/-- The sign of a pair (row label `a`, column label `d`). -/
noncomputable def csg (χ : Bicolouring cs) (a d : I →₀ ℝ) : ℝ := if col χ d + 2 ≤ col χ a then -1 else 1

theorem csg_sq (a d : I →₀ ℝ) : csg χ a d * csg χ a d = 1 := by unfold csg; split <;> norm_num

theorem col_signed (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {b : I →₀ ℝ} (hbE : b ∈ E)
    {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ} (hy : ∀ a ∈ C, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) :
    (∀ a ∈ C, 0 ≤ csg χ a b * y a b) ∨ (∀ a ∈ C, csg χ a b * y a b ≤ 0) := by
  classical
  obtain ⟨hRE, hinj, w, hw⟩ := rotate_cluster hirr hE
  have hEa : ∀ d ∈ E, d ∈ aPos cs := fun d hd => cluster_labels hE hd
  have hCa : ∀ a ∈ C, a ∈ aPos cs := fun a ha => cluster_labels hC ha
  -- the rotated coordinates
  let x : (I →₀ ℝ) → (I →₀ ℝ) → ℝ := fun a e => ∑ d ∈ E.filter (fun d => Rphi χ d = e), eps χ d * y a d
  have hxv (a d : I →₀ ℝ) (hd : d ∈ E) : x a (Rphi χ d) = eps χ d * y a d := by
    dsimp only [x]
    refine Finset.sum_eq_single_of_mem d (Finset.mem_filter.2 ⟨hd, rfl⟩) ?_
    intro d' hd' hne
    exact (hne (hinj (Finset.mem_filter.1 hd').1 hd (Finset.mem_filter.1 hd').2)).elim
  have hxs (a : I →₀ ℝ) : ∑ e ∈ E.image (Rphi χ), x a e • lpt χ e = σ w (∑ d ∈ E, y a d • lpt χ d) := by
    rw [Finset.sum_image hinj, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hxv a d hd, map_smul, hw d hd, smul_smul, mul_comm]
  have hG : ∀ a ∈ C, IsG χ (E.image (Rphi χ)) a (∑ e ∈ E.image (Rphi χ), x a e • lpt χ e) := by
    intro a ha e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    have h1 : lpt χ (Rphi χ d) = eps χ d • σ w (lpt χ d) := by rw [hw d hd, smul_smul, eps_sq, one_smul]
    rw [hxs, h1, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_geometricRepresentation, hy a ha d hd, smul_eq_mul, beta_rot hirr (hCa a ha) (hEa d hd)]
  have key : ∀ a ∈ C, rs χ (Rphi χ b) a * x a (Rphi χ b) = -(csg χ a b * y a b) := by
    intro a ha
    have hca := (column_data (χ := χ) hirr (hCa a ha)).1
    have hcb := (column_data (χ := χ) hirr (hEa b hbE)).1
    rw [hxv a b hbE]
    by_cases ht : SUP1.Terminal χ b
    · obtain ⟨-, h2⟩ := (rphi_lpt hirr (hEa b hbE)).1 ht
      have h3 := (terminal_iff hirr (hEa b hbE)).mp ht
      unfold rs csg eps
      rw [ite_eq_right (by omega), ite_eq_left ht, ite_eq_right (by omega)]
      ring
    · obtain ⟨-, h2⟩ := (rphi_lpt hirr (hEa b hbE)).2 ht
      by_cases hn : col χ a = col χ b + 1
      · have h0 := near_zero hirr hRE (Finset.mem_image_of_mem _ hbE) (hCa a ha) (by omega) (hG a ha)
        rw [hxv a b hbE] at h0
        have h1 : y a b = 0 := by
          have := congrArg (fun t => eps χ b * t) h0
          simpa only [← mul_assoc, eps_sq, one_mul, mul_zero] using this
        rw [h1]; ring
      · unfold rs csg eps
        rw [ite_eq_right ht]
        by_cases h : col χ a ≤ col χ b
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
  rcases row_signed hirr hRE hC (Finset.mem_image_of_mem (Rphi χ) hbE) hG with h | h
  · right
    intro a ha
    have := h a ha
    rw [key a ha] at this
    linarith
  · left
    intro a ha
    have := h a ha
    rw [key a ha] at this
    linarith

/-- The column vectors of the labels of one cluster are one isometric image of the weights. -/
theorem h_of_partner {C E : Finset (I →₀ ℝ)} {ρ : W} (hρ : Partner χ C E ρ) {a : I →₀ ℝ} (ha : a ∈ C) : IsH χ E a (σ ρ⁻¹ (lpt χ a)) := by
  intro d hd
  rw [← F16.Glue.geometricForm_geometricRepresentation cs ρ, F16.Glue.geometricRepresentation_apply_inv_apply, G_symm]
  exact hρ a ha d hd

theorem isH_uniq (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {a h h' : I →₀ ℝ} (h1 : IsH χ E a h) (h2 : IsH χ E a h') : h = h' := by
  letI := Classical.decEq I
  exact HXP6JUAux.eq_of_cluster_pairings hirr hE fun b hb => (h1 b hb).trans (h2 b hb).symm

/-- The near part and the far part of a column vector. -/
noncomputable def pp (χ : Bicolouring cs) (E : Finset (I →₀ ℝ)) (y : (I →₀ ℝ) → ℝ) (a : I →₀ ℝ) : I →₀ ℝ := ∑ d ∈ E.filter (fun d => ¬ col χ d + 2 ≤ col χ a), y d • lpt χ d

noncomputable def qq (χ : Bicolouring cs) (E : Finset (I →₀ ℝ)) (y : (I →₀ ℝ) → ℝ) (a : I →₀ ℝ) : I →₀ ℝ := ∑ d ∈ E.filter (fun d => col χ d + 2 ≤ col χ a), y d • lpt χ d

theorem pp_add_qq (E : Finset (I →₀ ℝ)) (y : (I →₀ ℝ) → ℝ) (a : I →₀ ℝ) : pp χ E y a + qq χ E y a = ∑ d ∈ E, y d • lpt χ d := by
  unfold pp qq
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not E _ _

theorem pp_sub_qq (E : Finset (I →₀ ℝ)) (y : (I →₀ ℝ) → ℝ) (a : I →₀ ℝ) : pp χ E y a - qq χ E y a = ∑ d ∈ E, (csg χ a d * y d) • lpt χ d := by
  rw [← Finset.sum_filter_add_sum_filter_not E (fun d => col χ d + 2 ≤ col χ a)]
  unfold pp qq
  have h1 : ∑ d ∈ E.filter (fun d => col χ d + 2 ≤ col χ a), (csg χ a d * y d) • lpt χ d = -∑ d ∈ E.filter (fun d => col χ d + 2 ≤ col χ a), y d • lpt χ d := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    unfold csg
    rw [ite_eq_left (Finset.mem_filter.1 hd).2, neg_one_mul, neg_smul]
  have h2 : ∑ d ∈ E.filter (fun d => ¬ col χ d + 2 ≤ col χ a), (csg χ a d * y d) • lpt χ d = ∑ d ∈ E.filter (fun d => ¬ col χ d + 2 ≤ col χ a), y d • lpt χ d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    unfold csg
    rw [ite_eq_right (Finset.mem_filter.1 hd).2, one_mul]
  rw [h1, h2]
  abel

/-- `l_a = p + γ q` when `h_a = p + q`. -/
theorem split_h (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {a : I →₀ ℝ} (ha : a ∈ aPos cs) {y : (I →₀ ℝ) → ℝ}
    (hy : IsH χ E a (∑ d ∈ E, y d • lpt χ d)) : lpt χ a = pp χ E y a + T χ (qq χ E y a) := by
  set p := pp χ E y a with hp
  set q := qq χ E y a with hq
  set h := ∑ d ∈ E, y d • lpt χ d with hh
  have hpq : h = p + q := (pp_add_qq E y a).symm
  have hEa : ∀ c ∈ E, c ∈ aPos cs := fun c hc => cluster_labels hE hc
  have horth : G (q - T χ q) p = 0 := by
    have : q - T χ q = ∑ c ∈ E.filter (fun d => col χ d + 2 ≤ col χ a), y c • (lpt χ c - T χ (lpt χ c)) := by
      rw [hq]
      unfold qq
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_sub]
    rw [hp]
    unfold pp
    rw [map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [this, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [delta_orth hirr (hEa c c1) (hEa d d1) (by omega) (compat_of_mem hE c1 d1 fun h => d2 (h ▸ c2))]
    ring
  have hTq : G (T χ q) p = G q p := by
    rw [map_sub, LinearMap.sub_apply] at horth
    linarith
  -- the norm of `h` is the norm of the weight
  have hn : G h h = G (lpt χ a) (lpt χ a) := by
    obtain ⟨C, hC, hsub⟩ := extend_face (χ := χ) (S := {a}) ((F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ha, by
      intro x hx y hy hne
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hne
      exact (hne rfl).elim⟩)
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
    rw [isH_uniq hirr hE hy (h_of_partner hρ (hsub (Finset.mem_singleton_self a)))]
    exact F16.Glue.geometricForm_geometricRepresentation cs _ _ _
  have hpa : G (lpt χ a) p = G h p := by
    rw [hp]
    unfold pp
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    rw [map_smul, map_smul, G_symm h, hy c c1, beta_eq hirr (hEa c c1) ha, ite_eq_right c2, G_symm]
  have hqa : G (lpt χ a) (T χ q) = G h q := by
    rw [hq]
    unfold qq
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    rw [map_smul, map_smul, map_smul, G_symm h, hy c c1, beta_eq hirr (hEa c c1) ha, ite_eq_left c2, G_symm]
  symm
  refine eq_of_norm cs ?_ ?_
  · rw [← hn]
    conv_rhs => rw [hpq]
    simp only [map_add, LinearMap.add_apply]
    rw [G_T, G_symm p (T χ q), hTq, G_symm q p]
  · rw [← hn, G_symm, map_add, hpa, hqa, ← map_add, ← hpq]

/-- for a combination `x` of the weights of a cluster, the unfolded vector `u` satisfies `(x, u - γ u) > 0`. -/
theorem unfold_pos (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ)
    {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ} (hy : ∀ a ∈ C, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) (s : (I →₀ ℝ) → ℝ) (hx : ∑ a ∈ C, s a • lpt χ a ≠ 0) :
    0 < G (∑ a ∈ C, s a • lpt χ a) ((∑ a ∈ C, s a • ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d) - T χ (∑ a ∈ C, s a • ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d)) := by
  set p := ∑ a ∈ C, s a • pp χ E (y a) a with hp
  set q := ∑ a ∈ C, s a • qq χ E (y a) a with hq
  have hu : ∑ a ∈ C, s a • ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d = p - q := by
    rw [hp, hq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← smul_sub, pp_sub_qq]
  have hxe : ∑ a ∈ C, s a • lpt χ a = p + T χ q := by
    rw [hp, hq, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, ← smul_add, ← split_h hirr hE (cluster_labels hC ha) (hy a ha)]
  obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
  have hyv : p + q = σ ρ⁻¹ (∑ a ∈ C, s a • lpt χ a) := by
    rw [hp, hq, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, ← smul_add, pp_add_qq, isH_uniq hirr hE (hy a ha) (h_of_partner hρ ha)]
  have hnorm : G (p + q) (p + q) = G (p + T χ q) (p + T χ q) := by
    rw [hyv, F16.Glue.geometricForm_geometricRepresentation, hxe]
  have horth : G p q = G p (T χ q) := by
    simp only [map_add, LinearMap.add_apply] at hnorm
    rw [G_T, G_symm q p, G_symm (T χ q) p] at hnorm
    linarith
  have hval : 2 * G (p + T χ q) ((p - q) - T χ (p - q)) = G (p - T χ p) (p - T χ p) + G (q - T χ q) (q - T χ q) := by
    simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply]
    rw [G_T, G_T, G_T, G_symm (T χ q) p, G_symm (T χ p) p, G_symm (T χ q) q, G_symm q p, horth]
    ring
  rw [hu, hxe]
  have hsum : 0 < G (p - T χ p) (p - T χ p) + G (q - T χ q) (q - T χ q) := by
    have h1 : 0 ≤ G (p - T χ p) (p - T χ p) := by
      by_cases h : p - T χ p = 0
      · rw [h, map_zero]
      · exact (G_pos cs h).le
    have h2 : 0 ≤ G (q - T χ q) (q - T χ q) := by
      by_cases h : q - T χ q = 0
      · rw [h, map_zero]
      · exact (G_pos cs h).le
    by_cases hp0 : p = 0
    · have hq0 : q ≠ 0 := by
        rintro hq0
        exact hx (by rw [hxe, hp0, hq0, map_zero, add_zero])
      have := G_pos cs (x := q - T χ q) fun h => hq0 (delta_inj h)
      linarith
    · have := G_pos cs (x := p - T χ p) fun h => hp0 (delta_inj h)
      linarith
  linarith

end Lifted

end QGFan

end ModFanC

section ModFanD

/-! # O. The unfolding is a bijection -/

namespace QGFan

section Analysis

/-- A function on `[0, 1]` that is affine with slope at least `α` on each set of a finite closed cover increases by at least `α`. -/
theorem slope_lemma {ι : Type*} [Finite ι] (S : ι → Set ℝ) (hS : ∀ i, IsClosed (S i)) (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i, t ∈ S i) (f : ℝ → ℝ) (a b : ι → ℝ)
    (hf : ∀ i, ∀ t ∈ S i, f t = a i * t + b i) (α : ℝ) (ha : ∀ i, α ≤ a i) : f 0 + α ≤ f 1 := by
  let P : Set ℝ := ⋃ i, S i ∩ {t | f 0 + α * t ≤ a i * t + b i}
  have hP : IsClosed P := isClosed_iUnion_of_finite fun i => (hS i).inter (isClosed_le (by fun_prop) (by fun_prop))
  have mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t ∈ P ↔ f 0 + α * t ≤ f t := by
    constructor
    · intro h
      obtain ⟨i, h1, h2⟩ := Set.mem_iUnion.1 h
      rw [hf i t h1]
      exact h2
    · intro h
      obtain ⟨i, hi⟩ := hcov t ht
      refine Set.mem_iUnion.2 ⟨i, hi, ?_⟩
      change f 0 + α * t ≤ a i * t + b i
      rw [← hf i t hi]
      exact h
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ P := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hP.inter isClosed_Icc) ((mem 0 (by simp)).2 (by simp)) ?_
    rintro x ⟨hxP, hx0, hx1⟩
    have hx := (mem x ⟨hx0, hx1.le⟩).1 hxP
    have h1 : ∀ᶠ t in nhdsWithin x (Set.Ioi x), ∀ i, t ∈ S i → x ∈ S i := by
      rw [Filter.eventually_all]
      intro i
      by_cases h : x ∈ S i
      · exact Filter.Eventually.of_forall fun _ _ => h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds ((hS i).isOpen_compl.mem_nhds h)] with t ht hti
        exact (ht hti).elim
    have h2 : ∀ᶠ t in nhdsWithin x (Set.Ioi x), t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx1)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht ht1 htx
    have htx : x < t := htx
    refine (mem t ⟨hx0.trans htx.le, ht1.le⟩).2 ?_
    obtain ⟨i, hi⟩ := hcov t ⟨hx0.trans htx.le, ht1.le⟩
    rw [hf i t hi]
    rw [hf i x (ht i hi)] at hx
    have := mul_le_mul_of_nonneg_right (ha i) (sub_nonneg.2 htx.le)
    nlinarith
  have := (mem 1 (by simp)).1 (hsub (by simp))
  linarith

/-- A strongly monotone Lipschitz map of a complete inner product space is onto. -/
theorem monotone_onto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → H) {α L : ℝ} (hα : 0 < α) (hL : α < L)
    (h1 : ∀ x y, α * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y)) (h2 : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) : Function.Surjective F := by
  intro w
  have hL0 : 0 < L := hα.trans hL
  set τ := α / L ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  let Q : ℝ := 1 - α ^ 2 / L ^ 2
  have hQ1 : Q < 1 := by have : 0 < α ^ 2 / L ^ 2 := by positivity
                         simp only [Q]; linarith
  have hQ0 : 0 ≤ Q := by
    have : α ^ 2 / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hα.le hL.le 2
    simp only [Q]; linarith
  let g : H → H := fun x => x - τ • (F x - w)
  have hg : ∀ x y, ‖g x - g y‖ ≤ Real.sqrt Q * ‖x - y‖ := by
    intro x y
    have e1 : g x - g y = (x - y) - τ • (F x - F y) := by
      simp only [g, smul_sub]; abel
    have e2 : ‖g x - g y‖ ^ 2 ≤ Q * ‖x - y‖ ^ 2 := by
      rw [e1, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hτ0.le]
      have a1 := h1 x y
      have a2 := h2 x y
      have a3 : ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) a2 2
      have a4 : τ ^ 2 * L ^ 2 = τ * α := by rw [hτ]; field_simp
      have a5 : τ * α = α ^ 2 / L ^ 2 := by rw [hτ]; ring
      have b1 := mul_le_mul_of_nonneg_left a1 hτ0.le
      have b2 := mul_le_mul_of_nonneg_left a3 (sq_nonneg τ)
      calc ‖x - y‖ ^ 2 - 2 * (τ * inner ℝ (x - y) (F x - F y)) + (τ * ‖F x - F y‖) ^ 2
          ≤ ‖x - y‖ ^ 2 - 2 * (τ * (α * ‖x - y‖ ^ 2)) + τ ^ 2 * (L ^ 2 * ‖x - y‖ ^ 2) := by
            rw [mul_pow]; linarith
        _ = (1 - 2 * (τ * α) + τ ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by ring
        _ = Q * ‖x - y‖ ^ 2 := by rw [a4, a5]; simp only [Q]; ring
    rw [← Real.sqrt_sq (norm_nonneg (g x - g y)), ← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_mul hQ0]
    exact Real.sqrt_le_sqrt e2
  have hc : ContractingWith (Real.toNNReal (Real.sqrt Q)) g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [Real.toNNReal_lt_one, Real.sqrt_lt' one_pos]
      simpa using hQ1
    · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg Q)]
      exact hg x y
  have hfix := hc.fixedPoint_isFixedPt
  refine ⟨ContractingWith.fixedPoint g hc, ?_⟩
  have h3 : ContractingWith.fixedPoint g hc - τ • (F (ContractingWith.fixedPoint g hc) - w) = ContractingWith.fixedPoint g hc := hfix
  have h4 : τ • (F (ContractingWith.fixedPoint g hc) - w) = 0 := by
    have := sub_eq_self.1 h3
    exact this
  exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left hτ0.ne')

end Analysis

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The coordinates in a cluster, as linear functions. -/
theorem coords (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) : ∃ co : (I →₀ ℝ) →ₗ[ℝ] ((I →₀ ℝ) → ℝ),
    (∀ v, v = ∑ b ∈ C, co v b • lpt χ b) ∧ ∀ (s : (I →₀ ℝ) → ℝ), ∀ b ∈ C, co (∑ a ∈ C, s a • lpt χ a) b = s b := by
  obtain ⟨coord, h, h2⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) C (HXP6S3Aux.card_of_mem_clusters hC) (HXP1L34Aux.face_independent χ (cluster_iff_full_face.mp hC).1)
  refine ⟨coord, by simpa only [lpt_eq_fan_point] using h, fun s b hb => ?_⟩
  exact h2 s _ (by simp only [lpt_eq_fan_point]) b hb

theorem cone_cover (hirr : IsIrreducible M) (χ : Bicolouring cs) (x : I →₀ ℝ) : ∃ C ∈ clusters χ, ∃ s : (I →₀ ℝ) → ℝ, (∀ a ∈ C, 0 ≤ s a) ∧ x = ∑ a ∈ C, s a • lpt χ a := by
  classical
  obtain ⟨p, sp, hs⟩ := support_at_clusters hirr χ
  have hne : (clusters χ).Nonempty := by
    obtain ⟨D, hD, _⟩ := extend_face (χ := χ) (S := ∅) (CpfApi.gammaC_isComplex cs χ).1
    exact ⟨D, hD⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image (clusters χ) (fun C => G (p C) x) hne
  obtain ⟨c, hc⟩ := expand hirr hC x
  refine ⟨C, hC, c, fun a ha => ?_, hc⟩
  by_contra! hneg
  obtain ⟨C', hC', r, hw, hi⟩ := wall_at_label hC ha
  obtain ⟨t, h1, h2⟩ := supports_diff hirr hs hC hC' hw hi
  have h3 : G r x = c a * G r (lpt χ a) := by
    rw [hc, map_sum, Finset.sum_eq_single_of_mem a ha]
    · rw [map_smul, smul_eq_mul]
    · intro d hd hne
      have hd' : d ∈ C' := by
        by_contra hn
        have : d ∈ C \ C' := Finset.mem_sdiff.2 ⟨hd, hn⟩
        rw [hi, Finset.mem_singleton] at this
        exact hne this
      rw [map_smul, G_symm, hw.2.2.2 d (Finset.mem_inter.2 ⟨hd, hd'⟩), smul_zero]
  have h4 : G (p C - p C') x = t * (c a * G r (lpt χ a)) := by rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul, h3]
  have h5 := hmax C' hC'
  rw [map_sub, LinearMap.sub_apply] at h4
  have h6 : t * (c a * G r (lpt χ a)) < 0 := by
    have := mul_neg_of_neg_of_pos hneg h2
    linarith
  linarith

/-- two expressions with nonnegative coefficients agree. -/
theorem cone_uniq (hirr : IsIrreducible M) {C C' : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) {s s' : (I →₀ ℝ) → ℝ}
    (h0 : ∀ a ∈ C, 0 ≤ s a) (h0' : ∀ a ∈ C', 0 ≤ s' a) (h : ∑ a ∈ C, s a • lpt χ a = ∑ a ∈ C', s' a • lpt χ a) :
    ∀ a ∈ C, s a ≠ 0 → a ∈ C' ∧ s' a = s a := by
  classical
  obtain ⟨p, sp, hs⟩ := support_at_clusters hirr χ
  have half : ∀ {C C' : Finset (I →₀ ℝ)}, C ∈ clusters χ → C' ∈ clusters χ → ∀ {s s' : (I →₀ ℝ) → ℝ}, (∀ a ∈ C, 0 ≤ s a) → (∀ a ∈ C', 0 ≤ s' a) →
      ∑ a ∈ C, s a • lpt χ a = ∑ a ∈ C', s' a • lpt χ a → ∀ a ∈ C, s a ≠ 0 → a ∈ C' := by
    intro C C' hC hC' s s' h0 h0' h a ha hsa
    by_contra hn
    have e1 : G (p C) (∑ a ∈ C, s a • lpt χ a) = ∑ a ∈ C, s a * sp a := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, smul_eq_mul, (hs C hC a (cluster_labels hC ha)).1 ha]
    have e2 : G (p C') (∑ a ∈ C', s' a • lpt χ a) = ∑ a ∈ C', s' a * sp a := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, smul_eq_mul, (hs C' hC' a (cluster_labels hC' ha)).1 ha]
    have e3 : G (p C) (∑ a ∈ C', s' a • lpt χ a) ≤ ∑ a ∈ C', s' a * sp a := by
      rw [map_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [map_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h0' a ha)
      by_cases hm : a ∈ C
      · exact ((hs C hC a (cluster_labels hC' ha)).1 hm).le
      · exact ((hs C hC a (cluster_labels hC' ha)).2 hm).le
    have e4 : G (p C') (∑ a ∈ C, s a • lpt χ a) < ∑ a ∈ C, s a * sp a := by
      rw [map_sum]
      refine Finset.sum_lt_sum (fun a ha => ?_) ⟨a, ha, ?_⟩
      · rw [map_smul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (h0 a ha)
        by_cases hm : a ∈ C'
        · exact ((hs C' hC' a (cluster_labels hC ha)).1 hm).le
        · exact ((hs C' hC' a (cluster_labels hC ha)).2 hm).le
      · rw [map_smul, smul_eq_mul]
        exact mul_lt_mul_of_pos_left ((hs C' hC' a (cluster_labels hC ha)).2 hn) (lt_of_le_of_ne (h0 a ha) (Ne.symm hsa))
    rw [← h] at e2 e3
    linarith
  intro a ha hsa
  refine ⟨half hC hC' h0 h0' h a ha hsa, ?_⟩
  -- both sums live on the common labels
  have hsum : ∀ {C C' : Finset (I →₀ ℝ)} {s : (I →₀ ℝ) → ℝ}, (∀ a ∈ C, s a ≠ 0 → a ∈ C') →
      ∑ a ∈ C, s a • lpt χ a = ∑ a ∈ C', (if a ∈ C then s a else 0) • lpt χ a := by
    intro C C' s hsub
    have h1 : ∑ a ∈ C, s a • lpt χ a = ∑ a ∈ C ∩ C', s a • lpt χ a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hn => ?_
      have : s a = 0 := by
        by_contra hne
        exact hn (Finset.mem_inter.2 ⟨ha, hsub a ha hne⟩)
      rw [this, zero_smul]
    have h2 : ∑ a ∈ C', (if a ∈ C then s a else 0) • lpt χ a = ∑ a ∈ C ∩ C', s a • lpt χ a := by
      symm
      rw [← Finset.sum_subset (Finset.inter_subset_right : C ∩ C' ⊆ C')]
      · exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_inter.1 ha).1]
      · intro a ha hn
        rw [ite_eq_right fun h => hn (Finset.mem_inter.2 ⟨h, ha⟩), zero_smul]
    rw [h1, h2]
  have hsub := half hC hC' h0 h0' h
  rw [hsum hsub] at h
  have := expand_uniq hirr hC' h a (hsub a ha hsa)
  rw [ite_eq_left ha] at this
  exact this.symm

end Lifted

end QGFan

end ModFanD

section ModFanE

/-! # P. The unfolding of the column fan; one coface on each side -/

namespace QGFan

section PL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- A continuous piecewise linear map with finitely many closed pieces, whose linear parts are strictly monotone, is a bijection with a Lipschitz inverse. -/
theorem pl_bijective {ι : Type*} [Finite ι] (S : ι → Set H) (hS : ∀ i, IsClosed (S i)) (hcov : ∀ x, ∃ i, x ∈ S i) (F : H → H) (A : ι → H →ₗ[ℝ] H)
    (hF : ∀ i, ∀ x ∈ S i, F x = A i x) (hpos : ∀ i x, x ≠ 0 → 0 < inner ℝ x (A i x)) :
    Function.Surjective F ∧ ∃ α : ℝ, 0 < α ∧ ∀ x y, α * ‖x - y‖ ≤ ‖F x - F y‖ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hA : ∀ i, Continuous (A i) := fun i => (A i).continuous_of_finiteDimensional
  -- constants for one piece
  have c1 : ∀ i, ∃ α : ℝ, 0 < α ∧ ∀ x, α * ‖x‖ ^ 2 ≤ inner ℝ x (A i x) := by
    intro i
    by_cases hne : (Metric.sphere (0 : H) 1).Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn hne (f := fun x => inner ℝ x (A i x)) (continuous_id.inner (hA i)).continuousOn
      have h0 : x0 ≠ 0 := by
        rintro rfl
        simp at hx0
      refine ⟨inner ℝ x0 (A i x0), hpos i x0 h0, fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
        have h1 : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : H) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        have h2 := hmin h1
        simp only [Set.mem_ofPred_eq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h2
        have h3 : ‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ x (A i x)) = inner ℝ x (A i x) / ‖x‖ ^ 2 := by field_simp
        rw [h3, le_div_iff₀ (by positivity)] at h2
        exact h2
    · refine ⟨1, one_pos, fun x => ?_⟩
      have : x = 0 := by
        by_contra hx
        exact hne ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hx).ne']⟩
      simp [this]
  have c2 : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖A i x‖ ≤ L * ‖x‖ := fun i =>
    ⟨‖(A i).toContinuousLinearMap‖, norm_nonneg _, fun x => (A i).toContinuousLinearMap.le_opNorm x⟩
  choose a ha0 ha using c1
  choose L hL0 hL using c2
  obtain ⟨i0, -⟩ := hcov 0
  obtain ⟨i1, -, hi1⟩ := Finset.exists_min_image Finset.univ a ⟨i0, Finset.mem_univ _⟩
  set α := a i1
  have hα : 0 < α := ha0 i1
  let LL : ℝ := (∑ i, L i) + α + 1
  have hLL : ∀ i, L i ≤ LL := fun i => by
    have := Finset.single_le_sum (f := L) (fun i _ => hL0 i) (Finset.mem_univ i)
    simp only [LL]; linarith
  have hαL : α < LL := by
    have := Finset.sum_nonneg (s := Finset.univ) (f := L) fun i _ => hL0 i
    simp only [LL]; linarith
  -- the slopes along a segment
  have seg : ∀ (x y z : H) (β : ℝ), (∀ i, β ≤ inner ℝ z (A i (x - y))) → β ≤ inner ℝ z (F x - F y) := by
    intro x y z β hβ
    have h := slope_lemma (fun i => {t : ℝ | y + t • (x - y) ∈ S i}) (fun i => (hS i).preimage (by fun_prop)) (fun t _ => hcov _)
      (fun t => inner ℝ z (F (y + t • (x - y)))) (fun i => inner ℝ z (A i (x - y))) (fun i => inner ℝ z (A i y))
      (fun i t ht => by
        rw [hF i _ ht, map_add, map_smul, inner_add_right, inner_smul_right]; ring) β hβ
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h
    rw [inner_sub_right]
    linarith
  have m1 : ∀ x y, α * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y) := fun x y =>
    seg x y (x - y) _ fun i => (mul_le_mul_of_nonneg_right (hi1 i (Finset.mem_univ i)) (sq_nonneg _)).trans (ha i _)
  have m2 : ∀ x y, ‖F x - F y‖ ≤ LL * ‖x - y‖ := by
    intro x y
    have h := seg x y (-(F x - F y)) (-(‖F x - F y‖ * (LL * ‖x - y‖))) fun i => by
      rw [inner_neg_left, neg_le_neg_iff]
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hL i _).trans ?_) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_right (hLL i) (norm_nonneg _)
    rw [inner_neg_left, neg_le_neg_iff, real_inner_self_eq_norm_sq] at h
    by_cases h0 : ‖F x - F y‖ = 0
    · rw [h0]
      have := hα.trans hαL
      positivity
    · have h1 : 0 < ‖F x - F y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h2 : ‖F x - F y‖ * ‖F x - F y‖ ≤ ‖F x - F y‖ * (LL * ‖x - y‖) := by rw [← sq]; exact h
      exact le_of_mul_le_mul_left h2 h1
  refine ⟨monotone_onto F hα hαL m1 m2, α, hα, fun x y => ?_⟩
  by_cases h0 : ‖x - y‖ = 0
  · rw [h0, mul_zero]; exact norm_nonneg _
  · have h1 : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 := (m1 x y).trans (real_inner_le_norm _ _)
    rw [sq, ← mul_assoc, mul_comm (α * ‖x - y‖)] at h2
    exact le_of_mul_le_mul_left h2 h1

end PL

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The unfolded vector of a label, for the coordinates `y`. -/
noncomputable def vv (χ : Bicolouring cs) (E : Finset (I →₀ ℝ)) (y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ) (a : I →₀ ℝ) : I →₀ ℝ := ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d

/-- Moreover a combination of the unfolded vectors determines the point. -/
theorem unfold_facts (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) :
    (∀ R C0 : Finset (I →₀ ℝ), C0 ∈ clusters χ → R ⊆ C0 → ∀ w : I →₀ ℝ, ∃ η : ℝ, 0 < η ∧ ∃ C ∈ clusters χ, R ⊆ C ∧ ∃ s : (I →₀ ℝ) → ℝ, (∀ a ∈ C, 0 ≤ s a) ∧
        (∀ r ∈ R, 0 < s r) ∧ ∑ a ∈ C, s a • vv χ E y a = ∑ r ∈ R, vv χ E y r + η • w) ∧
      ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ∀ s s' : (I →₀ ℝ) → ℝ, (∀ a ∈ C, 0 ≤ s a) → (∀ a ∈ C', 0 ≤ s' a) →
        ∑ a ∈ C, s a • vv χ E y a = ∑ a ∈ C', s' a • vv χ E y a → ∑ a ∈ C, s a • lpt χ a = ∑ a ∈ C', s' a • lpt χ a := by
  let H := EuclideanSpace ℝ I
  let e : (I →₀ ℝ) ≃ₗ[ℝ] H := (Finsupp.linearEquivFunOnFinite ℝ ℝ I).trans (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  have he (x : I →₀ ℝ) (i : I) : e x i = x i := rfl
  have hCa : ∀ C : {C // C ∈ clusters χ}, ∀ a ∈ C.1, a ∈ aPos cs := fun C a ha => cluster_labels C.2 ha
  choose co hco1 hco2 using fun C : {C // C ∈ clusters χ} => coords (cs := cs) hirr C.2
  -- the unfolding
  choose Cx hCx sx hsx hxs using cone_cover hirr χ
  let u : (I →₀ ℝ) → (I →₀ ℝ) := fun x => ∑ a ∈ Cx x, sx x a • vv χ E y a
  have hu : ∀ C ∈ clusters χ, ∀ s : (I →₀ ℝ) → ℝ, (∀ a ∈ C, 0 ≤ s a) → u (∑ a ∈ C, s a • lpt χ a) = ∑ a ∈ C, s a • vv χ E y a := by
    intro C hC s hs
    set x := ∑ a ∈ C, s a • lpt χ a with hx
    have h1 : ∑ a ∈ C, s a • lpt χ a = ∑ a ∈ Cx x, sx x a • lpt χ a := hx.symm.trans (hxs x)
    have a1 := cone_uniq hirr hC (hCx x) hs (hsx x) h1
    have a2 := cone_uniq hirr (hCx x) hC (hsx x) hs h1.symm
    change ∑ a ∈ Cx x, sx x a • vv χ E y a = _
    have b1 : ∑ a ∈ C ∩ Cx x, s a • vv χ E y a = ∑ a ∈ C, s a • vv χ E y a := by
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hn => ?_
      have : s a = 0 := by
        by_contra hne
        exact hn (Finset.mem_inter.2 ⟨ha, (a1 a ha hne).1⟩)
      rw [this, zero_smul]
    have b2 : ∑ a ∈ C ∩ Cx x, sx x a • vv χ E y a = ∑ a ∈ Cx x, sx x a • vv χ E y a := by
      refine Finset.sum_subset Finset.inter_subset_right fun a ha hn => ?_
      have : sx x a = 0 := by
        by_contra hne
        exact hn (Finset.mem_inter.2 ⟨(a2 a ha hne).1, ha⟩)
      rw [this, zero_smul]
    rw [← b1, ← b2]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_inter.1 ha
    by_cases h0 : s a = 0
    · by_cases h0' : sx x a = 0
      · rw [h0, h0']
      · rw [(a2 a h3 h0').2]
    · rw [(a1 a h2 h0).2]
  let N : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) := LinearMap.id - T χ
  let P : (I →₀ ℝ) →ₗ[ℝ] H := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi fun i => (G (Finsupp.single i 1)) ∘ₗ N
  have hP (x v : I →₀ ℝ) : inner ℝ (e x) (P v) = G x (v - T χ v) := by
    have h1 : x = ∑ i, x i • Finsupp.single i (1 : ℝ) := by
      ext j
      simp [Finsupp.single_apply]
    conv_rhs => rw [h1, map_sum, LinearMap.sum_apply]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, he]
    change inner ℝ (x i) (G (Finsupp.single i 1) (N v)) = _
    rw [real_inner_comm]
    simp [N, mul_comm]
  have hPinj : ∀ v, P v = 0 → v = 0 := by
    intro v hv
    refine delta_inj (χ := χ) ?_
    by_contra hne
    have := G_pos cs hne
    rw [← hP, hv, inner_zero_right] at this
    exact lt_irrefl _ this
  let A : {C // C ∈ clusters χ} → H →ₗ[ℝ] H := fun C => P ∘ₗ (∑ a ∈ C.1, (((LinearMap.proj a : ((I →₀ ℝ) → ℝ) →ₗ[ℝ] ℝ) ∘ₗ co C).smulRight (vv χ E y a))) ∘ₗ e.symm.toLinearMap
  have hA (C : {C // C ∈ clusters χ}) (z : H) : A C z = P (∑ a ∈ C.1, co C (e.symm z) a • vv χ E y a) := by
    simp only [A, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, LinearEquiv.coe_coe]
  let S : {C // C ∈ clusters χ} → Set H := fun C => {z | ∀ a ∈ C.1, 0 ≤ co C (e.symm z) a}
  have hcont (C : {C // C ∈ clusters χ}) (a : I →₀ ℝ) : Continuous fun z : H => co C (e.symm z) a :=
    (((LinearMap.proj a : ((I →₀ ℝ) → ℝ) →ₗ[ℝ] ℝ) ∘ₗ co C) ∘ₗ e.symm.toLinearMap).continuous_of_finiteDimensional
  have hSc : ∀ C, IsClosed (S C) := by
    intro C
    have : S C = ⋂ a ∈ C.1, {z | 0 ≤ co C (e.symm z) a} := by ext z; simp [S]
    rw [this]
    exact isClosed_biInter fun a _ => isClosed_le continuous_const (hcont C a)
  let F : H → H := fun z => P (u (e.symm z))
  have hF : ∀ C, ∀ z ∈ S C, F z = A C z := by
    intro C z hz
    rw [hA]
    change P (u (e.symm z)) = _
    congr 1
    conv_lhs => rw [hco1 C (e.symm z)]
    exact hu C.1 C.2 _ hz
  have hcov : ∀ z, ∃ C, z ∈ S C := by
    intro z
    refine ⟨⟨Cx (e.symm z), hCx _⟩, fun a ha => ?_⟩
    have h1 := hco2 ⟨Cx (e.symm z), hCx _⟩ (sx (e.symm z)) a ha
    rw [← hxs] at h1
    rw [h1]
    exact hsx _ a ha
  obtain ⟨hsurj, α, hα, hlip⟩ := pl_bijective S hSc hcov F A hF (by
    intro C z hz
    rw [hA, ← e.apply_symm_apply z, hP, e.symm_apply_apply]
    have hx0 : ∑ a ∈ C.1, co C (e.symm z) a • lpt χ a ≠ 0 := by
      rw [← hco1 C]
      exact fun h => hz ((LinearEquiv.map_eq_zero_iff e.symm).1 h)
    have := unfold_pos hirr C.2 hE (fun a ha => hy a (hCa C a ha)) (co C (e.symm z)) hx0
    conv_lhs at this => skip
    rw [← hco1 C] at this
    exact this)
  have hFinj : ∀ x x', u x = u x' → x = x' := by
    intro x x' h
    have h1 := hlip (e x) (e x')
    have h2 : F (e x) = F (e x') := by simp only [F, e.symm_apply_apply, h]
    rw [h2, sub_self, norm_zero] at h1
    have h3 : ‖e x - e x'‖ = 0 := le_antisymm (by by_contra! hn; exact absurd h1 (not_le.2 (mul_pos hα hn))) (norm_nonneg _)
    exact e.injective (sub_eq_zero.1 (norm_eq_zero.1 h3))
  refine ⟨fun R C0 hC0 hRC w => ?_, fun C hC C' hC' s s' hs hs' h => ?_⟩
  swap
  · refine hFinj _ _ ?_
    rw [hu C hC s hs, hu C' hC' s' hs', h]
  -- the preimages of the points `∑ v_r + η w`
  have hpre : ∀ η : ℝ, ∃ x, u x = ∑ r ∈ R, vv χ E y r + η • w := by
    intro η
    obtain ⟨z, hz⟩ := hsurj (P (∑ r ∈ R, vv χ E y r + η • w))
    refine ⟨e.symm z, ?_⟩
    have h1 : P (u (e.symm z) - (∑ r ∈ R, vv χ E y r + η • w)) = 0 := by rw [map_sub, sub_eq_zero]; exact hz
    exact sub_eq_zero.1 (hPinj _ h1)
  choose X hX using hpre
  let xR : I →₀ ℝ := ∑ a ∈ C0, (if a ∈ R then (1 : ℝ) else 0) • lpt χ a
  have hxR : u xR = ∑ r ∈ R, vv χ E y r := by
    rw [hu C0 hC0 _ fun a _ => by split <;> norm_num]
    simp only [ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hRC]
  have hlim : Filter.Tendsto (fun η : ℝ => e (X η)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (e xR)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ η : ℝ, ‖e (X η) - e xR‖ ≤ α⁻¹ * (|η| * ‖P w‖) := by
      intro η
      have h1 := hlip (e (X η)) (e xR)
      have h2 : F (e (X η)) - F (e xR) = η • P w := by
        simp only [F, e.symm_apply_apply, hX, hxR]
        rw [← map_sub, add_sub_cancel_left, map_smul]
      rw [h2, norm_smul, Real.norm_eq_abs] at h1
      rw [le_inv_mul_iff₀ hα]
      exact h1
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    have : Filter.Tendsto (fun η : ℝ => α⁻¹ * (|η| * ‖P w‖)) (nhds 0) (nhds (α⁻¹ * (|0| * ‖P w‖))) :=
      ((continuous_const.mul (continuous_abs.mul continuous_const))).tendsto 0
    rw [abs_zero, zero_mul, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ C : {C // C ∈ clusters χ}, ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), e (X η) ∈ S C → R ⊆ C.1 ∧ ∀ r ∈ R, 0 < co C (X η) r := by
    intro C
    by_cases hm : e xR ∈ S C
    · have hm' : ∀ a ∈ C.1, 0 ≤ co C xR a := by
        intro a ha
        have := hm a ha
        rwa [e.symm_apply_apply] at this
      have hu2 := cone_uniq hirr hC0 C.2 (s := fun a => if a ∈ R then (1 : ℝ) else 0) (s' := co C xR) (fun a _ => by split <;> norm_num) hm' (hco1 C xR)
      have hRC' : ∀ r ∈ R, r ∈ C.1 ∧ co C xR r = 1 := by
        intro r hr
        have := hu2 r (hRC hr) (by rw [ite_eq_left hr]; norm_num)
        rw [ite_eq_left hr] at this
        exact this
      have h3 : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ r ∈ R, 0 < co C (X η) r := by
        rw [Filter.eventually_all_finset]
        intro r hr
        have h4 := ((hcont C r).tendsto (e xR)).comp hlim
        rw [e.symm_apply_apply, (hRC' r hr).2] at h4
        filter_upwards [h4.eventually (lt_mem_nhds one_pos)] with η hη
        simpa only [Function.comp_apply, e.symm_apply_apply] using hη
      filter_upwards [h3] with η hη _
      exact ⟨fun r hr => (hRC' r hr).1, hη⟩
    · filter_upwards [hlim.eventually ((hSc C).isOpen_compl.mem_nhds hm)] with η hη h
      exact (hη h).elim
  obtain ⟨η, hη, hη0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  obtain ⟨C, hC⟩ := hcov (e (X η))
  obtain ⟨h1, h2⟩ := hη C hC
  have hC' : ∀ a ∈ C.1, 0 ≤ co C (X η) a := by
    intro a ha
    have := hC a ha
    rwa [e.symm_apply_apply] at this
  refine ⟨η, hη0, C.1, C.2, h1, co C (X η), hC', h2, ?_⟩
  rw [← hX η, ← hu C.1 C.2 _ hC', ← hco1 C]

end Lifted

end QGFan

end ModFanE

section ModFanF

/-! # Q. Link cycles on every flat: descent by hemispheres -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the labels of the face `R` have unfolded vectors in the span of `B' \ b`, and `|R| = |B'| - 1`. Then exactly one label
`a` outside `R` gives a face `R ∪ a` with an unfolded vector in the span of `B'` and a positive coordinate at `b`. -/
theorem one_coface (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) {B : Finset (I →₀ ℝ)} (hB : B ⊆ E) {b : I →₀ ℝ} (hb : b ∈ B) {R C0 : Finset (I →₀ ℝ)}
    (hC0 : C0 ∈ clusters χ) (hRC : R ⊆ C0) (hRB : ∀ r ∈ R, ∀ d ∈ E, d ∉ B.erase b → y r d = 0) (hcard : R.card + 1 = B.card) :
    ∃ a, a ∉ R ∧ (∃ C ∈ clusters χ, insert a R ⊆ C) ∧ (∀ d ∈ E, d ∉ B → y a d = 0) ∧ 0 < csg χ a b * y a b ∧
      ∀ a', a' ∉ R → (∃ C ∈ clusters χ, insert a' R ⊆ C) → (∀ d ∈ E, d ∉ B → y a' d = 0) → 0 < csg χ a' b * y a' b → a' = a := by
  classical
  obtain ⟨hnear, hinj⟩ := unfold_facts hirr hE hy
  have hbE : b ∈ E := hB hb
  have hCa : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  -- comparison of coordinates
  have coef : ∀ (f g : (I →₀ ℝ) → ℝ), ∑ d ∈ E, f d • lpt χ d = ∑ d ∈ E, g d • lpt χ d → ∀ d ∈ E, f d = g d := fun f g h => expand_uniq hirr hE h
  have hvsum (S : Finset (I →₀ ℝ)) (s : (I →₀ ℝ) → ℝ) : ∑ a ∈ S, s a • vv χ E y a = ∑ d ∈ E, (∑ a ∈ S, s a * (csg χ a d * y a d)) • lpt χ d := by
    unfold vv
    simp only [Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => smul_smul _ _ _
  have hRb : ∀ r ∈ R, y r b = 0 := fun r hr => hRB r hr b hbE (Finset.notMem_erase _ _)
  -- existence
  obtain ⟨η, hη, C, hC, hRC', s, hs0, hsR, hsum⟩ := hnear R C0 hC0 hRC (lpt χ b)
  have hsum' : ∀ d ∈ E, ∑ a ∈ C, s a * (csg χ a d * y a d) = ∑ r ∈ R, csg χ r d * y r d + η * (if d = b then 1 else 0) := by
    have h1 : ∑ r ∈ R, vv χ E y r = ∑ r ∈ R, (1 : ℝ) • vv χ E y r := Finset.sum_congr rfl fun r _ => (one_smul _ _).symm
    have h2 : η • lpt χ b = ∑ d ∈ E, (η * (if d = b then 1 else 0)) • lpt χ d := by
      rw [Finset.sum_eq_single_of_mem b hbE]
      · simp
      · intro d _ hne
        rw [ite_eq_right hne, mul_zero, zero_smul]
    rw [h1, hvsum, hvsum, h2, ← Finset.sum_add_distrib] at hsum
    intro d hd
    have := coef _ (fun d => ∑ r ∈ R, 1 * (csg χ r d * y r d) + η * (if d = b then 1 else 0)) (by
      rw [hsum]; exact Finset.sum_congr rfl fun d _ => (add_smul _ _ _).symm) d hd
    simpa only [one_mul] using this
  have hsig : ∀ d ∈ E, (∀ a ∈ C, 0 ≤ s a * (csg χ a d * y a d)) ∨ (∀ a ∈ C, s a * (csg χ a d * y a d) ≤ 0) := by
    intro d hd
    rcases col_signed hirr hC hE hd (y := y) (fun a ha => hy a (hCa hC a ha)) with h | h
    · exact Or.inl fun a ha => mul_nonneg (hs0 a ha) (h a ha)
    · exact Or.inr fun a ha => mul_nonpos_of_nonneg_of_nonpos (hs0 a ha) (h a ha)
  have hzero : ∀ d ∈ E, d ∉ B → ∀ a ∈ C, s a * (csg χ a d * y a d) = 0 := by
    intro d hd hdB
    have h1 := hsum' d hd
    have hz : ∑ r ∈ R, csg χ r d * y r d = 0 := Finset.sum_eq_zero fun r hr => by rw [hRB r hr d hd fun h => hdB (Finset.mem_of_mem_erase h), mul_zero]
    rw [hz, ite_eq_right (by rintro rfl; exact hdB hb), mul_zero, add_zero] at h1
    rcases hsig d hd with h | h
    · exact (Finset.sum_eq_zero_iff_of_nonneg h).1 h1
    · exact (Finset.sum_eq_zero_iff_of_nonpos h).1 h1
  have hpos : ∃ a ∈ C, 0 < s a * (csg χ a b * y a b) := by
    have h1 := hsum' b hbE
    have hz : ∑ r ∈ R, csg χ r b * y r b = 0 := Finset.sum_eq_zero fun r hr => by rw [hRb r hr, mul_zero]
    rw [hz, ite_eq_left rfl, mul_one, zero_add] at h1
    by_contra! hn
    have := Finset.sum_nonpos hn
    linarith
  obtain ⟨a, haC, hapos⟩ := hpos
  have hsa : 0 < s a := lt_of_le_of_ne (hs0 a haC) fun h => by rw [← h, zero_mul] at hapos; exact lt_irrefl _ hapos
  have hab : 0 < csg χ a b * y a b := (mul_pos_iff_of_pos_left hsa).1 hapos
  have haR : a ∉ R := fun h => by rw [hRb a h, mul_zero] at hab; exact lt_irrefl _ hab
  have haB : ∀ d ∈ E, d ∉ B → y a d = 0 := by
    intro d hd hdB
    have h1 := (mul_eq_zero.1 (hzero d hd hdB a haC)).resolve_left hsa.ne'
    have h2 : csg χ a d ≠ 0 := by
      intro h0
      have := csg_sq (χ := χ) a d
      rw [h0] at this
      norm_num at this
    exact (mul_eq_zero.1 h1).resolve_left h2
  refine ⟨a, haR, ⟨C, hC, Finset.insert_subset haC hRC'⟩, haB, hab, fun a' ha'R hC' ha'B ha'b => ?_⟩
  obtain ⟨C', hC', hsub'⟩ := hC'
  -- the unfolded vectors of `R ∪ a` are a basis of the span of `B`
  let S := insert a R
  have hSC : S ⊆ C := Finset.insert_subset haC hRC'
  have hSB : ∀ q ∈ S, ∀ d ∈ E, d ∉ B → y q d = 0 := by
    intro q hq d hd hdB
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact haB d hd hdB
    · exact hRB q hq d hd fun h => hdB (Finset.mem_of_mem_erase h)
  let Φ : (S → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun d => ∑ q : S, (csg χ q.1 d.1 * y q.1 d.1) • LinearMap.proj q
  have hΦ (c : S → ℝ) (d : B) : Φ c d = ∑ q : S, c q * (csg χ q.1 d.1 * y q.1 d.1) := by
    simp only [Φ, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    let c' : (I →₀ ℝ) → ℝ := fun q => if h : q ∈ S then c ⟨q, h⟩ else 0
    have hc' (q : S) : c' q.1 = c q := dite_eq_left q.2
    have hu : ∑ q ∈ C, c' q • vv χ E y q = 0 := by
      rw [← Finset.sum_subset hSC fun q _ hq => by rw [show c' q = 0 from dite_eq_right hq, zero_smul], hvsum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have : ∑ q ∈ S, c' q * (csg χ q d * y q d) = 0 := by
        by_cases hdB : d ∈ B
        · have h1 := congrFun hc ⟨d, hdB⟩
          rw [hΦ] at h1
          rw [← Finset.sum_coe_sort]
          simp only [hc']
          exact h1
        · exact Finset.sum_eq_zero fun q hq => by rw [hSB q hq d hd hdB, mul_zero, mul_zero]
      rw [this, zero_smul]
    have hx0 : ∑ q ∈ C, c' q • lpt χ q = 0 := by
      by_contra hne
      have := unfold_pos hirr hC hE (fun a ha => hy a (hCa hC a ha)) c' hne
      have hu' : ∑ a ∈ C, c' a • ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d = 0 := hu
      rw [hu', map_zero, sub_zero, map_zero] at this
      exact lt_irrefl _ this
    funext q
    have h1 := expand_uniq hirr hC (c := c') (c' := fun _ => 0) (by rw [hx0]; simp) q.1 (hSC q.2)
    rw [hc'] at h1
    exact h1
  have hScard : S.card = B.card := by rw [Finset.card_insert_of_notMem haR, hcard]
  have hΦsurj : Function.Surjective Φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hScard])).1 hΦinj
  obtain ⟨c, hc⟩ := hΦsurj fun d => csg χ a' d.1 * y a' d.1
  let c' : (I →₀ ℝ) → ℝ := fun q => if h : q ∈ S then c ⟨q, h⟩ else 0
  have hc' (q : S) : c' q.1 = c q := dite_eq_left q.2
  have hrep : ∀ d ∈ E, csg χ a' d * y a' d = ∑ q ∈ S, c' q * (csg χ q d * y q d) := by
    intro d hd
    by_cases hdB : d ∈ B
    · have h1 := congrFun hc ⟨d, hdB⟩
      rw [hΦ] at h1
      rw [← Finset.sum_coe_sort]
      simp only [hc']
      exact h1.symm
    · rw [ha'B d hd hdB, mul_zero]
      exact (Finset.sum_eq_zero fun q hq => by rw [hSB q hq d hd hdB, mul_zero, mul_zero]).symm
  have hca : 0 < c' a := by
    have h1 := hrep b hbE
    rw [Finset.sum_insert haR, Finset.sum_eq_zero fun r hr => by rw [hRb r hr, mul_zero, mul_zero], add_zero] at h1
    rw [h1] at ha'b
    exact (mul_pos_iff_of_pos_right hab).1 ha'b
  -- a common point of the two cones
  let ε : ℝ := (1 + ∑ r ∈ R, |c' r|)⁻¹
  have hden : 0 < 1 + ∑ r ∈ R, |c' r| := by have := Finset.sum_nonneg (s := R) (f := fun r => |c' r|) fun _ _ => abs_nonneg _; linarith
  have hε : 0 < ε := inv_pos.2 hden
  have hεr : ∀ r ∈ R, 0 < 1 + ε * c' r := by
    intro r hr
    have h1 : |c' r| ≤ ∑ r ∈ R, |c' r| := Finset.single_le_sum (f := fun r => |c' r|) (fun _ _ => abs_nonneg _) hr
    have h2 : ε * |c' r| < 1 := by
      rw [inv_mul_lt_iff₀ hden]; linarith
    have h3 : -(ε * |c' r|) ≤ ε * c' r := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    linarith
  let s1 : (I →₀ ℝ) → ℝ := fun q => if q = a' then ε else if q ∈ R then 1 else 0
  let s2 : (I →₀ ℝ) → ℝ := fun q => if q = a then ε * c' a else if q ∈ R then 1 + ε * c' q else 0
  have hS' : insert a' R ⊆ C' := hsub'
  have v1 : s1 a' = ε := ite_eq_left rfl
  have v1' : ∀ r ∈ R, s1 r = 1 := fun r hr => (ite_eq_right (fun h : r = a' => ha'R (h ▸ hr))).trans (ite_eq_left hr)
  have v1o : ∀ q, q ≠ a' → q ∉ R → s1 q = 0 := fun q h h' => (ite_eq_right h).trans (ite_eq_right h')
  have v2 : s2 a = ε * c' a := ite_eq_left rfl
  have v2' : ∀ r ∈ R, s2 r = 1 + ε * c' r := fun r hr => (ite_eq_right (fun h : r = a => haR (h ▸ hr))).trans (ite_eq_left hr)
  have v2o : ∀ q, q ≠ a → q ∉ R → s2 q = 0 := fun q h h' => (ite_eq_right h).trans (ite_eq_right h')
  have e1 : ∑ q ∈ C', s1 q • vv χ E y q = ε • vv χ E y a' + ∑ r ∈ R, vv χ E y r := by
    rw [← Finset.sum_subset hS' fun q _ hq => by
      rw [Finset.mem_insert, not_or] at hq
      rw [v1o q hq.1 hq.2, zero_smul], Finset.sum_insert ha'R, v1]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by rw [v1' r hr, one_smul]
  have e2 : ∑ q ∈ C, s2 q • vv χ E y q = ε • ∑ q ∈ S, c' q • vv χ E y q + ∑ r ∈ R, vv χ E y r := by
    rw [← Finset.sum_subset hSC fun q _ hq => by
      rw [Finset.mem_insert, not_or] at hq
      rw [v2o q hq.1 hq.2, zero_smul], Finset.sum_insert haR, Finset.sum_insert haR, smul_add, smul_smul, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib, v2]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by rw [v2' r hr, smul_smul, add_smul, one_smul, add_comm]
  have e3 : vv χ E y a' = ∑ q ∈ S, c' q • vv χ E y q := by
    rw [hvsum]
    unfold vv
    exact Finset.sum_congr rfl fun d hd => by rw [hrep d hd]
  have h1pos : ∀ q ∈ C', 0 ≤ s1 q := fun q _ => by
    by_cases h : q = a'
    · rw [h, v1]; exact hε.le
    · by_cases h' : q ∈ R
      · rw [v1' q h']; exact zero_le_one
      · rw [v1o q h h']
  have h2pos : ∀ q ∈ C, 0 ≤ s2 q := fun q _ => by
    by_cases h : q = a
    · rw [h, v2]; exact (mul_pos hε hca).le
    · by_cases h' : q ∈ R
      · rw [v2' q h']; exact (hεr q h').le
      · rw [v2o q h h']
  have hpt := hinj C' hC' C hC s1 s2 h1pos h2pos (by rw [e1, e2, e3])
  have h3 := cone_uniq hirr hC' hC h1pos h2pos hpt a' (hS' (Finset.mem_insert_self _ _)) (by rw [v1]; exact hε.ne')
  by_contra hne
  have h5 := h3.2
  rw [v2o a' hne ha'R, v1] at h5
  exact hε.ne h5

/-- the label `a` is placed at `u h_a`. There is an integral chain with the values `±1` exactly on the placed faces with `|B|`
labels whose column vectors lie in the span of the weights of `B`, and it is a cycle. -/
theorem flat_link (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) (u : W) :
    ∀ B : Finset (I →₀ ℝ), B ⊆ E → ∃ S : Finset (CPFVtx I) → ℤ,
      (∀ s, S s ≠ 0 → ∃ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) ∧ A.card = B.card ∧ (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) ∧
        s = A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) ∧
      (∀ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) → A.card = B.card → (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) →
        S (A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) = 1 ∨ S (A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) = -1) ∧
      ∀ t, t.card + 1 = B.card → D (verts (cpf cs χ)) S t = 0 := by
  classical
  let pl : (I →₀ ℝ) → CPFVtx I := fun a => ⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩
  have hplinj : Function.Injective pl := fun a b h => congrArg CPFVtx.root h
  have hCa : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  have hEc : E.card = Fintype.card I := HXP6S3Aux.card_of_mem_clusters hE
  -- a placed cluster is a facet of the link cycle
  have hplace : ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C E ρ → C.image pl = cfacet χ C (u * ρ⁻¹) := by
    intro C hC ρ hρ
    refine Finset.image_congr fun a ha => ?_
    change (⟨a, _⟩ : CPFVtx I) = ⟨a, _⟩
    rw [isH_uniq hirr hE (hy a (hCa hC a ha)) (h_of_partner hρ ha), F16.Glue.geometricRepresentation_mul_apply]
  have hplv : ∀ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) → A.image pl ∈ cpf cs χ := by
    rintro A ⟨C, hC, hAC⟩
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
    refine (CpfApi.cpf_isComplex cs χ).2 _ ?_ _ (Finset.image_subset_image hAC)
    rw [hplace C hC ρ hρ]
    exact cfacet_mem_cpf (cluster_iff_full_face.mp hC).1 _
  suffices h : ∀ k : ℕ, ∀ B : Finset (I →₀ ℝ), B ⊆ E → (E \ B).card = k → ∃ S : Finset (CPFVtx I) → ℤ,
      (∀ s, S s ≠ 0 → ∃ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) ∧ A.card = B.card ∧ (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) ∧ s = A.image pl) ∧
      (∀ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) → A.card = B.card → (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) → S (A.image pl) = 1 ∨ S (A.image pl) = -1) ∧
      ∀ t, t.card + 1 = B.card → D (verts (cpf cs χ)) S t = 0 from fun B hB => h _ B hB rfl
  intro k
  induction k with
  | zero =>
    intro B hB hk
    have hBE : B = E := Finset.Subset.antisymm hB (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk))
    subst hBE
    obtain ⟨o, ho, hUnit⟩ := HXP6LKGENAux.orientation hirr hn χ
    refine ⟨LKc χ o B u, fun s hs => ?_, fun A hA hAc _ => ?_, fun t ht => ?_⟩
    · obtain ⟨C, hC, ρ, hρ, rfl⟩ := link_support hs
      exact ⟨C, ⟨C, hC, le_rfl⟩, by rw [hEc, HXP6S3Aux.card_of_mem_clusters hC], fun a _ d hd hn => (hn hd).elim, (hplace C hC ρ hρ).symm⟩
    · obtain ⟨C, hC, hAC⟩ := hA
      have hAe : A = C := Finset.eq_of_subset_of_card_le hAC (by rw [hAc, hEc, HXP6S3Aux.card_of_mem_clusters hC])
      subst hAe
      obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
      rw [hplace A hC ρ hρ]
      exact linkCoeff_unit hirr o hC (hUnit A hC) (by simpa using hρ)
    · have hsupp : ∀ s, LKc χ o B u s ≠ 0 → s ∈ cpf cs χ := by
        intro s hs
        obtain ⟨C, hC, ρ, _, rfl⟩ := link_support hs
        exact cfacet_mem_cpf (cluster_iff_full_face.mp hC).1 _
      by_cases htX : t ∈ cpf cs χ
      · have hcyc := HXP6S4CAux.cycle_of_partner_exists hirr hE (fun _ hC => HXP6S3Aux.partner_exists hirr hC hE) ho u
        have htf : t ∈ F1.faces (cpf cs χ) ((Fintype.card I : ℤ) - 2) := F1.Glue.mem_faces_iff.mpr ⟨htX, by omega⟩
        have := congrFun hcyc ⟨t, htf⟩
        rw [D_univ (fun s hs => sub_verts hs) (c := LKc χ o B u) hsupp _ _ (by ring) ⟨t, htf⟩] at this
        exact this
      · refine Finset.sum_eq_zero fun v _ => ?_
        have : LKc χ o B u (insert v t) = 0 := by
          by_contra hne
          exact htX ((CpfApi.cpf_isComplex cs χ).2 _ (hsupp _ hne) _ (Finset.subset_insert _ _))
        rw [this, mul_zero]
  | succ k ih =>
    intro B hB hk
    obtain ⟨b, hbm⟩ : (E \ B).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hbE, hbB⟩ := Finset.mem_sdiff.1 hbm
    let B' := insert b B
    have hB' : B' ⊆ E := Finset.insert_subset hbE hB
    have hBe : B'.erase b = B := Finset.erase_insert hbB
    have hB'c : B'.card = B.card + 1 := Finset.card_insert_of_notMem hbB
    obtain ⟨S, s1, s2, s3⟩ := ih B' hB' (by
      have h1 := Finset.card_sdiff_add_card_eq_card hB'
      have h2 := Finset.card_sdiff_add_card_eq_card hB
      omega)
    let pos : Finset (CPFVtx I) → Prop := fun s => ∃ v ∈ s, 0 < csg χ v.root b * y v.root b
    let S1 : Finset (CPFVtx I) → ℤ := fun s => if pos s then S s else 0
    have hS1 : ∀ s, S1 s ≠ 0 → S s ≠ 0 ∧ pos s := by
      intro s hs
      by_cases h : pos s
      · exact ⟨by simpa only [S1, ite_eq_left h] using hs, h⟩
      · exact (hs (ite_eq_right h)).elim
    -- the cofaces of a placed face
    have hins (A : Finset (I →₀ ℝ)) (a : I →₀ ℝ) : insert (pl a) (A.image pl) = (insert a A).image pl := (Finset.image_insert _ _ _).symm
    have hunplace : ∀ (R : Finset (CPFVtx I)) (v : CPFVtx I) (A : Finset (I →₀ ℝ)), v ∉ R → insert v R = A.image pl → ∃ a A0, a ∉ A0 ∧ A = insert a A0 ∧ v = pl a ∧ R = A0.image pl := by
      intro R v A hv he
      have hvm : v ∈ A.image pl := by rw [← he]; exact Finset.mem_insert_self _ _
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hvm
      refine ⟨a, A.erase a, Finset.notMem_erase _ _, (Finset.insert_erase ha).symm, rfl, ?_⟩
      rw [← Finset.erase_insert hv, he]
      ext w
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, c, hc, rfl⟩
        exact ⟨c, ⟨fun h => hne (h ▸ rfl), hc⟩, rfl⟩
      · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
        exact ⟨fun h => hne (hplinj h), c, hc, rfl⟩
    refine ⟨D (verts (cpf cs χ)) S1, fun R hR => ?_, fun A hA hAc hAB => ?_, fun t _ => D_D _ _ _⟩
    · -- support
      obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
      have hvR := (Finset.mem_sdiff.1 hv).2
      obtain ⟨h1, h2⟩ := hS1 _ (right_ne_zero_of_mul hne)
      obtain ⟨A, ⟨C, hC, hAC⟩, a2, a3, a4⟩ := s1 _ h1
      obtain ⟨a, A0, haA, rfl, rfl, rfl⟩ := hunplace R v A hvR a4
      have hA0c : A0.card = B.card := by rw [Finset.card_insert_of_notMem haA] at a2; omega
      refine ⟨A0, ⟨C, hC, (Finset.subset_insert _ _).trans hAC⟩, hA0c, ?_, rfl⟩
      by_contra! hbad
      obtain ⟨r, hr, d, hd, hdB, hyr⟩ := hbad
      -- the coordinate at `b` of `r` is not zero, so the sign is constant on all cofaces
      have hdb : d = b := by
        by_contra hdb
        exact hyr (a3 r (Finset.mem_insert_of_mem hr) d hd fun h => (Finset.mem_insert.1 h).elim hdb hdB)
      subst hdb
      have hcsg : csg χ r d ≠ 0 := by
        intro h0
        have := csg_sq (χ := χ) r d
        rw [h0] at this
        norm_num at this
      apply hR
      rcases lt_or_gt_of_ne (mul_ne_zero hcsg hyr) with hneg | hps
      · refine Finset.sum_eq_zero fun w hw => ?_
        have : S1 (insert w (A0.image pl)) = 0 := by
          by_contra hne'
          obtain ⟨b1, q, hq, hq2⟩ := hS1 _ hne'
          obtain ⟨A', ⟨C', hC', hAC'⟩, _, _, c4⟩ := s1 _ b1
          have hqA : q.root ∈ A' := by
            rw [c4] at hq
            obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hq
            exact ha'
          have hrA : r ∈ A' := by
            have : pl r ∈ A'.image pl := by rw [← c4]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr)
            obtain ⟨a', ha', he⟩ := Finset.mem_image.1 this
            exact hplinj he ▸ ha'
          rcases col_signed hirr hC' hE hd (y := y) (fun a ha => hy a (hCa hC' a ha)) with h | h
          · exact absurd (h r (hAC' hrA)) (not_le.2 hneg)
          · exact absurd (h _ (hAC' hqA)) (not_le.2 hq2)
        rw [this, mul_zero]
      · have h5 : D (verts (cpf cs χ)) S1 (A0.image pl) = D (verts (cpf cs χ)) S (A0.image pl) :=
          D_congr fun s hs _ => ite_eq_left ⟨pl r, hs (Finset.mem_image_of_mem _ hr), hps⟩
        rw [h5]
        exact s3 _ (by rw [Finset.card_image_of_injective _ hplinj]; omega)
    · -- the value on a placed face
      obtain ⟨C0, hC0, hAC0⟩ := hA
      obtain ⟨a, haA, ⟨C, hC, hsub⟩, haB, hab, huniq⟩ := one_coface hirr hE hy hB' (Finset.mem_insert_self b B) hC0 hAC0
        (fun r hr d hd hn => hAB r hr d hd (by rwa [hBe] at hn)) (by omega)
      have hval : D (verts (cpf cs χ)) S1 (A.image pl) = F1.sign (insert (pl a) (A.image pl)) (pl a) * S ((insert a A).image pl) := by
        have hmem : pl a ∈ verts (cpf cs χ) \ A.image pl := by
          refine Finset.mem_sdiff.2 ⟨sub_verts (hplv _ ⟨C, hC, hsub⟩) (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)), fun h => haA ?_⟩
          obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h
          exact hplinj he ▸ hc
        unfold D
        rw [Finset.sum_eq_single_of_mem _ hmem]
        · congr 1
          rw [hins]
          exact ite_eq_left ⟨pl a, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), hab⟩
        · intro v hv hne
          have : S1 (insert v (A.image pl)) = 0 := by
            by_contra hne'
            obtain ⟨b1, q, hq, hq2⟩ := hS1 _ hne'
            obtain ⟨A', hC', c2, c3, c4⟩ := s1 _ b1
            obtain ⟨a', A0, h1, rfl, rfl, h4⟩ := hunplace _ v A' (Finset.mem_sdiff.1 hv).2 c4
            have hA0 : A0 = A := Finset.image_injective hplinj h4.symm
            subst hA0
            refine hne (congrArg pl (huniq a' h1 hC' (fun d hd hdB => c3 a' (Finset.mem_insert_self _ _) d hd hdB) ?_))
            rcases Finset.mem_insert.1 hq with rfl | hq
            · exact hq2
            · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
              change 0 < csg χ r b * y r b at hq2
              rw [hAB r hr b hbE hbB, mul_zero] at hq2
              exact (lt_irrefl _ hq2).elim
          rw [this, mul_zero]
      rw [hval]
      have h1 := s2 (insert a A) ⟨C, hC, hsub⟩ (by rw [Finset.card_insert_of_notMem haA]; omega) (by
        intro q hq d hd hdB
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact haB d hd hdB
        · exact hAB q hq d hd fun h => hdB (Finset.mem_insert_of_mem h))
      have h2 : F1.sign (insert (pl a) (A.image pl)) (pl a) = 1 ∨ F1.sign (insert (pl a) (A.image pl)) (pl a) = -1 := neg_one_pow_eq_or ℤ _
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

end Lifted

end QGFan

end ModFanF

section ModFanG

/-! # R. The maximum principle for the partner elements -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The wall of `C` opposite `a`, with all that happens to the partner elements against `E` across it. -/
theorem cross_wall (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {a : I →₀ ℝ} (haC : a ∈ C)
    {p : Finset (I →₀ ℝ) → (I →₀ ℝ)} {sp : (I →₀ ℝ) → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs, (b ∈ C → G (p C) (lpt χ b) = sp b) ∧ (b ∉ C → G (p C) (lpt χ b) < sp b)) :
    ∃ C' ∈ clusters χ, ∃ r ∈ positiveRoots cs, G r (lpt χ a) ≠ 0 ∧ (∀ d ∈ C, d ≠ a → G r (lpt χ d) = 0) ∧ (∃ t : ℝ, p C - p C' = t • r ∧ 0 < t * G r (lpt χ a)) ∧
      ∀ ρ ρ' : W, Partner χ C E ρ → Partner χ C' E ρ' → ρ' = ρ ∨ ((∀ v, σ ρ' v = σ ρ v - (2 * G r (σ ρ v)) • r) ∧
        ((0 < G r (lpt χ a) ∧ ∀ b ∈ E, 0 ≤ G r (σ ρ (lpt χ b)) ∧ (col χ b + 2 ≤ col χ a → G r (σ ρ (lpt χ b)) = 0)) ∨
          (G r (lpt χ a) < 0 ∧ ∀ b ∈ E, G r (σ ρ (lpt χ b)) ≤ 0 ∧ (¬ col χ b + 2 ≤ col χ a → G r (σ ρ (lpt χ b)) = 0)))) := by
  classical
  obtain ⟨C', hC', r, hw, hi⟩ := wall_at_label hC haC
  obtain ⟨j, hj, hinc⟩ := exchange_labels hC hC' hw hi
  have hr := hw.2.2.1
  have hEa : ∀ b ∈ E, b ∈ aPos cs := fun b hb => cluster_labels hE hb
  have horth : ∀ d ∈ C, d ≠ a → G r (lpt χ d) = 0 := by
    intro d hd hne
    have hd' : d ∈ C' := by
      by_contra hn
      have : d ∈ C \ C' := Finset.mem_sdiff.2 ⟨hd, hn⟩
      rw [hi, Finset.mem_singleton] at this
      exact hne this
    rw [G_symm]
    exact hw.2.2.2 d (Finset.mem_inter.2 ⟨hd, hd'⟩)
  have hra : G r (lpt χ a) ≠ 0 := by
    intro h0
    refine F16.Glue.root_ne_zero cs hr.1 (isG_zero hirr hC fun b hb => ?_)
    rw [G_symm]
    by_cases hba : b = a
    · rw [hba]; exact h0
    · exact horth b hb hba
  refine ⟨C', hC', r, hr, hra, horth, supports_diff hirr hs hC hC' hw hi, fun ρ ρ' hρ hρ' => ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := across_for_face hirr hC hC' hE hw
  letI := Classical.decEq I
  have eu : u = ρ := HXP6JUAux.partner_unique hirr hC hE hu hρ
  have ev : v = ρ' := HXP6JUAux.partner_unique hirr hC' hE hv hρ'
  subst eu ev
  rcases huv with huv | huv
  · exact Or.inl huv
  right
  refine ⟨huv, ?_⟩
  have hGu : ∀ b ∈ E, IsG χ C b (σ u (lpt χ b)) := fun b hb d hd => hu d hd b hb
  have hGv : ∀ b ∈ E, IsG χ C' b (σ v (lpt χ b)) := fun b hb d hd => hv d hd b hb
  rcases lt_or_gt_of_ne hra with hn | hp
  · right
    refine ⟨hn, fun b hb => ?_⟩
    have hrj : 0 < G r (lpt χ j) := by
      obtain ⟨t, h1, h2⟩ := supports_diff hirr hs hC hC' hw hi
      obtain ⟨t', h1', h2'⟩ := supports_diff hirr hs hC' hC (wall_symm hC hC' hw) hj
      have h3 : (t + t') • r = 0 := by rw [add_smul, ← h1, ← h1']; abel
      have h4 : t' = -t := by
        have := (smul_eq_zero.1 h3).resolve_right (F16.Glue.root_ne_zero cs hr.1)
        linarith
      have ht : t < 0 := by
        by_contra! hn'
        have := mul_nonpos_of_nonneg_of_nonpos hn' hn.le
        linarith
      rw [h4] at h2'
      by_contra! hn'
      have := mul_nonneg_of_nonpos_of_nonpos ht.le hn'
      linarith
    have hw' := wall_symm hC hC' hw
    have he : σ u (lpt χ b) = σ v (lpt χ b) - (2 * G r (σ v (lpt χ b))) • r := by
      have h := huv (lpt χ b)
      rw [refl_eq hr h]
      conv_rhs => rw [h]
      rw [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    obtain ⟨_, h2, _, _, _, h6⟩ := flip_label hirr hC' hC hw' hj hi hrj (hEa b hb) (hGv b hb) (hGu b hb) (Or.inr he)
    have h7 := refl_eq hr he
    have h8 := h6 he
    refine ⟨by linarith, fun h => ?_⟩
    have h9 := h2 (by omega)
    rw [h9] at h7 ⊢
    linarith
  · left
    refine ⟨hp, fun b hb => ?_⟩
    have he := huv (lpt χ b)
    obtain ⟨h1, _, _, _, _, h6⟩ := flip_label hirr hC hC' hw hi hj hp (hEa b hb) (hGu b hb) (hGv b hb) (Or.inr he)
    refine ⟨h6 he, fun h => ?_⟩
    have h9 := h1 h
    have h7 := refl_eq hr he
    rw [h9] at h7
    linarith

/-- The near part of a column vector is fixed by the partner element, and the far part is rotated. -/
theorem partner_split (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {ρ : W} (hρ : Partner χ C E ρ)
    {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ} (hy : ∀ a ∈ C, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) :
    ∀ a ∈ C, σ ρ (pp χ E (y a) a) = pp χ E (y a) a ∧ σ ρ (qq χ E (y a) a) = T χ (qq χ E (y a) a) := by
  have hCa : ∀ a ∈ C, a ∈ aPos cs := fun a ha => cluster_labels hC ha
  have hEa : ∀ a ∈ E, a ∈ aPos cs := fun a ha => cluster_labels hE ha
  have hh (a) (ha : a ∈ C) : pp χ E (y a) a + qq χ E (y a) a = σ ρ⁻¹ (lpt χ a) := by
    rw [pp_add_qq]; exact isH_uniq hirr hE (hy a ha) (h_of_partner hρ ha)
  have hl (a) (ha : a ∈ C) := split_h hirr hE (hCa a ha) (hy a ha)
  -- the ordered case
  have ord : ∀ a ∈ C, ∀ a' ∈ C, col χ a' ≤ col χ a → G (pp χ E (y a) a) (qq χ E (y a') a' - T χ (qq χ E (y a') a')) = 0 := by
    intro a ha a' ha' hle
    have : qq χ E (y a') a' - T χ (qq χ E (y a') a') = ∑ c ∈ E.filter (fun d => col χ d + 2 ≤ col χ a'), y a' c • (lpt χ c - T χ (lpt χ c)) := by
      unfold qq
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_sub]
    rw [this, G_symm]
    unfold pp
    rw [map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [delta_orth hirr (hEa c c1) (hEa d d1) (by omega) (compat_of_mem hE c1 d1 (by rintro rfl; omega))]
    ring
  have all : ∀ a ∈ C, ∀ a' ∈ C, G (pp χ E (y a) a) (qq χ E (y a') a' - T χ (qq χ E (y a') a')) = 0 := by
    intro a ha a' ha'
    by_cases hle : col χ a' ≤ col χ a
    · exact ord a ha a' ha' hle
    · have h1 := ord a' ha' a ha (by omega)
      have h2 : G (pp χ E (y a) a + qq χ E (y a) a) (pp χ E (y a') a' + qq χ E (y a') a') =
          G (pp χ E (y a) a + T χ (qq χ E (y a) a)) (pp χ E (y a') a' + T χ (qq χ E (y a') a')) := by
        rw [hh a ha, hh a' ha', ← hl a ha, ← hl a' ha', F16.Glue.geometricForm_geometricRepresentation]
      simp only [map_add, map_sub, LinearMap.add_apply] at h1 h2 ⊢
      rw [G_T, G_symm (qq χ E (y a) a) (pp χ E (y a') a'), G_symm (T χ (qq χ E (y a) a)) (pp χ E (y a') a')] at h2
      linarith
  intro a ha
  have h1 : σ ρ (pp χ E (y a) a) = pp χ E (y a) a := by
    letI := Classical.decEq I
    refine HXP6JUAux.eq_of_cluster_pairings hirr hC fun b hb => ?_
    have e1 : G (lpt χ b) (σ ρ (pp χ E (y a) a)) = G (σ ρ⁻¹ (lpt χ b)) (pp χ E (y a) a) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs ρ (σ ρ⁻¹ (lpt χ b)), F16.Glue.geometricRepresentation_apply_inv_apply]
    rw [e1, ← hh b hb]
    conv_rhs => rw [hl b hb]
    have h3 := all a ha b hb
    rw [map_sub] at h3
    simp only [map_add, LinearMap.add_apply]
    rw [G_symm (qq χ E (y b) b), G_symm (T χ (qq χ E (y b) b))]
    linarith
  refine ⟨h1, ?_⟩
  have h2 : σ ρ (pp χ E (y a) a + qq χ E (y a) a) = lpt χ a := by
    rw [hh a ha]; exact F16.Glue.geometricRepresentation_apply_inv_apply cs _ _
  rw [map_add, h1] at h2
  have h3 := hl a ha
  rw [← h2] at h3
  exact add_left_cancel h3

/-- `v ↦ J v` for a partner element: `J` changes the sign of the far part. Only the relation `(1 - γ)(v - J v) = 2 (v - ... )` is needed: `w` is `J v` when `w - v` and `ρ v - v` satisfy
`(1 - γ)(w + v) = 2 (ρ v - γ v)`. -/
def IsJ (χ : Bicolouring cs) (ρ : W) (v w : I →₀ ℝ) : Prop := (w + v) - T χ (w + v) = (2 : ℝ) • (σ ρ v - T χ v)

theorem isJ_uniq {ρ : W} {v w w' : I →₀ ℝ} (h : IsJ χ ρ v w) (h' : IsJ χ ρ v w') : w = w' := by
  have h1 : (w - w') - T χ (w - w') = 0 := by
    have e : (w - w') - T χ (w - w') = ((w + v) - T χ (w + v)) - ((w' + v) - T χ (w' + v)) := by simp only [map_add, map_sub]; abel
    rw [e, h, h', sub_self]
  exact sub_eq_zero.1 (delta_inj h1)

theorem isJ_exists (hirr : IsIrreducible M) (ρ : W) (v : I →₀ ℝ) : ∃ w, IsJ χ ρ v w := by
  let N : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) := LinearMap.id - T χ
  have hN : Function.Injective N := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => delta_inj hx
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hN) ((2 : ℝ) • (σ ρ v - T χ v))
  refine ⟨z - v, ?_⟩
  unfold IsJ
  rw [sub_add_cancel]
  exact hz

theorem isJ_sum {ι : Type*} (S : Finset ι) {ρ : W} (c : ι → ℝ) (v w : ι → I →₀ ℝ) (h : ∀ i ∈ S, IsJ χ ρ (v i) (w i)) :
    IsJ χ ρ (∑ i ∈ S, c i • v i) (∑ i ∈ S, c i • w i) := by
  unfold IsJ at h ⊢
  have e1 : (∑ i ∈ S, c i • w i + ∑ i ∈ S, c i • v i) - T χ (∑ i ∈ S, c i • w i + ∑ i ∈ S, c i • v i) = ∑ i ∈ S, c i • ((w i + v i) - T χ (w i + v i)) := by
    rw [← Finset.sum_add_distrib, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, map_smul, ← smul_sub]
  have e2 : (2 : ℝ) • (σ ρ (∑ i ∈ S, c i • v i) - T χ (∑ i ∈ S, c i • v i)) = ∑ i ∈ S, c i • ((2 : ℝ) • (σ ρ (v i) - T χ (v i))) := by
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← smul_sub, smul_comm]
  rw [e1, e2]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

/-- `J` on a column vector is the unfolded vector. -/
theorem isJ_h (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {ρ : W} (hρ : Partner χ C E ρ)
    {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ} (hy : ∀ a ∈ C, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) : ∀ a ∈ C, IsJ χ ρ (σ ρ⁻¹ (lpt χ a)) (vv χ E y a) := by
  intro a ha
  obtain ⟨h1, h2⟩ := partner_split hirr hC hE hρ hy a ha
  have h3 : σ ρ⁻¹ (lpt χ a) = pp χ E (y a) a + qq χ E (y a) a := by
    rw [pp_add_qq]; exact (isH_uniq hirr hE (hy a ha) (h_of_partner hρ ha)).symm
  have h4 : vv χ E y a = pp χ E (y a) a - qq χ E (y a) a := (pp_sub_qq E (y a) a).symm
  unfold IsJ
  rw [h3, h4, map_add (σ ρ), h1, h2]
  simp only [map_add, map_sub, two_smul]
  abel

/-- `ρ J l_b` is the row vector `g_b` with the signs of the rows. -/
theorem rho_J (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {ρ : W} (hρ : Partner χ C E ρ)
    {b w : I →₀ ℝ} (hbE : b ∈ E) (hw : IsJ χ ρ (lpt χ b) w) {x : (I →₀ ℝ) → ℝ} (hx : σ ρ (lpt χ b) = ∑ i ∈ C, x i • lpt χ i) :
    σ ρ w = ∑ i ∈ C, (rs χ i b * x i) • lpt χ i := by
  classical
  have hCa : ∀ a ∈ C, a ∈ aPos cs := fun a ha => cluster_labels hC ha
  have hba := cluster_labels hE hbE
  have hg : IsG χ C b (σ ρ (lpt χ b)) := fun d hd => hρ d hd b hbE
  have hs := split_g hirr hC hba hg hx
  set A := ∑ c ∈ C.filter (fun c => col χ c ≤ col χ b + 1), x c • lpt χ c with hA
  have hNA : A - T χ A = σ ρ (lpt χ b) - T χ (lpt χ b) := by
    rw [hs, hA, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_sub]
  have hwA : w = (2 : ℝ) • A - lpt χ b := by
    refine isJ_uniq hw ?_
    unfold IsJ
    rw [sub_add_cancel, map_smul, ← smul_sub, hNA]
  -- the near part is fixed
  obtain ⟨Y, hY⟩ : ∃ y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ, ∀ a ∈ C, IsH χ E a (∑ d ∈ E, y a d • lpt χ d) := by
    choose f hf using fun a : I →₀ ℝ => expand (cs := cs) (χ := χ) hirr hE (σ ρ⁻¹ (lpt χ a))
    exact ⟨f, fun a ha => by rw [← hf a]; exact h_of_partner hρ ha⟩
  have hfix : σ ρ A = A := by
    obtain ⟨c, hc⟩ := expand (cs := cs) (χ := χ) hirr hC (σ ρ (lpt χ b))
    have hlb : lpt χ b = ∑ a ∈ C, c a • σ ρ⁻¹ (lpt χ a) := by
      have := congrArg (σ ρ⁻¹) hc
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
      rw [this]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have hJ := isJ_sum C c _ _ fun a ha => isJ_h hirr hC hE hρ hY a ha
    rw [← hlb] at hJ
    have h5 := isJ_uniq hw hJ
    have h6 : A = ∑ a ∈ C, c a • pp χ E (Y a) a := by
      have h7 : (2 : ℝ) • A = w + lpt χ b := by rw [hwA, sub_add_cancel]
      have h8 : w + lpt χ b = (2 : ℝ) • ∑ a ∈ C, c a • pp χ E (Y a) a := by
        rw [h5, hlb, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have h3 : σ ρ⁻¹ (lpt χ a) = pp χ E (Y a) a + qq χ E (Y a) a := by
          rw [pp_add_qq]; exact (isH_uniq hirr hE (hY a ha) (h_of_partner hρ ha)).symm
        have h4 : vv χ E Y a = pp χ E (Y a) a - qq χ E (Y a) a := (pp_sub_qq E (Y a) a).symm
        rw [h3, h4, ← smul_add, two_smul, ← smul_add]
        congr 1
        abel
      rw [h8] at h7
      exact smul_right_injective _ two_ne_zero h7
    rw [h6, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, (partner_split hirr hC hE hρ hY a ha).1]
  rw [hwA, map_sub, map_smul, hfix, hx, ← Finset.sum_filter_add_sum_filter_not C (fun c => col χ c ≤ col χ b + 1) (fun i => (rs χ i b * x i) • lpt χ i),
    ← Finset.sum_filter_add_sum_filter_not C (fun c => col χ c ≤ col χ b + 1) (fun i => x i • lpt χ i), ← hA]
  have e1 : ∑ i ∈ C.filter (fun c => col χ c ≤ col χ b + 1), (rs χ i b * x i) • lpt χ i = A := by
    rw [hA]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2
    unfold rs
    rw [ite_eq_right (by omega), one_mul]
  have e2 : ∑ i ∈ C.filter (fun c => ¬ col χ c ≤ col χ b + 1), (rs χ i b * x i) • lpt χ i = -∑ i ∈ C.filter (fun c => ¬ col χ c ≤ col χ b + 1), x i • lpt χ i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2
    unfold rs
    rw [ite_eq_left (by omega), neg_one_mul, neg_smul]
  rw [e1, e2, two_smul]
  abel

/-- Pairings with a wall root across which the partner element changes: `(r, ρ J v) = ± (r, ρ v)`. -/
theorem wall_J (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {ρ : W} (hρ : Partner χ C E ρ) {a r : I →₀ ℝ} (haC : a ∈ C)
    (hr : ∀ d ∈ C, d ≠ a → G r (lpt χ d) = 0) {κ : ℝ} (hκ : ∀ b ∈ E, rs χ a b * G r (σ ρ (lpt χ b)) = κ * G r (σ ρ (lpt χ b))) {v w : I →₀ ℝ} (hw : IsJ χ ρ v w) :
    G r (σ ρ w) = κ * G r (σ ρ v) := by
  classical
  obtain ⟨c, hc⟩ := expand (cs := cs) (χ := χ) hirr hE v
  choose j hj using fun b : I →₀ ℝ => isJ_exists (cs := cs) (χ := χ) hirr ρ (lpt χ b)
  have h1 := isJ_sum E c (fun b => lpt χ b) j fun b _ => hj b
  rw [← hc] at h1
  rw [isJ_uniq hw h1, hc]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨x, hx⟩ := expand (cs := cs) (χ := χ) hirr hC (σ ρ (lpt χ b))
  have pick (f : (I →₀ ℝ) → ℝ) : G r (∑ i ∈ C, f i • lpt χ i) = f a * G r (lpt χ a) := by
    rw [map_sum, Finset.sum_eq_single_of_mem a haC]
    · rw [map_smul, smul_eq_mul]
    · intro d hd hne
      rw [map_smul, hr d hd hne, smul_zero]
  have h2 := hκ b hb
  rw [rho_J hirr hC hE hρ hb (hj b) hx, pick]
  rw [hx, pick] at h2 ⊢
  linear_combination c b * h2

theorem max_principle (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) {η : I →₀ ℝ} (hη : ∀ r ∈ positiveRoots cs, 0 < G r η) {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ)
    {s : (I →₀ ℝ) → ℝ} (hs : ∀ a ∈ C, 0 ≤ s a) {ρ ρ' : W} (hρ : Partner χ C E ρ) {C' : Finset (I →₀ ℝ)} (hC' : C' ∈ clusters χ) (hρ' : Partner χ C' E ρ') :
    G (σ ρ' (∑ a ∈ C, s a • vv χ E y a)) η ≤ G (σ ρ (∑ a ∈ C, s a • vv χ E y a)) η := by
  classical
  set ξ := ∑ a ∈ C, s a • vv χ E y a with hξ
  have hCa : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  obtain ⟨p, sp, hsp⟩ := support_at_clusters hirr χ
  choose! pr hpr using fun C (hC : C ∈ clusters χ) => HXP6S3Aux.partner_exists hirr hC hE
  letI := Classical.decEq I
  have pru : ∀ {C}, C ∈ clusters χ → ∀ {ρ}, Partner χ C E ρ → pr C = ρ := fun hC _ h => HXP6JUAux.partner_unique hirr hC hE (hpr _ hC) h
  obtain ⟨C1, hC1, hmax⟩ := Finset.exists_max_image (clusters χ) (fun C => G (σ (pr C) ξ) η) ⟨C, hC⟩

  let τ := pr C1
  have hinvJ : ∃ v, IsJ χ τ v ξ := by
    obtain ⟨z, hz⟩ := isJ_exists (cs := cs) (χ := χ) hirr τ ξ
    refine ⟨z, ?_⟩

    obtain ⟨c, hc⟩ := expand (cs := cs) (χ := χ) hirr hC1 (σ τ z)
    have hz' : z = ∑ a ∈ C1, c a • σ τ⁻¹ (lpt χ a) := by
      have := congrArg (σ τ⁻¹) hc
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
      rw [this]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have hJz := isJ_sum C1 c _ _ fun a ha => isJ_h hirr hC1 hE (hpr C1 hC1) (fun a ha => hy a (hCa hC1 a ha)) a ha
    rw [← hz'] at hJz
    have hback : IsJ χ τ (∑ a ∈ C1, c a • vv χ E y a) z := by
      rw [hz']
      refine isJ_sum C1 c _ _ fun a ha => ?_
      obtain ⟨h1, h2⟩ := partner_split hirr hC1 hE (hpr C1 hC1) (y := y) (fun a ha => hy a (hCa hC1 a ha)) a ha
      have h3 : σ τ⁻¹ (lpt χ a) = pp χ E (y a) a + qq χ E (y a) a := by
        rw [pp_add_qq]; exact (isH_uniq hirr hE (hy a (hCa hC1 a ha)) (h_of_partner (hpr C1 hC1) ha)).symm
      have h4 : vv χ E y a = pp χ E (y a) a - qq χ E (y a) a := (pp_sub_qq E (y a) a).symm
      unfold IsJ
      rw [h3, h4, map_sub, h1, h2]
      simp only [map_add, map_sub, two_smul]
      abel
    -- the two preimages of `z` agree
    have h5 : ξ = ∑ a ∈ C1, c a • vv χ E y a := by
      have hlin : IsJ χ τ (ξ - ∑ a ∈ C1, c a • vv χ E y a) 0 := by
        unfold IsJ at hz hback ⊢
        rw [zero_add]
        have e : (ξ - ∑ a ∈ C1, c a • vv χ E y a) - T χ (ξ - ∑ a ∈ C1, c a • vv χ E y a) =
            ((z + ξ) - T χ (z + ξ)) - ((z + ∑ a ∈ C1, c a • vv χ E y a) - T χ (z + ∑ a ∈ C1, c a • vv χ E y a)) := by simp only [map_add, map_sub]; abel
        rw [e, hz, hback, ← smul_sub]
        congr 1
        simp only [map_sub]; abel
      -- `J u = 0` only for `u = 0`
      set u := ξ - ∑ a ∈ C1, c a • vv χ E y a with hu
      have hu0 : u = 0 := by
        obtain ⟨c2, hc2⟩ := expand (cs := cs) (χ := χ) hirr hC1 (σ τ u)
        have hu' : u = ∑ a ∈ C1, c2 a • σ τ⁻¹ (lpt χ a) := by
          have := congrArg (σ τ⁻¹) hc2
          rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
          rw [this]
          exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
        have hJu := isJ_sum C1 c2 _ _ fun a ha => isJ_h hirr hC1 hE (hpr C1 hC1) (fun a ha => hy a (hCa hC1 a ha)) a ha
        rw [← hu'] at hJu
        have h6 := isJ_uniq hlin hJu
        by_contra hne
        have hx0 : ∑ a ∈ C1, c2 a • lpt χ a ≠ 0 := by
          rw [← hc2]
          intro h0
          apply hne
          have := congrArg (σ τ⁻¹) h0
          rwa [F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at this
        have h7 := unfold_pos hirr hC1 hE (y := y) (fun a ha => hy a (hCa hC1 a ha)) c2 hx0
        have h8 : ∑ a ∈ C1, c2 a • ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d = 0 := h6.symm
        rw [h8, map_zero, sub_zero, map_zero] at h7
        exact lt_irrefl _ h7
      exact sub_eq_zero.1 hu0
    rw [h5]
    exact hJz
  obtain ⟨v, hv⟩ := hinvJ
  let x := σ τ v
  -- among the clusters with the same element take one with the largest support value at `x`
  obtain ⟨C2, hC2', hmax2⟩ := Finset.exists_max_image ((clusters χ).filter fun C => pr C = τ) (fun C => G (p C) x) ⟨C1, Finset.mem_filter.2 ⟨hC1, rfl⟩⟩
  obtain ⟨hC2, hpr2⟩ := Finset.mem_filter.1 hC2'
  have hP2 : Partner χ C2 E τ := hpr2 ▸ hpr C2 hC2
  obtain ⟨c, hc⟩ := expand (cs := cs) (χ := χ) hirr hC2 x
  have hcpos : ∀ a ∈ C2, 0 ≤ c a := by
    intro a ha
    by_contra! hneg
    obtain ⟨C3, hC3, r, hr, hra, hrC, ⟨t, ht1, ht2⟩, hcr⟩ := cross_wall hirr hC2 hE ha hsp
    have hrx : G r x = c a * G r (lpt χ a) := by
      rw [hc, map_sum, Finset.sum_eq_single_of_mem a ha]
      · rw [map_smul, smul_eq_mul]
      · intro d hd hne
        rw [map_smul, hrC d hd hne, smul_zero]
    rcases hcr τ (pr C3) hP2 (hpr C3 hC3) with he | ⟨hrefl, hsgn⟩
    · -- the same element: the support value grows
      have h4 : G (p C2 - p C3) x = t * (c a * G r (lpt χ a)) := by rw [ht1, map_smul, LinearMap.smul_apply, smul_eq_mul, hrx]
      have h5 := hmax2 C3 (Finset.mem_filter.2 ⟨hC3, he⟩)
      rw [map_sub, LinearMap.sub_apply] at h4
      have h6 := mul_neg_of_neg_of_pos hneg ht2
      linarith
    · -- a new element: the height grows
      have h5 := hmax C3 hC3
      have h6 : G (σ (pr C3) ξ) η = G (σ τ ξ) η - 2 * G r (σ τ ξ) * G r η := by
        rw [hrefl]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      have h7 : G r (σ τ ξ) < 0 := by
        rcases hsgn with ⟨hp, hb⟩ | ⟨hn, hb⟩
        · have := wall_J hirr hC2 hE hP2 ha hrC (κ := 1) (fun b hbE => by
            unfold rs
            split
            · rename_i h; rw [(hb b hbE).2 h]; ring
            · ring) hv
          rw [this, one_mul]
          change G r x < 0
          rw [hrx]
          exact mul_neg_of_neg_of_pos hneg hp
        · have := wall_J hirr hC2 hE hP2 ha hrC (κ := -1) (fun b hbE => by
            unfold rs
            split
            · ring
            · rename_i h; rw [(hb b hbE).2 h]; ring) hv
          rw [this]
          change -1 * G r x < 0
          rw [hrx]
          have := mul_pos_of_neg_of_neg hneg hn
          linarith
      change G (σ (pr C3) ξ) η ≤ G (σ τ ξ) η at h5
      have h8 := mul_neg_of_neg_of_pos h7 (hη r hr)
      nlinarith

  have hv2 : v = ∑ a ∈ C2, c a • σ τ⁻¹ (lpt χ a) := by
    have := congrArg (σ τ⁻¹) hc
    simp only [x] at this
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hξ2 : ξ = ∑ a ∈ C2, c a • vv χ E y a := by
    have hJ := isJ_sum C2 c _ _ fun a ha => isJ_h hirr hC2 hE hP2 (fun a ha => hy a (hCa hC2 a ha)) a ha
    rw [← hv2] at hJ
    exact isJ_uniq hv hJ
  have hpt := (unfold_facts hirr hE hy).2 C hC C2 hC2 s c hs hcpos (hξ.symm.trans hξ2)
  -- the two elements agree on `ξ`
  have hww : ∀ {C}, C ∈ clusters χ → ∀ {ρ}, Partner χ C E ρ → ∀ s : (I →₀ ℝ) → ℝ, σ ρ (∑ a ∈ C, s a • vv χ E y a) = ∑ a ∈ C, s a • (pp χ E (y a) a - T χ (qq χ E (y a) a)) := by
    intro C hC ρ hρ s
    rw [map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h1, h2⟩ := partner_split hirr hC hE hρ (y := y) (fun a ha => hy a (hCa hC a ha)) a ha
    have h4 : vv χ E y a = pp χ E (y a) a - qq χ E (y a) a := (pp_sub_qq E (y a) a).symm
    rw [map_smul, h4, map_sub, h1, h2]
  have a1 := cone_uniq hirr hC hC2 hs hcpos hpt
  have a2 := cone_uniq hirr hC2 hC hcpos hs hpt.symm
  have hagree : σ ρ ξ = σ τ ξ := by
    have e1 : σ ρ ξ = ∑ a ∈ C, s a • (pp χ E (y a) a - T χ (qq χ E (y a) a)) := by rw [hξ]; exact hww hC hρ s
    have e2 : σ τ ξ = ∑ a ∈ C2, c a • (pp χ E (y a) a - T χ (qq χ E (y a) a)) := by rw [hξ2]; exact hww hC2 hP2 c
    rw [e1, e2]
    have b1 : ∑ a ∈ C ∩ C2, s a • (pp χ E (y a) a - T χ (qq χ E (y a) a)) = ∑ a ∈ C, s a • (pp χ E (y a) a - T χ (qq χ E (y a) a)) := by
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hn => ?_
      have : s a = 0 := by by_contra hne; exact hn (Finset.mem_inter.2 ⟨ha, (a1 a ha hne).1⟩)
      rw [this, zero_smul]
    have b2 : ∑ a ∈ C ∩ C2, c a • (pp χ E (y a) a - T χ (qq χ E (y a) a)) = ∑ a ∈ C2, c a • (pp χ E (y a) a - T χ (qq χ E (y a) a)) := by
      refine Finset.sum_subset Finset.inter_subset_right fun a ha hn => ?_
      have : c a = 0 := by by_contra hne; exact hn (Finset.mem_inter.2 ⟨(a2 a ha hne).1, ha⟩)
      rw [this, zero_smul]
    rw [← b1, ← b2]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_inter.1 ha
    by_cases h0 : s a = 0
    · by_cases h0' : c a = 0
      · rw [h0, h0']
      · rw [(a2 a h3 h0').2]
    · rw [(a1 a h2 h0).2]
  rw [hagree, ← pru hC' hρ']
  exact hmax C' hC'

theorem dominance (hirr : IsIrreducible M) {E C0 C' : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) (hC0 : C0 ∈ clusters χ) (hC' : C' ∈ clusters χ) {η : I →₀ ℝ}
    (hη : ∀ r ∈ positiveRoots cs, 0 < G r η) {ρ₀ ρ' : W} (hρ₀ : Partner χ C0 E ρ₀) (hρ' : Partner χ C' E ρ') {t : (I →₀ ℝ) → ℝ} (ht : ∀ b ∈ E, 0 ≤ t b)
    {w : I →₀ ℝ} (hw : IsJ χ ρ₀ (∑ b ∈ E, t b • lpt χ b) w) : G (σ ρ' w) η ≤ G (σ ρ₀ w) η := by
  classical
  have hCa : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  obtain ⟨p, sp, hsp⟩ := support_at_clusters hirr χ
  choose! pr hpr using fun C (hC : C ∈ clusters χ) => HXP6S3Aux.partner_exists hirr hC hE
  letI := Classical.decEq I
  have pr0 : pr C0 = ρ₀ := HXP6JUAux.partner_unique hirr hC0 hE (hpr _ hC0) hρ₀
  obtain ⟨Y, hY⟩ : ∃ y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ, ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d) := by
    have : ∀ a : I →₀ ℝ, ∃ f : (I →₀ ℝ) → ℝ, a ∈ aPos cs → IsH χ E a (∑ d ∈ E, f d • lpt χ d) := by
      intro a
      by_cases ha : a ∈ aPos cs
      · obtain ⟨C, hC, hsub⟩ := extend_face (χ := χ) (S := {a}) ((F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ha, by
          intro x hx y hy hne
          rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hne
          exact (hne rfl).elim⟩)
        obtain ⟨f, hf⟩ := expand (cs := cs) (χ := χ) hirr hE (σ (pr C)⁻¹ (lpt χ a))
        exact ⟨f, fun _ => by rw [← hf]; exact h_of_partner (hpr C hC) (hsub (Finset.mem_singleton_self a))⟩
      · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
    choose f hf using this
    exact ⟨f, hf⟩
  set v := ∑ b ∈ E, t b • lpt χ b with hv
  let x := σ ρ₀ v
  obtain ⟨C, hCm, hmax⟩ := Finset.exists_max_image ((clusters χ).filter fun C => pr C = ρ₀) (fun C => G (p C) x) ⟨C0, Finset.mem_filter.2 ⟨hC0, pr0⟩⟩
  obtain ⟨hC, hprC⟩ := Finset.mem_filter.1 hCm
  have hP : Partner χ C E ρ₀ := hprC ▸ hpr C hC
  obtain ⟨c, hc⟩ := expand (cs := cs) (χ := χ) hirr hC x
  have hcpos : ∀ a ∈ C, 0 ≤ c a := by
    intro a ha
    by_contra! hneg
    obtain ⟨C3, hC3, r, hr, hra, hrC, ⟨q, hq1, hq2⟩, hcr⟩ := cross_wall hirr hC hE ha hsp
    have hrx : G r x = c a * G r (lpt χ a) := by
      rw [hc, map_sum, Finset.sum_eq_single_of_mem a ha]
      · rw [map_smul, smul_eq_mul]
      · intro d hd hne
        rw [map_smul, hrC d hd hne, smul_zero]
    have hrx' : G r x = ∑ b ∈ E, t b * G r (σ ρ₀ (lpt χ b)) := by
      simp only [x, hv, map_sum, map_smul, smul_eq_mul]
    rcases hcr ρ₀ (pr C3) hP (hpr C3 hC3) with he | ⟨_, hsgn⟩
    · have h4 : G (p C - p C3) x = q * (c a * G r (lpt χ a)) := by rw [hq1, map_smul, LinearMap.smul_apply, smul_eq_mul, hrx]
      have h5 := hmax C3 (Finset.mem_filter.2 ⟨hC3, he⟩)
      rw [map_sub, LinearMap.sub_apply] at h4
      have h6 := mul_neg_of_neg_of_pos hneg hq2
      linarith
    · rcases hsgn with ⟨hp, hb⟩ | ⟨hn, hb⟩
      · have h1 : 0 ≤ G r x := by rw [hrx']; exact Finset.sum_nonneg fun b hbE => mul_nonneg (ht b hbE) (hb b hbE).1
        rw [hrx] at h1
        exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos hneg hp))
      · have h1 : G r x ≤ 0 := by rw [hrx']; exact Finset.sum_nonpos fun b hbE => mul_nonpos_of_nonneg_of_nonpos (ht b hbE) (hb b hbE).1
        rw [hrx] at h1
        exact absurd h1 (not_le.2 (mul_pos_of_neg_of_neg hneg hn))
  have hv2 : v = ∑ a ∈ C, c a • σ ρ₀⁻¹ (lpt χ a) := by
    have := congrArg (σ ρ₀⁻¹) hc
    simp only [x] at this
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hw2 : w = ∑ a ∈ C, c a • vv χ E Y a := by
    have hJ := isJ_sum C c _ _ fun a ha => isJ_h hirr hC hE hP (fun a ha => hY a (hCa hC a ha)) a ha
    rw [← hv2] at hJ
    exact isJ_uniq hw hJ
  rw [hw2]
  exact max_principle hirr hE hY hη hC hcpos hP hC' hρ'

end Lifted

end QGFan

end ModFanG

section ModFanH

/-! # S. First clusters, residual dominance, ties -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- A numbering of the labels that refines the columns. -/
def IsNb (χ : Bicolouring cs) (nb : (I →₀ ℝ) → ℕ) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, nb a = nb b → a = b) ∧ ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, col χ a < col χ b → nb a < nb b

theorem exists_nb (χ : Bicolouring cs) : ∃ nb, IsNb χ nb := by
  classical
  let e := (aPos cs).equivFin
  let ix : (I →₀ ℝ) → ℕ := fun a => if h : a ∈ aPos cs then (e ⟨a, h⟩).1 else 0
  have hix : ∀ a ∈ aPos cs, ix a < (aPos cs).card := fun a ha => by simp only [ix]; rw [dite_eq_left ha]; exact (e ⟨a, ha⟩).2
  have hlt : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, col χ a < col χ b → col χ a * (aPos cs).card + ix a < col χ b * (aPos cs).card + ix b := by
    intro a ha b _ h
    have h1 := hix a ha
    have h2 := Nat.mul_le_mul_right (aPos cs).card (show col χ a + 1 ≤ col χ b from h)
    rw [Nat.add_mul, one_mul] at h2
    omega
  refine ⟨fun a => col χ a * (aPos cs).card + ix a, fun a ha b hb h => ?_, hlt⟩
  dsimp only at h
  have hc : col χ a = col χ b := by
    rcases lt_trichotomy (col χ a) (col χ b) with h1 | h1 | h1
    · have := hlt a ha b hb h1; omega
    · exact h1
    · have := hlt b hb a ha h1; omega
  rw [hc] at h
  have h2 : ix a = ix b := by omega
  simp only [ix] at h2
  rw [dite_eq_left ha, dite_eq_left hb] at h2
  exact congrArg Subtype.val (e.injective (Fin.ext h2))

/-- The place of a cluster in the lexicographic order: the largest is the first cluster. -/
noncomputable def ky (nb : (I →₀ ℝ) → ℕ) (C : Finset (I →₀ ℝ)) : Colex (Finset ℕᵒᵈ) := toColex (C.image fun a => OrderDual.toDual (nb a))

theorem ky_diff {nb : (I →₀ ℝ) → ℕ} (hnb : IsNb χ nb) {C C' : Finset (I →₀ ℝ)} (hC : C ⊆ aPos cs) (hC' : C' ⊆ aPos cs) (h : ky nb C' < ky nb C) :
    ∃ k ∈ C, k ∉ C' ∧ ∀ y ∈ aPos cs, nb y < nb k → (y ∈ C ↔ y ∈ C') := by
  classical
  have mem {S : Finset (I →₀ ℝ)} (hS : S ⊆ aPos cs) {a : I →₀ ℝ} (ha : a ∈ aPos cs) : OrderDual.toDual (nb a) ∈ S.image (fun a => OrderDual.toDual (nb a)) ↔ a ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, he⟩
      exact hnb.1 b (hS hb) a ha he ▸ hb
    · exact fun h => ⟨a, h, rfl⟩
  obtain ⟨q, hq, hq', hall⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.1 h
  obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.1 hq
  have hk1' : k1 ∉ C' := fun h => hq' ((mem hC' (hC hk1)).2 h)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (C \ C') nb ⟨k1, Finset.mem_sdiff.2 ⟨hk1, hk1'⟩⟩
  obtain ⟨k2, k3⟩ := Finset.mem_sdiff.1 hk
  refine ⟨k, k2, k3, fun y hy hlt => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hn
    exact absurd (hmin y (Finset.mem_sdiff.2 ⟨h, hn⟩)) (not_le.2 hlt)
  · by_contra hn
    have h1 := hall _ ((mem hC' hy).2 h) fun h' => hn ((mem hC hy).1 h')
    have h2 : nb k1 < nb y := h1
    have h3 := hmin k1 (Finset.mem_sdiff.2 ⟨hk1, hk1'⟩)
    omega

theorem ky_lt {nb : (I →₀ ℝ) → ℕ} (hnb : IsNb χ nb) {C C' : Finset (I →₀ ℝ)} (hC : C ⊆ aPos cs) (hC' : C' ⊆ aPos cs) {k : I →₀ ℝ} (hk : k ∈ C) (hk' : k ∉ C')
    (h : ∀ y ∈ C', y ∉ C → nb k < nb y) : ky nb C' < ky nb C := by
  classical
  refine Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.2 ⟨OrderDual.toDual (nb k), Finset.mem_image_of_mem _ hk, fun hm => ?_, fun q hq hq' => ?_⟩
  · obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hm
    exact hk' (hnb.1 b (hC' hb) k (hC hk) he ▸ hb)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    exact h y hy fun h' => hq' (Finset.mem_image_of_mem _ h')

theorem ky_inj {nb : (I →₀ ℝ) → ℕ} (hnb : IsNb χ nb) {C C' : Finset (I →₀ ℝ)} (hC : C ⊆ aPos cs) (hC' : C' ⊆ aPos cs) (h : ky nb C = ky nb C') : C = C' := by
  classical
  have h1 : C.image (fun a => OrderDual.toDual (nb a)) = C'.image (fun a => OrderDual.toDual (nb a)) := toColex.injective h
  have half : ∀ {S S' : Finset (I →₀ ℝ)}, S ⊆ aPos cs → S' ⊆ aPos cs → S.image (fun a => OrderDual.toDual (nb a)) = S'.image (fun a => OrderDual.toDual (nb a)) → S ⊆ S' := by
    intro S S' hS hS' h a ha
    have : OrderDual.toDual (nb a) ∈ S'.image (fun a => OrderDual.toDual (nb a)) := h ▸ Finset.mem_image_of_mem _ ha
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 this
    exact hnb.1 b (hS' hb) a (hS ha) he ▸ hb
  exact Finset.Subset.antisymm (half hC hC' h1) (half hC' hC h1.symm)

/-- `x` is a free label of `C`: its wall has a positive root that is positive on `l_x`. -/
def Free (χ : Bicolouring cs) (C : Finset (I →₀ ℝ)) (x : I →₀ ℝ) : Prop := ∃ r ∈ positiveRoots cs, 0 < G r (lpt χ x) ∧ ∀ d ∈ C, d ≠ x → G r (lpt χ d) = 0

/-- Then `r = l_k - g_k(C')` is orthogonal to the other weights of `C`, it is
nonnegative, and it is positive on `l_k`. -/
theorem first_root (hirr : IsIrreducible M) {nb : (I →₀ ℝ) → ℕ} (hnb : IsNb χ nb) {C C' : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) {k : I →₀ ℝ}
    (hk : k ∈ C) (hk' : k ∉ C') (hag : ∀ y ∈ aPos cs, nb y < nb k → (y ∈ C ↔ y ∈ C')) {g : I →₀ ℝ} (hg : IsG χ C' k g) :
    (∀ y ∈ C, y ≠ k → G (lpt χ k - g) (lpt χ y) = 0) ∧ 0 < G (lpt χ k - g) (lpt χ k) ∧ (∀ i, 0 ≤ (lpt χ k - g) i) ∧
      (∀ a ∈ C', col χ k ≤ col χ a → G (lpt χ k - g) (lpt χ a) = G (lpt χ k - T χ (lpt χ k)) (lpt χ a)) ∧
      ∀ b ∈ aPos cs, ∀ gb, IsG χ C' b gb → (col χ b + 2 ≤ col χ k → 0 ≤ G (lpt χ k - g) gb) ∧ (¬ col χ b + 2 ≤ col χ k → G (lpt χ k - g) gb ≤ 0) := by
  classical
  have hCa : ∀ a ∈ C, a ∈ aPos cs := fun a ha => cluster_labels hC ha
  have hCa' : ∀ a ∈ C', a ∈ aPos cs := fun a ha => cluster_labels hC' ha
  have hka := hCa k hk
  obtain ⟨x, hx⟩ := expand (cs := cs) (χ := χ) hirr hC' g
  have hs := split_g hirr hC' hka hg hx
  have hback : ∀ c ∈ C', col χ c < col χ k → c ∈ C := fun c hc h => (hag c (hCa' c hc) (hnb.2 c (hCa' c hc) k hka h)).2 hc
  -- only the earlier columns contribute
  have hx1 : ∀ c ∈ C', col χ c = col χ k + 1 → x c = 0 := fun c hc h => near_zero hirr hC' hc hka h (hx ▸ hg)
  have hx0 : ∀ c ∈ C', col χ c = col χ k → x c = 0 := by
    intro c hc h
    have hck : k ≠ c := fun h => hk' (h ▸ hc)
    have h1 : G (g - T χ (lpt χ k)) (lpt χ c) = 0 := by
      rw [map_sub, LinearMap.sub_apply, G_symm g, hg c hc, beta_near hirr hka (hCa' c hc) (by omega)]
      have := delta_orth (χ := χ) hirr hka (hCa' c hc) h.ge (compat_of_near (χ := χ) hirr hka (hCa' c hc) hck h.ge (by omega))
      rwa [map_sub, LinearMap.sub_apply] at this
    rw [hs, map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem c (Finset.mem_filter.2 ⟨hc, by omega⟩)] at h1
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right (delta_pos (lpt_ne hirr (hCa' c hc))).ne'
    · intro d hd hne
      obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
      by_cases hd1 : col χ d = col χ k + 1
      · rw [hx1 d d1 hd1, zero_smul, map_zero, LinearMap.zero_apply]
      · rw [map_smul, LinearMap.smul_apply, delta_orth hirr (hCa' d d1) (hCa' c hc) (by omega) (compat_of_mem hC' d1 hc hne), smul_zero]
  have hr : lpt χ k - g = (lpt χ k - T χ (lpt χ k)) - ∑ c ∈ C'.filter (fun c => col χ c < col χ k), x c • (lpt χ c - T χ (lpt χ c)) := by
    have h1 : ∑ c ∈ C'.filter (fun c => col χ c ≤ col χ k + 1), x c • (lpt χ c - T χ (lpt χ c)) = ∑ c ∈ C'.filter (fun c => col χ c < col χ k), x c • (lpt χ c - T χ (lpt χ c)) := by
      symm
      refine Finset.sum_subset (fun c hc => ?_) fun c hc hn => ?_
      · obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_filter.2 ⟨c1, by omega⟩
      · obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
        have c3 : ¬ col χ c < col χ k := fun h => hn (Finset.mem_filter.2 ⟨c1, h⟩)
        have : x c = 0 := by
          by_cases h : col χ c = col χ k
          · exact hx0 c c1 h
          · exact hx1 c c1 (by omega)
        rw [this, zero_smul]
    rw [← h1, ← hs]
    abel
  -- the pairing of the sum with a later label that is compatible with the earlier ones
  have hsum0 : ∀ v ∈ aPos cs, (∀ c ∈ C', col χ c < col χ k → c ≠ v → Compat χ c v) → col χ k ≤ col χ v →
      G (∑ c ∈ C'.filter (fun c => col χ c < col χ k), x c • (lpt χ c - T χ (lpt χ c))) (lpt χ v) = 0 := by
    intro v hv hcomp hle
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    have hcv : c ≠ v := by rintro rfl; omega
    rw [map_smul, LinearMap.smul_apply, delta_orth hirr (hCa' c c1) hv (by omega) (hcomp c c1 c2 hcv), smul_zero]
  have hkk : 0 < G (lpt χ k - g) (lpt χ k) := by
    rw [hr, map_sub, LinearMap.sub_apply, hsum0 k hka (fun c hc hlt hne => compat_of_mem hC (hback c hc hlt) hk hne) le_rfl, sub_zero]
    exact delta_pos (lpt_ne hirr hka)
  refine ⟨fun y hy hne => ?_, hkk, fun i => sub_nonneg.2 (g_le_label hirr hC' hka hg i), fun a ha hle => ?_, fun b hb gb hgb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases hlt : col χ y < col χ k
    · have hyC' : y ∈ C' := (hag y (hCa y hy) (hnb.2 y (hCa y hy) k hka hlt)).1 hy
      rw [map_sub, LinearMap.sub_apply, G_symm g, hg y hyC', beta_near hirr hka (hCa y hy) (by omega), sub_self]
    · rw [hr, map_sub, LinearMap.sub_apply, hsum0 y (hCa y hy) (fun c hc hlt' hne' => compat_of_mem hC (hback c hc hlt') hy hne') (by omega), sub_zero]
      exact delta_orth hirr hka (hCa y hy) (by omega) (compat_of_mem hC hk hy hne.symm)
  · rw [hr, map_sub, LinearMap.sub_apply, hsum0 a (hCa' a ha) (fun c hc _ hne => compat_of_mem hC' hc ha hne) hle, sub_zero]
  · -- an earlier column label
    obtain ⟨z, hz⟩ := expand (cs := cs) (χ := χ) hirr hC' gb
    have hsb := split_g hirr hC' hb hgb hz
    have h1 : G gb (lpt χ k) = G (T χ (lpt χ b)) (lpt χ k) := by
      have h2 : G (gb - T χ (lpt χ b)) (lpt χ k) = 0 := by
        rw [hsb, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun c hc => ?_
        obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
        have hcC := hback c c1 (by omega)
        rw [map_smul, LinearMap.smul_apply, delta_orth hirr (hCa' c c1) hka (by omega) (compat_of_mem hC hcC hk (by rintro rfl; omega)), smul_zero]
      rw [map_sub, LinearMap.sub_apply] at h2
      linarith
    have hkt : ¬ SUP1.Terminal χ k := by
      intro ht
      have h4 : lpt χ k - g = 0 := isG_zero hirr hC' fun d hd => by rw [G_symm, sub_pairing hirr hC' hka hg hd, ite_eq_left ht]
      rw [h4, map_zero, LinearMap.zero_apply] at hkk
      exact lt_irrefl _ hkk
    have hkc := (terminal_iff hirr hka).not.mp hkt
    have h2 := (gramBounds hirr C' hC' b hb k hka h (by omega) gb g hgb hg).2
    rw [rot_eq hirr hb (by omega)] at h2
    rw [map_sub, LinearMap.sub_apply, G_symm (lpt χ k), h1, G_symm g gb]
    linarith
  · have h1 := support_pairing hirr hC' hb hka hgb
    rw [beta_near hirr hb hka (by omega)] at h1
    rw [map_sub, LinearMap.sub_apply, G_symm (lpt χ k), G_symm g gb]
    by_cases hbk : b = k
    · subst hbk
      have e := isG_uniq hirr hC' hgb hg
      subst e
      obtain ⟨g', hg', hn⟩ := exists_isG hirr hC' hb
      rw [← isG_uniq hirr hC' hg hg'] at hn
      linarith
    · have h2 := gram_lower hirr hC' hb hka hbk hgb hg
      linarith

/-- A nonnegative vector with nonpositive pairings with the weights of a cluster, zero at the labels that are not free, is zero. -/
theorem free_zero (hirr : IsIrreducible M) {C f : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hf : ∀ x ∈ C, x ∉ f → Free χ C x) {v : I →₀ ℝ} (hv0 : ∀ i, 0 ≤ v i)
    (hvf : ∀ x ∈ C, x ∈ f → G v (lpt χ x) = 0) (hvn : ∀ x ∈ C, G v (lpt χ x) ≤ 0) : v = 0 := by
  classical
  choose! r hr1 hr2 hr3 using hf
  let S := C.filter fun x => x ∉ f
  let m : (I →₀ ℝ) → ℝ := fun x => G v (lpt χ x) / G (r x) (lpt χ x)
  have hsum : v = ∑ x ∈ S, m x • r x := by
    refine sub_eq_zero.1 (isG_zero hirr hC fun b hb => ?_)
    rw [G_symm, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
    by_cases hbf : b ∈ f
    · rw [hvf b hb hbf, Finset.sum_eq_zero, sub_zero]
      intro x hx
      obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      rw [map_smul, LinearMap.smul_apply, hr3 x x1 x2 b hb (fun h => x2 (h ▸ hbf)), smul_zero]
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.2 ⟨hb, hbf⟩)]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hr2 b hb hbf).ne', sub_self]
      · intro x hx hne
        obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
        rw [map_smul, LinearMap.smul_apply, hr3 x x1 x2 b hb hne.symm, smul_zero]
  ext i
  refine le_antisymm ?_ (hv0 i)
  rw [hsum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonpos fun x hx => ?_
  obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (hvn x x1) (hr2 x x1 x2).le) ((hr1 x x1 x2).2 i)

theorem first_of_free (hirr : IsIrreducible M) {nb : (I →₀ ℝ) → ℕ} (hnb : IsNb χ nb) {C f : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hfC : f ⊆ C)
    (hf : ∀ x ∈ C, x ∉ f → Free χ C x) : ∀ E ∈ clusters χ, f ⊆ E → E ≠ C → ky nb E < ky nb C := by
  intro E hE hfE hne
  have hCa : C ⊆ aPos cs := cluster_labels hC
  have hEa : E ⊆ aPos cs := cluster_labels hE
  by_contra! hle
  have hlt : ky nb C < ky nb E := lt_of_le_of_ne hle fun h => hne (ky_inj hnb hCa hEa h).symm
  obtain ⟨k, k1, k2, k3⟩ := ky_diff hnb hEa hCa hlt
  obtain ⟨g, hg, _⟩ := exists_isG hirr hC (hEa k1)
  obtain ⟨h1, h2, h3, -⟩ := first_root hirr hnb hE hC k1 k2 k3 hg
  have h4 : lpt χ k - g = 0 := by
    refine free_zero hirr hC hf h3 (fun x hx hxf => h1 x (hfE hxf) fun h => k2 (h ▸ hx)) fun x hx => ?_
    rw [sub_pairing hirr hC (hEa k1) hg hx]
    split
    · exact le_rfl
    · exact min_le_left _ _
  rw [h4, map_zero, LinearMap.zero_apply] at h2
  exact lt_irrefl _ h2

/-- The converse: outside `f` the first cluster over `f` has free labels only. -/
theorem free_of_first (hirr : IsIrreducible M) {nb : (I →₀ ℝ) → ℕ} (hnb : IsNb χ nb) {C f : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hfC : f ⊆ C)
    (hmax : ∀ E ∈ clusters χ, f ⊆ E → ky nb E ≤ ky nb C) : ∀ x ∈ C, x ∉ f → Free χ C x := by
  classical
  intro x hx hxf
  obtain ⟨C', hC', r, hw, hi⟩ := wall_at_label hC hx
  obtain ⟨j, hj, hinc⟩ := exchange_labels hC hC' hw hi
  have hr := hw.2.2.1
  have hsub : ∀ d ∈ C, d ≠ x → d ∈ C' := by
    intro d hd hne
    by_contra hn
    have : d ∈ C \ C' := Finset.mem_sdiff.2 ⟨hd, hn⟩
    rw [hi, Finset.mem_singleton] at this
    exact hne this
  have horth : ∀ d ∈ C, d ≠ x → G r (lpt χ d) = 0 := fun d hd hne => by rw [G_symm]; exact hw.2.2.2 d (Finset.mem_inter.2 ⟨hd, hsub d hd hne⟩)
  refine ⟨r, hr, ?_, horth⟩
  by_contra! hle
  have hne0 : G r (lpt χ x) ≠ 0 := by
    intro h0
    refine F16.Glue.root_ne_zero cs hr.1 (isG_zero hirr hC fun b hb => ?_)
    rw [G_symm]
    by_cases hba : b = x
    · rw [hba]; exact h0
    · exact horth b hb hba
  have hneg : G r (lpt χ x) < 0 := lt_of_le_of_ne hle hne0
  obtain ⟨p, sp, hsp⟩ := support_at_clusters hirr χ
  have hrj : 0 < G r (lpt χ j) := by
    obtain ⟨t, h1, h2⟩ := supports_diff hirr hsp hC hC' hw hi
    obtain ⟨t', h1', h2'⟩ := supports_diff hirr hsp hC' hC (wall_symm hC hC' hw) hj
    have h3 : (t + t') • r = 0 := by rw [add_smul, ← h1, ← h1']; abel
    have h4 : t' = -t := by
      have := (smul_eq_zero.1 h3).resolve_right (F16.Glue.root_ne_zero cs hr.1)
      linarith
    have ht : t < 0 := by
      by_contra! hn'
      have := mul_nonpos_of_nonneg_of_nonpos hn' hneg.le
      linarith
    rw [h4] at h2'
    by_contra! hn'
    have := mul_nonneg_of_nonpos_of_nonpos ht.le hn'
    linarith
  obtain ⟨hjC', hjC⟩ := Finset.mem_sdiff.1 (hj.symm ▸ Finset.mem_singleton_self j : j ∈ C' \ C)
  have hcol := (flip_data hirr hC' hC (wall_symm hC hC' hw) hj hi hrj).2.2.1
  have h5 := hmax C' hC' fun d hd => hsub d (hfC hd) fun h => hxf (h ▸ hd)
  refine absurd (ky_lt hnb (cluster_labels hC') (cluster_labels hC) hjC' hjC fun y hy hyC' => ?_) (not_lt.2 h5)
  have hyx : y = x := by
    by_contra hne
    exact hyC' (hsub y hy hne)
  rw [hyx]
  exact hnb.2 j (cluster_labels hC' hjC') x (cluster_labels hC hx) (by omega)

/-- a positive root that is orthogonal to the weights of `f` pairs nonnegatively with all weights of the first cluster over `f`. -/
theorem residual_pos (hirr : IsIrreducible M) {C f : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hf : ∀ x ∈ C, x ∉ f → Free χ C x) {r : I →₀ ℝ} (hr : r ∈ positiveRoots cs)
    (hrf : ∀ x ∈ C, x ∈ f → G r (lpt χ x) = 0) : ∀ x ∈ C, 0 ≤ G r (lpt χ x) := by
  classical
  let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
  let b := σ (χ.prod false) r
  have hbr : σ (χ.prod false) b = r := by
    simp only [b]
    rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]
  have hrQ : HXRF.IsPosRoot Q r := hr
  -- `b` is a label that is not terminal
  have hb : b ∈ aPos cs ∧ ¬ SUP1.Terminal χ b := by
    by_cases h : ∃ j, χ.colour j = false ∧ r = simpleRoot j
    · obtain ⟨j, hj, he⟩ := h
      have h1 : b = -simpleRoot j := by simp only [b]; rw [he]; exact HXFUSS.col_simple Q hj
      rw [h1]
      refine ⟨F44.Vert.neg_simpleRoot_mem_aPos cs j, ?_⟩
      rintro (⟨i, _, h2⟩ | ⟨i, hi, h2⟩)
      · refine HXFUSS.neg_not_pos Q j ?_
        rw [h2]; exact HXFUSS.simple_pos Q i
      · have : j = i := HXFUSS.simple_inj Q (neg_injective h2)
        rw [← this, hj] at hi
        exact absurd hi (by simp)
    · have h1 : HXRF.IsPosRoot Q b := HXFUSS.col_pos Q hrQ fun j hj he => h ⟨j, hj, he⟩
      refine ⟨(F16.CpfApi.mem_aPos cs b).2 (Or.inl h1), ?_⟩
      rintro (⟨i, hi, h2⟩ | ⟨i, hi, h2⟩)
      · have h3 : r = -simpleRoot i := by rw [← hbr, h2]; exact HXFUSS.col_simple Q hi
        exact HXFUSS.neg_not_pos Q i (h3 ▸ hrQ)
      · exact HXFUSS.neg_not_pos Q i (h2 ▸ h1)
  obtain ⟨g, hg, _⟩ := exists_isG hirr hC hb.1
  have hp : ∀ x ∈ C, G (lpt χ b - g) (lpt χ x) = min 0 (G r (lpt χ x)) := by
    intro x hx
    rw [sub_pairing hirr hC hb.1 hg hx, ite_eq_right hb.2, hbr]
  have hz : lpt χ b - g = 0 := by
    refine free_zero hirr hC hf (fun i => sub_nonneg.2 (g_le_label hirr hC hb.1 hg i)) (fun x hx hxf => ?_) fun x hx => ?_
    · rw [hp x hx, hrf x hx hxf, min_self]
    · rw [hp x hx]; exact min_le_left _ _
  intro x hx
  have h1 := hp x hx
  rw [hz, map_zero, LinearMap.zero_apply] at h1
  exact min_eq_left_iff.1 h1.symm

end Lifted

end QGFan

end ModFanH

section ModFanI

/-! # T. The leading face on a flat -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The coordinates of all column vectors against `E`. -/
theorem exists_col (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) : ∃ y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ, ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d) := by
  classical
  have : ∀ a : I →₀ ℝ, ∃ f : (I →₀ ℝ) → ℝ, a ∈ aPos cs → IsH χ E a (∑ d ∈ E, f d • lpt χ d) := by
    intro a
    by_cases ha : a ∈ aPos cs
    · obtain ⟨C, hC, hsub⟩ := extend_face (χ := χ) (S := {a}) ((F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ha, by
        intro x hx y hy hne
        rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hne
        exact (hne rfl).elim⟩)
      obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
      obtain ⟨f, hf⟩ := expand (cs := cs) (χ := χ) hirr hE (σ ρ⁻¹ (lpt χ a))
      exact ⟨f, fun _ => by rw [← hf]; exact h_of_partner hρ (hsub (Finset.mem_singleton_self a))⟩
    · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
  choose f hf using this
  exact ⟨f, hf⟩

theorem row_cover (hirr : IsIrreducible M) {C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (e : (I →₀ ℝ) → ℝ) : ∃ E ∈ clusters χ, ∃ t : (I →₀ ℝ) → ℝ, (∀ b ∈ E, 0 ≤ t b) ∧
    ∀ x : (I →₀ ℝ) → (I →₀ ℝ) → ℝ, (∀ b ∈ E, IsG χ C0 b (∑ i ∈ C0, x b i • lpt χ i)) → ∀ i ∈ C0, ∑ b ∈ E, t b * (rs χ i b * x b i) = e i := by
  classical

  obtain ⟨E', hE', hrot⟩ : ∃ E' ∈ clusters χ, E'.image (Rphi χ) = C0 := by
    have hmap : ∀ C ∈ clusters χ, C.image (Rphi χ) ∈ clusters χ := fun C hC => (rotate_cluster hirr hC).1
    have hinj : Set.InjOn (fun C : Finset (I →₀ ℝ) => C.image (Rphi χ)) (clusters χ : Set (Finset (I →₀ ℝ))) := by
      have hR : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Rphi χ a = Rphi χ b → a = b := by
        intro a ha b hb h
        have h1 := rphi_lpt (χ := χ) hirr ha
        have h2 := rphi_lpt (χ := χ) hirr hb
        have hca := (column_data (χ := χ) hirr ha).1
        have hcb := (column_data (χ := χ) hirr hb).1
        have linj : ∀ u v : I →₀ ℝ, lpt χ u = lpt χ v → u = v := by
          intro u v huv
          have e1 : lpt χ u - T χ (lpt χ u) = lpt χ v - T χ (lpt χ v) := by rw [huv]
          rw [delta_eq, delta_eq] at e1
          have := congrArg (σ (χ.prod false)) e1
          simpa only [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply] using this
        by_cases ta : SUP1.Terminal χ a <;> by_cases tb : SUP1.Terminal χ b
        · obtain ⟨a1, a2⟩ := h1.1 ta
          obtain ⟨b1, b2⟩ := h2.1 tb
          exact linj _ _ (neg_injective (by rw [← a1, ← b1, h]))
        · have a2 := (h1.1 ta).2
          have b2 := (h2.2 tb).2
          rw [h] at a2; have := (terminal_iff hirr ha).mp ta; omega
        · have a2 := (h1.2 ta).2
          have b2 := (h2.1 tb).2
          rw [h] at a2; omega
        · obtain ⟨a1, a2⟩ := h1.2 ta
          obtain ⟨b1, b2⟩ := h2.2 tb
          refine linj _ _ ?_
          have : T χ (lpt χ a) = T χ (lpt χ b) := by rw [← a1, ← b1, h]
          have := congrArg (σ (χ.prod false * χ.prod true)⁻¹) this
          simpa only [T, F16.Glue.geometricRepresentation_inv_apply_apply] using this
      intro C hC C' hC' h
      have half : ∀ {C C' : Finset (I →₀ ℝ)}, C ∈ clusters χ → C' ∈ clusters χ → C.image (Rphi χ) = C'.image (Rphi χ) → C ⊆ C' := by
        intro C C' hC hC' h a ha
        have : Rphi χ a ∈ C'.image (Rphi χ) := h ▸ Finset.mem_image_of_mem _ ha
        obtain ⟨b, hb, he⟩ := Finset.mem_image.1 this
        exact hR b (cluster_labels hC' hb) a (cluster_labels hC ha) he ▸ hb
      exact Finset.Subset.antisymm (half hC hC' h) (half hC' hC h.symm)
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := clusters χ) (t := clusters χ) (fun C _ => C.image (Rphi χ)) hmap (fun C C' hC hC' h => hinj hC hC' h) le_rfl C0 hC0
    obtain ⟨E', hE', h⟩ := hsurj
    exact ⟨E', hE', h.symm⟩
  subst hrot
  obtain ⟨_, hRinj, w, hw⟩ := rotate_cluster hirr hE'
  obtain ⟨y, hy⟩ := exists_col (cs := cs) hirr hE'
  have hEa : ∀ d ∈ E', d ∈ aPos cs := fun d hd => cluster_labels hE' hd
  obtain ⟨η, hη, E, hE, _, s, hs0, _, hsum⟩ := (unfold_facts hirr hE' hy).1 ∅ E' hE' (Finset.empty_subset _) (∑ d ∈ E', (-e (Rphi χ d)) • lpt χ d)
  refine ⟨E, hE, fun b => s b / η, fun b hb => div_nonneg (hs0 b hb) hη.le, fun x hx i hi => ?_⟩
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hi
  -- the row coordinates in terms of the column coordinates
  have key : ∀ b ∈ E, rs χ (Rphi χ d) b * x b (Rphi χ d) = -(csg χ b d * y b d) := by
    intro b hb
    have hba := cluster_labels hE hb
    have hg : IsG χ (E'.image (Rphi χ)) b (σ w (∑ d ∈ E', y b d • lpt χ d)) := by
      intro e' he'
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 he'
      have h1 : lpt χ (Rphi χ d') = eps χ d' • σ w (lpt χ d') := by rw [hw d' hd', smul_smul, eps_sq, one_smul]
      rw [h1, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_geometricRepresentation, hy b hba d' hd', smul_eq_mul, beta_rot hirr hba (hEa d' hd')]
    have hexp : σ w (∑ d ∈ E', y b d • lpt χ d) = ∑ d ∈ E', (eps χ d * y b d) • lpt χ (Rphi χ d) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun d hd => by rw [map_smul, hw d hd, smul_smul, mul_comm]
    have h2 := isG_uniq hirr hC0 (hx b hb) hg
    rw [hexp, Finset.sum_image hRinj] at h2
    have hxd : x b (Rphi χ d) = eps χ d * y b d := by
      let xh : (I →₀ ℝ) → ℝ := fun i => ∑ d ∈ E'.filter (fun d => Rphi χ d = i), eps χ d * y b d
      have hxh : ∀ d ∈ E', xh (Rphi χ d) = eps χ d * y b d := by
        intro d hd
        refine Finset.sum_eq_single_of_mem d (Finset.mem_filter.2 ⟨hd, rfl⟩) fun d' hd' hne => ?_
        exact (hne (hRinj (Finset.mem_filter.1 hd').1 hd (Finset.mem_filter.1 hd').2)).elim
      have h3 := expand_uniq (cs := cs) (χ := χ) hirr hC0 (c := x b) (c' := xh) (by
        rw [Finset.sum_image hRinj, Finset.sum_image hRinj, h2]
        exact Finset.sum_congr rfl fun d hd => by rw [hxh d hd]) _ (Finset.mem_image_of_mem _ hd)
      rw [h3, hxh d hd]
    have hca := (column_data (χ := χ) hirr hba).1
    have hcb := (column_data (χ := χ) hirr (hEa d hd)).1
    by_cases ht : SUP1.Terminal χ d
    · obtain ⟨-, h2⟩ := (rphi_lpt hirr (hEa d hd)).1 ht
      have h3 := (terminal_iff hirr (hEa d hd)).mp ht
      rw [hxd]
      unfold rs csg eps
      rw [ite_eq_right (by omega), ite_eq_left ht, ite_eq_right (by omega)]
      ring
    · obtain ⟨-, h2⟩ := (rphi_lpt hirr (hEa d hd)).2 ht
      by_cases hn : col χ b = col χ d + 1
      · have h0 := near_zero hirr hC0 hi hba (by omega) (hx b hb)
        rw [h0]
        rw [hxd] at h0
        have h1 : y b d = 0 := by
          have := congrArg (fun t => eps χ d * t) h0
          simpa only [← mul_assoc, eps_sq, one_mul, mul_zero] using this
        rw [h1]; ring
      · rw [hxd]
        unfold rs csg eps
        rw [ite_eq_right ht]
        by_cases h : col χ b ≤ col χ d
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
  rw [Finset.sum_empty, zero_add] at hsum
  have h4 : ∑ d ∈ E', (∑ b ∈ E, s b * (csg χ b d * y b d)) • lpt χ d = ∑ d ∈ E', (η * -e (Rphi χ d)) • lpt χ d := by
    have h5 : ∑ a ∈ E, s a • vv χ E' y a = ∑ d ∈ E', (∑ b ∈ E, s b * (csg χ b d * y b d)) • lpt χ d := by
      unfold vv
      simp only [Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => smul_smul _ _ _
    rw [← h5, hsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => smul_smul _ _ _
  have h6 := expand_uniq (cs := cs) (χ := χ) hirr hE' h4 d hd
  have h7 : ∑ b ∈ E, s b / η * (rs χ (Rphi χ d) b * x b (Rphi χ d)) = -(∑ b ∈ E, s b * (csg χ b d * y b d)) / η := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [key b hb]; ring
  rw [h7, h6]
  field_simp

/-- A generic point of a subspace near `-p`: it lies in a member of a finite list of subspaces only if the whole subspace does, and it has the opposite sign of `p` against each root. -/
theorem generic_near (χ : Bicolouring cs) (Y : Submodule ℝ (I →₀ ℝ)) {p : I →₀ ℝ} (hp : p ∈ Y) {ι : Type*} [Finite ι] (S : ι → Submodule ℝ (I →₀ ℝ)) :
    ∃ θ ∈ Y, (∀ j, θ ∈ S j → Y ≤ S j) ∧ ∀ r ∈ positiveRoots cs, ∀ z : W, 0 < G (σ z r) p → G (σ z r) θ < 0 := by
  classical
  -- a point of `Y` outside the proper subspaces
  obtain ⟨θ1, hθ1, hgen⟩ : ∃ θ1 ∈ Y, ∀ j, θ1 ∈ S j → Y ≤ S j := by
    let J := {j : ι // ¬ Y ≤ S j}
    have h1 : ∀ j : J, ∃ f : (I →₀ ℝ) →ₗ[ℝ] ℝ, S j.1 ≤ LinearMap.ker f ∧ ∃ y ∈ Y, f y ≠ 0 := by
      rintro ⟨j, hj⟩
      obtain ⟨y, hy, hyS⟩ := Set.not_subset.1 hj
      obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hyS
      exact ⟨f, hf2, y, hy, hf1⟩
    choose f hf y hy hfy using h1
    obtain ⟨v, hvY, hv⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (K := ℝ) Y f (fun j => ⟨y j, hy j, hfy j⟩)
    refine ⟨v, hvY, fun j hj => ?_⟩
    by_contra hn
    exact hv ⟨j, hn⟩ (hf ⟨j, hn⟩ hj)
  have hfin : (positiveRoots cs).Finite := by
    refine (Set.finite_range fun q : W × I => σ q.1 (simpleRoot q.2)).subset ?_
    rintro r ⟨⟨w, i, h⟩, _⟩
    exact ⟨(w, i), h⟩
  have h1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ r ∈ positiveRoots cs, ∀ z : W, 0 < G (σ z r) p → e * G (σ z r) θ1 < G (σ z r) p := by
    rw [Filter.eventually_all_finite hfin]
    intro r _
    rw [Filter.eventually_all]
    intro z
    by_cases h0 : 0 < G (σ z r) p
    · have hc : Filter.Tendsto (fun e : ℝ => e * G (σ z r) θ1) (nhds 0) (nhds (0 * G (σ z r) θ1)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at hc
      filter_upwards [(hc.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with e he _
      exact he
    · exact Filter.Eventually.of_forall fun e h => absurd h h0
  have h2 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j, -p + e • θ1 ∈ S j → Y ≤ S j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : Y ≤ S j
    · exact Filter.Eventually.of_forall fun _ _ => hj
    · -- at most one value of `e` is bad
      have hsub : {e : ℝ | -p + e • θ1 ∈ S j}.Subsingleton := by
        intro e he e' he'
        by_contra hne
        have h3 : (e - e') • θ1 ∈ S j := by
          have := (S j).sub_mem he he'
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        exact hj (hgen j (((S j).smul_mem_iff (sub_ne_zero.2 hne)).1 h3))
      have hcl : IsClosed ({e : ℝ | -p + e • θ1 ∈ S j} \ {0}) := (hsub.finite.subset Set.sdiff_subset).isClosed
      have hopen := hcl.isOpen_compl.mem_nhds (show (0 : ℝ) ∈ ({e : ℝ | -p + e • θ1 ∈ S j} \ {0})ᶜ from fun h => h.2 rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with e he he0 hm
      exact (he ⟨hm, ne_of_gt he0⟩).elim
  obtain ⟨e, he1, he2⟩ := (h1.and h2).exists
  refine ⟨-p + e • θ1, Y.add_mem (Y.neg_mem hp) (Y.smul_mem _ hθ1), he2, fun r hr z h => ?_⟩
  rw [map_add, map_neg, map_smul, smul_eq_mul]
  have := he1 r hr z h
  linarith

end Lifted

end QGFan

end ModFanI

section ModFanK

/-! # U. Filling at a vertex of a flat -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink QGFlats

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem ind_lpt (hirr : IsIrreducible M) {C A : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hA : A ⊆ C) (z : W) : LinearIndependent ℝ fun a : A => σ z (lpt χ a.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  let c' : (I →₀ ℝ) → ℝ := fun b => if h : b ∈ A then c ⟨b, h⟩ else 0
  have hc' (b : A) : c' b.1 = c b := dite_eq_left b.2
  have h1 : σ z (∑ b ∈ C, c' b • lpt χ b) = 0 := by
    rw [← Finset.sum_subset hA fun b _ hb => by rw [show c' b = 0 from dite_eq_right hb, zero_smul], map_sum, ← hc, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, hc']
  have h2 : ∑ b ∈ C, c' b • lpt χ b = ∑ b ∈ C, (fun _ => (0 : ℝ)) b • lpt χ b := by
    have := congrArg (σ z⁻¹) h1
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at this
    rw [this]; simp
  have := expand_uniq hirr hC h2 a.1 (hA a.2)
  rwa [hc'] at this

/-- The points of a face of full size span the flat. -/
theorem span_face (hirr : IsIrreducible M) {C A : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hA : A ⊆ C) {z : W} {Y : Submodule ℝ (I →₀ ℝ)}
    (hY : ∀ a ∈ A, σ z (lpt χ a) ∈ Y) (hc : A.card = Module.finrank ℝ Y) : ∀ v ∈ Y, ∃ c : (I →₀ ℝ) → ℝ, v = ∑ a ∈ A, c a • σ z (lpt χ a) := by
  classical
  intro v hv
  have hle : Submodule.span ℝ (Set.range fun a : A => σ z (lpt χ a.1)) ≤ Y := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hY a.1 a.2
  have heq : Submodule.span ℝ (Set.range fun a : A => σ z (lpt χ a.1)) = Y := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card (ind_lpt hirr hC hA z), Fintype.card_coe]
    exact hc
  rw [← heq] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  refine ⟨fun b => if h : b ∈ A then c ⟨b, h⟩ else 0, ?_⟩
  rw [← Finset.sum_coe_sort, ← hc]
  exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [dite_eq_left a.2]

/-- Two sheets that agree on the points of a face of full size agree on the flat. -/
theorem sheet_agree (hirr : IsIrreducible M) {C A : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hA : A ⊆ C) {z z' : W} {Y : Submodule ℝ (I →₀ ℝ)}
    (hY : ∀ a ∈ A, σ z (lpt χ a) ∈ Y) (hc : A.card = Module.finrank ℝ Y) (h : ∀ a ∈ A, σ z (lpt χ a) = σ z' (lpt χ a)) : ∀ v ∈ Y, σ z⁻¹ v = σ z'⁻¹ v := by
  intro v hv
  obtain ⟨c, hc⟩ := span_face hirr hC hA hY hc v hv
  have h1 : σ z⁻¹ v = ∑ a ∈ A, c a • lpt χ a := by
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, F16.Glue.geometricRepresentation_inv_apply_apply]
  have h2 : σ z'⁻¹ v = ∑ a ∈ A, c a • lpt χ a := by
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, h a ha, F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [h1, h2]

/-- The set of labels of a face; a face is the placed set of its labels. -/
theorem face_rep {s : Finset (CPFVtx I)} (hs : s ∈ cpf cs χ) : ∃ z : W, (∃ C ∈ clusters χ, s.image CPFVtx.root ⊆ C) ∧ cfacet χ (s.image CPFVtx.root) z = s := by
  obtain ⟨A, hA, z, rfl⟩ := cpf_iff.mp hs
  have h : (cfacet χ A z).image CPFVtx.root = A := by simp [cfacet, Finset.image_image, Function.comp_def, vtx]
  rw [h]
  obtain ⟨C, hC, hAC⟩ := extend_face hA
  exact ⟨z, ⟨C, hC, hAC⟩, rfl⟩

theorem mem_cfacet {A : Finset (I →₀ ℝ)} {z : W} {v : CPFVtx I} : v ∈ cfacet χ A z ↔ v.root ∈ A ∧ v.pt = σ z (lpt χ v.root) := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    exact ⟨hb, rfl⟩
  · rintro ⟨h1, h2⟩
    refine Finset.mem_image.2 ⟨v.root, h1, ?_⟩
    cases v
    simp only at h2
    rw [h2]
    rfl

/-- Every relative top cycle at `x` on `Y` agrees, on the facets through `x`, with a top cycle on `Y` that is zero on
each facet that contains a vertex over a label compatible with that of `x` and not joined to `x` by an edge. -/
theorem fill_flat (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) {x : CPFVtx I} (hx : x ∈ verts (cpf cs χ))
    (hxY : x.pt ∈ flatOf M R0) (XE : Set (CPFVtx I)) (hXE : ∀ v ∈ XE, (∃ C ∈ clusters χ, x.root ∈ C ∧ v.root ∈ C) ∧ ∀ s ∈ cpf cs χ, x ∈ s → v ∉ s) :
    Fills ((cpf cs χ).filter fun s => ∀ v ∈ s, v.pt ∈ flatOf M R0) (verts (cpf cs χ)) (Module.finrank ℝ (flatOf M R0)) {x} XE := by
  let _ : DecidableEq I := Classical.decEq I
  let : Fintype W := Fintype.ofFinite W
  set Y := flatOf M R0 with hY
  set d := Module.finrank ℝ Y with hd
  let XY := (cpf cs χ).filter fun s => ∀ v ∈ s, v.pt ∈ Y
  have hXY {s : Finset (CPFVtx I)} : s ∈ XY ↔ s ∈ cpf cs χ ∧ ∀ v ∈ s, v.pt ∈ Y := Finset.mem_filter
  have hXYc : ∀ s ∈ XY, ∀ t, t ⊆ s → t ∈ XY := fun s hs t ht => by
    obtain ⟨h1, h2⟩ := hXY.1 hs
    exact hXY.2 ⟨(CpfApi.cpf_isComplex cs χ).2 s h1 t ht, fun v hv => h2 v (ht hv)⟩
  have hla : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  have hpin : ∀ (z : W) (v : I →₀ ℝ), σ z⁻¹ (σ z v) = v := fun z v => F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
  have hpin' : ∀ (z : W) (v : I →₀ ℝ), σ z (σ z⁻¹ v) = v := fun z v => F16.Glue.geometricRepresentation_apply_inv_apply cs _ _
  have hGz : ∀ (z : W) (u v : I →₀ ℝ), G (σ z u) v = G u (σ z⁻¹ v) := fun z u v => by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs z⁻¹, hpin]
  -- the signed row vectors
  choose! gg hgg _ using fun (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ) (b : I →₀ ℝ) (hb : b ∈ aPos cs) => exists_isG hirr hC hb
  choose! X hX using fun (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ) (b : I →₀ ℝ) => expand (cs := cs) (χ := χ) hirr hC (gg C b)
  let rw' : Finset (I →₀ ℝ) → (I →₀ ℝ) → (I →₀ ℝ) := fun C b => ∑ i ∈ C, (rs χ i b * X C b i) • lpt χ i
  -- a generic point near `- x.pt`
  let ι := ((W × (clusters χ) × ((aPos cs).powerset)) ⊕ (W × {r : I →₀ ℝ // r ∈ positiveRoots cs})) ⊕ W
  have hfin : (positiveRoots cs).Finite := by
    refine (Set.finite_range fun q : W × I => σ q.1 (simpleRoot q.2)).subset ?_
    rintro r ⟨⟨w, i, h⟩, _⟩
    exact ⟨(w, i), h⟩
  have : Finite {r : I →₀ ℝ // r ∈ positiveRoots cs} := hfin
  have : Finite ι := inferInstance
  let S : ι → Submodule ℝ (I →₀ ℝ) := fun j => match j with
    | Sum.inl (Sum.inl (z, C, B)) => Submodule.span ℝ ((fun b => σ z (rw' C.1 b)) '' (B.1 : Set (I →₀ ℝ)))
    | Sum.inl (Sum.inr (z, r)) => LinearMap.ker (G (σ z r.1))
    | Sum.inr z => LinearMap.ker (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)))
  obtain ⟨θ, hθY, hgen, hnear⟩ := generic_near χ Y hxY S
  have g1 : ∀ r ∈ positiveRoots cs, ∀ z : W, G (σ z r) θ = 0 → ∀ v ∈ Y, G (σ z r) v = 0 := fun r hr z h v hv => hgen (Sum.inl (Sum.inr (z, ⟨r, hr⟩))) h hv
  have g2 : ∀ z : W, σ z θ = θ → ∀ v ∈ Y, σ z v = v := fun z h v hv => by
    have := hgen (Sum.inr z) (show (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))) θ = 0 by rw [LinearMap.sub_apply, h, LinearMap.id_apply, sub_self]) hv
    have h2 : (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))) v = 0 := this
    rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h2
  have g3 : ∀ z : W, ∀ C ∈ clusters χ, ∀ B : Finset (I →₀ ℝ), B ⊆ aPos cs → θ ∈ Submodule.span ℝ ((fun b => σ z (rw' C b)) '' (B : Set (I →₀ ℝ))) →
      Y ≤ Submodule.span ℝ ((fun b => σ z (rw' C b)) '' (B : Set (I →₀ ℝ))) := fun z C hC B hB h => hgen (Sum.inl (Sum.inl (z, ⟨C, hC⟩, ⟨B, Finset.mem_powerset.2 hB⟩))) h
  -- the height vector
  obtain ⟨θ1, hθ1⟩ := exists_unit_simple_pairings cs
  obtain ⟨η, hη0, hsep⟩ : ∃ η : I →₀ ℝ, (∀ i : I, 0 < G η (Finsupp.single i 1)) ∧ ∀ z z' : W, G (σ z⁻¹ θ) η = G (σ z'⁻¹ θ) η → σ z⁻¹ θ = σ z'⁻¹ θ := by
    let dd (q : {q : W × W // σ q.1⁻¹ θ ≠ σ q.2⁻¹ θ}) : I →₀ ℝ := σ q.1.1⁻¹ θ - σ q.1.2⁻¹ θ
    obtain ⟨η, h1, h2⟩ := exists_dominant_avoiding cs hθ1 dd fun q => sub_ne_zero.2 q.2
    refine ⟨η, h1, fun z z' h => ?_⟩
    by_contra hne
    apply h2 ⟨(z, z'), hne⟩
    change G (σ z⁻¹ θ - σ z'⁻¹ θ) η = 0
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have hη : ∀ r ∈ positiveRoots cs, 0 < G r η := fun r hr =>
    (F73.RootApi.mem_positiveRoots_iff_form_pos cs (fun i => by rw [F16.Glue.geometricForm_comm]; exact hη0 i) hr.1).mp hr
  -- the order of the faces
  obtain ⟨nb, hnb⟩ := exists_nb χ
  have hfc : ∀ A : Finset (I →₀ ℝ), ∃ C, (∃ E ∈ clusters χ, A ⊆ E) → C ∈ clusters χ ∧ A ⊆ C ∧ ∀ E ∈ clusters χ, A ⊆ E → ky nb E ≤ ky nb C := by
    intro A
    by_cases h : ∃ E ∈ clusters χ, A ⊆ E
    · obtain ⟨E, hE, hAE⟩ := h
      obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image ((clusters χ).filter fun C => A ⊆ C) (ky nb) ⟨E, Finset.mem_filter.2 ⟨hE, hAE⟩⟩
      obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hC
      exact ⟨C, fun _ => ⟨c1, c2, fun E hE hAE => hmax E (Finset.mem_filter.2 ⟨hE, hAE⟩)⟩⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose fc hfc using hfc
  have hzz : ∀ s : Finset (CPFVtx I), ∃ z : W, s ∈ cpf cs χ → (∃ C ∈ clusters χ, s.image CPFVtx.root ⊆ C) ∧ cfacet χ (s.image CPFVtx.root) z = s := by
    intro s
    by_cases hs : s ∈ cpf cs χ
    · obtain ⟨z, h⟩ := face_rep hs
      exact ⟨z, fun _ => h⟩
    · exact ⟨1, fun h => (hs h).elim⟩
  choose zz hzz using hzz
  let ht : Finset (CPFVtx I) → ℝ := fun s => G (σ (zz s)⁻¹ θ) η
  let key : Finset (CPFVtx I) → ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ := fun s => toLex (-ht s, OrderDual.toDual (ky nb (fc (s.image CPFVtx.root))))
  let Idx := XY.filter fun s => x ∈ s ∧ s.card = d
  have hIdx {s : Finset (CPFVtx I)} : s ∈ Idx ↔ s ∈ XY ∧ x ∈ s ∧ s.card = d := Finset.mem_filter
  -- the data of a face of full size
  have rep : ∀ s ∈ XY, s.card = d → (∃ C ∈ clusters χ, s.image CPFVtx.root ⊆ C) ∧ cfacet χ (s.image CPFVtx.root) (zz s) = s ∧ (s.image CPFVtx.root).card = d ∧
      ∀ a ∈ s.image CPFVtx.root, σ (zz s) (lpt χ a) ∈ Y := by
    intro s hs hsc
    obtain ⟨h1, h2⟩ := hXY.1 hs
    obtain ⟨h3, h4⟩ := hzz s h1
    refine ⟨h3, h4, ?_, fun a ha => ?_⟩
    · have := card_cfacet (χ := χ) (s.image CPFVtx.root) (zz s)
      rw [h4] at this
      omega
    · have : vtx χ (zz s) a ∈ s := by
        have := Finset.mem_image_of_mem (vtx χ (zz s)) ha
        rwa [show (s.image CPFVtx.root).image (vtx χ (zz s)) = s from h4] at this
      exact h2 _ this
  -- the same vector and the same first cluster give the same face
  have same : ∀ s ∈ XY, s.card = d → ∀ s' ∈ XY, s'.card = d → σ (zz s)⁻¹ θ = σ (zz s')⁻¹ θ → (∀ v ∈ Y, σ (zz s)⁻¹ v = σ (zz s')⁻¹ v) := by
    intro s hs hsc s' hs' hsc' he
    -- `zz s * (zz s')⁻¹` fixes `θ`, so it fixes the flat
    have hfix : σ (zz s * (zz s')⁻¹) θ = θ := by rw [F16.Glue.geometricRepresentation_mul_apply, ← he, hpin']
    have hfixY := g2 _ hfix
    intro v hv
    have := congrArg (σ (zz s)⁻¹) (hfixY v hv)
    rw [F16.Glue.geometricRepresentation_mul_apply, hpin] at this
    exact this.symm
  have pivot : ∀ c : Finset (CPFVtx I) → ℤ, (∀ s, c s ≠ 0 → s ∈ XY ∧ x ∈ s ∧ s.card = d) → (∀ t ∈ XY, x ∈ t → t.card + 1 = d → D (verts (cpf cs χ)) c t = 0) →
      ∀ s ∈ Idx, c s ≠ 0 → (∀ s' ∈ Idx, s' ≠ s → c s' ≠ 0 → key s' < key s) →
      ∃ Z : Finset (CPFVtx I) → ℤ, (∀ t, Z t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) Z t = 0) ∧ (∀ t, (∃ v ∈ t, v ∈ XE) → Z t = 0) ∧
        (Z s = 1 ∨ Z s = -1) ∧ ∀ t ∈ Idx, t ≠ s → Z t ≠ 0 → key t < key s := by
    intro c csup ccy s hsI hcs hlast
    obtain ⟨hsXY, hxs, hsd⟩ := hIdx.1 hsI
    obtain ⟨hAE, hcf, hAd, hAY⟩ := rep s hsXY hsd
    set A := s.image CPFVtx.root with hA
    set z := zz s with hz
    obtain ⟨hC0, hAC0, hmax0⟩ := hfc A hAE
    set C0 := fc A with hC0def
    set θ0 := σ z⁻¹ θ with hθ0
    obtain ⟨e', he'⟩ := span_face hirr hC0 hAC0 hAY hAd θ hθY
    let e : (I →₀ ℝ) → ℝ := fun a => if a ∈ A then e' a else 0
    have heA : ∀ a, a ∉ A → e a = 0 := fun a ha => ite_eq_right ha
    have hθe : θ0 = ∑ a ∈ C0, e a • lpt χ a := by
      rw [← Finset.sum_subset hAC0 fun a _ ha => by rw [heA a ha, zero_smul], hθ0, he', map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_smul, hpin, show e a = e' a from ite_eq_left ha]
    have hfree := free_of_first hirr hnb hC0 hAC0 hmax0
    have hxm := (mem_cfacet (χ := χ) (A := A) (z := z) (v := x)).1 (by rw [hcf]; exact hxs)
    have pk : ∀ r : I →₀ ℝ, ∀ k ∈ C0, (∀ d ∈ C0, d ≠ k → G r (lpt χ d) = 0) → G r θ0 = e k * G r (lpt χ k) := by
      intro r k hk h
      rw [hθe, map_sum, Finset.sum_eq_single_of_mem k hk]
      · rw [map_smul, smul_eq_mul]
      · intro d hd hne
        rw [map_smul, h d hd hne, smul_zero]
    -- the coordinates at the free labels of the face are negative
    have good : ∀ k ∈ A, Free χ C0 k → e k < 0 := by
      rintro k hkA ⟨r, hr, hrk, hro⟩
      have hval := pk r k (hAC0 hkA) hro
      have hval' : G (σ z r) θ = e k * G r (lpt χ k) := by rw [hGz, ← hval]
      by_cases hkx : k = x.root
      · have h1 := hnear r hr z (by rw [hGz, hxm.2, hpin, ← hkx]; exact hrk)
        rw [hval'] at h1
        by_contra! hn
        exact absurd h1 (not_lt.2 (mul_nonneg hn hrk.le))
      · by_contra! hek0
        have hek : 0 < e k := by
          refine lt_of_le_of_ne hek0 fun h0 => ?_
          have h1 := g1 r hr z (by rw [hval', ← h0, zero_mul]) _ (hAY k hkA)
          rw [hGz, hpin] at h1
          exact hrk.ne' h1
        let f := A.erase k
        have hfA : f ⊆ A := Finset.erase_subset _ _
        have hfC0 : f ⊆ C0 := hfA.trans hAC0
        have hfree' : ∀ q ∈ C0, q ∉ f → Free χ C0 q := by
          intro q hq hqf
          by_cases hqk : q = k
          · rw [hqk]; exact ⟨r, hr, hrk, hro⟩
          · exact hfree q hq fun h => hqf (Finset.mem_erase.2 ⟨hqk, h⟩)
        let t0 := cfacet χ f z
        have ht0s : t0 ⊆ s := by rw [← hcf]; exact Finset.image_subset_image hfA
        have ht0 : t0 ∈ XY := hXYc s hsXY _ ht0s
        have hxt0 : x ∈ t0 := mem_cfacet.2 ⟨Finset.mem_erase.2 ⟨fun h => hkx h.symm, hxm.1⟩, hxm.2⟩
        have hfc' : f.card + 1 = d := by rw [Finset.card_erase_add_one hkA, hAd]
        have ht0c : t0.card + 1 = d := by rw [show t0.card = f.card from card_cfacet f z]; exact hfc'
        let vk := vtx χ z k
        have hvk : vk ∉ t0 := fun h => (Finset.mem_erase.1 (mem_cfacet.1 h).1).1 rfl
        have hins : insert vk t0 = s := by
          rw [← hcf]
          change insert (vtx χ z k) (f.image (vtx χ z)) = A.image (vtx χ z)
          rw [← Finset.image_insert, Finset.insert_erase hkA]
        have hsv := sub_verts (hXY.1 hsXY).1
        have hvkU : vk ∈ verts (cpf cs χ) \ t0 := Finset.mem_sdiff.2 ⟨hsv (by rw [← hins]; exact Finset.mem_insert_self _ _), hvk⟩
        obtain ⟨v, hv, hvne, hcv⟩ : ∃ v ∈ verts (cpf cs χ) \ t0, v ≠ vk ∧ c (insert v t0) ≠ 0 := by
          by_contra! hall
          have h1 : D (verts (cpf cs χ)) c t0 = F1.sign (insert vk t0) vk * c (insert vk t0) :=
            Finset.sum_eq_single vk (fun v hv hne => by rw [hall v hv hne, mul_zero]) (fun h => (h hvkU).elim)
          rw [ccy t0 ht0 hxt0 ht0c, hins] at h1
          rcases mul_eq_zero.1 h1.symm with h | h
          · unfold F1.sign at h
            exact pow_ne_zero _ (by norm_num) h
          · exact hcs h
        have hvt := (Finset.mem_sdiff.1 hv).2
        set s' := insert v t0 with hs'
        have hs'I : s' ∈ Idx := hIdx.2 (csup s' hcv)
        obtain ⟨hs'XY, _, hs'd⟩ := hIdx.1 hs'I
        have hs'ne : s' ≠ s := by
          intro h
          rw [← hins] at h
          have : v ∈ insert vk t0 := h ▸ Finset.mem_insert_self _ _
          exact (Finset.mem_insert.1 this).elim hvne hvt
        have hkey := hlast s' hs'I hs'ne hcv
        obtain ⟨hA'E, hcf', hA'd, hA'Y⟩ := rep s' hs'XY hs'd
        obtain ⟨hC1, hA'C1, _⟩ := hfc _ hA'E
        have hfA' : ∀ b ∈ f, b ∈ s'.image CPFVtx.root ∧ σ (zz s') (lpt χ b) = σ z (lpt χ b) := by
          intro b hb
          have h1 : vtx χ z b ∈ s' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
          rw [← hcf'] at h1
          obtain ⟨h2, h3⟩ := mem_cfacet.1 h1
          exact ⟨h2, h3.symm⟩
        let w := (zz s')⁻¹ * z
        have hwf : ∀ b ∈ f, σ w (lpt χ b) = lpt χ b := by
          intro b hb
          rw [F16.Glue.geometricRepresentation_mul_apply, ← (hfA' b hb).2, hpin]
        have hθ' : σ (zz s')⁻¹ θ = σ w θ0 := by
          rw [hθ0, F16.Glue.geometricRepresentation_mul_apply, hpin']
        -- residual descent
        have hdrop : 0 ≤ G θ0 η - G (σ w θ0) η := by
          choose! ρ hρ1 hρ2 hρ3 using hfree'
          let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
          let TT := f.image fun a => ((a, 1) : (I →₀ ℝ) × ℕ)
          let NN := (C0.filter fun q => q ∉ f).image fun a => ((a, 1) : (I →₀ ℝ) × ℕ)
          have mT {a : (I →₀ ℝ) × ℕ} : a ∈ TT ↔ a.1 ∈ f ∧ a.2 = 1 := by
            constructor
            · intro h; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact ⟨hb, rfl⟩
            · rintro ⟨h1, h2⟩; exact Finset.mem_image.2 ⟨a.1, h1, Prod.ext rfl h2.symm⟩
          have mN {a : (I →₀ ℝ) × ℕ} : a ∈ NN ↔ (a.1 ∈ C0 ∧ a.1 ∉ f) ∧ a.2 = 1 := by
            constructor
            · intro h; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact ⟨Finset.mem_filter.1 hb, rfl⟩
            · rintro ⟨h1, h2⟩; exact Finset.mem_image.2 ⟨a.1, Finset.mem_filter.2 h1, Prod.ext rfl h2.symm⟩
          have hRes : QGFlats.Residual Q (fun a => lpt χ a.1) (fun _ => 1) TT NN (fun a => ρ a.1) := by
            refine ⟨fun a ha => hρ1 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2, fun a ha b hb hne => ?_, fun a ha => ?_, fun a ha h => (mN.1 ha).1.2 (mT.1 h).1, fun q hq hqT => ?_⟩
            · refine hρ3 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2 b.1 ?_ fun h => hne ?_
              · rcases hb with hb | hb
                · exact hfC0 (mT.1 hb).1
                · exact (mN.1 hb).1.1
              · refine Prod.ext h ?_
                rw [(mN.1 ha).2]
                rcases hb with hb | hb
                · exact (mT.1 hb).2
                · exact (mN.1 hb).2
            · rw [one_mul]
              exact hρ2 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2
            · have hqf : ∀ b ∈ C0, b ∈ f → G q (lpt χ b) = 0 := fun b _ hb => hqT (b, 1) (mT.2 ⟨hb, rfl⟩)
              have hqp := residual_pos hirr hC0 (f := f) (fun q hq hqf => ⟨ρ q, hρ1 q hq hqf, hρ2 q hq hqf, hρ3 q hq hqf⟩) hq hqf
              refine ⟨fun a => G q (lpt χ a.1) / G (ρ a.1) (lpt χ a.1), fun a ha => div_nonneg (hqp a.1 (mN.1 ha).1.1) (hρ2 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2).le, ?_⟩
              rw [Finset.sum_image fun a _ b _ h => congrArg Prod.fst h]
              refine sub_eq_zero.1 (isG_zero hirr hC0 fun b hb => ?_)
              rw [G_symm, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
              by_cases hbf : b ∈ f
              · rw [hqf b hb hbf, Finset.sum_eq_zero, sub_zero]
                intro a ha
                obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
                rw [map_smul, LinearMap.smul_apply, hρ3 a a1 a2 b hb (fun h => a2 (h ▸ hbf)), smul_zero]
              · rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.2 ⟨hb, hbf⟩)]
                · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hρ2 b hb hbf).ne', sub_self]
                · intro a ha hne
                  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
                  rw [map_smul, LinearMap.smul_apply, hρ3 a a1 a2 b hb hne.symm, smul_zero]
          obtain ⟨cc, hcc, hce⟩ := hRes.descend (v := θ0) (fun q hq hqT => by
            have hqf : ∀ b ∈ C0, b ∈ f → G q (lpt χ b) = 0 := fun b _ hb => hqT (b, 1) (mT.2 ⟨hb, rfl⟩)
            have hqp := residual_pos hirr hC0 (f := f) (fun q hq hqf => ⟨ρ q, hρ1 q hq hqf, hρ2 q hq hqf, hρ3 q hq hqf⟩) hq hqf
            change 0 ≤ G q θ0
            rw [hθe, map_sum]
            refine Finset.sum_nonneg fun b hb => ?_
            rw [map_smul, smul_eq_mul]
            by_cases hbA : b ∈ A
            · by_cases hbk : b = k
              · rw [hbk]; exact mul_nonneg hek.le (hqp k (hAC0 hkA))
              · rw [hqf b hb (Finset.mem_erase.2 ⟨hbk, hbA⟩), mul_zero]
            · rw [heA b hbA, zero_mul]) w (fun a ha => hwf a.1 (mT.1 ha).1)
          have h1 : G θ0 η - G (σ w θ0) η = G (θ0 - σ w θ0) η := by rw [map_sub, LinearMap.sub_apply]
          rw [h1]
          have h2 : θ0 - σ w θ0 = ∑ a ∈ NN, cc a • ρ a.1 := hce
          rw [h2, map_sum, LinearMap.sum_apply]
          refine Finset.sum_nonneg fun a ha => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact mul_nonneg (hcc a ha) (hη _ (hρ1 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2)).le
        have hkyle : ky nb (fc (s'.image CPFVtx.root)) ≤ ky nb C0 := by
          by_cases h : fc (s'.image CPFVtx.root) = C0
          · rw [h]
          · exact (first_of_free hirr hnb hC0 hfC0 hfree' _ hC1 (fun b hb => hA'C1 (hfA' b hb).1) h).le
        rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨_, h⟩
        · have h1 : -ht s' < -ht s := h
          have h2 : ht s' = G (σ w θ0) η := by simp only [ht]; rw [hθ']
          have h3 : ht s = G θ0 η := rfl
          linarith
        · exact absurd hkyle (not_le.2 (OrderDual.toDual_lt_toDual.1 h))
    -- the column cluster
    obtain ⟨E, hE, tt, htt, hrow⟩ := row_cover hirr hC0 fun i => -e i
    have hXG : ∀ b ∈ E, IsG χ C0 b (∑ i ∈ C0, X C0 b i • lpt χ i) := fun b hb => by rw [← hX C0 hC0 b]; exact hgg C0 hC0 b (hla hE b hb)
    have hrowX := hrow (X C0) hXG
    obtain ⟨ρ₀, hρ₀⟩ := HXP6S3Aux.partner_exists hirr hC0 hE
    have hρl : ∀ b ∈ E, σ ρ₀ (lpt χ b) = ∑ i ∈ C0, X C0 b i • lpt χ i := fun b hb => isG_uniq hirr hC0 (fun q hq => hρ₀ q hq b hb) (hXG b hb)
    let B := E.filter fun b => tt b ≠ 0
    have hBE : B ⊆ E := Finset.filter_subset _ _
    have hBz : ∀ b ∈ B, ∀ i ∈ C0, i ∉ A → X C0 b i = 0 := by
      intro b hb i hi hiA
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      have h1 := hrowX i hi
      rw [heA i hiA, neg_zero] at h1
      have h2 : tt b * (rs χ i b * X C0 b i) = 0 := by
        rcases row_signed hirr hC0 hE hi hXG with h | h
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun q hq => mul_nonneg (htt q hq) (h q hq)).1 h1 b b1
        · exact (Finset.sum_eq_zero_iff_of_nonpos fun q hq => mul_nonpos_of_nonneg_of_nonpos (htt q hq) (h q hq)).1 h1 b b1
      have h3 : rs χ i b ≠ 0 := by unfold rs; split <;> norm_num
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left b2)).resolve_left h3
    let u := z * ρ₀
    have hBY : ∀ b ∈ B, σ u (lpt χ b) ∈ Y := by
      intro b hb
      rw [F16.Glue.geometricRepresentation_mul_apply, hρl b (hBE hb), map_sum]
      refine Y.sum_mem fun i hi => ?_
      rw [map_smul]
      by_cases hiA : i ∈ A
      · exact Y.smul_mem _ (hAY i hiA)
      · rw [hBz b hb i hi hiA, zero_smul]; exact Y.zero_mem
    have hθB : θ0 = -∑ b ∈ B, tt b • rw' C0 b := by
      have h1 : ∑ b ∈ B, tt b • rw' C0 b = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_subset hBE fun b hb hn => by
        have : tt b = 0 := by by_contra h; exact hn (Finset.mem_filter.2 ⟨hb, h⟩)
        rw [this, zero_smul]
      rw [h1, hθe]
      simp only [rw', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_smul, hrowX i hi, neg_smul, neg_neg]
    have hBd : B.card = d := by
      apply le_antisymm
      · have hind : LinearIndependent ℝ fun b : B => (⟨σ u (lpt χ b.1), hBY b.1 b.2⟩ : Y) := LinearIndependent.of_comp Y.subtype (ind_lpt hirr hE hBE u)
        have := hind.fintype_card_le_finrank
        rwa [Fintype.card_coe] at this
      · have hmem : θ ∈ Submodule.span ℝ ((fun b => σ z (rw' C0 b)) '' (B : Set (I →₀ ℝ))) := by
          have h1 : θ = -∑ b ∈ B, tt b • σ z (rw' C0 b) := by
            have := congrArg (σ z) hθB
            rw [hθ0, hpin', map_neg, map_sum] at this
            rw [this]
            simp only [map_smul]
          rw [h1]
          exact Submodule.neg_mem _ (Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩))
        have h2 := g3 z C0 hC0 B (fun b hb => hla hE b (hBE hb)) hmem
        rw [← Finset.coe_image] at h2
        exact (Submodule.finrank_mono h2).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)
    obtain ⟨y, hy⟩ := exists_col (cs := cs) hirr hE
    obtain ⟨Z, Z1, Z2, Z3⟩ := flat_link hirr hn hE hy u B hBE
    let pl : (I →₀ ℝ) → CPFVtx I := fun a => ⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩
    have hplv : ∀ C' ∈ clusters χ, ∀ ρ' : W, Partner χ C' E ρ' → ∀ a ∈ C', pl a = vtx χ (u * ρ'⁻¹) a := by
      intro C' hC' ρ' hρ' a ha
      have h1 := isH_uniq hirr hE (hy a (hla hC' a ha)) (h_of_partner hρ' ha)
      change CPFVtx.mk a (σ u (∑ d ∈ E, y a d • lpt χ d)) = CPFVtx.mk a (σ (u * ρ'⁻¹) (lpt χ a))
      rw [h1]
      exact congrArg (CPFVtx.mk a) (F16.Glue.geometricRepresentation_mul_apply cs u ρ'⁻¹ _).symm
    -- coordinates in the span of `B` and points in the flat
    have hcoY : ∀ a, (∀ q ∈ E, q ∉ B → y a q = 0) → (pl a).pt ∈ Y := by
      intro a h
      change σ u (∑ d ∈ E, y a d • lpt χ d) ∈ Y
      rw [map_sum]
      refine Y.sum_mem fun q hq => ?_
      rw [map_smul]
      by_cases hqB : q ∈ B
      · exact Y.smul_mem _ (hBY q hqB)
      · rw [h q hq hqB, zero_smul]; exact Y.zero_mem
    have hYco : ∀ a, (pl a).pt ∈ Y → ∀ q ∈ E, q ∉ B → y a q = 0 := by
      intro a h q hq hqB
      obtain ⟨cc, hcc⟩ := span_face hirr hE hBE hBY hBd _ h
      have h1 : ∑ d ∈ E, y a d • lpt χ d = ∑ d ∈ E, (if d ∈ B then cc d else 0) • lpt χ d := by
        have := congrArg (σ u⁻¹) hcc
        change σ u⁻¹ (σ u (∑ d ∈ E, y a d • lpt χ d)) = _ at this
        rw [hpin, map_sum] at this
        rw [this, ← Finset.sum_subset hBE fun d _ hd => by rw [ite_eq_right hd, zero_smul]]
        exact Finset.sum_congr rfl fun d hd => by rw [map_smul, hpin, ite_eq_left hd]
      have := expand_uniq hirr hE h1 q hq
      rwa [ite_eq_right hqB] at this
    have hplA : ∀ a ∈ A, pl a = vtx χ z a := by
      intro a ha
      rw [hplv C0 hC0 ρ₀ hρ₀ a (hAC0 ha)]
      simp only [u, mul_inv_cancel_right]
    have hAs : A.image pl = s := by rw [← hcf]; exact Finset.image_congr fun a ha => hplA a ha
    have hxpl : x = pl x.root := by
      rw [hplA _ hxm.1]
      cases x
      simp only at hxm
      rw [hxm.2]
      rfl
    have hZX : ∀ t, Z t ≠ 0 → ∃ A' : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A' ⊆ C) ∧ A'.card = d ∧ (∀ a ∈ A', (pl a).pt ∈ Y) ∧ t = A'.image pl ∧ t ∈ XY ∧ t.card = d := by
      intro t htne
      obtain ⟨A', ⟨C', hC', hAC'⟩, a2, a3, a4⟩ := Z1 t htne
      have h1 : ∀ a ∈ A', (pl a).pt ∈ Y := fun a ha => hcoY a (a3 a ha)
      obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC' hE
      have h2 : t = cfacet χ A' (u * ρ'⁻¹) := by rw [a4]; exact Finset.image_congr fun a ha => hplv C' hC' ρ' hρ' a (hAC' ha)
      refine ⟨A', ⟨C', hC', hAC'⟩, by rw [a2, hBd], h1, a4, hXY.2 ⟨?_, fun v hv => ?_⟩, ?_⟩
      · rw [h2]
        exact cfacet_mem_cpf ((CpfApi.gammaC_isComplex cs χ).2 _ (cluster_iff_full_face.mp hC').1 _ hAC') _
      · rw [a4] at hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
        exact h1 a ha
      · rw [h2, card_cfacet, a2, hBd]
    refine ⟨Z, fun t ht => ?_, fun t ht => Z3 t (by rw [hBd]; exact ht), fun t htE => ?_, ?_, fun t htI htne hZt => ?_⟩
    · obtain ⟨_, _, _, _, _, h5, h6⟩ := hZX t ht
      exact ⟨h5, h6⟩
    · -- a vertex of the second kind is not in the support
      obtain ⟨v, hv, hvE⟩ := htE
      by_contra hne
      obtain ⟨A', _, _, _, a4, _, _⟩ := hZX t hne
      rw [a4] at hv
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨⟨C1, hC1, c1, c2⟩, hno⟩ := hXE _ hvE
      obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC1 hE
      refine hno (cfacet χ C1 (u * ρ'⁻¹)) (cfacet_mem_cpf (cluster_iff_full_face.mp hC1).1 _) ?_ ?_
      · rw [hxpl, hplv C1 hC1 ρ' hρ' _ c1]; exact Finset.mem_image_of_mem _ c1
      · have c2' : b ∈ C1 := c2
        rw [hplv C1 hC1 ρ' hρ' _ c2']; exact Finset.mem_image_of_mem _ c2'
    · have h1 := Z2 A ⟨C0, hC0, hAC0⟩ (by rw [hAd, hBd]) fun a ha => hYco a (by rw [hplA a ha]; exact hAY a ha)
      change Z (A.image pl) = 1 ∨ Z (A.image pl) = -1 at h1
      rwa [hAs] at h1
    -- the comparison with another face of the support
    obtain ⟨htXY, hxt, htd⟩ := hIdx.1 htI
    obtain ⟨A'', _, _, a3, a4, _, _⟩ := hZX t hZt
    have hA'' : t.image CPFVtx.root = A'' := by
      rw [a4, Finset.image_image]
      exact (Finset.image_congr fun a _ => rfl).trans Finset.image_id
    obtain ⟨hA'E, hcf', hA'd, hA'Y⟩ := rep t htXY htd
    rw [hA''] at hA'E hcf' hA'd hA'Y
    obtain ⟨hC1, hA'C1, hmax1⟩ := hfc A'' hA'E
    set C1 := fc A'' with hC1def
    obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC1 hE
    set z' := zz t with hz'
    have hsheet : ∀ a ∈ A'', σ z' (lpt χ a) = σ (u * ρ'⁻¹) (lpt χ a) := by
      intro a ha
      have h1 : pl a ∈ cfacet χ A'' z' := by rw [hcf', a4]; exact Finset.mem_image_of_mem _ ha
      have h2 := (mem_cfacet.1 h1).2
      rw [hplv C1 hC1 ρ' hρ' a (hA'C1 ha)] at h2
      exact h2.symm
    have hzv : ∀ v ∈ Y, σ z'⁻¹ v = σ ρ' (σ u⁻¹ v) := by
      intro v hv
      rw [sheet_agree hirr hC1 hA'C1 hA'Y hA'd hsheet v hv, mul_inv_rev, inv_inv, F16.Glue.geometricRepresentation_mul_apply]
    obtain ⟨w0, hw0⟩ := isJ_exists (cs := cs) (χ := χ) hirr ρ₀ (∑ b ∈ E, tt b • lpt χ b)
    have hρw : σ ρ₀ w0 = -θ0 := by
      choose jj hjj using fun b : I →₀ ℝ => isJ_exists (cs := cs) (χ := χ) hirr ρ₀ (lpt χ b)
      have h1 := isJ_sum E tt (fun b => lpt χ b) jj fun b _ => hjj b
      rw [isJ_uniq hw0 h1, map_sum]
      have h2 : ∑ b ∈ E, σ ρ₀ (tt b • jj b) = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_congr rfl fun b hb => by
        rw [map_smul, rho_J hirr hC0 hE hρ₀ hb (hjj b) (hρl b hb)]
      have h3 : ∑ b ∈ B, tt b • rw' C0 b = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_subset hBE fun b hb hn => by
        have : tt b = 0 := by by_contra h; exact hn (Finset.mem_filter.2 ⟨hb, h⟩)
        rw [this, zero_smul]
      rw [h2, ← h3, hθB, neg_neg]
    have huθ : σ u⁻¹ θ = -w0 := by
      have h1 : σ u⁻¹ θ = σ ρ₀⁻¹ θ0 := by rw [mul_inv_rev, F16.Glue.geometricRepresentation_mul_apply]
      rw [h1, ← neg_neg θ0, ← hρw, map_neg, hpin]
    have hts : ht s = G θ0 η := rfl
    have htt' : ht t = -G (σ ρ' w0) η := by
      change G (σ z'⁻¹ θ) η = _
      rw [hzv θ hθY, huθ, map_neg, map_neg, LinearMap.neg_apply]
    have hdom := dominance hirr hE hC0 hC1 hη hρ₀ hρ' htt hw0
    rw [hρw, map_neg, LinearMap.neg_apply] at hdom
    have hkt : key t = toLex (-ht t, OrderDual.toDual (ky nb C1)) := by simp only [key]; rw [hA'']
    have hks : key s = toLex (-ht s, OrderDual.toDual (ky nb C0)) := rfl
    rw [hkt, hks, Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le (show ht s ≤ ht t by rw [hts, htt']; linarith) with hlt | heq
    · exact Or.inl (neg_lt_neg hlt)
    right
    refine ⟨by rw [heq], OrderDual.toDual_lt_toDual.2 ?_⟩
    -- equal heights: the two sheets agree on the flat
    have hvec : σ z⁻¹ θ = σ z'⁻¹ θ := hsep z z' heq
    have hsame := same s hsXY hsd t htXY htd hvec
    by_contra! hkle
    have hsp1 : ∀ a ∈ A'', ∃ cc : (I →₀ ℝ) → ℝ, lpt χ a = ∑ q ∈ A, cc q • lpt χ q := by
      intro a ha
      obtain ⟨cc, hcc⟩ := span_face hirr hC0 hAC0 hAY hAd _ (hA'Y a ha)
      refine ⟨cc, ?_⟩
      have h1 := hsame _ (hA'Y a ha)
      rw [hpin, hcc, map_sum] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun q _ => by rw [map_smul, hpin]
    rcases eq_or_lt_of_le hkle with hkeq | hklt
    · -- the same first cluster
      have hCC : C1 = C0 := ky_inj hnb (cluster_labels hC1) (cluster_labels hC0) hkeq
      have hsub : A'' ⊆ A := by
        intro a ha
        obtain ⟨cc, hcc⟩ := hsp1 a ha
        by_contra hn
        have haC0 : a ∈ C0 := hCC ▸ hA'C1 ha
        have h1 : ∑ q ∈ C0, (if q = a then (1 : ℝ) else 0) • lpt χ q = ∑ q ∈ C0, (if q ∈ A then cc q else 0) • lpt χ q := by
          rw [Finset.sum_eq_single_of_mem a haC0 fun q _ hne => by rw [ite_eq_right hne, zero_smul], ite_eq_left rfl, one_smul, hcc,
            ← Finset.sum_subset hAC0 fun q _ hq => by rw [ite_eq_right hq, zero_smul]]
          exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left hq]
        have h2 := expand_uniq hirr hC0 h1 a haC0
        rw [ite_eq_left rfl, ite_eq_right hn] at h2
        exact one_ne_zero h2
      have hAA : A'' = A := Finset.eq_of_subset_of_card_le hsub (by rw [hAd, hA'd])
      apply htne
      rw [← hcf', ← hcf, hAA]
      refine Finset.image_congr fun a ha => ?_
      have ha' : a ∈ A := ha
      have h1 := hsame _ (hAY a ha')
      rw [hpin] at h1
      have h2 := congrArg (σ z') h1
      rw [hpin'] at h2
      exact congrArg (CPFVtx.mk a) h2
    · -- a later first cluster is impossible
      obtain ⟨k, k1, k2, k3⟩ := ky_diff hnb (cluster_labels hC0) (cluster_labels hC1) hklt
      have hka := hla hC0 k k1
      have hgk := hgg C1 hC1 k hka
      obtain ⟨h1, h2, h3, h4, h5⟩ := first_root hirr hnb hC0 hC1 k1 k2 k3 hgk
      set r := lpt χ k - gg C1 k with hr
      by_cases hkA : k ∈ A
      · -- the label `k` is free, so the coordinate is negative
        have hfk : Free χ C0 k := by
          obtain ⟨C2, hC2, q, hq, hqi⟩ := wall_at_label hC0 k1
          have hqo : ∀ d ∈ C0, d ≠ k → G q (lpt χ d) = 0 := by
            intro d hd hne
            have hd' : d ∈ C2 := by
              by_contra hn
              have : d ∈ C0 \ C2 := Finset.mem_sdiff.2 ⟨hd, hn⟩
              rw [hqi, Finset.mem_singleton] at this
              exact hne this
            rw [G_symm]
            exact hq.2.2.2 d (Finset.mem_inter.2 ⟨hd, hd'⟩)
          have hqk : G q (lpt χ k) ≠ 0 := by
            intro h0
            refine F16.Glue.root_ne_zero cs hq.2.2.1.1 (isG_zero hirr hC0 fun b hb => ?_)
            rw [G_symm]
            by_cases hba : b = k
            · rw [hba]; exact h0
            · exact hqo b hb hba
          refine ⟨q, hq.2.2.1, ?_, hqo⟩
          have hrq : r = (G r (lpt χ k) / G q (lpt χ k)) • q := by
            refine sub_eq_zero.1 (isG_zero hirr hC0 fun b hb => ?_)
            rw [G_symm, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            by_cases hba : b = k
            · rw [hba, div_mul_cancel₀ _ hqk, sub_self]
            · rw [h1 b hb hba, hqo b hb hba, mul_zero, sub_zero]
          by_contra! hle
          have hneg : G q (lpt χ k) < 0 := lt_of_le_of_ne hle hqk
          obtain ⟨i, hi⟩ := wall_root_ne hq.2.2.1
          have h6 := h3 i
          rw [hrq, Finsupp.smul_apply, smul_eq_mul] at h6
          exact absurd h6 (not_le.2 (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg h2 hneg) hi))
        have hek := good k hkA hfk
        have h6 : G r θ0 < 0 := by
          rw [pk r k k1 h1]
          exact mul_neg_of_neg_of_pos hek h2
        have h7 : 0 ≤ G r θ0 := by
          rw [hθB, map_neg, map_sum, neg_nonneg]
          refine Finset.sum_nonpos fun b hb => ?_
          have hbE := hBE hb
          have h8 : G r (rw' C0 b) = rs χ k b * G r (σ ρ₀ (lpt χ b)) := by
            have pick (f : (I →₀ ℝ) → ℝ) : G r (∑ i ∈ C0, f i • lpt χ i) = f k * G r (lpt χ k) := by
              rw [map_sum, Finset.sum_eq_single_of_mem k k1]
              · rw [map_smul, smul_eq_mul]
              · intro d hd hne
                rw [map_smul, h1 d hd hne, smul_zero]
            rw [hρl b hbE]
            have e1 := pick fun i => rs χ i b * X C0 b i
            have e2 := pick fun i => X C0 b i
            rw [e2]
            refine e1.trans ?_
            ring
          -- the two partner elements agree on `l_b`
          have h9 : σ ρ₀ (lpt χ b) = σ ρ' (lpt χ b) := by
            have e1 := hsame _ (hBY b hb)
            rw [hzv _ (hBY b hb), hpin] at e1
            rw [← e1, F16.Glue.geometricRepresentation_mul_apply, hpin]
          have h10 := h5 b (hla hE b hbE) (σ ρ' (lpt χ b)) fun q hq => hρ' q hq b hbE
          rw [map_smul, smul_eq_mul, h8, h9]
          refine mul_nonpos_of_nonneg_of_nonpos (htt b hbE) ?_
          unfold rs
          split
          · rename_i h; have := h10.1 h; linarith
          · rename_i h; have := h10.2 h; linarith
        exact absurd h6 (not_lt.2 h7)
      · -- a new label before all differences fits on the face
        have h6 : ∀ a ∈ A'', G r (lpt χ a) = 0 := by
          intro a ha
          obtain ⟨cc, hcc⟩ := hsp1 a ha
          rw [hcc, map_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [map_smul, h1 q (hAC0 hq) (fun h => hkA (h ▸ hq)), smul_zero]
        have hkC : ∀ q ∈ C1.filter (fun q => nb q < nb k) ∪ A'', q ∈ C1 ∧ Compat χ k q := by
          intro q hq
          have hqC1 : q ∈ C1 := by
            rcases Finset.mem_union.1 hq with h | h
            · exact (Finset.mem_filter.1 h).1
            · exact hA'C1 h
          have hqa := hla hC1 q hqC1
          have hkq : k ≠ q := fun h => k2 (h ▸ hqC1)
          refine ⟨hqC1, ?_⟩
          by_cases hlt : nb q < nb k
          · exact compat_of_mem hC0 k1 ((k3 q hqa hlt).2 hqC1) hkq
          · have hqA : q ∈ A'' := by
              rcases Finset.mem_union.1 hq with h | h
              · exact (hlt (Finset.mem_filter.1 h).2).elim
              · exact h
            have hcol : col χ k ≤ col χ q := by
              by_contra! hh
              exact hlt (hnb.2 q hqa k hka hh)
            by_contra hinc
            refine delta_ne hirr hka hqa hcol hinc ?_
            rw [← h4 q hqC1 hcol]
            exact h6 q hqA
        have hF : insert k (C1.filter (fun q => nb q < nb k) ∪ A'') ∈ gammaC χ := by
          refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun q hq => ?_, fun q hq q' hq' hne => ?_⟩
          · rcases Finset.mem_insert.1 hq with rfl | hq
            · exact hka
            · exact hla hC1 q (hkC q hq).1
          · rcases Finset.mem_insert.1 hq with rfl | hq <;> rcases Finset.mem_insert.1 hq' with rfl | hq'
            · exact (hne rfl).elim
            · exact (hkC q' hq').2
            · exact (F44.Bridge.compat_symm cs hirr χ (hla hC1 q (hkC q hq).1) hka hne).2 (hkC q hq).2
            · exact compat_of_mem hC1 (hkC q hq).1 (hkC q' hq').1 hne
        obtain ⟨C2, hC2, hFC⟩ := extend_face hF
        have hA'C2 : A'' ⊆ C2 := fun q hq => hFC (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq))
        refine absurd (ky_lt hnb (cluster_labels hC2) (cluster_labels hC1) (hFC (Finset.mem_insert_self _ _)) k2 fun q hq hqC2 => ?_) (not_lt.2 (hmax1 C2 hC2 hA'C2))
        have hqa := hla hC1 q hq
        rcases lt_trichotomy (nb k) (nb q) with h | h | h
        · exact h
        · exact (k2 (hnb.1 k hka q hqa h ▸ hq)).elim
        · exact (hqC2 (hFC (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h⟩))))).elim
  -- the order separates the faces
  have keyinj : Set.InjOn key (Idx : Set (Finset (CPFVtx I))) := by
    intro s hs s' hs' he
    obtain ⟨hsX, _, hsd⟩ := hIdx.1 hs
    obtain ⟨hsX', _, hsd'⟩ := hIdx.1 hs'
    have h1 : -ht s = -ht s' := congrArg (fun q : ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ => (ofLex q).1) he
    have h2 : OrderDual.toDual (ky nb (fc (s.image CPFVtx.root))) = OrderDual.toDual (ky nb (fc (s'.image CPFVtx.root))) :=
      congrArg (fun q : ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ => (ofLex q).2) he
    obtain ⟨a1, a2, a3, a4⟩ := rep s hsX hsd
    obtain ⟨b1, b2, b3, b4⟩ := rep s' hsX' hsd'
    obtain ⟨c1, c2, _⟩ := hfc _ a1
    obtain ⟨d1, d2, _⟩ := hfc _ b1
    have hCC := ky_inj hnb (cluster_labels c1) (cluster_labels d1) (OrderDual.toDual.injective h2)
    have hsame := same s hsX hsd s' hsX' hsd' (hsep _ _ (neg_injective h1))
    have hsub : s'.image CPFVtx.root ⊆ s.image CPFVtx.root := by
      intro a ha
      obtain ⟨cc, hcc⟩ := span_face hirr c1 c2 a4 a3 _ (b4 a ha)
      have e1 : lpt χ a = ∑ q ∈ s.image CPFVtx.root, cc q • lpt χ q := by
        have e2 := hsame _ (b4 a ha)
        rw [hpin, hcc, map_sum] at e2
        rw [← e2]
        exact Finset.sum_congr rfl fun q _ => by rw [map_smul, hpin]
      by_contra hn
      have haC0 : a ∈ fc (s.image CPFVtx.root) := hCC ▸ d2 ha
      have e3 : ∑ q ∈ fc (s.image CPFVtx.root), (if q = a then (1 : ℝ) else 0) • lpt χ q =
          ∑ q ∈ fc (s.image CPFVtx.root), (if q ∈ s.image CPFVtx.root then cc q else 0) • lpt χ q := by
        rw [Finset.sum_eq_single_of_mem a haC0 fun q _ hne => by rw [ite_eq_right hne, zero_smul], ite_eq_left rfl, one_smul, e1,
          ← Finset.sum_subset c2 fun q _ hq => by rw [ite_eq_right hq, zero_smul]]
        exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left hq]
      have e4 := expand_uniq hirr c1 e3 a haC0
      rw [ite_eq_left rfl, ite_eq_right hn] at e4
      exact one_ne_zero e4
    have hAA := Finset.eq_of_subset_of_card_le hsub (by rw [a3, b3])
    rw [← a2, ← b2, hAA]
    refine Finset.image_congr fun a ha => ?_
    have e1 := hsame _ (a4 a ha)
    rw [hpin] at e1
    have e2 := congrArg (σ (zz s')) e1
    rw [hpin'] at e2
    exact congrArg (CPFVtx.mk a) e2.symm
  intro c hsup hc
  let P : Finset (CPFVtx I) → (Finset (CPFVtx I) → ℤ) → Prop := fun s Z => (∀ t, Z t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) Z t = 0) ∧
    (∀ t, (∃ v ∈ t, v ∈ XE) → Z t = 0) ∧ (Z s = 1 ∨ Z s = -1) ∧ ∀ t ∈ Idx, t ≠ s → Z t ≠ 0 → key t < key s
  let gch : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ := fun s => if h : ∃ Z, P s Z then h.choose else fun _ => 0
  have gchP : ∀ s, (∃ Z, P s Z) → P s (gch s) := fun s h => by
    have : gch s = h.choose := dite_eq_left h
    rw [this]; exact h.choose_spec
  have g0 : ∀ s, (∀ t, gch s t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) (gch s) t = 0) ∧ (∀ t, (∃ v ∈ t, v ∈ XE) → gch s t = 0) := by
    intro s
    by_cases h : ∃ Z, P s Z
    · obtain ⟨h1, h2, h3, _⟩ := gchP s h
      exact ⟨h1, h2, h3⟩
    · have : gch s = fun _ => 0 := dite_eq_right h
      rw [this]
      exact ⟨fun t ht => (ht rfl).elim, fun t _ => by unfold D; simp, fun _ _ => rfl⟩
  have hsup' : ∀ s, c s ≠ 0 → s ∈ XY ∧ x ∈ s ∧ s.card = d := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hsup s hs
    exact ⟨h1, Finset.singleton_subset_iff.1 h2, h3⟩
  let cycle : (Finset (CPFVtx I) → ℤ) → Prop := fun f => (∀ s, f s ≠ 0 → s ∈ XY) ∧ ∀ t ∈ XY, x ∈ t → t.card + 1 = d → D (verts (cpf cs χ)) f t = 0
  have scal : ∀ (k : ℤ) (f : Finset (CPFVtx I) → ℤ) (t : Finset (CPFVtx I)), D (verts (cpf cs χ)) (fun s => k * f s) t = k * D (verts (cpf cs χ)) f t := by
    intro k f t
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨k, hk⟩ := span_of_unit_last Idx key id gch cycle keyinj (by
      intro f hf q hq k
      refine ⟨fun s hs => ?_, fun t ht hxt htd => ?_⟩
      · by_contra hn
        have h1 : f s = 0 := by by_contra h; exact hn (hf.1 s h)
        have h2 : gch q s = 0 := by by_contra h; exact hn ((g0 q).1 s h).1
        exact hs (by dsimp only; rw [h1, h2, mul_zero, sub_zero])
      · rw [D_sub, hf.2 t ht hxt htd, scal, (g0 q).2.1 t htd, mul_zero, sub_zero]) (by
      intro f hf q hq hfq hlast
      let f' : Finset (CPFVtx I) → ℤ := fun s => if s ∈ XY ∧ x ∈ s ∧ s.card = d then f s else 0
      have hf'I : ∀ s ∈ Idx, f' s = f s := fun s hs => ite_eq_left (hIdx.1 hs)
      have hex := pivot f' (fun s hs => by by_contra hn; exact hs (ite_eq_right hn)) (fun t ht hxt htd => by
        rw [← hf.2 t ht hxt htd]
        unfold D
        refine Finset.sum_congr rfl fun v hv => ?_
        congr 1
        by_cases hXX : insert v t ∈ XY
        · exact ite_eq_left ⟨hXX, Finset.mem_insert_of_mem hxt, by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hv).2]; exact htd⟩
        · have h1 : f (insert v t) = 0 := by by_contra h; exact hXX (hf.1 _ h)
          rw [h1]
          exact ite_eq_right fun h => hXX h.1) q hq (by rw [hf'I q hq]; exact hfq) (fun s' hs' hne hfs => hlast s' hs' hne (by rwa [hf'I s' hs'] at hfs))
      obtain ⟨_, _, _, h4, h5⟩ := gchP q hex
      exact ⟨q, hq, h4, h5⟩) c ⟨fun s hs => (hsup' s hs).1, fun t ht hxt htd => hc t ht (Finset.singleton_subset_iff.2 hxt) htd⟩
  refine ⟨fun s => ∑ q ∈ Idx, k q * gch q s, fun s hs => ?_, fun t _ htd => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨q, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (g0 q).1 s (right_ne_zero_of_mul hne)
  · rw [D_sum]
    exact Finset.sum_eq_zero fun q _ => by rw [scal, (g0 q).2.1 t htd, mul_zero]
  · by_cases hsI : s ∈ Idx
    · exact (hk s hsI).symm
    · have h1 : c s = 0 := by
        by_contra hne
        exact hsI (hIdx.2 (hsup' s hne))
      rw [h1]
      refine Finset.sum_eq_zero fun q _ => ?_
      have : gch q s = 0 := by
        by_contra hne
        obtain ⟨h2, h3⟩ := (g0 q).1 s hne
        exact hsI (hIdx.2 ⟨h2, Finset.singleton_subset_iff.1 hs, h3⟩)
      rw [this, mul_zero]
  · rintro s hsE
    exact Finset.sum_eq_zero fun q _ => by rw [(g0 q).2.2 s hsE, mul_zero]

end Lifted

end QGFan

end ModFanK

section ModFanL

/-! # V. Three deletions on every flat at `m = 1` -/

namespace QGFlats

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

def UNIT_DEL3F : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)), A ⊆ roots cs → ∀ D : Finset (FussVtx B), D.card ≤ 3 →
      IsCM (del (placedIn cs χ 1 (flatOf M A)) D) ∧ dim (del (placedIn cs χ 1 (flatOf M A)) D) + 1 = (Module.finrank ℝ (flatOf M A) : ℤ)

end QGFlats

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open FUSS QGFlats

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The part of the complex on a subspace, in the model of the link cycles. -/
noncomputable def XF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Submodule ℝ (I →₀ ℝ)) : Finset (Finset (CPFVtx I)) := (cpf cs χ).filter fun s => ∀ v ∈ s, v.pt ∈ Y

theorem mem_XF {Y : Submodule ℝ (I →₀ ℝ)} {s : Finset (CPFVtx I)} : s ∈ XF cs χ Y ↔ s ∈ cpf cs χ ∧ ∀ v ∈ s, v.pt ∈ Y := by unfold XF; exact Finset.mem_filter

theorem XF_complex (Y : Submodule ℝ (I →₀ ℝ)) : IsComplex (XF cs χ Y) := by
  obtain ⟨h1, h2⟩ := CpfApi.cpf_isComplex cs χ
  exact ⟨mem_XF.2 ⟨h1, by simp⟩, fun s hs t ht => mem_XF.2 ⟨h2 s (mem_XF.1 hs).1 t ht, fun v hv => (mem_XF.1 hs).2 v (ht hv)⟩⟩

theorem XF_verts {Y : Submodule ℝ (I →₀ ℝ)} {s : Finset (CPFVtx I)} (hs : s ∈ XF cs χ Y) : s ⊆ verts (cpf cs χ) := sub_verts (mem_XF.1 hs).1

theorem upF_image [DecidableEq I] (Y : Submodule ℝ (I →₀ ℝ)) : placedIn cs χ 1 Y = (XF cs χ Y).image (Finset.map up) := by
  ext s
  unfold placedIn
  rw [Finset.mem_filter, up_image, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨t, mem_XF.2 ⟨ht, fun v hv => h _ (Finset.mem_map_of_mem up hv)⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := mem_XF.1 ht
    refine ⟨⟨t, h1, rfl⟩, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    exact h2 w hw

theorem mem_upF [DecidableEq I] {Y : Submodule ℝ (I →₀ ℝ)} {s : Finset (CPFVtx I)} : s.map up ∈ placedIn cs χ 1 Y ↔ s ∈ XF cs χ Y := by
  rw [upF_image, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, he⟩
    rwa [← Finset.map_injective up he]
  · exact fun h => ⟨s, h, rfl⟩

/-- The deletion in the two models. -/
theorem delF_iso [DecidableEq I] (Y : Submodule ℝ (I →₀ ℝ)) (E : Finset (CPFVtx I)) :
    IsCM (del (placedIn cs χ 1 Y) (E.map up)) ↔ IsCM ((XF cs χ Y).filter fun s => Disjoint s E) := by
  classical
  have hc : IsComplex ((XF cs χ Y).filter fun s => Disjoint s E) := by
    obtain ⟨h1, h2⟩ := XF_complex (cs := cs) (χ := χ) Y
    refine ⟨Finset.mem_filter.2 ⟨h1, Finset.disjoint_empty_left _⟩, fun s hs t ht => ?_⟩
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨h2 s a t ht, b.mono_left ht⟩
  have he : ((XF cs χ Y).filter fun s => Disjoint s E).image (Finset.map up) = del (placedIn cs χ 1 Y) (E.map up) := by
    ext s
    unfold del
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, b⟩ := Finset.mem_filter.1 ht
      exact ⟨mem_upF.2 a, (Finset.disjoint_map up).2 b⟩
    · rintro ⟨h1, h2⟩
      rw [upF_image, Finset.mem_image] at h1
      obtain ⟨t, ht, rfl⟩ := h1
      exact ⟨t, Finset.mem_filter.2 ⟨ht, (Finset.disjoint_map up).1 h2⟩, rfl⟩
  have h := F11.Iso.siFacts.image _ _ up _ hc
  rw [← he]
  exact (F11.Iso.siFacts.isCM _ _ _ _ h).symm

/-- The deletion of at most two vertices, in the model of the link cycles. -/
theorem smallF [DecidableEq I] (hirr : IsIrreducible M) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) (E : Finset (CPFVtx I)) (hE : E.card ≤ 2) :
    CMn ((XF cs χ (flatOf M R0)).filter fun s => Disjoint s E) (verts (cpf cs χ)) (Module.finrank ℝ (flatOf M R0)) := by
  classical
  obtain ⟨h1, h2, h3⟩ := QGFlats.full ⟨I, M, W, cs, χ, hirr⟩ 1 le_rfl (A := R0) hR0 (E.map up) (by rw [Finset.card_map]; omega)
  change SHL.Shellable (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)) at h1
  change IsCM (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)) at h2
  change dim (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)) + 1 = (Module.finrank ℝ (flatOf M R0) : ℤ) at h3
  -- purity, moved back
  obtain ⟨N, Fc, _, hcov, hcard, _⟩ := h1
  have hU : ∀ s ∈ (XF cs χ (flatOf M R0)).filter (fun s => Disjoint s E), s ⊆ verts (cpf cs χ) := fun s hs => XF_verts (Finset.mem_filter.1 hs).1
  have hp : ∀ s ∈ (XF cs χ (flatOf M R0)).filter (fun s => Disjoint s E), ∃ t ∈ (XF cs χ (flatOf M R0)).filter (fun s => Disjoint s E), s ⊆ t ∧ t.card = Module.finrank ℝ (flatOf M R0) := by
    intro s hs
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
    have hs' : s.map up ∈ del (placedIn cs χ 1 (flatOf M R0)) (E.map up) := Finset.mem_filter.2 ⟨mem_upF.2 a, (Finset.disjoint_map up).2 b⟩
    obtain ⟨i, hi, hsi⟩ := (hcov _).1 hs'
    have hF := (hcov _).2 ⟨i, hi, le_rfl⟩
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hF
    rw [upF_image, Finset.mem_image] at c1
    obtain ⟨t, ht, he⟩ := c1
    have hc := hcard i hi
    rw [← he] at hsi c2 hc
    rw [Finset.card_map] at hc
    exact ⟨t, Finset.mem_filter.2 ⟨ht, (Finset.disjoint_map up).1 c2⟩, Finset.map_subset_map.1 hsi, by omega⟩
  refine CMn.of_isCM hU ((delF_iso _ E).1 h2) (fun s hs => ?_) hp
  obtain ⟨t, _, hst, htn⟩ := hp s hs
  exact (Finset.card_le_card hst).trans htn.le

/-- the deleted vertices have pairwise compatible labels, and no two of them are joined by an edge. -/
theorem hardF [DecidableEq I] (hirr : IsIrreducible M) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) (hn : 2 ≤ Fintype.card I) (E : Finset (CPFVtx I)) (hEv : ∀ x ∈ E, x ∈ verts (cpf cs χ))
    (hEY : ∀ x ∈ E, x.pt ∈ flatOf M R0) (hE : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (∃ C ∈ clusters χ, x.root ∈ C ∧ y.root ∈ C) ∧ ∀ s ∈ cpf cs χ, x ∈ s → y ∉ s) :
    CMn ((XF cs χ (flatOf M R0)).filter fun s => Disjoint s E) (verts (cpf cs χ)) (Module.finrank ℝ (flatOf M R0)) := by
  classical
  have h0 := smallF (cs := cs) (χ := χ) hirr hR0 ∅ (by simp)
  have h0' : (XF cs χ (flatOf M R0)).filter (fun s => Disjoint s ∅) = XF cs χ (flatOf M R0) := Finset.filter_true_of_mem fun s _ => Finset.disjoint_empty_right s
  rw [h0'] at h0
  refine delete_independent h0 (fun s hs => XF_verts hs) E (fun x hx y hy hxy s hs => (hE x hx y hy hxy).2 s (mem_XF.1 hs).1) fun x hx τ hτ hxτ => ?_
  refine fills_of_vertex h0.1 h0.2.1 (fun y _ => ?_) (fill_flat hirr hn hR0 (hEv x hx) (hEY x hx) _ ?_) hτ hxτ
  · have := smallF (cs := cs) (χ := χ) hirr hR0 {y} (by simp)
    simpa only [Finset.disjoint_singleton_right] using this
  · rintro y ⟨hy, hyx⟩
    exact hE x hx y hy (Ne.symm hyx)

/-- Three deletions. -/
theorem threeF [DecidableEq I] (hirr : IsIrreducible M) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) (D : Finset (FussVtx I)) (hD : D.card ≤ 3) :
    IsCM (del (placedIn cs χ 1 (flatOf M R0)) D) ∧ dim (del (placedIn cs χ 1 (flatOf M R0)) D) + 1 = (Module.finrank ℝ (flatOf M R0) : ℤ) := by
  classical
  let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
  -- only the vertices of the complex matter
  let E : Finset (CPFVtx I) := (verts (cpf cs χ)).filter fun v => up v ∈ D ∧ v.pt ∈ flatOf M R0
  have hEv : ∀ x ∈ E, x ∈ verts (cpf cs χ) := fun x hx => (Finset.mem_filter.1 hx).1
  have hEY : ∀ x ∈ E, x.pt ∈ flatOf M R0 := fun x hx => (Finset.mem_filter.1 hx).2.2
  have hED : del (placedIn cs χ 1 (flatOf M R0)) D = del (placedIn cs χ 1 (flatOf M R0)) (E.map up) := by
    unfold del
    refine Finset.filter_congr fun s hs => ?_
    rw [upF_image, Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Finset.disjoint_left, Finset.disjoint_left]
    refine forall_congr' fun v => forall_congr' fun hv => not_congr ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    refine ⟨fun h => Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨XF_verts ht hw, h, (mem_XF.1 ht).2 w hw⟩), fun h => ?_⟩
    obtain ⟨w', hw', he⟩ := Finset.mem_map.1 h
    rw [← he]
    exact (Finset.mem_filter.1 hw').2.1
  have hEc : E.card ≤ 3 := by
    have : (E.map up).card ≤ D.card := Finset.card_le_card fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      exact (Finset.mem_filter.1 hw).2.1
    rw [Finset.card_map] at this
    omega
  rw [hED]
  have hUU : ∀ s ∈ (XF cs χ (flatOf M R0)).filter (fun s => Disjoint s E), s ⊆ verts (cpf cs χ) := fun s hs => XF_verts (Finset.mem_filter.1 hs).1
  -- from the relative form to the statement
  have fin : CMn ((XF cs χ (flatOf M R0)).filter fun s => Disjoint s E) (verts (cpf cs χ)) (Module.finrank ℝ (flatOf M R0)) →
      IsCM (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)) ∧ dim (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)) + 1 = (Module.finrank ℝ (flatOf M R0) : ℤ) := by
    intro h
    refine ⟨(delF_iso _ E).2 (h.isCM hUU).1, ?_⟩
    have h1 := (h.isCM hUU).2
    have h2 : (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)).sup Finset.card = ((XF cs χ (flatOf M R0)).filter fun s => Disjoint s E).sup Finset.card := by
      apply le_antisymm
      · refine Finset.sup_le fun s hs => ?_
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        rw [upF_image, Finset.mem_image] at a
        obtain ⟨t, ht, rfl⟩ := a
        rw [Finset.card_map]
        exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨ht, (Finset.disjoint_map up).1 b⟩)
      · refine Finset.sup_le fun s hs => ?_
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        have := Finset.le_sup (f := Finset.card) (show s.map up ∈ del (placedIn cs χ 1 (flatOf M R0)) (E.map up) from Finset.mem_filter.2 ⟨mem_upF.2 a, (Finset.disjoint_map up).2 b⟩)
        rwa [Finset.card_map] at this
    unfold dim at h1 ⊢
    rw [h2]
    exact h1
  rcases Nat.lt_or_ge E.card 3 with hlt | hge
  · exact fin (smallF hirr hR0 E (by omega))
  obtain ⟨v1, v2, v3, h12, h13, h23, hE3⟩ := Finset.card_eq_three.1 (le_antisymm hEc hge)
  -- a window without the label of a given vertex
  have hlab (v : CPFVtx I) (hv : v ∈ E) : ((up v).root, (up v).colour) ∈ labelsM cs 1 :=
    (HXFUSS.label_one cs _).2 ⟨((F44.Vert.mem_verts_cpf cs χ v).mp (hEv v hv)).1, rfl⟩
  have hskip (v : CPFVtx I) (hv : v ∈ E) : ∃ k, ∀ a, a = ((up v).root, (up v).colour) → HXFUSS.hh Q ≤ HXFUSS.pos Q (fr k) (ph Q 1 k a) := by
    have hle : HXFUSS.pos Q true (HXFUSS.code Q 1 ((up v).root, (up v).colour)) ≤ 1 * HXFUSS.hh Q + 1 := HXFUSS.pos_le Q 1 (lab_k Q 1 le_rfl 0 (hlab v hv)).1
    refine ⟨HXFUSS.pos Q true (HXFUSS.code Q 1 ((up v).root, (up v).colour)) + 1, fun a ha => ?_⟩
    rw [ha, pos_k Q 1 le_rfl (hlab v hv) _ (by omega), ite_eq_right (by omega)]
    omega
  have hset (K : Finset (Finset (FussVtx I))) : ∀ s, s ∈ del (placedIn cs χ 1 (flatOf M R0)) (E.map up) ↔ s ∈ placedIn cs χ 1 (flatOf M R0) ∧ ∀ v ∈ s, v ∉ (↑(E.map up) : Set (FussVtx I)) := by
    intro s
    unfold del
    rw [Finset.mem_filter, Finset.disjoint_left]
    rfl
  by_cases hpair : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (∃ C ∈ clusters χ, x.root ∈ C ∧ y.root ∈ C) ∧ (∀ s ∈ cpf cs χ, x ∈ s → y ∉ s) ∧ x.root ≠ y.root
  · -- the hard case
    refine fin (hardF hirr hR0 ?_ E hEv hEY fun x hx y hy hxy => ⟨(hpair x hx y hy hxy).1, (hpair x hx y hy hxy).2.1⟩)
    have m1 : v1 ∈ E := by rw [hE3]; simp
    have m2 : v2 ∈ E := by rw [hE3]; simp
    obtain ⟨⟨C, hC, a1, a2⟩, _, hne⟩ := hpair v1 m1 v2 m2 h12
    have h1 := Finset.one_lt_card.2 ⟨_, a1, _, a2, hne⟩
    rw [(cluster_iff_full_face.mp hC).2] at h1
    exact h1
  · -- one pair is harmless: use the window without the third vertex
    push Not at hpair
    obtain ⟨x, hx, y, hy, hxy, hbad⟩ := hpair
    obtain ⟨w, hw, hw3⟩ : ∃ w ∈ E, ∀ v ∈ E, v = x ∨ v = y ∨ v = w := by
      rw [hE3] at hx hy ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨v3, by simp, by tauto⟩
      · exact ⟨v2, by simp, by tauto⟩
      · exact ⟨v3, by simp, by tauto⟩
      · exact (hxy rfl).elim
      · exact ⟨v1, by simp, by tauto⟩
      · exact ⟨v2, by simp, by tauto⟩
      · exact ⟨v1, by simp, by tauto⟩
      · exact (hxy rfl).elim
    by_cases hroot : x.root = y.root
    · -- equal labels: a window without them sees one deletion at most
      obtain ⟨k, hk⟩ := hskip x hx
      obtain ⟨_, r2, r3⟩ := QGFlats.window Q 1 le_rfl (A := R0) hR0 k (↑(E.map up)) (up w) (fun v hv _ hp => by
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
        rcases hw3 v' hv' with rfl | rfl | rfl
        · exact absurd hp (not_lt.2 (hk _ rfl))
        · exact absurd hp (not_lt.2 (hk _ (Prod.ext hroot.symm rfl)))
        · rfl) _ (hset ∅)
      exact ⟨r2, r3⟩
    · obtain ⟨k, hk⟩ := hskip w hw
      obtain ⟨_, r2, r3⟩ := QGFlats.window2 Q 1 le_rfl (A := R0) hR0 k (↑(E.map up)) (up x) (up y) (fun v hv _ hp => by
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
        rcases hw3 v' hv' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hp (not_lt.2 (hk _ rfl))) (fun h => hroot (congrArg Prod.fst h)) (by
        by_cases hC : ∃ C ∈ clusters χ, x.root ∈ C ∧ y.root ∈ C
        · right
          -- the two vertices lie in one face
          have hs : ∃ s ∈ cpf cs χ, x ∈ s ∧ y ∈ s := by
            by_contra! hno
            exact hroot (hbad hC hno)
          obtain ⟨s, hs, hxs, hys⟩ := hs
          obtain ⟨f, _, z, he⟩ := (sheet_k Q 1 le_rfl k (s.map up)).1 (mem_up.2 hs)
          have e1 := ((HXFUSS.mem_sheet Q).1 (he ▸ Finset.mem_map_of_mem up hxs)).2
          have e2 := ((HXFUSS.mem_sheet Q).1 (he ▸ Finset.mem_map_of_mem up hys)).2
          rw [e1, e2]
          exact HXFUSS.bf_grp Q z _ _
        · left
          intro C hC' h1 h2
          have hg : C ∈ gammaM χ 1 := hC'
          rw [HXFUSS.gamma_one χ, Finset.mem_image] at hg
          obtain ⟨f, hf, rfl⟩ := hg
          obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 h1
          obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h2
          obtain ⟨C1, hC1, hsub⟩ := extend_face hf
          have e1 : a = x.root := congrArg Prod.fst hae
          have e2 : b = y.root := congrArg Prod.fst hbe
          exact hC ⟨C1, hC1, e1 ▸ hsub ha, e2 ▸ hsub hb⟩) _ (hset ∅)
      exact ⟨r2, r3⟩

end Lifted

end QGFan

theorem QGFlats.unitProof_DEL3F : QGFlats.UNIT_DEL3F := by
  intro B W _ _ M _ _ cs hM χ A hA D hD
  exact QGFan.threeF hM hA D hD

end ModFanL

section ModFanM

/-! # W. The link cycles generate the top homology of every flat -/

namespace QGFan

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink QGFlats FUSS

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

variable (cs χ) in

def IsLinkCycle (Y : Submodule ℝ (I →₀ ℝ)) (Z : Finset (CPFVtx I) → ℤ) : Prop :=
  ∃ E ∈ clusters χ, ∃ y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ, (∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) ∧ ∃ u : W, ∃ B : Finset (I →₀ ℝ), B ⊆ E ∧
    B.card = Module.finrank ℝ Y ∧ (∀ b ∈ B, σ u (lpt χ b) ∈ Y) ∧
    (∀ s, Z s ≠ 0 → ∃ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) ∧ A.card = B.card ∧ (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) ∧
      s = A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) ∧
    (∀ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) → A.card = B.card → (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) →
      Z (A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) = 1 ∨ Z (A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) = -1) ∧
    ∀ t, t.card + 1 = B.card → D (verts (cpf cs χ)) Z t = 0

/-- and each link cycle of `Y` is supported on the
faces of full size of `Y`. -/
theorem gen_flat (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs)
    (c : Finset (CPFVtx I) → ℤ) (hsup : ∀ s, c s ≠ 0 → s ∈ XF cs χ (flatOf M R0) ∧ s.card = Module.finrank ℝ (flatOf M R0))
    (hc : ∀ t, t.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) c t = 0) :
    ∃ (T : Finset (Finset (CPFVtx I))) (k : Finset (CPFVtx I) → ℤ) (Z : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ),
      (∀ q ∈ T, IsLinkCycle cs χ (flatOf M R0) (Z q) ∧ ∀ s, Z q s ≠ 0 → s ∈ XF cs χ (flatOf M R0) ∧ s.card = Module.finrank ℝ (flatOf M R0)) ∧ ∀ s, c s = ∑ q ∈ T, k q * Z q s := by
  let _ : DecidableEq I := Classical.decEq I
  let : Fintype W := Fintype.ofFinite W
  set Y := flatOf M R0 with hY
  set d := Module.finrank ℝ Y with hd
  let XY := (cpf cs χ).filter fun s => ∀ v ∈ s, v.pt ∈ Y
  have hXY {s : Finset (CPFVtx I)} : s ∈ XY ↔ s ∈ cpf cs χ ∧ ∀ v ∈ s, v.pt ∈ Y := Finset.mem_filter
  have hXYc : ∀ s ∈ XY, ∀ t, t ⊆ s → t ∈ XY := fun s hs t ht => by
    obtain ⟨h1, h2⟩ := hXY.1 hs
    exact hXY.2 ⟨(CpfApi.cpf_isComplex cs χ).2 s h1 t ht, fun v hv => h2 v (ht hv)⟩
  have hla : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  have hpin : ∀ (z : W) (v : I →₀ ℝ), σ z⁻¹ (σ z v) = v := fun z v => F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
  have hpin' : ∀ (z : W) (v : I →₀ ℝ), σ z (σ z⁻¹ v) = v := fun z v => F16.Glue.geometricRepresentation_apply_inv_apply cs _ _
  have hGz : ∀ (z : W) (u v : I →₀ ℝ), G (σ z u) v = G u (σ z⁻¹ v) := fun z u v => by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs z⁻¹, hpin]
  -- the signed row vectors
  choose! gg hgg _ using fun (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ) (b : I →₀ ℝ) (hb : b ∈ aPos cs) => exists_isG hirr hC hb
  choose! X hX using fun (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ) (b : I →₀ ℝ) => expand (cs := cs) (χ := χ) hirr hC (gg C b)
  let rw' : Finset (I →₀ ℝ) → (I →₀ ℝ) → (I →₀ ℝ) := fun C b => ∑ i ∈ C, (rs χ i b * X C b i) • lpt χ i
  -- a generic point near `- x.pt`
  let ι := ((W × (clusters χ) × ((aPos cs).powerset)) ⊕ (W × {r : I →₀ ℝ // r ∈ positiveRoots cs})) ⊕ W
  have hfin : (positiveRoots cs).Finite := by
    refine (Set.finite_range fun q : W × I => σ q.1 (simpleRoot q.2)).subset ?_
    rintro r ⟨⟨w, i, h⟩, _⟩
    exact ⟨(w, i), h⟩
  have : Finite {r : I →₀ ℝ // r ∈ positiveRoots cs} := hfin
  have : Finite ι := inferInstance
  let S : ι → Submodule ℝ (I →₀ ℝ) := fun j => match j with
    | Sum.inl (Sum.inl (z, C, B)) => Submodule.span ℝ ((fun b => σ z (rw' C.1 b)) '' (B.1 : Set (I →₀ ℝ)))
    | Sum.inl (Sum.inr (z, r)) => LinearMap.ker (G (σ z r.1))
    | Sum.inr z => LinearMap.ker (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)))
  obtain ⟨θ, hθY, hgen, hnear⟩ := generic_near χ Y Y.zero_mem S
  have g1 : ∀ r ∈ positiveRoots cs, ∀ z : W, G (σ z r) θ = 0 → ∀ v ∈ Y, G (σ z r) v = 0 := fun r hr z h v hv => hgen (Sum.inl (Sum.inr (z, ⟨r, hr⟩))) h hv
  have g2 : ∀ z : W, σ z θ = θ → ∀ v ∈ Y, σ z v = v := fun z h v hv => by
    have := hgen (Sum.inr z) (show (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))) θ = 0 by rw [LinearMap.sub_apply, h, LinearMap.id_apply, sub_self]) hv
    have h2 : (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))) v = 0 := this
    rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h2
  have g3 : ∀ z : W, ∀ C ∈ clusters χ, ∀ B : Finset (I →₀ ℝ), B ⊆ aPos cs → θ ∈ Submodule.span ℝ ((fun b => σ z (rw' C b)) '' (B : Set (I →₀ ℝ))) →
      Y ≤ Submodule.span ℝ ((fun b => σ z (rw' C b)) '' (B : Set (I →₀ ℝ))) := fun z C hC B hB h => hgen (Sum.inl (Sum.inl (z, ⟨C, hC⟩, ⟨B, Finset.mem_powerset.2 hB⟩))) h
  -- the height vector
  obtain ⟨θ1, hθ1⟩ := exists_unit_simple_pairings cs
  obtain ⟨η, hη0, hsep⟩ : ∃ η : I →₀ ℝ, (∀ i : I, 0 < G η (Finsupp.single i 1)) ∧ ∀ z z' : W, G (σ z⁻¹ θ) η = G (σ z'⁻¹ θ) η → σ z⁻¹ θ = σ z'⁻¹ θ := by
    let dd (q : {q : W × W // σ q.1⁻¹ θ ≠ σ q.2⁻¹ θ}) : I →₀ ℝ := σ q.1.1⁻¹ θ - σ q.1.2⁻¹ θ
    obtain ⟨η, h1, h2⟩ := exists_dominant_avoiding cs hθ1 dd fun q => sub_ne_zero.2 q.2
    refine ⟨η, h1, fun z z' h => ?_⟩
    by_contra hne
    apply h2 ⟨(z, z'), hne⟩
    change G (σ z⁻¹ θ - σ z'⁻¹ θ) η = 0
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have hη : ∀ r ∈ positiveRoots cs, 0 < G r η := fun r hr =>
    (F73.RootApi.mem_positiveRoots_iff_form_pos cs (fun i => by rw [F16.Glue.geometricForm_comm]; exact hη0 i) hr.1).mp hr
  -- the order of the faces
  obtain ⟨nb, hnb⟩ := exists_nb χ
  have hfc : ∀ A : Finset (I →₀ ℝ), ∃ C, (∃ E ∈ clusters χ, A ⊆ E) → C ∈ clusters χ ∧ A ⊆ C ∧ ∀ E ∈ clusters χ, A ⊆ E → ky nb E ≤ ky nb C := by
    intro A
    by_cases h : ∃ E ∈ clusters χ, A ⊆ E
    · obtain ⟨E, hE, hAE⟩ := h
      obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image ((clusters χ).filter fun C => A ⊆ C) (ky nb) ⟨E, Finset.mem_filter.2 ⟨hE, hAE⟩⟩
      obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hC
      exact ⟨C, fun _ => ⟨c1, c2, fun E hE hAE => hmax E (Finset.mem_filter.2 ⟨hE, hAE⟩)⟩⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose fc hfc using hfc
  have hzz : ∀ s : Finset (CPFVtx I), ∃ z : W, s ∈ cpf cs χ → (∃ C ∈ clusters χ, s.image CPFVtx.root ⊆ C) ∧ cfacet χ (s.image CPFVtx.root) z = s := by
    intro s
    by_cases hs : s ∈ cpf cs χ
    · obtain ⟨z, h⟩ := face_rep hs
      exact ⟨z, fun _ => h⟩
    · exact ⟨1, fun h => (hs h).elim⟩
  choose zz hzz using hzz
  let ht : Finset (CPFVtx I) → ℝ := fun s => G (σ (zz s)⁻¹ θ) η
  let key : Finset (CPFVtx I) → ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ := fun s => toLex (-ht s, OrderDual.toDual (ky nb (fc (s.image CPFVtx.root))))
  let Idx := XY.filter fun s => s.card = d
  have hIdx {s : Finset (CPFVtx I)} : s ∈ Idx ↔ s ∈ XY ∧ s.card = d := Finset.mem_filter
  -- the data of a face of full size
  have rep : ∀ s ∈ XY, s.card = d → (∃ C ∈ clusters χ, s.image CPFVtx.root ⊆ C) ∧ cfacet χ (s.image CPFVtx.root) (zz s) = s ∧ (s.image CPFVtx.root).card = d ∧
      ∀ a ∈ s.image CPFVtx.root, σ (zz s) (lpt χ a) ∈ Y := by
    intro s hs hsc
    obtain ⟨h1, h2⟩ := hXY.1 hs
    obtain ⟨h3, h4⟩ := hzz s h1
    refine ⟨h3, h4, ?_, fun a ha => ?_⟩
    · have := card_cfacet (χ := χ) (s.image CPFVtx.root) (zz s)
      rw [h4] at this
      omega
    · have : vtx χ (zz s) a ∈ s := by
        have := Finset.mem_image_of_mem (vtx χ (zz s)) ha
        rwa [show (s.image CPFVtx.root).image (vtx χ (zz s)) = s from h4] at this
      exact h2 _ this
  -- the same vector and the same first cluster give the same face
  have same : ∀ s ∈ XY, s.card = d → ∀ s' ∈ XY, s'.card = d → σ (zz s)⁻¹ θ = σ (zz s')⁻¹ θ → (∀ v ∈ Y, σ (zz s)⁻¹ v = σ (zz s')⁻¹ v) := by
    intro s hs hsc s' hs' hsc' he
    -- `zz s * (zz s')⁻¹` fixes `θ`, so it fixes the flat
    have hfix : σ (zz s * (zz s')⁻¹) θ = θ := by rw [F16.Glue.geometricRepresentation_mul_apply, ← he, hpin']
    have hfixY := g2 _ hfix
    intro v hv
    have := congrArg (σ (zz s)⁻¹) (hfixY v hv)
    rw [F16.Glue.geometricRepresentation_mul_apply, hpin] at this
    exact this.symm
  have pivot : ∀ c : Finset (CPFVtx I) → ℤ, (∀ s, c s ≠ 0 → s ∈ XY ∧ s.card = d) → (∀ t ∈ XY, t.card + 1 = d → D (verts (cpf cs χ)) c t = 0) →
      ∀ s ∈ Idx, c s ≠ 0 → (∀ s' ∈ Idx, s' ≠ s → c s' ≠ 0 → key s' < key s) →
      ∃ Z : Finset (CPFVtx I) → ℤ, (∀ t, Z t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) Z t = 0) ∧ IsLinkCycle cs χ Y Z ∧
        (Z s = 1 ∨ Z s = -1) ∧ ∀ t ∈ Idx, t ≠ s → Z t ≠ 0 → key t < key s := by
    intro c csup ccy s hsI hcs hlast
    obtain ⟨hsXY, hsd⟩ := hIdx.1 hsI
    obtain ⟨hAE, hcf, hAd, hAY⟩ := rep s hsXY hsd
    set A := s.image CPFVtx.root with hA
    set z := zz s with hz
    obtain ⟨hC0, hAC0, hmax0⟩ := hfc A hAE
    set C0 := fc A with hC0def
    set θ0 := σ z⁻¹ θ with hθ0
    obtain ⟨e', he'⟩ := span_face hirr hC0 hAC0 hAY hAd θ hθY
    let e : (I →₀ ℝ) → ℝ := fun a => if a ∈ A then e' a else 0
    have heA : ∀ a, a ∉ A → e a = 0 := fun a ha => ite_eq_right ha
    have hθe : θ0 = ∑ a ∈ C0, e a • lpt χ a := by
      rw [← Finset.sum_subset hAC0 fun a _ ha => by rw [heA a ha, zero_smul], hθ0, he', map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_smul, hpin, show e a = e' a from ite_eq_left ha]
    have hfree := free_of_first hirr hnb hC0 hAC0 hmax0
    have pk : ∀ r : I →₀ ℝ, ∀ k ∈ C0, (∀ d ∈ C0, d ≠ k → G r (lpt χ d) = 0) → G r θ0 = e k * G r (lpt χ k) := by
      intro r k hk h
      rw [hθe, map_sum, Finset.sum_eq_single_of_mem k hk]
      · rw [map_smul, smul_eq_mul]
      · intro d hd hne
        rw [map_smul, h d hd hne, smul_zero]
    -- the coordinates at the free labels of the face are negative
    have good : ∀ k ∈ A, Free χ C0 k → e k < 0 := by
      rintro k hkA ⟨r, hr, hrk, hro⟩
      have hval := pk r k (hAC0 hkA) hro
      have hval' : G (σ z r) θ = e k * G r (lpt χ k) := by rw [hGz, ← hval]
      · by_contra! hek0
        have hek : 0 < e k := by
          refine lt_of_le_of_ne hek0 fun h0 => ?_
          have h1 := g1 r hr z (by rw [hval', ← h0, zero_mul]) _ (hAY k hkA)
          rw [hGz, hpin] at h1
          exact hrk.ne' h1
        let f := A.erase k
        have hfA : f ⊆ A := Finset.erase_subset _ _
        have hfC0 : f ⊆ C0 := hfA.trans hAC0
        have hfree' : ∀ q ∈ C0, q ∉ f → Free χ C0 q := by
          intro q hq hqf
          by_cases hqk : q = k
          · rw [hqk]; exact ⟨r, hr, hrk, hro⟩
          · exact hfree q hq fun h => hqf (Finset.mem_erase.2 ⟨hqk, h⟩)
        let t0 := cfacet χ f z
        have ht0s : t0 ⊆ s := by rw [← hcf]; exact Finset.image_subset_image hfA
        have ht0 : t0 ∈ XY := hXYc s hsXY _ ht0s
        have hfc' : f.card + 1 = d := by rw [Finset.card_erase_add_one hkA, hAd]
        have ht0c : t0.card + 1 = d := by rw [show t0.card = f.card from card_cfacet f z]; exact hfc'
        let vk := vtx χ z k
        have hvk : vk ∉ t0 := fun h => (Finset.mem_erase.1 (mem_cfacet.1 h).1).1 rfl
        have hins : insert vk t0 = s := by
          rw [← hcf]
          change insert (vtx χ z k) (f.image (vtx χ z)) = A.image (vtx χ z)
          rw [← Finset.image_insert, Finset.insert_erase hkA]
        have hsv := sub_verts (hXY.1 hsXY).1
        have hvkU : vk ∈ verts (cpf cs χ) \ t0 := Finset.mem_sdiff.2 ⟨hsv (by rw [← hins]; exact Finset.mem_insert_self _ _), hvk⟩
        obtain ⟨v, hv, hvne, hcv⟩ : ∃ v ∈ verts (cpf cs χ) \ t0, v ≠ vk ∧ c (insert v t0) ≠ 0 := by
          by_contra! hall
          have h1 : D (verts (cpf cs χ)) c t0 = F1.sign (insert vk t0) vk * c (insert vk t0) :=
            Finset.sum_eq_single vk (fun v hv hne => by rw [hall v hv hne, mul_zero]) (fun h => (h hvkU).elim)
          rw [ccy t0 ht0 ht0c, hins] at h1
          rcases mul_eq_zero.1 h1.symm with h | h
          · unfold F1.sign at h
            exact pow_ne_zero _ (by norm_num) h
          · exact hcs h
        have hvt := (Finset.mem_sdiff.1 hv).2
        set s' := insert v t0 with hs'
        have hs'I : s' ∈ Idx := hIdx.2 (csup s' hcv)
        obtain ⟨hs'XY, hs'd⟩ := hIdx.1 hs'I
        have hs'ne : s' ≠ s := by
          intro h
          rw [← hins] at h
          have : v ∈ insert vk t0 := h ▸ Finset.mem_insert_self _ _
          exact (Finset.mem_insert.1 this).elim hvne hvt
        have hkey := hlast s' hs'I hs'ne hcv
        obtain ⟨hA'E, hcf', hA'd, hA'Y⟩ := rep s' hs'XY hs'd
        obtain ⟨hC1, hA'C1, _⟩ := hfc _ hA'E
        have hfA' : ∀ b ∈ f, b ∈ s'.image CPFVtx.root ∧ σ (zz s') (lpt χ b) = σ z (lpt χ b) := by
          intro b hb
          have h1 : vtx χ z b ∈ s' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
          rw [← hcf'] at h1
          obtain ⟨h2, h3⟩ := mem_cfacet.1 h1
          exact ⟨h2, h3.symm⟩
        let w := (zz s')⁻¹ * z
        have hwf : ∀ b ∈ f, σ w (lpt χ b) = lpt χ b := by
          intro b hb
          rw [F16.Glue.geometricRepresentation_mul_apply, ← (hfA' b hb).2, hpin]
        have hθ' : σ (zz s')⁻¹ θ = σ w θ0 := by
          rw [hθ0, F16.Glue.geometricRepresentation_mul_apply, hpin']
        -- residual descent
        have hdrop : 0 ≤ G θ0 η - G (σ w θ0) η := by
          choose! ρ hρ1 hρ2 hρ3 using hfree'
          let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
          let TT := f.image fun a => ((a, 1) : (I →₀ ℝ) × ℕ)
          let NN := (C0.filter fun q => q ∉ f).image fun a => ((a, 1) : (I →₀ ℝ) × ℕ)
          have mT {a : (I →₀ ℝ) × ℕ} : a ∈ TT ↔ a.1 ∈ f ∧ a.2 = 1 := by
            constructor
            · intro h; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact ⟨hb, rfl⟩
            · rintro ⟨h1, h2⟩; exact Finset.mem_image.2 ⟨a.1, h1, Prod.ext rfl h2.symm⟩
          have mN {a : (I →₀ ℝ) × ℕ} : a ∈ NN ↔ (a.1 ∈ C0 ∧ a.1 ∉ f) ∧ a.2 = 1 := by
            constructor
            · intro h; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact ⟨Finset.mem_filter.1 hb, rfl⟩
            · rintro ⟨h1, h2⟩; exact Finset.mem_image.2 ⟨a.1, Finset.mem_filter.2 h1, Prod.ext rfl h2.symm⟩
          have hRes : QGFlats.Residual Q (fun a => lpt χ a.1) (fun _ => 1) TT NN (fun a => ρ a.1) := by
            refine ⟨fun a ha => hρ1 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2, fun a ha b hb hne => ?_, fun a ha => ?_, fun a ha h => (mN.1 ha).1.2 (mT.1 h).1, fun q hq hqT => ?_⟩
            · refine hρ3 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2 b.1 ?_ fun h => hne ?_
              · rcases hb with hb | hb
                · exact hfC0 (mT.1 hb).1
                · exact (mN.1 hb).1.1
              · refine Prod.ext h ?_
                rw [(mN.1 ha).2]
                rcases hb with hb | hb
                · exact (mT.1 hb).2
                · exact (mN.1 hb).2
            · rw [one_mul]
              exact hρ2 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2
            · have hqf : ∀ b ∈ C0, b ∈ f → G q (lpt χ b) = 0 := fun b _ hb => hqT (b, 1) (mT.2 ⟨hb, rfl⟩)
              have hqp := residual_pos hirr hC0 (f := f) (fun q hq hqf => ⟨ρ q, hρ1 q hq hqf, hρ2 q hq hqf, hρ3 q hq hqf⟩) hq hqf
              refine ⟨fun a => G q (lpt χ a.1) / G (ρ a.1) (lpt χ a.1), fun a ha => div_nonneg (hqp a.1 (mN.1 ha).1.1) (hρ2 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2).le, ?_⟩
              rw [Finset.sum_image fun a _ b _ h => congrArg Prod.fst h]
              refine sub_eq_zero.1 (isG_zero hirr hC0 fun b hb => ?_)
              rw [G_symm, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
              by_cases hbf : b ∈ f
              · rw [hqf b hb hbf, Finset.sum_eq_zero, sub_zero]
                intro a ha
                obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
                rw [map_smul, LinearMap.smul_apply, hρ3 a a1 a2 b hb (fun h => a2 (h ▸ hbf)), smul_zero]
              · rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.2 ⟨hb, hbf⟩)]
                · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hρ2 b hb hbf).ne', sub_self]
                · intro a ha hne
                  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
                  rw [map_smul, LinearMap.smul_apply, hρ3 a a1 a2 b hb hne.symm, smul_zero]
          obtain ⟨cc, hcc, hce⟩ := hRes.descend (v := θ0) (fun q hq hqT => by
            have hqf : ∀ b ∈ C0, b ∈ f → G q (lpt χ b) = 0 := fun b _ hb => hqT (b, 1) (mT.2 ⟨hb, rfl⟩)
            have hqp := residual_pos hirr hC0 (f := f) (fun q hq hqf => ⟨ρ q, hρ1 q hq hqf, hρ2 q hq hqf, hρ3 q hq hqf⟩) hq hqf
            change 0 ≤ G q θ0
            rw [hθe, map_sum]
            refine Finset.sum_nonneg fun b hb => ?_
            rw [map_smul, smul_eq_mul]
            by_cases hbA : b ∈ A
            · by_cases hbk : b = k
              · rw [hbk]; exact mul_nonneg hek.le (hqp k (hAC0 hkA))
              · rw [hqf b hb (Finset.mem_erase.2 ⟨hbk, hbA⟩), mul_zero]
            · rw [heA b hbA, zero_mul]) w (fun a ha => hwf a.1 (mT.1 ha).1)
          have h1 : G θ0 η - G (σ w θ0) η = G (θ0 - σ w θ0) η := by rw [map_sub, LinearMap.sub_apply]
          rw [h1]
          have h2 : θ0 - σ w θ0 = ∑ a ∈ NN, cc a • ρ a.1 := hce
          rw [h2, map_sum, LinearMap.sum_apply]
          refine Finset.sum_nonneg fun a ha => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact mul_nonneg (hcc a ha) (hη _ (hρ1 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2)).le
        have hkyle : ky nb (fc (s'.image CPFVtx.root)) ≤ ky nb C0 := by
          by_cases h : fc (s'.image CPFVtx.root) = C0
          · rw [h]
          · exact (first_of_free hirr hnb hC0 hfC0 hfree' _ hC1 (fun b hb => hA'C1 (hfA' b hb).1) h).le
        rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨_, h⟩
        · have h1 : -ht s' < -ht s := h
          have h2 : ht s' = G (σ w θ0) η := by simp only [ht]; rw [hθ']
          have h3 : ht s = G θ0 η := rfl
          linarith
        · exact absurd hkyle (not_le.2 (OrderDual.toDual_lt_toDual.1 h))
    -- the column cluster
    obtain ⟨E, hE, tt, htt, hrow⟩ := row_cover hirr hC0 fun i => -e i
    have hXG : ∀ b ∈ E, IsG χ C0 b (∑ i ∈ C0, X C0 b i • lpt χ i) := fun b hb => by rw [← hX C0 hC0 b]; exact hgg C0 hC0 b (hla hE b hb)
    have hrowX := hrow (X C0) hXG
    obtain ⟨ρ₀, hρ₀⟩ := HXP6S3Aux.partner_exists hirr hC0 hE
    have hρl : ∀ b ∈ E, σ ρ₀ (lpt χ b) = ∑ i ∈ C0, X C0 b i • lpt χ i := fun b hb => isG_uniq hirr hC0 (fun q hq => hρ₀ q hq b hb) (hXG b hb)
    let B := E.filter fun b => tt b ≠ 0
    have hBE : B ⊆ E := Finset.filter_subset _ _
    have hBz : ∀ b ∈ B, ∀ i ∈ C0, i ∉ A → X C0 b i = 0 := by
      intro b hb i hi hiA
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      have h1 := hrowX i hi
      rw [heA i hiA, neg_zero] at h1
      have h2 : tt b * (rs χ i b * X C0 b i) = 0 := by
        rcases row_signed hirr hC0 hE hi hXG with h | h
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun q hq => mul_nonneg (htt q hq) (h q hq)).1 h1 b b1
        · exact (Finset.sum_eq_zero_iff_of_nonpos fun q hq => mul_nonpos_of_nonneg_of_nonpos (htt q hq) (h q hq)).1 h1 b b1
      have h3 : rs χ i b ≠ 0 := by unfold rs; split <;> norm_num
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left b2)).resolve_left h3
    let u := z * ρ₀
    have hBY : ∀ b ∈ B, σ u (lpt χ b) ∈ Y := by
      intro b hb
      rw [F16.Glue.geometricRepresentation_mul_apply, hρl b (hBE hb), map_sum]
      refine Y.sum_mem fun i hi => ?_
      rw [map_smul]
      by_cases hiA : i ∈ A
      · exact Y.smul_mem _ (hAY i hiA)
      · rw [hBz b hb i hi hiA, zero_smul]; exact Y.zero_mem
    have hθB : θ0 = -∑ b ∈ B, tt b • rw' C0 b := by
      have h1 : ∑ b ∈ B, tt b • rw' C0 b = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_subset hBE fun b hb hn => by
        have : tt b = 0 := by by_contra h; exact hn (Finset.mem_filter.2 ⟨hb, h⟩)
        rw [this, zero_smul]
      rw [h1, hθe]
      simp only [rw', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_smul, hrowX i hi, neg_smul, neg_neg]
    have hBd : B.card = d := by
      apply le_antisymm
      · have hind : LinearIndependent ℝ fun b : B => (⟨σ u (lpt χ b.1), hBY b.1 b.2⟩ : Y) := LinearIndependent.of_comp Y.subtype (ind_lpt hirr hE hBE u)
        have := hind.fintype_card_le_finrank
        rwa [Fintype.card_coe] at this
      · have hmem : θ ∈ Submodule.span ℝ ((fun b => σ z (rw' C0 b)) '' (B : Set (I →₀ ℝ))) := by
          have h1 : θ = -∑ b ∈ B, tt b • σ z (rw' C0 b) := by
            have := congrArg (σ z) hθB
            rw [hθ0, hpin', map_neg, map_sum] at this
            rw [this]
            simp only [map_smul]
          rw [h1]
          exact Submodule.neg_mem _ (Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩))
        have h2 := g3 z C0 hC0 B (fun b hb => hla hE b (hBE hb)) hmem
        rw [← Finset.coe_image] at h2
        exact (Submodule.finrank_mono h2).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)
    obtain ⟨y, hy⟩ := exists_col (cs := cs) hirr hE
    obtain ⟨Z, Z1, Z2, Z3⟩ := flat_link hirr hn hE hy u B hBE
    let pl : (I →₀ ℝ) → CPFVtx I := fun a => ⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩
    have hplv : ∀ C' ∈ clusters χ, ∀ ρ' : W, Partner χ C' E ρ' → ∀ a ∈ C', pl a = vtx χ (u * ρ'⁻¹) a := by
      intro C' hC' ρ' hρ' a ha
      have h1 := isH_uniq hirr hE (hy a (hla hC' a ha)) (h_of_partner hρ' ha)
      change CPFVtx.mk a (σ u (∑ d ∈ E, y a d • lpt χ d)) = CPFVtx.mk a (σ (u * ρ'⁻¹) (lpt χ a))
      rw [h1]
      exact congrArg (CPFVtx.mk a) (F16.Glue.geometricRepresentation_mul_apply cs u ρ'⁻¹ _).symm
    -- coordinates in the span of `B` and points in the flat
    have hcoY : ∀ a, (∀ q ∈ E, q ∉ B → y a q = 0) → (pl a).pt ∈ Y := by
      intro a h
      change σ u (∑ d ∈ E, y a d • lpt χ d) ∈ Y
      rw [map_sum]
      refine Y.sum_mem fun q hq => ?_
      rw [map_smul]
      by_cases hqB : q ∈ B
      · exact Y.smul_mem _ (hBY q hqB)
      · rw [h q hq hqB, zero_smul]; exact Y.zero_mem
    have hYco : ∀ a, (pl a).pt ∈ Y → ∀ q ∈ E, q ∉ B → y a q = 0 := by
      intro a h q hq hqB
      obtain ⟨cc, hcc⟩ := span_face hirr hE hBE hBY hBd _ h
      have h1 : ∑ d ∈ E, y a d • lpt χ d = ∑ d ∈ E, (if d ∈ B then cc d else 0) • lpt χ d := by
        have := congrArg (σ u⁻¹) hcc
        change σ u⁻¹ (σ u (∑ d ∈ E, y a d • lpt χ d)) = _ at this
        rw [hpin, map_sum] at this
        rw [this, ← Finset.sum_subset hBE fun d _ hd => by rw [ite_eq_right hd, zero_smul]]
        exact Finset.sum_congr rfl fun d hd => by rw [map_smul, hpin, ite_eq_left hd]
      have := expand_uniq hirr hE h1 q hq
      rwa [ite_eq_right hqB] at this
    have hplA : ∀ a ∈ A, pl a = vtx χ z a := by
      intro a ha
      rw [hplv C0 hC0 ρ₀ hρ₀ a (hAC0 ha)]
      simp only [u, mul_inv_cancel_right]
    have hAs : A.image pl = s := by rw [← hcf]; exact Finset.image_congr fun a ha => hplA a ha
    have hZX : ∀ t, Z t ≠ 0 → ∃ A' : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A' ⊆ C) ∧ A'.card = d ∧ (∀ a ∈ A', (pl a).pt ∈ Y) ∧ t = A'.image pl ∧ t ∈ XY ∧ t.card = d := by
      intro t htne
      obtain ⟨A', ⟨C', hC', hAC'⟩, a2, a3, a4⟩ := Z1 t htne
      have h1 : ∀ a ∈ A', (pl a).pt ∈ Y := fun a ha => hcoY a (a3 a ha)
      obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC' hE
      have h2 : t = cfacet χ A' (u * ρ'⁻¹) := by rw [a4]; exact Finset.image_congr fun a ha => hplv C' hC' ρ' hρ' a (hAC' ha)
      refine ⟨A', ⟨C', hC', hAC'⟩, by rw [a2, hBd], h1, a4, hXY.2 ⟨?_, fun v hv => ?_⟩, ?_⟩
      · rw [h2]
        exact cfacet_mem_cpf ((CpfApi.gammaC_isComplex cs χ).2 _ (cluster_iff_full_face.mp hC').1 _ hAC') _
      · rw [a4] at hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
        exact h1 a ha
      · rw [h2, card_cfacet, a2, hBd]
    refine ⟨Z, fun t ht => ?_, fun t ht => Z3 t (by rw [hBd]; exact ht), ⟨E, hE, y, hy, u, B, hBE, hBd, hBY, Z1, Z2, Z3⟩, ?_, fun t htI htne hZt => ?_⟩
    · obtain ⟨_, _, _, _, _, h5, h6⟩ := hZX t ht
      exact ⟨h5, h6⟩
    · have h1 := Z2 A ⟨C0, hC0, hAC0⟩ (by rw [hAd, hBd]) fun a ha => hYco a (by rw [hplA a ha]; exact hAY a ha)
      change Z (A.image pl) = 1 ∨ Z (A.image pl) = -1 at h1
      rwa [hAs] at h1
    -- the comparison with another face of the support
    obtain ⟨htXY, htd⟩ := hIdx.1 htI
    obtain ⟨A'', _, _, a3, a4, _, _⟩ := hZX t hZt
    have hA'' : t.image CPFVtx.root = A'' := by
      rw [a4, Finset.image_image]
      exact (Finset.image_congr fun a _ => rfl).trans Finset.image_id
    obtain ⟨hA'E, hcf', hA'd, hA'Y⟩ := rep t htXY htd
    rw [hA''] at hA'E hcf' hA'd hA'Y
    obtain ⟨hC1, hA'C1, hmax1⟩ := hfc A'' hA'E
    set C1 := fc A'' with hC1def
    obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC1 hE
    set z' := zz t with hz'
    have hsheet : ∀ a ∈ A'', σ z' (lpt χ a) = σ (u * ρ'⁻¹) (lpt χ a) := by
      intro a ha
      have h1 : pl a ∈ cfacet χ A'' z' := by rw [hcf', a4]; exact Finset.mem_image_of_mem _ ha
      have h2 := (mem_cfacet.1 h1).2
      rw [hplv C1 hC1 ρ' hρ' a (hA'C1 ha)] at h2
      exact h2.symm
    have hzv : ∀ v ∈ Y, σ z'⁻¹ v = σ ρ' (σ u⁻¹ v) := by
      intro v hv
      rw [sheet_agree hirr hC1 hA'C1 hA'Y hA'd hsheet v hv, mul_inv_rev, inv_inv, F16.Glue.geometricRepresentation_mul_apply]
    obtain ⟨w0, hw0⟩ := isJ_exists (cs := cs) (χ := χ) hirr ρ₀ (∑ b ∈ E, tt b • lpt χ b)
    have hρw : σ ρ₀ w0 = -θ0 := by
      choose jj hjj using fun b : I →₀ ℝ => isJ_exists (cs := cs) (χ := χ) hirr ρ₀ (lpt χ b)
      have h1 := isJ_sum E tt (fun b => lpt χ b) jj fun b _ => hjj b
      rw [isJ_uniq hw0 h1, map_sum]
      have h2 : ∑ b ∈ E, σ ρ₀ (tt b • jj b) = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_congr rfl fun b hb => by
        rw [map_smul, rho_J hirr hC0 hE hρ₀ hb (hjj b) (hρl b hb)]
      have h3 : ∑ b ∈ B, tt b • rw' C0 b = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_subset hBE fun b hb hn => by
        have : tt b = 0 := by by_contra h; exact hn (Finset.mem_filter.2 ⟨hb, h⟩)
        rw [this, zero_smul]
      rw [h2, ← h3, hθB, neg_neg]
    have huθ : σ u⁻¹ θ = -w0 := by
      have h1 : σ u⁻¹ θ = σ ρ₀⁻¹ θ0 := by rw [mul_inv_rev, F16.Glue.geometricRepresentation_mul_apply]
      rw [h1, ← neg_neg θ0, ← hρw, map_neg, hpin]
    have hts : ht s = G θ0 η := rfl
    have htt' : ht t = -G (σ ρ' w0) η := by
      change G (σ z'⁻¹ θ) η = _
      rw [hzv θ hθY, huθ, map_neg, map_neg, LinearMap.neg_apply]
    have hdom := dominance hirr hE hC0 hC1 hη hρ₀ hρ' htt hw0
    rw [hρw, map_neg, LinearMap.neg_apply] at hdom
    have hkt : key t = toLex (-ht t, OrderDual.toDual (ky nb C1)) := by simp only [key]; rw [hA'']
    have hks : key s = toLex (-ht s, OrderDual.toDual (ky nb C0)) := rfl
    rw [hkt, hks, Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le (show ht s ≤ ht t by rw [hts, htt']; linarith) with hlt | heq
    · exact Or.inl (neg_lt_neg hlt)
    right
    refine ⟨by rw [heq], OrderDual.toDual_lt_toDual.2 ?_⟩
    -- equal heights: the two sheets agree on the flat
    have hvec : σ z⁻¹ θ = σ z'⁻¹ θ := hsep z z' heq
    have hsame := same s hsXY hsd t htXY htd hvec
    by_contra! hkle
    have hsp1 : ∀ a ∈ A'', ∃ cc : (I →₀ ℝ) → ℝ, lpt χ a = ∑ q ∈ A, cc q • lpt χ q := by
      intro a ha
      obtain ⟨cc, hcc⟩ := span_face hirr hC0 hAC0 hAY hAd _ (hA'Y a ha)
      refine ⟨cc, ?_⟩
      have h1 := hsame _ (hA'Y a ha)
      rw [hpin, hcc, map_sum] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun q _ => by rw [map_smul, hpin]
    rcases eq_or_lt_of_le hkle with hkeq | hklt
    · -- the same first cluster
      have hCC : C1 = C0 := ky_inj hnb (cluster_labels hC1) (cluster_labels hC0) hkeq
      have hsub : A'' ⊆ A := by
        intro a ha
        obtain ⟨cc, hcc⟩ := hsp1 a ha
        by_contra hn
        have haC0 : a ∈ C0 := hCC ▸ hA'C1 ha
        have h1 : ∑ q ∈ C0, (if q = a then (1 : ℝ) else 0) • lpt χ q = ∑ q ∈ C0, (if q ∈ A then cc q else 0) • lpt χ q := by
          rw [Finset.sum_eq_single_of_mem a haC0 fun q _ hne => by rw [ite_eq_right hne, zero_smul], ite_eq_left rfl, one_smul, hcc,
            ← Finset.sum_subset hAC0 fun q _ hq => by rw [ite_eq_right hq, zero_smul]]
          exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left hq]
        have h2 := expand_uniq hirr hC0 h1 a haC0
        rw [ite_eq_left rfl, ite_eq_right hn] at h2
        exact one_ne_zero h2
      have hAA : A'' = A := Finset.eq_of_subset_of_card_le hsub (by rw [hAd, hA'd])
      apply htne
      rw [← hcf', ← hcf, hAA]
      refine Finset.image_congr fun a ha => ?_
      have ha' : a ∈ A := ha
      have h1 := hsame _ (hAY a ha')
      rw [hpin] at h1
      have h2 := congrArg (σ z') h1
      rw [hpin'] at h2
      exact congrArg (CPFVtx.mk a) h2
    · -- a later first cluster is impossible
      obtain ⟨k, k1, k2, k3⟩ := ky_diff hnb (cluster_labels hC0) (cluster_labels hC1) hklt
      have hka := hla hC0 k k1
      have hgk := hgg C1 hC1 k hka
      obtain ⟨h1, h2, h3, h4, h5⟩ := first_root hirr hnb hC0 hC1 k1 k2 k3 hgk
      set r := lpt χ k - gg C1 k with hr
      by_cases hkA : k ∈ A
      · -- the label `k` is free, so the coordinate is negative
        have hfk : Free χ C0 k := by
          obtain ⟨C2, hC2, q, hq, hqi⟩ := wall_at_label hC0 k1
          have hqo : ∀ d ∈ C0, d ≠ k → G q (lpt χ d) = 0 := by
            intro d hd hne
            have hd' : d ∈ C2 := by
              by_contra hn
              have : d ∈ C0 \ C2 := Finset.mem_sdiff.2 ⟨hd, hn⟩
              rw [hqi, Finset.mem_singleton] at this
              exact hne this
            rw [G_symm]
            exact hq.2.2.2 d (Finset.mem_inter.2 ⟨hd, hd'⟩)
          have hqk : G q (lpt χ k) ≠ 0 := by
            intro h0
            refine F16.Glue.root_ne_zero cs hq.2.2.1.1 (isG_zero hirr hC0 fun b hb => ?_)
            rw [G_symm]
            by_cases hba : b = k
            · rw [hba]; exact h0
            · exact hqo b hb hba
          refine ⟨q, hq.2.2.1, ?_, hqo⟩
          have hrq : r = (G r (lpt χ k) / G q (lpt χ k)) • q := by
            refine sub_eq_zero.1 (isG_zero hirr hC0 fun b hb => ?_)
            rw [G_symm, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            by_cases hba : b = k
            · rw [hba, div_mul_cancel₀ _ hqk, sub_self]
            · rw [h1 b hb hba, hqo b hb hba, mul_zero, sub_zero]
          by_contra! hle
          have hneg : G q (lpt χ k) < 0 := lt_of_le_of_ne hle hqk
          obtain ⟨i, hi⟩ := wall_root_ne hq.2.2.1
          have h6 := h3 i
          rw [hrq, Finsupp.smul_apply, smul_eq_mul] at h6
          exact absurd h6 (not_le.2 (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg h2 hneg) hi))
        have hek := good k hkA hfk
        have h6 : G r θ0 < 0 := by
          rw [pk r k k1 h1]
          exact mul_neg_of_neg_of_pos hek h2
        have h7 : 0 ≤ G r θ0 := by
          rw [hθB, map_neg, map_sum, neg_nonneg]
          refine Finset.sum_nonpos fun b hb => ?_
          have hbE := hBE hb
          have h8 : G r (rw' C0 b) = rs χ k b * G r (σ ρ₀ (lpt χ b)) := by
            have pick (f : (I →₀ ℝ) → ℝ) : G r (∑ i ∈ C0, f i • lpt χ i) = f k * G r (lpt χ k) := by
              rw [map_sum, Finset.sum_eq_single_of_mem k k1]
              · rw [map_smul, smul_eq_mul]
              · intro d hd hne
                rw [map_smul, h1 d hd hne, smul_zero]
            rw [hρl b hbE]
            have e1 := pick fun i => rs χ i b * X C0 b i
            have e2 := pick fun i => X C0 b i
            rw [e2]
            refine e1.trans ?_
            ring
          -- the two partner elements agree on `l_b`
          have h9 : σ ρ₀ (lpt χ b) = σ ρ' (lpt χ b) := by
            have e1 := hsame _ (hBY b hb)
            rw [hzv _ (hBY b hb), hpin] at e1
            rw [← e1, F16.Glue.geometricRepresentation_mul_apply, hpin]
          have h10 := h5 b (hla hE b hbE) (σ ρ' (lpt χ b)) fun q hq => hρ' q hq b hbE
          rw [map_smul, smul_eq_mul, h8, h9]
          refine mul_nonpos_of_nonneg_of_nonpos (htt b hbE) ?_
          unfold rs
          split
          · rename_i h; have := h10.1 h; linarith
          · rename_i h; have := h10.2 h; linarith
        exact absurd h6 (not_lt.2 h7)
      · -- a new label before all differences fits on the face
        have h6 : ∀ a ∈ A'', G r (lpt χ a) = 0 := by
          intro a ha
          obtain ⟨cc, hcc⟩ := hsp1 a ha
          rw [hcc, map_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [map_smul, h1 q (hAC0 hq) (fun h => hkA (h ▸ hq)), smul_zero]
        have hkC : ∀ q ∈ C1.filter (fun q => nb q < nb k) ∪ A'', q ∈ C1 ∧ Compat χ k q := by
          intro q hq
          have hqC1 : q ∈ C1 := by
            rcases Finset.mem_union.1 hq with h | h
            · exact (Finset.mem_filter.1 h).1
            · exact hA'C1 h
          have hqa := hla hC1 q hqC1
          have hkq : k ≠ q := fun h => k2 (h ▸ hqC1)
          refine ⟨hqC1, ?_⟩
          by_cases hlt : nb q < nb k
          · exact compat_of_mem hC0 k1 ((k3 q hqa hlt).2 hqC1) hkq
          · have hqA : q ∈ A'' := by
              rcases Finset.mem_union.1 hq with h | h
              · exact (hlt (Finset.mem_filter.1 h).2).elim
              · exact h
            have hcol : col χ k ≤ col χ q := by
              by_contra! hh
              exact hlt (hnb.2 q hqa k hka hh)
            by_contra hinc
            refine delta_ne hirr hka hqa hcol hinc ?_
            rw [← h4 q hqC1 hcol]
            exact h6 q hqA
        have hF : insert k (C1.filter (fun q => nb q < nb k) ∪ A'') ∈ gammaC χ := by
          refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun q hq => ?_, fun q hq q' hq' hne => ?_⟩
          · rcases Finset.mem_insert.1 hq with rfl | hq
            · exact hka
            · exact hla hC1 q (hkC q hq).1
          · rcases Finset.mem_insert.1 hq with rfl | hq <;> rcases Finset.mem_insert.1 hq' with rfl | hq'
            · exact (hne rfl).elim
            · exact (hkC q' hq').2
            · exact (F44.Bridge.compat_symm cs hirr χ (hla hC1 q (hkC q hq).1) hka hne).2 (hkC q hq).2
            · exact compat_of_mem hC1 (hkC q hq).1 (hkC q' hq').1 hne
        obtain ⟨C2, hC2, hFC⟩ := extend_face hF
        have hA'C2 : A'' ⊆ C2 := fun q hq => hFC (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq))
        refine absurd (ky_lt hnb (cluster_labels hC2) (cluster_labels hC1) (hFC (Finset.mem_insert_self _ _)) k2 fun q hq hqC2 => ?_) (not_lt.2 (hmax1 C2 hC2 hA'C2))
        have hqa := hla hC1 q hq
        rcases lt_trichotomy (nb k) (nb q) with h | h | h
        · exact h
        · exact (k2 (hnb.1 k hka q hqa h ▸ hq)).elim
        · exact (hqC2 (hFC (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h⟩))))).elim
  -- the order separates the faces
  have keyinj : Set.InjOn key (Idx : Set (Finset (CPFVtx I))) := by
    intro s hs s' hs' he
    obtain ⟨hsX, hsd⟩ := hIdx.1 hs
    obtain ⟨hsX', hsd'⟩ := hIdx.1 hs'
    have h1 : -ht s = -ht s' := congrArg (fun q : ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ => (ofLex q).1) he
    have h2 : OrderDual.toDual (ky nb (fc (s.image CPFVtx.root))) = OrderDual.toDual (ky nb (fc (s'.image CPFVtx.root))) :=
      congrArg (fun q : ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ => (ofLex q).2) he
    obtain ⟨a1, a2, a3, a4⟩ := rep s hsX hsd
    obtain ⟨b1, b2, b3, b4⟩ := rep s' hsX' hsd'
    obtain ⟨c1, c2, _⟩ := hfc _ a1
    obtain ⟨d1, d2, _⟩ := hfc _ b1
    have hCC := ky_inj hnb (cluster_labels c1) (cluster_labels d1) (OrderDual.toDual.injective h2)
    have hsame := same s hsX hsd s' hsX' hsd' (hsep _ _ (neg_injective h1))
    have hsub : s'.image CPFVtx.root ⊆ s.image CPFVtx.root := by
      intro a ha
      obtain ⟨cc, hcc⟩ := span_face hirr c1 c2 a4 a3 _ (b4 a ha)
      have e1 : lpt χ a = ∑ q ∈ s.image CPFVtx.root, cc q • lpt χ q := by
        have e2 := hsame _ (b4 a ha)
        rw [hpin, hcc, map_sum] at e2
        rw [← e2]
        exact Finset.sum_congr rfl fun q _ => by rw [map_smul, hpin]
      by_contra hn
      have haC0 : a ∈ fc (s.image CPFVtx.root) := hCC ▸ d2 ha
      have e3 : ∑ q ∈ fc (s.image CPFVtx.root), (if q = a then (1 : ℝ) else 0) • lpt χ q =
          ∑ q ∈ fc (s.image CPFVtx.root), (if q ∈ s.image CPFVtx.root then cc q else 0) • lpt χ q := by
        rw [Finset.sum_eq_single_of_mem a haC0 fun q _ hne => by rw [ite_eq_right hne, zero_smul], ite_eq_left rfl, one_smul, e1,
          ← Finset.sum_subset c2 fun q _ hq => by rw [ite_eq_right hq, zero_smul]]
        exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left hq]
      have e4 := expand_uniq hirr c1 e3 a haC0
      rw [ite_eq_left rfl, ite_eq_right hn] at e4
      exact one_ne_zero e4
    have hAA := Finset.eq_of_subset_of_card_le hsub (by rw [a3, b3])
    rw [← a2, ← b2, hAA]
    refine Finset.image_congr fun a ha => ?_
    have e1 := hsame _ (a4 a ha)
    rw [hpin] at e1
    have e2 := congrArg (σ (zz s')) e1
    rw [hpin'] at e2
    exact congrArg (CPFVtx.mk a) e2.symm
  let P : Finset (CPFVtx I) → (Finset (CPFVtx I) → ℤ) → Prop := fun s Z => (∀ t, Z t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) Z t = 0) ∧
    IsLinkCycle cs χ Y Z ∧ (Z s = 1 ∨ Z s = -1) ∧ ∀ t ∈ Idx, t ≠ s → Z t ≠ 0 → key t < key s
  let gch : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ := fun s => if h : ∃ Z, P s Z then h.choose else fun _ => 0
  have gchP : ∀ s, (∃ Z, P s Z) → P s (gch s) := fun s h => by
    have : gch s = h.choose := dite_eq_left h
    rw [this]; exact h.choose_spec
  have g0 : ∀ s, (∀ t, gch s t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) (gch s) t = 0) := by
    intro s
    by_cases h : ∃ Z, P s Z
    · obtain ⟨h1, h2, _⟩ := gchP s h
      exact ⟨h1, h2⟩
    · have : gch s = fun _ => 0 := dite_eq_right h
      rw [this]
      exact ⟨fun t ht => (ht rfl).elim, fun t _ => by unfold D; simp⟩
  have hsup' : ∀ s, c s ≠ 0 → s ∈ XY ∧ s.card = d := fun s hs => ⟨hXY.2 (mem_XF.1 (hsup s hs).1), (hsup s hs).2⟩
  let cycle : (Finset (CPFVtx I) → ℤ) → Prop := fun f => (∀ s, f s ≠ 0 → s ∈ XY ∧ s.card = d) ∧ ∀ t ∈ XY, t.card + 1 = d → D (verts (cpf cs χ)) f t = 0
  have scal : ∀ (k : ℤ) (f : Finset (CPFVtx I) → ℤ) (t : Finset (CPFVtx I)), D (verts (cpf cs χ)) (fun s => k * f s) t = k * D (verts (cpf cs χ)) f t := by
    intro k f t
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨k, hk⟩ := span_of_unit_last Idx key id gch cycle keyinj (by
      intro f hf q hq k
      refine ⟨fun s hs => ?_, fun t ht htd => ?_⟩
      · by_contra hn
        have h1 : f s = 0 := by by_contra h; exact hn (hf.1 s h)
        have h2 : gch q s = 0 := by by_contra h; exact hn ((g0 q).1 s h)
        exact hs (by dsimp only; rw [h1, h2, mul_zero, sub_zero])
      · rw [D_sub, hf.2 t ht htd, scal, (g0 q).2 t htd, mul_zero, sub_zero]) (by
      intro f hf q hq hfq hlast
      obtain ⟨_, _, _, h4, h5⟩ := gchP q (pivot f hf.1 hf.2 q hq hfq hlast)
      exact ⟨q, hq, h4, h5⟩) c ⟨hsup', fun t _ htd => hc t htd⟩
  let T := Idx.filter fun q => ∃ Z, P q Z
  have hzero : ∀ q, q ∉ T → q ∈ Idx → ∀ s, gch q s = 0 := by
    intro q hq hqI s
    have h : ¬ ∃ Z, P q Z := fun h => hq (Finset.mem_filter.2 ⟨hqI, h⟩)
    have : gch q = fun _ => 0 := dite_eq_right h
    rw [this]
  refine ⟨T, k, gch, fun q hq => ?_, fun s => ?_⟩
  · obtain ⟨h1, _, h3, _⟩ := gchP q (Finset.mem_filter.1 hq).2
    exact ⟨h3, fun s hs => ⟨mem_XF.2 (hXY.1 (h1 s hs).1), (h1 s hs).2⟩⟩
  · rw [Finset.sum_subset (Finset.filter_subset _ _) fun q hqI hq => by rw [hzero q hq hqI s, mul_zero]]
    by_cases hsI : s ∈ Idx
    · exact hk s hsI
    · have h1 : c s = 0 := by
        by_contra hne
        exact hsI (hIdx.2 (hsup' s hne))
      rw [h1]
      refine (Finset.sum_eq_zero fun q _ => ?_).symm
      have : gch q s = 0 := by
        by_contra hne
        exact hsI (hIdx.2 ((g0 q).1 s hne))
      rw [this, mul_zero]

end Lifted

end QGFan

end ModFanM

