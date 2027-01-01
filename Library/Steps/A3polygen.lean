/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussnp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace A3POLY
open F1 F16 F74 VIII93U FANRHO FUSSNP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Gen
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ι : Type*} [LinearOrder ι]
  {r : ι → U} {Φ : Finset (Finset ι)} {VS : Finset ι} {H : ι → ℝ}

/-- the linear functions that are at most `H a` on each ray `r a`, `a ∈ VS` -/
def Low (r : ι → U) (VS : Finset ι) (H : ι → ℝ) (L : U →ₗ[ℝ] ℝ) : Prop := ∀ a ∈ VS, L (r a) ≤ H a

open Classical in
/-- the tight rays of `L` -/
noncomputable def Tt (r : ι → U) (VS : Finset ι) (H : ι → ℝ) (L : U →ₗ[ℝ] ℝ) : Finset ι := VS.filter fun a => L (r a) = H a

theorem mem_Tt {L : U →ₗ[ℝ] ℝ} {a : ι} : a ∈ Tt r VS H L ↔ a ∈ VS ∧ L (r a) = H a := by
  classical
  unfold Tt; rw [Finset.mem_filter]

/-- one step: a low function whose tight rays do not span can be moved, without loss at `z`, so that a new ray becomes tight -/
theorem step (hpos : ∀ M : U →ₗ[ℝ] ℝ, M ≠ 0 → ∃ a ∈ VS, 0 < M (r a)) {L : U →ₗ[ℝ] ℝ} (hL : Low r VS H L) (z : U)
    (hs : Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) ≠ ⊤) :
    ∃ L', Low r VS H L' ∧ L z ≤ L' z ∧ Tt r VS H L ⊂ Tt r VS H L' := by
  classical
  obtain ⟨M0, h0, h1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
  obtain ⟨M, hM, hz, hv⟩ : ∃ M : U →ₗ[ℝ] ℝ, M ≠ 0 ∧ 0 ≤ M z ∧ ∀ a ∈ Tt r VS H L, M (r a) = 0 := by
    have h2 : ∀ a ∈ Tt r VS H L, M0 (r a) = 0 := fun a ha => h1 (Submodule.subset_span ⟨a, ha, rfl⟩)
    rcases le_total 0 (M0 z) with h | h
    · exact ⟨M0, h0, h, h2⟩
    · exact ⟨-M0, neg_ne_zero.2 h0, by simpa using h, fun a ha => by simp [h2 a ha]⟩
  let P := VS.filter fun a => 0 < M (r a)
  have hP : P.Nonempty := by
    obtain ⟨a, ha, h⟩ := hpos M hM
    exact ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
  obtain ⟨b, hb, hmin⟩ := P.exists_min_image (fun a => (H a - L (r a)) / M (r a)) hP
  obtain ⟨hbV, hbM⟩ := Finset.mem_filter.1 hb
  set t := (H b - L (r b)) / M (r b) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (hL b hbV)) hbM.le
  have hval : ∀ x, (L + t • M) x = L x + t * M x := fun x => by simp
  refine ⟨L + t • M, fun a ha => ?_, ?_, ?_⟩
  · rw [hval]
    by_cases h : 0 < M (r a)
    · have h2 := hmin a (Finset.mem_filter.2 ⟨ha, h⟩)
      rw [le_div_iff₀ h] at h2
      linarith
    · have : t * M (r a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (not_lt.1 h)
      linarith [hL a ha]
  · rw [hval]; linarith [mul_nonneg ht0 hz]
  · refine (Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨b, ?_, fun h => ?_⟩
    · obtain ⟨h2, h3⟩ := mem_Tt.1 ha
      exact mem_Tt.2 ⟨h2, by rw [hval, hv a ha, mul_zero, add_zero, h3]⟩
    · refine mem_Tt.2 ⟨hbV, ?_⟩
      rw [hval, ht, div_mul_cancel₀ _ hbM.ne']; ring
    · exact hbM.ne' (hv b h)

/-- a low function can be moved, without loss at `z`, until its tight rays span -/
theorem climb (hpos : ∀ M : U →ₗ[ℝ] ℝ, M ≠ 0 → ∃ a ∈ VS, 0 < M (r a)) (z : U) : ∀ (n : ℕ) (L : U →ₗ[ℝ] ℝ), Low r VS H L → VS.card - (Tt r VS H L).card ≤ n →
    ∃ L', Low r VS H L' ∧ L z ≤ L' z ∧ Submodule.span ℝ (r '' (Tt r VS H L' : Set ι)) = ⊤ := by
  classical
  have hc : ∀ L, (Tt r VS H L).card ≤ VS.card := fun L => Finset.card_le_card fun a ha => (mem_Tt.1 ha).1
  intro n
  induction n with
  | zero =>
    intro L hL hn
    by_contra hcon
    push Not at hcon
    obtain ⟨L', -, -, h3⟩ := step hpos hL z (hcon L hL le_rfl)
    have := Finset.card_lt_card h3
    have := hc L'
    omega
  | succ n ih =>
    intro L hL hn
    by_cases hs : Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤
    · exact ⟨L, hL, le_rfl, hs⟩
    · obtain ⟨L', h1, h2, h3⟩ := step hpos hL z hs
      have := Finset.card_lt_card h3
      have := hc L'
      obtain ⟨L'', h4, h5, h6⟩ := ih L' h1 (by omega)
      exact ⟨L'', h4, h2.trans h5, h6⟩

theorem sum_apply_tight {L : U →ₗ[ℝ] ℝ} {c : Finset ι} (hc : ∀ a ∈ c, L (r a) = H a) (l : ι → ℝ) : L (∑ a ∈ c, l a • r a) = ∑ a ∈ c, l a * H a := by
  rw [map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hc a ha, smul_eq_mul]

theorem low_le {L : U →ₗ[ℝ] ℝ} (hL : Low r VS H L) {c : Finset ι} (hc : c ⊆ VS) {l : ι → ℝ} (hl : ∀ a ∈ c, 0 ≤ l a) : L (∑ a ∈ c, l a • r a) ≤ ∑ a ∈ c, l a * H a := by
  rw [map_sum]; exact Finset.sum_le_sum fun a ha => by rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hL a (hc ha)) (hl a ha)

/-- if `L` is the largest low function at `z` and its tight rays are independent and span, then `z` is in their cone -/
theorem in_cone {L : U →ₗ[ℝ] ℝ} (hL : Low r VS H L) (z : U) (hmax : ∀ L', Low r VS H L' → L' z ≤ L z)
    (hs : Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤) (hi : LinearIndependent ℝ fun a : Tt r VS H L => r (a : ι)) : z ∈ coneOf r (Tt r VS H L) := by
  classical
  set T := Tt r VS H L with hT
  let b : Module.Basis T ℝ U := Module.Basis.mk hi (by rw [← hs]; exact Submodule.span_mono (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩))
  have hb : ∀ a : T, b a = r a := fun a => by simp [b]
  refine ⟨fun a => if h : a ∈ T then b.repr z ⟨a, h⟩ else 0, fun a ha => ?_, ?_⟩
  · simp only [dif_pos ha]
    by_contra hneg
    push Not at hneg
    let M : U →ₗ[ℝ] ℝ := -(b.coord ⟨a, ha⟩)
    have hMz : 0 < M z := by simpa [M] using hneg
    have hMT : ∀ c ∈ T, M (r c) ≤ 0 := fun c hc => by
      rw [show r c = b ⟨c, hc⟩ from (hb ⟨c, hc⟩).symm]
      simp only [M, LinearMap.neg_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    obtain ⟨t, ht, hlow⟩ : ∃ t : ℝ, 0 < t ∧ ∀ c ∈ VS, c ∉ T → t * M (r c) ≤ H c - L (r c) := by
      have hgen : ∀ S : Finset ι, S ⊆ VS → ∃ t : ℝ, 0 < t ∧ ∀ c ∈ S, c ∉ T → t * M (r c) ≤ H c - L (r c) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨1, one_pos, by simp⟩
        | insert c S hcS ih =>
          intro hS
          obtain ⟨t, ht, h⟩ := ih fun x hx => hS (Finset.mem_insert_of_mem hx)
          by_cases hcT : c ∈ T
          · exact ⟨t, ht, fun d hd hdT => by
              rcases Finset.mem_insert.1 hd with rfl | hd
              · exact absurd hcT hdT
              · exact h d hd hdT⟩
          have hcV := hS (Finset.mem_insert_self _ _)
          have hg : 0 < H c - L (r c) := sub_pos.2 (lt_of_le_of_ne (hL c hcV) fun e => hcT (mem_Tt.2 ⟨hcV, e⟩))
          have hK : 0 < |M (r c)| + 1 := by positivity
          refine ⟨min t ((H c - L (r c)) / (|M (r c)| + 1)), lt_min ht (div_pos hg hK), fun d hd hdT => ?_⟩
          rcases Finset.mem_insert.1 hd with rfl | hd
          · have h1 : min t ((H d - L (r d)) / (|M (r d)| + 1)) ≤ (H d - L (r d)) / (|M (r d)| + 1) := min_le_right _ _
            have h2 : 0 < min t ((H d - L (r d)) / (|M (r d)| + 1)) := lt_min ht (div_pos hg hK)
            rw [le_div_iff₀ hK] at h1
            nlinarith [le_abs_self (M (r d))]
          · have h1 := h d hd hdT
            have h2 : min t ((H c - L (r c)) / (|M (r c)| + 1)) ≤ t := min_le_left _ _
            have h3 : 0 < min t ((H c - L (r c)) / (|M (r c)| + 1)) := lt_min ht (div_pos hg hK)
            have h4 : 0 ≤ H d - L (r d) := sub_nonneg.2 (hL d (hS (Finset.mem_insert_of_mem hd)))
            rcases le_total 0 (M (r d)) with h5 | h5
            · exact (mul_le_mul_of_nonneg_right h2 h5).trans h1
            · exact (mul_nonpos_of_nonneg_of_nonpos h3.le h5).trans h4
      exact hgen VS subset_rfl
    have := hmax (L + t • M) fun c hc => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hcT : c ∈ T
      · have h1 := (mem_Tt.1 hcT).2
        nlinarith [hMT c hcT]
      · linarith [hlow c hc hcT]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    nlinarith
  · rw [← Finset.sum_attach]
    conv_lhs => rw [← b.sum_repr z]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun a _ => by simp [hb]

/-- **the criterion**: a complete fan, positive heights `H` on its rays, and the condition that the tight rays of each low function, if they span, form a cone of the fan. Then the fan has a
strictly convex function with these heights, and it is the fan of the faces of the convex hull of the points `(H a)⁻¹ r a`. -/
theorem criterion (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) (hV : ∀ c ∈ Φ, c ⊆ VS) (hne : ∃ z : U, z ≠ 0) (hH : ∀ a ∈ VS, 0 < H a)
    (key : ∀ L, Low r VS H L → Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → Tt r VS H L ∈ Φ) (hsg : ∀ a ∈ VS, {a} ∈ Φ) :
    ∃ f : U → ℝ, LinearOnFan r Φ f ∧ StrictlyConvexOnFan r Φ f ∧ (∀ a ∈ VS, f (r a) = H a) ∧
      (∀ z, f z ≤ 1 ↔ z ∈ convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))) ∧
      IsFaceFan r Φ (convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))) ∧ IsNormalFan r Φ {L | Low r VS H L} := by
  classical
  obtain ⟨hcx, -, hli, hint, hcov⟩ := hF
  have hpos : ∀ M : U →ₗ[ℝ] ℝ, M ≠ 0 → ∃ a ∈ VS, 0 < M (r a) := by
    intro M hM
    by_contra hcon
    push Not at hcon
    have h1 : ∀ z, M z ≤ 0 := fun z => by
      obtain ⟨c, hc, l, hl, rfl⟩ := hcov z trivial
      rw [map_sum]
      exact Finset.sum_nonpos fun a ha => by rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hl a ha) (hcon a (hV c hc ha))
    exact hM (LinearMap.ext fun z => le_antisymm (h1 z) (by have := h1 (-z); rw [map_neg] at this; simpa using this))
  -- the largest value is attained at a function whose tight rays are a cone
  let G := Φ.filter fun c => ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ Tt r VS H L = c
  have hG : ∀ c ∈ G, ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ Tt r VS H L = c := fun c hc => (Finset.mem_filter.1 hc).2
  choose! LL hLL using hG
  have huniq : ∀ {L L'}, Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → Tt r VS H L = Tt r VS H L' → L = L' := by
    intro L L' h1 h2
    refine LinearMap.ext_on h1 ?_
    rintro _ ⟨a, ha, rfl⟩
    have h3 : a ∈ Tt r VS H L := ha
    rw [(mem_Tt.1 h3).2, (mem_Tt.1 (h2 ▸ h3)).2]
  have hmem : ∀ L, Low r VS H L → Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → Tt r VS H L ∈ G ∧ LL (Tt r VS H L) = L := by
    intro L h1 h2
    have h3 : Tt r VS H L ∈ G := Finset.mem_filter.2 ⟨key L h1 h2, L, h1, h2, rfl⟩
    exact ⟨h3, huniq (hLL _ h3).2.1 (hLL _ h3).2.2⟩
  have h0 : Low r VS H 0 := fun a ha => by simpa using (hH a ha).le
  have hGne : G.Nonempty := by
    obtain ⟨L, h1, -, h2⟩ := climb hpos (0 : U) _ 0 h0 le_rfl
    exact ⟨_, (hmem L h1 h2).1⟩
  have hbest : ∀ z, ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ ∀ L', Low r VS H L' → L' z ≤ L z := by
    intro z
    obtain ⟨c, hc, hmax⟩ := G.exists_max_image (fun c => LL c z) hGne
    refine ⟨LL c, (hLL c hc).1, (hLL c hc).2.1, fun L' hL' => ?_⟩
    obtain ⟨L'', h1, h2, h3⟩ := climb hpos z _ L' hL' le_rfl
    have h4 := hmem L'' h1 h3
    have h5 := hmax _ h4.1
    simp only [h4.2] at h5
    exact h2.trans h5
  choose B hB1 hB2 hB3 using hbest
  have hcone : ∀ {L z}, Low r VS H L → Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ → (∀ L', Low r VS H L' → L' z ≤ L z) → z ∈ coneOf r (Tt r VS H L) :=
    fun h1 h2 h3 => in_cone h1 _ h3 h2 (hli _ (key _ h1 h2))
  have hTV : ∀ L, Tt r VS H L ⊆ VS := fun L a ha => (mem_Tt.1 ha).1
  -- the value on the cone of tight rays
  have hval : ∀ {L z}, Low r VS H L → z ∈ coneOf r (Tt r VS H L) → B z z = L z := by
    rintro L z h1 ⟨l, hl, rfl⟩
    refine le_antisymm ?_ (hB3 _ L h1)
    rw [sum_apply_tight (fun a ha => (mem_Tt.1 ha).2) l]
    exact low_le (hB1 _) (hTV L) hl
  -- each cone of the fan lies in a cone of tight rays
  have hall : ∀ c ∈ Φ, ∃ L, Low r VS H L ∧ Submodule.span ℝ (r '' (Tt r VS H L : Set ι)) = ⊤ ∧ c ⊆ Tt r VS H L := by
    intro c hc
    let z := ∑ a ∈ c, (1 : ℝ) • r a
    refine ⟨B z, hB1 z, hB2 z, ?_⟩
    have h1 := hcone (hB1 z) (hB2 z) (hB3 z)
    have h2 : z ∈ coneOf r c := ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
    have h3 : z ∈ coneOf r (c ∩ Tt r VS H (B z)) := by rw [← hint c hc _ (key _ (hB1 z) (hB2 z))]; exact ⟨h2, h1⟩
    obtain ⟨l, -, hl⟩ := h3
    intro a ha
    by_contra hn
    have e : ∑ b ∈ c, (1 : ℝ) • r b = ∑ b ∈ c, (if b ∈ c ∩ Tt r VS H (B z) then l b else 0) • r b := by
      refine (show ∑ b ∈ c, (1 : ℝ) • r b = z from rfl).trans (hl.trans ?_)
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
    have h4 := ROTCM.eq_of (hli c hc) e ha
    rw [if_neg fun h => hn (Finset.mem_inter.1 h).2] at h4
    exact one_ne_zero h4
  let f : U → ℝ := fun z => B z z
  have hsub : ∀ z z', f (z + z') ≤ f z + f z' := fun z z' => by
    change B (z + z') (z + z') ≤ _
    rw [map_add]; exact add_le_add (hB3 z _ (hB1 _)) (hB3 z' _ (hB1 _))
  have hlin : LinearOnFan r Φ f := by
    intro c hc
    obtain ⟨L, h1, h2, h3⟩ := hall c hc
    refine ⟨L, fun z hz => hval h1 ?_⟩
    obtain ⟨l, hl, rfl⟩ := hz
    refine ⟨fun a => if a ∈ c then l a else 0, fun a _ => by dsimp only; split_ifs with h; exacts [hl a h, le_rfl], ?_⟩
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h3]
  have hheight : ∀ a ∈ VS, f (r a) = H a := by
    intro a ha
    obtain ⟨L, h1, h2, h3⟩ := hall {a} (hsg a ha)
    have h4 : a ∈ Tt r VS H L := h3 (Finset.mem_singleton_self a)
    rw [show f (r a) = L (r a) from hval h1 ⟨fun b => if b = a then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, by
      simp only [ite_smul, zero_smul, one_smul]; rw [Finset.sum_ite_eq' _ a, if_pos h4]⟩]
    exact (mem_Tt.1 h4).2
  have hsm : ∀ {t : ℝ} {z}, 0 ≤ t → f (t • z) = t * f z := by
    intro t z ht
    have h1 := cone_smul ht (hcone (hB1 z) (hB2 z) (hB3 z))
    have h2 := hval (hB1 z) h1
    change B (t • z) (t • z) = _
    rw [h2, map_smul, smul_eq_mul]
  have hVne : VS.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨c, hc, l, hl, h⟩ := hcov z trivial
    rcases c.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact absurd (by simpa using h) hz
    · exact ⟨a, hV c hc ha⟩
  set P := convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι)) with hPdef
  have hfc : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun x _ y _ a b ha hb _ => by
    refine (hsub _ _).trans ?_
    rw [hsm ha, hsm hb]; exact le_rfl⟩
  have hP1 : ∀ p ∈ P, f p ≤ 1 := by
    intro p hp
    have hc : Convex ℝ {z | f z ≤ 1} := by
      have := hfc.convex_le 1; simpa using this
    refine convexHull_min ?_ hc hp
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hH a ha
    change f ((H a)⁻¹ • r a) ≤ 1
    rw [hsm (inv_nonneg.2 h1.le), hheight a ha, inv_mul_cancel₀ h1.ne']
  have hin : ∀ {c : Finset ι} {l : ι → ℝ}, c ⊆ VS → (∀ a ∈ c, 0 ≤ l a) → ∑ a ∈ c, l a * H a = 1 → ∑ a ∈ c, l a • r a ∈ P := by
    intro c l hc hl h1
    have h2 := (convex_convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))).sum_mem (t := c) (w := fun a => l a * H a) (z := fun a => (H a)⁻¹ • r a)
      (fun a ha => mul_nonneg (hl a ha) (hH a (hc ha)).le) h1 (fun a ha => subset_convexHull ℝ _ ⟨a, hc ha, rfl⟩)
    convert h2 using 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hH a (hc ha)).ne', mul_one]
  -- the points of value one
  have hone : ∀ z, f z = 1 → z ∈ P := by
    intro z hz
    obtain ⟨l, hl, h⟩ := hcone (hB1 z) (hB2 z) (hB3 z)
    have h1 : ∑ a ∈ Tt r VS H (B z), l a * H a = 1 := by
      rw [← sum_apply_tight (r := r) (L := B z) (fun a ha => (mem_Tt.1 ha).2) l, ← h]; exact hz
    rw [h]; exact hin (hTV _) hl h1
  have hf0 : f 0 = 0 := by have := hsm (z := 0) (le_refl (0 : ℝ)); simpa using this
  have hz0 : (0 : U) ∈ P := by
    obtain ⟨a, ha⟩ := hVne
    have hP : ∀ z, z ≠ 0 → 0 < f z := by
      intro z hz
      obtain ⟨l, hl, h⟩ := hcone (hB1 z) (hB2 z) (hB3 z)
      have hz1 : f z = ∑ a ∈ Tt r VS H (B z), l a * H a :=
        (congrArg (B z) h).trans (sum_apply_tight (r := r) (fun a ha => (mem_Tt.1 ha).2) l)
      rw [hz1]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hTV _ ha)).le) fun e => hz ?_
      rw [h]
      refine Finset.sum_eq_zero fun a ha => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hTV _ ha)).le).1 e.symm a ha
      rw [(mul_eq_zero.1 this).resolve_right (hH a (hTV _ ha)).ne', zero_smul]
    obtain ⟨z, hz⟩ := hne
    have h1 := hP z hz
    have h2 := hP (-z) (neg_ne_zero.2 hz)
    have h3 := hone ((f z)⁻¹ • z) (by rw [hsm (inv_nonneg.2 h1.le), inv_mul_cancel₀ h1.ne'])
    have h4 := hone ((f (-z))⁻¹ • -z) (by rw [hsm (inv_nonneg.2 h2.le), inv_mul_cancel₀ h2.ne'])
    have h5 : 0 < f z + f (-z) := by linarith
    have h6 := (convex_convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))) h3 h4 (div_nonneg h1.le h5.le) (div_nonneg h2.le h5.le) (by field_simp)
    convert h6 using 1
    rw [smul_smul, smul_smul, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    rw [show f z / (f z + f (-z)) * (f z)⁻¹ - f (-z) / (f z + f (-z)) * (f (-z))⁻¹ = 0 by field_simp; ring, zero_smul]
  refine ⟨f, hlin, ⟨hsub, fun z z' h => ?_⟩, hheight, fun z => ⟨fun h => ?_, hP1 z⟩, fun c hc => ?_, fun c hc => ?_⟩
  · have e1 : B (z + z') z + B (z + z') z' = f z + f z' := by rw [← map_add]; exact h
    have e2 := hB3 z _ (hB1 (z + z'))
    have e3 := hB3 z' _ (hB1 (z + z'))
    have e4 : B (z + z') z = B z z := le_antisymm e2 (by change _ = B z z + B z' z' at e1; linarith)
    have e5 : B (z + z') z' = B z' z' := le_antisymm e3 (by change _ = B z z + B z' z' at e1; linarith)
    exact ⟨_, key _ (hB1 (z + z')) (hB2 _), hcone (hB1 _) (hB2 _) (fun L' h' => e4 ▸ hB3 z L' h'), hcone (hB1 _) (hB2 _) (fun L' h' => e5 ▸ hB3 z' L' h')⟩
  · by_cases hz : f z = 0
    · have : z = 0 := by
        obtain ⟨l, hl, h1⟩ := hcone (hB1 z) (hB2 z) (hB3 z)
        have e : ∑ a ∈ Tt r VS H (B z), l a * H a = 0 := by
          rw [← sum_apply_tight (r := r) (L := B z) (fun a ha => (mem_Tt.1 ha).2) l, ← h1]; exact hz
        rw [h1]
        refine Finset.sum_eq_zero fun a ha => ?_
        have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hTV _ ha)).le).1 e a ha
        rw [(mul_eq_zero.1 this).resolve_right (hH a (hTV _ ha)).ne', zero_smul]
      rw [this]; exact hz0
    · have h0 : 0 ≤ f z := by have := hB3 z 0 h0; simpa using this
      have h1 : 0 < f z := lt_of_le_of_ne h0 (Ne.symm hz)
      have h3 := hone ((f z)⁻¹ • z) (by rw [hsm (inv_nonneg.2 h1.le), inv_mul_cancel₀ h1.ne'])
      have := (convex_convexHull ℝ ((fun a => (H a)⁻¹ • r a) '' (VS : Set ι))).smul_mem_of_zero_mem hz0 h3 ⟨h0, h⟩
      rwa [smul_smul, mul_inv_cancel₀ hz, one_smul] at this
  · obtain ⟨hcΦ, hmaxc⟩ : c ∈ Φ ∧ ∀ t ∈ Φ, c ⊆ t → c = t := by simpa only [facets, Finset.mem_filter] using hc
    obtain ⟨L, h1, h2, h3⟩ := hall c hcΦ
    have hcT : c = Tt r VS H L := hmaxc _ (key L h1 h2) h3
    have hmx : ∀ L', Low r VS H L' → ∀ z ∈ coneOf r c, L' z ≤ L z := fun L' h' z hz => by
      rw [← hval h1 (hcT ▸ hz)]; exact hB3 z L' h'
    refine ⟨L, fun p hp => (hB3 p L h1).trans (hP1 p hp), Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
    · by_cases h4 : L z = 0
      · obtain ⟨l, hl, h⟩ := hz
        have hcV : c ⊆ VS := hV c hcΦ
        have hz : z = 0 := by
          have e : ∑ a ∈ c, l a * H a = 0 := by
            rw [← sum_apply_tight (r := r) (L := L) (fun a ha => (mem_Tt.1 (h3 ha)).2) l, ← h]; exact h4
          rw [h]
          refine Finset.sum_eq_zero fun a ha => ?_
          have := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (hl a ha) (hH a (hcV ha)).le).1 e a ha
          rw [(mul_eq_zero.1 this).resolve_right (hH a (hcV ha)).ne', zero_smul]
        have hTne : (Tt r VS H L).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro e
          rw [e] at h2
          obtain ⟨y, hy⟩ := hne
          have : y ∈ (⊤ : Submodule ℝ U) := trivial
          rw [← h2] at this
          simp at this
          exact hy this
        obtain ⟨a, ha⟩ := hTne
        have ha' := mem_Tt.1 ha
        refine ⟨0, le_rfl, (H a)⁻¹ • r a, subset_convexHull ℝ _ ⟨a, ha'.1, rfl⟩, ?_, by rw [hz, zero_smul]⟩
        rw [map_smul, ha'.2, smul_eq_mul, inv_mul_cancel₀ (hH a ha'.1).ne']
      · have e : f z = L z := hval h1 (hcT ▸ hz)
        have h5 : 0 < L z := lt_of_le_of_ne (by have := hB3 z 0 h0; rw [← e]; simpa using this) (Ne.symm h4)
        refine ⟨L z, h5.le, (L z)⁻¹ • z, hone _ (by rw [hsm (inv_nonneg.2 h5.le), e, inv_mul_cancel₀ h4]), by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h4], ?_⟩
        rw [smul_smul, mul_inv_cancel₀ h4, one_smul]
    · rintro ⟨t, ht, p, hp, hLp, rfl⟩
      refine cone_smul ht ?_
      rw [hcT]
      refine hcone h1 h2 fun L' h' => ?_
      rw [hLp]; exact (hB3 p L' h').trans (hP1 p hp)
  · obtain ⟨hcΦ, hmaxc⟩ : c ∈ Φ ∧ ∀ t ∈ Φ, c ⊆ t → c = t := by simpa only [facets, Finset.mem_filter] using hc
    obtain ⟨L, h1, h2, h3⟩ := hall c hcΦ
    have hcT : c = Tt r VS H L := hmaxc _ (key L h1 h2) h3
    refine ⟨L, h1, Set.ext fun z => ⟨fun hz q hq => ?_, fun h => ?_⟩⟩
    · rw [← hval h1 (hcT ▸ hz)]; exact hB3 z q hq
    · rw [hcT]; exact hcone h1 h2 h

/-- a function that is linear on the cones of a complete fan is homogeneous -/
theorem homog (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) {f : U → ℝ} (hf : LinearOnFan r Φ f) {t : ℝ} (ht : 0 ≤ t) (z : U) : f (t • z) = t * f z := by
  obtain ⟨c, hc, h⟩ := hF.2.2.2.2 z trivial
  obtain ⟨L, hL⟩ := hf c hc
  rw [hL _ (cone_smul ht h), hL _ h, map_smul, smul_eq_mul]

/-- the points `(H a)⁻¹ r a` are the vertices: each of them is an extreme point of the set `f ≤ 1` -/
theorem extreme (hF : IsCompleteFan (⊤ : Submodule ℝ U) r Φ) {f : U → ℝ} (hf : LinearOnFan r Φ f) (hs : StrictlyConvexOnFan r Φ f) {P : Set U} (hP : ∀ z, f z ≤ 1 ↔ z ∈ P)
    {a : ι} (ha : {a} ∈ Φ) (hH : 0 < H a) (h1 : f (r a) = H a) : (H a)⁻¹ • r a ∈ P.extremePoints ℝ := by
  classical
  have hp1 : f ((H a)⁻¹ • r a) = 1 := by rw [homog hF hf (inv_nonneg.2 hH.le), h1, inv_mul_cancel₀ hH.ne']
  have hf0 : f 0 = 0 := by have := homog hF hf (le_refl (0 : ℝ)) 0; simpa using this
  have key : ∀ x ∈ P, ∀ y ∈ P, ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 → α • x + β • y = (H a)⁻¹ • r a → x = (H a)⁻¹ • r a := by
    intro x hx y hy α β hα hβ hαβ h
    have e1 := (hP x).2 hx
    have e2 := (hP y).2 hy
    have e3 := hs.1 (α • x) (β • y)
    rw [h, hp1, homog hF hf hα.le, homog hF hf hβ.le] at e3
    have e4 : α * f x ≤ α := by nlinarith
    have e5 : β * f y ≤ β := by nlinarith
    have e6 : f (α • x + β • y) = f (α • x) + f (β • y) := by
      rw [h, hp1, homog hF hf hα.le, homog hF hf hβ.le]; linarith
    have e7 : α * f x = α := by linarith
    obtain ⟨c, hc, hz, hz'⟩ := hs.2 _ _ e6
    obtain ⟨l, hl, hx1⟩ := hz
    obtain ⟨l', hl', hy1⟩ := hz'
    have hac : a ∈ c := by
      by_contra hn
      have hpc : (H a)⁻¹ • r a ∈ coneOf r c := by
        rw [← h, hx1, hy1]
        exact ⟨fun b => l b + l' b, fun b hb => add_nonneg (hl b hb) (hl' b hb), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => (add_smul _ _ _).symm⟩
      have hpa : (H a)⁻¹ • r a ∈ coneOf r {a} := ⟨fun _ => (H a)⁻¹, fun _ _ => inv_nonneg.2 hH.le, by rw [Finset.sum_singleton]⟩
      have : (H a)⁻¹ • r a ∈ coneOf r ({a} ∩ c) := by rw [← hF.2.2.2.1 _ ha _ hc]; exact ⟨hpa, hpc⟩
      rw [Finset.singleton_inter_of_notMem hn] at this
      obtain ⟨_, -, h0⟩ := this
      rw [h0, Finset.sum_empty, hf0] at hp1
      exact zero_ne_one hp1
    have hsum : ∑ b ∈ c, (l b + l' b) • r b = ∑ b ∈ c, (if b = a then (H a)⁻¹ else 0) • r b := by
      have h2 : ∑ b ∈ c, (if b = a then (H a)⁻¹ else 0) • r b = (H a)⁻¹ • r a := by
        simp only [ite_smul, zero_smul]; rw [Finset.sum_ite_eq' c a, if_pos hac]
      rw [h2, ← h, hx1, hy1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => add_smul _ _ _
    have hzero : ∀ b ∈ c, b ≠ a → l b = 0 := fun b hb hba => by
      have := ROTCM.eq_of (hF.2.2.1 c hc) hsum hb
      rw [if_neg hba] at this
      linarith [hl b hb, hl' b hb]
    have hx2 : α • x = l a • r a := by
      rw [hx1]; exact Finset.sum_eq_single_of_mem a hac fun b hb hba => by rw [hzero b hb hba, zero_smul]
    have e8 : l a * H a = α := by
      rw [← e7, ← homog hF hf hα.le, hx2, homog hF hf (hl a hac), h1]
    have e9 : α⁻¹ • (α • x) = x := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [← e9, hx2, smul_smul, ← e8]
    congr 1
    have : l a ≠ 0 := fun h0 => hα.ne' (by rw [← e8, h0, zero_mul])
    field_simp
  refine mem_extremePoints.2 ⟨(hP _).1 hp1.le, ?_⟩
  rintro x hx y hy ⟨α, β, hα, hβ, hαβ, h⟩
  exact ⟨key x hx y hy α β hα hβ hαβ h, key y hy x hx β α hβ hα (by linarith) (by rw [add_comm]; exact h)⟩

end Gen
end A3POLY
