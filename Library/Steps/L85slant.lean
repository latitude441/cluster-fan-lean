/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Slantjoin
public import Library.Steps.Lampoly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
set_option linter.unusedSectionVars false

open Finset

namespace SlantClass

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

export SlantJoin (del link VD VD.simplex VD.step PureN IsShelling Shellable)

/-- The label sets of the faces. -/
def Labs (K : Set (Finset α)) (lab : α → β) : Set (Finset β) := {σ | ∃ ρ ∈ K, ρ.image lab = σ}

/-- The labels of the link of `σ`. -/
def lk (K : Set (Finset α)) (lab : α → β) (σ : Finset β) : Set β := {x | x ∉ σ ∧ insert x σ ∈ Labs K lab}

/-- A complex with labels: closed downwards, labels injective on faces, at most `n` atoms in a face. -/
structure Labelled (K : Set (Finset α)) (lab : α → β) (n : ℕ) : Prop where
  down : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K
  inj : ∀ s ∈ K, ∀ v ∈ s, ∀ w ∈ s, lab v = lab w → v = w
  card : ∀ s ∈ K, s.card ≤ n

/-- The slant system: -/
structure SlantSystem (K : Set (Finset α)) (lab : α → β) where
  lt : Finset β → β → β → Prop
  B : Finset β → Set β
  irrefl : ∀ σ x, ¬ lt σ x x
  trans : ∀ σ x y z, lt σ x y → lt σ y z → lt σ x z
  s1 : ∀ σ ∈ Labs K lab, ∀ x ∈ lk K lab σ, ∀ z ∈ lk K lab σ, lt σ z x → x ∈ B σ → z ∈ B σ
  s2 : ∀ σ ∈ Labs K lab, ∀ x ∈ lk K lab σ, ∀ y ∈ lk K lab (insert x σ), ∀ z ∈ lk K lab (insert x σ),
    lt (insert x σ) z y → lt σ z y
  s3 : ∀ σ ∈ Labs K lab, ∀ x ∈ lk K lab σ, x ∉ B σ → ∀ z ∈ lk K lab (insert x σ), z ∈ B (insert x σ) →
    z ∈ B σ ∨ lt σ z x

variable {K : Set (Finset α)} {lab : α → β} {n : ℕ}

/-- Slant window at `σ`: it holds the base and is closed downwards. -/
def IsWindow (M : SlantSystem K lab) (σ : Finset β) (S : Set β) : Prop :=
  (∀ x ∈ lk K lab σ, x ∈ M.B σ → x ∈ S) ∧
    ∀ x ∈ lk K lab σ, x ∈ S → ∀ z ∈ lk K lab σ, M.lt σ z x → z ∈ S

/-- The link window of the face `ρ` for the label set `S`. -/
def win (K : Set (Finset α)) (lab : α → β) (ρ : Finset α) (S : Set β) : Set (Finset α) :=
  {t | Disjoint t ρ ∧ t ∪ ρ ∈ K ∧ ∀ v ∈ t, lab v ∈ S}

omit [DecidableEq α] in
theorem labs_down (hK : Labelled K lab n) {σ τ : Finset β} (h : σ ∈ Labs K lab) (hτ : τ ⊆ σ) : τ ∈ Labs K lab := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  refine ⟨ρ.filter fun v => lab v ∈ τ, hK.down ρ hρ _ (Finset.filter_subset _ _), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨_, h⟩, rfl⟩; exact h
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hτ hx)
    exact ⟨v, ⟨hv, hx⟩, rfl⟩

omit [DecidableEq α] in
theorem lk_mono (hK : Labelled K lab n) {σ : Finset β} {x z : β} (hz : z ∈ lk K lab (insert x σ)) :
    z ∈ lk K lab σ :=
  ⟨fun h => hz.1 (Finset.mem_insert_of_mem h),
    labs_down hK hz.2 (Finset.insert_subset_insert z (Finset.subset_insert x σ))⟩

omit [DecidableEq α] in
/-- a slant window at `σ` is a slant window at `σ + x`, for each of its labels `x` outside
the base. -/
theorem isWindow_link (hK : Labelled K lab n) (M : SlantSystem K lab) {σ : Finset β} (hσ : σ ∈ Labs K lab)
    {S : Set β} (hS : IsWindow M σ S) {x : β} (hx : x ∈ lk K lab σ) (hxS : x ∈ S) (hxB : x ∉ M.B σ) :
    IsWindow M (insert x σ) S := by
  refine ⟨fun z hz hzB => ?_, fun y hy hyS z hz hzy => ?_⟩
  · rcases M.s3 σ hσ x hx hxB z hz hzB with h | h
    · exact hS.1 z (lk_mono hK hz) h
    · exact hS.2 x hx hxS z (lk_mono hK hz) h
  · exact hS.2 y (lk_mono hK hy) hyS z (lk_mono hK hz) (M.s2 σ hσ x hx y hy z hz hzy)

omit [DecidableEq α] in
/-- A slant window with a free label outside the base has a label that can be deleted: what is left is a slant window. -/
theorem exists_top [Finite β] (M : SlantSystem K lab) {σ : Finset β} (hσ : σ ∈ Labs K lab) {S : Set β}
    (hS : IsWindow M σ S) (hne : ∃ x ∈ lk K lab σ, x ∈ S ∧ x ∉ M.B σ) :
    ∃ x ∈ lk K lab σ, x ∈ S ∧ x ∉ M.B σ ∧ IsWindow M σ (S \ {x}) := by
  classical
  let T : Set β := {x | x ∈ lk K lab σ ∧ x ∈ S ∧ x ∉ M.B σ}
  have hT : T.Finite := Set.toFinite T
  let r : β → β → Prop := fun a b => M.lt σ b a
  have : IsTrans β r := ⟨fun a b c h1 h2 => M.trans σ c b a h2 h1⟩
  have : Std.Irrefl r := ⟨fun a => M.irrefl σ a⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨x, hxT, hmax⟩ := hwf.has_min T (by obtain ⟨x, h1, h2, h3⟩ := hne; exact ⟨x, h1, h2, h3⟩)
  refine ⟨x, hxT.1, hxT.2.1, hxT.2.2, ?_, ?_⟩
  · intro z hz hzB
    exact ⟨hS.1 z hz hzB, fun h => hxT.2.2 (Set.mem_singleton_iff.1 h ▸ hzB)⟩
  · intro y hy hyS z hz hzy
    refine ⟨hS.2 y hy hyS.1 z hz hzy, fun h => ?_⟩
    have hzx : z = x := Set.mem_singleton_iff.1 h
    subst hzx
    by_cases hyB : y ∈ M.B σ
    · exact hxT.2.2 (M.s1 σ hσ y hy z hz hzy hyB)
    · exact hmax y ⟨hy, hyS.1, hyB⟩ hzy

theorem lab_mem_lk (hK : Labelled K lab n) {ρ : Finset α} {v : α} (hv : v ∉ ρ) (h : insert v ρ ∈ K) :
    lab v ∈ lk K lab (ρ.image lab) := by
  refine ⟨fun hm => ?_, ⟨insert v ρ, h, by rw [Finset.image_insert]⟩⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hm
  have := hK.inj _ h w (Finset.mem_insert_of_mem hw) v (Finset.mem_insert_self v ρ) hwv
  exact hv (this ▸ hw)

omit [DecidableEq β] in
theorem insert_mem_of_win (hK : Labelled K lab n) {ρ t : Finset α} (hd : Disjoint t ρ) (h : t ∪ ρ ∈ K) {v : α}
    (hv : v ∈ t) : v ∉ ρ ∧ insert v ρ ∈ K :=
  ⟨fun h' => Finset.disjoint_left.1 hd hv h',
    hK.down _ h _ (Finset.insert_subset (Finset.mem_union_left _ hv) Finset.subset_union_right)⟩

theorem win_congr (hK : Labelled K lab n) {ρ : Finset α} {S S' : Set β}
    (h : ∀ x ∈ lk K lab (ρ.image lab), x ∈ S ↔ x ∈ S') : win K lab ρ S = win K lab ρ S' := by
  have key : ∀ S S' : Set β, (∀ x ∈ lk K lab (ρ.image lab), x ∈ S → x ∈ S') → win K lab ρ S ⊆ win K lab ρ S' := by
    rintro S S' h t ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun v hv => ?_⟩
    obtain ⟨a, b⟩ := insert_mem_of_win hK h1 h2 hv
    exact h _ (lab_mem_lk hK a b) (h3 v hv)
  exact Set.Subset.antisymm (key S S' fun x hx => (h x hx).1) (key S' S fun x hx => (h x hx).2)

omit [DecidableEq β] in
theorem win_down (hK : Labelled K lab n) (ρ : Finset α) (S : Set β) :
    ∀ s ∈ win K lab ρ S, ∀ t, t ⊆ s → t ∈ win K lab ρ S := by
  rintro s ⟨h1, h2, h3⟩ t hts
  exact ⟨Finset.disjoint_of_subset_left hts h1, hK.down _ h2 _ (Finset.union_subset_union_left hts),
    fun v hv => h3 v (hts hv)⟩

theorem slant_rule [Finite α] [Finite β] (hK : Labelled K lab n) (M : SlantSystem K lab)
    (P : ℕ → Set (Finset α) → Prop)
    (hP : ∀ (m : ℕ) (L : Set (Finset α)) (v : α), (∀ s ∈ L, ∀ t, t ⊆ s → t ∈ L) →
      P (m + 1) (del L v) → P m (link L v) → P (m + 1) L)
    (hB : ∀ ρ ∈ K, ∀ m, ρ.card + m = n → P m (win K lab ρ (M.B (ρ.image lab)))) :
    ∀ m, ∀ ρ ∈ K, ρ.card + m = n → ∀ S, IsWindow M (ρ.image lab) S → P m (win K lab ρ S) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  intro m
  induction m with
  | zero =>
    intro ρ hρ hc S hS
    have e : win K lab ρ S = win K lab ρ (M.B (ρ.image lab)) := by
      refine win_congr hK fun x hx => ?_
      exfalso
      obtain ⟨ρ1, h1, h2⟩ := hx.2
      have c1 : (ρ1.image lab).card = ρ1.card := Finset.card_image_of_injOn fun v hv w hw h => hK.inj ρ1 h1 v hv w hw h
      have c2 : (ρ.image lab).card = ρ.card := Finset.card_image_of_injOn fun v hv w hw h => hK.inj ρ hρ v hv w hw h
      have c3 : (insert x (ρ.image lab)).card = (ρ.image lab).card + 1 := Finset.card_insert_of_notMem hx.1
      have := hK.card ρ1 h1
      rw [h2] at c1
      omega
    rw [e]; exact hB ρ hρ 0 hc
  | succ m ihm =>
    intro ρ hρ hc
    set σ := ρ.image lab with hσd
    have hσ : σ ∈ Labs K lab := ⟨ρ, hρ, rfl⟩
    -- induction on the number of labels outside the base
    have main : ∀ N : ℕ, ∀ S : Set β, {x | x ∈ lk K lab σ ∧ x ∈ S ∧ x ∉ M.B σ}.ncard = N →
        IsWindow M σ S → P (m + 1) (win K lab ρ S) := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro S hN hS
        by_cases hne : ∃ x ∈ lk K lab σ, x ∈ S ∧ x ∉ M.B σ
        · obtain ⟨x, hx, hxS, hxB, hS'⟩ := exists_top M hσ hS hne
          have hlt : {y | y ∈ lk K lab σ ∧ y ∈ S \ {x} ∧ y ∉ M.B σ}.ncard < N := by
            rw [← hN]
            refine Set.ncard_lt_ncard ⟨fun y hy => ⟨hy.1, hy.2.1.1, hy.2.2⟩, fun h => ?_⟩ (Set.toFinite _)
            exact (h (show x ∈ {y | y ∈ lk K lab σ ∧ y ∈ S ∧ y ∉ M.B σ} from ⟨hx, hxS, hxB⟩)).2.1.2 rfl
          have hdel := ih _ hlt (S \ {x}) rfl hS'
          have hSx := isWindow_link hK M hσ hS hx hxS hxB
          -- delete the atoms over `x` one after the other
          have key : ∀ A : Finset α, (∀ v ∈ A, lab v = x) →
              P (m + 1) {s | s ∈ win K lab ρ S ∧ ∀ v ∈ s, lab v = x → v ∈ A} := by
            intro A
            induction A using Finset.induction_on with
            | empty =>
              intro _
              have : {s | s ∈ win K lab ρ S ∧ ∀ v ∈ s, lab v = x → v ∈ (∅ : Finset α)} = win K lab ρ (S \ {x}) := by
                ext s
                constructor
                · rintro ⟨⟨h1, h2, h3⟩, h4⟩
                  exact ⟨h1, h2, fun v hv => ⟨h3 v hv, fun h => by simpa using h4 v hv (Set.mem_singleton_iff.1 h)⟩⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨h1, h2, fun v hv => (h3 v hv).1⟩, fun v hv h => absurd (Set.mem_singleton_iff.2 h) (h3 v hv).2⟩
              rw [this]; exact hdel
            | insert v A hvA ihA =>
              intro hA
              have hv : lab v = x := hA v (Finset.mem_insert_self v A)
              have ih' := ihA fun w hw => hA w (Finset.mem_insert_of_mem hw)
              have edel : del {s | s ∈ win K lab ρ S ∧ ∀ w ∈ s, lab w = x → w ∈ insert v A} v
                  = {s | s ∈ win K lab ρ S ∧ ∀ w ∈ s, lab w = x → w ∈ A} := by
                ext s
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  exact ⟨h1, fun w hw hwl => (Finset.mem_insert.1 (h2 w hw hwl)).resolve_left fun h => h3 (h ▸ hw)⟩
                · rintro ⟨h1, h2⟩
                  exact ⟨⟨h1, fun w hw hwl => Finset.mem_insert_of_mem (h2 w hw hwl)⟩, fun h => hvA (h2 v h hv)⟩
              by_cases hvW : v ∉ ρ ∧ insert v ρ ∈ K
              · refine hP m _ v ?_ (by rw [edel]; exact ih') ?_
                · rintro s ⟨h1, h2⟩ t hts
                  exact ⟨win_down hK ρ S s h1 t hts, fun w hw => h2 w (hts hw)⟩
                · have elk : link {s | s ∈ win K lab ρ S ∧ ∀ w ∈ s, lab w = x → w ∈ insert v A} v
                      = win K lab (insert v ρ) S := by
                    ext t
                    have eu : insert v t ∪ ρ = t ∪ insert v ρ := by
                      ext w; simp only [Finset.mem_union, Finset.mem_insert]; tauto
                    constructor
                    · rintro ⟨h1, ⟨h2, h3, h4⟩, _⟩
                      refine ⟨?_, eu ▸ h3, fun w hw => h4 w (Finset.mem_insert_of_mem hw)⟩
                      rw [Finset.disjoint_insert_right]
                      exact ⟨h1, Finset.disjoint_of_subset_left (Finset.subset_insert v t) h2⟩
                    · rintro ⟨h1, h2, h3⟩
                      rw [Finset.disjoint_insert_right] at h1
                      refine ⟨h1.1, ⟨?_, by rw [eu]; exact h2, ?_⟩, ?_⟩
                      · rw [Finset.disjoint_insert_left]; exact ⟨hvW.1, h1.2⟩
                      · intro w hw
                        rcases Finset.mem_insert.1 hw with rfl | hw
                        · rw [hv]; exact hxS
                        · exact h3 w hw
                      · intro w hw hwx
                        have hw' : w ∈ insert v t ∪ ρ := Finset.mem_union_left _ hw
                        have hv' : v ∈ insert v t ∪ ρ := Finset.mem_union_left _ (Finset.mem_insert_self v t)
                        rw [eu] at hw' hv'
                        rw [hK.inj _ h2 w hw' v hv' (hwx.trans hv.symm)]
                        exact Finset.mem_insert_self v A
                  rw [elk]
                  have himg : (insert v ρ).image lab = insert x σ := by rw [Finset.image_insert, hv]
                  refine ihm (insert v ρ) hvW.2 ?_ S (by rw [himg]; exact hSx)
                  rw [Finset.card_insert_of_notMem hvW.1]; omega
              · have : {s | s ∈ win K lab ρ S ∧ ∀ w ∈ s, lab w = x → w ∈ insert v A}
                    = {s | s ∈ win K lab ρ S ∧ ∀ w ∈ s, lab w = x → w ∈ A} := by
                  rw [← edel]
                  ext s
                  exact ⟨fun h => ⟨h, fun hvs => hvW (insert_mem_of_win hK h.1.1 h.1.2.1 hvs)⟩, fun h => h.1⟩
                rw [this]; exact ih'
          have h := key (Finset.univ.filter fun v => lab v = x) (by simp)
          have e : {s | s ∈ win K lab ρ S ∧ ∀ v ∈ s, lab v = x → v ∈ Finset.univ.filter fun v => lab v = x}
              = win K lab ρ S := by
            ext s; simp
          rwa [e] at h
        · have e : win K lab ρ S = win K lab ρ (M.B σ) := by
            refine win_congr hK fun x hx => ⟨fun h => ?_, fun h => hS.1 x hx h⟩
            by_contra hB'
            exact hne ⟨x, hx, h, hB'⟩
          rw [e]; exact hB ρ hρ (m + 1) hc
    exact fun S hS => main _ S rfl hS

theorem VD.pure {n : ℕ} {K : Set (Finset α)} (h : VD n K) : PureN n K := by
  induction h with
  | simplex σ => exact fun s hs => ⟨σ, Finset.Subset.refl σ, hs, rfl⟩
  | @step n K v down hd hl ihd ihl =>
    intro s hs
    by_cases hv : v ∈ s
    · have h1 : s.erase v ∈ link K v := ⟨Finset.notMem_erase v s, by rwa [Finset.insert_erase hv]⟩
      obtain ⟨t, ht, hst, hc⟩ := ihl _ h1
      refine ⟨insert v t, ht.2, ?_, by rw [Finset.card_insert_of_notMem ht.1, hc]⟩
      rw [← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hst
    · obtain ⟨t, ht, hst, hc⟩ := ihd s ⟨hs, hv⟩
      exact ⟨t, ht.1, hst, hc⟩

omit [DecidableEq β] in
/-- All of `K` is the window of the empty face for all labels. -/
theorem win_univ (K : Set (Finset α)) (lab : α → β) : win K lab ∅ Set.univ = K := by
  ext s; simp [win]

/-- Vertex decomposable form: if each base window is vertex decomposable, each slant window is, and `K` is. -/
theorem slant_rule_vd [Finite α] [Finite β] (hK : Labelled K lab n) (he : ∅ ∈ K) (M : SlantSystem K lab)
    (hB : ∀ ρ ∈ K, ∀ m, ρ.card + m = n → VD m (win K lab ρ (M.B (ρ.image lab)))) :
    (∀ m, ∀ ρ ∈ K, ρ.card + m = n → ∀ S, IsWindow M (ρ.image lab) S → VD m (win K lab ρ S)) ∧ VD n K := by
  have h := slant_rule hK M VD (fun m L v hd h1 h2 => VD.step v hd h1 h2) hB
  refine ⟨h, ?_⟩
  have := h n ∅ he (by simp) Set.univ ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  rwa [win_univ] at this

/-- Pure and shellable passes from (deletion, link) to the complex. Hand proof: list a shelling of the deletion, then
`v + F` for `F` in a shelling of the link; a new facet meets the older ones in `F` and in `v + (F - x)`. -/
theorem shell_step (n : ℕ) (K : Set (Finset α)) (v : α) (down : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K)
    (hd : PureN (n + 1) (del K v) ∧ Shellable (n + 1) (del K v)) (hl : PureN n (link K v) ∧ Shellable n (link K v)) :
    PureN (n + 1) K ∧ Shellable (n + 1) K := by
  refine ⟨?_, ?_⟩
  · intro s hs
    by_cases hv : v ∈ s
    · have h1 : s.erase v ∈ link K v := ⟨Finset.notMem_erase v s, by rwa [Finset.insert_erase hv]⟩
      obtain ⟨t, ht, hst, hc⟩ := hl.1 _ h1
      refine ⟨insert v t, ht.2, ?_, by rw [Finset.card_insert_of_notMem ht.1, hc]⟩
      rw [← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hst
    · obtain ⟨t, ht, hst, hc⟩ := hd.1 s ⟨hs, hv⟩
      exact ⟨t, ht.1, hst, hc⟩
  · obtain ⟨l1, nd1, m1, s1⟩ := hd.2
    obtain ⟨l2, nd2, m2, s2⟩ := hl.2
    refine ⟨l1 ++ l2.map (insert v), ?_, ?_, ?_⟩
    · refine List.Nodup.append nd1 ?_ ?_
      · refine (List.nodup_map_iff_inj_on nd2).2 ?_
        intro x hx y hy hxy
        have hvx := ((m2 x).1 hx).1.1
        have hvy := ((m2 y).1 hy).1.1
        rw [← Finset.erase_insert hvx, ← Finset.erase_insert hvy, hxy]
      · intro F hF hF'
        obtain ⟨F', _, rfl⟩ := List.mem_map.1 hF'
        exact ((m1 _).1 hF).1.2 (Finset.mem_insert_self v F')
    · intro F
      rw [List.mem_append, List.mem_map, m1]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨F', h1, rfl⟩)
        · exact ⟨h1.1, h2⟩
        · obtain ⟨h1, h2⟩ := (m2 F').1 h1
          exact ⟨h1.2, by rw [Finset.card_insert_of_notMem h1.1, h2]⟩
      · rintro ⟨h1, h2⟩
        by_cases hv : v ∈ F
        · refine Or.inr ⟨F.erase v, (m2 _).2 ⟨⟨Finset.notMem_erase v F, by rwa [Finset.insert_erase hv]⟩, ?_⟩,
            Finset.insert_erase hv⟩
          rw [Finset.card_erase_of_mem hv, h2]; rfl
        · exact Or.inl ⟨⟨h1, hv⟩, h2⟩
    · intro a F b hab G hG
      rcases List.append_eq_append_iff.1 hab with ⟨c, rfl, hc⟩ | ⟨c, hc1, hc2⟩
      · obtain ⟨a2, r, hl2, hca, hr⟩ := List.map_eq_append_iff.1 hc
        obtain ⟨F', b2, rfl, hF', hb2⟩ := List.map_eq_cons_iff.1 hr
        subst hF' hca
        have hFl : F' ∈ link K v ∧ F'.card = n := (m2 F').1 (by rw [hl2]; simp)
        have hvF := hFl.1.1
        have her : (insert v F').erase v = F' := Finset.erase_insert hvF
        rcases List.mem_append.1 hG with hG | hG
        · have hGv : v ∉ G := ((m1 G).1 hG).1.2
          have hFd : F' ∈ del K v := ⟨down _ hFl.1.2 _ (Finset.subset_insert v F'), hvF⟩
          obtain ⟨H, hH, hsub, hc⟩ := hd.1 F' hFd
          refine ⟨H, List.mem_append_left _ ((m1 H).2 ⟨hH, hc⟩), v, Finset.mem_insert_self v F', ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_inter] at hx
            exact Finset.mem_erase.2 ⟨fun h => hGv (h ▸ hx.1), hx.2⟩
          · rw [her, Finset.inter_insert_of_notMem hH.2]
            exact Finset.inter_eq_right.2 hsub
        · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hG
          obtain ⟨H', hH', x, hx, h1, h2⟩ := s2 a2 F' b2 hl2 G' hG'
          have hxv : x ≠ v := fun h => hvF (h ▸ hx)
          refine ⟨insert v H', List.mem_append_right _ (List.mem_map_of_mem hH'), x,
            Finset.mem_insert_of_mem hx, ?_, ?_⟩
          · rw [← Finset.insert_inter_distrib, Finset.erase_insert_of_ne hxv.symm]
            exact Finset.insert_subset_insert v h1
          · rw [← Finset.insert_inter_distrib, Finset.erase_insert_of_ne hxv.symm, h2]
      · rcases c with _ | ⟨F0, c⟩
        · simp only [List.append_nil] at hc1
          simp only [List.nil_append] at hc2
          subst hc1
          obtain ⟨F', b2, hl2, hF', hb2⟩ := List.map_eq_cons_iff.1 hc2.symm
          subst hF'
          have hFl : F' ∈ link K v ∧ F'.card = n := (m2 F').1 (by rw [hl2]; simp)
          have hvF := hFl.1.1
          have hGv : v ∉ G := ((m1 G).1 hG).1.2
          have hFd : F' ∈ del K v := ⟨down _ hFl.1.2 _ (Finset.subset_insert v F'), hvF⟩
          obtain ⟨H, hH, hsub, hc⟩ := hd.1 F' hFd
          refine ⟨H, (m1 H).2 ⟨hH, hc⟩, v, Finset.mem_insert_self v F', ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_inter] at hx
            exact Finset.mem_erase.2 ⟨fun h => hGv (h ▸ hx.1), hx.2⟩
          · rw [Finset.erase_insert hvF, Finset.inter_insert_of_notMem hH.2]
            exact Finset.inter_eq_right.2 hsub
        · simp only [List.cons_append, List.cons.injEq] at hc2
          obtain ⟨rfl, _⟩ := hc2
          exact s1 a F c hc1 G hG

/-- Shelling form: if each base window is pure and shellable, each slant window is, and `K` is. -/
theorem slant_rule_shell [Finite α] [Finite β] (hK : Labelled K lab n) (he : ∅ ∈ K) (M : SlantSystem K lab)
    (hB : ∀ ρ ∈ K, ∀ m, ρ.card + m = n → PureN m (win K lab ρ (M.B (ρ.image lab))) ∧
      Shellable m (win K lab ρ (M.B (ρ.image lab)))) :
    (∀ m, ∀ ρ ∈ K, ρ.card + m = n → ∀ S, IsWindow M (ρ.image lab) S →
      PureN m (win K lab ρ S) ∧ Shellable m (win K lab ρ S)) ∧ PureN n K ∧ Shellable n K := by
  have h := slant_rule hK M (fun m L => PureN m L ∧ Shellable m L) (fun m L v hd h1 h2 => shell_step m L v hd h1 h2) hB
  refine ⟨h, ?_⟩
  have := h n ∅ he (by simp) Set.univ ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  rwa [win_univ] at this

/-- The triangle law and the orders on the lifts. -/
structure TurningOrder (K : Set (Finset α)) (lab : α → β) (P : Type*) where
  F : P ≃ P
  q : P → β
  lt : Finset β → P → P → Prop
  τ : Finset β → P → P
  fibre : ∀ p p', q p = q p' → ∃ k : ℤ, p' = (F ^ k) p
  irrefl : ∀ σ p, ¬ lt σ p p
  trans : ∀ σ p p' p'', lt σ p p' → lt σ p' p'' → lt σ p p''
  turn : ∀ σ p, lt σ p (F p)
  mono : ∀ σ ∈ Labs K lab, ∀ p p', q p ∈ lk K lab σ → q p' ∈ lk K lab σ → lt σ p p' → lt σ (τ σ p) (τ σ p')
  weak : ∀ σ ∈ Labs K lab, ∀ x ∈ lk K lab σ, ∀ p p', q p ∈ lk K lab (insert x σ) → q p' ∈ lk K lab (insert x σ) →
    lt (insert x σ) p p' → lt σ p p'
  triangle : ∀ σ ∈ Labs K lab, ∀ x ∈ lk K lab σ, ∀ p, q p ∈ lk K lab (insert x σ) →
    τ (insert x σ) p = τ σ p ∨
      ∃ x', q x' = x ∧ lt σ p x' ∧ (lt σ (F.symm x') (τ (insert x σ) p) ∨ F.symm x' = τ (insert x σ) p)

/-- A cut: closed downwards for all orders; each label has a lift in the turn after the cut. -/
structure Cut {P : Type*} (T : TurningOrder K lab P) where
  J : Set P
  lower : ∀ σ p p', T.lt σ p p' → p' ∈ J → p ∈ J
  rep : β → P
  rep_q : ∀ x, T.q (rep x) = x
  rep_out : ∀ x, rep x ∉ J
  rep_in : ∀ x, T.F.symm (rep x) ∈ J

omit [DecidableEq α] in
theorem lt_pow {P : Type*} (T : TurningOrder K lab P) (σ : Finset β) (p : P) :
    ∀ k : ℕ, (T.F ^ k) p = p ∨ T.lt σ p ((T.F ^ k) p)
  | 0 => Or.inl rfl
  | k + 1 => by
    have h : (T.F ^ (k + 1)) p = T.F ((T.F ^ k) p) := by rw [pow_succ']; rfl
    rw [h]
    rcases lt_pow T σ p k with h' | h'
    · rw [h']; exact Or.inr (T.turn σ p)
    · exact Or.inr (T.trans σ _ _ _ h' (T.turn σ _))

omit [DecidableEq α] in
theorem symm_pow_mem {P : Type*} {T : TurningOrder K lab P} (c : Cut T) {p : P} (hp : p ∈ c.J) :
    ∀ k : ℕ, (T.F.symm ^ k) p ∈ c.J
  | 0 => hp
  | k + 1 => by
    have h : (T.F.symm ^ (k + 1)) p = T.F.symm ((T.F.symm ^ k) p) := by rw [pow_succ']; rfl
    rw [h]
    refine c.lower ∅ _ ((T.F.symm ^ k) p) ?_ (symm_pow_mem c hp k)
    have := T.turn ∅ (T.F.symm ((T.F.symm ^ k) p))
    rwa [Equiv.apply_symm_apply] at this

def slantSystem {P : Type*} (T : TurningOrder K lab P) (c : Cut T) : SlantSystem K lab where
  lt σ z x := T.lt σ (c.rep z) (c.rep x)
  B σ := {x | T.τ σ (c.rep x) ∈ c.J}
  irrefl σ x := T.irrefl σ _
  trans σ x y z := T.trans σ _ _ _
  s1 σ hσ x hx z hz h hxB := by
    refine c.lower σ _ _ (T.mono σ hσ (c.rep z) (c.rep x) ?_ ?_ h) hxB
    · rw [c.rep_q]; exact hz
    · rw [c.rep_q]; exact hx
  s2 σ hσ x hx y hy z hz h := by
    refine T.weak σ hσ x hx _ _ ?_ ?_ h
    · rw [c.rep_q]; exact hz
    · rw [c.rep_q]; exact hy
  s3 σ hσ x hx _ z hz hzB := by
    rcases T.triangle σ hσ x hx (c.rep z) (by rw [c.rep_q]; exact hz) with h | ⟨x', hx', h1, h2⟩
    · left; show T.τ σ (c.rep z) ∈ c.J; rw [← h]; exact hzB
    · right
      have hJ : T.F.symm x' ∈ c.J := by
        rcases h2 with h2 | h2
        · exact c.lower σ _ _ h2 hzB
        · rw [h2]; exact hzB
      obtain ⟨k, hk⟩ := T.fibre x' (c.rep x) (by rw [hx', c.rep_q])
      rcases lt_or_ge k 0 with hneg | hpos
      · exfalso
        obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
        refine c.rep_out x ?_
        have e : c.rep x = (T.F.symm ^ m) (T.F.symm x') := by
          rw [hk, hm, zpow_neg]
          have : (T.F ^ ((m : ℤ) + 1))⁻¹ = T.F.symm ^ m * T.F.symm := by
            rw [← pow_succ, ← Equiv.Perm.inv_def, inv_pow]; norm_cast
          rw [this]; rfl
        rw [e]; exact symm_pow_mem c hJ m
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
        show T.lt σ (c.rep z) (c.rep x)
        rw [hk, zpow_natCast]
        rcases lt_pow T σ x' m with h | h
        · rw [h]; exact h1
        · exact T.trans σ _ _ _ h1 h

omit [DecidableEq α] in
/-- the labels between the cut `J` and a second set `J'` of lifts that is closed
downwards at `σ` and holds all lifts whose shift is in `J`. -/
theorem sector_isWindow {P : Type*} (T : TurningOrder K lab P) (c : Cut T) (σ : Finset β) (J' : Set P)
    (low : ∀ p p', T.lt σ p p' → p' ∈ J' → p ∈ J') (wide : ∀ p, T.τ σ p ∈ c.J → p ∈ J') :
    IsWindow (slantSystem T c) σ {x | c.rep x ∈ J'} :=
  ⟨fun _ _ h => wide _ h, fun _ _ h _ _ hz => low _ _ hz h⟩

/-! ## The flag form: the base is read off from the compatibility of labels

`comp` = compatible, `rk` = the position of a label after the cut. A clique = a set of pairwise compatible labels.
`flagBase σ` = the labels of the link of `σ` that are compatible with each label of the link of smaller rank.
`Exchange` = the one hypothesis: if `x`, `z` are compatible labels of the link of `σ`, `x` not later than `z`, and `z` has an
earlier incompatible label in the link of `σ`, then `z` has an earlier incompatible label in the link of `σ + x`. -/

/-- Pairwise compatible. -/
def Clique (comp : β → β → Prop) (σ : Finset β) : Prop := ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → comp x y

/-- The labels outside `σ` that are compatible with all of `σ`. -/
def lkF (comp : β → β → Prop) (σ : Finset β) : Set β := {x | x ∉ σ ∧ ∀ y ∈ σ, comp x y}

/-- The base in the link of `σ`. -/
def flagBase (comp : β → β → Prop) (rk : β → ℕ) (σ : Finset β) : Set β :=
  {x | x ∈ lkF comp σ ∧ ∀ y ∈ lkF comp σ, rk y < rk x → comp x y}

/-- The exchange rule. -/
def Exchange (comp : β → β → Prop) (rk : β → ℕ) : Prop :=
  ∀ σ, Clique comp σ → ∀ x ∈ lkF comp σ, ∀ z ∈ lkF comp (insert x σ), ∀ y ∈ lkF comp σ, ¬ comp z y → rk y < rk z →
    rk x ≤ rk z → ∃ y' ∈ lkF comp (insert x σ), ¬ comp z y' ∧ rk y' < rk z

section flag

variable {comp : β → β → Prop} {rk : β → ℕ}

omit [DecidableEq β] in
theorem clique_mono {σ τ : Finset β} (h : Clique comp σ) (hτ : τ ⊆ σ) : Clique comp τ :=
  fun x hx y hy => h x (hτ hx) y (hτ hy)

theorem clique_insert (hs : ∀ x y, comp x y → comp y x) {σ : Finset β} (h : Clique comp σ) {x : β}
    (hx : x ∈ lkF comp σ) : Clique comp (insert x σ) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
  · exact absurd (h1.trans h2.symm) hab
  · rw [h1]; exact hx.2 b h2
  · rw [h2]; exact hs _ _ (hx.2 a h1)
  · exact h a h1 b h2 hab

theorem lkF_insert {σ : Finset β} {x z : β} (hz : z ∈ lkF comp (insert x σ)) : z ∈ lkF comp σ :=
  ⟨fun h => hz.1 (Finset.mem_insert_of_mem h), fun y hy => hz.2 y (Finset.mem_insert_of_mem hy)⟩

/-- The base passes to links. -/
theorem flagBase_mono {σ : Finset β} {x z : β} (hz : z ∈ lkF comp (insert x σ)) (h : z ∈ flagBase comp rk σ) :
    z ∈ flagBase comp rk (insert x σ) :=
  ⟨hz, fun y hy hyz => h.2 y (lkF_insert hy) hyz⟩

theorem flagBase_exchange (hex : Exchange comp rk) {σ : Finset β} (hσ : Clique comp σ) {x z : β}
    (hx : x ∈ lkF comp σ) (hz : z ∈ flagBase comp rk (insert x σ)) (hxz : rk x ≤ rk z) : z ∈ flagBase comp rk σ := by
  refine ⟨lkF_insert hz.1, fun y hy hyz => ?_⟩
  by_contra hc
  obtain ⟨y', hy', h1, h2⟩ := hex σ hσ x hx z hz.1 y hy hc hyz hxz
  exact h1 (hz.2 y' hy' h2)

/-- A set of labels of a face is a clique, and the link in `K` lies in the link of the flag complex. -/
theorem lk_sub_lkF (hc : ∀ σ ∈ Labs K lab, Clique comp σ) {σ : Finset β} {x : β} (hx : x ∈ lk K lab σ) :
    x ∈ lkF comp σ :=
  ⟨hx.1, fun y hy => hc _ hx.2 x (Finset.mem_insert_self x σ) y (Finset.mem_insert_of_mem hy)
    fun h => hx.1 (h ▸ hy)⟩

/-- The order: `z < x` if `z` has smaller rank and `x` is not in the base. -/
def flagSystem (K : Set (Finset α)) (lab : α → β) (hc : ∀ σ ∈ Labs K lab, Clique comp σ) (hex : Exchange comp rk) :
    SlantSystem K lab where
  lt σ z x := rk z < rk x ∧ x ∉ flagBase comp rk σ
  B σ := flagBase comp rk σ
  irrefl σ x h := lt_irrefl _ h.1
  trans σ x y z h1 h2 := ⟨h1.1.trans h2.1, h2.2⟩
  s1 σ _ x _ z _ h hx := absurd hx h.2
  s2 σ _ x _ y hy z _ h := ⟨h.1, fun hB => h.2 (flagBase_mono (lk_sub_lkF hc hy) hB)⟩
  s3 σ hσ x hx hxB z _ hzB := by
    by_cases h : rk x ≤ rk z
    · exact Or.inl (flagBase_exchange hex (hc σ hσ) (lk_sub_lkF hc hx) hzB h)
    · exact Or.inr ⟨not_le.1 h, hxB⟩

/-- the sector `rk < m`, a part `T` of the labels of rank `m`, and the base of the link. -/
theorem sector_base_isWindow (hc : ∀ σ ∈ Labs K lab, Clique comp σ) (hex : Exchange comp rk) (σ : Finset β) (m : ℕ)
    (T : Set β) (hT : ∀ x ∈ T, rk x = m) :
    IsWindow (flagSystem K lab hc hex) σ ({x | rk x < m} ∪ T ∪ flagBase comp rk σ) := by
  refine ⟨fun x _ h => Or.inr h, fun x _ hx z _ hz => Or.inl (Or.inl ?_)⟩
  have h1 : rk z < rk x := hz.1
  rcases hx with (hx | hx) | hx
  · exact h1.trans hx
  · exact (hT x hx) ▸ h1
  · exact absurd hx hz.2

/-- The deletion rule in the flag form, shelling. -/
theorem flag_rule_shell [Finite α] [Finite β] (hK : Labelled K lab n) (he : ∅ ∈ K)
    (hc : ∀ σ ∈ Labs K lab, Clique comp σ) (hex : Exchange comp rk)
    (hB : ∀ ρ ∈ K, ∀ m, ρ.card + m = n → PureN m (win K lab ρ (flagBase comp rk (ρ.image lab))) ∧
      Shellable m (win K lab ρ (flagBase comp rk (ρ.image lab)))) :
    (∀ m, ∀ ρ ∈ K, ρ.card + m = n → ∀ c : ℕ, ∀ T : Set β, (∀ x ∈ T, rk x = c) →
      PureN m (win K lab ρ ({x | rk x < c} ∪ T ∪ flagBase comp rk (ρ.image lab))) ∧
      Shellable m (win K lab ρ ({x | rk x < c} ∪ T ∪ flagBase comp rk (ρ.image lab)))) ∧ PureN n K ∧ Shellable n K := by
  have h := slant_rule_shell hK he (flagSystem K lab hc hex) hB
  exact ⟨fun m ρ hρ hm c T hT => h.1 m ρ hρ hm _ (sector_base_isWindow hc hex _ c T hT), h.2⟩

/-- some subset of the base completes `σ` to a maximal clique. -/
theorem base_completes [Finite β] (hs : ∀ x y, comp x y → comp y x) (hex : Exchange comp rk) :
    ∀ N : ℕ, ∀ σ : Finset β, Clique comp σ → (lkF comp σ).ncard = N →
      ∃ D : Finset β, (∀ x ∈ D, x ∈ flagBase comp rk σ) ∧ Clique comp (σ ∪ D) ∧ lkF comp (σ ∪ D) = ∅ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro σ hσ hN
    by_cases hne : (lkF comp σ).Nonempty
    · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image (lkF comp σ) rk (Set.toFinite _) hne
      have hlt : (lkF comp (insert x σ)).ncard < N := by
        rw [← hN]
        refine Set.ncard_lt_ncard ⟨fun z hz => lkF_insert hz, fun h => ?_⟩ (Set.toFinite _)
        exact (h hx).1 (Finset.mem_insert_self x σ)
      obtain ⟨D, h1, h2, h3⟩ := ih _ hlt (insert x σ) (clique_insert hs hσ hx) rfl
      have e : σ ∪ insert x D = insert x σ ∪ D := by ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      refine ⟨insert x D, fun z hz => ?_, by rw [e]; exact h2, by rw [e]; exact h3⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hx, fun y hy hyx => absurd (hmin y hy) (not_le.2 hyx)⟩
      · exact flagBase_exchange hex hσ hx (h1 z hz) (hmin z (lkF_insert (h1 z hz).1))
    · refine ⟨∅, by simp, by simpa using hσ, ?_⟩
      rw [Finset.union_empty]; exact Set.not_nonempty_iff_eq_empty.1 hne

/-- A flag complex whose maximal cliques have `n` labels, with a rank function that has the exchange rule
and compatible ties, is vertex decomposable. No hypothesis on base windows is left. -/
theorem flag_vd [Finite β] (hs : ∀ x y, comp x y → comp y x) (hex : Exchange comp rk)
    (tie : ∀ x y, x ≠ y → rk x = rk y → comp x y)
    (hn : ∀ σ, Clique comp σ → lkF comp σ = ∅ → σ.card = n) : VD n {s : Finset β | Clique comp s} := by
  classical
  have := Fintype.ofFinite β
  have hL : ∀ σ ∈ Labs {s : Finset β | Clique comp s} (id : β → β), Clique comp σ := by
    rintro σ ⟨ρ, hρ, rfl⟩; simpa using hρ
  have hK : Labelled {s : Finset β | Clique comp s} (id : β → β) n := by
    refine ⟨fun s h t ht => clique_mono h ht, fun s _ v _ w _ h => h, fun s h => ?_⟩
    obtain ⟨D, _, h2, h3⟩ := base_completes hs hex _ s h rfl
    rw [← hn _ h2 h3]; exact Finset.card_le_card Finset.subset_union_left
  refine (slant_rule_vd hK (by intro x hx; simp at hx) (flagSystem _ id hL hex) ?_).2
  intro ρ hρ m hm
  have hρ' : Clique comp ρ := hρ
  obtain ⟨D, h1, h2, h3⟩ := base_completes hs hex _ ρ hρ' rfl
  have hdis : Disjoint ρ D := Finset.disjoint_left.2 fun a ha hD => (h1 a hD).1.1 ha
  have hcard : D.card = m := by
    have := hn _ h2 h3
    rw [Finset.card_union_of_disjoint hdis] at this; omega
  have hB : ∀ x, x ∈ flagBase comp rk ρ → x ∈ D := by
    intro x hx
    by_contra hxD
    have : x ∈ lkF comp (ρ ∪ D) := by
      refine ⟨fun h => (Finset.mem_union.1 h).elim hx.1.1 hxD, fun y hy => ?_⟩
      rcases Finset.mem_union.1 hy with hy | hy
      · exact hx.1.2 y hy
      · have hxy : x ≠ y := fun h => hxD (h ▸ hy)
        rcases lt_trichotomy (rk y) (rk x) with h | h | h
        · exact hx.2 y (h1 y hy).1 h
        · exact tie x y hxy h.symm
        · exact hs _ _ ((h1 y hy).2 x hx.1 h)
    rw [h3] at this; exact this
  have e : win {s : Finset β | Clique comp s} id ρ (flagBase comp rk (ρ.image id)) = {s | s ⊆ D} := by
    rw [Finset.image_id]
    ext t
    constructor
    · rintro ⟨_, _, h⟩ v hv; exact hB v (h v hv)
    · intro ht
      refine ⟨Finset.disjoint_of_subset_left ht hdis.symm, ?_, fun v hv => h1 v (ht hv)⟩
      refine clique_mono h2 fun a ha => ?_
      rcases Finset.mem_union.1 ha with h | h
      · exact Finset.mem_union_right _ (ht h)
      · exact Finset.mem_union_left _ h
  show VD m (win {s : Finset β | Clique comp s} id ρ (flagBase comp rk (ρ.image id)))
  rw [e, ← hcard]; exact VD.simplex D

/-- One window of places. -/
structure Frame (comp : β → β → Prop) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  t : β → ℤ
  d : β → V
  l : β → V →ₗ[ℝ] ℝ
  lp : β → V →ₗ[ℝ] ℝ
  le0 : ∀ a b, a ≠ b → t b ≤ t a → l a (d b) ≤ 0
  zero : ∀ a b, a ≠ b → t b ≤ t a → (l a (d b) = 0 ↔ comp a b)
  plus : ∀ a b, a ≠ b → t b ≤ t a → lp b (d a) = - l a (d b)
  diag : ∀ a, l a (d a) = 1
  diagp : ∀ a, lp a (d a) = -1
  tie : ∀ a b, a ≠ b → t a = t b → comp a b
  star : ∀ σ, Clique comp σ → ∀ v : V, ∃ D : Finset β, ∃ c : β → ℝ, (∀ y ∈ D, y ∈ lkF comp σ) ∧ Clique comp D ∧
    (∀ y ∈ D, 0 < c y) ∧ v = ∑ b ∈ σ ∪ D, c b • d b

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem clique_union (hs : ∀ x y, comp x y → comp y x) {σ D : Finset β} (h1 : Clique comp σ) (h2 : Clique comp D)
    (h : ∀ y ∈ D, y ∈ lkF comp σ) : Clique comp (σ ∪ D) := by
  intro a ha b hb hab
  rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
  · exact h1 a ha b hb hab
  · exact hs _ _ ((h b hb).2 a ha)
  · exact (h a ha).2 b hb
  · exact h2 a ha b hb hab

/-- The window ends at `z`. Hand proof: write `d_y` in the star of `σ + x`. The earliest `b` with a
coefficient that is not 0 has the coefficient `⟨d_b, l_y⟩ ≤ 0` if `b` is before `y`; so `b` is not in `D`, not in `σ`, and
`b = x`. So no term is before both `x` and `y`. The pairing with `l_z` is negative on `d_y` and 0 on `σ + x`; so some `w` in `D`
has `⟨d_w, l_z⟩ < 0`. -/
theorem frame_exchange (hs : ∀ x y, comp x y → comp y x) (F : Frame comp V) {σ : Finset β} (hσ : Clique comp σ) {x y z : β}
    (hx : x ∈ lkF comp σ) (hz : z ∈ lkF comp (insert x σ)) (hy : y ∈ lkF comp σ) (hyz : y ≠ z) (hc : ¬ comp z y)
    (hmax : ∀ b, F.t b ≤ F.t z) :
    ∃ w ∈ lkF comp (insert x σ), ¬ comp z w ∧ w ≠ z ∧ (F.t x ≤ F.t w ∨ F.t y ≤ F.t w) := by
  classical
  have hτ := clique_insert hs hσ hx
  obtain ⟨D, c, h1, h2, h3, h4⟩ := F.star _ hτ (F.d y)
  have hcl := clique_union hs hτ h2 h1
  have supp : ∀ b ∈ insert x σ ∪ D, c b ≠ 0 → F.t x ≤ F.t b ∨ F.t y ≤ F.t b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b0, hb0, hcb0, hb0x, hb0y⟩ := hcon
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image ((insert x σ ∪ D).filter fun b => c b ≠ 0) F.t
      ⟨b0, Finset.mem_filter.2 ⟨hb0, hcb0⟩⟩
    obtain ⟨hbm, hcb⟩ := Finset.mem_filter.1 hb
    have hbb0 := hmin b0 (Finset.mem_filter.2 ⟨hb0, hcb0⟩)
    have hby : F.t b < F.t y := lt_of_le_of_lt hbb0 hb0y
    have hbx : F.t b < F.t x := lt_of_le_of_lt hbb0 hb0x
    have hyb : y ≠ b := fun h => by rw [h] at hby; exact lt_irrefl _ hby
    have e : F.lp b (F.d y) = - c b := by
      rw [h4, map_sum, Finset.sum_eq_single b]
      · rw [map_smul, F.diagp, smul_eq_mul]; ring
      · intro b' hb' hne
        by_cases h0 : c b' = 0
        · simp [h0]
        · have := hmin b' (Finset.mem_filter.2 ⟨hb', h0⟩)
          rw [map_smul, F.plus b' b hne this, (F.zero b' b hne this).2 (hcl b' hb' b hbm hne)]; simp
      · exact fun h => absurd hbm h
    rw [F.plus y b hyb hby.le] at e
    have hle := F.le0 y b hyb hby.le
    have hne0 : F.l y (F.d b) ≠ 0 := fun h => hcb (by linarith)
    have hnc : ¬ comp y b := fun h => hne0 ((F.zero y b hyb hby.le).2 h)
    rcases Finset.mem_union.1 hbm with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact lt_irrefl _ hbx
      · exact hnc (hy.2 b h)
    · have := h3 b h; linarith
  have hneg : F.l z (F.d y) < 0 :=
    lt_of_le_of_ne (F.le0 z y hyz.symm (hmax y)) fun h => hc ((F.zero z y hyz.symm (hmax y)).1 h)
  have : ∃ w ∈ insert x σ ∪ D, c w * F.l z (F.d w) < 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 ≤ F.l z (F.d y) := by
      rw [h4, map_sum]
      exact Finset.sum_nonneg fun b hb => by rw [map_smul, smul_eq_mul]; exact hcon b hb
    linarith
  obtain ⟨w, hw, hwneg⟩ := this
  have hcw : c w ≠ 0 := fun h => by rw [h, zero_mul] at hwneg; exact lt_irrefl _ hwneg
  rcases Finset.mem_union.1 hw with h | h
  · have hwz : z ≠ w := fun h' => hz.1 (h' ▸ h)
    have := (F.zero z w hwz (hmax w)).2 (hz.2 w h)
    rw [this, mul_zero] at hwneg; exact absurd hwneg (lt_irrefl _)
  · have hwz : w ≠ z := by
      rintro rfl
      rw [F.diag, mul_one] at hwneg
      linarith [h3 w h]
    refine ⟨w, h1 w h, fun hcomp => ?_, hwz, supp w hw hcw⟩
    rw [(F.zero z w hwz.symm (hmax w)).2 hcomp, mul_zero] at hwneg
    exact lt_irrefl _ hwneg

/-- The windows that end at the labels `z`, seen from one cut: a label that is not later than `z` keeps its time, a later
label moves one turn back, before the cut. -/
def CutFrames (comp : β → β → Prop) (rk : β → ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] : Prop :=
  ∀ z, ∃ F : Frame comp V, (∀ b, rk b ≤ rk z → F.t b = rk b) ∧ ∀ b, rk z < rk b → F.t b < 0

theorem exchange_of_frames (hs : ∀ x y, comp x y → comp y x) (hF : CutFrames comp rk V) : Exchange comp rk := by
  intro σ hσ x hx z hz y hy hc hyz hxz
  obtain ⟨F, h1, h2⟩ := hF z
  have hmax : ∀ b, F.t b ≤ F.t z := by
    intro b
    rw [h1 z le_rfl]
    rcases le_or_gt (rk b) (rk z) with h | h
    · rw [h1 b h]; exact_mod_cast h
    · have := h2 b h; omega
  obtain ⟨w, hw, hcw, hwz, ht⟩ := frame_exchange hs F hσ hx hz hy (fun h => by rw [h] at hyz; exact lt_irrefl _ hyz) hc hmax
  have hle : rk w ≤ rk z := by
    by_contra h
    have h3 := h2 w (not_le.1 h)
    rw [h1 x hxz, h1 y hyz.le] at ht
    omega
  refine ⟨w, hw, hcw, lt_of_le_of_ne hle fun h => hcw (F.tie z w hwz.symm ?_)⟩
  rw [h1 z le_rfl, h1 w hle, h]

theorem fan_vd [Finite β] (hs : ∀ x y, comp x y → comp y x) (hF : CutFrames comp rk V)
    (hn : ∀ σ, Clique comp σ → lkF comp σ = ∅ → σ.card = n) : VD n {s : Finset β | Clique comp s} := by
  refine flag_vd hs (exchange_of_frames hs hF) (fun x y hxy h => ?_) hn
  obtain ⟨F, h1, _⟩ := hF x
  exact F.tie x y hxy (by rw [h1 x le_rfl, h1 y h.symm.le, h])

/-- `w` is a place of the window whose root is orthogonal to all `l_b`, `b ∈ σ`; `x'` is a label
of the base, later than `w`. Then `⟨d_w, l_x'⟩ = 0`. Hand proof: write `d_w` in the star of `σ`. The latest `b` with a coefficient
that is not 0 has the coefficient `⟨d_w, l_b⟩`; this is 0 on `σ` and not positive on `D` if `b` is after `w`. So all terms are at or
before `w`, before `x'`; they are compatible with `x'`, on `σ` by definition and on `D` by the definition of the base. -/
theorem base_sign (hs : ∀ x y, comp x y → comp y x) (F : Frame comp V) (hF : ∀ b, F.t b = rk b) {σ : Finset β}
    (hσ : Clique comp σ) {w x' : β} (hw : ∀ b ∈ σ, F.l b (F.d w) = 0) (hx : x' ∈ flagBase comp rk σ)
    (hlt : F.t w < F.t x') : F.l x' (F.d w) = 0 := by
  classical
  obtain ⟨D, c, h1, h2, h3, h4⟩ := F.star _ hσ (F.d w)
  have hcl := clique_union hs hσ h2 h1
  have supp : ∀ b ∈ σ ∪ D, c b ≠ 0 → F.t b ≤ F.t w := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b0, hb0, hcb0, hb0w⟩ := hcon
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image ((σ ∪ D).filter fun b => c b ≠ 0) F.t
      ⟨b0, Finset.mem_filter.2 ⟨hb0, hcb0⟩⟩
    obtain ⟨hbm, hcb⟩ := Finset.mem_filter.1 hb
    have hbw : F.t w < F.t b := lt_of_lt_of_le hb0w (hmax b0 (Finset.mem_filter.2 ⟨hb0, hcb0⟩))
    have hwb : b ≠ w := fun h => by rw [h] at hbw; exact lt_irrefl _ hbw
    have e : F.l b (F.d w) = c b := by
      conv_lhs => rw [h4]
      rw [map_sum, Finset.sum_eq_single b]
      · rw [map_smul, F.diag, smul_eq_mul, mul_one]
      · intro b' hb' hne
        by_cases h0 : c b' = 0
        · simp [h0]
        · have := hmax b' (Finset.mem_filter.2 ⟨hb', h0⟩)
          rw [map_smul, (F.zero b b' hne.symm this).2 (hcl b hbm b' hb' hne.symm)]; simp
      · exact fun h => absurd hbm h
    rcases Finset.mem_union.1 hbm with h | h
    · exact hcb (by rw [← e]; exact hw b h)
    · have := h3 b h
      have := F.le0 b w hwb hbw.le
      linarith
  rw [h4, map_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  by_cases h0 : c b = 0
  · simp [h0]
  · have hb1 : F.t b < F.t x' := lt_of_le_of_lt (supp b hb h0) hlt
    have hne : x' ≠ b := fun h => by rw [h] at hb1; exact lt_irrefl _ hb1
    have hcomp : comp x' b := by
      rcases Finset.mem_union.1 hb with h | h
      · exact hx.1.2 b h
      · refine hx.2 b (h1 b h) ?_
        rw [hF, hF] at hb1; exact_mod_cast hb1
    rw [map_smul, (F.zero x' b hne hb1.le).2 hcomp, smul_zero]

end flag

end SlantClass

end

section
open Finset
set_option linter.unusedSectionVars false

namespace SlantClass

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {K : Set (Finset α)} {lab : α → β} {n : ℕ}

omit [DecidableEq α] in
theorem labs_sub {K' : Set (Finset α)} (h : K' ⊆ K) : Labs K' lab ⊆ Labs K lab := by
  rintro σ ⟨ρ, hρ, rfl⟩; exact ⟨ρ, h hρ, rfl⟩

omit [DecidableEq α] in
theorem lk_sub {K' : Set (Finset α)} (h : K' ⊆ K) (σ : Finset β) : lk K' lab σ ⊆ lk K lab σ :=
  fun _ hx => ⟨hx.1, labs_sub h hx.2⟩

/-- A slant system restricts to each subcomplex, with the same orders and the same bases. -/
def SlantSystem.restrict (M : SlantSystem K lab) {K' : Set (Finset α)} (h : K' ⊆ K) : SlantSystem K' lab where
  lt := M.lt
  B := M.B
  irrefl := M.irrefl
  trans := M.trans
  s1 := fun σ hσ x hx z hz => M.s1 σ (labs_sub h hσ) x (lk_sub h _ hx) z (lk_sub h _ hz)
  s2 := fun σ hσ x hx y hy z hz => M.s2 σ (labs_sub h hσ) x (lk_sub h _ hx) y (lk_sub h _ hy) z (lk_sub h _ hz)
  s3 := fun σ hσ x hx hxB z hz => M.s3 σ (labs_sub h hσ) x (lk_sub h _ hx) hxB z (lk_sub h _ hz)

/-- One slant system of the maximal row; base windows pure and shellable in each flat: then the row of each flat `X`
is pure with facets of `dim X` atoms, and shellable. -/
theorem slant_flats [Finite α] [Finite β] {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    (hK : Labelled K lab n) (he : ∅ ∈ K) (M : SlantSystem K lab) (v : α → E) (Fl : Set (Submodule 𝕜 E))
    (indep : ∀ s ∈ K, LinearIndependent 𝕜 fun a : s => v a)
    (hB : ∀ X ∈ Fl, ∀ ρ ∈ {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X}, ∀ m, ρ.card + m = Module.finrank 𝕜 X →
      PureN m (win {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} lab ρ (M.B (ρ.image lab))) ∧
      Shellable m (win {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} lab ρ (M.B (ρ.image lab)))) :
    ∀ X ∈ Fl, PureN (Module.finrank 𝕜 X) {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} ∧
      Shellable (Module.finrank 𝕜 X) {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} := by
  intro X hX
  have hsub : {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} ⊆ K := fun s hs => hs.1
  have hL : Labelled {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} lab (Module.finrank 𝕜 X) :=
    { down := fun s hs t hts => ⟨hK.down s hs.1 t hts, fun a ha => hs.2 a (hts ha)⟩
      inj := fun s hs => hK.inj s hs.1
      card := fun s hs => by
        have h1 : LinearIndependent 𝕜 fun a : s => (⟨v a, hs.2 a a.2⟩ : X) :=
          LinearIndependent.of_comp X.subtype (by simpa [Function.comp_def] using indep s hs.1)
        simpa using h1.fintype_card_le_finrank }
  exact (slant_rule_shell hL ⟨he, by simp⟩ (M.restrict hsub) (hB X hX)).2

end SlantClass

end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SlantL85

open SlantClass Finset

variable {β : Type*} [DecidableEq β] {comp : β → β → Prop} {rk : β → ℕ}

/-- the exchange rule fails. -/
theorem not_exchange_of_two {σ : Finset β} (hσ : Clique comp σ) {x y z w : β} (hx : x ∈ lkF comp σ)
    (hz : z ∈ lkF comp (insert x σ)) (htwo : ∀ v ∈ lkF comp (insert x σ), v = z ∨ v = w)
    (hy : y ∈ lkF comp σ) (hzy : ¬ comp z y) (hyz : rk y < rk z) (hxz : rk x ≤ rk z) (hzw : rk z < rk w) :
    ¬ Exchange comp rk := by
  intro hex
  obtain ⟨y', hy', h1, h2⟩ := hex σ hσ x hx z hz y hy hzy hyz hxz
  rcases htwo y' hy' with h | h
  · rw [h] at h2; exact lt_irrefl _ h2
  · rw [h] at h2; exact lt_asymm h2 hzw

theorem exchange_of_pure (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {s : ℕ}
    (hdim : ∀ τ : Finset β, Clique comp τ → τ.card ≤ s)
    (hpure : ∀ σ, Clique comp σ → ∀ x ∈ lkF comp σ, ∀ z ∈ lkF comp (insert x σ), rk x ≤ rk z →
      (∃ y ∈ lkF comp σ, ¬ comp z y ∧ rk y < rk z) →
      ∃ F : Finset β, x ∈ F ∧ z ∉ F ∧ (∀ w ∈ F, w ∈ lkF comp σ) ∧ Clique comp (σ ∪ F) ∧ (σ ∪ F).card = s ∧
        ∀ w ∈ F, rk w < rk z ∨ w ∈ flagBase comp rk σ) :
    Exchange comp rk := by
  intro σ hσ x hx z hz y hy hzy hyz hxz
  obtain ⟨F, hxF, hzF, hFl, hcl, hcard, hFrk⟩ := hpure σ hσ x hx z hz hxz ⟨y, hy, hzy, hyz⟩
  have hzx : comp z x := hz.2 x (Finset.mem_insert_self x σ)
  have hzσ : z ∈ lkF comp σ := lkF_insert hz
  by_contra hcon
  push Not at hcon
  -- each label of `F` is compatible with `z`
  have hall : ∀ w ∈ F, comp z w := by
    intro w hw
    by_contra hzw
    have hwx : w ≠ x := fun h => hzw (h ▸ hzx)
    have hwl : w ∈ lkF comp (insert x σ) := by
      refine ⟨fun h => ?_, fun v hv => ?_⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact hwx h
        · exact (hFl w hw).1 h
      · rcases Finset.mem_insert.1 hv with h | h
        · rw [h]; exact hcl w (Finset.mem_union_right _ hw) x (Finset.mem_union_right _ hxF) hwx
        · exact (hFl w hw).2 v h
    have hle := hcon w hwl hzw
    rcases hFrk w hw with h | h
    · exact absurd h (not_lt.2 hle)
    · rcases lt_or_eq_of_le hle with h' | h'
      · exact hzw (hs _ _ (h.2 z hzσ h'))
      · exact hzF (hinj _ _ h' ▸ hw)
  -- then `σ ∪ F ∪ {z}` is a clique with `s + 1` elements
  have hzU : z ∉ σ ∪ F := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hzσ.1 h
    · exact hzF h
  have hcl2 : Clique comp (insert z (σ ∪ F)) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1]
      rcases Finset.mem_union.1 h2 with h | h
      · exact hzσ.2 b h
      · exact hall b h
    · rw [h2]
      rcases Finset.mem_union.1 h1 with h | h
      · exact hs _ _ (hzσ.2 a h)
      · exact hs _ _ (hall a h)
    · exact hcl a h1 b h2 hab
  have := hdim _ hcl2
  rw [Finset.card_insert_of_notMem hzU, hcard] at this
  omega

/-- The time class of an orbit: `gcd(2j, L) = gcd(j, L) * gcd(2, L / gcd(j, L))`. -/
theorem gcd_two_mul_eq (j L : ℕ) (hL : 0 < L) :
    Nat.gcd (2 * j) L = Nat.gcd j L * Nat.gcd 2 (L / Nat.gcd j L) := by
  obtain ⟨j', hj'⟩ := Nat.gcd_dvd_left j L
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right j L
  set c := Nat.gcd j L with hc
  have hcpos : 0 < c := Nat.gcd_pos_of_pos_right _ hL
  have hcop : Nat.gcd j' d = 1 := by
    have h1 : c = c * Nat.gcd j' d := by
      calc c = Nat.gcd j L := hc
        _ = Nat.gcd (c * j') (c * d) := by rw [← hj', ← hd]
        _ = c * Nat.gcd j' d := Nat.gcd_mul_left _ _ _
    have h2 : c * 1 = c * Nat.gcd j' d := by rw [mul_one]; exact h1
    exact (Nat.eq_of_mul_eq_mul_left hcpos h2).symm
  have hdq : L / c = d := by rw [hd, Nat.mul_div_cancel_left _ hcpos]
  rw [hdq]
  have e1 : Nat.gcd (2 * j) L = Nat.gcd (c * (2 * j')) (c * d) := by
    rw [hj', hd]; ring_nf
  rw [e1, Nat.gcd_mul_left, Nat.Coprime.gcd_mul_right_cancel 2 (show Nat.Coprime j' d from hcop)]

/-- `2L / lcm(2, d) = gcd(2j, L)`. -/
theorem div_lcm_eq (j L : ℕ) (hL : 0 < L) :
    2 * L / Nat.lcm 2 (L / Nat.gcd j L) = Nat.gcd (2 * j) L := by
  rw [gcd_two_mul_eq j L hL]
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right j L
  set c := Nat.gcd j L with hc
  have hcpos : 0 < c := Nat.gcd_pos_of_pos_right _ hL
  have hdq : L / c = d := by rw [hd, Nat.mul_div_cancel_left _ hcpos]
  rw [hdq]
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd; omega
    · exact h
  have hlpos : 0 < Nat.lcm 2 d := Nat.lcm_pos (by norm_num) hdpos
  have key : 2 * L = c * Nat.gcd 2 d * Nat.lcm 2 d := by
    rw [mul_assoc, Nat.gcd_mul_lcm, hd]; ring
  rw [key, Nat.mul_div_cancel _ hlpos]

theorem phase_time_iff (j L d1 : ℕ) (hL : 0 < L) (hd1 : d1 ∣ 2 * L) :
    Nat.gcd (2 * j) L ∣ 2 * L / d1 ↔ d1 ∣ Nat.lcm 2 (L / Nat.gcd j L) := by
  have hl : Nat.lcm 2 (L / Nat.gcd j L) ∣ 2 * L :=
    Nat.lcm_dvd (Dvd.intro L rfl) (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j L)) 2)
  rw [← div_lcm_eq j L hL]
  exact Nat.div_dvd_div_iff_left (by omega) hl hd1

/-- Congruence modulo `a` gives congruence modulo `b` for all integers exactly when `b ∣ a`. -/
theorem modEq_imp_iff (a b : ℤ) : (∀ t t' : ℤ, t ≡ t' [ZMOD a] → t ≡ t' [ZMOD b]) ↔ b ∣ a := by
  constructor
  · intro h
    have := h a 0 (by simp [Int.ModEq])
    exact (Int.modEq_zero_iff_dvd.1 this)
  · intro h t t' ht
    exact Int.ModEq.of_dvd h ht

/-- The exchange rule at one face `σ`. -/
def ExchangeAt (comp : β → β → Prop) (rk : β → ℕ) (σ : Finset β) : Prop :=
  ∀ x ∈ lkF comp σ, ∀ z ∈ lkF comp (insert x σ), ∀ y ∈ lkF comp σ, ¬ comp z y → rk y < rk z →
    rk x ≤ rk z → ∃ y' ∈ lkF comp (insert x σ), ¬ comp z y' ∧ rk y' < rk z

theorem exchange_iff_at : Exchange comp rk ↔ ∀ σ, Clique comp σ → ExchangeAt comp rk σ :=
  ⟨fun h σ hσ => h σ hσ, fun h σ hσ => h σ hσ⟩

/-- `z` in the base of `σ + x` and `x` not later than `z` give `z` in the base
of `σ`. -/
theorem exchangeAt_iff_base {σ : Finset β} : ExchangeAt comp rk σ ↔ ∀ x ∈ lkF comp σ, ∀ z, rk x ≤ rk z →
    z ∈ flagBase comp rk (insert x σ) → z ∈ flagBase comp rk σ := by
  constructor
  · intro h x hx z hxz hz
    refine ⟨lkF_insert hz.1, fun y hy hyz => ?_⟩
    by_contra hc
    obtain ⟨y', hy', h1, h2⟩ := h x hx z hz.1 y hy hc hyz hxz
    exact h1 (hz.2 y' hy' h2)
  · intro h x hx z hz y hy hc hyz hxz
    by_contra hcon
    push Not at hcon
    have hb : z ∈ flagBase comp rk (insert x σ) := ⟨hz, fun y' hy' h' => by
      by_contra hn; exact absurd h' (not_lt.2 (hcon y' hy' hn))⟩
    exact hc ((h x hx z hxz hb).2 y hy hyz)

/-- Let `x` be not later than `z`, `z` in the base of `σ + x`, and let some
label `b` of the base of `σ` be later than `z`. If the rule holds at the larger face `σ + b`, then `z` is in the base of `σ`.
Hand proof: `b` is compatible with `x` and `z` (earlier labels of the link of `σ`), so `z` is in the base of `σ + b + x`; the rule at
`σ + b` gives `z` in the base of `σ + b`. Each label `y` of the link of `σ` earlier than `z` is earlier than `b`, so compatible with
`b`, so in the link of `σ + b`, so compatible with `z`. -/
theorem base_of_later (hs : ∀ a b, comp a b → comp b a) {σ : Finset β} {x z b : β} (hx : x ∈ lkF comp σ)
    (hz : z ∈ flagBase comp rk (insert x σ)) (hxz : rk x ≤ rk z) (hb : b ∈ flagBase comp rk σ) (hzb : rk z < rk b)
    (hex : ExchangeAt comp rk (insert b σ)) : z ∈ flagBase comp rk σ := by
  have hzσ : z ∈ lkF comp σ := lkF_insert hz.1
  have hbx : comp b x := hb.2 x hx (lt_of_le_of_lt hxz hzb)
  have hbz : comp b z := hb.2 z hzσ hzb
  have hxb : x ≠ b := fun h => by rw [h] at hxz; exact absurd hzb (not_lt.2 hxz)
  have hzb' : z ≠ b := fun h => by rw [h] at hzb; exact lt_irrefl _ hzb
  -- `x` is in the link of `σ + b`
  have hx2 : x ∈ lkF comp (insert b σ) := by
    refine ⟨fun h => ?_, fun v hv => ?_⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hxb h
      · exact hx.1 h
    · rcases Finset.mem_insert.1 hv with h | h
      · rw [h]; exact hs _ _ hbx
      · exact hx.2 v h
  -- `z` is in the base of `σ + b + x`
  have hz2 : z ∈ flagBase comp rk (insert x (insert b σ)) := by
    refine ⟨⟨fun h => ?_, fun v hv => ?_⟩, fun y hy hyz => hz.2 y ?_ hyz⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hz.1.1 (Finset.mem_insert.2 (Or.inl h))
      · rcases Finset.mem_insert.1 h with h | h
        · exact hzb' h
        · exact hzσ.1 h
    · rcases Finset.mem_insert.1 hv with h | h
      · rw [h]; exact hz.1.2 x (Finset.mem_insert_self x σ)
      · rcases Finset.mem_insert.1 h with h | h
        · rw [h]; exact hs _ _ hbz
        · exact hzσ.2 v h
    · refine ⟨fun h => hy.1 ?_, fun v hv => hy.2 v ?_⟩
      · rcases Finset.mem_insert.1 h with h | h
        · exact Finset.mem_insert.2 (Or.inl h)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inr h)))
      · rcases Finset.mem_insert.1 hv with h | h
        · exact Finset.mem_insert.2 (Or.inl h)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inr h)))
  have hz3 := (exchangeAt_iff_base.1 hex) x hx2 z hxz hz2
  refine ⟨hzσ, fun y hy hyz => ?_⟩
  have hyb : comp b y := hb.2 y hy (lt_trans hyz hzb)
  have hyb' : y ≠ b := fun h => by rw [h] at hyz; exact absurd hzb (not_lt.2 hyz.le)
  have hy2 : y ∈ lkF comp (insert b σ) := by
    refine ⟨fun h => ?_, fun v hv => ?_⟩
    · rcases Finset.mem_insert.1 h with h | h
      · exact hyb' h
      · exact hy.1 h
    · rcases Finset.mem_insert.1 hv with h | h
      · rw [h]; exact hs _ _ hyb
      · exact hy.2 v h
  exact hz3.2 y hy2 hyz

/-- (H) in words: for `d ∣ d1`, `0 < d1`: `d1 ∣ lcm(2, d)` exactly when `d1 = d`, or `d` is odd and `d1 = 2d`. -/
theorem H_iff (d d1 : ℕ) (hdd : d ∣ d1) (h1 : 0 < d1) :
    d1 ∣ Nat.lcm 2 d ↔ d1 = d ∨ (¬ 2 ∣ d ∧ d1 = 2 * d) := by
  obtain ⟨k, rfl⟩ := hdd
  have hd : 0 < d := Nat.pos_of_mul_pos_right h1
  have hk : 0 < k := Nat.pos_of_mul_pos_left h1
  by_cases h2 : 2 ∣ d
  · have hl : Nat.lcm 2 d = d := Nat.lcm_eq_right h2
    rw [hl]
    constructor
    · intro h
      have : d * k ≤ d := Nat.le_of_dvd hd h
      have hk1 : k = 1 := by
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · omega
        · have := Nat.mul_le_mul_left d hk2; omega
      left; rw [hk1, mul_one]
    · rintro (h | ⟨h, _⟩)
      · rw [h]
      · exact absurd h2 h
  · have hcop : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
    have hl : Nat.lcm 2 d = 2 * d := Nat.Coprime.lcm_eq_mul hcop
    rw [hl]
    constructor
    · intro h
      have hk2 : k ∣ 2 := by
        rw [mul_comm 2 d] at h
        exact (Nat.mul_dvd_mul_iff_left hd).1 h
      have hk' : k ≤ 2 := Nat.le_of_dvd (by norm_num) hk2
      interval_cases k
      · left; rw [mul_one]
      · right; exact ⟨h2, by ring⟩
    · rintro (h | ⟨_, h⟩)
      · rw [h]; exact Dvd.intro_left 2 rfl
      · rw [h]

/-- The hypotheses of (A) can hold: labels `0 = x`, `1 = z`, `2 = w`, `3 = y`; `x` is compatible with `z` and `w`, nothing else. -/
theorem example_two : ¬ Exchange (fun a b : Fin 4 => (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)))
    (fun a : Fin 4 => if a = 0 then 0 else if a = 3 then 1 else if a = 1 then 2 else 3) := by
  refine not_exchange_of_two (σ := ∅) (x := 0) (y := 3) (z := 1) (w := 2) (by intro a ha; simp at ha) ?_ ?_ ?_ ?_
    ?_ (by decide) (by decide) (by decide)
  · exact ⟨by simp, fun b hb => by simp at hb⟩
  · refine ⟨by decide, fun b hb => ?_⟩
    simp at hb; subst hb; decide
  · intro v hv
    have := hv.2 0 (by simp)
    fin_cases v <;> simp_all
  · exact ⟨by simp, fun b hb => by simp at hb⟩
  · decide

theorem plant_phase : ¬ (Nat.gcd (2 * 8) 32 ∣ 2 * 32 / 8) ∧ (Nat.gcd (2 * 4) 12 ∣ 2 * 12 / 3) ∧
    ¬ (8 ∣ Nat.lcm 2 (32 / Nat.gcd 8 32)) ∧ (3 ∣ Nat.lcm 2 (12 / Nat.gcd 4 12)) := by
  decide

end SlantL85

end

section

namespace L85PURE

open Finset

variable {V : Type*} [DecidableEq V]

/-- `C'` comes from the cluster `C` that contains `f` by the exchange of one label outside `f`. -/
def FlipAt (CL : Set (Finset V)) (f C C' : Finset V) : Prop :=
  C ∈ CL ∧ C' ∈ CL ∧ f ⊆ C ∧ ∃ x ∈ C, x ∉ f ∧ ∃ y, y ∉ C ∧ C' = insert y (C.erase x)

/-- `CL` is the set of facets (clusters) of a closed pseudomanifold with flip-connected links. -/
structure Closed (CL : Set (Finset V)) (s : ℕ) : Prop where
  card : ∀ C ∈ CL, C.card = s
  flip : ∀ C ∈ CL, ∀ x ∈ C, ∃ y, y ∉ C ∧ insert y (C.erase x) ∈ CL
  thin : ∀ C ∈ CL, ∀ x ∈ C, ∀ y y', y ∉ C → y' ∉ C → insert y (C.erase x) ∈ CL → insert y' (C.erase x) ∈ CL → y = y'
  conn : ∀ f : Finset V, ∀ C ∈ CL, ∀ C' ∈ CL, f ⊆ C → f ⊆ C' → Relation.ReflTransGen (FlipAt CL f) C C'

/-- The labels of `C` outside `f` lie in the initial segment `{v | r v < m}`. -/
def Below (r : V → ℕ) (m : ℕ) (f C : Finset V) : Prop := ∀ v ∈ C, v ∉ f → r v < m

/-- Each initial segment of the order `r` that holds a cluster of the link of `f` gives a pure complex of full dimension in the link of `f`. -/
def PureAt (CL : Set (Finset V)) (r : V → ℕ) (f : Finset V) : Prop :=
  ∀ m, (∃ C ∈ CL, f ⊆ C ∧ Below r m f C) → ∀ g, f ⊆ g → (∃ C ∈ CL, g ⊆ C) → Below r m f g → ∃ C ∈ CL, g ⊆ C ∧ Below r m f C

/-- `r` separates the labels. -/
def Sep (CL : Set (Finset V)) (r : V → ℕ) : Prop := ∀ C ∈ CL, ∀ C' ∈ CL, ∀ x ∈ C, ∀ y ∈ C', r x = r y → x = y

/-- A cluster over `f` all of whose flips outside `f` go up. -/
def Source (CL : Set (Finset V)) (r : V → ℕ) (f C : Finset V) : Prop :=
  C ∈ CL ∧ f ⊆ C ∧ ∀ x ∈ C, x ∉ f → ∀ y, y ∉ C → insert y (C.erase x) ∈ CL → r x < r y

/-- A flip outside `f` that goes down. -/
def Down (CL : Set (Finset V)) (r : V → ℕ) (f C C' : Finset V) : Prop :=
  C ∈ CL ∧ f ⊆ C ∧ C' ∈ CL ∧ ∃ x ∈ C, x ∉ f ∧ ∃ y, y ∉ C ∧ r y < r x ∧ C' = insert y (C.erase x)

section TheoremA

variable {CL : Set (Finset V)} {s : ℕ} {r : V → ℕ} {f C C' : Finset V}

theorem Down.lt (h : Down CL r f C C') : ∑ v ∈ C', r v < ∑ v ∈ C, r v := by
  obtain ⟨-, -, -, x, hx, -, y, hy, hr, rfl⟩ := h
  have h1 : y ∉ C.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert h1, ← Finset.add_sum_erase C r hx]
  omega

theorem Down.sup (h : Down CL r f C C') : f ⊆ C' := by
  obtain ⟨-, hf, -, x, hx, hxf, y, hy, hr, rfl⟩ := h
  exact fun v hv => Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hv), hf hv⟩)

theorem Down.mem (h : Down CL r f C C') : C' ∈ CL := h.2.2.1

theorem Down.below {m : ℕ} (h : Down CL r f C C') (hC : Below r m f C) : Below r m f C' := by
  obtain ⟨-, hf, -, x, hx, hxf, y, hy, hr, rfl⟩ := h
  intro v hv hvf
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact hr.trans (hC x hx hxf)
  · exact hC v (Finset.mem_of_mem_erase hv) hvf

theorem below_star {m : ℕ} (h : Relation.ReflTransGen (Down CL r f) C C') (hC : Below r m f C) : Below r m f C' := by
  induction h with
  | refl => exact hC
  | tail _ h ih => exact h.below ih

theorem Down.mono {P : Finset V} (hP : f ⊆ P) (h : Down CL r P C C') : Down CL r f C C' := by
  obtain ⟨hC, hPC, hC', x, hx, hxP, y, hy, hr, e⟩ := h
  exact ⟨hC, hP.trans hPC, hC', x, hx, fun h => hxP (hP h), y, hy, hr, e⟩

theorem star_mono {P : Finset V} (hP : f ⊆ P) (h : Relation.ReflTransGen (Down CL r P) C C') : Relation.ReflTransGen (Down CL r f) C C' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (Down.mono hP h)

theorem mem_star (h : Relation.ReflTransGen (Down CL r f) C C') (hC : C ∈ CL) (hf : f ⊆ C) : C' ∈ CL ∧ f ⊆ C' := by
  induction h with
  | refl => exact ⟨hC, hf⟩
  | tail _ h _ => exact ⟨h.mem, h.sup⟩

/-- Each cluster over `f` goes down to a source. -/
theorem exists_source (hr : Sep CL r) : ∀ C ∈ CL, f ⊆ C → ∃ S, Source CL r f S ∧ Relation.ReflTransGen (Down CL r f) C S := by
  intro C
  induction' hn : ∑ v ∈ C, r v using Nat.strong_induction_on with n ih generalizing C
  intro hC hf
  by_cases hs : Source CL r f C
  · exact ⟨C, hs, .refl⟩
  · unfold Source at hs
    push Not at hs
    obtain ⟨x, hx, hxf, y, hy, hyC, hle⟩ := hs hC hf
    have hne : r y ≠ r x := fun h => hy (hr _ hyC _ hC y (Finset.mem_insert_self _ _) x hx h ▸ hx)
    have hd : Down CL r f C (insert y (C.erase x)) := ⟨hC, hf, hyC, x, hx, hxf, y, hy, lt_of_le_of_ne hle hne, rfl⟩
    obtain ⟨S, hS, hR⟩ := ih _ (hn ▸ hd.lt) _ rfl hyC hd.sup
    exact ⟨S, hS, .head hd hR⟩

theorem Source.no_down (h : Source CL r f C) : ¬ Down CL r f C C' := by
  rintro ⟨-, -, hC', x, hx, hxf, y, hy, hr, rfl⟩
  exact absurd (h.2.2 x hx hxf y hy hC') (by omega)

theorem Source.eq_of_star (h : Source CL r f C) (h' : Relation.ReflTransGen (Down CL r f) C C') : C = C' := by
  rcases Relation.ReflTransGen.cases_head h' with e | ⟨D, hD, -⟩
  · exact e
  · exact absurd hD h.no_down

/-- Rank 2, disjoint edges: the largest label can be flipped down. -/
theorem rank_two_aux (hM : Closed CL s) (hr : Sep CL r) {P : Finset V} (hP : P.card + 2 = s) (h2 : PureAt CL r P) (hC : Source CL r P C) (hC' : Source CL r P C')
    (hI : C ∩ C' ⊆ P) {d : V} (hd : d ∈ C') (hdP : d ∉ P) (hmax : ∀ v ∈ C ∪ C', v ∉ P → r v ≤ r d) : False := by
  have hb : Below r (r d) P C := by
    intro v hv hvP
    refine lt_of_le_of_ne (hmax v (Finset.mem_union_left _ hv) hvP) fun h => ?_
    have : v = d := hr _ hC.1 _ hC'.1 v hv d hd h
    subst this
    exact hdP (hI (Finset.mem_inter.2 ⟨hv, hd⟩))
  have hb' : Below r (r d) P (C'.erase d) := by
    intro v hv hvP
    obtain ⟨hvd, hv⟩ := Finset.mem_erase.1 hv
    exact lt_of_le_of_ne (hmax v (Finset.mem_union_right _ hv) hvP) fun h => hvd (hr _ hC'.1 _ hC'.1 v hv d hd h)
  have hsub : P ⊆ C'.erase d := fun v hv => Finset.mem_erase.2 ⟨fun h => hdP (h ▸ hv), hC'.2.1 hv⟩
  obtain ⟨D, hD, hsD, hbD⟩ := h2 (r d) ⟨C, hC.1, hC.2.1, hb⟩ (C'.erase d) hsub ⟨C', hC'.1, Finset.erase_subset _ _⟩ hb'
  have hc : (C'.erase d).card + 1 = D.card := by
    rw [Finset.card_erase_of_mem hd, hM.card _ hC'.1, hM.card _ hD]; omega
  obtain ⟨y, hy, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hsD, hc⟩
  have hyP : y ∉ P := fun h => hy (hsub h)
  have hlt := hbD y (Finset.mem_insert_self _ _) hyP
  have hyC : y ∉ C' := fun h => hy (Finset.mem_erase.2 ⟨fun e => by subst e; omega, h⟩)
  exact absurd (hC'.2.2 d hd hdP y hyC hD) (by omega)

/-- In rank 2, purity of the initial segments gives one source. -/
theorem rank_two_unique (hM : Closed CL s) (hr : Sep CL r) {P : Finset V} (hP : P.card + 2 = s) (h2 : PureAt CL r P) (hC : Source CL r P C) (hC' : Source CL r P C') : C = C' := by
  by_contra hne
  by_cases hI : C ∩ C' ⊆ P
  · have hn : ((C ∪ C') \ P).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro h
      have := Finset.card_le_card (Finset.subset_union_left.trans h : C ⊆ P)
      rw [hM.card _ hC.1] at this
      omega
    obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image _ r hn
    obtain ⟨hdU, hdP⟩ := Finset.mem_sdiff.1 hd
    have hm : ∀ v ∈ C ∪ C', v ∉ P → r v ≤ r d := fun v hv hvP => hmax v (Finset.mem_sdiff.2 ⟨hv, hvP⟩)
    rcases Finset.mem_union.1 hdU with h | h
    · exact rank_two_aux hM hr hP h2 hC' hC (by rwa [Finset.inter_comm]) h hdP (by rwa [Finset.union_comm])
    · exact rank_two_aux hM hr hP h2 hC hC' hI h hdP hm
  · obtain ⟨e, he, heP⟩ := Finset.not_subset.1 hI
    obtain ⟨heC, heC'⟩ := Finset.mem_inter.1 he
    have hc : (insert e P).card = P.card + 1 := Finset.card_insert_of_notMem heP
    obtain ⟨a, ha, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨Finset.insert_subset heC hC.2.1, by rw [hc, hM.card _ hC.1]; omega⟩
    obtain ⟨c, hc', rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨Finset.insert_subset heC' hC'.2.1, by rw [hc, hM.card _ hC'.1]; omega⟩
    have hac : a ≠ c := fun h => hne (by rw [h])
    have h1 := hC.2.2 a (Finset.mem_insert_self _ _) (fun h => ha (Finset.mem_insert_of_mem h)) c (by simp only [Finset.mem_insert, not_or] at hc' ⊢; exact ⟨hac.symm, hc'⟩)
      (by rw [Finset.erase_insert ha]; exact hC'.1)
    have h2 := hC'.2.2 c (Finset.mem_insert_self _ _) (fun h => hc' (Finset.mem_insert_of_mem h)) a (by simp only [Finset.mem_insert, not_or] at ha ⊢; exact ⟨hac, ha⟩)
      (by rw [Finset.erase_insert hc']; exact hC.1)
    omega

/-- Newman's lemma for the flips over `f`: below each cluster there is one source. -/
theorem below_unique (hM : Closed CL s) (hr : Sep CL r) (h2 : ∀ P : Finset V, f ⊆ P → P.card + 2 = s → PureAt CL r P) :
    ∀ C ∈ CL, f ⊆ C → ∀ S S', Source CL r f S → Source CL r f S' → Relation.ReflTransGen (Down CL r f) C S → Relation.ReflTransGen (Down CL r f) C S' → S = S' := by
  intro C
  induction' hn : ∑ v ∈ C, r v using Nat.strong_induction_on with n ih generalizing C
  intro hC hf S S' hS hS' hR hR'
  rcases Relation.ReflTransGen.cases_head hR with rfl | ⟨C1, h1, hR1⟩
  · exact hS.eq_of_star hR'
  rcases Relation.ReflTransGen.cases_head hR' with rfl | ⟨C2, h2', hR2⟩
  · exact (hS'.eq_of_star hR).symm
  have key1 := ih _ (hn ▸ h1.lt) C1 rfl h1.mem h1.sup
  have key2 := ih _ (hn ▸ h2'.lt) C2 rfl h2'.mem h2'.sup
  obtain ⟨-, -, hC1, x1, hx1, hx1f, y1, hy1, hr1, e1⟩ := id h1
  obtain ⟨-, -, hC2, x2, hx2, hx2f, y2, hy2, hr2, e2⟩ := id h2'
  by_cases hx : x1 = x2
  · subst hx
    have : y1 = y2 := hM.thin C hC x1 hx1 y1 y2 hy1 hy2 (e1 ▸ hC1) (e2 ▸ hC2)
    subst this
    have : C1 = C2 := e1.trans e2.symm
    subst this
    exact key1 S S' hS hS' hR1 hR2
  · set P := (C.erase x1).erase x2 with hPdef
    have hx2' : x2 ∈ C.erase x1 := Finset.mem_erase.2 ⟨fun h => hx h.symm, hx2⟩
    have hPc : P.card + 2 = s := by
      have h3 : P.card + 1 = _ := Finset.card_erase_add_one hx2'
      have h4 := Finset.card_erase_add_one hx1
      have h5 := hM.card C hC
      omega
    have hfP : f ⊆ P := fun v hv => Finset.mem_erase.2 ⟨fun h => hx2f (h ▸ hv), Finset.mem_erase.2 ⟨fun h => hx1f (h ▸ hv), hf hv⟩⟩
    have hP1 : P ⊆ C1 := by
      rw [e1]; exact fun v hv => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hv)
    have hP2 : P ⊆ C2 := by
      rw [e2]
      intro v hv
      obtain ⟨hv2, hv⟩ := Finset.mem_erase.1 hv
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hv2, Finset.mem_of_mem_erase hv⟩)
    obtain ⟨T1, hT1, hRT1⟩ := exists_source (f := P) hr C1 hC1 hP1
    obtain ⟨T2, hT2, hRT2⟩ := exists_source (f := P) hr C2 hC2 hP2
    have hT : T1 = T2 := rank_two_unique hM hr hPc (h2 P hfP hPc) hT1 hT2
    subst hT
    obtain ⟨S3, hS3, hR3⟩ := exists_source (f := f) hr T1 hT1.1 (hfP.trans hT1.2.1)
    have a1 := key1 S S3 hS hS3 hR1 ((star_mono hfP hRT1).trans hR3)
    have a2 := key2 S' S3 hS' hS3 hR2 ((star_mono hfP hRT2).trans hR3)
    exact a1.trans a2.symm

/-- One source over each face. -/
theorem unique_source (hM : Closed CL s) (hr : Sep CL r) (h2 : ∀ P : Finset V, f ⊆ P → P.card + 2 = s → PureAt CL r P) {S S' : Finset V} (hS : Source CL r f S) (hS' : Source CL r f S') : S = S' := by
  have key : ∀ C, Relation.ReflTransGen (FlipAt CL f) S C → Relation.ReflTransGen (Down CL r f) C S := by
    intro C h
    induction h with
    | refl => exact .refl
    | @tail A B hA hAB ih =>
      obtain ⟨hAC, hBC, hfA, x, hx, hxf, y, hy, e⟩ := hAB
      have hyB : y ∈ B := e ▸ Finset.mem_insert_self _ _
      have hfB : f ⊆ B := by
        rw [e]; exact fun v hv => Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hv), hfA hv⟩)
      rcases lt_trichotomy (r y) (r x) with hlt | heq | hgt
      · have hd : Down CL r f A B := ⟨hAC, hfA, hBC, x, hx, hxf, y, hy, hlt, e⟩
        obtain ⟨S1, hS1, hR1⟩ := exists_source (f := f) hr B hBC hfB
        have := below_unique hM hr h2 A hAC hfA S S1 hS hS1 ih (.head hd hR1)
        exact this ▸ hR1
      · exact absurd (hr _ hBC _ hAC y hyB x hx heq ▸ hx) hy
      · refine .head ⟨hBC, hfB, hAC, y, hyB, fun h => hy (hfA h), x, ?_, hgt, ?_⟩ ih
        · rw [e]
          simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun h => hy (h ▸ hx), fun h => absurd rfl h⟩
        · rw [e, Finset.erase_insert (fun h => hy (Finset.mem_of_mem_erase h)), Finset.insert_erase hx]
  exact (hS'.eq_of_star (key S' (hM.conn f S hS.1 S' hS'.1 hS.2.1 hS'.2.1))).symm

/-- In a closed pseudomanifold with flip-connected links, with a linear order on the labels: if in each link of rank 2 over `f` the initial
segments that hold a cluster are pure, then the initial segments that hold a cluster of the link of `f` are pure in the link of `f`. -/
theorem pure_of_rank_two (hM : Closed CL s) (hr : Sep CL r) : ∀ f : Finset V, (∀ P : Finset V, f ⊆ P → P.card + 2 = s → PureAt CL r P) → PureAt CL r f := by
  intro f
  induction' hn : s - f.card using Nat.strong_induction_on with n ih generalizing f
  intro h2 m ⟨C, hC, hfC, hCm⟩
  have up : ∀ x, x ∉ f → (∃ G ∈ CL, insert x f ⊆ G) → PureAt CL r (insert x f) := by
    intro x hx ⟨G, hG, hxG⟩
    have h3 := Finset.card_le_card hxG
    rw [Finset.card_insert_of_notMem hx, hM.card G hG] at h3
    refine ih (s - (insert x f).card) ?_ (insert x f) rfl fun P hP => h2 P ((Finset.subset_insert _ _).trans hP)
    rw [Finset.card_insert_of_notMem hx]; omega
  have weak : ∀ {x : V} {D : Finset V}, Below r m f D → Below r m (insert x f) D := fun h v hv hvf => h v hv fun h' => hvf (Finset.mem_insert_of_mem h')
  have strong : ∀ {x : V} {D : Finset V}, r x < m → Below r m (insert x f) D → Below r m f D := by
    intro x D hx h v hv hvf
    by_cases hvx : v = x
    · rwa [hvx]
    · exact h v hv fun h' => (Finset.mem_insert.1 h').elim hvx hvf
  obtain ⟨C0, hC0, hR0⟩ := exists_source (f := f) hr C hC hfC
  have hC0m : Below r m f C0 := below_star hR0 hCm
  have key : ∀ x, x ∉ f → (∃ G ∈ CL, insert x f ⊆ G) → r x < m → ∃ D ∈ CL, insert x f ⊆ D ∧ Below r m f D := by
    intro x
    induction' hk : r x using Nat.strong_induction_on with k ihx generalizing x
    subst hk
    intro hxf ⟨G, hG, hxG⟩ hxm
    by_cases hA : ∃ y, y ∉ f ∧ y ≠ x ∧ (∃ G ∈ CL, insert y (insert x f) ⊆ G) ∧ r y < r x
    · obtain ⟨y, hyf, hyx, ⟨G', hG', hyG'⟩, hlt⟩ := hA
      have hyfG : insert y f ⊆ G' := (Finset.insert_subset_insert _ (Finset.subset_insert _ _)).trans hyG'
      obtain ⟨D, hD, hyD, hDm⟩ := ihx (r y) hlt y rfl hyf ⟨G', hG', hyfG⟩ (hlt.trans hxm)
      have hb : Below r m (insert y f) (insert x (insert y f)) := by
        intro v hv hvf
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact hxm
        · exact absurd hv hvf
      obtain ⟨D', hD', hgD', hD'm⟩ := up y hyf ⟨G', hG', hyfG⟩ m ⟨D, hD, hyD, weak hDm⟩ (insert x (insert y f)) (Finset.subset_insert _ _) ⟨G', hG', by rwa [Finset.insert_comm]⟩ hb
      exact ⟨D', hD', (Finset.insert_subset_insert _ (Finset.subset_insert _ _)).trans hgD', strong (hlt.trans hxm) hD'm⟩
    · push Not at hA
      obtain ⟨S, hS, -⟩ := exists_source (f := insert x f) hr G hG hxG
      have hxS : x ∈ S := hS.2.1 (Finset.mem_insert_self _ _)
      have hfS : f ⊆ S := (Finset.subset_insert _ _).trans hS.2.1
      have far : ∀ z ∈ S, z ∉ f → z ≠ x → r x < r z := by
        intro z hz hzf hzx
        refine lt_of_le_of_ne (hA z hzf hzx ⟨S, hS.1, Finset.insert_subset hz hS.2.1⟩) fun h => hzx (hr _ hS.1 _ hS.1 z hz x hxS h.symm)
      obtain ⟨x', hx', hS'⟩ := hM.flip S hS.1 x hxS
      have hx'x : x' ≠ x := fun h => hx' (h ▸ hxS)
      have hx'e : x' ∉ S.erase x := fun h => hx' (Finset.mem_of_mem_erase h)
      rcases lt_trichotomy (r x) (r x') with hlt | heq | hgt
      · have : Source CL r f S := by
          refine ⟨hS.1, hfS, fun z hz hzf y hy hyC => ?_⟩
          by_cases hzx : z = x
          · subst hzx
            rwa [hM.thin S hS.1 z hz y x' hy hx' hyC hS']
          · exact hS.2.2 z hz (fun h => (Finset.mem_insert.1 h).elim hzx hzf) y hy hyC
        have e := unique_source hM hr h2 this hC0
        exact ⟨S, hS.1, hS.2.1, e ▸ hC0m⟩
      · exact absurd (hr _ hS' _ hS.1 x' (Finset.mem_insert_self _ _) x hxS heq.symm) hx'x
      · set S' := insert x' (S.erase x) with hS'def
        have hxS' : x ∉ S' := by
          simp only [hS'def, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun h => hx'x h.symm, fun h => absurd rfl h⟩
        have hfS' : f ⊆ S' := fun v hv => Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hv), hfS hv⟩)
        have hsrc : Source CL r f S' := by
          refine ⟨hS', hfS', fun z hz hzf y hy hyC => ?_⟩
          rcases Finset.mem_insert.1 hz with rfl | hz
          · have e1 : S'.erase z = S.erase x := by rw [hS'def, Finset.erase_insert hx'e]
            have : y = x := hM.thin S' hS' z (Finset.mem_insert_self _ _) y x hy hxS' hyC (by rw [e1, Finset.insert_erase hxS]; exact hS.1)
            rwa [this]
          · obtain ⟨hzx, hzS⟩ := Finset.mem_erase.1 hz
            by_contra hle
            have hzx' : z ≠ x' := fun h => hx' (h ▸ hzS)
            have hyz : r y < r z := lt_of_le_of_ne (not_lt.1 hle) fun h =>
              hy (hr _ hyC _ hS.1 y (Finset.mem_insert_self _ _) z hzS h ▸ Finset.mem_insert_of_mem hz)
            have hxz := far z hzS hzf hzx
            set P := (S.erase x).erase z with hPdef
            have hPc : P.card + 2 = s := by
              have h3 : P.card + 1 = _ := Finset.card_erase_add_one hz
              have h4 := Finset.card_erase_add_one hxS
              have h5 := hM.card S hS.1
              omega
            have hfP : f ⊆ P := fun v hv => Finset.mem_erase.2 ⟨fun h => hzf (h ▸ hv), Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hv), hfS hv⟩⟩
            have hyS' : S'.erase z = insert x' P := by
              rw [hS'def, Finset.erase_insert_of_ne hzx'.symm]
            have hxP : x ∉ P := fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
            have hzP : z ∉ P := fun h => (Finset.mem_erase.1 h).1 rfl
            have hPS : insert z (insert x P) = S := by
              rw [Finset.insert_comm, hPdef, Finset.insert_erase hz, Finset.insert_erase hxS]
            rw [hyS'] at hyC
            have b1 : Below r (r z) P (insert y (insert x' P)) := by
              intro v hv hvP
              rcases Finset.mem_insert.1 hv with rfl | hv
              · exact hyz
              · rcases Finset.mem_insert.1 hv with rfl | hv
                · exact hgt.trans hxz
                · exact absurd hv hvP
            have b2 : Below r (r z) P (insert x P) := by
              intro v hv hvP
              rcases Finset.mem_insert.1 hv with rfl | hv
              · exact hxz
              · exact absurd hv hvP
            obtain ⟨D, hD, hxD, hDb⟩ := h2 P hfP hPc (r z) ⟨_, hyC, (Finset.subset_insert _ _).trans (Finset.subset_insert _ _), b1⟩ (insert x P) (Finset.subset_insert _ _)
              ⟨S, hS.1, by rw [← hPS]; exact Finset.subset_insert _ _⟩ b2
            obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hxD, by rw [Finset.card_insert_of_notMem hxP, hM.card D hD]; omega⟩
            have hwP : w ∉ P := fun h => hw (Finset.mem_insert_of_mem h)
            have hwz := hDb w (Finset.mem_insert_self _ _) hwP
            have hwS : w ∉ S := by
              rw [← hPS]
              intro h
              rcases Finset.mem_insert.1 h with rfl | h
              · omega
              · exact hw h
            have e2 : S.erase z = insert x P := by rw [← hPS, Finset.erase_insert]; intro h; exact (Finset.mem_insert.1 h).elim hzx hzP
            have := hS.2.2 z hzS (fun h => (Finset.mem_insert.1 h).elim hzx hzf) w hwS (by rw [e2]; exact hD)
            omega
        have e := unique_source hM hr h2 hsrc hC0
        refine ⟨S, hS.1, hS.2.1, fun v hv hvf => ?_⟩
        by_cases hvx : v = x
        · rwa [hvx]
        · exact hC0m v (e ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvx, hv⟩)) hvf
  intro g hfg ⟨G, hG, hgG⟩ hgm
  by_cases hgf : g ⊆ f
  · exact ⟨C, hC, hgf.trans hfC, hCm⟩
  · obtain ⟨x, hxg, hxf⟩ := Finset.not_subset.1 hgf
    have hxg' : insert x f ⊆ g := Finset.insert_subset hxg hfg
    obtain ⟨D, hD, hxD, hDm⟩ := key x hxf ⟨G, hG, hxg'.trans hgG⟩ (hgm x hxg hxf)
    obtain ⟨D', hD', hgD', hD'm⟩ := up x hxf ⟨G, hG, hxg'.trans hgG⟩ m ⟨D, hD, hxD, weak hDm⟩ g hxg' ⟨G, hG, hgG⟩ (weak hgm)
    exact ⟨D', hD', hgD', strong (hgm x hxg hxf) hD'm⟩

end TheoremA

end L85PURE

end

section
set_option linter.unusedSectionVars false

namespace SlantLocal

open Finset SlantClass SlantL85

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {s : ℕ} {comp : V → V → Prop} {rk : V → ℕ}

/-- The setting: the clusters of a closed pseudomanifold with flip-connected links; the compatibility is "distinct and in one
cluster"; each clique lies in a cluster (flag). -/
structure FlagClosed (CL : Set (Finset V)) (s : ℕ) (comp : V → V → Prop) : Prop where
  closed : L85PURE.Closed CL s
  comp_iff : ∀ a b, comp a b ↔ a ≠ b ∧ ∃ C ∈ CL, a ∈ C ∧ b ∈ C
  flag : ∀ σ : Finset V, Clique comp σ → ∃ C ∈ CL, σ ⊆ C

theorem FlagClosed.symm (h : FlagClosed CL s comp) {a b : V} (hab : comp a b) : comp b a := by
  obtain ⟨hne, C, hC, ha, hb⟩ := (h.comp_iff a b).1 hab
  exact (h.comp_iff b a).2 ⟨fun e => hne e.symm, C, hC, hb, ha⟩

theorem FlagClosed.clique_of_sub (h : FlagClosed CL s comp) {σ C : Finset V} (hC : C ∈ CL) (hσ : σ ⊆ C) :
    Clique comp σ :=
  fun x hx y hy hxy => (h.comp_iff x y).2 ⟨hxy, C, hC, hσ hx, hσ hy⟩

theorem FlagClosed.face_of_lkF (h : FlagClosed CL s comp) {σ : Finset V} (hσ : Clique comp σ) {x : V}
    (hx : x ∈ lkF comp σ) : ∃ C ∈ CL, insert x σ ⊆ C :=
  h.flag _ (clique_insert (fun _ _ hab => h.symm hab) hσ hx)

theorem FlagClosed.card_le (h : FlagClosed CL s comp) {σ : Finset V} (hσ : Clique comp σ) : σ.card ≤ s := by
  obtain ⟨C, hC, hσC⟩ := h.flag σ hσ
  exact (Finset.card_le_card hσC).trans (h.closed.card C hC).le

theorem sep_of_inj (hinj : ∀ a b, rk a = rk b → a = b) : L85PURE.Sep CL rk :=
  fun _ _ _ _ x _ y _ h => hinj x y h

/-- Each label of the source `S` over the face `σ` outside `σ` is in the base of `σ`
(induction on the number `k` of labels of `S` outside `σ` later than it). -/
theorem source_base (h : FlagClosed CL s comp) (hinj : ∀ a b, rk a = rk b → a = b)
    (h2 : ∀ P : Finset V, P.card + 2 = s → L85PURE.PureAt CL rk P) :
    ∀ (k : ℕ) (σ S : Finset V) (c : V), L85PURE.Source CL rk σ S → c ∈ S → c ∉ σ →
      (S.filter fun c' => c' ∉ σ ∧ rk c < rk c').card = k → c ∈ flagBase comp rk σ := by
  intro k
  induction' k using Nat.strong_induction_on with k ih
  intro σ S c hS hcS hcσ hk
  have hr := sep_of_inj (CL := CL) hinj
  have hσS : σ ⊆ S := hS.2.1
  have hSCL : S ∈ CL := hS.1
  have hσc : Clique comp σ := h.clique_of_sub hSCL hσS
  have hcl : c ∈ lkF comp σ :=
    ⟨hcσ, fun y hy => (h.comp_iff c y).2 ⟨fun e => hcσ (by rw [e]; exact hy), S, hSCL, hcS, hσS hy⟩⟩
  refine ⟨hcl, fun y hy hyc => ?_⟩
  by_cases hlat : ∃ c' ∈ S, c' ∉ σ ∧ rk c < rk c'
  · obtain ⟨c', hc'S, hc'σ, hcc'⟩ := hlat
    have hc'B : c' ∈ flagBase comp rk σ := by
      refine ih _ ?_ σ S c' hS hc'S hc'σ rfl
      rw [← hk]
      apply Finset.card_lt_card
      refine ⟨fun v hv => ?_, fun hsub => ?_⟩
      · obtain ⟨hvS, hvσ, hv⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨hvS, hvσ, hcc'.trans hv⟩
      · have h3 := hsub (Finset.mem_filter.2 ⟨hc'S, hc'σ, hcc'⟩)
        exact lt_irrefl _ (Finset.mem_filter.1 h3).2.2
    have hS' : L85PURE.Source CL rk (insert c' σ) S :=
      ⟨hSCL, Finset.insert_subset hc'S hσS,
        fun x hx hxn y hy hyC => hS.2.2 x hx (fun h' => hxn (Finset.mem_insert_of_mem h')) y hy hyC⟩
    have hcσ' : c ∉ insert c' σ := fun h' => by
      rcases Finset.mem_insert.1 h' with h' | h'
      · rw [h'] at hcc'; exact lt_irrefl _ hcc'
      · exact hcσ h'
    have hcB' : c ∈ flagBase comp rk (insert c' σ) := by
      refine ih _ ?_ (insert c' σ) S c hS' hcS hcσ' rfl
      rw [← hk]
      apply Finset.card_lt_card
      refine ⟨fun v hv => ?_, fun hsub => ?_⟩
      · obtain ⟨hvS, hvσ, hv⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨hvS, fun h' => hvσ (Finset.mem_insert_of_mem h'), hv⟩
      · have h3 := hsub (Finset.mem_filter.2 ⟨hc'S, hc'σ, hcc'⟩)
        exact (Finset.mem_filter.1 h3).2.1 (Finset.mem_insert_self c' σ)
    have hyc' : comp c' y := hc'B.2 y hy (hyc.trans hcc')
    have hy' : y ∈ lkF comp (insert c' σ) := by
      refine ⟨fun h' => ?_, fun v hv => ?_⟩
      · rcases Finset.mem_insert.1 h' with h' | h'
        · rw [h'] at hyc; exact lt_asymm hyc hcc'
        · exact hy.1 h'
      · rcases Finset.mem_insert.1 hv with h' | h'
        · rw [h']; exact h.symm hyc'
        · exact hy.2 v h'
    exact hcB'.2 y hy' hyc
  · push Not at hlat
    have hP := L85PURE.pure_of_rank_two h.closed hr σ (fun P _ hP => h2 P hP)
    have hyb : L85PURE.Below rk (rk c + 1) σ (insert y σ) := by
      intro v hv hvσ
      rcases Finset.mem_insert.1 hv with h' | h'
      · rw [h']; exact Nat.lt_succ_of_lt hyc
      · exact absurd h' hvσ
    obtain ⟨C, hC, hyC, hCb⟩ := hP (rk c + 1)
      ⟨S, hSCL, hσS, fun v hv hvσ => Nat.lt_succ_of_le (hlat v hv hvσ)⟩
      (insert y σ) (Finset.subset_insert _ _) (h.face_of_lkF hσc hy) hyb
    by_cases hcC : c ∈ C
    · exact (h.comp_iff c y).2 ⟨fun e => by rw [e] at hyc; exact lt_irrefl _ hyc, C, hC, hcC,
        hyC (Finset.mem_insert_self y σ)⟩
    · exfalso
      have hCb' : L85PURE.Below rk (rk c) σ C := fun v hv hvσ =>
        lt_of_le_of_ne (Nat.le_of_lt_succ (hCb v hv hvσ)) (fun e => hcC (by rw [← hinj v c e]; exact hv))
      obtain ⟨S0, hS0, hstar⟩ := L85PURE.exists_source (f := σ) hr C hC ((Finset.subset_insert y σ).trans hyC)
      have hS0b := L85PURE.below_star hstar hCb'
      have he := L85PURE.unique_source h.closed hr (fun P _ hP => h2 P hP) hS0 hS
      rw [he] at hS0b
      exact lt_irrefl _ (hS0b c hcS hcσ)

theorem exchangeAt_all (h : FlagClosed CL s comp) (hinj : ∀ a b, rk a = rk b → a = b)
    (h2 : ∀ P : Finset V, P.card + 2 = s → L85PURE.PureAt CL rk P) :
    ∀ (n : ℕ) (σ : Finset V), Clique comp σ → s - σ.card = n → ExchangeAt comp rk σ := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro σ hσ hn
  have hr := sep_of_inj (CL := CL) hinj
  rw [exchangeAt_iff_base]
  intro x hx z hxz hz
  have hzσ : z ∈ lkF comp σ := lkF_insert hz.1
  obtain ⟨C1, hC1, hσC1⟩ := h.flag σ hσ
  obtain ⟨S, hS, -⟩ := L85PURE.exists_source (f := σ) hr C1 hC1 hσC1
  by_cases hlat : ∃ c ∈ S, c ∉ σ ∧ rk z < rk c
  · obtain ⟨c, hcS, hcσ, hzc⟩ := hlat
    have hcB : c ∈ flagBase comp rk σ := source_base h hinj h2 _ σ S c hS hcS hcσ rfl
    have hcl : Clique comp (insert c σ) := clique_insert (fun _ _ hab => h.symm hab) hσ hcB.1
    have hcard := h.card_le hcl
    rw [Finset.card_insert_of_notMem hcσ] at hcard
    refine base_of_later (fun _ _ hab => h.symm hab) hx hz hxz hcB hzc (ih _ ?_ _ hcl rfl)
    rw [Finset.card_insert_of_notMem hcσ]; omega
  · push Not at hlat
    by_cases hzS : z ∈ S
    · exact source_base h hinj h2 _ σ S z hS hzS hzσ.1 rfl
    · exfalso
      have hxz' : rk x < rk z := lt_of_le_of_ne hxz
        (fun e => hz.1.1 (by rw [← hinj x z e]; exact Finset.mem_insert_self x σ))
      have hSb : L85PURE.Below rk (rk z) σ S := fun v hv hvσ =>
        lt_of_le_of_ne (hlat v hv hvσ) (fun e => hzS (by rw [← hinj v z e]; exact hv))
      have hP := L85PURE.pure_of_rank_two h.closed hr σ (fun P _ hP => h2 P hP)
      have hxb : L85PURE.Below rk (rk z) σ (insert x σ) := by
        intro v hv hvσ
        rcases Finset.mem_insert.1 hv with h' | h'
        · rw [h']; exact hxz'
        · exact absurd h' hvσ
      obtain ⟨F, hF, hxF, hFb⟩ := hP (rk z) ⟨S, hS.1, hS.2.1, hSb⟩ (insert x σ) (Finset.subset_insert _ _)
        (h.face_of_lkF hσ hx) hxb
      have hzF : z ∉ F := fun hzF' => lt_irrefl _ (hFb z hzF' hzσ.1)
      by_cases hall : ∀ w ∈ F, comp z w
      · have hcl : Clique comp (insert z F) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h3 | h3
          · exact absurd (h1.trans h3.symm) hab
          · rw [h1]; exact hall b h3
          · rw [h3]; exact h.symm (hall a h1)
          · exact (h.comp_iff a b).2 ⟨hab, F, hF, h1, h3⟩
        have h4 := h.card_le hcl
        rw [Finset.card_insert_of_notMem hzF, h.closed.card F hF] at h4
        omega
      · push Not at hall
        obtain ⟨w, hwF, hzw⟩ := hall
        have hwσ : w ∉ σ := fun hw => hzw (hzσ.2 w hw)
        have hwx : w ≠ x := fun e => hzw (by rw [e]; exact hz.1.2 x (Finset.mem_insert_self x σ))
        have hwn : w ∉ insert x σ := fun h' => by
          rcases Finset.mem_insert.1 h' with h' | h'
          · exact hwx h'
          · exact hwσ h'
        have hwl : w ∈ lkF comp (insert x σ) :=
          ⟨hwn, fun v hv => (h.comp_iff w v).2 ⟨fun e => hwn (by rw [e]; exact hv), F, hF, hwF, hxF hv⟩⟩
        exact hzw (hz.2 w hwl (hFb w hwF hwσ))

/-- On a flag closed pseudomanifold with flip-connected links, a one-to-one order that grows every polygon link
(link of a face with `s - 2` labels) as a path has the exchange rule. -/
theorem local_exchange (h : FlagClosed CL s comp) (hinj : ∀ a b, rk a = rk b → a = b)
    (h2 : ∀ P : Finset V, P.card + 2 = s → L85PURE.PureAt CL rk P) : Exchange comp rk :=
  exchange_iff_at.2 fun σ hσ => exchangeAt_all h hinj h2 _ σ hσ rfl

end SlantLocal

end

section
set_option linter.unusedSectionVars false

namespace SlantLocal

open Finset SlantClass SlantL85

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {s : ℕ} {comp : V → V → Prop} {rk : V → ℕ}

theorem mem_lkF_of (h : FlagClosed CL s comp) {D Q : Finset V} {n : V} (hD : D ∈ CL) (hQ : Q ⊆ D) (hn : n ∈ D)
    (hnQ : n ∉ Q) : n ∈ lkF comp Q :=
  ⟨hnQ, fun y hy => (h.comp_iff n y).2 ⟨fun e => hnQ (by rw [e]; exact hy), D, hD, hn, hQ hy⟩⟩

/-- The labels compatible with all of `E.erase w` are `w` and its flip `w'`. -/
theorem lkF_erase_sub (h : FlagClosed CL s comp) {E : Finset V} (hE : E ∈ CL) {w w' : V} (hw : w ∈ E) (hw' : w' ∉ E)
    (hE' : insert w' (E.erase w) ∈ CL) {y : V} (hy : y ∈ lkF comp (E.erase w)) : y = w ∨ y = w' := by
  by_cases hyE : y ∈ E
  · left
    by_contra hne
    exact hy.1 (Finset.mem_erase.2 ⟨hne, hyE⟩)
  · right
    have hcl : Clique comp (insert y (E.erase w)) :=
      clique_insert (fun _ _ hab => h.symm hab) (h.clique_of_sub hE (Finset.erase_subset w E)) hy
    obtain ⟨F, hF, hsub⟩ := h.flag _ hcl
    have hs := h.closed.card E hE
    have hpos : 0 < E.card := Finset.card_pos.2 ⟨w, hw⟩
    have hcard : (insert y (E.erase w)).card = s := by
      rw [Finset.card_insert_of_notMem hy.1, Finset.card_erase_of_mem hw]
      omega
    have heq : insert y (E.erase w) = F :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hcard, h.closed.card F hF]))
    exact h.closed.thin E hE w hw y w' hyE hw' (by rw [heq]; exact hF) hE'

/-- A face with `s - 1` labels is `E.erase w` for a cluster `E`. -/
theorem exists_extra (h : FlagClosed CL s comp) {Q : Finset V} (hQ : Clique comp Q) (hc : Q.card + 1 = s) :
    ∃ E ∈ CL, ∃ w ∈ E, E.erase w = Q := by
  obtain ⟨E, hE, hQE⟩ := h.flag Q hQ
  have hs := h.closed.card E hE
  have hne : Q ≠ E := fun e => by rw [e] at hc; omega
  obtain ⟨w, hwE, hwQ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hQE, hne⟩)
  refine ⟨E, hE, w, hwE, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    exact Finset.mem_erase.2 ⟨fun e => hwQ (by rw [← e]; exact hu), hQE hu⟩
  · rw [Finset.card_erase_of_mem hwE]
    omega

/-- The exchange rule gives the polygon condition at each face with `s - 2` labels. -/
theorem pure_of_exchange (h : FlagClosed CL s comp) (hinj : ∀ a b, rk a = rk b → a = b) (hex : Exchange comp rk)
    (P : Finset V) (hP : P.card + 2 = s) : L85PURE.PureAt CL rk P := by
  intro m ⟨C, hC, hPC, hCb⟩ g hPg ⟨C', hC', hgC'⟩ hgb
  have hsC' := h.closed.card C' hC'
  by_cases hgs : g.card = s
  · have hgeq : g = C' := Finset.eq_of_subset_of_card_le hgC' (le_of_eq (by rw [hgs, hsC']))
    refine ⟨C', hC', hgC', ?_⟩
    rw [← hgeq]
    exact hgb
  by_cases hgP : g ⊆ P
  · exact ⟨C, hC, hgP.trans hPC, hCb⟩
  obtain ⟨v, hvg, hvP⟩ := Finset.not_subset.1 hgP
  have hgle := Finset.card_le_card hgC'
  have hgsub : g ⊆ insert v P := by
    intro u hu
    by_contra hu'
    have hsub : insert u (insert v P) ⊆ g := Finset.insert_subset hu (Finset.insert_subset hvg hPg)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hvP] at h1
    omega
  have hPc : Clique comp P := h.clique_of_sub hC hPC
  have hvl : v ∈ lkF comp P := mem_lkF_of h hC' (hPg.trans hgC') (hgC' hvg) hvP
  have hvc : Clique comp (insert v P) := clique_insert (fun _ _ hab => h.symm hab) hPc hvl
  have hvcard : (insert v P).card + 1 = s := by rw [Finset.card_insert_of_notMem hvP]; omega
  have hvm : rk v < m := hgb v hvg hvP
  obtain ⟨E, hE, w, hwE, hEw⟩ := exists_extra h hvc hvcard
  obtain ⟨w', hw'E, hE'⟩ := h.closed.flip E hE w hwE
  by_contra hno
  have hgE : g ⊆ E := by rw [← hEw] at hgsub; exact hgsub.trans (Finset.erase_subset w E)
  have hgE' : g ⊆ insert w' (E.erase w) := by
    rw [← hEw] at hgsub; exact hgsub.trans (Finset.subset_insert _ _)
  have hwm : m ≤ rk w := by
    by_contra hlt
    push Not at hlt
    refine hno ⟨E, hE, hgE, fun u hu huP => ?_⟩
    by_cases huw : u = w
    · rw [huw]; exact hlt
    · have hu2 : u ∈ insert v P := by rw [← hEw]; exact Finset.mem_erase.2 ⟨huw, hu⟩
      rcases Finset.mem_insert.1 hu2 with e | e
      · rw [e]; exact hvm
      · exact absurd e huP
  have hw'm : m ≤ rk w' := by
    by_contra hlt
    push Not at hlt
    refine hno ⟨_, hE', hgE', fun u hu huP => ?_⟩
    rcases Finset.mem_insert.1 hu with e | hu1
    · rw [e]; exact hlt
    · have hu2 : u ∈ insert v P := by rw [← hEw]; exact hu1
      rcases Finset.mem_insert.1 hu2 with e | e
      · rw [e]; exact hvm
      · exact absurd e huP
  -- the two labels of `C` outside `P`
  have hsC := h.closed.card C hC
  have hneC : P ≠ C := fun e => by rw [e] at hP; omega
  obtain ⟨a, haC, haP⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hPC, hneC⟩)
  have haPC : insert a P ⊆ C := Finset.insert_subset haC hPC
  have hneC2 : insert a P ≠ C := fun e => by
    have h1 := congrArg Finset.card e
    rw [Finset.card_insert_of_notMem haP] at h1
    omega
  obtain ⟨b, hbC, hbaP⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨haPC, hneC2⟩)
  have hbP : b ∉ P := fun e => hbaP (Finset.mem_insert_of_mem e)
  have hab : a ≠ b := fun e => hbaP (by rw [← e]; exact Finset.mem_insert_self a P)
  have ham : rk a < m := hCb a haC haP
  have hbm : rk b < m := hCb b hbC hbP
  -- `v` is not in `C`
  have hvC : v ∉ C := fun hvC => hno ⟨C, hC, hgsub.trans (Finset.insert_subset hvC hPC), hCb⟩
  have hav : a ≠ v := fun e => hvC (by rw [← e]; exact haC)
  have hbv : b ≠ v := fun e => hvC (by rw [← e]; exact hbC)
  have hal : a ∈ lkF comp P := mem_lkF_of h hC hPC haC haP
  have hbl : b ∈ lkF comp P := mem_lkF_of h hC hPC hbC hbP
  have hww' : w ≠ w' := fun e => hw'E (by rw [← e]; exact hwE)
  have key : ∀ n n', ((n = w ∧ n' = w') ∨ (n = w' ∧ n' = w)) → rk n < rk n' → False := by
    intro n n' hnn hlt
    have hlk : ∀ y ∈ lkF comp (insert v P), y = n ∨ y = n' := by
      intro y hy
      rw [← hEw] at hy
      rcases lkF_erase_sub h hE hwE hw'E hE' hy with e | e <;> rcases hnn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [e, h1]
      · right; rw [e, h2]
      · right; rw [e, h2]
      · left; rw [e, h1]
    have hnl : n ∈ lkF comp (insert v P) := by
      rcases hnn with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1, ← hEw]
        exact mem_lkF_of h hE (Finset.erase_subset w E) hwE (Finset.notMem_erase w E)
      · rw [h1, ← hEw]
        exact mem_lkF_of h hE' (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
          (fun e => hw'E (Finset.mem_of_mem_erase e))
    have hnB : n ∈ flagBase comp rk (insert v P) := ⟨hnl, fun y hy hyn => by
      rcases hlk y hy with e | e
      · rw [e] at hyn; exact absurd hyn (lt_irrefl _)
      · rw [e] at hyn; exact absurd (hyn.trans hlt) (lt_irrefl _)⟩
    have hnm : m ≤ rk n := by
      rcases hnn with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact hwm
      · rw [h1]; exact hw'm
    have hnBP : n ∈ flagBase comp rk P :=
      (exchangeAt_iff_base.1 (exchange_iff_at.1 hex P hPc)) v hvl n (le_of_lt (lt_of_lt_of_le hvm hnm)) hnB
    have hnlP : n ∈ lkF comp P := hnBP.1
    -- the labels compatible with all of `P + n`: at most two
    have hnc : Clique comp (insert n P) := clique_insert (fun _ _ hab => h.symm hab) hPc hnlP
    have hncard : (insert n P).card + 1 = s := by rw [Finset.card_insert_of_notMem hnlP.1]; omega
    obtain ⟨En, hEn, wn, hwnE, hEnw⟩ := exists_extra h hnc hncard
    obtain ⟨wn', hwn'E, hEn'⟩ := h.closed.flip En hEn wn hwnE
    have two : ∀ y ∈ lkF comp P, rk y < rk n → y = wn ∨ y = wn' := by
      intro y hy hyn
      have hyn' : y ≠ n := fun e => by rw [e] at hyn; exact lt_irrefl _ hyn
      have hyl : y ∈ lkF comp (insert n P) := by
        refine ⟨fun e => ?_, fun z hz => ?_⟩
        · rcases Finset.mem_insert.1 e with e | e
          · exact hyn' e
          · exact hy.1 e
        · rcases Finset.mem_insert.1 hz with e | e
          · rw [e]; exact h.symm (hnBP.2 y hy hyn)
          · exact hy.2 z e
      rw [← hEnw] at hyl
      exact lkF_erase_sub h hEn hwnE hwn'E hEn' hyl
    have ha2 := two a hal (lt_of_lt_of_le ham hnm)
    have hb2 := two b hbl (lt_of_lt_of_le hbm hnm)
    have hv2 := two v hvl (lt_of_lt_of_le hvm hnm)
    rcases ha2 with e1 | e1 <;> rcases hb2 with e2 | e2 <;> rcases hv2 with e3 | e3
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)
    · exact hav (e1.trans e3.symm)
    · exact hbv (e2.trans e3.symm)
    · exact hbv (e2.trans e3.symm)
    · exact hav (e1.trans e3.symm)
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)
  rcases lt_or_gt_of_ne (fun e => hww' (hinj w w' e)) with hl | hl
  · exact key w w' (Or.inl ⟨rfl, rfl⟩) hl
  · exact key w' w (Or.inr ⟨rfl, rfl⟩) hl

theorem exchange_iff_polygon (h : FlagClosed CL s comp) (hinj : ∀ a b, rk a = rk b → a = b) :
    Exchange comp rk ↔ ∀ P : Finset V, P.card + 2 = s → L85PURE.PureAt CL rk P :=
  ⟨fun hex P hP => pure_of_exchange h hinj hex P hP, fun h2 => local_exchange h hinj h2⟩

end SlantLocal

end

section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace LocalEx

open SlantClass SlantL85 Finset

variable {β : Type*} [DecidableEq β] {comp : β → β → Prop} {rk : β → ℕ}

/-- `a` and `b` are joined by a path of labels of `S`; consecutive labels are different and compatible. -/
def Joined (comp : β → β → Prop) (S : Set β) : β → β → Prop :=
  Relation.ReflTransGen fun u v => u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ comp u v

/-- The compatibility graph on `S` is connected (or empty). -/
def Conn (comp : β → β → Prop) (S : Set β) : Prop := ∀ a ∈ S, ∀ b ∈ S, Joined comp S a b

/-- The neighbours of `v` in `S`. -/
def nb (comp : β → β → Prop) (S : Set β) (v : β) : Set β := {u | u ∈ S ∧ u ≠ v ∧ comp u v}

/-- The labels of `S` before the cut `m`. -/
def early (rk : β → ℕ) (S : Set β) (m : ℕ) : Set β := {u | u ∈ S ∧ rk u < m}

/-- for each cut, if two labels of `S` before the cut are compatible, then the
labels of `S` before the cut are connected. -/
def EarlyConn (comp : β → β → Prop) (rk : β → ℕ) (S : Set β) : Prop :=
  ∀ m, ∀ a ∈ early rk S m, ∀ b ∈ early rk S m, a ≠ b → comp a b → Conn comp (early rk S m)

/-- The exchange rule on a set `S` of labels. -/
def RuleOn (comp : β → β → Prop) (rk : β → ℕ) (S : Set β) : Prop :=
  ∀ x ∈ S, ∀ z ∈ nb comp S x, ∀ y ∈ S, ¬ comp z y → rk y < rk z → rk x ≤ rk z →
    ∃ y' ∈ nb comp S x, ¬ comp z y' ∧ rk y' < rk z

theorem lkF_insert_eq (σ : Finset β) (v : β) : lkF comp (insert v σ) = nb comp (lkF comp σ) v := by
  ext u
  simp only [lkF, nb, Set.mem_ofPred_eq, Finset.mem_insert, not_or, forall_eq_or_imp]
  tauto

theorem exchangeAt_iff_ruleOn (σ : Finset β) : ExchangeAt comp rk σ ↔ RuleOn comp rk (lkF comp σ) := by
  simp only [ExchangeAt, RuleOn, lkF_insert_eq]

theorem Joined.mono {S T : Set β} (h : S ⊆ T) {a b : β} (hab : Joined comp S a b) : Joined comp T a b :=
  Relation.ReflTransGen.mono (r := fun u v => u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ comp u v)
    (p := fun u v => u ∈ T ∧ v ∈ T ∧ u ≠ v ∧ comp u v) (fun _ _ g => ⟨h g.1, h g.2.1, g.2.2⟩) _ _ hab

theorem Joined.symm (hs : ∀ a b, comp a b → comp b a) {S : Set β} {a b : β} (hab : Joined comp S a b) :
    Joined comp S b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head ⟨h.2.1, h.1, h.2.2.1.symm, hs _ _ h.2.2.2⟩ ih

theorem Joined.trans' {S : Set β} {a b c : β} (h1 : Joined comp S a b) (h2 : Joined comp S b c) : Joined comp S a c :=
  Relation.ReflTransGen.trans h1 h2

theorem early_mono {S : Set β} {m n : ℕ} (h : m ≤ n) : early rk S m ⊆ early rk S n :=
  fun _ hu => ⟨hu.1, lt_of_lt_of_le hu.2 h⟩

theorem early_nb_sub {S : Set β} {v : β} {m : ℕ} : early rk (nb comp S v) m ⊆ early rk S m :=
  fun _ hu => ⟨hu.1.1, hu.2⟩

/-- A path in `S` stays before some cut. -/
theorem Joined.exists_cut {S : Set β} {a b : β} (h : Joined comp S a b) : ∃ m, Joined comp (early rk S m) a b := by
  induction h with
  | refl => exact ⟨0, Relation.ReflTransGen.refl⟩
  | @tail u v _ h ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max m (max (rk u) (rk v) + 1), ?_⟩
    refine Relation.ReflTransGen.tail (Joined.mono (early_mono (le_max_left _ _)) hm) ?_
    exact ⟨⟨h.1, by omega⟩, ⟨h.2.1, by omega⟩, h.2.2⟩

/-- If (C) holds on `S` and `S` has two compatible labels, there is a label `n` of `S`
with an earlier neighbour such that no two labels before `n` are compatible and each label before `n` is compatible with `n`. -/
theorem first_edge (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {S : Set β}
    (hC : EarlyConn comp rk S) {a b : β} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hcab : comp a b) :
    ∃ n ∈ S, (∃ u ∈ S, rk u < rk n ∧ comp u n) ∧
      (∀ u ∈ S, ∀ v ∈ S, rk u < rk n → rk v < rk n → u ≠ v → ¬ comp u v) ∧
      (∀ v ∈ S, rk v < rk n → comp v n) := by
  classical
  let P : ℕ → Prop := fun k => ∃ n ∈ S, rk n = k ∧ ∃ u ∈ S, rk u < rk n ∧ comp u n
  have hP : ∃ k, P k := by
    rcases lt_trichotomy (rk a) (rk b) with h | h | h
    · exact ⟨rk b, b, hb, rfl, a, ha, h, hcab⟩
    · exact absurd (hinj _ _ h) hab
    · exact ⟨rk a, a, ha, rfl, b, hb, h, hs _ _ hcab⟩
  obtain ⟨n, hn, hnk, u, hu, hun, hcun⟩ := Nat.find_spec hP
  have hmin : ∀ n' ∈ S, rk n' < rk n → ∀ u' ∈ S, rk u' < rk n' → ¬ comp u' n' := by
    intro n' hn' hlt u' hu' hlt' hc
    exact Nat.find_min hP (m := rk n') (by rw [← hnk]; exact hlt) ⟨n', hn', rfl, u', hu', hlt', hc⟩
  have hdisc : ∀ u ∈ S, ∀ v ∈ S, rk u < rk n → rk v < rk n → u ≠ v → ¬ comp u v := by
    intro u hu v hv h1 h2 huv hc
    rcases lt_trichotomy (rk u) (rk v) with h | h | h
    · exact hmin v hv h2 u hu h hc
    · exact huv (hinj _ _ h)
    · exact hmin u hu h1 v hv h (hs _ _ hc)
  refine ⟨n, hn, ⟨u, hu, hun, hcun⟩, hdisc, fun v hv hvn => ?_⟩
  have hne : u ≠ n := fun h => by rw [h] at hun; exact lt_irrefl _ hun
  have hcon := hC (rk n + 1) u ⟨hu, by omega⟩ n ⟨hn, by omega⟩ hne hcun v ⟨hv, by omega⟩ n ⟨hn, by omega⟩
  rcases Relation.ReflTransGen.cases_head hcon with h | ⟨w, ⟨_, hw, hvw, hcvw⟩, _⟩
  · rw [h] at hvn; exact absurd hvn (lt_irrefl _)
  · by_cases hwn : w = n
    · rw [← hwn]; exact hcvw
    · have hlt : rk w < rk n := by
        have h1 := hw.2
        have h2 : rk w ≠ rk n := fun h => hwn (hinj _ _ h)
        omega
      exact absurd hcvw (hdisc v hv w hw.1 hvn hlt hvw)

/-- Leaving an early part: a path before the cut `k + 1` that starts before `k` stays before `k`, or the label of rank `k` has a
neighbour in the component of the start. -/
theorem exit_or {S : Set β} {k : ℕ} {a v : β} (ha : a ∈ early rk S k) (h : Joined comp (early rk S (k + 1)) a v) :
    (v ∈ early rk S k ∧ Joined comp (early rk S k) a v) ∨
      ∃ z ∈ S, rk z = k ∧ ∃ p ∈ early rk S k, Joined comp (early rk S k) a p ∧ p ≠ z ∧ comp p z := by
  induction h with
  | refl => exact Or.inl ⟨ha, Relation.ReflTransGen.refl⟩
  | @tail u v _ h ih =>
    rcases ih with ⟨hu, hau⟩ | h'
    · by_cases hv : rk v < k
      · exact Or.inl ⟨⟨h.2.1.1, hv⟩, hau.tail ⟨hu, ⟨h.2.1.1, hv⟩, h.2.2⟩⟩
      · have h1 := h.2.1.2
        exact Or.inr ⟨v, h.2.1.1, by omega, u, hu, hau, h.2.2⟩
    · exact Or.inr h'

/-- A label joined to a label with a neighbour has a neighbour. -/
theorem has_nb (hs : ∀ a b, comp a b → comp b a) {S : Set β} {a b p : β} (hb : b ∈ S) (hab : a ≠ b) (hc : comp a b)
    (h : Joined comp S a p) : ∃ u ∈ S, u ≠ p ∧ comp u p := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨u, _, hu, _, hup, hcu⟩
  · subst h; exact ⟨b, hb, hab.symm, hs _ _ hc⟩
  · exact ⟨u, hu, hup, hcu⟩

/-- The label `z` of rank `k` cannot join the component of an edge to another component. -/
theorem no_join (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {S : Set β}
    (hlink : ∀ v ∈ S, EarlyConn comp rk (nb comp S v))
    (hedge : ∀ v ∈ S, ∃ a ∈ nb comp S v, ∃ b ∈ nb comp S v, a ≠ b ∧ comp a b)
    {k : ℕ} {z p q u : β} (hz : z ∈ S) (hzk : rk z = k) (hp : p ∈ early rk S k) (hq : q ∈ early rk S k)
    (hpz : comp p z) (hqz : comp q z) (hu : u ∈ early rk S k) (hup : u ≠ p) (hcup : comp u p) :
    Joined comp (early rk S k) p q := by
  by_contra hcon
  have hne : ∀ v ∈ early rk S k, v ≠ z := by
    intro v hv h; have := hv.2; rw [h, hzk] at this; exact lt_irrefl _ this
  have hpq : p ≠ q := by rintro rfl; exact hcon Relation.ReflTransGen.refl
  have hpN : p ∈ nb comp S z := ⟨hp.1, hne p hp, hpz⟩
  have hqN : q ∈ nb comp S z := ⟨hq.1, hne q hq, hqz⟩
  -- the first label `n` of the link of `z` with an earlier neighbour
  obtain ⟨a, ha, b, hb, hab, hcab⟩ := hedge z hz
  obtain ⟨n, hn, ⟨t, ht, htn, hctn⟩, hdisc, hall⟩ := first_edge hs hinj (hlink z hz) ha hb hab hcab
  have hkn : k < rk n := by
    by_contra h
    have h1 : rk n ≠ k := fun h' => hn.2.1 (hinj _ _ (h'.trans hzk.symm))
    have h2 : rk n < k := by omega
    have htn' : t ≠ n := fun h' => by rw [h'] at htn; exact lt_irrefl _ htn
    have h3 := hlink z hz k t ⟨ht, htn.trans h2⟩ n ⟨hn, h2⟩ htn' hctn p ⟨hpN, hp.2⟩ q ⟨hqN, hq.2⟩
    exact hcon (h3.mono early_nb_sub)
  have hpn : comp p n := hall p hpN (hp.2.trans hkn)
  have hqn : comp q n := hall q hqN (hq.2.trans hkn)
  have hnp : n ≠ p := fun h => by have := hp.2; rw [← h] at this; omega
  have hnq : n ≠ q := fun h => by have := hq.2; rw [← h] at this; omega
  -- the first label `n'` of the link of `p` with an earlier neighbour is `n`
  have hzp : z ∈ nb comp S p := ⟨hz, (hne p hp).symm, hs _ _ hpz⟩
  have hnp' : n ∈ nb comp S p := ⟨hn.1, hnp, hs _ _ hpn⟩
  obtain ⟨n', hn', ⟨t', ht', htn', hctn'⟩, hdisc', hall'⟩ :=
    first_edge hs hinj (hlink p hp.1) hzp hnp' hn.2.1.symm (hs _ _ hn.2.2)
  have h1 : rk n' ≤ rk n := by
    by_contra h
    exact hdisc' z hzp n hnp' (by omega) (by omega) hn.2.1.symm (hs _ _ hn.2.2)
  -- `z` has no neighbour before `k` in the link of `p`
  have hznone : ∀ v ∈ nb comp S p, rk v < k → ¬ comp v z := by
    intro v hv hvk hc
    exact hdisc v ⟨hv.1, fun h => by rw [h, hzk] at hvk; exact lt_irrefl _ hvk, hc⟩ p hpN (hvk.trans hkn)
      (hp.2.trans hkn) hv.2.1 hv.2.2
  have h2 : k < rk n' := by
    by_contra h
    by_cases h' : rk n' = k
    · have hnz : n' = z := hinj _ _ (h'.trans hzk.symm)
      rw [hnz] at hctn' htn'
      exact hznone t' ht' (by omega) hctn'
    · have h3 : rk n' < k := by omega
      have htn2 : t' ≠ n' := fun h' => by rw [h'] at htn'; exact lt_irrefl _ htn'
      have h4 := hlink p hp.1 (k + 1) t' ⟨ht', by omega⟩ n' ⟨hn', by omega⟩ htn2 hctn' z ⟨hzp, by omega⟩ n'
        ⟨hn', by omega⟩
      rcases Relation.ReflTransGen.cases_head h4 with h5 | ⟨w, ⟨_, hw, hzw, hczw⟩, _⟩
      · rw [h5] at hzk; omega
      · have hwk : rk w ≠ k := fun h => hzw (hinj _ _ (hzk.trans h.symm))
        have := hw.2
        exact hznone w hw.1 (by omega) (hs _ _ hczw)
  have h3 : comp z n' := hall' z hzp (by omega)
  have hn'z : n' ≠ z := fun h => by rw [h, hzk] at h2; exact lt_irrefl _ h2
  have h4 : rk n ≤ rk n' := by
    by_contra h
    exact hdisc n' ⟨hn'.1, hn'z, hs _ _ h3⟩ p hpN (by omega) (by have := hp.2; omega) hn'.2.1 hn'.2.2
  have h5 : n' = n := hinj _ _ (le_antisymm h1 h4)
  have hun : comp u n := by
    rw [← h5]; exact hall' u ⟨hu.1, hup, hcup⟩ (hu.2.trans h2)
  have hnu : u ≠ n := fun h => by have := hu.2; rw [h] at this; omega
  -- in the link of `n` the labels `p`, `u` form an edge before `k`, so `p` and `q` are joined there
  have h6 := hlink n hn.1 k u ⟨⟨hu.1, hnu, hun⟩, hu.2⟩ p ⟨⟨hp.1, hnp.symm, hpn⟩, hp.2⟩ hup hcup p
    ⟨⟨hp.1, hnp.symm, hpn⟩, hp.2⟩ q ⟨⟨hq.1, hnq.symm, hqn⟩, hq.2⟩
  exact hcon (h6.mono early_nb_sub)

/-- if `S` is connected, each link `nb S v` has an edge and has (C), then `S` has (C). -/
theorem early_step (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {S : Set β}
    (hS : Conn comp S) (hlink : ∀ v ∈ S, EarlyConn comp rk (nb comp S v))
    (hedge : ∀ v ∈ S, ∃ a ∈ nb comp S v, ∃ b ∈ nb comp S v, a ≠ b ∧ comp a b) : EarlyConn comp rk S := by
  classical
  intro m a ha b hb hab hcab
  have key : ∀ w ∈ early rk S m, Joined comp (early rk S m) a w := by
    intro w hw
    have hex : ∃ M, Joined comp (early rk S M) a w := (hS a ha.1 w hw.1).exists_cut
    by_contra hcon
    have hM := Nat.find_spec hex
    have hmin : ∀ M' < Nat.find hex, ¬ Joined comp (early rk S M') a w := fun M' h => Nat.find_min hex h
    have hmM : m < Nat.find hex := by
      by_contra h
      exact hcon (hM.mono (early_mono (by omega)))
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hk] at hM hmM
    have hnk : ¬ Joined comp (early rk S k) a w := hmin k (by omega)
    have hsub : early rk S m ⊆ early rk S k := early_mono (by omega)
    rcases exit_or (hsub ha) hM with h | ⟨z, hz, hzk, p, hp, hap, _, hpz⟩
    · exact hnk h.2
    rcases exit_or (hsub hw) (hM.symm hs) with h | ⟨z', hz', hzk', q, hq, hwq, _, hqz⟩
    · exact hnk (h.2.symm hs)
    have hzz : z' = z := hinj _ _ (hzk'.trans hzk.symm)
    subst hzz
    obtain ⟨u, hu, hup, hcup⟩ := has_nb hs (hsub hb) hab hcab hap
    have hpq := no_join hs hinj hlink hedge hz hzk hp hq hpz hqz hu hup hcup
    exact hnk ((hap.trans' hpq).trans' (hwq.symm hs))
  exact fun v hv w hw => ((key v hv).symm hs).trans' (key w hw)

/-- a set of labels with the exchange rule, with no three pairwise compatible labels and no label without a
neighbour, has (C). -/
theorem early_of_rule (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {S : Set β}
    (hR : RuleOn comp rk S)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → comp a b → comp b c → comp a c → False)
    (hiso : ∀ v ∈ S, ∃ u ∈ S, u ≠ v ∧ comp u v) : EarlyConn comp rk S := by
  classical
  -- the first neighbour `w` of `v`, if it is later than `v`, is compatible with each earlier label
  have hfirst : ∀ v ∈ S, ∀ w ∈ nb comp S v, rk v < rk w → (∀ t ∈ nb comp S v, rk w ≤ rk t) →
      ∀ y ∈ S, rk y < rk w → comp w y := by
    intro v hv w hw hvw hmin y hy hyw
    by_contra hc
    obtain ⟨y', hy', _, h2⟩ := hR v hv w hw y hy hc hyw hvw.le
    exact absurd h2 (not_lt.2 (hmin y' hy'))
  intro m a ha b hb hab hcab
  let P : ℕ → Prop := fun k => ∃ n ∈ S, rk n = k ∧ ∃ u ∈ S, rk u < rk n ∧ comp u n
  have hPm : ∃ k, P k ∧ k < m := by
    rcases lt_trichotomy (rk a) (rk b) with h | h | h
    · exact ⟨rk b, ⟨b, hb.1, rfl, a, ha.1, h, hcab⟩, hb.2⟩
    · exact absurd (hinj _ _ h) hab
    · exact ⟨rk a, ⟨a, ha.1, rfl, b, hb.1, h, hs _ _ hcab⟩, ha.2⟩
  have hP : ∃ k, P k := hPm.imp fun _ h => h.1
  obtain ⟨z, hz, hzk, x, hx, hxz, hcxz⟩ := Nat.find_spec hP
  have hzm : rk z < m := by
    obtain ⟨k, hk, hkm⟩ := hPm
    rw [hzk]; exact lt_of_le_of_lt (Nat.find_min' hP hk) hkm
  have hmin : ∀ n' ∈ S, rk n' < rk z → ∀ u' ∈ S, rk u' < rk n' → ¬ comp u' n' := by
    intro n' hn' hlt u' hu' hlt' hc
    exact Nat.find_min hP (m := rk n') (by rw [← hzk]; exact hlt) ⟨n', hn', rfl, u', hu', hlt', hc⟩
  have hzx : z ≠ x := fun h => by rw [h] at hxz; exact lt_irrefl _ hxz
  have hzall : ∀ y ∈ S, rk y < rk z → comp z y := by
    refine hfirst x hx z ⟨hz, hzx, hs _ _ hcxz⟩ hxz fun t ht => ?_
    by_contra h
    rcases lt_trichotomy (rk t) (rk x) with h' | h' | h'
    · exact hmin x hx hxz t ht.1 h' ht.2.2
    · exact ht.2.1 (hinj _ _ h')
    · exact hmin t ht.1 (by omega) x hx h' (hs _ _ ht.2.2)
  -- each later label has an earlier neighbour
  have hlater : ∀ v ∈ S, rk z < rk v → ∃ v' ∈ S, rk v' < rk v ∧ v' ≠ v ∧ comp v' v := by
    intro v hv hzv
    by_contra hcon
    push Not at hcon
    let Q : ℕ → Prop := fun k => ∃ t ∈ nb comp S v, rk t = k
    have hQ : ∃ k, Q k := by
      obtain ⟨u, hu, h1, h2⟩ := hiso v hv
      exact ⟨rk u, u, ⟨hu, h1, h2⟩, rfl⟩
    obtain ⟨w, hw, hwk⟩ := Nat.find_spec hQ
    have hvw : rk v < rk w := by
      rcases lt_trichotomy (rk w) (rk v) with h | h | h
      · exact absurd hw.2.2 (hcon w hw.1 h hw.2.1)
      · exact absurd (hinj _ _ h) hw.2.1
      · exact h
    have hwall := hfirst v hv w hw hvw fun t ht => by rw [hwk]; exact Nat.find_min' hQ ⟨t, ht, rfl⟩
    have h1 : comp w z := hwall z hz (hzv.trans hvw)
    have h2 : comp w x := hwall x hx ((hxz.trans hzv).trans hvw)
    exact htri w hw.1 z hz x hx (fun h => by rw [h] at hvw; omega) hzx (fun h => by rw [h] at hvw; omega) h1
      (hs _ _ hcxz) h2
  -- so each label before the cut is joined to `z`
  have hjoin : ∀ N : ℕ, ∀ v ∈ early rk S m, rk v = N → Joined comp (early rk S m) v z := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro v hv hN
      rcases lt_trichotomy (rk v) (rk z) with h | h | h
      · exact Relation.ReflTransGen.single
          ⟨hv, ⟨hz, hzm⟩, fun h' => by rw [h'] at h; exact lt_irrefl _ h, hs _ _ (hzall v hv.1 h)⟩
      · rw [hinj _ _ h]; exact Relation.ReflTransGen.refl
      · obtain ⟨v', hv', h1, h2, h3⟩ := hlater v hv.1 h
        have hv'm : v' ∈ early rk S m := ⟨hv', h1.trans hv.2⟩
        exact Relation.ReflTransGen.head ⟨hv, hv'm, h2.symm, hs _ _ h3⟩ (ih (rk v') (by omega) v' hv'm rfl)
  exact fun v hv w hw => (hjoin _ v hv rfl).trans' ((hjoin _ w hw rfl).symm hs)

/-- if `S` has (C) and each link `nb S v` has the exchange rule, then `S` has the exchange rule. -/
theorem rule_of_early (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {S : Set β}
    (hC : EarlyConn comp rk S) (hlink : ∀ v ∈ S, RuleOn comp rk (nb comp S v)) : RuleOn comp rk S := by
  intro x hx z hz y hy hzy hyz hxz
  by_contra hcon
  push Not at hcon
  have hxz' : rk x < rk z := lt_of_le_of_ne hxz fun h => hz.2.1 (hinj _ _ h).symm
  -- `z` is compatible with each earlier label of the link of `v`
  have key : ∀ v, Joined comp (early rk S (rk z)) x v →
      (v ∈ S ∧ v ≠ z ∧ comp z v) ∧ ∀ y' ∈ nb comp S v, rk y' < rk z → comp z y' := by
    intro v hv
    induction hv with
    | refl =>
      exact ⟨⟨hx, hz.2.1.symm, hz.2.2⟩, fun y' hy' h => by
        by_contra hc; exact absurd h (not_lt.2 (hcon y' hy' hc))⟩
    | @tail v v' _ h ih =>
      obtain ⟨hvE, hv'E, hvv', hc⟩ := h
      have hzv' : comp z v' := ih.2 v' ⟨hv'E.1, hvv'.symm, hs _ _ hc⟩ hv'E.2
      have hv'z : v' ≠ z := fun h => by have := hv'E.2; rw [h] at this; exact lt_irrefl _ this
      refine ⟨⟨hv'E.1, hv'z, hzv'⟩, fun y' hy' hlt => ?_⟩
      by_contra hcy
      obtain ⟨y'', hy'', h1, h2⟩ := hlink v' hv'E.1 v ⟨hvE.1, hvv', hc⟩ z ⟨⟨hz.1, hv'z.symm, hzv'⟩, ih.1.2.1.symm, ih.1.2.2⟩
        y' hy' hcy hlt hvE.2.le
      exact h1 (ih.2 y'' ⟨hy''.1.1, hy''.2.1, hy''.2.2⟩ h2)
  by_cases hE : ∃ a ∈ early rk S (rk z), ∃ b ∈ early rk S (rk z), a ≠ b ∧ comp a b
  · obtain ⟨a, ha, b, hb, hab, hcab⟩ := hE
    exact hzy (key y (hC (rk z) a ha b hb hab hcab x ⟨hx, hxz'⟩ y ⟨hy, hyz⟩)).1.2.2
  · push Not at hE
    have h1 := hC (rk z + 1) x ⟨hx, by omega⟩ z ⟨hz.1, by omega⟩ hz.2.1.symm (hs _ _ hz.2.2) y ⟨hy, by omega⟩ z
      ⟨hz.1, by omega⟩
    rcases Relation.ReflTransGen.cases_head h1 with h | ⟨w, ⟨_, hw, hyw, hcyw⟩, _⟩
    · rw [h] at hyz; exact lt_irrefl _ hyz
    · by_cases hwz : w = z
      · rw [hwz] at hcyw; exact hzy (hs _ _ hcyw)
      · have h2 : rk w ≠ rk z := fun h => hwz (hinj _ _ h)
        have h3 := hw.2
        exact hE y ⟨hy, hyz⟩ w ⟨hw.1, by omega⟩ hyw hcyw

/-- The induction: (C) and the rule at every face with at most `s - 2` labels. -/
theorem local_aux (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {s : ℕ}
    (hdim : ∀ τ : Finset β, Clique comp τ → τ.card ≤ s)
    (hpure : ∀ τ : Finset β, Clique comp τ → ∃ F : Finset β, τ ⊆ F ∧ Clique comp F ∧ F.card = s)
    (hconn : ∀ σ : Finset β, Clique comp σ → σ.card + 3 ≤ s → Conn comp (lkF comp σ))
    (hpoly : ∀ σ : Finset β, Clique comp σ → σ.card + 2 = s → ExchangeAt comp rk σ) :
    ∀ k, ∀ σ : Finset β, Clique comp σ → σ.card + (k + 2) = s →
      EarlyConn comp rk (lkF comp σ) ∧ RuleOn comp rk (lkF comp σ) := by
  intro k
  induction k with
  | zero =>
    intro σ hσ hk
    have hR := (exchangeAt_iff_ruleOn σ).1 (hpoly σ hσ (by omega))
    refine ⟨early_of_rule hs hinj hR ?_ ?_, hR⟩
    · intro a ha b hb c hc hab hbc hac h1 h2 h3
      have hbσ : b ∈ lkF comp (insert c σ) := by rw [lkF_insert_eq]; exact ⟨hb, hbc, h2⟩
      have haσ : a ∈ lkF comp (insert b (insert c σ)) := by
        rw [lkF_insert_eq, lkF_insert_eq]; exact ⟨⟨ha, hac, h3⟩, hab, h1⟩
      have hcl := hdim _ (clique_insert hs (clique_insert hs (clique_insert hs hσ hc) hbσ) haσ)
      rw [Finset.card_insert_of_notMem haσ.1, Finset.card_insert_of_notMem hbσ.1, Finset.card_insert_of_notMem hc.1] at hcl
      omega
    · intro v hv
      obtain ⟨F, hF, hFc, hFs⟩ := hpure _ (clique_insert hs hσ hv)
      have hlt : (insert v σ).card < F.card := by rw [Finset.card_insert_of_notMem hv.1]; omega
      obtain ⟨u, huF, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [Finset.mem_insert, not_or] at hu
      refine ⟨u, ⟨hu.2, fun y hy => hFc u huF y (hF (Finset.mem_insert_of_mem hy)) fun h => hu.2 (h ▸ hy)⟩, hu.1, ?_⟩
      exact hFc u huF v (hF (Finset.mem_insert_self v σ)) hu.1
  | succ k ih =>
    intro σ hσ hk
    have hlk : ∀ v ∈ lkF comp σ, EarlyConn comp rk (nb comp (lkF comp σ) v) ∧ RuleOn comp rk (nb comp (lkF comp σ) v) := by
      intro v hv
      rw [← lkF_insert_eq]
      exact ih _ (clique_insert hs hσ hv) (by rw [Finset.card_insert_of_notMem hv.1]; omega)
    have hC : EarlyConn comp rk (lkF comp σ) := by
      refine early_step hs hinj (hconn σ hσ (by omega)) (fun v hv => (hlk v hv).1) fun v hv => ?_
      obtain ⟨F, hF, hFc, hFs⟩ := hpure _ (clique_insert hs hσ hv)
      have hcard : 1 < (F \ insert v σ).card := by
        rw [Finset.card_sdiff_of_subset hF, Finset.card_insert_of_notMem hv.1]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
      have hmem : ∀ u ∈ F \ insert v σ, u ∈ nb comp (lkF comp σ) v := by
        intro u hu
        rw [Finset.mem_sdiff] at hu
        rw [← lkF_insert_eq]
        exact ⟨hu.2, fun y hy => hFc u hu.1 y (hF hy) fun h => hu.2 (h ▸ hy)⟩
      exact ⟨a, hmem a ha, b, hmem b hb, hab, hFc a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1 hab⟩
    exact ⟨hC, rule_of_early hs hinj hC fun v hv => (hlk v hv).2⟩

/-- Let the flag complex of `comp` be pure of dimension `s - 1`, and let the link of each face with at most
`s - 3` labels (the empty face included) be connected. A total order that has the exchange rule at each face with `s - 2` labels
has it at each face. -/
theorem local_exchange (hs : ∀ a b, comp a b → comp b a) (hinj : ∀ a b, rk a = rk b → a = b) {s : ℕ}
    (hdim : ∀ τ : Finset β, Clique comp τ → τ.card ≤ s)
    (hpure : ∀ τ : Finset β, Clique comp τ → ∃ F : Finset β, τ ⊆ F ∧ Clique comp F ∧ F.card = s)
    (hconn : ∀ σ : Finset β, Clique comp σ → σ.card + 3 ≤ s → Conn comp (lkF comp σ))
    (hpoly : ∀ σ : Finset β, Clique comp σ → σ.card + 2 = s → ExchangeAt comp rk σ) : Exchange comp rk := by
  rw [exchange_iff_at]
  intro σ hσ
  by_cases h : σ.card + 2 ≤ s
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    exact (exchangeAt_iff_ruleOn σ).2 (local_aux hs hinj hdim hpure hconn hpoly k σ hσ (by omega)).2
  · intro x hx z hz
    have hcl := hdim _ (clique_insert hs (clique_insert hs hσ hx) hz)
    rw [Finset.card_insert_of_notMem hz.1, Finset.card_insert_of_notMem hx.1] at hcl
    omega

end LocalEx

end

section

open Finset

namespace ClassJoin

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

export SlantJoin (del link VD VD.simplex VD.step PureN IsShelling Shellable onLabels StepClosed stepClosed_vd PS stepClosed_ps)

/-- The faces with all vertices in `A` (an atom window). -/
def onVerts (K : Set (Finset α)) (A : Set α) : Set (Finset α) := {s | s ∈ K ∧ ∀ v ∈ s, v ∈ A}

omit [DecidableEq β] in
/-- A label window is the atom window of the atoms over its labels. -/
theorem onLabels_eq_onVerts (K : Set (Finset α)) (lab : α → β) (S : Set β) :
    onLabels K lab S = onVerts K (lab ⁻¹' S) := rfl

theorem del_onVerts (K : Set (Finset α)) (A : Set α) (v : α) : del (onVerts K A) v = onVerts K (A \ {v}) := by
  ext s
  simp only [del, onVerts, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun w hw => ⟨h2 w hw, fun h => h3 (h ▸ hw)⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun w hw => (h2 w hw).1⟩, fun hv => (h2 v hv).2 rfl⟩

theorem link_onVerts (K : Set (Finset α)) (A : Set α) {v : α} (hv : v ∈ A) :
    link (onVerts K A) v = onVerts (link K v) (A \ {v}) := by
  ext s
  simp only [link, onVerts, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun w hw => ⟨h3 w (Finset.mem_insert_of_mem hw), fun h => h1 (h ▸ hw)⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hv
    · exact (h3 w hw).1

/-- each member is a base (it has the property `P`), or one atom `v` of `A`
can go: the window without `v` is a member, and the link of `v` without `v` is a member. The atoms of several labels may be
deleted in any interleaved order. -/
structure AtomClosed (P : ℕ → Set (Finset α) → Prop) (Cls : ℕ → Set (Finset α) → Set α → Prop) : Prop where
  down : ∀ n K A, Cls n K A → ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K
  step : ∀ n K A, Cls n K A → P n (onVerts K A) ∨
    ∃ m v, n = m + 1 ∧ v ∈ A ∧ Cls (m + 1) K (A \ {v}) ∧ Cls m (link K v) (A \ {v})

/-- In an atom-closed class every window has the property. -/
theorem atom_join {P : ℕ → Set (Finset α) → Prop} (hP : StepClosed P) {Cls : ℕ → Set (Finset α) → Set α → Prop}
    (hC : AtomClosed P Cls) :
    ∀ (N n : ℕ) (K : Set (Finset α)) (A : Set α), A.Finite → A.ncard = N → Cls n K A → P n (onVerts K A) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n K A hA hN hc
    rcases hC.step n K A hc with h | ⟨m, v, rfl, hv, h1, h2⟩
    · exact h
    · have hlt : (A \ {v}).ncard < N := by rw [← hN]; exact Set.ncard_sdiff_singleton_lt_of_mem hv hA
      have hd := ih _ hlt (m + 1) K _ hA.sdiff rfl h1
      have hl := ih _ hlt m (link K v) _ hA.sdiff rfl h2
      have hdown : ∀ s ∈ onVerts K A, ∀ t, t ⊆ s → t ∈ onVerts K A :=
        fun s hs t hts => ⟨hC.down _ _ _ hc s hs.1 t hts, fun w hw => hs.2 w (hts hw)⟩
      exact hP m (onVerts K A) v hdown (by rw [del_onVerts]; exact hd) (by rw [link_onVerts K A hv]; exact hl)

/-- The two uses. -/
theorem atom_join_vd {Cls : ℕ → Set (Finset α) → Set α → Prop} (hC : AtomClosed VD Cls) {n : ℕ} {K : Set (Finset α)}
    {A : Set α} (hA : A.Finite) (h : Cls n K A) : VD n (onVerts K A) :=
  atom_join stepClosed_vd hC _ n K A hA rfl h

theorem atom_join_ps {Cls : ℕ → Set (Finset α) → Set α → Prop} (hC : AtomClosed PS Cls) {n : ℕ} {K : Set (Finset α)}
    {A : Set α} (hA : A.Finite) (h : Cls n K A) : PureN n (onVerts K A) ∧ Shellable n (onVerts K A) :=
  atom_join stepClosed_ps hC _ n K A hA rfl h

/-! ## 2. The split obstruction -/

/-- In a list whose head has the value `p x`, if some later entry has another value, the list is `a ++ F :: b` with `a` not
empty, all of `a` with the value of the head, and `F` with the other value. -/
theorem split_first {γ : Type*} (p : γ → Bool) : ∀ (t : List γ) (x : γ), (∃ y ∈ t, p y ≠ p x) →
    ∃ a F b, x :: t = a ++ F :: b ∧ a ≠ [] ∧ (∀ G ∈ a, p G = p x) ∧ p F ≠ p x := by
  intro t
  induction t with
  | nil => intro x ⟨y, hy, _⟩; simp at hy
  | cons y t ih =>
    intro x hex
    by_cases hy : p y = p x
    · obtain ⟨z, hz, hzx⟩ := hex
      have hz' : z ∈ t := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hy hzx
        · exact hz
      obtain ⟨a, F, b, h1, h2, h3, h4⟩ := ih y ⟨z, hz', by rw [hy]; exact hzx⟩
      refine ⟨x :: a, F, b, by rw [h1]; rfl, List.cons_ne_nil _ _, ?_, by rw [← hy]; exact h4⟩
      intro G hG
      rcases List.mem_cons.1 hG with rfl | hG
      · rfl
      · rw [h3 G hG, hy]
    · exact ⟨[x], y, t, rfl, List.cons_ne_nil _ _, fun G hG => by rw [List.mem_singleton.1 hG], hy⟩

open Classical in
/-- `true` when all vertices of `F` lie in `A`. -/
noncomputable def inSet (A : Set α) (F : Finset α) : Bool := decide (∀ v ∈ F, v ∈ A)

open Classical in
theorem inSet_true {A : Set α} {F : Finset α} : inSet A F = true ↔ ∀ v ∈ F, v ∈ A := by
  unfold inSet; exact decide_eq_true_iff

/-- If the facets (with `n ≥ 2` vertices) of `K` lie in `A` or in `B`, with `A` and `B` disjoint and
facets on both sides, then `K` has no shelling. -/
theorem not_shellable_split {n : ℕ} (hn : 2 ≤ n) {K : Set (Finset α)} {A B : Set α} (hAB : Disjoint A B)
    (hcov : ∀ F ∈ K, F.card = n → (∀ v ∈ F, v ∈ A) ∨ (∀ v ∈ F, v ∈ B))
    (hA : ∃ F ∈ K, F.card = n ∧ ∀ v ∈ F, v ∈ A) (hB : ∃ F ∈ K, F.card = n ∧ ∀ v ∈ F, v ∈ B) :
    ¬ Shellable n K := by
  rintro ⟨l, _, hm, hs⟩
  obtain ⟨FA, hFA, cA, sA⟩ := hA
  obtain ⟨FB, hFB, cB, sB⟩ := hB
  have hne : ∀ F : Finset α, F.card = n → F.Nonempty := fun F h => Finset.card_pos.1 (by omega)
  have pA : inSet A FA = true := inSet_true.2 sA
  have pB : inSet A FB = false := by
    obtain ⟨v, hv⟩ := hne FB cB
    cases h : inSet A FB
    · rfl
    · exact absurd (inSet_true.1 h v hv) (Set.disjoint_right.1 hAB (sB v hv))
  have side : ∀ F ∈ l, inSet A F = false → ∀ v ∈ F, v ∈ B := by
    intro F hF hp
    rcases hcov F ((hm F).1 hF).1 ((hm F).1 hF).2 with h | h
    · rw [inSet_true.2 h] at hp; exact absurd hp (by decide)
    · exact h
  have hFAl : FA ∈ l := (hm FA).2 ⟨hFA, cA⟩
  have hFBl : FB ∈ l := (hm FB).2 ⟨hFB, cB⟩
  obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := by
    cases l with
    | nil => simp at hFAl
    | cons x t => exact ⟨x, t, rfl⟩
  have hex : ∃ y ∈ t, inSet A y ≠ inSet A x := by
    cases hpx : inSet A x
    · refine ⟨FA, ?_, by rw [pA]; decide⟩
      rcases List.mem_cons.1 hFAl with h | h
      · rw [← h, pA] at hpx; exact absurd hpx (by decide)
      · exact h
    · refine ⟨FB, ?_, by rw [pB]; decide⟩
      rcases List.mem_cons.1 hFBl with h | h
      · rw [← h, pB] at hpx; exact absurd hpx (by decide)
      · exact h
  obtain ⟨a, F, b, hl, ha, hsame, hdiff⟩ := split_first (inSet A) t x hex
  obtain ⟨G, hG⟩ := List.exists_mem_of_ne_nil a ha
  obtain ⟨H, hH, y, hy, _, hHF⟩ := hs a F b hl G hG
  have hHl : H ∈ x :: t := by rw [hl]; exact List.mem_append_left _ hH
  have hFl : F ∈ x :: t := by rw [hl]; simp
  have hpH : inSet A H ≠ inSet A F := by rw [hsame H hH]; exact fun h => hdiff h.symm
  have hcF : F.card = n := ((hm F).1 hFl).2
  have hempty : H ∩ F = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hvH hvF
    cases hph : inSet A H <;> cases hpf : inSet A F
    · rw [hph, hpf] at hpH; exact hpH rfl
    · exact Set.disjoint_left.1 hAB (inSet_true.1 hpf v hvF) (side H hHl hph v hvH)
    · exact Set.disjoint_left.1 hAB (inSet_true.1 hph v hvH) (side F hFl hpf v hvF)
    · rw [hph, hpf] at hpH; exact hpH rfl
  have hfe : (F.erase y).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hy]; omega
  rw [← hHF, hempty] at hfe
  exact Finset.not_nonempty_empty hfe

/-- So no member of an atom-closed class for "pure and shellable" is split: such a class cannot hold a window whose facets
fall into two vertex-disjoint parts. -/
theorem atom_join_no_split {Cls : ℕ → Set (Finset α) → Set α → Prop} (hC : AtomClosed PS Cls) {n : ℕ} (hn : 2 ≤ n)
    {K : Set (Finset α)} {A0 : Set α} (hA0 : A0.Finite) (h : Cls n K A0) {A B : Set α} (hAB : Disjoint A B)
    (hcov : ∀ F ∈ onVerts K A0, F.card = n → (∀ v ∈ F, v ∈ A) ∨ (∀ v ∈ F, v ∈ B))
    (hA : ∃ F ∈ onVerts K A0, F.card = n ∧ ∀ v ∈ F, v ∈ A) (hB : ∃ F ∈ onVerts K A0, F.card = n ∧ ∀ v ∈ F, v ∈ B) :
    False :=
  not_shellable_split hn hAB hcov hA hB (atom_join_ps hC hA0 h).2

/-- Let `lab` map the vertices of a complex `K` to the six vertices of the hexagon. If each face of the window
over the labels {0,1,3,4} with two vertices has its labels in the edge {0,1} or in the edge {3,4}, and both edges carry such a
face, then the window is not shellable. -/
theorem kwin_not_shellable {K : Set (Finset α)} (lab : α → Fin 6)
    (hface : ∀ F ∈ onLabels K lab ({0, 1, 3, 4} : Set (Fin 6)), F.card = 2 →
      (∀ v ∈ F, lab v ∈ ({0, 1} : Set (Fin 6))) ∨ (∀ v ∈ F, lab v ∈ ({3, 4} : Set (Fin 6))))
    (h01 : ∃ F ∈ K, F.card = 2 ∧ ∀ v ∈ F, lab v ∈ ({0, 1} : Set (Fin 6)))
    (h34 : ∃ F ∈ K, F.card = 2 ∧ ∀ v ∈ F, lab v ∈ ({3, 4} : Set (Fin 6))) :
    ¬ Shellable 2 (onLabels K lab ({0, 1, 3, 4} : Set (Fin 6))) := by
  refine not_shellable_split (le_refl 2) (A := lab ⁻¹' {0, 1}) (B := lab ⁻¹' {3, 4}) ?_ hface ?_ ?_
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
  · obtain ⟨F, hF, hc, hl⟩ := h01
    refine ⟨F, ⟨hF, fun v hv => ?_⟩, hc, hl⟩
    have := hl v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
    rcases this with h | h <;> simp [h]
  · obtain ⟨F, hF, hc, hl⟩ := h34
    refine ⟨F, ⟨hF, fun v hv => ?_⟩, hc, hl⟩
    have := hl v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
    rcases this with h | h <;> simp [h]

/-- The hexagon as a complex: the subsets of its six edges. -/
def hexEdges : List (Finset (Fin 6)) := [{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}]

def hex : Set (Finset (Fin 6)) := {s | ∃ e ∈ hexEdges, s ⊆ e}

theorem hex_faces : ∀ F : Finset (Fin 6), (∃ e ∈ hexEdges, F ⊆ e) → F ⊆ {0, 1, 3, 4} → F.card = 2 →
    F ⊆ {0, 1} ∨ F ⊆ {3, 4} := by decide

/-- The window of the hexagon over {0,1,3,4} (two disjoint edges) is not shellable. -/
theorem hex_window_not_shellable : ¬ Shellable 2 (onLabels hex id ({0, 1, 3, 4} : Set (Fin 6))) := by
  apply kwin_not_shellable id
  · rintro F ⟨⟨e, he, hFe⟩, hS⟩ hc
    have hS' : F ⊆ {0, 1, 3, 4} := by
      intro v hv
      have := hS v hv
      simp only [id, Set.mem_insert_iff, Set.mem_singleton_iff] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    rcases hex_faces F ⟨e, he, hFe⟩ hS' hc with h | h
    · left; intro v hv; have := h hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [id, Set.mem_insert_iff, Set.mem_singleton_iff]; exact this
    · right; intro v hv; have := h hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [id, Set.mem_insert_iff, Set.mem_singleton_iff]; exact this
  · refine ⟨{0, 1}, ⟨{0, 1}, by simp [hexEdges], le_refl _⟩, by decide, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [id, Set.mem_insert_iff, Set.mem_singleton_iff]; exact hv
  · refine ⟨{3, 4}, ⟨{3, 4}, by simp [hexEdges], le_refl _⟩, by decide, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [id, Set.mem_insert_iff, Set.mem_singleton_iff]; exact hv

/-- the bound `2 ≤ n` is needed. Two points (a split complex with facets of one vertex) are shellable. -/
theorem plant_two_points : Shellable 1 ({∅, {0}, {1}} : Set (Finset (Fin 2))) := by
  refine ⟨[{0}, {1}], by decide, ?_, ?_⟩
  · intro F
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl) <;> decide
    · rintro ⟨(rfl | rfl | rfl), h⟩
      · exact absurd h (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro a F b h G hG
    rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩
    · simp at hG
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      simp only [List.mem_singleton] at hG
      subst hG
      exact ⟨{0}, List.mem_singleton_self _, 1, by decide, by decide, by decide⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, -, h⟩ := h
      cases a <;> simp at h

end ClassJoin

end

section
open Finset

namespace OwnerShell

variable {A : Type*} [DecidableEq A]

export SlantJoin (PureN IsShelling Shellable PS)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The point `y` of the polytope `{y | g a y ≤ h a for all a in V}` has exactly the tight inequalities `F`. -/
def At (V : Finset A) (g : A → Module.Dual ℝ E) (h : A → ℝ) (F : Finset A) (y : E) : Prop :=
  (∀ a ∈ V, g a y ≤ h a) ∧ ∀ a, a ∈ F ↔ a ∈ V ∧ g a y = h a

/-- each subset of a tight set is a tight set. -/
structure SimplePolytope (V : Finset A) (g : A → Module.Dual ℝ E) (h : A → ℝ) (K : Finset (Finset A)) : Prop where
  down : ∀ S ∈ K, ∀ T, T ⊆ S → T ∈ K
  bdd : ∀ f : Module.Dual ℝ E, ∃ C : ℝ, ∀ y, (∀ a ∈ V, g a y ≤ h a) → f y ≤ C
  face : ∀ S, S ∈ K ↔ ∃ y, At V g h S y

/-- The red complex: the faces with all elements in `R`. -/
def redK (K : Finset (Finset A)) (R : Finset A) : Set (Finset A) := {S | S ∈ K ∧ S ⊆ R}

section Core

variable [FiniteDimensional ℝ E] {K : Finset (Finset A)} {V : Finset A} {g : A → Module.Dual ℝ E} {h : A → ℝ}

/-- the forms of a face are linearly independent -/
theorem indep (hP : SimplePolytope V g h K) {S : Finset A} (hS : S ∈ K) : LinearIndependent ℝ fun a : S => g a := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ a
  obtain ⟨y, hy, hyS⟩ := (hP.face S).1 hS
  obtain ⟨z, hz, hzS⟩ := (hP.face (S.erase a)).1 (hP.down S hS _ (Finset.erase_subset _ _))
  have h1 := congrArg (fun f : Module.Dual ℝ E => f (z - y)) hμ
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h1
  rw [Finset.sum_eq_single a] at h1
  · have haV := (hyS a).1 a.2
    have h2 : g a z ≠ h a := fun h' => by simpa using (hzS a).2 ⟨haV.1, h'⟩
    have h3 := lt_of_le_of_ne (hz a haV.1) h2
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · rw [map_sub, haV.2] at h; linarith
  · intro b _ hba
    have hb1 : (b : A) ∈ S.erase a := Finset.mem_erase.2 ⟨fun h' => hba (Subtype.ext h'), b.2⟩
    rw [map_sub, ((hzS b).1 hb1).2, ((hyS b).1 b.2).2, sub_self, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ a) h'

theorem card_le (hP : SimplePolytope V g h K) {S : Finset A} (hS : S ∈ K) : S.card ≤ Module.finrank ℝ E := by
  have := (indep hP hS).fintype_card_le_finrank
  rwa [Fintype.card_coe, Subspace.dual_finrank_eq] at this

/-- a move from a point of the polytope that does not cross a tight facet ends at a new facet -/
theorem step (hP : SimplePolytope V g h K) {y v : E} (hy : ∀ a ∈ V, g a y ≤ h a) (hv : v ≠ 0)
    (ht : ∀ a ∈ V, g a y = h a → g a v ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ a ∈ V, g a (y + t • v) ≤ h a) ∧ ∃ b ∈ V, 0 < g b v ∧ g b (y + t • v) = h b := by
  have hev : ∀ a (t : ℝ), g a (y + t • v) = g a y + t * g a v := fun a t => by rw [map_add, map_smul, smul_eq_mul]
  have hne : (V.filter fun b => 0 < g b v).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ E, f v ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℝ v).1 hcon)
    obtain ⟨C, hC⟩ := hP.bdd ((f v)⁻¹ • f)
    have := hC (y + (max 0 (C - (f v)⁻¹ * f y) + 1) • v) fun a ha => by
      rw [hev]
      have h1 := hc ha
      have h2 := hy a ha
      have h3 : 0 ≤ max 0 (C - (f v)⁻¹ * f y) + 1 := by positivity
      nlinarith
    rw [LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, inv_mul_cancel₀ hf] at this
    have h4 := le_max_right 0 (C - (f v)⁻¹ * f y)
    linarith
  obtain ⟨b, hbN, hmin⟩ := Finset.exists_min_image _ (fun b => (h b - g b y) / g b v) hne
  obtain ⟨hbV, hbv⟩ := Finset.mem_filter.1 hbN
  have hpos : 0 < h b - g b y := by
    have h1 := hy b hbV
    rcases eq_or_lt_of_le h1 with h2 | h2
    · have := ht b hbV h2; linarith
    · linarith
  refine ⟨(h b - g b y) / g b v, div_pos hpos hbv, fun a ha => ?_, b, hbV, hbv, ?_⟩
  · rw [hev]
    by_cases hav : 0 < g a v
    · have := hmin a (Finset.mem_filter.2 ⟨ha, hav⟩)
      have := (le_div_iff₀ hav).1 this
      linarith
    · have h1 := hy a ha
      have h2 := div_pos hpos hbv
      nlinarith
  · rw [hev, div_mul_cancel₀ _ hbv.ne']; ring

/-- each face is in a vertex set (a face with `dim E` elements) -/
theorem extend (hP : SimplePolytope V g h K) {S : Finset A} (hS : S ∈ K) :
    ∃ F ∈ K, S ⊆ F ∧ F.card = Module.finrank ℝ E := by
  obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank ℝ E - S.card := ⟨_, rfl⟩
  induction n generalizing S with
  | zero => exact ⟨S, hS, Finset.Subset.refl S, le_antisymm (card_le hP hS) (by omega)⟩
  | succ n ih =>
    obtain ⟨y, hy, hyS⟩ := (hP.face S).1 hS
    let L : E →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun a => g a
    have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; omega)
    obtain ⟨v, hvk, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hv0 : ∀ a ∈ S, g a v = 0 := fun a ha => congrFun (LinearMap.mem_ker.1 hvk) ⟨a, ha⟩
    obtain ⟨t, ht, hQ, b, hbV, hbv, hbt⟩ := step hP hy hv fun a ha hat => (hv0 a ((hyS a).2 ⟨ha, hat⟩)).le
    let T := V.filter fun a => g a (y + t • v) = h a
    have hT : T ∈ K := (hP.face T).2 ⟨_, hQ, fun a => Finset.mem_filter⟩
    have hST : S ⊆ T := fun a ha => Finset.mem_filter.2 ⟨((hyS a).1 ha).1, by rw [map_add, map_smul, hv0 a ha, smul_zero, add_zero]; exact ((hyS a).1 ha).2⟩
    have hbT : b ∈ T := Finset.mem_filter.2 ⟨hbV, hbt⟩
    have hbS : b ∉ S := fun h' => by rw [hv0 b h'] at hbv; exact lt_irrefl _ hbv
    have hlt : S.card < T.card := Finset.card_lt_card ⟨hST, fun h' => hbS (h' hbT)⟩
    have := card_le hP hT
    obtain ⟨T', hST', hT'T, hc⟩ : ∃ T', S ⊆ T' ∧ T' ⊆ T ∧ T'.card = S.card + 1 := ⟨insert b S, Finset.subset_insert _ _, Finset.insert_subset hbT hST, Finset.card_insert_of_notMem hbS⟩
    obtain ⟨F, hF, h1, h2⟩ := ih (hP.down T hT T' hT'T) (by omega)
    exact ⟨F, hF, hST'.trans h1, h2⟩

/-- the forms of a vertex separate points -/
theorem sep (hP : SimplePolytope V g h K) {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) {v : E}
    (hv : ∀ a ∈ F, g a v = 0) : v = 0 := by
  have hsp := (indep hP hF).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, Subspace.dual_finrank_eq, hc])
  refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun f => ?_
  have hf : f ∈ Submodule.span ℝ (Set.range fun a : F => g a) := hsp ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, rfl⟩; exact hv a a.2
  · rfl
  · intro a b _ _ ha hb; rw [LinearMap.add_apply, ha, hb, add_zero]
  · intro r a _ ha; rw [LinearMap.smul_apply, ha, smul_zero]

/-- the point of a vertex is unique -/
theorem at_unique (hP : SimplePolytope V g h K) {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) {y z : E}
    (hy : At V g h F y) (hz : At V g h F z) : y = z :=
  sub_eq_zero.1 (sep hP hF hc fun a ha => by rw [map_sub, ((hy.2 a).1 ha).2, ((hz.2 a).1 ha).2, sub_self])

end Core

/-- A finite set is listed by growing values of a real function. -/
theorem enumList {X : Type*} [DecidableEq X] (𝓕 : Finset X) (ψ : X → ℝ) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ 𝓕) ∧ l.Pairwise fun x y => ψ x ≤ ψ y := by
  induction 𝓕 using Finset.induction_on_max_value ψ with
  | empty => exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  | insert a s ha hmax ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    refine ⟨l ++ [a], ?_, fun x => ?_, ?_⟩
    · refine List.Nodup.append h1 (List.nodup_singleton a) fun x hx hx' => ?_
      rw [List.mem_singleton] at hx'
      exact ha ((h2 a).1 (hx' ▸ hx))
    · rw [List.mem_append, List.mem_singleton, h2, Finset.mem_insert, or_comm]
    · refine List.pairwise_append.2 ⟨h3, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      rw [hy]; exact hmax x ((h2 x).1 hx)

structure OwnerDir (V : Finset A) (g : A → Module.Dual ℝ E) (h : A → ℝ) (K : Finset (Finset A)) (R : Finset A) (n : ℕ)
    (φ : Module.Dual ℝ E) : Prop where
  gen : ∀ F ∈ K, ∀ G ∈ K, F.card = Module.finrank ℝ E → G.card = Module.finrank ℝ E → ∀ y z, At V g h F y → At V g h G z →
    φ y = φ z → F = G
  le : ∀ F ∈ K, (F ∩ R).card ≤ n
  own : ∀ S ∈ redK K R, ∃ F ∈ K, F.card = Module.finrank ℝ E ∧ S ⊆ F ∧ (F ∩ R).card = n ∧ ∃ y, At V g h F y ∧
    ∀ G ∈ K, G.card = Module.finrank ℝ E → S ⊆ G → ∀ z, At V g h G z → φ z ≤ φ y

/-- A direction with owners shells the red complex: the red facets, by falling height of the highest vertex on
their faces, are a shelling. -/
theorem owner_shellable [FiniteDimensional ℝ E] {V : Finset A} {g : A → Module.Dual ℝ E} {h : A → ℝ} {K : Finset (Finset A)}
    (hP : SimplePolytope V g h K) {R : Finset A} {n : ℕ} {φ : Module.Dual ℝ E} (hO : OwnerDir V g h K R n φ) :
    PS n (redK K R) := by
  classical
  have hex : ∀ S : Finset A, ∃ (F : Finset A) (y : E), S ∈ redK K R → F ∈ K ∧ F.card = Module.finrank ℝ E ∧ S ⊆ F ∧
      (F ∩ R).card = n ∧ At V g h F y ∧
      ∀ G ∈ K, G.card = Module.finrank ℝ E → S ⊆ G → ∀ z, At V g h G z → φ z ≤ φ y := fun S => by
    by_cases hS : S ∈ redK K R
    · obtain ⟨F, h1, h2, h3, h4, y, h5, h6⟩ := hO.own S hS
      exact ⟨F, y, fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨∅, 0, fun h' => absurd h' hS⟩
  choose T y hT using hex
  have hred : ∀ S ∈ redK K R, T S ∩ R ∈ redK K R ∧ (T S ∩ R).card = n ∧ S ⊆ T S ∩ R := fun S hS => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT S hS
    exact ⟨⟨hP.down _ h1 _ Finset.inter_subset_left, Finset.inter_subset_right⟩, h4, Finset.subset_inter h3 hS.2⟩
  refine ⟨fun S hS => ⟨T S ∩ R, (hred S hS).1, (hred S hS).2.2, (hred S hS).2.1⟩, ?_⟩
  let 𝓕 := K.filter fun S => S ⊆ R ∧ S.card = n
  have hF : ∀ {S}, S ∈ 𝓕 ↔ S ∈ redK K R ∧ S.card = n := fun {S} => by
    show S ∈ K.filter _ ↔ _
    rw [Finset.mem_filter]; exact ⟨fun h' => ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩, fun h' => ⟨h'.1.1, h'.1.2, h'.2⟩⟩
  have hTR : ∀ S ∈ redK K R, S.card = n → T S ∩ R = S := fun S hS hc =>
    (Finset.eq_of_subset_of_card_le (hred S hS).2.2 (by rw [(hred S hS).2.1, hc])).symm
  obtain ⟨l, hl1, hl2, hl3⟩ := enumList 𝓕 fun S => -φ (y S)
  refine ⟨l, hl1, fun F => (hl2 F).trans hF, ?_⟩
  intro a F b hab G hG
  have hFl : F ∈ redK K R ∧ F.card = n := hF.1 ((hl2 F).1 (by rw [hab]; simp))
  have hGl : G ∈ redK K R ∧ G.card = n := hF.1 ((hl2 G).1 (by rw [hab]; exact List.mem_append_left _ hG))
  rw [hab] at hl1 hl3
  have hGF : φ (y F) ≤ φ (y G) := by
    have := (List.pairwise_append.1 hl3).2.2 G hG F (List.mem_cons_self)
    linarith
  have hne : G ≠ F := fun h' => by
    have := (List.nodup_append.1 hl1).2.2 G hG F (List.mem_cons_self)
    exact this h'
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hT F hFl.1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hT G hGl.1
  have hlt : φ (y F) < φ (y G) := lt_of_le_of_ne hGF fun h' => hne (by
    rw [← hTR F hFl.1 hFl.2, ← hTR G hGl.1 hGl.2, hO.gen _ f1 _ g1 f2 g2 _ _ f5 g5 h'])
  -- the coordinates at the vertex of `F`
  let L : E →ₗ[ℝ] (T F → ℝ) := LinearMap.pi fun a => g a
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (T F → ℝ) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, f2]
  have hLi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => sep hP f1 f2 fun c hc => congrFun hv ⟨c, hc⟩
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hLi
  choose e he using fun c : T F => hLs (Pi.single c 1)
  have he' : ∀ c d : T F, g d (e c) = if d = c then 1 else 0 := fun c d => by
    have := congrFun (he c) d
    rwa [Pi.single_apply] at this
  have hsum : y G - y F = ∑ c : T F, (g c (y G - y F)) • e c := hLi (by
    funext d
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single d]
    · show g d (y G - y F) = g d ((g d (y G - y F)) • e d)
      rw [map_smul, he', ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro c _ hcd
      show g d ((g c (y G - y F)) • e c) = 0
      rw [map_smul, he', ite_eq_right (Ne.symm hcd), smul_zero]
    · intro h'; exact absurd (Finset.mem_univ d) h')
  have hpos : 0 < φ (y G - y F) := by rw [map_sub]; linarith
  rw [hsum, map_sum] at hpos
  obtain ⟨c, -, hc⟩ : ∃ c ∈ Finset.univ, 0 < φ ((g (c : T F) (y G - y F)) • e c) := by
    by_contra hc; push Not at hc
    exact absurd hpos (not_lt.2 (Finset.sum_nonpos hc))
  rw [map_smul, smul_eq_mul, map_sub] at hc
  have hcF := (f5.2 c).1 c.2
  have hle := g5.1 c hcF.1
  rw [hcF.2] at hc
  have hec : φ (e c) < 0 := by
    by_contra h'; push Not at h'
    have : (g c (y G) - h c) * φ (e c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h'
    linarith
  have hcG : (c : A) ∉ T G := fun h' => by rw [((g5.2 c).1 h').2, sub_self, zero_mul] at hc; exact lt_irrefl _ hc
  have hen : -e c ≠ 0 := fun h' => by rw [neg_eq_zero.1 h', map_zero] at hec; exact lt_irrefl _ hec
  obtain ⟨t, ht, hQ, d, hdV, hdv, hdt⟩ := step hP f5.1 hen fun d hd hdt => by
    have := he' c ⟨d, (f5.2 d).2 ⟨hd, hdt⟩⟩
    rw [map_neg, this]; split_ifs <;> norm_num
  have hval : ∀ d : T F, g d (y F + t • -e c) = h d - if d = c then t else 0 := fun d => by
    rw [map_add, map_smul, map_neg, he', ((f5.2 d).1 d.2).2]; split_ifs <;> simp [sub_eq_add_neg]
  -- the end of the edge
  let T' := V.filter fun d => g d (y F + t • -e c) = h d
  have hAt : At V g h T' (y F + t • -e c) := ⟨hQ, fun d => Finset.mem_filter⟩
  have hT' : T' ∈ K := (hP.face T').2 ⟨_, hAt⟩
  have hdF : d ∉ T F := fun h' => by
    have := he' c ⟨d, h'⟩
    rw [map_neg, this] at hdv; split_ifs at hdv <;> norm_num at hdv
  have hsub' : (T F).erase c ⊆ T' := fun d hd => by
    obtain ⟨hdc, hdF⟩ := Finset.mem_erase.1 hd
    exact Finset.mem_filter.2 ⟨((f5.2 d).1 hdF).1, by rw [hval ⟨d, hdF⟩, ite_eq_right fun h' => hdc (congrArg Subtype.val h'), sub_zero]⟩
  have hsub : insert d ((T F).erase c) ⊆ T' := Finset.insert_subset (Finset.mem_filter.2 ⟨hdV, hdt⟩) hsub'
  have hcard : (insert d ((T F).erase c)).card = Module.finrank ℝ E := by
    rw [Finset.card_insert_of_notMem fun h' => hdF (Finset.mem_of_mem_erase h'), Finset.card_erase_add_one c.2, f2]
  have hTc : T'.card = Module.finrank ℝ E := le_antisymm (card_le hP hT') (hcard ▸ Finset.card_le_card hsub)
  have hup : φ (y F) < φ (y F + t • -e c) := by
    rw [map_add, map_smul, map_neg, smul_eq_mul]; nlinarith
  -- the facet that is left is red
  have hcR : (c : A) ∈ F := by
    by_contra h'
    have h7 : F ⊆ T' := fun d hd => hsub' (Finset.mem_erase.2 ⟨fun h8 => h' (h8 ▸ hd), f3 hd⟩)
    exact absurd (f6 T' hT' hTc h7 _ hAt) (not_le.2 hup)
  have hE : F.erase c ∈ redK K R := ⟨hP.down _ hFl.1.1 _ (Finset.erase_subset _ _), (Finset.erase_subset _ _).trans hFl.1.2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hT _ hE
  obtain ⟨r1, r2, r3⟩ := hred _ hE
  obtain ⟨H, hHd⟩ : ∃ H, H = T (F.erase c) ∩ R := ⟨_, rfl⟩
  rw [← hHd] at r1 r2 r3
  have hH1 : φ (y F) < φ (y H) := by
    have h7 := e6 T' hT' hTc (fun d hd => hsub' (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hd).1, f3 (Finset.mem_erase.1 hd).2⟩)) _ hAt
    have h8 := (hT H r1).2.2.2.2.2 _ e1 e2 (hHd ▸ Finset.inter_subset_left) _ e5
    linarith
  have hHF : H ≠ F := fun h' => by rw [h'] at hH1; exact lt_irrefl _ hH1
  refine ⟨H, ?_, c, hcR, ?_, ?_⟩
  · have h7 : H ∈ a ++ F :: b := by rw [← hab]; exact (hl2 H).2 (hF.2 ⟨r1, r2⟩)
    rcases List.mem_append.1 h7 with h8 | h8
    · exact h8
    · rcases List.mem_cons.1 h8 with h9 | h9
      · exact absurd h9 hHF
      · have := (List.pairwise_cons.1 (List.pairwise_append.1 hl3).2.1).1 H h9
        linarith
  · intro d hd
    obtain ⟨hdG, hdF'⟩ := Finset.mem_inter.1 hd
    exact Finset.mem_erase.2 ⟨fun h' => hcG (h' ▸ g3 hdG), hdF'⟩
  · ext d
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨h7, h8⟩
      refine Finset.mem_erase.2 ⟨fun h9 => hHF ?_, h8⟩
      have h10 : F ⊆ H := fun x hx => by
        by_cases hxc : x = c
        · rw [hxc, ← h9]; exact h7
        · exact r3 (Finset.mem_erase.2 ⟨hxc, hx⟩)
      exact (Finset.eq_of_subset_of_card_le h10 (by rw [r2, hFl.2])).symm
    · intro h7; exact ⟨r3 h7, Finset.mem_of_mem_erase h7⟩

/-- If each vertex of a simple polytope lies on exactly `n` red facets, then the red complex is pure and
shellable with facets of `n` vertices. -/
theorem split_shellable [FiniteDimensional ℝ E] {V : Finset A} {g : A → Module.Dual ℝ E} {h : A → ℝ} {K : Finset (Finset A)}
    (hP : SimplePolytope V g h K) {R : Finset A} {n : ℕ}
    (hn : ∀ F ∈ K, F.card = Module.finrank ℝ E → (F ∩ R).card = n) : PS n (redK K R) := by
  classical
  have hex : ∀ S : Finset A, ∃ y, S ∈ K → At V g h S y := fun S => by
    by_cases hS : S ∈ K
    · obtain ⟨y, hy⟩ := (hP.face S).1 hS; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' hS⟩
  choose y hy using hex
  let 𝓥 := K.filter fun F => F.card = Module.finrank ℝ E
  have hV : ∀ {F}, F ∈ 𝓥 ↔ F ∈ K ∧ F.card = Module.finrank ℝ E := Finset.mem_filter
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (ι := {p : 𝓥 × 𝓥 // p.1 ≠ p.2}) (fun p => y p.1.1 - y p.1.2)
    fun p h0 => p.2 (Subtype.ext (Finset.ext fun a => by
      rw [((hy _ (hV.1 p.1.1.2).1).2 a), ((hy _ (hV.1 p.1.2.2).1).2 a), sub_eq_zero.1 h0]))
  refine owner_shellable (φ := φ) hP ⟨fun F hF G hG hFc hGc z w hz hw hzw => ?_, fun F hF => ?_, fun S hS => ?_⟩
  · by_contra hne
    apply hφ ⟨(⟨F, hV.2 ⟨hF, hFc⟩⟩, ⟨G, hV.2 ⟨hG, hGc⟩⟩), fun h' => hne (congrArg Subtype.val h')⟩
    show φ (y F - y G) = 0
    rw [at_unique hP hF hFc (hy F hF) hz, at_unique hP hG hGc (hy G hG) hw, map_sub, hzw, sub_self]
  · obtain ⟨G, hG, hFG, hGc⟩ := extend hP hF
    rw [← hn G hG hGc]
    exact Finset.card_le_card (Finset.inter_subset_inter_right hFG)
  · obtain ⟨F0, h1, h2, h3⟩ := extend hP hS.1
    obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (𝓥.filter fun F => S ⊆ F) (fun F => φ (y F)) ⟨F0, Finset.mem_filter.2 ⟨hV.2 ⟨h1, h3⟩, h2⟩⟩
    obtain ⟨hF1, hF2⟩ := Finset.mem_filter.1 hF
    obtain ⟨hF3, hF4⟩ := hV.1 hF1
    refine ⟨F, hF3, hF4, hF2, hn F hF3 hF4, y F, hy F hF3, fun G hG hGc hSG z hz => ?_⟩
    rw [← at_unique hP hG hGc (hy G hG) hz]
    exact hmax G (Finset.mem_filter.2 ⟨hV.2 ⟨hG, hGc⟩, hSG⟩)

/-! ## Examples: the hypotheses hold in a square; the exact count cannot be weakened to "at most" (hexagon) -/

section Examples

set_option maxRecDepth 20000

/-- The forms of the hexagon `x ≤ 2, x + y ≤ 3, y ≤ 2, -x ≤ 2, -x - y ≤ 3, -y ≤ 2`. -/
noncomputable def hexG : Fin 6 → Module.Dual ℝ (ℝ × ℝ) :=
  ![LinearMap.fst ℝ ℝ ℝ, LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ, -LinearMap.fst ℝ ℝ ℝ,
    -(LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ), -LinearMap.snd ℝ ℝ ℝ]

noncomputable def hexH : Fin 6 → ℝ := ![2, 3, 2, 2, 3, 2]

/-- The faces of the hexagon: the empty set, six points, six edges. -/
def hexK : Finset (Finset (Fin 6)) :=
  {∅, {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}}

/-- The nine pairs of sides without a common point. -/
def hexBad : List (Fin 6 × Fin 6) := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)]

theorem hexAll {y : ℝ × ℝ} : (∀ a ∈ (Finset.univ : Finset (Fin 6)), hexG a y ≤ hexH a) ↔
    y.1 ≤ 2 ∧ y.1 + y.2 ≤ 3 ∧ y.2 ≤ 2 ∧ -y.1 ≤ 2 ∧ -(y.1 + y.2) ≤ 3 ∧ -y.2 ≤ 2 := by
  simp [Fin.forall_fin_succ, hexG, hexH]

theorem hex_simple : SimplePolytope Finset.univ hexG hexH hexK where
  down := by unfold hexK; decide
  bdd := fun f => by
    refine ⟨2 * |f (1, 0)| + 2 * |f (0, 1)|, fun y hy => ?_⟩
    obtain ⟨h1, -, h2, h3, -, h4⟩ := hexAll.1 hy
    have h5 : f y = y.1 * f (1, 0) + y.2 * f (0, 1) := by
      have : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h6 : y.1 * f (1, 0) ≤ 2 * |f (1, 0)| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, h1⟩) (abs_nonneg _))
    have h7 : y.2 * f (0, 1) ≤ 2 * |f (0, 1)| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, h2⟩) (abs_nonneg _))
    linarith
  face := fun S => by
    constructor
    · intro hS
      have hpt : ∀ y : ℝ × ℝ, (y.1 ≤ 2 ∧ y.1 + y.2 ≤ 3 ∧ y.2 ≤ 2 ∧ -y.1 ≤ 2 ∧ -(y.1 + y.2) ≤ 3 ∧ -y.2 ≤ 2) →
          (∀ a, a ∈ S ↔ hexG a y = hexH a) → ∃ y, At Finset.univ hexG hexH S y := fun y h1 h2 =>
        ⟨y, hexAll.2 h1, fun a => (h2 a).trans ⟨fun h => ⟨Finset.mem_univ a, h⟩, fun h => h.2⟩⟩
      simp only [hexK, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpt (0, 0) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH])
      · exact hpt (2, 0) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (3/2, 3/2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (0, 2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (-2, 0) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (-3/2, -3/2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (0, -2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (2, 1) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (1, 2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (-2, 2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (-2, -1) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (-1, -2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
      · exact hpt (2, -2) (by norm_num) (by simp [Fin.forall_fin_succ, hexG, hexH]; norm_num)
    · rintro ⟨y, hy, hS⟩
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexAll.1 hy
      have t0 : (0 : Fin 6) ∈ S → y.1 = 2 := fun h => by simpa [hexG, hexH] using ((hS 0).1 h).2
      have t1 : (1 : Fin 6) ∈ S → y.1 + y.2 = 3 := fun h => by simpa [hexG, hexH] using ((hS 1).1 h).2
      have t2 : (2 : Fin 6) ∈ S → y.2 = 2 := fun h => by simpa [hexG, hexH] using ((hS 2).1 h).2
      have t3 : (3 : Fin 6) ∈ S → -y.1 = 2 := fun h => by simpa [hexG, hexH] using ((hS 3).1 h).2
      have t4 : (4 : Fin 6) ∈ S → -(y.1 + y.2) = 3 := fun h => by
        have := ((hS 4).1 h).2; simp [hexG, hexH] at this; linarith
      have t5 : (5 : Fin 6) ∈ S → -y.2 = 2 := fun h => by simpa [hexG, hexH] using ((hS 5).1 h).2
      have key : ∀ S : Finset (Fin 6), (∃ p ∈ hexBad, p.1 ∈ S ∧ p.2 ∈ S) ∨ S ∈ hexK := by unfold hexK hexBad; decide
      refine (key S).resolve_left ?_
      rintro ⟨p, hp, h⟩
      simp only [hexBad, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := t0 h.1; have := t2 h.2; linarith
      · have := t0 h.1; have := t3 h.2; linarith
      · have := t0 h.1; have := t4 h.2; linarith
      · have := t1 h.1; have := t3 h.2; linarith
      · have := t1 h.1; have := t4 h.2; linarith
      · have := t1 h.1; have := t5 h.2; linarith
      · have := t2 h.1; have := t4 h.2; linarith
      · have := t2 h.1; have := t5 h.2; linarith
      · have := t3 h.1; have := t5 h.2; linarith

theorem hexDim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp

/-- every second side of the hexagon red. Each vertex has exactly one red side, and the rule gives three points. -/
theorem hex_example : PS 1 (redK hexK {0, 2, 4}) :=
  split_shellable hex_simple (by rw [hexDim]; unfold hexK; decide)

/-- the sides 0, 1, 3, 4 red. Each vertex has at most two red sides, but not each exactly two, and the red
complex (two disjoint edges, the label window of the refutation of (T)) is not shellable. So "exactly" is needed. -/
theorem hex_plant : (∀ F ∈ hexK, (F ∩ {0, 1, 3, 4}).card ≤ 2) ∧ ¬ PS 2 (redK hexK {0, 1, 3, 4}) := by
  refine ⟨by unfold hexK; decide, ?_⟩
  rintro ⟨-, l, hnd, hl, hsh⟩
  have hmem : ∀ F, F ∈ l ↔ F = {0, 1} ∨ F = {3, 4} := fun F => by
    rw [hl]
    have : ∀ F : Finset (Fin 6), ((F ∈ hexK ∧ F ⊆ {0, 1, 3, 4}) ∧ F.card = 2) ↔ (F = {0, 1} ∨ F = {3, 4}) := by unfold hexK; decide
    exact this F
  have key : ∀ x y : Finset (Fin 6), (x = {0, 1} ∨ x = {3, 4}) → (y = {0, 1} ∨ y = {3, 4}) → ∀ z ∈ y, x ∩ y ≠ y.erase z := by decide
  cases l with
  | nil => exact absurd ((hmem {0, 1}).2 (Or.inl rfl)) (List.not_mem_nil)
  | cons x l =>
    obtain ⟨y, hy, hyx⟩ : ∃ y, (y = {0, 1} ∨ y = {3, 4}) ∧ y ≠ x := by
      rcases (hmem x).1 (List.mem_cons_self) with rfl | rfl
      · exact ⟨{3, 4}, Or.inr rfl, by decide⟩
      · exact ⟨{0, 1}, Or.inl rfl, by decide⟩
    have hyl : y ∈ l := by
      rcases List.mem_cons.1 ((hmem y).2 hy) with h | h
      · exact absurd h hyx
      · exact h
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hyl
    obtain ⟨H, hH, z, hz, -, h2⟩ := hsh (x :: p) y q rfl x (List.mem_cons_self)
    have hHl : H ∈ x :: (p ++ y :: q) := by
      rcases List.mem_cons.1 hH with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
    exact key H y ((hmem H).1 hHl) hy z hz h2

end Examples

end OwnerShell

/-! ## Part 3 (new). Split fans, their symmetries and their flats; the replacement theorem -/

namespace OwnerShell

variable {A : Type*} [DecidableEq A]

section Edge

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {K : Finset (Finset A)} {V : Finset A} {g : A → Module.Dual ℝ E} {h : A → ℝ}

/-- The edges at a vertex `F`: for each `c` in `F` there is an edge that leaves the facet `c`, and it ends at a vertex. -/
theorem edges (hP : SimplePolytope V g h K) {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) {y : E}
    (hy : At V g h F y) : ∃ e : F → E, (∀ c d : F, g d (e c) = if d = c then 1 else 0) ∧
      ∀ c : F, ∃ t : ℝ, 0 < t ∧ ∃ T ∈ K, T.card = Module.finrank ℝ E ∧ At V g h T (y + t • -e c) := by
  classical
  let L : E →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun a => g a
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (F → ℝ) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hc]
  have hLi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => sep hP hF hc fun c hc => congrFun hv ⟨c, hc⟩
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hLi
  choose e he using fun c : F => hLs (Pi.single c 1)
  have he' : ∀ c d : F, g d (e c) = if d = c then 1 else 0 := fun c d => by
    have := congrFun (he c) d
    rwa [Pi.single_apply] at this
  refine ⟨e, he', fun c => ?_⟩
  have hen : -e c ≠ 0 := fun h' => by
    have h1 := he' c c
    rw [neg_eq_zero.1 h', map_zero] at h1; simp at h1
  obtain ⟨t, ht, hQ, d, hdV, hdv, hdt⟩ := step hP hy.1 hen fun d hd hdt => by
    have := he' c ⟨d, (hy.2 d).2 ⟨hd, hdt⟩⟩
    rw [map_neg, this]; split_ifs <;> norm_num
  have hval : ∀ d : F, g d (y + t • -e c) = h d - if d = c then t else 0 := fun d => by
    rw [map_add, map_smul, map_neg, he', ((hy.2 d).1 d.2).2]; split_ifs <;> simp [sub_eq_add_neg]
  let T' := V.filter fun d => g d (y + t • -e c) = h d
  have hAt : At V g h T' (y + t • -e c) := ⟨hQ, fun d => Finset.mem_filter⟩
  have hT' : T' ∈ K := (hP.face T').2 ⟨_, hAt⟩
  have hdF : d ∉ F := fun h' => by
    have := he' c ⟨d, h'⟩
    rw [map_neg, this] at hdv; split_ifs at hdv <;> norm_num at hdv
  have hsub : insert d (F.erase c) ⊆ T' := Finset.insert_subset (Finset.mem_filter.2 ⟨hdV, hdt⟩) fun d hd => by
    obtain ⟨hdc, hdF⟩ := Finset.mem_erase.1 hd
    exact Finset.mem_filter.2 ⟨((hy.2 d).1 hdF).1, by rw [hval ⟨d, hdF⟩, ite_eq_right fun h' => hdc (congrArg Subtype.val h'), sub_zero]⟩
  have hcard : (insert d (F.erase c)).card = Module.finrank ℝ E := by
    rw [Finset.card_insert_of_notMem fun h' => hdF (Finset.mem_of_mem_erase h'), Finset.card_erase_add_one c.2, hc]
  exact ⟨t, ht, T', hT', le_antisymm (card_le hP hT') (hcard ▸ Finset.card_le_card hsub), hAt⟩

end Edge

/-! ### Fans: the inequalities are `y (x a) ≤ h a` for rays `x a` of a space `V` -/

section Fan

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {I : Finset A} {x : A → V} {h : A → ℝ}
  {K : Finset (Finset A)}

/-- The linear form `y ↦ y (x a)` on the dual space. -/
def ev (x : A → V) (a : A) : Module.Dual ℝ (Module.Dual ℝ V) := Module.Dual.eval ℝ V (x a)

theorem ev_apply (x : A → V) (a : A) (y : Module.Dual ℝ V) : ev x a y = y (x a) := rfl

/-- `K` is the complex of the cones of a complete regular simplicial fan with the rays `x a`, `a` in `I`, and the heights `h`: the
normal fan of the polytope `{y | y (x a) ≤ h a}`. -/
abbrev FanPolytope (I : Finset A) (x : A → V) (h : A → ℝ) (K : Finset (Finset A)) : Prop := SimplePolytope I (ev x) h K

/-- The cones cover the space: each point is a positive combination of the rays of a cone. -/
theorem complete (hP : FanPolytope I x h K) (he : ∅ ∈ K) (p : V) :
    ∃ S ∈ K, ∃ c : A → ℝ, (∀ a ∈ S, 0 < c a) ∧ p = ∑ a ∈ S, c a • x a := by
  classical
  have hex : ∀ S : Finset A, ∃ y : Module.Dual ℝ V, S ∈ K → At I (ev x) h S y := fun S => by
    by_cases hS : S ∈ K
    · obtain ⟨y, hy⟩ := (hP.face S).1 hS; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' hS⟩
  choose y hy using hex
  let 𝓥 := K.filter fun F => F.card = Module.finrank ℝ (Module.Dual ℝ V)
  have hV : ∀ {F}, F ∈ 𝓥 ↔ F ∈ K ∧ F.card = Module.finrank ℝ (Module.Dual ℝ V) := Finset.mem_filter
  obtain ⟨F0, h1, -, h3⟩ := extend hP he
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image 𝓥 (fun F => y F p) ⟨F0, hV.2 ⟨h1, h3⟩⟩
  obtain ⟨hFK, hFc⟩ := hV.1 hF
  obtain ⟨e, he1, he2⟩ := edges hP hFK hFc (hy F hFK)
  have hnn : ∀ c : F, 0 ≤ e c p := fun c => by
    obtain ⟨t, ht, T, hT, hTc, hAt⟩ := he2 c
    have h4 := hmax T (hV.2 ⟨hT, hTc⟩)
    rw [at_unique hP hT hTc (hy T hT) hAt] at h4
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at h4
    by_contra hneg; push Not at hneg
    nlinarith
  have hp : p = ∑ c : F, e c p • x c := by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
    have hf : f - ∑ c : F, f (x c) • e c = 0 := sep hP hFK hFc fun a ha => by
      rw [ev_apply, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_eq_single ⟨a, ha⟩]
      · have := he1 ⟨a, ha⟩ ⟨a, ha⟩
        rw [ev_apply, ite_eq_left rfl] at this
        rw [LinearMap.smul_apply, this, smul_eq_mul, mul_one, sub_self]
      · intro c _ hca
        have := he1 c ⟨a, ha⟩
        rw [ev_apply, ite_eq_right (Ne.symm hca)] at this
        rw [LinearMap.smul_apply, this, smul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have h5 : f p = ∑ c : F, f (x c) * e c p := by
      conv_lhs => rw [sub_eq_zero.1 hf]
      simp [LinearMap.sum_apply]
    rw [map_sub, map_sum, h5, sub_eq_zero]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let c' : A → ℝ := fun a => if ha : a ∈ F then e ⟨a, ha⟩ p else 0
  have hc' : ∀ c : F, c' c = e c p := fun c => dif_pos c.2
  refine ⟨F.filter fun a => 0 < c' a, hP.down F hFK _ (Finset.filter_subset _ _), c', fun a ha => (Finset.mem_filter.1 ha).2, ?_⟩
  have h6 : ∑ c : F, e c p • x c = ∑ a ∈ F, c' a • x a := by
    rw [← Finset.sum_coe_sort F fun a => c' a • x a]
    exact Finset.sum_congr rfl fun c _ => by rw [hc']
  rw [hp, h6]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_).symm
  have h7 : c' a = 0 := by
    have h8 : ¬ 0 < c' a := fun h' => hna (Finset.mem_filter.2 ⟨ha, h'⟩)
    have h9 : 0 ≤ c' a := by rw [hc' ⟨a, ha⟩]; exact hnn _
    exact le_antisymm (not_lt.1 h8) h9
  rw [h7, zero_smul]

/-- The value at a combination of the rays of the face where `y` is tight. -/
theorem val_tight {S : Finset A} {y : Module.Dual ℝ V} (hy : At I (ev x) h S y) (c : A → ℝ) :
    y (∑ a ∈ S, c a • x a) = ∑ a ∈ S, c a * h a := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun a ha => by
    have : y (x a) = h a := ((hy.2 a).1 ha).2
    rw [map_smul, smul_eq_mul, this]

/-- A cone of the fan is found from each of its inner points. -/
theorem carrier_unique (hP : FanPolytope I x h K) {S T : Finset A} (hS : S ∈ K) (hT : T ∈ K) {c d : A → ℝ}
    (hc : ∀ a ∈ S, 0 < c a) (hd : ∀ a ∈ T, 0 < d a) (hp : ∑ a ∈ S, c a • x a = ∑ a ∈ T, d a • x a) : S = T := by
  have half : ∀ {S T : Finset A}, S ∈ K → T ∈ K → ∀ {c d : A → ℝ}, (∀ a ∈ S, 0 < c a) → (∀ a ∈ T, 0 < d a) →
      ∑ a ∈ S, c a • x a = ∑ a ∈ T, d a • x a → T ⊆ S := by
    intro S T hS hT c d hc hd hp b hb
    obtain ⟨y, hy⟩ := (hP.face S).1 hS
    obtain ⟨z, hz⟩ := (hP.face T).1 hT
    have h1 := val_tight hy c
    have h2 := val_tight hz d
    have h3 : z (∑ a ∈ S, c a • x a) ≤ ∑ a ∈ S, c a * h a := by
      rw [map_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hz.1 a ((hy.2 a).1 ha).1) (hc a ha).le
    have h4 : y (∑ a ∈ T, d a • x a) = ∑ a ∈ T, d a * y (x a) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    have h5 : ∀ a ∈ T, d a * y (x a) ≤ d a * h a := fun a ha =>
      mul_le_mul_of_nonneg_left (hy.1 a ((hz.2 a).1 ha).1) (hd a ha).le
    have h6 : ∑ a ∈ T, d a * y (x a) = ∑ a ∈ T, d a * h a := by
      refine le_antisymm (Finset.sum_le_sum h5) ?_
      rw [← h4, ← hp, h1, ← h2, ← hp]; exact h3
    have h7 := (Finset.sum_eq_sum_iff_of_le h5).1 h6 b hb
    exact (hy.2 b).2 ⟨((hz.2 b).1 hb).1, mul_left_cancel₀ (hd b hb).ne' h7⟩
  exact Finset.Subset.antisymm (half hT hS hd hc hp.symm) (half hS hT hc hd hp)

/-- A symmetry of the fan: a map `σ` of the rays and a linear map `φ` with `x (σ a) = φ (x a)`. -/
structure IsSym (x : A → V) (K : Finset (Finset A)) (s : (A → A) × (V →ₗ[ℝ] V)) : Prop where
  ray : ∀ a, x (s.1 a) = s.2 (x a)
  inj : Function.Injective s.1
  cone : ∀ S ∈ K, S.image s.1 ∈ K

/-- The common fixed space of a set of symmetries. -/
def fixSub (𝓢 : Set ((A → A) × (V →ₗ[ℝ] V))) : Submodule ℝ V where
  carrier := {p | ∀ s ∈ 𝓢, s.2 p = p}
  add_mem' := fun ha hb s hs => by rw [map_add, ha s hs, hb s hs]
  zero_mem' := fun s _ => map_zero _
  smul_mem' := fun c _ ha s hs => by rw [map_smul, ha s hs]

/-- Balanced symmetries: a cone that a symmetry maps to itself is fixed ray by ray. Then the cones with all rays in the fixed space
cover the fixed space. -/
theorem cover (hP : FanPolytope I x h K) (he : ∅ ∈ K) {𝓢 : Set ((A → A) × (V →ₗ[ℝ] V))} (hs : ∀ s ∈ 𝓢, IsSym x K s)
    (hb : ∀ s ∈ 𝓢, ∀ S ∈ K, S.image s.1 = S → ∀ a ∈ S, s.1 a = a) {p : V} (hp : p ∈ fixSub 𝓢) :
    ∃ S ∈ K, (∀ a ∈ S, x a ∈ fixSub 𝓢) ∧ ∃ c : A → ℝ, (∀ a ∈ S, 0 < c a) ∧ p = ∑ a ∈ S, c a • x a := by
  obtain ⟨S, hS, c, hc, hpS⟩ := complete hP he p
  refine ⟨S, hS, fun a ha s hsS => ?_, c, hc, hpS⟩
  obtain ⟨h1, h2, h3⟩ := hs s hsS
  have h4 : ∑ a ∈ S, c a • x a = ∑ b ∈ S.image s.1, Function.extend s.1 c (fun _ => 1) b • x b := by
    rw [Finset.sum_image fun a _ b _ hab => h2 hab, ← hpS]
    conv_lhs => rw [← hp s hsS, hpS, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, h1, h2.extend_apply]
  have h5 : S = S.image s.1 := carrier_unique hP hS (h3 S hS) hc (fun b hb' => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'
    rw [h2.extend_apply]; exact hc a ha) h4
  rw [← h1, hb s hsS S hS h5.symm a ha]

/-- The fan in a subspace `U` that is covered by the cones with all rays in `U`. -/
theorem restrict_fan (hP : FanPolytope I x h K) (U : Submodule ℝ V) [DecidablePred fun a => x a ∈ U]
    (hcov : ∀ p ∈ U, ∃ S ∈ K, (∀ a ∈ S, x a ∈ U) ∧ ∃ c : A → ℝ, (∀ a ∈ S, 0 < c a) ∧ p = ∑ a ∈ S, c a • x a)
    (π : V →ₗ[ℝ] U) (hπ : ∀ p : U, π p = p) :
    FanPolytope (I.filter fun a => x a ∈ U) (fun a => π (x a)) h (K.filter fun S => ∀ a ∈ S, x a ∈ U) where
  down := fun S hS T hT => by
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨hP.down S hS.1 T hT, fun a ha => hS.2 a (hT ha)⟩
  bdd := fun f => by
    obtain ⟨u, rfl⟩ := (Module.evalEquiv ℝ U).surjective f
    obtain ⟨S, hS, hSU, c, hc, hu⟩ := hcov u u.2
    obtain ⟨z, hz⟩ := (hP.face S).1 hS
    refine ⟨∑ a ∈ S, c a * h a, fun y hy => ?_⟩
    have h1 : (u : U) = ∑ a ∈ S, c a • π (x a) := by
      have := congrArg π hu
      rw [hπ, map_sum] at this
      rw [this]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    show y u ≤ _
    rw [h1, map_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hy a (Finset.mem_filter.2 ⟨((hz.2 a).1 ha).1, hSU a ha⟩)) (hc a ha).le
  face := fun S => by
    have hπ' : ∀ a, x a ∈ U → ((π (x a) : U) : V) = x a := fun a ha => congrArg Subtype.val (hπ ⟨x a, ha⟩)
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hS, hSU⟩
      obtain ⟨y, hy⟩ := (hP.face S).1 hS
      have hv : ∀ a, x a ∈ U → ev (fun a => π (x a)) a (y ∘ₗ U.subtype) = ev x a y := fun a ha => by
        show y ((π (x a) : U) : V) = y (x a)
        rw [hπ' a ha]
      refine ⟨y ∘ₗ U.subtype, fun a ha => ?_, fun a => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
        rw [hv a h2]; exact hy.1 a h1
      · rw [Finset.mem_filter]
        constructor
        · intro ha
          have h1 := (hy.2 a).1 ha
          exact ⟨⟨h1.1, hSU a ha⟩, by rw [hv a (hSU a ha)]; exact h1.2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rw [hv a h2] at h3; exact (hy.2 a).2 ⟨h1, h3⟩
    · rintro ⟨y, hy1, hy2⟩
      have hSU : ∀ a ∈ S, x a ∈ U := fun a ha => (Finset.mem_filter.1 ((hy2 a).1 ha).1).2
      have hSI : ∀ a ∈ S, a ∈ I := fun a ha => (Finset.mem_filter.1 ((hy2 a).1 ha).1).1
      refine ⟨?_, hSU⟩
      obtain ⟨T, hT, hTU, c, hc, hp⟩ := hcov (∑ a ∈ S, x a) (U.sum_mem hSU)
      obtain ⟨z, hz⟩ := (hP.face T).1 hT
      have h1 : z (∑ a ∈ S, x a) = ∑ a ∈ T, c a * h a := by rw [hp]; exact val_tight hz c
      have h2 : ∑ a ∈ S, π (x a) = ∑ a ∈ T, c a • π (x a) := by
        have := congrArg π hp
        rw [map_sum, map_sum] at this
        rw [this]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
      have h3 : ∑ a ∈ S, h a ≤ ∑ a ∈ T, c a * h a := by
        have h4 : y (∑ a ∈ S, π (x a)) = ∑ a ∈ S, h a := by
          rw [map_sum]; exact Finset.sum_congr rfl fun a ha => ((hy2 a).1 ha).2
        rw [← h4, h2, map_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hy1 a (Finset.mem_filter.2 ⟨((hz.2 a).1 ha).1, hTU a ha⟩)) (hc a ha).le
      have h5 : ∀ a ∈ S, z (x a) ≤ h a := fun a ha => hz.1 a (hSI a ha)
      have h6 : ∑ a ∈ S, z (x a) = ∑ a ∈ S, h a := by
        refine le_antisymm (Finset.sum_le_sum h5) ?_
        rw [← map_sum, h1]; exact h3
      have h7 := (Finset.sum_eq_sum_iff_of_le h5).1 h6
      exact hP.down T hT S fun a ha => (hz.2 a).2 ⟨hSI a ha, h7 a ha⟩

open Classical in
/-- A complete regular fan; `U` = a subspace that is covered by the cones with all rays in `U`. If each cone in `U` has at
most `r` red rays and at most `dim U - r` blue rays, then the red complex in `U` is pure and shellable with facets of `r` vertices. -/
theorem flat_shellable (hP : FanPolytope I x h K) (U : Submodule ℝ V)
    (hcov : ∀ p ∈ U, ∃ S ∈ K, (∀ a ∈ S, x a ∈ U) ∧ ∃ c : A → ℝ, (∀ a ∈ S, 0 < c a) ∧ p = ∑ a ∈ S, c a • x a)
    (R : Finset A) (r : ℕ) (hred : ∀ S ∈ K, (∀ a ∈ S, x a ∈ U) → (S ∩ R).card ≤ r)
    (hblue : ∀ S ∈ K, (∀ a ∈ S, x a ∈ U) → (S \ R).card + r ≤ Module.finrank ℝ U) :
    PS r {S | S ∈ redK K R ∧ ∀ a ∈ S, x a ∈ U} := by
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hQ := restrict_fan hP U hcov π fun p => LinearMap.congr_fun hπ p
  have := split_shellable hQ (R := R) (n := r) fun F hF hFc => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hF
    rw [Subspace.dual_finrank_eq] at hFc
    have h3 := hred F h1 h2
    have h4 := hblue F h1 h2
    have h5 := Finset.card_inter_add_card_sdiff F R
    omega
  convert this using 1
  ext S
  simp only [redK, Set.mem_setOf_eq, Finset.mem_filter]
  tauto

end Fan

/-! ### Example: the hypotheses of `SplitFan` hold together (three points in a complex line, red and blue rays alternate) -/

section Example

/-- The rays of the hexagon fan. -/
def hexX : Fin 6 → ℝ × ℝ := ![(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]

/-- The dual of the plane is the plane. -/
noncomputable def dualPlane : Module.Dual ℝ (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun y := (y (1, 0), y (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_eval (y : Module.Dual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) : y p = p.1 * y (1, 0) + p.2 * y (0, 1) := by
  have : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem dualPlane_bij : Function.Bijective dualPlane := by
  constructor
  · intro y z hyz
    have h1 : y (1, 0) = z (1, 0) := congrArg Prod.fst hyz
    have h2 : y (0, 1) = z (0, 1) := congrArg Prod.snd hyz
    exact LinearMap.ext fun p => by rw [dual_eval y, dual_eval z, h1, h2]
  · intro p
    refine ⟨p.1 • LinearMap.fst ℝ ℝ ℝ + p.2 • LinearMap.snd ℝ ℝ ℝ, ?_⟩
    ext <;> simp [dualPlane]

theorem ev_hex (a : Fin 6) (y : Module.Dual ℝ (ℝ × ℝ)) : ev hexX a y = hexG a (dualPlane y) := by
  rw [ev_apply, dual_eval]
  fin_cases a <;> simp [hexX, hexG, dualPlane] <;> ring

theorem hex_fan : FanPolytope Finset.univ hexX hexH hexK where
  down := hex_simple.down
  bdd := fun f => by
    let e := LinearEquiv.ofBijective dualPlane dualPlane_bij
    obtain ⟨C, hC⟩ := hex_simple.bdd (f ∘ₗ e.symm.toLinearMap)
    refine ⟨C, fun y hy => ?_⟩
    have := hC (dualPlane y) fun a ha => by rw [← ev_hex]; exact hy a ha
    rwa [LinearMap.comp_apply, show e.symm.toLinearMap (dualPlane y) = y from e.symm_apply_apply y] at this
  face := fun S => by
    rw [hex_simple.face S]
    constructor
    · rintro ⟨p, h1, h2⟩
      obtain ⟨y, rfl⟩ := dualPlane_bij.2 p
      exact ⟨y, fun a ha => by rw [ev_hex]; exact h1 a ha, fun a => by rw [ev_hex]; exact h2 a⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨dualPlane y, fun a ha => by rw [← ev_hex]; exact h1 a ha, fun a => by rw [← ev_hex]; exact h2 a⟩

/-- The rotation of order 3. -/
noncomputable def rot3 : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (-p.2, p.1 - p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp; ring

theorem rot3_sym : IsSym hexX hexK (fun a => a + 2, rot3) where
  ray := fun a => by fin_cases a <;> simp [hexX, rot3]
  inj := fun a b h => by simpa using h
  cone := by unfold hexK; decide

theorem rot3_fix {p : ℝ × ℝ} (h : rot3 p = p) : p = 0 := by
  have h1 : -p.2 = p.1 := congrArg Prod.fst h
  have h2 : p.1 - p.2 = p.2 := congrArg Prod.snd h
  ext <;> simp <;> linarith

end Example

end OwnerShell

/-! ### The replacement theorem -/

namespace SlantClass

open OwnerShell

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- There is a complete
regular simplicial fan `K'` in a real space `V`, with red and blue rays, and for each flat `X` that holds `ρ` a subspace `U X`, such that
`red`: the red cones are the faces of the base window;
`cov`: `U X` is covered by the cones with all rays in `U X` (`cover`: this holds for the fixed space of balanced symmetries);
`flat`: an atom `a` of the base window is in `X` if and only if its ray is in `U X`;
`blue`: a cone in `U X` has at most `dim (U X) - (dim X - |ρ|)` blue rays. -/
structure SplitFan {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] (K : Set (Finset α)) (lab : α → β) (v : α → E)
    (Fl : Set (Submodule 𝕜 E)) (ρ : Finset α) (B : Set β) (V : Type) [AddCommGroup V] [Module ℝ V] where
  I : Finset α
  x : α → V
  h : α → ℝ
  K' : Finset (Finset α)
  R : Finset α
  U : Submodule 𝕜 E → Submodule ℝ V
  poly : FanPolytope I x h K'
  red : redK K' R = win K lab ρ B
  cov : ∀ X ∈ Fl, (∀ a ∈ ρ, v a ∈ X) → ∀ p ∈ U X, ∃ S ∈ K', (∀ a ∈ S, x a ∈ U X) ∧
    ∃ c : α → ℝ, (∀ a ∈ S, 0 < c a) ∧ p = ∑ a ∈ S, c a • x a
  flat : ∀ X ∈ Fl, (∀ a ∈ ρ, v a ∈ X) → ∀ a, {a} ∈ win K lab ρ B → (v a ∈ X ↔ x a ∈ U X)
  blue : ∀ X ∈ Fl, (∀ a ∈ ρ, v a ∈ X) → ∀ S ∈ K', (∀ a ∈ S, x a ∈ U X) →
    (S \ R).card + Module.finrank 𝕜 X ≤ Module.finrank ℝ (U X) + ρ.card

/-- The base window with a split fan is pure and shellable on each flat. -/
theorem SplitFan.flat_base {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E] {K : Set (Finset α)}
    {lab : α → β} {v : α → E} {Fl : Set (Submodule 𝕜 E)} {ρ : Finset α} {B : Set β} {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hdown : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (indep : ∀ s ∈ K, LinearIndependent 𝕜 fun a : s => v a)
    (D : SplitFan K lab v Fl ρ B V) {X : Submodule 𝕜 E} (hX : X ∈ Fl) (hρ : ρ ∈ K) (hρX : ∀ a ∈ ρ, v a ∈ X) {m : ℕ}
    (hm : ρ.card + m = Module.finrank 𝕜 X) :
    PureN m (win {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} lab ρ B) ∧ Shellable m (win {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} lab ρ B) := by
  have he : ∅ ∈ redK D.K' D.R := by
    rw [D.red]; exact ⟨Finset.disjoint_empty_left _, by simpa using hρ, by simp⟩
  have hone : ∀ S ∈ redK D.K' D.R, ∀ a ∈ S, {a} ∈ win K lab ρ B := fun S hS a ha => by
    rw [← D.red]
    exact ⟨D.poly.down S hS.1 _ (Finset.singleton_subset_iff.2 ha), Finset.singleton_subset_iff.2 (hS.2 ha)⟩
  have hred : ∀ S ∈ D.K', (∀ a ∈ S, D.x a ∈ D.U X) → (S ∩ D.R).card ≤ m := fun S hS hSU => by
    have h1 : S ∩ D.R ∈ redK D.K' D.R := ⟨D.poly.down S hS _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    have h2 : S ∩ D.R ∈ win K lab ρ B := D.red ▸ h1
    have h3 : ∀ a ∈ (S ∩ D.R) ∪ ρ, v a ∈ X := fun a ha => by
      rcases Finset.mem_union.1 ha with h | h
      · exact (D.flat X hX hρX a (hone _ h1 a h)).2 (hSU a (Finset.mem_inter.1 h).1)
      · exact hρX a h
    have h4 : LinearIndependent 𝕜 fun a : ((S ∩ D.R) ∪ ρ : Finset α) => (⟨v a, h3 a a.2⟩ : X) :=
      LinearIndependent.of_comp X.subtype (by simpa [Function.comp_def] using indep _ h2.2.1)
    have h5 : ((S ∩ D.R) ∪ ρ).card ≤ Module.finrank 𝕜 X := by simpa using h4.fintype_card_le_finrank
    rw [Finset.card_union_of_disjoint h2.1] at h5
    omega
  have hblue : ∀ S ∈ D.K', (∀ a ∈ S, D.x a ∈ D.U X) → (S \ D.R).card + m ≤ Module.finrank ℝ (D.U X) :=
    fun S hS hSU => by
      have := D.blue X hX hρX S hS hSU
      omega
  have key := flat_shellable D.poly (D.U X) (D.cov X hX hρX) D.R m hred hblue
  have hset : {S | S ∈ redK D.K' D.R ∧ ∀ a ∈ S, D.x a ∈ D.U X} = win {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} lab ρ B := by
    ext S
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : S ∈ win K lab ρ B := D.red ▸ h1
      refine ⟨h3.1, ⟨h3.2.1, fun a ha => ?_⟩, h3.2.2⟩
      rcases Finset.mem_union.1 ha with h | h
      · exact (D.flat X hX hρX a (hone S h1 a h)).2 (h2 a h)
      · exact hρX a h
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      have h5 : S ∈ redK D.K' D.R := by rw [D.red]; exact ⟨h1, h2, h4⟩
      exact ⟨h5, fun a ha => (D.flat X hX hρX a (hone S h5 a ha)).1 (h3 a (Finset.mem_union_left _ ha))⟩
  rw [hset] at key
  exact key

/-- One slant system of the maximal row and one split fan for each of its base windows: then the row of each
flat `X` is pure with facets of `dim X` atoms, and shellable. -/
theorem slant_split [Finite α] [Finite β] {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    {K : Set (Finset α)} {lab : α → β} {n : ℕ} (hK : Labelled K lab n) (he : ∅ ∈ K) (M : SlantSystem K lab) (v : α → E)
    (Fl : Set (Submodule 𝕜 E)) (indep : ∀ s ∈ K, LinearIndependent 𝕜 fun a : s => v a)
    (hB : ∀ ρ ∈ K, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V),
      Nonempty (SplitFan K lab v Fl ρ (M.B (ρ.image lab)) V)) :
    ∀ X ∈ Fl, PureN (Module.finrank 𝕜 X) {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} ∧
      Shellable (Module.finrank 𝕜 X) {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} := by
  refine slant_flats hK he M v Fl indep fun X hX ρ hρ m hm => ?_
  obtain ⟨V, _, _, _, ⟨D⟩⟩ := hB ρ hρ.1
  exact D.flat_base hK.down indep hX hρ.1 hρ.2 hm

/-! ### Example, continued: `SplitFan` for three points in a complex line, with the flats `E` and `0` -/

/-- Three points: the atoms 0, 2, 4. -/
def triK : Set (Finset (Fin 6)) := {s | s = ∅ ∨ s = {0} ∨ s = {2} ∨ s = {4}}

open Classical in
/-- All hypotheses of `SplitFan` hold together: atoms `1` (three names) in the complex line, one label, base = the label, flats `⊤`
(no symmetry) and `⊥` (the rotation of order 3). -/
theorem split_fan_example : Nonempty (SplitFan (𝕜 := ℂ) (E := ℂ) triK (fun _ => (0 : Fin 1)) (fun _ => (1 : ℂ)) {⊤, ⊥} ∅
    Set.univ (ℝ × ℝ)) := by
  have hne : ¬ ((⊤ : Submodule ℂ ℂ) = ⊥) := top_ne_bot
  let G : Submodule ℂ ℂ → Set ((Fin 6 → Fin 6) × (ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) := fun X => if X = ⊤ then ∅ else {(fun a => a + 2, rot3)}
  have hG1 : G ⊤ = ∅ := ite_eq_left rfl
  have hG2 : G ⊥ = {(fun a => a + 2, rot3)} := ite_eq_right (Ne.symm hne)
  have hU1 : fixSub (G ⊤) = ⊤ := by rw [hG1]; ext p; simp [fixSub]
  have hU2 : fixSub (G ⊥) = ⊥ := by
    rw [hG2, eq_bot_iff]
    intro p hp
    exact (Submodule.mem_bot ℝ).2 (rot3_fix (hp _ rfl))
  refine ⟨⟨Finset.univ, hexX, hexH, hexK, {0, 2, 4}, fun X => fixSub (G X), hex_fan, ?_, ?_, ?_, ?_⟩⟩
  · ext S
    have : ∀ S : Finset (Fin 6), (S ∈ hexK ∧ S ⊆ {0, 2, 4}) ↔ (S = ∅ ∨ S = {0} ∨ S = {2} ∨ S = {4}) := by unfold hexK; decide
    simp only [redK, win, triK, Set.mem_setOf_eq, this S, Finset.disjoint_empty_right, Finset.union_empty, Set.mem_univ,
      implies_true, and_true, true_and]
  · intro X hX _ p hp
    have hs : ∀ X ∈ ({⊤, ⊥} : Set (Submodule ℂ ℂ)), ∀ s ∈ G X, s = (fun a => a + 2, rot3) := by
      rintro X (rfl | rfl) s hs
      · rw [hG1] at hs; exact absurd hs (Set.notMem_empty s)
      · rw [hG2, Set.mem_singleton_iff] at hs; exact hs
    have h0 : ∀ S ∈ hexK, S = ∅ ∨ S.image (fun a : Fin 6 => a + 2) ≠ S := by unfold hexK; decide
    refine cover hex_fan (by unfold hexK; decide) (fun s h => by rw [hs X hX s h]; exact rot3_sym) (fun s h S hS h1 a ha => ?_) hp
    rw [hs X hX s h] at h1
    rcases h0 S hS with h2 | h2
    · rw [h2] at ha; exact absurd ha (Finset.notMem_empty a)
    · exact absurd h1 h2
  · rintro X (rfl | rfl) - a -
    · beta_reduce; rw [hU1]; simp
    · beta_reduce; rw [hU2]
      have h1 : hexX a ≠ 0 := by fin_cases a <;> simp [hexX, Prod.ext_iff]
      exact ⟨fun h => absurd ((Submodule.mem_bot ℂ).1 h) one_ne_zero, fun h => absurd ((Submodule.mem_bot ℝ).1 h) h1⟩
  · rintro X (rfl | rfl) - S hS hSU
    · beta_reduce; rw [hU1, finrank_top, finrank_top]
      have h1 : ∀ S ∈ hexK, (S \ {0, 2, 4}).card ≤ 1 := by unfold hexK; decide
      have h2 := h1 S hS
      have h3 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
      have h4 : Module.finrank ℂ ℂ = 1 := by simp
      rw [h3, h4]; simpa using h2
    · beta_reduce at hSU ⊢; rw [hU2] at hSU ⊢
      have h1 : S = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
        have h2 : hexX a = 0 := (Submodule.mem_bot ℝ).1 (hSU a ha)
        have : hexX a ≠ 0 := by fin_cases a <;> simp [hexX, Prod.ext_iff]
        exact this h2
      rw [h1]; simp

end SlantClass

end

section
set_option linter.unusedSectionVars false

namespace LinkPath

open Finset SlantClass SlantLocal

/-! ### The words of the statement: arc, polygon, growth as a path -/

/-- An arc of the cyclic list `ZMod n`: the corners `a, a + 1, ..., a + (k - 1)` (`k = 0`: the empty arc). -/
def IsArc {n : ℕ} (S : Set (ZMod n)) : Prop := ∃ (a : ZMod n) (k : ℕ), S = {i | ∃ t : ℕ, t < k ∧ i = a + t}

/-- The link of `P` is a polygon with `n` corners, and `c` lists its corners in cyclic order. -/
structure IsPolygon {V : Type*} [DecidableEq V] (CL : Set (Finset V)) (comp : V → V → Prop) (P : Finset V) (n : ℕ)
    (c : ZMod n → V) : Prop where
  three_le : 3 ≤ n
  inj : Function.Injective c
  corners : Set.range c = lkF comp P
  sides : ∀ i j, comp (c i) (c j) ↔ j = i + 1 ∨ i = j + 1
  clusters : ∀ F, (F ∈ CL ∧ P ⊆ F) ↔ ∃ i, F = insert (c i) (insert (c (i + 1)) P)

/-- The corners in the initial segment `{v | rk v < m}`. -/
def seg {V : Type*} {n : ℕ} (c : ZMod n → V) (rk : V → ℕ) (m : ℕ) : Set (ZMod n) := {i | rk (c i) < m}

/-- The order `rk` grows the polygon as a path: each initial segment is an arc, with one exception: the first two corners are
at distance 2 (`a` and `a + 2`), and the next corner is their middle `a + 1`. -/
def GrowsAsPath {V : Type*} {n : ℕ} (c : ZMod n → V) (rk : V → ℕ) : Prop :=
  ∀ m, IsArc (seg c rk m) ∨ ∃ a, seg c rk m = {a, a + 2} ∧ ∃ m', seg c rk m' = {a, a + 1, a + 2}

/-! ### Subsets of the cyclic list -/

section Cyc

variable {n : ℕ} {S : Set (ZMod n)}

/-- `S` holds a side. -/
def Edge (S : Set (ZMod n)) : Prop := ∃ i, i ∈ S ∧ i + 1 ∈ S

/-- No corner of `S` is alone. -/
def NoIso (S : Set (ZMod n)) : Prop := ∀ i ∈ S, i + 1 ∈ S ∨ i - 1 ∈ S

theorem noIso_arc (hn : (1 : ZMod n) ≠ 0) (h : IsArc S) (hE : Edge S) : NoIso S := by
  obtain ⟨a, k, rfl⟩ := h
  obtain ⟨i, ⟨t, ht, rfl⟩, ⟨t', ht', hi⟩⟩ := hE
  have hk : 2 ≤ k := by
    by_contra hk
    have h1 : t = 0 := by omega
    have h2 : t' = 0 := by omega
    subst h1; subst h2
    exact hn (by simpa using hi)
  rintro _ ⟨r, hr, rfl⟩
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · left; exact ⟨1, by omega, by push_cast; ring⟩
  · right; exact ⟨r - 1, by omega, by rw [Nat.cast_sub h0]; push_cast; ring⟩

theorem noIso_gap (hn : (1 : ZMod n) ≠ 0) {a : ZMod n} (hE : Edge ({a, a + 2} : Set (ZMod n))) : NoIso ({a, a + 2} : Set (ZMod n)) := by
  have h3 : (3 : ZMod n) = 0 := by
    obtain ⟨i, hi, hi'⟩ := hE
    rcases hi with rfl | hi <;> rcases hi' with h | h
    · exact absurd (by linear_combination h) hn
    · rw [Set.mem_singleton_iff] at h
      exact absurd (show (1 : ZMod n) = 0 by linear_combination -h) hn
    · rw [Set.mem_singleton_iff.1 hi] at h; linear_combination h
    · rw [Set.mem_singleton_iff.1 hi, Set.mem_singleton_iff] at h
      exact absurd (by linear_combination h) hn
  rintro i (rfl | hi)
  · right; right; rw [Set.mem_singleton_iff]; linear_combination -h3
  · rw [Set.mem_singleton_iff.1 hi]
    left; left; linear_combination h3

theorem arc_insert {v : ZMod n} (hS : IsArc S) (hv : v ∉ S) (h : v + 1 ∈ S ∨ v - 1 ∈ S) : IsArc (insert v S) := by
  obtain ⟨a, k, rfl⟩ := hS
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · have h0 : t = 0 := by
      by_contra h0
      refine hv ⟨t - 1, by omega, ?_⟩
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]; push_cast; linear_combination h
    subst h0
    have hva : v = a - 1 := by push_cast at h; linear_combination h
    refine ⟨a - 1, k + 1, ?_⟩
    ext i
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨0, by omega, by rw [hva]; push_cast; ring⟩
      · exact ⟨r + 1, by omega, by push_cast; ring⟩
    · rintro ⟨r, hr, rfl⟩
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · left; rw [hva]; push_cast; ring
      · right; exact ⟨r - 1, by omega, by rw [Nat.cast_sub h0]; push_cast; ring⟩
  · have hk : t + 1 = k := by
      by_contra hk
      exact hv ⟨t + 1, by omega, by push_cast; linear_combination h⟩
    have hva : v = a + k := by rw [← hk]; push_cast; linear_combination h
    refine ⟨a, k + 1, ?_⟩
    ext i
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨k, by omega, hva⟩
      · exact ⟨r, by omega, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | rfl
      · right; exact ⟨r, h1, rfl⟩
      · left; exact hva.symm

theorem arc_one (v : ZMod n) : IsArc ({v} : Set (ZMod n)) :=
  ⟨v, 1, by ext i; constructor
            · rintro rfl; exact ⟨0, by omega, by simp⟩
            · rintro ⟨t, ht, rfl⟩; obtain rfl : t = 0 := by omega
              simp⟩

/-- The segment that gets its first side: the new corner `v` is next to each earlier corner. -/
theorem first_side (hn : (1 : ZMod n) ≠ 0) {v : ZMod n} (hE' : ¬ Edge S) (hE : Edge (insert v S)) (h : NoIso (insert v S)) :
    S.Nonempty ∧ ∀ u ∈ S, u = v - 1 ∨ u = v + 1 := by
  constructor
  · obtain ⟨i, hi, hi'⟩ := hE
    rcases hi with rfl | hi
    · rcases hi' with h1 | h1
      · exact absurd (by linear_combination h1) hn
      · exact ⟨_, h1⟩
    · exact ⟨i, hi⟩
  · intro u hu
    rcases h u (Or.inr hu) with (h1 | h1) | (h1 | h1)
    · left; linear_combination h1
    · exact absurd ⟨u, hu, h1⟩ hE'
    · right; linear_combination h1
    · exact absurd ⟨u - 1, h1, by rwa [sub_add_cancel]⟩ hE'

variable {T : ℕ → Set (ZMod n)}

theorem path_of_noIso (hn : (1 : ZMod n) ≠ 0) (h0 : T 0 = ∅)
    (hstep : ∀ m, T (m + 1) = T m ∨ ∃ v, v ∉ T m ∧ T (m + 1) = insert v (T m)) (hfull : ∀ m, ∃ M, m ≤ M ∧ Edge (T M))
    (H : ∀ m, Edge (T m) → NoIso (T m)) :
    ∀ m, IsArc (T m) ∨ ∃ a, T m = {a, a + 2} ∧ ∃ m', T m' = {a, a + 1, a + 2} := by
  have mono : ∀ m m', m ≤ m' → T m ⊆ T m' := fun m m' h => by
    induction h with
    | refl => exact subset_rfl
    | step _ ih =>
      rcases hstep _ with h1 | ⟨v, -, h1⟩
      · exact ih.trans h1.symm.subset
      · exact ih.trans (h1.symm ▸ Set.subset_insert _ _)
  have arc : ∀ m, Edge (T m) → IsArc (T m) := fun m => by
    induction m with
    | zero => rintro ⟨i, hi, -⟩; rw [h0] at hi; exact hi.elim
    | succ m ih =>
      intro hE
      rcases hstep m with h1 | ⟨v, hv, h1⟩
      · rw [h1] at hE ⊢; exact ih hE
      have hN := H _ hE
      rw [h1] at hE hN ⊢
      by_cases hEm : Edge (T m)
      · refine arc_insert (ih hEm) hv ?_
        rcases hN v (Or.inl rfl) with (h2 | h2) | (h2 | h2)
        · exact absurd (by linear_combination h2) hn
        · exact .inl h2
        · exact absurd (show (1 : ZMod n) = 0 by linear_combination -h2) hn
        · exact .inr h2
      · obtain ⟨⟨u, hu⟩, h2⟩ := first_side hn hEm hE hN
        by_cases hm : v - 1 ∈ T m <;> by_cases hp : v + 1 ∈ T m
        · refine ⟨v - 1, 3, ?_⟩
          ext i
          constructor
          · rintro (rfl | hi)
            · exact ⟨1, by omega, by push_cast; ring⟩
            · rcases h2 i hi with rfl | rfl
              · exact ⟨0, by omega, by push_cast; ring⟩
              · exact ⟨2, by omega, by push_cast; ring⟩
          · rintro ⟨t, ht, rfl⟩
            obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
            · right; simpa using hm
            · left; push_cast; ring
            · right; convert hp using 1; push_cast; ring
        · have : T m = {v - 1} := Set.eq_singleton_iff_unique_mem.2 ⟨hm, fun u hu => (h2 u hu).resolve_right fun e => hp (e ▸ hu)⟩
          rw [this]
          exact arc_insert (arc_one _) (this ▸ hv) (.inr rfl)
        · have : T m = {v + 1} := Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun u hu => (h2 u hu).resolve_left fun e => hm (e ▸ hu)⟩
          rw [this]
          exact arc_insert (arc_one _) (this ▸ hv) (.inl rfl)
        · rcases h2 u hu with rfl | rfl
          · exact absurd hu hm
          · exact absurd hu hp
  intro m
  by_cases hE : Edge (T m)
  · exact .inl (arc m hE)
  rcases Set.eq_empty_or_nonempty (T m) with h1 | ⟨x, hx⟩
  · exact .inl ⟨0, 0, by rw [h1]; ext i; simp⟩
  by_cases h1 : ∃ y ∈ T m, y ≠ x
  swap
  · push Not at h1
    rw [Set.eq_singleton_iff_unique_mem.2 ⟨hx, h1⟩]
    exact .inl (arc_one x)
  right
  obtain ⟨y, hy, hxy⟩ := h1
  classical
  have hex : ∃ d, Edge (T (m + d)) := by
    obtain ⟨M, hM, hE⟩ := hfull m
    exact ⟨M - m, by rwa [Nat.add_sub_cancel' hM]⟩
  obtain ⟨d, hd⟩ : ∃ d, Nat.find hex = d + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hE (by simpa [h] using Nat.find_spec hex)
  have hE1 : Edge (T (m + d + 1)) := by have := Nat.find_spec hex; rwa [hd] at this
  have hE2 : ¬ Edge (T (m + d)) := Nat.find_min hex (by omega)
  rcases hstep (m + d) with h1 | ⟨v, hv, h1⟩
  · exact absurd (h1 ▸ hE1) hE2
  have hN := H _ hE1
  rw [h1] at hE1 hN
  obtain ⟨-, h2⟩ := first_side hn hE2 hE1 hN
  have hsub := mono m (m + d) (Nat.le_add_right _ _)
  have both : v - 1 ∈ T m ∧ v + 1 ∈ T m := by
    rcases h2 x (hsub hx) with e | e <;> rcases h2 y (hsub hy) with e' | e'
    · exact absurd (e'.trans e.symm) hxy
    · exact ⟨e ▸ hx, e' ▸ hy⟩
    · exact ⟨e' ▸ hy, e ▸ hx⟩
    · exact absurd (e'.trans e.symm) hxy
  have e2 : v - 1 + 2 = v + 1 := by ring
  refine ⟨v - 1, ?_, m + d + 1, ?_⟩
  · rw [e2]
    ext i
    exact ⟨fun hi => h2 i (hsub hi), by rintro (rfl | rfl); exacts [both.1, both.2]⟩
  · rw [h1, e2, sub_add_cancel]
    ext i
    constructor
    · rintro (rfl | hi)
      · exact .inr (.inl rfl)
      · rcases h2 i hi with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact .inr (hsub both.1)
      · exact .inl rfl
      · exact .inr (hsub both.2)

end Cyc

end LinkPath

namespace LinkPath

open Finset SlantClass SlantLocal

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {s : ℕ} {comp : V → V → Prop} {rk : V → ℕ} {P : Finset V}

/-! ### The link of a face with `s - 2` labels is a polygon -/

/-- Two compatible labels of the link of `P` give a cluster. -/
theorem cluster_of (h : FlagClosed CL s comp) (hP : Clique comp P) (hc : P.card + 2 = s) {a b : V} (ha : a ∈ lkF comp P)
    (hb : b ∈ lkF comp P) (hab : comp a b) : insert a (insert b P) ∈ CL := by
  have hs : ∀ x y, comp x y → comp y x := fun _ _ hab => h.symm hab
  have hne : a ≠ b := ((h.comp_iff a b).1 hab).1
  have haP : a ∈ lkF comp (insert b P) := by
    refine ⟨fun e => ?_, fun y hy => ?_⟩
    · rcases Finset.mem_insert.1 e with e | e
      · exact hne e
      · exact ha.1 e
    · rcases Finset.mem_insert.1 hy with e | e
      · rw [e]; exact hab
      · exact ha.2 y e
  obtain ⟨C, hC, hsub⟩ := h.flag _ (clique_insert hs (clique_insert hs hP hb) haP)
  have hcard : (insert a (insert b P)).card = s := by
    rw [Finset.card_insert_of_notMem haP.1, Finset.card_insert_of_notMem hb.1]; omega
  rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h.closed.card C hC])]

/-- A cluster over `P` is `P` with two compatible labels. -/
theorem two_of_cluster (h : FlagClosed CL s comp) (hc : P.card + 2 = s) {F : Finset V} (hF : F ∈ CL) (hPF : P ⊆ F) :
    ∃ a b, a ∈ lkF comp P ∧ b ∈ lkF comp P ∧ comp a b ∧ F = insert a (insert b P) := by
  have h1 : (F \ P).card = 2 := by rw [Finset.card_sdiff_of_subset hPF, h.closed.card F hF]; omega
  obtain ⟨a, b, hab, h2⟩ := Finset.card_eq_two.1 h1
  have ha := Finset.mem_sdiff.1 (h2 ▸ Finset.mem_insert_self a {b} : a ∈ F \ P)
  have hb := Finset.mem_sdiff.1 (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b) : b ∈ F \ P)
  refine ⟨a, b, mem_lkF_of h hF hPF ha.1 ha.2, mem_lkF_of h hF hPF hb.1 hb.2, (h.comp_iff a b).2 ⟨hab, F, hF, ha.1, hb.1⟩, ?_⟩
  rw [← Finset.sdiff_union_of_subset hPF, h2]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Each label of the link of `P` is compatible with exactly two others. -/
theorem two_nb (h : FlagClosed CL s comp) (hP : Clique comp P) (hc : P.card + 2 = s) {v : V} (hv : v ∈ lkF comp P) :
    ∃ w w', w ≠ w' ∧ w ∈ lkF comp P ∧ w' ∈ lkF comp P ∧ ∀ y ∈ lkF comp P, comp v y ↔ y = w ∨ y = w' := by
  have hs : ∀ x y, comp x y → comp y x := fun _ _ hab => h.symm hab
  have hvc : Clique comp (insert v P) := clique_insert hs hP hv
  obtain ⟨E, hE, w, hwE, hEw⟩ := exists_extra h hvc (by rw [Finset.card_insert_of_notMem hv.1]; omega)
  obtain ⟨w', hw'E, hE'⟩ := h.closed.flip E hE w hwE
  have hsub : insert v P ⊆ E := by rw [← hEw]; exact Finset.erase_subset w E
  have hsub' : insert v P ⊆ insert w' (E.erase w) := by rw [← hEw]; exact Finset.subset_insert _ _
  have hwn : w ∉ insert v P := by rw [← hEw]; exact Finset.notMem_erase w E
  have hwn' : w' ∉ insert v P := fun e => hw'E (hsub e)
  have hPv : P ⊆ insert v P := Finset.subset_insert _ _
  refine ⟨w, w', fun e => hw'E (e ▸ hwE), mem_lkF_of h hE (hPv.trans hsub) hwE fun e => hwn (hPv e),
    mem_lkF_of h hE' (hPv.trans hsub') (Finset.mem_insert_self _ _) fun e => hwn' (hPv e), fun y hy => ⟨fun hvy => ?_, ?_⟩⟩
  · refine lkF_erase_sub h hE hwE hw'E hE' ?_
    rw [hEw]
    refine ⟨fun e => ?_, fun z hz => ?_⟩
    · rcases Finset.mem_insert.1 e with e | e
      · exact ((h.comp_iff v y).1 hvy).1 e.symm
      · exact hy.1 e
    · rcases Finset.mem_insert.1 hz with e | e
      · rw [e]; exact hs _ _ hvy
      · exact hy.2 z e
  · rintro (rfl | rfl)
    · exact (h.comp_iff v y).2 ⟨fun e => hwn (e ▸ Finset.mem_insert_self _ _), E, hE, hsub (Finset.mem_insert_self _ _), hwE⟩
    · exact (h.comp_iff v y).2 ⟨fun e => hwn' (e ▸ Finset.mem_insert_self _ _), _, hE', hsub' (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩

/-- The link of `P` as a graph. -/
def lkGraph (h : FlagClosed CL s comp) (P : Finset V) : SimpleGraph {x // x ∈ lkF comp P} where
  Adj a b := comp a.1 b.1
  symm := ⟨fun _ _ hab => h.symm hab⟩
  loopless := ⟨fun a haa => ((h.comp_iff a.1 a.1).1 haa).1 rfl⟩

/-- The link of `P` is connected (the clusters over `P` are connected by flips). -/
theorem lk_conn (h : FlagClosed CL s comp) (hP : Clique comp P) (hc : P.card + 2 = s) (a b : {x // x ∈ lkF comp P}) :
    (lkGraph h P).Reachable a b := by
  have one : ∀ C ∈ CL, ∀ x y : {x // x ∈ lkF comp P}, x.1 ∈ C → y.1 ∈ C → (lkGraph h P).Reachable x y := fun C hC x y hx hy => by
    by_cases hxy : x.1 = y.1
    · rw [Subtype.ext hxy]
    · exact SimpleGraph.Adj.reachable (show comp x.1 y.1 from (h.comp_iff _ _).2 ⟨hxy, C, hC, hx, hy⟩)
  obtain ⟨C, hC, hCs⟩ := h.face_of_lkF hP a.2
  obtain ⟨D, hD, hDs⟩ := h.face_of_lkF hP b.2
  have hPC := (Finset.subset_insert _ _).trans hCs
  have key : ∀ D', Relation.ReflTransGen (L85PURE.FlipAt CL P) C D' → D' ∈ CL ∧ ∀ y : {x // x ∈ lkF comp P}, y.1 ∈ D' → (lkGraph h P).Reachable a y := by
    intro D' hD'
    induction hD' with
    | refl => exact ⟨hC, fun y hy => one C hC a y (hCs (Finset.mem_insert_self _ _)) hy⟩
    | tail _ hst ih =>
      obtain ⟨h1, h2, h3, x, hx, hxP, y, hy, rfl⟩ := hst
      refine ⟨h2, fun z hz => ?_⟩
      obtain ⟨p, q, hp, hq, hpq, he⟩ := two_of_cluster h hc h1 h3
      obtain ⟨r, hr, hrx⟩ : ∃ r : {x // x ∈ lkF comp P}, r.1 ∈ insert p (insert q P) ∧ r.1 ≠ x := by
        by_cases hpx : p = x
        · exact ⟨⟨q, hq⟩, by simp, fun e => ((h.comp_iff p q).1 hpq).1 (hpx.trans e.symm)⟩
        · exact ⟨⟨p, hp⟩, by simp, hpx⟩
      rw [← he] at hr
      exact (ih.2 r hr).trans (one _ h2 r z (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hrx, hr⟩)) hz)
  exact (key D (h.closed.conn P C hC D hD hPC ((Finset.subset_insert _ _).trans hDs))).2 b (hDs (Finset.mem_insert_self _ _))

theorem exists_polygon (h : FlagClosed CL s comp) (hP : Clique comp P) (hc : P.card + 2 = s) (hfin : (lkF comp P).Finite) :
    ∃ (n : ℕ) (c : ZMod n → V), IsPolygon CL comp P n c := by
  classical
  have : Finite {x // x ∈ lkF comp P} := hfin.to_subtype
  -- a label of the link
  obtain ⟨C, hC, hPC⟩ := h.flag P hP
  obtain ⟨a, -, ha, -, -, -⟩ := two_of_cluster h hc hC hPC
  have hcyc : (lkGraph h P).IsCycles := fun v _ => by
    obtain ⟨w, w', hne, hw, hw', hnb⟩ := two_nb h hP hc v.2
    refine Set.ncard_eq_two.2 ⟨⟨w, hw⟩, ⟨w', hw'⟩, fun e => hne (congrArg Subtype.val e), ?_⟩
    ext y
    rw [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
    exact hnb y y.2
  obtain ⟨p, hp, hsupp⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (v := ⟨a, ha⟩)
    (c := (lkGraph h P).connectedComponentMk ⟨a, ha⟩) rfl (by
      obtain ⟨w, w', -, hw, -, hnb⟩ := two_nb h hP hc ha
      exact ⟨⟨w, hw⟩, (hnb w hw).2 (.inl rfl)⟩)
  have h3 := hp.three_le_length
  have : NeZero p.length := ⟨by omega⟩
  have : Fact (1 < p.length) := ⟨by omega⟩
  let c : ZMod p.length → {x // x ∈ lkF comp P} := fun i => p.getVert i.val
  have hci : Function.Injective c := fun i j hij => by
    refine ZMod.val_injective _ (hp.getVert_injOn' ?_ ?_ hij)
    · have := ZMod.val_lt i; simp only [Set.mem_ofPred_eq]; omega
    · have := ZMod.val_lt j; simp only [Set.mem_ofPred_eq]; omega
  have hcs : ∀ y, ∃ i, c i = y := fun y => by
    have hy : y ∈ p.toSubgraph.verts := by
      rw [hsupp, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact lk_conn h hP hc _ _
    obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 ((SimpleGraph.Walk.mem_verts_toSubgraph _).1 hy)
    rcases Nat.lt_or_ge k p.length with h4 | h4
    · exact ⟨k, by change p.getVert (k : ZMod p.length).val = y; rw [ZMod.val_natCast, Nat.mod_eq_of_lt h4, hk]⟩
    · obtain rfl : k = p.length := le_antisymm hkl h4
      exact ⟨0, by change p.getVert (0 : ZMod p.length).val = y; rw [ZMod.val_zero, SimpleGraph.Walk.getVert_zero, ← hk, SimpleGraph.Walk.getVert_length]⟩
  have hadj : ∀ i, comp (c i).1 (c (i + 1)).1 := fun i => by
    have hi := ZMod.val_lt i
    have h4 := p.adj_getVert_succ hi
    have h5 : p.getVert (i + 1).val = p.getVert (i.val + 1) := by
      rw [ZMod.val_add, ZMod.val_one]
      rcases Nat.lt_or_ge (i.val + 1) p.length with h6 | h6
      · rw [Nat.mod_eq_of_lt h6]
      · have h7 : i.val + 1 = p.length := by omega
        rw [h7, Nat.mod_self, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    change comp (p.getVert i.val).1 (p.getVert (i + 1).val).1
    rw [h5]; exact h4
  have h2 : (2 : ZMod p.length) ≠ 0 := fun e => by
    have := (ZMod.natCast_eq_zero_iff 2 p.length).1 (by exact_mod_cast e)
    have := Nat.le_of_dvd (by omega) this
    omega
  have hsides : ∀ i j, comp (c i).1 (c j).1 ↔ j = i + 1 ∨ i = j + 1 := fun i j => by
    constructor
    · intro hij
      obtain ⟨w, w', -, -, -, hnb⟩ := two_nb h hP hc (c i).2
      have e1 := (hnb _ (c j).2).1 hij
      have e2 := (hnb _ (c (i + 1)).2).1 (hadj i)
      have e3 := (hnb _ (c (i - 1)).2).1 (h.symm (by simpa using hadj (i - 1)))
      have inj : ∀ {x y}, (c x).1 = (c y).1 → x = y := fun e => hci (Subtype.ext e)
      have h12 : i + 1 ≠ i - 1 := fun e => h2 (by linear_combination e)
      rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
      · exact absurd (inj (e2.trans e3.symm)) h12
      · rcases e1 with e1 | e1
        · exact .inl (inj (e1.trans e2.symm))
        · exact .inr (by rw [inj (e1.trans e3.symm), sub_add_cancel])
      · rcases e1 with e1 | e1
        · exact .inr (by rw [inj (e1.trans e3.symm), sub_add_cancel])
        · exact .inl (inj (e1.trans e2.symm))
      · exact absurd (inj (e2.trans e3.symm)) h12
    · rintro (rfl | rfl)
      · exact hadj i
      · exact h.symm (hadj j)
  refine ⟨p.length, fun i => (c i).1, h3, fun i j e => hci (Subtype.ext e), ?_, hsides, fun F => ⟨fun ⟨hF, hPF⟩ => ?_, ?_⟩⟩
  · ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (c i).2
    · intro hy; obtain ⟨i, hi⟩ := hcs ⟨y, hy⟩; exact ⟨i, congrArg Subtype.val hi⟩
  · obtain ⟨x, y, hx, hy, hxy, rfl⟩ := two_of_cluster h hc hF hPF
    obtain ⟨i, hi⟩ := hcs ⟨x, hx⟩
    obtain ⟨j, hj⟩ := hcs ⟨y, hy⟩
    obtain rfl : (c i).1 = x := congrArg Subtype.val hi
    obtain rfl : (c j).1 = y := congrArg Subtype.val hj
    rcases (hsides i j).1 hxy with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, Finset.insert_comm _ _ _⟩
  · rintro ⟨i, rfl⟩
    exact ⟨cluster_of h hP hc (c i).2 (c (i + 1)).2 (hadj i), (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)⟩

/-! ### The polygon condition is the growth as a path -/

theorem one_ne {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := fun e => by
  have := (ZMod.natCast_eq_zero_iff 1 n).1 (by exact_mod_cast e)
  have := Nat.le_of_dvd (by omega) this
  omega

/-- In a polygon, purity says: a segment with a side has no lone corner. -/
theorem pureAt_iff {n : ℕ} {c : ZMod n → V} (hc : IsPolygon CL comp P n c) :
    L85PURE.PureAt CL rk P ↔ ∀ m, Edge (seg c rk m) → NoIso (seg c rk m) := by
  have hcP : ∀ i, c i ∉ P := fun i => (hc.corners ▸ Set.mem_range_self i : c i ∈ lkF comp P).1
  have hcl : ∀ i, insert (c i) (insert (c (i + 1)) P) ∈ CL ∧ P ⊆ insert (c i) (insert (c (i + 1)) P) := fun i => (hc.clusters _).2 ⟨i, rfl⟩
  have hbel : ∀ {m i}, i ∈ seg c rk m → i + 1 ∈ seg c rk m → L85PURE.Below rk m P (insert (c i) (insert (c (i + 1)) P)) := fun h1 h2 v hv hvP => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact h1
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact h2
      · exact absurd hv hvP
  constructor
  · rintro hp m ⟨i, hi, hi'⟩ k hk
    obtain ⟨C, hC, hgC, hCb⟩ := hp m ⟨_, (hcl i).1, (hcl i).2, hbel hi hi'⟩ (insert (c k) P) (Finset.subset_insert _ _)
      ⟨_, (hcl k).1, Finset.insert_subset (Finset.mem_insert_self _ _) (hcl k).2⟩ fun v hv hvP => by
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact hk
        · exact absurd hv hvP
    obtain ⟨r, rfl⟩ := (hc.clusters C).1 ⟨hC, (Finset.subset_insert _ _).trans hgC⟩
    rcases Finset.mem_insert.1 (hgC (Finset.mem_insert_self _ _)) with e | e
    · obtain rfl := hc.inj e
      exact .inl (hCb _ (by simp) (hcP _))
    · rcases Finset.mem_insert.1 e with e | e
      · obtain rfl := hc.inj e
        right; rw [add_sub_cancel_right]; exact hCb _ (by simp) (hcP _)
      · exact absurd e (hcP k)
  · rintro H m ⟨C, hC, hPC, hCb⟩ g hPg ⟨D, hD, hgD⟩ hgb
    obtain ⟨i, rfl⟩ := (hc.clusters C).1 ⟨hC, hPC⟩
    obtain ⟨k, rfl⟩ := (hc.clusters D).1 ⟨hD, hPg.trans hgD⟩
    have hN := H m ⟨i, hCb _ (by simp) (hcP _), hCb _ (by simp) (hcP _)⟩
    have one : ∀ r ∈ seg c rk m, g ⊆ insert (c r) P → ∃ C ∈ CL, g ⊆ C ∧ L85PURE.Below rk m P C := fun r hr hgr => by
      rcases hN r hr with h1 | h1
      · exact ⟨_, (hcl r).1, hgr.trans (Finset.insert_subset (Finset.mem_insert_self _ _) (hcl r).2), hbel hr h1⟩
      · refine ⟨_, (hcl (r - 1)).1, hgr.trans (Finset.insert_subset ?_ (hcl (r - 1)).2), hbel h1 (by rwa [sub_add_cancel])⟩
        rw [sub_add_cancel]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    by_cases h1 : c k ∈ g <;> by_cases h2 : c (k + 1) ∈ g
    · exact ⟨_, hD, hgD, hbel (hgb _ h1 (hcP _)) (hgb _ h2 (hcP _))⟩
    · refine one k (hgb _ h1 (hcP _)) fun v hv => ?_
      rcases Finset.mem_insert.1 (hgD hv) with rfl | h3
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.1 h3 with rfl | h3
        · exact absurd hv h2
        · exact Finset.mem_insert_of_mem h3
    · refine one (k + 1) (hgb _ h2 (hcP _)) fun v hv => ?_
      rcases Finset.mem_insert.1 (hgD hv) with rfl | h3
      · exact absurd hv h1
      · exact h3
    · refine ⟨_, hC, fun v hv => hPC ?_, hCb⟩
      rcases Finset.mem_insert.1 (hgD hv) with rfl | h3
      · exact absurd hv h1
      · rcases Finset.mem_insert.1 h3 with rfl | h3
        · exact absurd hv h2
        · exact h3

theorem pureAt_iff_path (hinj : ∀ a b, rk a = rk b → a = b) {n : ℕ} {c : ZMod n → V} (hc : IsPolygon CL comp P n c) :
    L85PURE.PureAt CL rk P ↔ GrowsAsPath c rk := by
  have h3 := hc.three_le
  have hn := one_ne h3
  have : NeZero n := ⟨by omega⟩
  rw [pureAt_iff hc]
  constructor
  · intro H
    refine path_of_noIso (T := seg c rk) hn ?_ (fun m => ?_) (fun m => ?_) H
    · ext i; simp [seg]
    · by_cases h1 : ∃ i, rk (c i) = m
      · obtain ⟨i, hi⟩ := h1
        refine .inr ⟨i, fun h2 => ?_, ?_⟩
        · have : rk (c i) < m := h2
          omega
        · ext k
          constructor
          · intro hk
            have hk : rk (c k) < m + 1 := hk
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | h2
            · exact .inr h2
            · exact .inl (hc.inj (hinj _ _ (h2.trans hi.symm)))
          · rintro (rfl | hk)
            · change rk (c k) < m + 1; omega
            · have hk : rk (c k) < m := hk
              change rk (c k) < m + 1; omega
      · left
        ext k
        push Not at h1
        have := h1 k
        change rk (c k) < m + 1 ↔ rk (c k) < m
        omega
    · refine ⟨m + (∑ i, rk (c i) + 1), Nat.le_add_right _ _, 0, ?_, ?_⟩ <;>
      · have := Finset.single_le_sum (f := fun i => rk (c i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : ZMod n))
        have := Finset.single_le_sum (f := fun i => rk (c i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ((0 : ZMod n) + 1))
        change rk (c _) < _
        omega
  · intro H m hE
    rcases H m with h1 | ⟨a, h1, -⟩
    · exact noIso_arc hn h1 hE
    · rw [h1] at hE ⊢; exact noIso_gap hn hE

/-- the exchange rule holds if and only if the order grows the link polygon of each face with `s - 2` labels as a path. -/
theorem exchange_iff_path [Finite V] (h : FlagClosed CL s comp) (hinj : ∀ a b, rk a = rk b → a = b) :
    Exchange comp rk ↔ ∀ P : Finset V, Clique comp P → P.card + 2 = s → ∀ (n : ℕ) (c : ZMod n → V), IsPolygon CL comp P n c → GrowsAsPath c rk := by
  rw [exchange_iff_polygon h hinj]
  constructor
  · exact fun H P _ hP n c hc => (pureAt_iff_path hinj hc).1 (H P hP)
  · intro H P hP
    by_cases hcl : Clique comp P
    · obtain ⟨n, c, hc⟩ := exists_polygon h hcl hP (Set.toFinite _)
      exact (pureAt_iff_path hinj hc).2 (H P hcl hP n c hc)
    · rintro m ⟨C, hC, hPC, -⟩
      exact absurd (h.clique_of_sub hC hPC) hcl

end LinkPath

end

section
set_option linter.unusedSectionVars false

namespace RowCx

open Finset OwnerShell

section Polytope

variable {A : Type*} [DecidableEq A] {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {K : Finset (Finset A)} {V : Finset A} {g : A → Module.Dual ℝ E} {h : A → ℝ}

/-- One flip at a vertex: the edge that leaves the facet `c` ends at `F` with `c` replaced by one new element. -/
theorem flip_at (hP : SimplePolytope V g h K) {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) {y : E} (hy : At V g h F y) :
    ∃ e : F → E, (∀ c d : F, g d (e c) = if d = c then 1 else 0) ∧ ∀ c : F, ∃ t : ℝ, 0 < t ∧ ∃ b, b ∉ F ∧
      insert b (F.erase c) ∈ K ∧ (insert b (F.erase c)).card = Module.finrank ℝ E ∧ At V g h (insert b (F.erase c)) (y + t • -e c) := by
  obtain ⟨e, he, hT⟩ := edges hP hF hc hy
  refine ⟨e, he, fun c => ?_⟩
  obtain ⟨t, ht, T, hTK, hTc, hAt⟩ := hT c
  have hval : ∀ d : F, g d (y + t • -e c) = h d - if d = c then t else 0 := fun d => by
    rw [map_add, map_smul, map_neg, he, ((hy.2 d).1 d.2).2]; split_ifs <;> simp [sub_eq_add_neg]
  have hsub : F.erase c ⊆ T := fun d hd => by
    obtain ⟨hdc, hdF⟩ := Finset.mem_erase.1 hd
    refine (hAt.2 d).2 ⟨((hy.2 d).1 hdF).1, ?_⟩
    have := hval ⟨d, hdF⟩
    rwa [ite_eq_right fun h' => hdc (congrArg Subtype.val h'), sub_zero] at this
  have hcT : (c : A) ∉ T := fun h' => by
    have h1 := ((hAt.2 c).1 h').2
    rw [hval c, ite_eq_left rfl] at h1; linarith
  have h1 : (T \ F.erase c).card = 1 := by
    have h2 := Finset.card_erase_add_one c.2
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
  have hbT := Finset.mem_sdiff.1 (hb ▸ Finset.mem_singleton_self b : b ∈ T \ F.erase c)
  have hTe : insert b (F.erase c) = T := by
    rw [← Finset.sdiff_union_of_subset hsub, hb]; rfl
  refine ⟨t, ht, b, fun hbF => hbT.2 (Finset.mem_erase.2 ⟨fun e => hcT (e ▸ hbT.1), hbF⟩), ?_⟩
  rw [hTe]; exact ⟨hTK, hTc, hAt⟩

/-- A flip of `F` at `x` lies on the edge line, at a positive distance. -/
theorem flip_ray (hP : SimplePolytope V g h K) {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) {y : E} (hy : At V g h F y)
    {e : F → E} (he : ∀ c d : F, g d (e c) = if d = c then 1 else 0) (x : F) {b : A} (hb : b ∉ F) (hT : insert b (F.erase x) ∈ K) :
    ∃ t : ℝ, 0 < t ∧ At V g h (insert b (F.erase x)) (y + t • -e x) := by
  obtain ⟨w, hw⟩ := (hP.face _).1 hT
  have hxV := (hy.2 x).1 x.2
  have hxT : (x : A) ∉ insert b (F.erase x) := fun h' => (Finset.mem_insert.1 h').elim (fun h' => hb (h' ▸ x.2)) fun h' => (Finset.mem_erase.1 h').1 rfl
  have hlt : g x w < h x := lt_of_le_of_ne (hw.1 x hxV.1) fun h' => hxT ((hw.2 x).2 ⟨hxV.1, h'⟩)
  refine ⟨h x - g x w, by linarith, ?_⟩
  have : y + (h x - g x w) • -e x = w := by
    refine sub_eq_zero.1 (sep hP hF hc fun a ha => ?_)
    have h1 := he x ⟨a, ha⟩
    rw [map_sub, map_add, map_smul, map_neg, h1, ((hy.2 a).1 ha).2]
    by_cases hax : a = x
    · subst hax; simp
    · rw [ite_eq_right fun h' => hax (congrArg Subtype.val h'), ((hw.2 a).1 (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hax, ha⟩))).2]; simp
  rwa [this]

theorem closed_of_simple (hP : SimplePolytope V g h K) :
    L85PURE.Closed {F : Finset A | F ∈ K ∧ F.card = Module.finrank ℝ E} (Module.finrank ℝ E) := by
  classical
  refine ⟨fun C hC => hC.2, fun C hC x hx => ?_, fun C hC x hx b b' hb hb' h1 h2 => ?_, fun f C hC C' hC' hfC hfC' => ?_⟩
  · obtain ⟨y, hy⟩ := (hP.face C).1 hC.1
    obtain ⟨e, -, H⟩ := flip_at hP hC.1 hC.2 hy
    obtain ⟨t, -, b, hb, h1, h2, -⟩ := H ⟨x, hx⟩
    exact ⟨b, hb, h1, h2⟩
  · obtain ⟨y, hy⟩ := (hP.face C).1 hC.1
    obtain ⟨e, he, -⟩ := edges hP hC.1 hC.2 hy
    obtain ⟨t, ht, hAt⟩ := flip_ray hP hC.1 hC.2 hy he ⟨x, hx⟩ hb h1.1
    obtain ⟨t', ht', hAt'⟩ := flip_ray hP hC.1 hC.2 hy he ⟨x, hx⟩ hb' h2.1
    -- the nearer end point is not beyond a facet that is not tight at `y`
    have key : ∀ {c : A} {r r' : ℝ}, c ∉ C → 0 < r → r < r' → c ∈ V → g c (y + r • -e ⟨x, hx⟩) = h c → g c (y + r' • -e ⟨x, hx⟩) ≤ h c → False :=
      fun {c r r'} hcC hr hrr hcV h3 h4 => by
        have h5 := lt_of_le_of_ne (hy.1 c hcV) fun h' => hcC ((hy.2 c).2 ⟨hcV, h'⟩)
        rw [map_add, map_smul, smul_eq_mul] at h3 h4
        nlinarith
    have hbT := (hAt.2 b).1 (Finset.mem_insert_self _ _)
    have hbT' := (hAt'.2 b').1 (Finset.mem_insert_self _ _)
    rcases lt_trichotomy t t' with h5 | h5 | h5
    · exact (key hb ht h5 hbT.1 hbT.2 (hAt'.1 b hbT.1)).elim
    · subst h5
      have := (hAt'.2 b).2 hbT
      rcases Finset.mem_insert.1 this with h6 | h6
      · exact h6
      · exact absurd (Finset.mem_of_mem_erase h6) hb
    · exact (key hb' ht' h5 hbT'.1 hbT'.2 (hAt.1 b' hbT'.1)).elim
  · -- the form that is largest at the vertex of `C'` only leads from `C` to `C'`
    let ψ : Module.Dual ℝ E := ∑ a ∈ C', g a
    have hψ : ∀ z, ψ z = ∑ a ∈ C', g a z := fun z => by simp [ψ, LinearMap.sum_apply]
    have hpt : ∀ F, ∃ y, F ∈ K → At V g h F y := fun F => by
      by_cases hF : F ∈ K
      · obtain ⟨y, hy⟩ := (hP.face F).1 hF; exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h' => absurd h' hF⟩
    choose y hy using hpt
    have hyC' := hy C' hC'.1
    induction' hn : (K.filter fun D => D.card = Module.finrank ℝ E ∧ ψ (y C) < ψ (y D)).card using Nat.strong_induction_on with n ih generalizing C
    by_cases hCC : C = C'
    · rw [hCC]
    have hyC := hy C hC.1
    obtain ⟨e, he, H⟩ := flip_at hP hC.1 hC.2 hyC
    have hpos : ψ (y C) < ψ (y C') := by
      rw [hψ, hψ]
      refine Finset.sum_lt_sum (fun a ha => ?_) ?_
      · rw [((hyC'.2 a).1 ha).2]; exact hyC.1 a ((hyC'.2 a).1 ha).1
      · by_contra hno
        push Not at hno
        refine hCC (Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [hC.2, hC'.2])).symm
        have h1 := (hyC'.2 a).1 ha
        exact (hyC.2 a).2 ⟨h1.1, le_antisymm (hyC.1 a h1.1) (by have := hno a ha; rwa [h1.2] at this)⟩
    have hsum : y C' - y C = ∑ a : C, (h a - g a (y C')) • -e a := by
      refine sub_eq_zero.1 (sep hP hC.1 hC.2 fun b hb => ?_)
      have h0 : g b (e ⟨b, hb⟩) = 1 := by simpa using he ⟨b, hb⟩ ⟨b, hb⟩
      rw [map_sub, map_sub, map_sum, Finset.sum_eq_single (⟨b, hb⟩ : C), map_smul, map_neg, h0, ((hyC.2 b).1 hb).2, smul_eq_mul]
      · ring
      · intro a _ hab
        have := he a ⟨b, hb⟩
        rw [ite_eq_right hab.symm] at this
        rw [map_smul, map_neg, this]; simp
      · intro h'; exact absurd (Finset.mem_univ _) h'
    obtain ⟨a, ha⟩ : ∃ a : C, 0 < ψ ((h a - g a (y C')) • -e a) := by
      by_contra hno; push Not at hno
      have h1 : 0 < ψ (y C' - y C) := by rw [map_sub]; linarith
      rw [hsum, map_sum] at h1
      exact absurd h1 (not_lt.2 (Finset.sum_nonpos fun a _ => hno a))
    rw [map_smul, smul_eq_mul] at ha
    have haV := ((hyC.2 a).1 a.2).1
    have h1 := hyC'.1 a haV
    have haC' : (a : A) ∉ C' := fun h' => by rw [((hyC'.2 a).1 h').2, sub_self, zero_mul] at ha; exact lt_irrefl _ ha
    have hea : 0 < ψ (-e a) := by
      by_contra hno; push Not at hno
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ h a - g a (y C') by linarith) hno
      linarith
    obtain ⟨t, ht, b, hb, hT, hTc, hAt⟩ := H a
    set D := insert b (C.erase a) with hD
    have hyD : y D = y C + t • -e a := at_unique hP hT hTc (hy D hT) hAt
    have hlt : ψ (y C) < ψ (y D) := by rw [hyD, map_add, map_smul, smul_eq_mul]; nlinarith
    have hfD : f ⊆ D := fun v hv => Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h' => haC' (h' ▸ hfC' hv), hfC hv⟩)
    refine .head ⟨hC, ⟨hT, hTc⟩, hfC, a, a.2, fun h' => haC' (hfC' h'), b, hb, rfl⟩ (ih _ ?_ D ⟨hT, hTc⟩ hfD rfl)
    rw [← hn]
    refine Finset.card_lt_card ⟨fun G hG => ?_, fun h' => ?_⟩
    · obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.1 hG
      exact Finset.mem_filter.2 ⟨h2, h3, hlt.trans h4⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨hT, hTc, hlt⟩))).2.2

end Polytope

/-! ### The label complex of a row -/

section Dual

open F1 F16

/-- A flag complex that is the boundary complex of the dual of a simple polytope meets the conditions of Theorem 7. -/
theorem flagClosed_of_dual {A : Type*} [LinearOrder A] {K : Finset (Finset A)} (hC : IsComplex K) (hS : LAMPOLY.IsDualOfSimplePolytope K)
    (hfl : ∀ σ : Finset A, (∀ a ∈ σ, ∀ b ∈ σ, ({a, b} : Finset A) ∈ K) → σ ∈ K) :
    ∃ s, (∀ F ∈ facets K, F.card = s) ∧
      SlantLocal.FlagClosed {C : Finset {a // a ∈ verts K} | C.map (Function.Embedding.subtype _) ∈ facets K} s
        (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset A) ∈ K) := by
  classical
  obtain ⟨E, _, _, _, g, h, -, hb, hK, hfull, -⟩ := hS
  have hv : ∀ a, a ∈ verts K ↔ ({a} : Finset A) ∈ K := fun a => by
    unfold F16.verts
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨_, h, by simp⟩, h⟩⟩
  have fK : ∀ {F}, F ∈ facets K → F ∈ K := fun hF => (Finset.mem_filter.1 hF).1
  let ι : {a // a ∈ verts K} ↪ A := Function.Embedding.subtype _
  have back : ∀ {G : Finset A}, G ∈ K → ∃ G' : Finset {a // a ∈ verts K}, G'.map ι = G := fun {G} hG =>
    ⟨G.subtype _, Finset.subtype_map_of_mem fun a ha => (hv a).2 (hC.2 G hG _ (Finset.singleton_subset_iff.2 ha))⟩
  let K' : Finset (Finset {a // a ∈ verts K}) := Finset.univ.filter fun C => C.map ι ∈ K
  have hK' : ∀ C, C ∈ K' ↔ C.map ι ∈ K := fun C => by simp [K']
  have hP : SimplePolytope (Finset.univ : Finset {a // a ∈ verts K}) (fun a => g a.1) (fun a => h a.1) K' := by
    refine ⟨fun S hS T hT => (hK' T).2 (hC.2 _ ((hK' S).1 hS) _ (Finset.map_subset_map.2 hT)), fun f => ?_, fun S => ?_⟩
    · obtain ⟨C, hC⟩ := hb f
      exact ⟨C, fun y hy => hC y fun a ha => hy ⟨a, ha⟩ (Finset.mem_univ _)⟩
    · rw [hK', hK]
      refine exists_congr fun y => and_congr ⟨fun H a _ => H a.1 a.2, fun H a ha => H ⟨a, ha⟩ (Finset.mem_univ _)⟩ ⟨fun H a => ?_, fun H a => ?_⟩
      · have := H a.1
        rw [show a.1 = ι a from rfl, Finset.mem_map' ι] at this
        rw [this]; exact ⟨fun h1 => ⟨Finset.mem_univ _, h1.2⟩, fun h1 => ⟨a.2, h1.2⟩⟩
      · by_cases ha : a ∈ verts K
        · have := H ⟨a, ha⟩
          rw [show a = ι ⟨a, ha⟩ from rfl, Finset.mem_map' ι, this]
          exact ⟨fun h1 => ⟨ha, h1.2⟩, fun h1 => ⟨Finset.mem_univ _, h1.2⟩⟩
        · refine ⟨fun h1 => ?_, fun h1 => absurd h1.1 ha⟩
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 h1
          exact absurd b.2 ha
  have hcl := closed_of_simple hP
  have hset : {F : Finset {a // a ∈ verts K} | F ∈ K' ∧ F.card = Module.finrank ℝ E} = {C | C.map ι ∈ facets K} := by
    ext F
    constructor
    · rintro ⟨h1, h2⟩
      refine Finset.mem_filter.2 ⟨(hK' F).1 h1, fun G hG hFG => Finset.eq_of_subset_of_card_le hFG ?_⟩
      obtain ⟨G', rfl⟩ := back hG
      rw [Finset.card_map, Finset.card_map, h2]
      exact card_le hP ((hK' G').2 hG)
    · intro h1
      exact ⟨(hK' F).2 (fK h1), by rw [← hfull _ h1, Finset.card_map]⟩
  rw [hset] at hcl
  refine ⟨Module.finrank ℝ E, hfull, hcl, fun a b => ⟨fun ⟨hab, h1⟩ => ⟨hab, ?_⟩, fun ⟨hab, C, hCf, ha, hb⟩ => ⟨hab, ?_⟩⟩, fun σ hσ => ?_⟩
  · obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset h1
    obtain ⟨C, rfl⟩ := back (fK hF)
    refine ⟨C, hF, (Finset.mem_map' ι).1 (hsub ?_), (Finset.mem_map' ι).1 (hsub ?_)⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine hC.2 _ (fK hCf) _ fun v hv => ?_
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Finset.mem_map_of_mem _ ha
    · rw [Finset.mem_singleton.1 hv]; exact Finset.mem_map_of_mem _ hb
  · have h1 : σ.map ι ∈ K := hfl _ fun a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
      by_cases hxy : x = y
      · subst hxy; rw [Finset.pair_eq_singleton]; exact (hv x.1).1 x.2
      · exact (hσ x hx y hy hxy).2
    obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset h1
    obtain ⟨C, rfl⟩ := back (fK hF)
    exact ⟨C, hF, Finset.map_subset_map.1 hsub⟩

end Dual

section Rows

open F1 F16 F18 F74 LAMPOLY

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- The labels of the row: the vertices of its label complex `Lam(j)`. -/
abbrev RowLabel (Q : CoxFactor) (j : ℕ) : Type := {O // O ∈ verts (Lam Q.cs Q.chi j)}

/-- The clusters of the row: the facets of `Lam(j)`, as sets of labels. -/
def rowClusters (Q : CoxFactor) (j : ℕ) : Set (Finset (RowLabel Q j)) := {C | C.map (Function.Embedding.subtype _) ∈ facets (Lam Q.cs Q.chi j)}

/-- Two labels are compatible: they are distinct and form a face of `Lam(j)`. -/
def rowComp (Q : CoxFactor) (j : ℕ) (x y : RowLabel Q j) : Prop := x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j

theorem isComplex_lam (Q : CoxFactor) (j : ℕ) : IsComplex (Lam Q.cs Q.chi j) :=
  OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)

/-- Pairwise compatible orbits form a face (the cluster complex is defined by pairs). -/
theorem flag_lam (Q : CoxFactor) (j : ℕ) (σ : Finset (AtomOf (Q.B →₀ ℝ)))
    (h : ∀ O ∈ σ, ∀ O' ∈ σ, ({O, O'} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) : σ ∈ Lam Q.cs Q.chi j := by
  classical
  have hG := F16.CpfApi.mem_gammaC_iff Q.chi
  have two : ∀ O ∈ σ, ∀ O' ∈ σ, ∀ a ∈ O.val, ∀ b ∈ O'.val, a ∈ ({O, O'} : Finset (AtomOf (Q.B →₀ ℝ))).biUnion AtomOf.val ∧
      b ∈ ({O, O'} : Finset (AtomOf (Q.B →₀ ℝ))).biUnion AtomOf.val := fun O _ O' _ a ha b hb =>
    ⟨Finset.mem_biUnion.2 ⟨O, by simp, ha⟩, Finset.mem_biUnion.2 ⟨O', by simp, hb⟩⟩
  refine mem_orb.2 ⟨fun O hO => (mem_orb.1 (h O hO O hO)).1 O (by simp), (hG _).2 ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩⟩
  · obtain ⟨O, hO, ha⟩ := Finset.mem_biUnion.1 ha
    exact ((hG _).1 (mem_orb.1 (h O hO O hO)).2).1 (two O hO O hO a ha a ha).1
  · obtain ⟨O, hO, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨O', hO', hb⟩ := Finset.mem_biUnion.1 hb
    exact ((hG _).1 (mem_orb.1 (h O hO O' hO')).2).2 a (two O hO O' hO' a ha b hb).1 b (two O hO O' hO' a ha b hb).2 hab

theorem row_flagClosed (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) :
    ∃ s, 2 * s = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ∧ SlantLocal.FlagClosed (rowClusters Q j) s (rowComp Q j) := by
  obtain ⟨s, h1, h2⟩ := flagClosed_of_dual (isComplex_lam Q j) (lam_regular Q j u h).1 (flag_lam Q j)
  obtain ⟨F, hF, -⟩ := HXT6.exists_facet_superset (isComplex_lam Q j).1
  exact ⟨s, by rw [← h1 F hF]; exact (lam_full Q j u h hF).2, h2⟩

/-- The same for each `j` for which `R^j` maps some cluster to itself. -/
theorem inv_flagClosed (Q : CoxFactor) (j : ℕ) {C : Finset (Q.B →₀ ℝ)} (hC : IsCluster Q.chi C) (hCj : C.image (Rphi Q.chi)^[j] = C) :
    ∃ s, SlantLocal.FlagClosed (rowClusters Q j) s (rowComp Q j) := by
  obtain ⟨s, -, h2⟩ := flagClosed_of_dual (isComplex_lam Q j) (lam_inv Q.cs Q.chi Q.irr hC hCj).1 (flag_lam Q j)
  exact ⟨s, h2⟩

end Rows

end RowCx

end

namespace L85SLANT

/-- For a number `z` of order `d` and `d ∣ d1`: `d1` is `d`, or `d` is odd and `d1 = 2d`, exactly when `d1` is the order of `z` or of `-z`. -/
theorem order_iff (z : ℂ) (d d1 : ℕ) (hz : orderOf z = d) (hdd : d ∣ d1) (h1 : 0 < d1) :
    (d1 = d ∨ (¬ 2 ∣ d ∧ d1 = 2 * d)) ↔ (d1 = orderOf z ∨ d1 = orderOf (-z)) := by
  have hodd : ¬ 2 ∣ d → orderOf (-z) = 2 * d := fun h2 => by
    have hm : orderOf (-1 : ℂ) = 2 := by
      rw [orderOf_neg_one]; simp [ringChar.eq_zero]
    have hc : Nat.Coprime (orderOf (-1 : ℂ)) (orderOf z) := by
      rw [hm, hz]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
    have := (Commute.all (-1 : ℂ) z).orderOf_mul_eq_mul_orderOf_of_coprime hc
    rwa [neg_one_mul, hm, hz] at this
  constructor
  · rintro (h | ⟨h2, h⟩)
    · exact Or.inl (h.trans hz.symm)
    · exact Or.inr (h.trans (hodd h2).symm)
  · rintro (h | h)
    · exact Or.inl (h.trans hz)
    · by_cases h2 : 2 ∣ d
      · left
        refine Nat.dvd_antisymm ?_ hdd
        rw [h]
        apply orderOf_dvd_of_pow_eq_one
        rw [Even.neg_pow (even_iff_two_dvd.2 h2), ← hz, pow_orderOf_eq_one]
      · exact Or.inr ⟨h2, h.trans (hodd h2)⟩

end L85SLANT

namespace L85SLANT

open Finset SlantClass SlantL85 F1 F16 F18 F74

/-- (H), that is `d1 ∣ lcm(2, d)`, holds exactly when `d1 = d`, or `d` is odd and `d1 = 2d`; and
exactly when `d1` is the order of `z` or of `-z`, for a complex number `z` of order `d`. -/
def HypothesisH : Prop :=
  (∀ d d1 : ℕ, d ∣ d1 → 0 < d1 → (d1 ∣ Nat.lcm 2 d ↔ d1 = d ∨ (¬ 2 ∣ d ∧ d1 = 2 * d))) ∧
  (∀ (z : ℂ) (d d1 : ℕ), orderOf z = d → d ∣ d1 → 0 < d1 →
    (d1 ∣ Nat.lcm 2 d ↔ (d1 = orderOf z ∨ d1 = orderOf (-z))))

def PhaseTime : Prop :=
  (∀ j L d1 : ℕ, 0 < L → d1 ∣ 2 * L → (Nat.gcd (2 * j) L ∣ 2 * L / d1 ↔ d1 ∣ Nat.lcm 2 (L / Nat.gcd j L))) ∧
  (∀ a b : ℤ, (∀ t t' : ℤ, t ≡ t' [ZMOD a] → t ≡ t' [ZMOD b]) ↔ b ∣ a)

def TwoLabels.{u} : Prop :=
  (∀ (β : Type u) [DecidableEq β] (comp : β → β → Prop) (rk : β → ℕ) (σ : Finset β), Clique comp σ →
    ∀ x y z w : β, x ∈ lkF comp σ → z ∈ lkF comp (insert x σ) → (∀ v ∈ lkF comp (insert x σ), v = z ∨ v = w) →
      y ∈ lkF comp σ → ¬ comp z y → rk y < rk z → rk x ≤ rk z → rk z < rk w → ¬ Exchange comp rk) ∧
  ¬ Exchange (fun a b : Fin 4 => (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)))
    (fun a : Fin 4 => if a = 0 then 0 else if a = 3 then 1 else if a = 1 then 2 else 3)

def PureWindows.{u} : Prop :=
  ∀ (β : Type u) [DecidableEq β] (comp : β → β → Prop) (rk : β → ℕ), (∀ a b, comp a b → comp b a) →
    (∀ a b, rk a = rk b → a = b) → ∀ s : ℕ, (∀ τ : Finset β, Clique comp τ → τ.card ≤ s) →
    (∀ σ, Clique comp σ → ∀ x ∈ lkF comp σ, ∀ z ∈ lkF comp (insert x σ), rk x ≤ rk z →
      (∃ y ∈ lkF comp σ, ¬ comp z y ∧ rk y < rk z) →
      ∃ F : Finset β, x ∈ F ∧ z ∉ F ∧ (∀ w ∈ F, w ∈ lkF comp σ) ∧ Clique comp (σ ∪ F) ∧ (σ ∪ F).card = s ∧
        ∀ w ∈ F, rk w < rk z ∨ w ∈ flagBase comp rk σ) →
    Exchange comp rk

def BaseForm.{u} : Prop :=
  ∀ (β : Type u) [DecidableEq β] (comp : β → β → Prop) (rk : β → ℕ) (σ : Finset β),
    ExchangeAt comp rk σ ↔ ∀ x ∈ lkF comp σ, ∀ z, rk x ≤ rk z →
      z ∈ flagBase comp rk (insert x σ) → z ∈ flagBase comp rk σ

def LaterLabel.{u} : Prop :=
  ∀ (β : Type u) [DecidableEq β] (comp : β → β → Prop) (rk : β → ℕ), (∀ a b, comp a b → comp b a) →
    ∀ (σ : Finset β) (x z b : β), x ∈ lkF comp σ → z ∈ flagBase comp rk (insert x σ) → rk x ≤ rk z →
      b ∈ flagBase comp rk σ → rk z < rk b → ExchangeAt comp rk (insert b σ) → z ∈ flagBase comp rk σ

def LocalConnected.{u} : Prop :=
  ∀ (β : Type u) [DecidableEq β] (comp : β → β → Prop) (rk : β → ℕ), (∀ a b, comp a b → comp b a) →
    (∀ a b, rk a = rk b → a = b) → ∀ s : ℕ, (∀ τ : Finset β, Clique comp τ → τ.card ≤ s) →
    (∀ τ : Finset β, Clique comp τ → ∃ F : Finset β, τ ⊆ F ∧ Clique comp F ∧ F.card = s) →
    (∀ σ : Finset β, Clique comp σ → σ.card + 3 ≤ s → LocalEx.Conn comp (lkF comp σ)) →
    (∀ σ : Finset β, Clique comp σ → σ.card + 2 = s → ExchangeAt comp rk σ) → Exchange comp rk

def PolygonPure.{u} : Prop :=
  ∀ (V : Type u) [DecidableEq V] (CL : Set (Finset V)) (s : ℕ) (r : V → ℕ), L85PURE.Closed CL s → L85PURE.Sep CL r →
    ∀ f : Finset V, (∀ P : Finset V, f ⊆ P → P.card + 2 = s → L85PURE.PureAt CL r P) → L85PURE.PureAt CL r f

def LocalPolygon.{u} : Prop :=
  ∀ (V : Type u) [DecidableEq V] (CL : Set (Finset V)) (s : ℕ) (comp : V → V → Prop) (rk : V → ℕ),
    SlantLocal.FlagClosed CL s comp → (∀ a b, rk a = rk b → a = b) →
    (Exchange comp rk ↔ ∀ P : Finset V, P.card + 2 = s → L85PURE.PureAt CL rk P)

def AtomJoin.{u} : Prop :=
  ∀ (α : Type u) [DecidableEq α] (P : ℕ → Set (Finset α) → Prop), SlantJoin.StepClosed P →
    ∀ Cls : ℕ → Set (Finset α) → Set α → Prop, ClassJoin.AtomClosed P Cls →
    ∀ (N n : ℕ) (K : Set (Finset α)) (A : Set α), A.Finite → A.ncard = N → Cls n K A → P n (ClassJoin.onVerts K A)

def SplitObstruction.{u} : Prop :=
  ∀ (α : Type u) [DecidableEq α] (n : ℕ), 2 ≤ n → ∀ (K : Set (Finset α)) (A B : Set α), Disjoint A B →
    (∀ F ∈ K, F.card = n → (∀ v ∈ F, v ∈ A) ∨ (∀ v ∈ F, v ∈ B)) →
    (∃ F ∈ K, F.card = n ∧ ∀ v ∈ F, v ∈ A) → (∃ F ∈ K, F.card = n ∧ ∀ v ∈ F, v ∈ B) → ¬ SlantJoin.Shellable n K

def OwnerRule.{u, v} : Prop :=
  ∀ (A : Type u) [DecidableEq A] (E : Type v) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (V : Finset A) (g : A → Module.Dual ℝ E) (h : A → ℝ) (K : Finset (Finset A)), OwnerShell.SimplePolytope V g h K →
    ∀ (R : Finset A) (n : ℕ) (φ : Module.Dual ℝ E), OwnerShell.OwnerDir V g h K R n φ →
      SlantJoin.PS n (OwnerShell.redK K R)

/-- the split rule. -/
def SplitRule.{u, v} : Prop :=
  ∀ (A : Type u) [DecidableEq A] (E : Type v) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (V : Finset A) (g : A → Module.Dual ℝ E) (h : A → ℝ) (K : Finset (Finset A)), OwnerShell.SimplePolytope V g h K →
    ∀ (R : Finset A) (n : ℕ), (∀ F ∈ K, F.card = Module.finrank ℝ E → (F ∩ R).card = n) →
      SlantJoin.PS n (OwnerShell.redK K R)

/-- a slant system and one split fan for each base window. -/
def SlantSplit.{u, v, w, x} : Prop :=
  ∀ (α : Type u) (β : Type v) [DecidableEq α] [DecidableEq β] [Finite α] [Finite β] (𝕜 : Type w) (E : Type x) [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E] (K : Set (Finset α)) (lab : α → β) (n : ℕ),
    Labelled K lab n → ∅ ∈ K → ∀ (M : SlantSystem K lab) (v : α → E) (Fl : Set (Submodule 𝕜 E)),
    (∀ s ∈ K, LinearIndependent 𝕜 fun a : s => v a) →
    (∀ ρ ∈ K, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V),
      Nonempty (SplitFan K lab v Fl ρ (M.B (ρ.image lab)) V)) →
    ∀ X ∈ Fl, SlantJoin.PureN (Module.finrank 𝕜 X) {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X} ∧
      SlantJoin.Shellable (Module.finrank 𝕜 X) {s | s ∈ K ∧ ∀ a ∈ s, v a ∈ X}

/-- (1) At a face `P` with `s - 2` labels whose link is finite, the
link is a polygon. (2) For each cyclic list `c` of its corners the condition of clause 9 at `P` says that the order grows the polygon as a path: each
initial segment is an arc, or it is two corners at distance 2 whose middle comes next. (3) So for finitely many labels the exchange rule says this at
each such face. -/
def LinkPolygon.{u} : Prop :=
  (∀ (V : Type u) [DecidableEq V] (CL : Set (Finset V)) (s : ℕ) (comp : V → V → Prop), SlantLocal.FlagClosed CL s comp →
    ∀ P : Finset V, Clique comp P → P.card + 2 = s → (lkF comp P).Finite →
      ∃ (n : ℕ) (c : ZMod n → V), LinkPath.IsPolygon CL comp P n c) ∧
  (∀ (V : Type u) [DecidableEq V] (CL : Set (Finset V)) (comp : V → V → Prop) (rk : V → ℕ), (∀ a b, rk a = rk b → a = b) →
    ∀ (P : Finset V) (n : ℕ) (c : ZMod n → V), LinkPath.IsPolygon CL comp P n c → (L85PURE.PureAt CL rk P ↔ LinkPath.GrowsAsPath c rk)) ∧
  (∀ (V : Type u) [DecidableEq V] [Finite V] (CL : Set (Finset V)) (s : ℕ) (comp : V → V → Prop) (rk : V → ℕ),
    SlantLocal.FlagClosed CL s comp → (∀ a b, rk a = rk b → a = b) →
    (Exchange comp rk ↔ ∀ P : Finset V, Clique comp P → P.card + 2 = s →
      ∀ (n : ℕ) (c : ZMod n → V), LinkPath.IsPolygon CL comp P n c → LinkPath.GrowsAsPath c rk))

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the label complex `Lam(j)` is the boundary of the dual of a simple polytope, and its facets and its compatibility relation
meet the conditions of Theorem 7. For a regular row `2 s` is the real dimension of the space `E(u, j)`. -/
def RowComplex : Prop :=
  (∀ (Q : CoxFactor) (j : ℕ) (C : Finset (Q.B →₀ ℝ)), IsCluster Q.chi C → C.image (Rphi Q.chi)^[j] = C →
    LAMPOLY.IsDualOfSimplePolytope (LAMPOLY.Lam Q.cs Q.chi j) ∧
      ∃ s, SlantLocal.FlagClosed (RowCx.rowClusters Q j) s (RowCx.rowComp Q j)) ∧
  (∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), LAMPOLY.RegularRow Q j u →
    LAMPOLY.IsDualOfSimplePolytope (LAMPOLY.Lam Q.cs Q.chi j) ∧
      ∃ s, 2 * s = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ∧ SlantLocal.FlagClosed (RowCx.rowClusters Q j) s (RowCx.rowComp Q j))

def UNIT_L85SLANT.{u, v, w, x} : Prop :=
  HypothesisH ∧ PhaseTime ∧ TwoLabels.{u} ∧ PureWindows.{u} ∧ BaseForm.{u} ∧ LaterLabel.{u} ∧ LocalConnected.{u} ∧
    PolygonPure.{u} ∧ LocalPolygon.{u} ∧ AtomJoin.{u} ∧ SplitObstruction.{u} ∧ OwnerRule.{u, v} ∧ SplitRule.{u, v} ∧ SlantSplit.{u, v, w, x} ∧
    LinkPolygon.{u} ∧ RowComplex

theorem unitProof_L85SLANT.{u, v, w, x} : UNIT_L85SLANT.{u, v, w, x} :=
  ⟨⟨H_iff, fun z d d1 hz hdd h1 => (H_iff d d1 hdd h1).trans (order_iff z d d1 hz hdd h1)⟩,
    ⟨phase_time_iff, modEq_imp_iff⟩,
    ⟨fun _ _ _ _ _ hσ _ _ _ _ => not_exchange_of_two hσ, example_two⟩,
    fun _ _ _ _ hs hinj _ => exchange_of_pure hs hinj,
    fun _ _ _ _ _ => exchangeAt_iff_base,
    fun _ _ _ _ hs _ _ _ _ => base_of_later hs,
    fun _ _ _ _ hs hinj _ => LocalEx.local_exchange hs hinj,
    fun _ _ _ _ _ hM hr => L85PURE.pure_of_rank_two hM hr,
    fun _ _ _ _ _ _ => SlantLocal.exchange_iff_polygon,
    fun _ _ _ hP _ hC => ClassJoin.atom_join hP hC,
    fun _ _ _ hn _ _ _ => ClassJoin.not_shellable_split hn,
    fun _ _ _ _ _ _ _ _ _ _ hP _ _ _ => OwnerShell.owner_shellable hP,
    fun _ _ _ _ _ _ _ _ _ _ hP _ _ => OwnerShell.split_shellable hP,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK he => slant_split hK he,
    ⟨fun _ _ _ _ _ h _ hP hc hfin => LinkPath.exists_polygon h hP hc hfin, fun _ _ _ _ _ hinj _ _ _ hg => LinkPath.pureAt_iff_path hinj hg,
      fun _ _ _ _ _ _ _ h hinj => LinkPath.exchange_iff_path h hinj⟩,
    ⟨fun Q j _ hC hCj => ⟨(LAMPOLY.lam_inv Q.cs Q.chi Q.irr hC hCj).1, RowCx.inv_flagClosed Q j hC hCj⟩,
      fun Q j u h => ⟨(LAMPOLY.lam_regular Q j u h).1, RowCx.row_flagClosed Q j u h⟩⟩⟩

end L85SLANT
