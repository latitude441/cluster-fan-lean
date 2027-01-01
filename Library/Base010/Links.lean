/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Defs
public import Library.Base010.Glue
public import Library.Base001.Sphere
public import Library.Base002.JoinLinks
public import Library.Base002.JoinChain
public import Library.Base002.CsContract
public import Library.Base004.RelPreds
public import Library.Base004.RelChain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10.Links

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- (suggested): the internal join `K ⋆ L = {s ∪ t : s ∈ K, t ∈ L}` of two complexes on `V`. -/
def ijoin (K L : Finset (Finset V)) : Finset (Finset V) :=
  (K ×ˢ L).image (fun p => p.1 ∪ p.2)

section Helpers

open Finset

theorem mem_ijoin (K L : Finset (Finset V)) (u : Finset V) :
    u ∈ ijoin K L ↔ ∃ a ∈ K, ∃ b ∈ L, a ∪ b = u := by
  unfold ijoin
  rw [mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_product] at hab
    exact ⟨a, hab.1, b, hab.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩

theorem mem_join' {A B : Type} [LinearOrder A] [LinearOrder B] (K : Finset (Finset A))
    (L : Finset (Finset B)) (u : Finset (A ⊕ₗ B)) :
    u ∈ join K L ↔ ∃ a ∈ K, ∃ b ∈ L, joinFace a b = u := by
  unfold join
  rw [mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_product] at hab
    exact ⟨a, hab.1, b, hab.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩

theorem mem_relabel' {A B : Type} [LinearOrder A] [LinearOrder B] (e : A ≃ B) (K : Finset (Finset A))
    (u : Finset B) : u ∈ relabel e K ↔ ∃ w ∈ K, w.map e.toEmbedding = u := by
  unfold relabel
  rw [mem_image]

/-- (suggested): the internal join of a `ℤ`-homology `p`-sphere and a `ℤ`-homology `q`-sphere on disjoint
vertex sets is a `ℤ`-homology `(p + q + 1)`-sphere. with `S` the vertex set of
`K`, pull `K` to `{x // x ∈ S}` and `L` to `{x // x ∉ S}` (`Finset.subtype`). -/
theorem ijoin_isHomologySphere [Fintype V] (hP : PushFacts) (K L : Finset (Finset V)) (p q : ℤ)
    (hK : IsHomologySphere K p) (hL : IsHomologySphere L q)
    (hKL : ∀ s ∈ K, ∀ t ∈ L, Disjoint s t) : IsHomologySphere (ijoin K L) (p + q + 1) := by
  classical
  set S : Finset V := K.biUnion id with hS
  have hKS : ∀ s ∈ K, ∀ x ∈ s, x ∈ S := fun s hs x hx => mem_biUnion.2 ⟨s, hs, hx⟩
  have hLS : ∀ t ∈ L, ∀ x ∈ t, x ∉ S := by
    intro t ht x hx hxS
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.1 hxS
    exact disjoint_left.1 (hKL s hs t ht) hxs hx
  let fA : {x // x ∈ S} ↪o V := OrderEmbedding.subtype (fun x => x ∈ S)
  let fB : {x // x ∉ S} ↪o V := OrderEmbedding.subtype (fun x => x ∉ S)
  let K' : Finset (Finset {x // x ∈ S}) := K.image (fun s => s.subtype (· ∈ S))
  let L' : Finset (Finset {x // x ∉ S}) := L.image (fun t => t.subtype (· ∉ S))
  have hpK : push fA K' = K := by
    unfold push
    rw [image_image]
    conv_rhs => rw [← image_id (s := K)]
    apply image_congr
    intro s hs
    exact subtype_map_of_mem (hKS s hs)
  have hpL : push fB L' = L := by
    unfold push
    rw [image_image]
    conv_rhs => rw [← image_id (s := L)]
    apply image_congr
    intro t ht
    exact subtype_map_of_mem (hLS t ht)
  have hK' : IsHomologySphere K' p :=
    (hP.push_isHomologySphere _ V fA K' p).1 (by rw [hpK]; exact hK)
  have hL' : IsHomologySphere L' q :=
    (hP.push_isHomologySphere _ V fB L' q).1 (by rw [hpL]; exact hL)
  let e : ({x // x ∈ S} ⊕ₗ {x // x ∉ S}) ≃ V :=
    (toLex.symm).trans (Equiv.sumCompl (fun x => x ∈ S))
  have key : ∀ (a : Finset {x // x ∈ S}) (b : Finset {x // x ∉ S}),
      (joinFace a b).map e.toEmbedding =
        a.map (Function.Embedding.subtype _) ∪ b.map (Function.Embedding.subtype _) := by
    intro a b
    ext x
    simp only [joinFace, mem_map, mem_union, mem_disjSum, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rcases z with z | z
      · left
        exact ⟨z, by simpa using hz, rfl⟩
      · right
        exact ⟨z, by simpa using hz, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨toLex (Sum.inl z), ⟨Sum.inl z, by simpa using hz, rfl⟩, rfl⟩
      · exact ⟨toLex (Sum.inr z), ⟨Sum.inr z, by simpa using hz, rfl⟩, rfl⟩
  have hrel : relabel e (join K' L') = ijoin K L := by
    ext u
    rw [mem_ijoin]
    rw [mem_relabel']
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_join' _ _ _).1 hw
      refine ⟨a.map (Function.Embedding.subtype _), ?_, b.map (Function.Embedding.subtype _), ?_,
        (key a b).symm⟩
      · have h1 := mem_image_of_mem (Finset.map fA.toEmbedding) ha
        rw [← hpK]
        exact h1
      · have h1 := mem_image_of_mem (Finset.map fB.toEmbedding) hb
        rw [← hpL]
        exact h1
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨joinFace (s.subtype (· ∈ S)) (t.subtype (· ∉ S)),
        (mem_join' _ _ _).2 ⟨_, mem_image_of_mem _ hs, _, mem_image_of_mem _ ht, rfl⟩, ?_⟩
      rw [key, subtype_map_of_mem (hKS s hs), subtype_map_of_mem (hLS t ht)]
  rw [← hrel]
  have h1 := F2.JoinLinks.join_isHomologySphere'
    (F2.JoinChain.joinVanishProp_of F2.CsContract.contractProp F2.CsContract.contractProp)
    F2.JoinChain.joinTopProp K' L' p q hK' hL'
  exact (F4.RelPreds.relabel_isHomologySphere' e F4.RelChain.relHomologyProp _ _).2 h1

theorem mem_bdSimplex {W : Type} [LinearOrder W] (σ a : Finset W) :
    a ∈ bdSimplex σ ↔ a ⊆ σ ∧ a ≠ σ := by
  simp [bdSimplex]

theorem linkNew_of' (hP : PushFacts) (hB : BdSimplexSphereProp) (hMem : StellarMemProp) :
    LinkNewProp := by
  intro W _ _ Δ d hΔ τ hτ hτne n hn s hs hns
  have hdc := hΔ.1.2
  have hnτ : n ∉ τ := hn τ hτ
  rw [hMem W Δ τ n] at hs
  rcases hs with ⟨hsΔ, -⟩ | ⟨α, hα, β, hβ, rfl⟩
  · exact absurd hns (hn _ hsΔ)
  obtain ⟨hβΔ, hβτ, hβτΔ⟩ := (F1.Sphere.mem_link _ _ _).1 hβ
  have hnβ : n ∉ β := hn β hβΔ
  have hτβ : τ ∪ β ∈ Δ := by rw [union_comm]; exact hβτΔ
  have hα1 : ∀ x, x ∈ α → x ∈ τ := fun x h => hα.1 h
  have hβ1 : ∀ x, x ∈ β → x ∉ τ := fun x h => disjoint_left.1 hβτ h
  have hnτ1 : ∀ x, x ∈ τ → x ≠ n := fun x h e => hnτ (e ▸ h)
  have hnβ1 : ∀ x, x ∈ β → x ≠ n := fun x h e => hnβ (e ▸ h)
  have hlink : link (stellar Δ τ n) (insert n (α ∪ β)) =
      ijoin (bdSimplex (τ \ α)) (link Δ (τ ∪ β)) := by
    ext t
    rw [F1.Sphere.mem_link, mem_ijoin]
    constructor
    · rintro ⟨-, hts, hU⟩
      have hts1 : ∀ x, x ∈ t → x ∉ insert n (α ∪ β) := fun x h => disjoint_left.1 hts h
      rw [hMem W Δ τ n] at hU
      rcases hU with ⟨hU, -⟩ | ⟨α2, hα2, β2, hβ2, hEq⟩
      · exact absurd (mem_union_right t (mem_insert_self n (α ∪ β))) (hn _ hU)
      obtain ⟨hβ2Δ, hβ2τ, hβ2τΔ⟩ := (F1.Sphere.mem_link _ _ _).1 hβ2
      have hpt : ∀ x, x ∈ t ∪ insert n (α ∪ β) ↔ x ∈ insert n (α2 ∪ β2) := fun x => by rw [hEq]
      have hα21 : ∀ x, x ∈ α2 → x ∈ τ := fun x h => hα2.1 h
      have hβ21 : ∀ x, x ∈ β2 → x ∉ τ := fun x h => disjoint_left.1 hβ2τ h
      refine ⟨t ∩ τ, ?_, t \ τ, ?_, by rw [union_comm]; exact sdiff_union_inter t τ⟩
      · rw [mem_bdSimplex]
        constructor
        · intro x hx
          have a1 := hts1 x
          simp only [mem_inter, mem_insert, mem_union] at hx a1
          rw [mem_sdiff]
          clear * - hx a1
          tauto
        · intro h
          apply hα2.2
          intro x hx
          have a1 := hpt x; have a2 := hα1 x; have a3 := hβ21 x; have a4 := hnτ1 x
          have a5 : x ∈ t ∩ τ ↔ x ∈ τ \ α := by rw [h]
          simp only [mem_inter, mem_insert, mem_union, mem_sdiff] at a1 a5
          clear * - a1 a2 a3 a4 a5 hx
          tauto
      · rw [F1.Sphere.mem_link]
        refine ⟨hdc _ hβ2Δ _ ?_, ?_, hdc _ hβ2τΔ _ ?_⟩
        · intro x hx
          have a1 := hpt x; have a2 := hts1 x; have a3 := hα21 x
          simp only [mem_insert, mem_union, mem_sdiff] at a1 a2 hx
          clear * - a1 a2 a3 hx
          tauto
        · rw [disjoint_left]
          intro x hx hx2
          have a2 := hts1 x
          simp only [mem_insert, mem_union, mem_sdiff] at a2 hx hx2
          clear * - a2 hx hx2
          tauto
        · intro x hx
          have a1 := hpt x; have a2 := hts1 x; have a3 := hα21 x; have a4 := hnβ1 x
          simp only [mem_insert, mem_union, mem_sdiff] at a1 a2 hx ⊢
          clear * - a1 a2 a3 a4 hx
          tauto
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [mem_bdSimplex] at ha
      obtain ⟨hbΔ, hbτβ, hbτβΔ⟩ := (F1.Sphere.mem_link _ _ _).1 hb
      have ha1 : ∀ x, x ∈ a → x ∈ τ ∧ x ∉ α := fun x h => mem_sdiff.1 (ha.1 h)
      have hb1 : ∀ x, x ∈ b → x ∉ τ ∧ x ∉ β := fun x h =>
        ⟨fun h' => disjoint_left.1 hbτβ h (mem_union_left _ h'),
          fun h' => disjoint_left.1 hbτβ h (mem_union_right _ h')⟩
      have hnb : n ∉ b := hn b hbΔ
      have hnb1 : ∀ x, x ∈ b → x ≠ n := fun x h e => hnb (e ▸ h)
      have hane : ¬ τ \ α ⊆ a := fun h => ha.2 (subset_antisymm ha.1 h)
      refine ⟨?_, ?_, ?_⟩
      · rw [hMem W Δ τ n]
        left
        refine ⟨hdc _ hbτβΔ _ ?_, ?_⟩
        · intro x hx
          have a1 := ha1 x
          simp only [mem_union] at hx ⊢
          clear * - a1 hx
          tauto
        · intro h
          apply hane
          intro x hx
          have a1 := hb1 x; have a2 := @h x
          simp only [mem_union, mem_sdiff] at a2 hx
          clear * - a1 a2 hx
          tauto
      · rw [disjoint_left]
        intro x hx hx2
        have a1 := ha1 x; have a2 := hb1 x; have a3 := hnτ1 x; have a4 := hnb1 x
        have a5 := hα1 x; have a6 := hβ1 x
        simp only [mem_insert, mem_union] at hx hx2
        clear * - a1 a2 a3 a4 a5 a6 hx hx2
        tauto
      · rw [hMem W Δ τ n]
        right
        refine ⟨α ∪ a, ⟨union_subset hα.1 (ha.1.trans sdiff_subset), ?_⟩, β ∪ b, ?_, ?_⟩
        · intro h
          apply hane
          intro x hx
          have a2 := @h x
          simp only [mem_union, mem_sdiff] at a2 hx
          clear * - a2 hx
          tauto
        · rw [F1.Sphere.mem_link]
          refine ⟨hdc _ hbτβΔ _ ?_, disjoint_union_left.2 ⟨hβτ,
            disjoint_of_subset_right subset_union_left hbτβ⟩, hdc _ hbτβΔ _ ?_⟩
          · intro x hx
            simp only [mem_union] at hx ⊢
            clear * - hx
            tauto
          · intro x hx
            simp only [mem_union] at hx ⊢
            clear * - hx
            tauto
        · ext x
          simp only [mem_union, mem_insert]
          clear * -
          tauto
  have hτα : (τ \ α).Nonempty := sdiff_nonempty.2 hα.2
  have hS1 := hB W (τ \ α) hτα
  have hS2 := F1.Sphere.sphere_link Δ d (τ ∪ β) hΔ hτβ
  have hKL : ∀ a ∈ bdSimplex (τ \ α), ∀ b ∈ link Δ (τ ∪ β), Disjoint a b := by
    intro a ha b hb
    rw [mem_bdSimplex] at ha
    have hb2 := ((F1.Sphere.mem_link _ _ _).1 hb).2.1
    exact disjoint_of_subset_left (ha.1.trans sdiff_subset)
      (disjoint_of_subset_right subset_union_left hb2).symm
  have hJ := ijoin_isHomologySphere hP _ _ _ _ hS1 hS2 hKL
  rw [hlink]
  have hnαβ : n ∉ α ∪ β := by
    rw [mem_union]; exact fun h => h.elim (fun h => hnτ (hα.1 h)) hnβ
  have hαβ : Disjoint α β := disjoint_of_subset_left hα.1 hβτ.symm
  have hcard : ((insert n (α ∪ β)).card : ℤ) = 1 + α.card + β.card := by
    rw [card_insert_of_notMem hnαβ, card_union_of_disjoint hαβ]; push_cast; ring
  have hc1 : ((τ \ α).card : ℤ) = τ.card - α.card := by
    rw [card_sdiff_of_subset hα.1, Nat.cast_sub (card_le_card hα.1)]
  have hc2 : ((τ ∪ β).card : ℤ) = τ.card + β.card := by
    rw [card_union_of_disjoint hβτ.symm]; push_cast; ring
  have e : d - ((insert n (α ∪ β)).card : ℤ) =
      ((τ \ α).card : ℤ) - 2 + (d - ((τ ∪ β).card : ℤ)) + 1 := by
    rw [hcard, hc1, hc2]; ring
  rw [e]
  exact hJ

/-- A face without the new vertex is a face of the stellar subdivision iff it is an old face not containing `τ`. -/
theorem mem_stellar_of_not_mem {W : Type} [LinearOrder W] (hMem : StellarMemProp) (Δ : Finset (Finset W))
    (τ : Finset W) (n : W)
    (ρ : Finset W) (hρ : n ∉ ρ) : ρ ∈ stellar Δ τ n ↔ ρ ∈ Δ ∧ ¬ τ ⊆ ρ := by
  rw [hMem W Δ τ n ρ]
  constructor
  · rintro (h | ⟨α, -, β, -, rfl⟩)
    · exact h
    · exact absurd (mem_insert_self n _) hρ
  · exact Or.inl

theorem linkOld_of' (hMem : StellarMemProp) : LinkOldProp := by
  intro W _ Δ τ n hΔ hτ hτne hn s hs hns
  have hsO := (mem_stellar_of_not_mem hMem Δ τ n s hns).1 hs
  have hdc := hΔ.2
  have hnτ : n ∉ τ := hn τ hτ
  refine ⟨hsO.1, hsO.2, ?_, ?_⟩
  · intro hsτ
    ext t
    rw [F1.Sphere.mem_link, F1.Sphere.mem_link]
    constructor
    · rintro ⟨-, hts, hU⟩
      rw [hMem W Δ τ n] at hU
      rcases hU with ⟨hU, -⟩ | ⟨α, hα, β, hβ, hEq⟩
      · exact ⟨hdc _ hU t subset_union_left, hts, hU⟩
      · exfalso
        obtain ⟨-, -, hβτΔ⟩ := (F1.Sphere.mem_link _ _ _).1 hβ
        apply hsτ
        apply hdc _ hβτΔ
        intro x hx
        have hpt : x ∈ t ∪ s ↔ x ∈ insert n (α ∪ β) := by rw [hEq]
        have h1 : x ∈ α → x ∈ τ := fun h => hα.1 h
        have h2 : x ∈ s → x ≠ n := fun h e => hns (e ▸ h)
        simp only [mem_union, mem_insert] at hx hpt ⊢
        clear * - hx hpt h1 h2
        tauto
    · rintro ⟨htΔ, hts, hU⟩
      have hτU : ¬ τ ⊆ t ∪ s := fun h => hsτ (hdc _ hU _ (union_subset subset_union_right h))
      have hnt : n ∉ t := fun h => hn _ htΔ h
      have hnU : n ∉ t ∪ s := fun h => hn _ hU h
      exact ⟨(mem_stellar_of_not_mem hMem Δ τ n t hnt).2 ⟨htΔ, fun h => hτU (h.trans subset_union_left)⟩,
        hts, (mem_stellar_of_not_mem hMem Δ τ n _ hnU).2 ⟨hU, hτU⟩⟩
  · intro hsτ
    have hσ : τ \ s ∈ link Δ s := by
      rw [F1.Sphere.mem_link]
      refine ⟨hdc _ hτ _ sdiff_subset, sdiff_disjoint, ?_⟩
      rw [sdiff_union_self_eq_union, union_comm]; exact hsτ
    have hLL : link (link Δ s) (τ \ s) = link Δ (s ∪ τ) := by
      rw [F1.Sphere.link_link Δ s _ hΔ hσ, union_sdiff_self_eq_union]
    have hnL : ∀ t ∈ link Δ s, n ∉ t := fun t ht => hn t ((F1.Sphere.mem_link _ _ _).1 ht).1
    have hne : (τ \ s).Nonempty := sdiff_nonempty.2 hsO.2
    refine ⟨?_, hσ, hne, hnL⟩
    ext t
    rw [F1.Sphere.mem_link, hMem W (link Δ s) (τ \ s) n t, hLL]
    by_cases hnt : n ∈ t
    · have hL : ¬ (t ∈ link Δ s ∧ ¬ τ \ s ⊆ t) := fun h => hnL t h.1 hnt
      simp only [hL, false_or]
      have hnU : n ∈ t ∪ s := mem_union_left _ hnt
      constructor
      · rintro ⟨-, hts, hU⟩
        rw [hMem W Δ τ n] at hU
        rcases hU with ⟨hU, -⟩ | ⟨α, hα, β, hβ, hEq⟩
        · exact absurd hnU (hn _ hU)
        obtain ⟨hβΔ, hβτ, hβτΔ⟩ := (F1.Sphere.mem_link _ _ _).1 hβ
        have hpt : ∀ x, x ∈ t ∪ s ↔ x ∈ insert n (α ∪ β) := fun x => by rw [hEq]
        have hα1 : ∀ x, x ∈ α → x ∈ τ := fun x h => hα.1 h
        have hβ1 : ∀ x, x ∈ β → x ∉ τ := fun x h => disjoint_left.1 hβτ h
        have hts1 : ∀ x, x ∈ t → x ∉ s := fun x h => disjoint_left.1 hts h
        have hns1 : ∀ x, x ∈ s → x ≠ n := fun x h e => hns (e ▸ h)
        refine ⟨α \ s, ⟨sdiff_subset_sdiff hα.1 le_rfl, ?_⟩, β \ s, ?_, ?_⟩
        · intro h
          apply hα.2
          intro x hx
          have a1 := hpt x; have a2 := hα1 x; have a3 := hβ1 x; have a4 := hns1 x; have a5 := @h x
          simp only [mem_union, mem_insert, mem_sdiff] at a1 a5 hx ⊢
          clear * - a1 a2 a3 a4 a5 hx
          tauto
        · rw [F1.Sphere.mem_link]
          refine ⟨hdc _ hβΔ _ sdiff_subset,
            disjoint_union_right.2 ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hβτ⟩,
            hdc _ hβτΔ _ ?_⟩
          intro x hx
          have a1 := hpt x; have a2 := hα1 x; have a4 := hns1 x
          simp only [mem_union, mem_insert, mem_sdiff] at a1 hx ⊢
          clear * - a1 a2 a4 hx
          tauto
        · ext x
          have a1 := hpt x; have a2 := hts1 x
          have hxn : x = n → x ∈ t := fun e => e ▸ hnt
          simp only [mem_union, mem_insert, mem_sdiff] at a1 ⊢
          clear * - a1 a2 hxn
          tauto
      · rintro ⟨α', hα', β', hβ', rfl⟩
        obtain ⟨hβ'Δ, hβ'sτ, hβ'Δ2⟩ := (F1.Sphere.mem_link _ _ _).1 hβ'
        have hα1 : ∀ x, x ∈ α' → x ∈ τ ∧ x ∉ s := fun x h => mem_sdiff.1 (hα'.1 h)
        have hβ1 : ∀ x, x ∈ β' → x ∉ s ∧ x ∉ τ := fun x h =>
          ⟨fun h' => disjoint_left.1 hβ'sτ h (mem_union_left _ h'),
            fun h' => disjoint_left.1 hβ'sτ h (mem_union_right _ h')⟩
        have hnτ1 : ∀ x, x ∈ τ → x ≠ n := fun x h e => hnτ (e ▸ h)
        have hns1 : ∀ x, x ∈ s → x ≠ n := fun x h e => hns (e ▸ h)
        have hτα : ¬ τ ⊆ α' := fun h => hα'.2 (sdiff_subset.trans h)
        refine ⟨?_, ?_, ?_⟩
        · rw [hMem W Δ τ n]
          right
          refine ⟨α', ⟨hα'.1.trans sdiff_subset, hτα⟩, β', ?_, rfl⟩
          rw [F1.Sphere.mem_link]
          refine ⟨hβ'Δ, disjoint_of_subset_right subset_union_right hβ'sτ, hdc _ hβ'Δ2 _ ?_⟩
          exact union_subset_union le_rfl subset_union_right
        · rw [disjoint_left]
          intro x hx hxs
          have a2 := hα1 x; have a3 := hβ1 x; have a4 := hns1 x
          simp only [mem_union, mem_insert] at hx
          clear * - hx hxs a2 a3 a4
          tauto
        · rw [hMem W Δ τ n]
          right
          refine ⟨α' ∪ (s ∩ τ), ⟨union_subset (hα'.1.trans sdiff_subset) inter_subset_right, ?_⟩,
            β' ∪ (s \ τ), ?_, ?_⟩
          · intro h
            apply hα'.2
            intro x hx
            have a2 := hα1 x; have a5 := @h x
            simp only [mem_union, mem_inter, mem_sdiff] at a5 hx ⊢
            clear * - a2 a5 hx
            tauto
          · rw [F1.Sphere.mem_link]
            refine ⟨hdc _ hβ'Δ2 _ ?_, ?_, hdc _ hβ'Δ2 _ ?_⟩
            · intro x hx
              simp only [mem_union, mem_sdiff] at hx ⊢
              clear * - hx
              tauto
            · rw [disjoint_left]
              intro x hx hxτ
              have a3 := hβ1 x
              simp only [mem_union, mem_sdiff] at hx
              clear * - a3 hx hxτ
              tauto
            · intro x hx
              simp only [mem_union, mem_sdiff] at hx ⊢
              clear * - hx
              tauto
          · ext x
            simp only [mem_union, mem_insert, mem_inter, mem_sdiff]
            tauto
    · have hnU : n ∉ t ∪ s := by
        rw [mem_union]; exact fun h => h.elim hnt hns
      rw [mem_stellar_of_not_mem hMem Δ τ n t hnt, mem_stellar_of_not_mem hMem Δ τ n _ hnU,
        F1.Sphere.mem_link]
      have hR : ¬ ∃ α, α ⊂ τ \ s ∧ ∃ β ∈ link Δ (s ∪ τ), t = insert n (α ∪ β) := by
        rintro ⟨α, -, β, -, rfl⟩; exact hnt (mem_insert_self _ _)
      simp only [hR, or_false]
      have key : τ \ s ⊆ t ↔ τ ⊆ t ∪ s := by
        constructor
        · intro h x hx
          by_cases hxs : x ∈ s
          · exact mem_union_right _ hxs
          · exact mem_union_left _ (h (mem_sdiff.2 ⟨hx, hxs⟩))
        · intro h x hx
          rw [mem_sdiff] at hx
          rcases mem_union.1 (h hx.1) with h | h
          · exact h
          · exact absurd h hx.2
      rw [key]
      constructor
      · rintro ⟨⟨htΔ, -⟩, hts, hU, hτU⟩
        exact ⟨⟨htΔ, hts, hU⟩, hτU⟩
      · rintro ⟨⟨htΔ, hts, hU⟩, hτU⟩
        exact ⟨⟨htΔ, fun h => hτU (h.trans subset_union_left)⟩, hts, hU, hτU⟩

end Helpers

/-- links of the faces through the new vertex. -/
theorem linkNew_of (hP : PushFacts) (hB : BdSimplexSphereProp) (hMem : StellarMemProp) :
    LinkNewProp := by
  exact linkNew_of' hP hB hMem

/-- links of the faces without the new vertex. -/
theorem linkOld_of (hMem : StellarMemProp) : LinkOldProp := by
  exact linkOld_of' hMem

end F10.Links
