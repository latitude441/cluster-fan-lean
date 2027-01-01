/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.Base002.JoinLinks
public import Library.Base011.Main
public import Library.Base010.Glueing
public import Library.Base010.PureConn
public import Library.StepsL1l.M001

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40ADM

/-- A coordinate value of `W_O = W_N`: `z` is `0`, `s σ` the sign `σ` (`true` = `+`), `T` the top. -/
inductive WO where
  | z
  | s (sgn : Bool)
  | T
  deriving DecidableEq, Fintype

/-- The order of `W_O = W_N`: `0` below all, `T` above all, `+` and `-` incomparable. -/
def WO.le : WO → WO → Bool
  | .z, _ => true
  | _, .T => true
  | .s σ, .s σ' => decide (σ = σ')
  | _, _ => false

/-- A coordinate value of `W_E`: `bot`, `h ±`, the item `i(o, h)`, `o ±`, `top` (`true` = `+`). -/
inductive WE where
  | bot
  | h (sgn : Bool)
  | i (ori hlf : Bool)
  | o (sgn : Bool)
  | top
  deriving DecidableEq, Fintype

/-- The order of `W_E`: `bot` below all, `top` above all, `h±` below `o+` and `o-`, `i(o, h)` below `o_o` only. -/
def WE.le : WE → WE → Bool
  | .bot, _ => true
  | _, .top => true
  | .h σ, .h σ' => decide (σ = σ')
  | .h _, .o _ => true
  | .i x y, .i x' y' => decide (x = x' ∧ y = y')
  | .i x _, .o x' => decide (x = x')
  | .o σ, .o σ' => decide (σ = σ')
  | _, _ => false

/-- An element of `W_O^a × W_N^b × W_E^c`: PO, NO and PE coordinates. -/
inductive El (a b c : ℕ) where
  | mk (po : Fin a → WO) (no : Fin b → WO) (pe : Fin c → WE)
  deriving DecidableEq, Fintype

/-- this one comes from an enumeration. -/
noncomputable instance (a b c : ℕ) : LinearOrder (El a b c) :=
  LinearOrder.lift' (Fintype.equivFin (El a b c)) (Fintype.equivFin (El a b c)).injective

variable {a b c : ℕ}

/-- The product order of `W_O^a × W_N^b × W_E^c`. -/
def pLe : El a b c → El a b c → Bool
  | .mk p n e, .mk p' n' e' =>
      decide (∀ k, (p k).le (p' k) = true) && decide (∀ k, (n k).le (n' k) = true) &&
        decide (∀ u, (e u).le (e' u) = true)

/-- F-label: PO a signed set of size `≡ pA (mod 2)`, NO all `0`, PE in `{bot, o±}`, not both parts empty. -/
def isF (pA : ℕ) : El a b c → Bool
  | .mk p n e =>
      decide (∀ k, p k ≠ .T) && decide ((Finset.univ.filter (fun k => p k ≠ .z)).card % 2 = pA) &&
        decide (∀ k, n k = .z) && decide (∀ u, e u = .bot ∨ ∃ σ, e u = .o σ) &&
          !(decide (∀ k, p k = .z) && decide (∀ u, e u = .bot))

/-- Cap: PO and NO all `0`, PE in `{bot}` or items, not all `bot`. -/
def isCap : El a b c → Bool
  | .mk p n e =>
      decide (∀ k, p k = .z) && decide (∀ k, n k = .z) &&
        decide (∀ u, e u = .bot ∨ ∃ x y, e u = .i x y) && decide (∃ u, e u ≠ .bot)

/-- D-element: PO all `±`, NO all `±`, PE in `{h±, o±}`. -/
def isD : El a b c → Bool
  | .mk p n e =>
      decide (∀ k, ∃ σ, p k = .s σ) && decide (∀ k, ∃ σ, n k = .s σ) &&
        decide (∀ u, ∃ σ, e u = .h σ ∨ e u = .o σ)

/-- T-label: PO all `T`, NO in `{±, T}` with non-`T` part of size `≡ pB (mod 2)`, PE in `{h±, top}`, not both
parts empty. -/
def isT (pB : ℕ) : El a b c → Bool
  | .mk p n e =>
      decide (∀ k, p k = .T) && decide (∀ k, n k ≠ .z) &&
        decide ((Finset.univ.filter (fun k => n k ≠ .T)).card % 2 = pB) &&
          decide (∀ u, e u = .top ∨ ∃ σ, e u = .h σ) &&
            !(decide (∀ k, n k = .T) && decide (∀ u, e u = .top))

/-- The elements of `P(pA, pB, κ; a, b, c)` (caps only when `κ = yes`). -/
def famP (a b c pA pB : ℕ) (kappa : Bool) : Finset (El a b c) :=
  Finset.univ.filter (fun x => (isF pA x || (kappa && isCap x) || isD x || isT pB x) = true)

/-- `Δ P`: the order complex of `P` (the pairwise comparable subsets, the empty chain included). -/
def DeltaP (a b c pA pB : ℕ) (kappa : Bool) : Finset (Finset (El a b c)) :=
  (famP a b c pA pB kappa).powerset.filter
    (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, pLe x x' = true ∨ pLe x' x = true)

/-- The admissible families: `pA, pB ∈ {0, 1}`, `a - pA` and `b - pB` odd (the parity rule), `κ = yes` exactly when
`pA = 1`. -/
def Admissible (a b pA pB : ℕ) (kappa : Bool) : Prop :=
  pA ≤ 1 ∧ pB ≤ 1 ∧ (a + pA) % 2 = 1 ∧ (b + pB) % 2 = 1 ∧ (kappa = true ↔ pA = 1)

/-- a, b, c)`, `Δ P` is pure and CM over `ℤ` of dimension
`⌊a/2⌋ + ⌊b/2⌋ + c`. -/
def CMADM : Prop :=
  ∀ (a b c pA pB : ℕ) (kappa : Bool), Admissible a b pA pB kappa →
    F1.IsPure (DeltaP a b c pA pB kappa) ∧ F1.IsCM (DeltaP a b c pA pB kappa) ∧
      F1.dim (DeltaP a b c pA pB kappa) = ((a / 2 : ℕ) : ℤ) + ((b / 2 : ℕ) : ℤ) + (c : ℤ)

end L40ADM

namespace CMADMAux

/-- The order complex on an arbitrary finite subset of a partially ordered type. -/
noncomputable def orderComplex {α : Type*} [PartialOrder α] (A : Finset α) :
    Finset (Finset α) := by
  classical
  exact A.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)

theorem mem_orderComplex {α : Type*} [PartialOrder α] {A C : Finset α} :
    C ∈ orderComplex A ↔ C ⊆ A ∧ ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x := by
  classical
  simp [orderComplex]

/-- Two chains on opposite sides of a cut concatenate whenever all cross pairs are ordered. -/
theorem union_chain_iff {α : Type*} [PartialOrder α] [DecidableEq α] {A C D : Finset α}
    (sep : ∀ x ∈ C, ∀ y ∈ D, x ≤ y) :
    C ∪ D ∈ orderComplex A ↔ C ∈ orderComplex A ∧ D ∈ orderComplex A := by
  classical
  simp only [mem_orderComplex, Finset.union_subset_iff, Finset.mem_union]
  grind

/-- For an inserted pivot, the remaining chain is the union of its two strict interval pieces. -/
theorem pivot_chain_iff {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] {A C : Finset α} {v : α} (hv : v ∈ A) (hcv : v ∉ C) :
    insert v C ∈ orderComplex A ↔
      ∃ L ∈ orderComplex (A.filter (· < v)), ∃ U ∈ orderComplex (A.filter (v < ·)), C = L ∪ U := by
  classical
  constructor
  · intro h
    obtain ⟨ha, hc⟩ := mem_orderComplex.mp h
    have hA : C ⊆ A := fun x hx => ha (Finset.mem_insert_of_mem hx)
    have hC : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x := fun x hx y hy =>
      hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    refine ⟨C.filter (· < v), mem_orderComplex.mpr ⟨?_, ?_⟩,
      C.filter (v < ·), mem_orderComplex.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hx, hvx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA hx, hvx⟩
    · intro x hx y hy
      exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · intro x hx
      obtain ⟨hx, hvx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA hx, hvx⟩
    · intro x hx y hy
      exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hne : x ≠ v := fun he => hcv (he ▸ hx)
        rcases hc x (Finset.mem_insert_of_mem hx) v (Finset.mem_insert_self ..) with h | h
        · exact Or.inl ⟨hx, lt_of_le_of_ne h hne⟩
        · exact Or.inr ⟨hx, lt_of_le_of_ne h (Ne.symm hne)⟩
      · rintro (h | h) <;> exact h.1
  · rintro ⟨L, hL, U, hU, rfl⟩
    obtain ⟨hLa, hLc⟩ := mem_orderComplex.mp hL
    obtain ⟨hUa, hUc⟩ := mem_orderComplex.mp hU
    have hl : ∀ x ∈ L, x < v := fun x hx => (Finset.mem_filter.mp (hLa hx)).2
    have hu : ∀ x ∈ U, v < x := fun x hx => (Finset.mem_filter.mp (hUa hx)).2
    have hvL : L ∈ orderComplex A := mem_orderComplex.mpr
      ⟨fun x hx => (Finset.mem_filter.mp (hLa hx)).1, hLc⟩
    have hvU : U ∈ orderComplex A := mem_orderComplex.mpr
      ⟨fun x hx => (Finset.mem_filter.mp (hUa hx)).1, hUc⟩
    have H := mem_orderComplex.mp ((union_chain_iff (fun x hx y hy =>
      (lt_trans (hl x hx) (hu y hy)).le)).mpr ⟨hvL, hvU⟩)
    apply mem_orderComplex.mpr
    refine ⟨Finset.insert_subset hv H.1, ?_⟩
    intro x hx y hy
    have hcomp (z : α) (hz : z ∈ L ∪ U) : v ≤ z ∨ z ≤ v := by
      rcases Finset.mem_union.mp hz with h | h
      · exact Or.inr (hl _ h).le
      · exact Or.inl (hu _ h).le
    have hx' := Finset.mem_insert.mp hx
    have hy' := Finset.mem_insert.mp hy
    rcases hx' with ex | hLx <;> rcases hy' with ey | hLy
    · rw [ex, ey]; exact Or.inl le_rfl
    · rw [ex]; exact hcomp y hLy
    · rw [ey]; exact (hcomp x hLx).symm
    · exact H.2 x hLx y hLy

theorem link_pivot_iff {α : Type*} [PartialOrder α] [DecidableLT α] (ord : LinearOrder α)
    {A C : Finset α} {v : α} (hv : v ∈ A) :
    C ∈ @F1.link α ord (orderComplex A) {v} ↔
      ∃ L ∈ orderComplex (A.filter (· < v)), ∃ U ∈ orderComplex (A.filter (v < ·)), C = L ∪ U := by
  classical
  have hd (L U : Finset α) (hl : L ∈ orderComplex (A.filter (· < v)))
      (hu : U ∈ orderComplex (A.filter (v < ·))) : v ∉ L ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hl).1 h)).2
    · exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hu).1 h)).2
  simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_singleton]
  constructor
  · rintro ⟨_, hn, hc⟩
    exact (pivot_chain_iff hv hn).mp hc
  · intro h
    obtain ⟨L, hl, U, hu, he⟩ := h
    have hn : v ∉ C := he ▸ hd L U hl hu
    have hc := (pivot_chain_iff hv hn).mpr ⟨L, hl, U, hu, he⟩
    obtain ⟨ha, hch⟩ := mem_orderComplex.mp hc
    exact ⟨mem_orderComplex.mpr ⟨fun x hx => ha (Finset.mem_insert_of_mem hx),
      fun x hx y hy => hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)⟩, hn, hc⟩

theorem orderComplex_isComplex {α : Type*} [PartialOrder α] (A : Finset α) :
    F1.IsComplex (orderComplex A) := by
  constructor
  · exact mem_orderComplex.mpr ⟨Finset.empty_subset _, by simp⟩
  · intro a ha b hb
    obtain ⟨hA, hch⟩ := mem_orderComplex.mp ha
    exact mem_orderComplex.mpr ⟨hb.trans hA, fun x hx y hy => hch x (hb hx) y (hb hy)⟩

/-- Delete one vertex of a face and compute its link inside the vertex link. -/
theorem link_erase {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) {C : Finset α} {v : α} (hv : v ∈ C) :
    F1.link (F1.link K {v}) (C.erase v) = F1.link K C := by
  classical
  ext T
  have he : C.erase v ∪ {v} = C := by simp [hv]
  have hs (T : Finset α) (h : T ∪ C ∈ K) (D : Finset α) (hD : D ⊆ T ∪ C) :=
    hK.2 _ h _ hD
  simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨⟨hT, hvT, _⟩, hd, _, _, hu⟩
    refine ⟨hT, ?_, ?_⟩
    · rw [← he, Finset.disjoint_union_right]
      exact ⟨hd, Finset.disjoint_singleton_right.mpr hvT⟩
    · simpa only [Finset.union_assoc, he] using hu
  · rintro ⟨hT, hd, hTC⟩
    have hd' := hd
    rw [← he, Finset.disjoint_union_right] at hd'
    have hdis := Finset.disjoint_singleton_right.mp hd'.2
    have hsing : ({v} : Finset α) ⊆ C := Finset.singleton_subset_iff.mpr hv
    refine ⟨⟨hT, hdis, hs T hTC _ (Finset.union_subset_union_right hsing)⟩, hd'.1,
      hs T hTC _ (Finset.union_subset_union_right (Finset.erase_subset _ _)), ?_, ?_⟩
    · simp [hdis]
    · simpa only [Finset.union_assoc, he] using hTC

theorem cm_of_vertex_links {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) (hH : ∀ i < F1.dim K, Subsingleton (F1.homology K i))
    (hV : ∀ v : α, {v} ∈ K → F1.IsCM (F1.link K {v})) : F1.IsCM K := by
  classical
  refine ⟨hK, ?_⟩
  intro C hC i hi
  rcases C.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · subst C
    have h : F1.link K ∅ = K := by ext T; simp [F1.link]
    rw [h] at hi ⊢
    exact hH i hi
  · have hvC : ({v} : Finset α) ⊆ C := Finset.singleton_subset_iff.mpr hv
    have hpair : C.erase v ∈ F1.link K {v} := by
      simp [F1.link, hv, hC, hK.2 _ hC _ (Finset.erase_subset v C)]
    rw [← link_erase hK hv] at hi ⊢
    exact (hV v (hK.2 _ hC _ hvC)).2 _ hpair i hi

private theorem in_verts {α : Type*} [LinearOrder α] {K : Finset (Finset α)} {a : α} :
    F1.IsComplex K → (a ∈ F11.verts K ↔ ∃ C ∈ K, a ∈ C) := by
  intro hK
  constructor
  · intro h
    exact Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  · rintro ⟨C, hC, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hC, ha⟩,
      hK.2 C hC {a} (Finset.singleton_subset_iff.mpr ha)⟩

/-- An isomorphism can use arbitrary extensions of its vertex maps outside the complexes. -/
theorem simpIso_of_maps {α β : Type} [LinearOrder α] [LinearOrder β]
    {K : Finset (Finset α)} {J : Finset (Finset β)} (hK : F1.IsComplex K) (hJ : F1.IsComplex J) (f : α → β) (g : β → α)
    (hf : ∀ C ∈ K, C.image f ∈ J) (hg : ∀ D ∈ J, D.image g ∈ K)
    (hgf : ∀ C ∈ K, ∀ x ∈ C, g (f x) = x) (hfg : ∀ D ∈ J, ∀ y ∈ D, f (g y) = y) :
    F11.SimpIso K J := by
  classical
  let e : (↥(F11.verts K)) ≃ (↥(F11.verts J)) := {
    toFun := fun x => ⟨f x, by
      obtain ⟨C, hc, hx⟩ := (in_verts hK).mp x.2
      exact (in_verts hJ).mpr ⟨_, hf C hc, Finset.mem_image_of_mem _ hx⟩⟩
    invFun := fun y => ⟨g y, by
      obtain ⟨D, hd, hy⟩ := (in_verts hJ).mp y.2
      exact (in_verts hK).mpr ⟨_, hg D hd, Finset.mem_image_of_mem _ hy⟩⟩
    left_inv := fun x => Subtype.ext (by
      obtain ⟨C, hc, hx⟩ := (in_verts hK).mp x.2
      exact hgf C hc x hx)
    right_inv := fun y => Subtype.ext (by
      obtain ⟨D, hd, hy⟩ := (in_verts hJ).mp y.2
      exact hfg D hd y hy) }
  refine ⟨e, fun C hc x hx => (in_verts hK).mpr ⟨C, hc, hx⟩,
    fun D hd y hy => (in_verts hJ).mpr ⟨D, hd, hy⟩, ?_⟩
  intro S
  let C := S.map (Function.Embedding.subtype fun x => x ∈ F11.verts K)
  have heq : (S.map e.toEmbedding).map (Function.Embedding.subtype fun y => y ∈ F11.verts J) =
      C.image f := by simp [C, e, Finset.map_eq_image, Finset.image_image, Function.comp_def]
  rw [heq]
  change C ∈ K ↔ C.image f ∈ J
  refine ⟨hf C, fun h => ?_⟩
  have invC : ∀ x ∈ C, g (f x) = x := by
    intro x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨C', hC', hx'⟩ := (in_verts hK).mp x'.2
    exact hgf C' hC' _ hx'
  have he : (C.image f).image g = C := by
    rw [Finset.image_image]
    calc
      _ = C.image id := Finset.image_congr (fun x hx => invC x hx)
      _ = C := Finset.image_id
  exact he ▸ hg _ h

theorem link_complex {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) {C : Finset α} (hc : C ∈ K) : F1.IsComplex (F1.link K C) := by
  classical
  constructor
  · simp [F1.link, hK.1, hc]
  · intro a ha t ht
    obtain ⟨ha, hd, hu⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hK.2 a ha t ht, hd.mono_left ht,
      hK.2 _ hu _ (Finset.union_subset_union_left ht)⟩

def tagL {α : Type} (x : α) : Lex (Sum α α) := toLex (.inl x)
def tagR {α : Type} (x : α) : Lex (Sum α α) := toLex (.inr x)
def untag {α : Type} (z : Lex (Sum α α)) : α := (ofLex z).elim id id

theorem mem_joinFace {α : Type} {L U : Finset α} {z : Lex (Sum α α)} :
    z ∈ F2.joinFace L U ↔ (∃ x ∈ L, tagL x = z) ∨ (∃ y ∈ U, tagR y = z) := by
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hz
    rcases Finset.mem_disjSum.mp hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Finset.mem_map.mpr ⟨.inl x, Finset.mem_disjSum.mpr (Or.inl ⟨x, hx, rfl⟩), rfl⟩
    · exact Finset.mem_map.mpr ⟨.inr y, Finset.mem_disjSum.mpr (Or.inr ⟨y, hy, rfl⟩), rfl⟩

private theorem cm_pivot_join {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) {A : Finset α} {v : α} (hv : v ∈ A)
    (hL : @F1.IsCM α ord (orderComplex (A.filter (· < v))))
    (hU : @F1.IsCM α ord (orderComplex (A.filter (v < ·)))) :
    @F1.IsCM α ord (@F1.link α ord (orderComplex A) {v}) := by
  classical
  let L := A.filter (· < v)
  let U := A.filter (v < ·)
  let X := @F1.link α ord (orderComplex A) {v}
  let Y := @F2.join α α ord ord (orderComplex L) (orderComplex U)
  let ord' : LinearOrder (Lex (Sum α α)) := by letI := ord; infer_instance
  have hY : @F1.IsCM _ ord' Y :=
    @F2.join_isCM α α ord ord _ _ (orderComplex L) (orderComplex U) hL hU
  have hX : F1.IsComplex X := by
    apply @link_complex _ ord _ (orderComplex_isComplex A)
    exact mem_orderComplex.mpr ⟨Finset.singleton_subset_iff.mpr hv, by simp⟩
  let f := fun x : α => if x < v then tagL x else tagR x
  have lo {C : Finset α} (h : C ∈ orderComplex L) {x} (hx : x ∈ C) : x < v :=
    (Finset.mem_filter.mp ((mem_orderComplex.mp h).1 hx)).2
  have up {D : Finset α} (h : D ∈ orderComplex U) {x} (hx : x ∈ D) : v < x :=
    (Finset.mem_filter.mp ((mem_orderComplex.mp h).1 hx)).2
  have hjoin (D : Finset (Lex (Sum α α))) (h : D ∈ Y) :
      ∃ a ∈ orderComplex L, ∃ b ∈ orderComplex U, F2.joinFace a b = D := by
    obtain ⟨⟨a, b⟩, hab, eq⟩ := Finset.mem_image.mp h
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, eq⟩
  have he : @F11.SimpIso α ord _ ord' X Y := by
    apply @simpIso_of_maps _ _ ord ord' _ _ hX hY.1 f untag
    · intro C hC
      obtain ⟨a, ha, b, hb, rfl⟩ := (link_pivot_iff ord hv).mp hC
      refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      change F2.joinFace a b = (a ∪ b).image f
      ext q
      rw [mem_joinFace]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, by simp [f, lo ha hx]⟩
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, by simp [f, (up hb hx).asymm]⟩
      · intro hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        rcases Finset.mem_union.mp hx with h | h
        · exact Or.inl ⟨x, h, by simp [f, lo ha h]⟩
        · exact Or.inr ⟨x, h, by simp [f, (up hb h).asymm]⟩
    · intro D hD
      obtain ⟨a, ha, b, hb, rfl⟩ := hjoin D hD
      apply (link_pivot_iff ord hv).mpr
      refine ⟨a, ha, b, hb, ?_⟩
      ext x
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        rcases mem_joinFace.mp hq with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Finset.mem_union_left _ hy
        · exact Finset.mem_union_right _ hy
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_image.mpr ⟨tagL x, mem_joinFace.mpr (Or.inl ⟨x, h, rfl⟩), rfl⟩
        · exact Finset.mem_image.mpr ⟨tagR x, mem_joinFace.mpr (Or.inr ⟨x, h, rfl⟩), rfl⟩
    · intro _ _ x _
      by_cases hx : x < v <;> simp [f, hx, untag, tagL, tagR]
    · intro D hD q hq
      obtain ⟨a, ha, b, hb, rfl⟩ := hjoin D hD
      rcases mem_joinFace.mp hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · change (if x < v then tagL x else tagR x) = tagL x
        simp [lo ha hx]
      · change (if x < v then tagL x else tagR x) = tagR x
        simp [(up hb hx).asymm]
  exact (@F11.simpIso_isCM α _ ord ord' X Y he).mpr hY

noncomputable def openRange {α : Type*} [PartialOrder α]
    (A : Finset α) (lo hi : Option α) : Finset α := by
  classical
  exact A.filter (fun x => (∀ a ∈ lo, a < x) ∧ ∀ b ∈ hi, x < b)

theorem mem_openRange {α : Type*} [PartialOrder α] {A : Finset α} {lo hi : Option α} {x : α} :
    x ∈ openRange A lo hi ↔ x ∈ A ∧ (∀ a ∈ lo, a < x) ∧ ∀ b ∈ hi, x < b := by
  classical
  simp [openRange]

def properBounds {α : Type*} [PartialOrder α] (A : Finset α) (lo hi : Option α) : Prop :=
  (∀ a ∈ lo, a ∈ A) ∧ (∀ b ∈ hi, b ∈ A) ∧ ∀ a ∈ lo, ∀ b ∈ hi, a < b

/-- The interval criterion uses reduced integral homology in the ambient enumeration of vertices.
The two absent endpoints give the whole poset. -/
theorem cm_each_open_range {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) (A : Finset α)
    (H : ∀ lo hi, properBounds A lo hi → @F11.LowerVanishing α ord (orderComplex (openRange A lo hi))) :
    ∀ lo hi, properBounds A lo hi → @F1.IsCM α ord (orderComplex (openRange A lo hi)) := by
  classical
  have main (n : ℕ) : ∀ lo hi, (openRange A lo hi).card = n → properBounds A lo hi →
      @F1.IsCM α ord (orderComplex (openRange A lo hi)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro lo hi hn hab
      let I := openRange A lo hi
      apply @cm_of_vertex_links α ord _ (orderComplex_isComplex I) (H lo hi hab)
      intro v hv
      have hvI : v ∈ I := (mem_orderComplex.mp hv).1 (Finset.mem_singleton_self _)
      obtain ⟨hvA, hlv, hvu⟩ := mem_openRange.mp hvI
      have h1 : I.filter (· < v) = openRange A lo (some v) := by
        ext x
        simp only [Finset.mem_filter, I, mem_openRange, Option.mem_some_iff]
        constructor
        · rintro ⟨⟨hx, hl, hu⟩, hv'⟩
          exact ⟨hx, hl, by simpa using hv'⟩
        · rintro ⟨hx, hl, hv'⟩
          have hlt : x < v := hv' v rfl
          exact ⟨⟨hx, hl, fun b hb => lt_trans hlt (hvu b hb)⟩, hlt⟩
      have h2 : I.filter (v < ·) = openRange A (some v) hi := by
        ext x
        simp only [Finset.mem_filter, I, mem_openRange, Option.mem_some_iff]
        constructor
        · rintro ⟨⟨hx, hl, hu⟩, hv'⟩
          exact ⟨hx, by simpa using hv', hu⟩
        · rintro ⟨hx, hv', hu⟩
          have hlt : v < x := hv' v rfl
          exact ⟨⟨hx, fun a ha => lt_trans (hlv a ha) hlt, hu⟩, hlt⟩
      have smaller (p : α → Prop) [DecidablePred p] (hp : ¬ p v) :
          (I.filter p).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro he
        have hv' : v ∈ I.filter p := he.symm ▸ hvI
        exact hp (Finset.mem_filter.mp hv').2
      apply cm_pivot_join ord hvI
      · rw [h1]
        apply ih _ (h1 ▸ smaller (· < v) (lt_irrefl v)) lo (some v) rfl
        exact ⟨hab.1, by simpa using hvA, by simpa using hlv⟩
      · rw [h2]
        apply ih _ (h2 ▸ smaller (v < ·) (lt_irrefl v)) (some v) hi rfl
        exact ⟨by simpa using hvA, hab.2.1, by simpa using hvu⟩
  exact fun lo hi hb => main _ lo hi rfl hb

theorem cm_of_open_ranges {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) (A : Finset α)
    (H : ∀ lo hi, properBounds A lo hi → @F11.LowerVanishing α ord (orderComplex (openRange A lo hi))) :
    @F1.IsCM α ord (orderComplex A) := by
  have e : openRange A none none = A := by ext; simp [mem_openRange]
  simpa only [e] using cm_each_open_range ord A H none none (by simp [properBounds])

/-- A Morse matching for a shelling, stated using the least facet containing each face.
Within one part of the partition the distinguished vertex can be toggled in either direction. -/
theorem vanishing_of_partition {V : Type} [LinearOrder V] [Fintype V] {I : Type*} [PartialOrder I]
    {K : Finset (Finset V)} (hK : F1.IsComplex K) (d : ℤ)
    (label : Finset V → I) (pivot : I → Option V)
    (mono : ∀ A ∈ K, ∀ B ∈ K, A ⊆ B → label A ≤ label B)
    (ins : ∀ A ∈ K, ∀ v, pivot (label A) = some v → v ∉ A →
      insert v A ∈ K ∧ label (insert v A) = label A)
    (del : ∀ A ∈ K, ∀ v, pivot (label A) = some v → v ∈ A → label (A.erase v) = label A)
    (terminal : ∀ A ∈ K, pivot (label A) = none → (A.card : ℤ) = d + 1) :
    ∀ i, i ≠ d → Subsingleton (F1.homology K i) := by
  classical
  let M := (K ×ˢ K).filter (fun p =>
    ∃ v, pivot (label p.1) = some v ∧ v ∉ p.1 ∧ insert v p.1 = p.2)
  have mem {A B} : (A,B) ∈ M ↔ A ∈ K ∧ B ∈ K ∧
      ∃ v, pivot (label A) = some v ∧ v ∉ A ∧ insert v A = B := by
    simp [M, and_assoc]
  have mate {A B} (h : (A, B) ∈ M) :
      ∃ v, pivot (label A) = some v ∧ pivot (label B) = some v ∧ v ∉ A ∧
        v ∈ B ∧ insert v A = B ∧ B.erase v = A := by
    obtain ⟨ha, _, v, hp, hv, rfl⟩ := mem.mp h
    exact ⟨v, hp, (ins A ha v hp hv).2 ▸ hp, hv, Finset.mem_insert_self .., rfl,
      Finset.erase_insert hv⟩
  have hm : F2.IsMatching K M := by
    constructor
    · rintro ⟨A, B⟩ hh
      obtain ⟨ha, hb, v, hp, hv, rfl⟩ := mem.mp hh
      exact ⟨ha, hb, Finset.subset_insert _ _, Finset.card_insert_of_notMem hv⟩
    · intro A _
      apply Finset.card_le_one.mpr
      rintro ⟨x,y⟩ hx ⟨u,w⟩ hu
      obtain ⟨hx', hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hu', hu⟩ := Finset.mem_filter.mp hu
      obtain ⟨i, hi, hi', hix, hiy, hxy, hxy'⟩ := mate hx'
      obtain ⟨j, hj, hj', hju, hjw, huw, huw'⟩ := mate hu'
      rcases hx with hx | hx <;> rcases hu with hu | hu <;> dsimp at hx hu <;> grind
  let weight (A : Finset V) : ℕ := match pivot (label A) with
    | none => 2 * A.card
    | some v => if v ∈ A then 2 * (A.card - 1) else 2 * A.card + 1
  let lt' (A B : Finset V) := label B < label A ∨ label B = label A ∧ weight B < weight A
  have desc {A B} (e : F2.HasseEdge K M A B) : lt' A B := by
    obtain ⟨ha, hb, he | he⟩ := e
    · obtain ⟨_, _, v, hp, hv, rfl⟩ := mem.mp he.2
      have hi := (ins A ha v hp hv).2
      exact Or.inr ⟨hi, by simp [weight, hi, hp, hv]⟩
    · obtain ⟨⟨hBA, hcard⟩, hnot⟩ := he
      have hmono := mono B hb A ha hBA
      rcases hmono.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        cases hp : pivot (label A) with
        | none => simp [weight, heq, hp, hcard]
        | some v =>
          by_cases hA : v ∈ A
          · by_cases hB : v ∈ B
            · have hpos : 0 < B.card := Finset.card_pos.mpr ⟨v, hB⟩
              simp only [weight, heq, hp, hA, hB, if_true]
              omega
            · have hs : insert v B ⊆ A := Finset.insert_subset hA hBA
              have he : insert v B = A := Finset.eq_of_subset_of_card_le hs
                (by rw [Finset.card_insert_of_notMem hB, hcard])
              exact (hnot (mem.mpr ⟨hb, ha, v, heq ▸ hp, hB, he⟩)).elim
          · have hB : v ∉ B := fun hv => hA (hBA hv)
            simp [weight, heq, hp, hA, hB, hcard]
  have ac : F2.IsAcyclic K M := by
    intro A h
    have path {x y} (p : Relation.TransGen (F2.HasseEdge K M) x y) : lt' x y := by
      induction p with
      | single e => exact desc e
      | tail _ e ih =>
        have h := desc e
        change _ ∨ _ ∧ _ at h ih ⊢
        rcases ih with h₁ | ⟨h₁, h₁'⟩ <;> rcases h with h₂ | ⟨h₂, h₂'⟩
        · exact Or.inl (lt_trans h₂ h₁)
        · exact Or.inl (h₂.symm ▸ h₁)
        · exact Or.inl (h₁ ▸ h₂)
        · exact Or.inr ⟨h₂.trans h₁, lt_trans h₂' h₁'⟩
    have hn := path h
    exact hn.elim (lt_irrefl _) (fun p => lt_irrefl _ p.2)
  apply (F2.morse_homology K hK M hm ac d ?_).1
  intro A hA
  simp only [F2.critical, Finset.mem_filter] at hA
  obtain ⟨ha, hc⟩ := hA
  apply terminal A ha
  cases hp : pivot (label A) with
  | none => rfl
  | some v =>
    exfalso
    by_cases hv : v ∈ A
    · have hd := del A ha v hp hv
      have hmem : (A.erase v, A) ∈ M := mem.mpr
        ⟨hK.2 A ha _ (Finset.erase_subset _ _), ha, v, hd ▸ hp, Finset.notMem_erase _ _, Finset.insert_erase hv⟩
      exact (hc _ hmem).2 rfl
    · have hmem : (A, insert v A) ∈ M := mem.mpr
        ⟨ha, (ins A ha v hp hv).1, v, hp, hv, rfl⟩
      exact (hc _ hmem).1 rfl

theorem chain_greatest {V : Type*} [PartialOrder V] {C : Finset V} (hn : C.Nonempty)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ a ∈ C, ∀ x ∈ C, x ≤ a := by
  classical
  induction C using Finset.induction_on with
  | empty => simp at hn
  | @insert a C _ ih =>
    by_cases he : C.Nonempty
    · obtain ⟨b, hb, hmax⟩ := ih he (fun x hx y hy =>
        h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases h a (Finset.mem_insert_self ..) b (Finset.mem_insert_of_mem hb) with hab | hba
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hab
        · exact hmax x hx
      · refine ⟨a, Finset.mem_insert_self .., fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (hmax x hx).trans hba
    · have hz : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [hz]

/-- If an ascending closure operator on a poset has a least fixed point,
its order complex has zero reduced integral homology in every degree. -/
theorem homology_of_closure {V : Type} [PartialOrder V] [Fintype V]
    (ord : LinearOrder V) {A : Finset V} (f : V → V) (p : V)
    (hf : ∀ x ∈ A, f x ∈ A) (up : ∀ x ∈ A, x ≤ f x)
    (idem : ∀ x ∈ A, f (f x) = f x)
    (hmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → f x ≤ f y)
    (hp : p ∈ A) (hp' : f p = p) (least : ∀ x ∈ A, f x = x → p ≤ x)
    (i : ℤ) : Subsingleton (@F1.homology _ ord (orderComplex A) i) := by
  classical
  let moved (C : Finset V) := C.filter (fun x => f x ≠ x)
  let best (S : Finset V) := ∃ a ∈ S, ∀ x ∈ S, x ≤ a
  let chooseV (S : Finset V) := if hb : best S then f hb.choose else p
  have good (C : Finset V) (hC : C ∈ orderComplex A) :
      chooseV (moved C) ∈ A ∧ f (chooseV (moved C)) = chooseV (moved C) ∧
      ∀ x ∈ C, x ≤ chooseV (moved C) ∨ chooseV (moved C) ≤ x := by
    obtain ⟨hA, hc⟩ := mem_orderComplex.mp hC
    by_cases hb : best (moved C)
    · simp only [chooseV, dif_pos hb]
      let a := hb.choose
      have hs : a ∈ moved C := hb.choose_spec.1
      have ha := (Finset.mem_filter.mp hs).1
      have htop : ∀ x ∈ moved C, x ≤ a := hb.choose_spec.2
      refine ⟨hf a (hA ha), idem a (hA ha), fun x hx => ?_⟩
      rcases hc x hx a ha with h | h
      · exact Or.inl (h.trans (up a (hA ha)))
      · by_cases he : f x = x
        · exact Or.inr (he ▸ hmono a (hA ha) x (hA hx) h)
        · exact Or.inl ((htop x (Finset.mem_filter.mpr ⟨hx, he⟩)).trans (up a (hA ha)))
    · simp only [chooseV, dif_neg hb]
      refine ⟨hp, hp', fun x hx => Or.inr (least x (hA hx) ?_)⟩
      by_contra hn
      apply hb
      exact chain_greatest ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩⟩
        (fun a ha b hb => hc a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
  apply @vanishing_of_partition V ord _ (Finset V) _ (orderComplex A) (orderComplex_isComplex A) (i + 1)
    moved (fun S => some (chooseV S)) ?_ ?_ ?_ ?_ i (by omega)
  · intro C _ D _ h
    exact Finset.filter_subset_filter _ h
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    obtain ⟨ha, hfix, hcomp⟩ := good C hC
    obtain ⟨hcA, hc⟩ := mem_orderComplex.mp hC
    constructor
    · refine mem_orderComplex.mpr ⟨Finset.insert_subset ha hcA, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
      · rw [ex, ey]; exact Or.inl le_rfl
      · rw [ex]; exact (hcomp y hy).symm
      · rw [ey]; exact hcomp x hx
      · exact hc x hx y hy
    · ext y
      simp only [moved, Finset.mem_filter, Finset.mem_insert]
      grind
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    have hfix := (good C hC).2.1
    ext y
    simp only [moved, Finset.mem_filter, Finset.mem_erase]
    grind
  · simp

/-- A matching certificate on a family of faces. The family may be a single part
of an order-preserving partition and need not itself be a complex. -/
structure Parts {V : Type} [DecidableEq V] (S : Finset V → Prop) (k : ℕ) where
  key : Finset V → Finset (Finset V)
  pivot : Finset V → Option V
  monotone : ∀ A, S A → ∀ B, S B → A ⊆ B → key A ⊆ key B
  same : ∀ A, S A → ∀ B, S B → key A = key B → pivot A = pivot B
  add : ∀ A, S A → ∀ v, pivot A = some v → v ∉ A →
    S (insert v A) ∧ key (insert v A) = key A
  erase : ∀ A, S A → ∀ v, pivot A = some v → v ∈ A →
    S (A.erase v) ∧ key (A.erase v) = key A
  terminal : ∀ A, S A → pivot A = none → A.card = k

namespace Parts
variable {V : Type} [DecidableEq V] [Fintype V] {S : Finset V → Prop} {k : ℕ}

noncomputable def fromKey {I : Type} [PartialOrder I] (key : Finset V → I)
    (p : Finset V → Option V)
    (mono : ∀ A, S A → ∀ B, S B → A ⊆ B → key A ≤ key B)
    (same : ∀ A, S A → ∀ B, S B → key A = key B → p A = p B)
    (add : ∀ A, S A → ∀ v, p A = some v → v ∉ A → S (insert v A) ∧ key (insert v A) = key A)
    (del : ∀ A, S A → ∀ v, p A = some v → v ∈ A → S (A.erase v) ∧ key (A.erase v) = key A)
    (endp : ∀ A, S A → p A = none → A.card = k) : Parts S k := by
  classical
  let K (i : I) := Finset.univ.filter (fun B => S B ∧ key B ≤ i)
  have km {i j} (h : i ≤ j) : K i ⊆ K j := by
    intro B hb
    obtain ⟨_, hs, hB⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hB.trans h⟩
  have self (A) (hA : S A) : A ∈ K (key A) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, le_rfl⟩
  refine ⟨fun A => K (key A), p, fun A hA B hB h => km (mono A hA B hB h), ?_, ?_, ?_, endp⟩
  · intro A hA B hB he
    apply same A hA B hB
    exact le_antisymm (Finset.mem_filter.mp (he ▸ self A hA)).2.2
      (Finset.mem_filter.mp (he.symm ▸ self B hB)).2.2
  · intro A hA v hp hv
    obtain ⟨h, e⟩ := add A hA v hp hv
    exact ⟨h, congrArg K e⟩
  · intro A hA v hp hv
    obtain ⟨h, e⟩ := del A hA v hp hv
    exact ⟨h, congrArg K e⟩

noncomputable def stratify {I : Type} [PartialOrder I] (f : Finset V → I)
    (mono : ∀ A, S A → ∀ B, S B → A ⊆ B → f A ≤ f B)
    (D : ∀ i, Parts (fun A => S A ∧ f A = i) k) : Parts S k := by
  classical
  let key (A : Finset V) : Lex (I × Finset (Finset V)) := toLex (f A, (D (f A)).key A)
  let p (A : Finset V) := (D (f A)).pivot A
  apply fromKey key p
  · intro A ha B hb hab
    rcases (mono A ha B hb hab).lt_or_eq with h | h
    · exact Prod.Lex.left _ _ h
    · change Prod.Lex _ _ (f A, _) (f B, _)
      rw [h]
      exact Prod.Lex.right _ ((D _).monotone _ ⟨ha, h⟩ _ ⟨hb, rfl⟩ hab)
  · intro A ha B hb he
    have e := congrArg (fun z => (ofLex z).1) he
    have e' := congrArg (fun z => (ofLex z).2) he
    change f A = f B at e
    change (D (f A)).key A = (D (f B)).key B at e'
    exact (congrArg (fun i => (D i).pivot A) e).trans ((D _).same _ ⟨ha, e⟩ _ ⟨hb, rfl⟩
      ((congrArg (fun i => (D i).key A) e).symm.trans e'))
  · intro A ha v hp hv
    obtain ⟨⟨hs, ef⟩, ek⟩ := (D (f A)).add _ ⟨ha, rfl⟩ _ hp hv
    exact ⟨hs, congrArg toLex (Prod.ext ef ((congrArg (fun i => (D i).key _) ef).trans ek))⟩
  · intro A ha v hp hv
    obtain ⟨⟨hs, ef⟩, ek⟩ := (D (f A)).erase _ ⟨ha, rfl⟩ _ hp hv
    exact ⟨hs, congrArg toLex (Prod.ext ef ((congrArg (fun i => (D i).key _) ef).trans ek))⟩
  · intro A ha hp
    exact (D (f A)).terminal _ ⟨ha, rfl⟩ hp

def toggle (v : V)
    (add : ∀ A, S A → v ∉ A → S (insert v A)) (del : ∀ A, S A → v ∈ A → S (A.erase v)) :
    Parts S k where
  key _ := ∅
  pivot _ := some v
  monotone _ _ _ _ _ := fun _ h => h
  same _ _ _ _ _ := rfl
  add A ha _ he hv := by cases he; exact ⟨add A ha hv, rfl⟩
  erase A ha _ he hv := by cases he; exact ⟨del A ha hv, rfl⟩
  terminal _ _ h := by contradiction

def fixed (h : ∀ A, S A → A.card = k) : Parts S k where
  key _ := ∅
  pivot _ := none
  monotone _ _ _ _ _ := fun _ h => h
  same _ _ _ _ _ := rfl
  add _ _ _ he := by contradiction
  erase _ _ _ he := by contradiction
  terminal A ha _ := h A ha

def congr {T : Finset V → Prop} (h : ∀ A, S A ↔ T A) (D : Parts S k) : Parts T k := by
  have e : S = T := funext fun A => propext (h A)
  exact e ▸ D

noncomputable def attach (v : V) {T : Finset V → Prop}
    (h : ∀ A, T A ↔ v ∈ A ∧ S (A.erase v)) (hn : ∀ A, S A → v ∉ A)
    (D : Parts S k) : Parts T (k+1) := by
  classical
  let key (A : Finset V) := D.key (A.erase v)
  let p (A : Finset V) := D.pivot (A.erase v)
  apply fromKey key p
  · intro A ha B hb hab
    exact D.monotone _ ((h A).mp ha).2 _ ((h B).mp hb).2 (Finset.erase_subset_erase v hab)
  · intro A ha B hb eq
    exact D.same _ ((h A).mp ha).2 _ ((h B).mp hb).2 eq
  · intro A ha u hp hu
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have huv : u ≠ v := fun e => hu (e ▸ hv)
    have he : (insert u A).erase v = insert u (A.erase v) := by ext; simp; grind
    obtain ⟨hs', eq⟩ := D.add _ hs u hp (fun h => hu (Finset.mem_of_mem_erase h))
    exact ⟨(h _).mpr ⟨Finset.mem_insert_of_mem hv, he ▸ hs'⟩, by simpa only [key, he] using eq⟩
  · intro A ha u hp hu
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have huv : u ≠ v := by
      rintro rfl
      have he := (D.add _ hs u hp (Finset.notMem_erase _ _)).1
      exact hn _ he (Finset.mem_insert_self ..)
    have he : (A.erase u).erase v = (A.erase v).erase u := by ext; simp [and_left_comm]
    obtain ⟨hs', eq⟩ := D.erase _ hs u hp (Finset.mem_erase.mpr ⟨huv, hu⟩)
    exact ⟨(h _).mpr ⟨Finset.mem_erase.mpr ⟨huv.symm, hv⟩, he ▸ hs'⟩, by simpa only [key, he] using eq⟩
  · intro A ha hp
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have := D.terminal _ hs hp
    have := Finset.card_erase_add_one hv
    omega

theorem vanish {V : Type} [Fintype V] [ord : LinearOrder V] {K : Finset (Finset V)} (hK : F1.IsComplex K)
    (D : @Parts V ord.toDecidableEq (fun A => A ∈ K) k) (i : ℤ) (hi : i ≠ (k : ℤ) - 1) :
    Subsingleton (F1.homology K i) := by
  classical
  let p (j : Finset (Finset V)) := if h : ∃ A ∈ K, D.key A = j then D.pivot h.choose else none
  have he A (ha : A ∈ K) : p (D.key A) = D.pivot A := by
    have h : ∃ B ∈ K, D.key B = D.key A := ⟨A, ha, rfl⟩
    simp only [p, dif_pos h]
    exact D.same _ h.choose_spec.1 _ ha h.choose_spec.2
  apply vanishing_of_partition hK ((k : ℤ) - 1) D.key p D.monotone ?_ ?_ ?_ i hi
  · intro A ha v hp hv
    exact D.add A ha v ((he A ha).symm.trans hp) hv
  · intro A ha v hp hv
    exact (D.erase A ha v ((he A ha).symm.trans hp) hv).2
  · intro A ha hn
    rw [D.terminal A ha ((he A ha).symm.trans hn)]
    omega

end Parts

private theorem chain_least {V : Type} [PartialOrder V] {C : Finset V} (hn : C.Nonempty)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ a ∈ C, ∀ x ∈ C, a ≤ x :=
  @chain_greatest (OrderDual V) _ C hn (fun x hx y hy => (h x hx y hy).symm)

theorem chain_insert {V : Type} [PartialOrder V] [DecidableEq V] {A C : Finset V}
    (hc : C ∈ orderComplex A) {v : V} (hv : v ∈ A)
    (cmp : ∀ x ∈ C, x ≤ v ∨ v ≤ x) : insert v C ∈ orderComplex A := by
  obtain ⟨hA, hch⟩ := mem_orderComplex.mp hc
  apply mem_orderComplex.mpr
  refine ⟨Finset.insert_subset hv hA, ?_⟩
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
  · rw [ex, ey]; exact Or.inl le_rfl
  · rw [ex]; exact (cmp y hy).symm
  · rw [ey]; exact cmp x hx
  · exact hch x hx y hy

noncomputable def upset {V : Type} [PartialOrder V] [Fintype V] (x : V) : Finset V := by
  classical exact Finset.univ.filter (x ≤ ·)

private theorem mem_upset {V : Type} [PartialOrder V] [Fintype V] {x y : V} :
    y ∈ upset x ↔ x ≤ y := by classical simp [upset]

noncomputable def activeUp {V : Type} [PartialOrder V] [Fintype V] (P : V → Prop) (C : Finset V) :
    Finset V := by
  classical exact (C.filter P).biUnion upset

private theorem mem_activeUp {V : Type} [PartialOrder V] [Fintype V] {P : V → Prop} {C : Finset V} {y : V} :
    y ∈ activeUp P C ↔ ∃ x ∈ C, P x ∧ x ≤ y := by
  classical
  simp only [activeUp, Finset.mem_biUnion, Finset.mem_filter, mem_upset]
  grind

private theorem activeUp_zero {V : Type} [PartialOrder V] [Fintype V] {P : V → Prop} {C : Finset V} :
    activeUp P C = ∅ ↔ ∀ x ∈ C, ¬ P x := by
  classical
  constructor
  · intro he x hx hp
    have h := (mem_activeUp (y := x)).mpr ⟨x, hx, hp, le_rfl⟩
    simp [he] at h
  · intro h
    ext x
    simp [mem_activeUp]
    grind

private theorem activeUp_first {V : Type} [PartialOrder V] [Fintype V] {P : V → Prop} {C : Finset V} {z : V} :
    activeUp P C = upset z ↔ z ∈ C ∧ P z ∧ ∀ x ∈ C, P x → z ≤ x := by
  constructor
  · intro he
    have hz : z ∈ activeUp P C := he ▸ mem_upset.mpr le_rfl
    obtain ⟨w, hw, hp, hwz⟩ := mem_activeUp.mp hz
    have h (x) (hx : x ∈ C) (hP : P x) : z ≤ x :=
      mem_upset.mp (he ▸ (mem_activeUp (y := x)).mpr ⟨x, hx, hP, le_rfl⟩)
    have e := le_antisymm hwz (h w hw hp)
    exact ⟨e ▸ hw, e ▸ hp, h⟩
  · rintro ⟨hz, hp, hm⟩
    ext x
    rw [mem_activeUp, mem_upset]
    exact ⟨fun ⟨w, hw, hP, hwx⟩ => (hm w hw hP).trans hwx, fun h => ⟨z, hz, hp, h⟩⟩

/-- Match by the first vertex in an upper set. If no lower vertex is available
to toggle, removing that first vertex leaves precisely its strict upper interval. -/
noncomputable def firstActiveParts {V : Type} [PartialOrder V] [Fintype V] [DecidableEq V] [DecidableLT V]
    (I : Finset V) (P : V → Prop) (G : Finset V → Prop) (k : ℕ)
    (up : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → P x → P y)
    (zero : Parts (fun C => C ∈ orderComplex I ∧ G ∅ ∧ ∀ x ∈ C, ¬ P x) (k+1))
    (step : ∀ z ∈ I, P z → G (upset z) →
      (∃ v ∈ I, ¬P v ∧ v ≤ z ∧ ∀ x ∈ I, ¬P x → x ≤ z → x ≤ v) ∨
      ((∀ x ∈ I, ¬P x → ¬x ≤ z) ∧ Nonempty (Parts (fun C => C ∈ orderComplex (I.filter (z < ·))) k))) :
    Parts (fun C => C ∈ orderComplex I ∧ G (activeUp P C)) (k+1) := by
  classical
  apply Parts.stratify (activeUp P)
  · intro A _ B _ hab y hy
    obtain ⟨x, hx, hp, hxy⟩ := mem_activeUp.mp hy
    exact mem_activeUp.mpr ⟨x, hab hx, hp, hxy⟩
  · intro j
    by_cases h0 : j = ∅
    · subst j
      apply Parts.congr _ zero
      intro C
      rw [← activeUp_zero]
      grind
    by_cases hocc : ∃ C ∈ orderComplex I, G j ∧ activeUp P C = j
    · apply Classical.choice
      obtain ⟨C, hC, hG, he⟩ := hocc
      have hn : (C.filter P).Nonempty := by
        by_contra! h
        apply h0
        rw [← he, activeUp_zero]
        intro x hx hp
        have hh : x ∈ C.filter P := Finset.mem_filter.mpr ⟨hx, hp⟩
        simpa [h] using hh
      obtain ⟨z, hz, hm⟩ := chain_least hn (fun x hx y hy =>
        (mem_orderComplex.mp hC).2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      obtain ⟨hzC, hzP⟩ := Finset.mem_filter.mp hz
      have hj : j = upset z := he ▸ activeUp_first.mpr ⟨hzC, hzP,
        fun x hx hp => hm x (Finset.mem_filter.mpr ⟨hx, hp⟩)⟩
      rw [hj] at hG ⊢
      have hzI := (mem_orderComplex.mp hC).1 hzC
      let S (D : Finset V) := (D ∈ orderComplex I ∧ G (activeUp P D)) ∧ activeUp P D = upset z
      have memS (D) : S D ↔ D ∈ orderComplex I ∧ z ∈ D ∧ ∀ x ∈ D, P x → z ≤ x := by
        dsimp [S]
        have := @activeUp_first _ _ _ P D z
        grind
      change Nonempty (Parts S _)
      rcases step z hzI hzP hG with ⟨v, hvI, hvP, hvz, hvmax⟩ | ⟨hmin, htail⟩
      · refine ⟨Parts.toggle v ?_ ?_⟩
        · intro D hD _
          obtain ⟨hK, hzD, hfirst⟩ := (memS D).mp hD
          apply (memS _).mpr
          refine ⟨chain_insert hK hvI ?_, Finset.mem_insert_of_mem hzD, ?_⟩
          · intro x hx
            by_cases hPx : P x
            · exact Or.inr (hvz.trans (hfirst x hx hPx))
            · rcases (mem_orderComplex.mp hK).2 x hx z hzD with h | h
              · exact Or.inl (hvmax x ((mem_orderComplex.mp hK).1 hx) hPx h)
              · exact Or.inr (hvz.trans h)
          · intro x hx hp
            rcases Finset.mem_insert.mp hx with e | h
            · exact (hvP (e ▸ hp)).elim
            · exact hfirst x h hp
        · intro D hD _
          obtain ⟨hK, hzD, hfirst⟩ := (memS D).mp hD
          exact (memS _).mpr ⟨(orderComplex_isComplex I).2 _ hK _ (Finset.erase_subset _ _),
            Finset.mem_erase.mpr ⟨fun e => hvP (e ▸ hzP), hzD⟩, fun x hx => hfirst x (Finset.mem_of_mem_erase hx)⟩
      · refine ⟨Parts.attach z ?_ ?_ htail.some⟩
        · intro D
          rw [memS]
          constructor
          · rintro ⟨hK, hzD, hfirst⟩
            refine ⟨hzD, mem_orderComplex.mpr ⟨?_, ?_⟩⟩
            · intro x hx
              obtain ⟨hne, hxD⟩ := Finset.mem_erase.mp hx
              have hxI := (mem_orderComplex.mp hK).1 hxD
              refine Finset.mem_filter.mpr ⟨hxI, lt_of_le_of_ne ?_ hne.symm⟩
              rcases (mem_orderComplex.mp hK).2 x hxD z hzD with h | h
              · by_cases hp : P x
                · exact hfirst x hxD hp
                · exact (hmin x hxI hp h).elim
              · exact h
            · intro x hx y hy
              exact (mem_orderComplex.mp hK).2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          · rintro ⟨hzD, hK⟩
            have hcmp (x) (hx : x ∈ D.erase z) := Finset.mem_filter.mp ((mem_orderComplex.mp hK).1 hx)
            have hKI : D.erase z ∈ orderComplex I := mem_orderComplex.mpr
              ⟨fun x hx => (hcmp x hx).1, (mem_orderComplex.mp hK).2⟩
            exact ⟨Finset.insert_erase hzD ▸ chain_insert hKI hzI (fun x hx => Or.inr (hcmp x hx).2.le),
              hzD, fun x hx _ => by
                by_cases he : x = z
                · exact he ▸ le_rfl
                · exact (hcmp x (Finset.mem_erase.mpr ⟨he, hx⟩)).2.le⟩
        · intro D hD hzD
          exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hD).1 hzD)).2
    · apply Parts.fixed
      rintro D ⟨⟨hD, hG⟩, he⟩
      exact (hocc ⟨D, hD, he ▸ hG, he⟩).elim

noncomputable def closureParts {V : Type} [PartialOrder V] [Fintype V] [DecidableEq V]
    {A : Finset V} (f : V → V) (p : V)
    (hf : ∀ x ∈ A, f x ∈ A) (up : ∀ x ∈ A, x ≤ f x)
    (idem : ∀ x ∈ A, f (f x) = f x)
    (hmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → f x ≤ f y)
    (hp : p ∈ A) (hp' : f p = p) (least : ∀ x ∈ A, f x = x → p ≤ x)
    (k : ℕ) : Parts (fun C => C ∈ orderComplex A) k := by
  classical
  let moved (C : Finset V) := C.filter (fun x => f x ≠ x)
  let best (S : Finset V) := ∃ a ∈ S, ∀ x ∈ S, x ≤ a
  let chooseV (S : Finset V) := if hb : best S then f hb.choose else p
  have good (C : Finset V) (hC : C ∈ orderComplex A) :
      chooseV (moved C) ∈ A ∧ f (chooseV (moved C)) = chooseV (moved C) ∧
      ∀ x ∈ C, x ≤ chooseV (moved C) ∨ chooseV (moved C) ≤ x := by
    obtain ⟨hA, hc⟩ := mem_orderComplex.mp hC
    by_cases hb : best (moved C)
    · simp only [chooseV, dif_pos hb]
      let a := hb.choose
      have hs : a ∈ moved C := hb.choose_spec.1
      have ha := (Finset.mem_filter.mp hs).1
      have htop : ∀ x ∈ moved C, x ≤ a := hb.choose_spec.2
      refine ⟨hf a (hA ha), idem a (hA ha), fun x hx => ?_⟩
      rcases hc x hx a ha with h | h
      · exact Or.inl (h.trans (up a (hA ha)))
      · by_cases he : f x = x
        · exact Or.inr (he ▸ hmono a (hA ha) x (hA hx) h)
        · exact Or.inl ((htop x (Finset.mem_filter.mpr ⟨hx, he⟩)).trans (up a (hA ha)))
    · simp only [chooseV, dif_neg hb]
      refine ⟨hp, hp', fun x hx => Or.inr (least x (hA hx) ?_)⟩
      by_contra hn
      apply hb
      exact chain_greatest ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩⟩
        (fun a ha b hb => hc a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
  apply Parts.fromKey moved (fun C => some (chooseV (moved C)))
  · intro C _ D _ h
    exact Finset.filter_subset_filter _ h
  · intro _ _ _ _ h
    rw [h]
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    obtain ⟨ha, hfix, hcomp⟩ := good C hC
    obtain ⟨hcA, hc⟩ := mem_orderComplex.mp hC
    constructor
    · refine mem_orderComplex.mpr ⟨Finset.insert_subset ha hcA, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
      · rw [ex, ey]; exact Or.inl le_rfl
      · rw [ex]; exact (hcomp y hy).symm
      · rw [ey]; exact hcomp x hx
      · exact hc x hx y hy
    · ext y
      simp only [moved, Finset.mem_filter, Finset.mem_insert]
      grind
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    have hfix := (good C hC).2.1
    refine ⟨(orderComplex_isComplex A).2 _ hC _ (Finset.erase_subset _ _), ?_⟩
    ext y
    simp only [moved, Finset.mem_filter, Finset.mem_erase]
    grind
  · simp

/-- Attach one cone. Its new faces outside the previous union either pair by
the cone vertex or are suspensions of faces of the intersection. -/
noncomputable def coneCoverParts {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V] [DecidableLT V]
    {A U : Finset V} {v : V} (hv : v ∈ A) (hn : v ∉ U) (hU : U ⊆ A)
    (cover : ∀ C ∈ orderComplex A, ¬ C ⊆ U → ∀ x ∈ C, v ≤ x)
    (k : ℕ) (D : Parts (fun C => C ∈ orderComplex U) (k+1))
    (L : Parts (fun C => C ∈ orderComplex (U.filter (v < ·))) k) :
    Parts (fun C => C ∈ orderComplex A) (k+1) := by
  classical
  let outside (C : Finset V) := decide (¬ C ⊆ U)
  have mono (C E : Finset V) (h : C ⊆ E) : outside C ≤ outside E := by
    by_cases he : E ⊆ U
    · simp [outside, he, h.trans he]
    · simp [outside, he]
  apply Parts.stratify outside (fun _ _ _ _ h => mono _ _ h)
  intro j
  cases j with
  | false =>
    apply Parts.congr _ D
    intro C
    simp only [outside, decide_eq_false_iff_not, not_not, mem_orderComplex]
    exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans hU, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
  | true =>
    let tail (C : Finset V) := outside (C.erase v)
    apply Parts.stratify tail (fun C _ E _ h => mono _ _ (Finset.erase_subset_erase _ h))
    intro j
    cases j with
    | true =>
      apply Parts.toggle v
      · rintro C ⟨⟨hc, ho⟩, ht⟩ hnv
        have hno : ¬C ⊆ U := of_decide_eq_true ho
        refine ⟨⟨chain_insert hc hv (fun x hx => Or.inr (cover C hc hno x hx)), ?_⟩, ?_⟩
        · exact decide_eq_true (fun hs => hn (hs (Finset.mem_insert_self ..)))
        · simpa only [tail, Finset.erase_insert hnv] using ho
      · rintro C ⟨⟨hc, _⟩, ht⟩ _
        exact ⟨⟨(orderComplex_isComplex A).2 _ hc _ (Finset.erase_subset _ _), ht⟩, by simp [tail, ht] at *⟩
    | false =>
      apply Parts.attach v _ _ L
      · intro C
        simp only [outside, tail, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
        constructor
        · rintro ⟨⟨hc, ho⟩, ht⟩
          have hvc : v ∈ C := by by_contra h; exact ho (by simpa [Finset.erase_eq_of_notMem h] using ht)
          refine ⟨hvc, mem_orderComplex.mpr ⟨?_, ?_⟩⟩
          · intro x hx
            exact Finset.mem_filter.mpr ⟨ht hx, lt_of_le_of_ne (cover C hc ho x (Finset.mem_of_mem_erase hx))
              (Finset.mem_erase.mp hx).1.symm⟩
          · intro x hx y hy
            exact (mem_orderComplex.mp hc).2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
        · rintro ⟨hvc, ht⟩
          have hu (x) (hx : x ∈ C.erase v) := Finset.mem_filter.mp ((mem_orderComplex.mp ht).1 hx)
          have hCA : C.erase v ∈ orderComplex A := mem_orderComplex.mpr
            ⟨fun x hx => hU (hu x hx).1, (mem_orderComplex.mp ht).2⟩
          refine ⟨⟨Finset.insert_erase hvc ▸ chain_insert hCA hv (fun x hx => Or.inr (hu x hx).2.le),
            fun hs => hn (hs hvc)⟩, fun x hx => (hu x hx).1⟩
      · intro C hC hvc
        exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hC).1 hvc)).2

noncomputable def coneParts {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V]
    (A : Finset V) (v : V) (hv : v ∈ A) (hle : ∀ x ∈ A, v ≤ x) (k : ℕ) :
    Parts (fun C => C ∈ orderComplex A) k :=
  Parts.toggle v (fun C hC _ => chain_insert hC hv (fun x hx => Or.inr (hle x ((mem_orderComplex.mp hC).1 hx))))
    (fun C hC _ => (orderComplex_isComplex A).2 _ hC _ (Finset.erase_subset _ _))

noncomputable def chartParts {V U : Type} [PartialOrder V] [PartialOrder U]
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (A : Finset V) (B : Finset U) (f : V → U) (g : U → V)
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ y ∈ B, f (g y) = y)
    (hle : ∀ x ∈ A, ∀ y ∈ A, x ≤ y ↔ f x ≤ f y)
    {k : ℕ} (D : Parts (fun C => C ∈ orderComplex B) k) : Parts (fun C => C ∈ orderComplex A) k := by
  classical
  have equivC (C : Finset V) (hs : C ⊆ A) : C ∈ orderComplex A ↔ C.image f ∈ orderComplex B := by
    rw [mem_orderComplex, mem_orderComplex]
    constructor
    · rintro ⟨_, h⟩
      constructor
      · rintro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hf x (hs hx)
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact (h a ha b hb).imp (hle _ (hs ha) _ (hs hb)).mp (hle _ (hs hb) _ (hs ha)).mp
    · rintro ⟨_, h⟩
      exact ⟨hs, fun x hx y hy => (h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).imp
        (hle _ (hs hx) _ (hs hy)).mpr (hle _ (hs hy) _ (hs hx)).mpr⟩
  have forward (C) (hc : C ∈ orderComplex A) := (equivC C (mem_orderComplex.mp hc).1).mp hc
  let key (C : Finset V) := D.key (C.image f)
  let p (C : Finset V) := (D.pivot (C.image f)).map g
  have lift (C : Finset V) (hc : C ∈ orderComplex A) (v) (hv : p C = some v) :
      ∃ y ∈ B, D.pivot (C.image f) = some y ∧ v = g y := by
    cases e : D.pivot (C.image f) with
    | none => simp [p, e] at hv
    | some y =>
      refine ⟨y, ?_, rfl, by simpa [p, e, eq_comm] using hv⟩
      by_cases hy : y ∈ C.image f
      · exact (mem_orderComplex.mp (forward C hc)).1 hy
      · exact (mem_orderComplex.mp (D.add _ (forward C hc) _ e hy).1).1 (Finset.mem_insert_self ..)
  apply Parts.fromKey key p
  · intro C hc E he h
    exact D.monotone _ (forward C hc) _ (forward E he) (Finset.image_subset_image h)
  · intro C hc E he h
    exact congrArg (Option.map g) (D.same _ (forward C hc) _ (forward E he) h)
  · intro C hc v hv hn
    obtain ⟨y, hy, hp, rfl⟩ := lift C hc v hv
    have hs := (mem_orderComplex.mp hc).1
    have hn' : y ∉ C.image f := by
      intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact hn (by simpa [hgf x (hs hx)] using hx)
    obtain ⟨ha, he⟩ := D.add _ (forward C hc) _ hp hn'
    have hi : (insert (g y) C).image f = insert y (C.image f) := by simp [hfg y hy]
    exact ⟨(equivC _ (Finset.insert_subset (hg y hy) hs)).mpr (hi ▸ ha), by simpa only [key, hi] using he⟩
  · intro C hc v hv hm
    obtain ⟨y, hy, hp, rfl⟩ := lift C hc v hv
    have heq : (C.erase (g y)).image f = (C.image f).erase y := by
      ext w
      simp only [Finset.mem_image, Finset.mem_erase]
      have h := (mem_orderComplex.mp hc).1
      constructor
      · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
        exact ⟨fun eq => hne ((hgf _ (h hx)).symm.trans (congrArg g eq)), x, hx, rfl⟩
      · rintro ⟨hne, x, hx, rfl⟩
        exact ⟨x, ⟨fun eq => hne ((congrArg f eq).trans (hfg _ hy)), hx⟩, rfl⟩
    have hym : y ∈ C.image f := hfg _ hy ▸ Finset.mem_image_of_mem f hm
    exact ⟨(orderComplex_isComplex A).2 _ hc _ (Finset.erase_subset _ _), by
      simpa only [key, heq] using (D.erase _ (forward C hc) _ hp hym).2⟩
  · intro C hc hp
    have e : D.pivot (C.image f) = none := by cases he : D.pivot (C.image f) <;> simp_all [p]
    have hinj : Set.InjOn f (C : Set V) := fun x hx y hy h =>
      (hgf x ((mem_orderComplex.mp hc).1 hx)).symm.trans ((congrArg g h).trans (hgf y ((mem_orderComplex.mp hc).1 hy)))
    simpa only [Finset.card_image_of_injOn hinj] using D.terminal _ (forward C hc) e

private noncomputable def generated {V : Type} [PartialOrder V] (I B : Finset V) : Finset V := by
  classical exact I.filter (fun x => ∃ a ∈ B, a ≤ x)

private theorem mem_generated {V : Type} [PartialOrder V] {I B : Finset V} {x : V} :
    x ∈ generated I B ↔ x ∈ I ∧ ∃ a ∈ B, a ≤ x := by classical simp [generated]

/-- Cones based at successive atoms. Only the part above each atom that has
already occurred needs a certificate of one smaller cardinality. -/
theorem atomParts {V L : Type} [PartialOrder V] [Fintype V] [DecidableEq V] [DecidableLT V]
    [LinearOrder L] (I B : Finset V) (s : V → L) (k : ℕ)
    (anti : ∀ a ∈ B, ∀ b ∈ B, a ≤ b → a = b)
    (inj : Set.InjOn s (B : Set V)) (sub : B ⊆ I) (hn : B.Nonempty)
    (cover : ∀ x ∈ I, ∃ a ∈ B, a ≤ x)
    (links : ∀ a ∈ B, (B.filter (fun x => s x < s a)).Nonempty →
      Nonempty (Parts (fun C => C ∈ orderComplex
        ((generated I (B.filter (fun x => s x < s a))).filter (a < ·))) k)) :
    Nonempty (Parts (fun C => C ∈ orderComplex I) (k+1)) := by
  classical
  have full : generated I B = I := by ext x; rw [mem_generated]; exact ⟨And.left, fun h => ⟨h, cover x h⟩⟩
  rw [← full]
  suffices go : ∀ S ⊆ B, S.Nonempty → (∀ a ∈ S, ∀ x ∈ B, s x < s a → x ∈ S) →
      Nonempty (Parts (fun C => C ∈ orderComplex (generated I S)) (k+1)) from
    go B (fun _ h => h) hn (fun _ _ _ h _ => h)
  intro S
  induction S using Finset.strongInductionOn
  case _ S ih =>
    intro hS hne hlower
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image s hne
    let Z := S.erase a
    have hZ : Z = B.filter (fun x => s x < s a) := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp hx
        exact ⟨hS hxS, lt_of_le_of_ne (hmax x hxS) (fun e => hxa (inj (hS hxS) (hS ha) e))⟩
      · rintro ⟨hx, hlt⟩
        exact Finset.mem_erase.mpr ⟨fun e => (ne_of_lt hlt) (congrArg s e), hlower a ha x hx hlt⟩
    have haA : a ∈ generated I S := mem_generated.mpr ⟨sub (hS ha), a, ha, le_rfl⟩
    by_cases hnZ : Z.Nonempty
    · have hZU : Z ⊆ S := Finset.erase_subset _ _
      obtain ⟨old⟩ := ih Z (Finset.erase_ssubset ha) (hZU.trans hS) hnZ (by
        intro y hy x hx hxy
        rw [hZ, Finset.mem_filter] at hy ⊢
        exact ⟨hx, hxy.trans hy.2⟩)
      have hlink := links a (hS ha) (hZ ▸ hnZ)
      rw [← hZ] at hlink
      refine ⟨coneCoverParts haA ?_ ?_ ?_ k old hlink.some⟩
      · intro h
        obtain ⟨_, b, hb, hba⟩ := mem_generated.mp h
        exact (Finset.mem_erase.mp hb).1 (anti b (hS (hZU hb)) a (hS ha) hba)
      · intro x hx
        obtain ⟨hI, b, hb, hbx⟩ := mem_generated.mp hx
        exact mem_generated.mpr ⟨hI, b, hZU hb, hbx⟩
      · intro C hc hnot
        obtain ⟨hA, hcomp⟩ := mem_orderComplex.mp hc
        have hnon : C.Nonempty := by by_contra! he; exact hnot (by simp [he])
        obtain ⟨x, hx, hm⟩ := chain_least hnon hcomp
        obtain ⟨_, b, hb, hbx⟩ := mem_generated.mp (hA hx)
        by_cases e : b = a
        · exact fun y hy => (e ▸ hbx).trans (hm y hy)
        · exfalso
          apply hnot
          intro y hy
          exact mem_generated.mpr ⟨(mem_generated.mp (hA hy)).1, b, Finset.mem_erase.mpr ⟨e, hb⟩, hbx.trans (hm y hy)⟩
    · exact ⟨coneParts _ a haA (fun x hx => by
        obtain ⟨_, b, hb, hbx⟩ := mem_generated.mp hx
        by_cases e : b = a
        · exact e ▸ hbx
        · exact (hnZ ⟨b, Finset.mem_erase.mpr ⟨e, hb⟩⟩).elim) _⟩

noncomputable def selection {V : Type} [DecidableEq V] (Ω X P : Finset V)
    (rs : List ℕ) : Finset (Finset V) := by
  classical exact Ω.powerset.filter (fun Y => X ⊆ Y ∧ Y.card ∈ rs ∧ ∃ i ∈ Y, i ∈ P)

theorem mem_selection {V : Type} [DecidableEq V] {Ω X P Y : Finset V} {rs : List ℕ} :
    Y ∈ selection Ω X P rs ↔ Y ⊆ Ω ∧ X ⊆ Y ∧ Y.card ∈ rs ∧ ∃ i ∈ Y, i ∈ P := by
  classical simp [selection, and_assoc]

private theorem min_selection {V : Type} [DecidableEq V] {Ω X P Y : Finset V} {r : ℕ}
    (hXY : X ⊆ Y) (hY : Y ⊆ Ω) (hr : X.card < r) (hrY : r ≤ Y.card) (hit : ∃ i ∈ Y, i ∈ P) :
    ∃ A ∈ selection Ω X P [r], A ⊆ Y := by
  classical
  obtain ⟨i, hi, hp⟩ := hit
  obtain ⟨A, hl, hu, ha⟩ := Finset.exists_subsuperset_card_eq (Finset.insert_subset hi hXY)
    ((Finset.card_insert_le ..).trans hr) hrY
  exact ⟨A, mem_selection.mpr ⟨hu.trans hY, (Finset.subset_insert _ _).trans hl,
    by simp [ha], i, hl (Finset.mem_insert_self ..), hp⟩, hu⟩

private theorem cheaper {V : Type} [DecidableEq V] {A B : Finset V} (w : V → ℕ)
    (inj : Function.Injective w) (hne : B ≠ A) (hc : B.card = A.card)
    (sum : ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i) :
    ∃ i ∈ B \ A, ∃ j ∈ A \ B, w i < w j := by
  classical
  by_contra! h
  have hab : ¬A ⊆ B := fun hs => hne (Finset.eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨j, hj, hjB⟩ := Finset.not_subset.mp hab
  have hne' : (A \ B).Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨hj,hjB⟩⟩
  obtain ⟨m, hm, hmax⟩ := (A \ B).exists_max_image w hne'
  have hmin (i) (hi : i ∈ B \ A) : w m + 1 ≤ w i := by
    apply Nat.succ_le_of_lt
    exact lt_of_le_of_ne (h i hi m hm) (fun e =>
      (Finset.mem_sdiff.mp hi).2 ((inj e) ▸ (Finset.mem_sdiff.mp hm).1))
  have cc : (A \ B).card = (B \ A).card := by
    simp only [Finset.card_sdiff, hc, Finset.inter_comm A B]
  have hs₁ : (∑ x ∈ A \ B, w x) ≤ (A \ B).card * w m := by
    simpa using Finset.sum_le_sum hmax
  have hs₂ : (B \ A).card * (w m + 1) ≤ ∑ x ∈ B \ A, w x := by
    simpa using Finset.sum_le_sum hmin
  have ha := Finset.sum_sdiff (f := w) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hb := Finset.sum_sdiff (f := w) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  have ea : A \ (A ∩ B) = A \ B := by ext; simp <;> tauto
  have eb : B \ (A ∩ B) = B \ A := by ext; simp <;> tauto
  rw [ea] at ha
  rw [eb] at hb
  rw [← cc, Nat.mul_add, Nat.mul_one] at hs₂
  have := Finset.card_pos.mpr hne'
  omega

/-- Rank-selected Boolean intervals, with an optional restriction requiring
a selected face to meet the given preferred subset of the variable coordinates. -/
theorem booleanSelectionParts {V : Type} [Fintype V] [DecidableEq V] (rs : List ℕ)
    (Ω X P : Finset V) (hX : X ⊆ Ω) (hP : P ⊆ Ω \ X) (hPn : P.Nonempty)
    (hsort : rs.Pairwise (· < ·)) (hr : ∀ r ∈ rs, X.card < r ∧ r ≤ Ω.card) :
    Nonempty (Parts (fun C => C ∈ orderComplex (selection Ω X P rs)) rs.length) := by
  classical
  induction rs generalizing X P with
  | nil =>
    refine ⟨Parts.fixed ?_⟩
    intro C hc
    have h : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Y hy
      have hY := mem_selection.mp ((mem_orderComplex.mp hc).1 hy)
      simpa using hY.2.2.1
    simp [h]
  | cons r rs ih =>
    let I := selection Ω X P (r :: rs)
    let B := selection Ω X P [r]
    let e := Fintype.equivFin V
    let w (x : V) := if x ∈ P then (e x).val else Fintype.card V + (e x).val
    have small {x y : V} (h : w x < w y) (hy : y ∈ P) : x ∈ P := by
      by_contra hn; have := (e y).isLt; simp [w, hy, hn] at h; omega
    have wi : Function.Injective w := by
      intro x y hw
      apply e.injective; apply Fin.ext
      have hx' := (e x).isLt
      have hy' := (e y).isLt
      by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp_all [w] <;> omega
    let score (A : Finset V) : Lex (ℕ × ℕ) := toLex (∑ i ∈ A, w i, ((Fintype.equivFin (Finset V)) A).val)
    have si : Function.Injective score := fun _ _ he =>
      (Fintype.equivFin (Finset V)).injective (Fin.ext (congrArg (fun z => (ofLex z).2) he))
    have hr' := hr r (List.mem_cons_self ..)
    have Bcard (a : Finset V) (h : a ∈ B) : a.card = r := by simpa using (mem_selection.mp h).2.2.1
    have sub : B ⊆ I := by
      intro a ha
      obtain ⟨h₁,h₂,_,h₃⟩ := mem_selection.mp ha
      exact mem_selection.mpr ⟨h₁,h₂,by simp [Bcard a ha],h₃⟩
    have pair := List.pairwise_cons.mp hsort
    have Bne : B.Nonempty := by
      obtain ⟨i, hi⟩ := hPn
      obtain ⟨a,ha,_⟩ := min_selection hX (Finset.Subset.refl Ω) hr'.1 hr'.2
        ⟨i,(Finset.mem_sdiff.mp (hP hi)).1,hi⟩
      exact ⟨a,ha⟩
    apply atomParts I B score rs.length (fun a ha b hb h =>
      Finset.eq_of_subset_of_card_le h (by rw [Bcard a ha, Bcard b hb])) si.injOn sub Bne
    · intro Y hy
      obtain ⟨hΩ, hx, hcard, hit⟩ := mem_selection.mp hy
      have hle : r ≤ Y.card := by rcases List.mem_cons.mp hcard with he | he
                                  · omega
                                  · exact (pair.1 _ he).le
      exact min_selection hx hΩ hr'.1 hle hit
    · intro a ha hprev
      let P' := (Ω \ a).filter (fun i => ∃ j ∈ a \ X, w i < w j)
      let prev := B.filter (fun b => score b < score a)
      have hA := mem_selection.mp ha
      have h₁ (b : Finset V) (hb : b ∈ prev) : ∃ i ∈ b, i ∈ P' := by
        obtain ⟨hb, hlt⟩ := Finset.mem_filter.mp hb
        have hB := mem_selection.mp hb
        have hs : (∑ i ∈ b, w i) ≤ ∑ i ∈ a, w i := by
          have fst {p q : ℕ × ℕ} (h : Prod.Lex (· < ·) (· < ·) p q) : p.1 ≤ q.1 := by
            cases h with
            | left _ _ h => exact h.le
            | right => exact le_rfl
          exact fst hlt
        obtain ⟨i, hi, j, hj, hij⟩ := cheaper w wi (fun he => (ne_of_lt (Finset.mem_filter.mp
          (show b ∈ prev from Finset.mem_filter.mpr ⟨hb,hlt⟩)).2) (congrArg score he))
          (by rw [Bcard b hb, Bcard a ha]) hs
        obtain ⟨hib, hia⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hja, hjb⟩ := Finset.mem_sdiff.mp hj
        exact ⟨i, hib, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hB.1 hib, hia⟩,
          j, Finset.mem_sdiff.mpr ⟨hja, fun h => hjb (hB.2.1 h)⟩, hij⟩⟩
      have h₂ (Y : Finset V) (haY : a ⊆ Y) (i : V) (hi : i ∈ Y) (hi' : i ∈ P') :
          ∃ b ∈ prev, b ⊆ Y := by
        obtain ⟨hiΩ, j, hj, hij⟩ := Finset.mem_filter.mp hi'
        obtain ⟨hiΩ, hia⟩ := Finset.mem_sdiff.mp hiΩ
        obtain ⟨hja, hjX⟩ := Finset.mem_sdiff.mp hj
        let b := insert i (a.erase j)
        have hin : i ∉ a.erase j := fun h => hia (Finset.mem_of_mem_erase h)
        have hc : b.card = r := by
          change (insert i (a.erase j)).card = r
          rw [Finset.card_insert_of_notMem hin, Finset.card_erase_add_one hja, Bcard a ha]
        have hb : b ∈ B := mem_selection.mpr ⟨Finset.insert_subset hiΩ ((Finset.erase_subset _ _).trans hA.1),
          fun x hx => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun he => hjX (he ▸ hx), hA.2.1 hx⟩), by simp [hc], by
          obtain ⟨x,hxa,hxP⟩ := hA.2.2.2
          by_cases he : x = j
          · exact ⟨i, Finset.mem_insert_self .., small hij (he ▸ hxP)⟩
          · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hxa⟩),hxP⟩⟩
        have hs : (∑ x ∈ b, w x) < ∑ x ∈ a, w x := by
          rw [show b = insert i (a.erase j) from rfl, Finset.sum_insert hin]
          have := Finset.sum_erase_add a w hja
          omega
        exact ⟨b, Finset.mem_filter.mpr ⟨hb, Prod.Lex.left _ _ hs⟩,
          Finset.insert_subset hi ((Finset.erase_subset _ _).trans haY)⟩
      have hP'n : P'.Nonempty := by
        obtain ⟨b,hb⟩ := hprev
        obtain ⟨i,_,hi⟩ := h₁ b hb
        exact ⟨i,hi⟩
      have eql : (generated I prev).filter (a < ·) = selection Ω a P' rs := by
        ext Y
        simp only [Finset.mem_filter, mem_generated, mem_selection]
        constructor
        · rintro ⟨⟨hI, b, hb, hbY⟩, halt⟩
          obtain ⟨i, hib, hiP'⟩ := h₁ b hb
          obtain ⟨hΩ,_,hR,_⟩ := mem_selection.mp hI
          rcases List.mem_cons.mp hR with he | he
          · have := Finset.card_lt_card halt
            rw [Bcard a ha] at this
            omega
          · exact ⟨hΩ,halt.le,he,i,hbY hib,hiP'⟩
        · rintro ⟨hΩ,haY,hR,i,hi,hiP⟩
          have hne : a ≠ Y := by intro he; have hlt := pair.1 _ hR; have hEq := congrArg Finset.card he; rw [Bcard a ha] at hEq; omega
          obtain ⟨b,hb,hbY⟩ := h₂ Y haY i hi hiP
          obtain ⟨j,hja,hjP⟩ := hA.2.2.2
          exact ⟨⟨mem_selection.mpr ⟨hΩ,hA.2.1.trans haY,List.mem_cons_of_mem _ hR,j,haY hja,hjP⟩,
            b,hb,hbY⟩, lt_of_le_of_ne haY hne⟩
      change Nonempty (Parts (fun C => C ∈ orderComplex ((generated I prev).filter (a < ·))) _)
      rw [eql]
      exact ih a P' hA.1 (Finset.filter_subset _ _) hP'n pair.2
        (fun r' hr'' => ⟨by rw [Bcard a ha]; exact pair.1 _ hr'', (hr _ (List.mem_cons_of_mem _ hr'')).2⟩)

def closedStar {V : Type*} [DecidableEq V] (A : Finset (Finset V)) (v : V) :=
  A.filter fun C => insert v C ∈ A

section Glue

variable {V : Type} [LinearOrder V]
variable {A B : Finset (Finset V)}

theorem complex_union (hA : F1.IsComplex A) (hB : F1.IsComplex B) : F1.IsComplex (A ∪ B) := by
  refine ⟨Finset.mem_union_left _ hA.1, ?_⟩
  intro C hC D hd
  rcases Finset.mem_union.mp hC with h | h
  · exact Finset.mem_union_left _ (hA.2 _ h _ hd)
  · exact Finset.mem_union_right _ (hB.2 _ h _ hd)

theorem complex_inter (hA : F1.IsComplex A) (hB : F1.IsComplex B) : F1.IsComplex (A ∩ B) := by
  refine ⟨Finset.mem_inter.mpr ⟨hA.1, hB.1⟩, ?_⟩
  intro C hC D hd
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hC
  exact Finset.mem_inter.mpr ⟨hA.2 _ a _ hd, hB.2 _ b _ hd⟩

theorem link_union (hA : F1.IsComplex A) (hB : F1.IsComplex B) (C : Finset V) :
    F1.link (A ∪ B) C = F1.link A C ∪ F1.link B C := by
  ext T
  simp only [F1.link, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨_, hd, h | h⟩
    · exact Or.inl ⟨hA.2 _ h _ Finset.subset_union_left, hd, h⟩
    · exact Or.inr ⟨hB.2 _ h _ Finset.subset_union_left, hd, h⟩
  · rintro (⟨ht,hd,h⟩ | ⟨ht,hd,h⟩)
    · exact ⟨Or.inl ht, hd, Or.inl h⟩
    · exact ⟨Or.inr ht, hd, Or.inr h⟩

theorem link_inter (A B : Finset (Finset V)) (C : Finset V) :
    F1.link (A ∩ B) C = F1.link A C ∩ F1.link B C := by
  ext T
  simp only [F1.link, Finset.mem_filter, Finset.mem_inter]
  tauto

theorem link_empty_of_nonface (hA : F1.IsComplex A) {C : Finset V} (hc : C ∉ A) :
    F1.link A C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  exact hc (hA.2 _ (Finset.mem_filter.mp hT).2.2 _ Finset.subset_union_right)

theorem dim_union (A B : Finset (Finset V)) : F1.dim (A ∪ B) = max (F1.dim A) (F1.dim B) := by
  rw [F1.dim, Finset.sup_union]
  change ((max (A.sup Finset.card) (B.sup Finset.card) : ℕ) : ℤ) - 1 =
    max (((A.sup Finset.card : ℕ) : ℤ) - 1) (((B.sup Finset.card : ℕ) : ℤ) - 1)
  omega

theorem pure_union (pA : F1.IsPure A) (pB : F1.IsPure B) (eqd : F1.dim A = F1.dim B) :
    F1.IsPure (A ∪ B) := by
  intro F hF
  have hf : F ∈ A ∪ B ∧ ∀ T ∈ A ∪ B, F ⊆ T → F = T := by simpa [F1.facets] using hF
  rw [dim_union, eqd, max_self]
  rcases Finset.mem_union.mp hf.1 with ha | hb
  · rw [← eqd]
    apply pA
    exact Finset.mem_filter.mpr ⟨ha, fun T ht => hf.2 T (Finset.mem_union_left _ ht)⟩
  · apply pB
    exact Finset.mem_filter.mpr ⟨hb, fun T ht => hf.2 T (Finset.mem_union_right _ ht)⟩

theorem dim_link_of_pure (hA : F1.IsComplex A) (pA : F1.IsPure A) {C : Finset V} (hC : C ∈ A) :
    F1.dim (F1.link A C) = F1.dim A - C.card := by
  classical
  let family := A.filter (C ⊆ ·)
  have hn : family.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := family.exists_max_image Finset.card hn
  obtain ⟨hFA, hCF⟩ := Finset.mem_filter.mp hF
  have hf : F ∈ F1.facets A := by
    simp only [F1.facets, Finset.mem_filter]
    exact ⟨hFA, fun T ht hs => Finset.eq_of_subset_of_card_le hs
      (hmax T (Finset.mem_filter.mpr ⟨ht, hCF.trans hs⟩))⟩
  have p := pA F hf
  have hF' : F \ C ∈ F1.link A C := by
    apply Finset.mem_filter.mpr
    refine ⟨hA.2 _ hFA _ Finset.sdiff_subset, Finset.disjoint_left.mpr (fun _ hi => (Finset.mem_sdiff.mp hi).2), ?_⟩
    simpa [Finset.sdiff_union_of_subset hCF] using hFA
  have low : (F \ C).card ≤ (F1.link A C).sup Finset.card := Finset.le_sup hF'
  have up : (F1.link A C).sup Finset.card ≤ F.card - C.card := by
    apply Finset.sup_le
    intro T hT
    obtain ⟨_, hd, hu⟩ := Finset.mem_filter.mp hT
    have c := hmax (T ∪ C) (Finset.mem_filter.mpr ⟨hu, Finset.subset_union_right⟩)
    rw [Finset.card_union_of_disjoint hd] at c
    omega
  rw [Finset.card_sdiff_of_subset hCF] at low
  have ccf := Finset.card_le_card hCF
  change (F.card : ℤ) - 1 = F1.dim A at p
  unfold F1.dim at p ⊢
  omega

theorem middle_zero {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module ℤ M] [Module ℤ N] [Module ℤ P] (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P)
    (h : f.range = g.ker) [Subsingleton M] [Subsingleton P] : Subsingleton N := by
  have hz (n : N) : n = 0 := by
    have hn : n ∈ g.ker := Subsingleton.elim (g n) 0
    rw [← h] at hn
    obtain ⟨m,rfl⟩ := hn
    rw [Subsingleton.elim m 0, map_zero]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem homology_union_zero (hA : F1.IsComplex A) (hB : F1.IsComplex B) (i : ℤ)
    (a : Subsingleton (F1.homology A i)) (b : Subsingleton (F1.homology B i))
    (c : Subsingleton (F1.homology (A ∩ B) (i - 1))) : Subsingleton (F1.homology (A ∪ B) i) := by
  have maps := F6.LesMaps.lesMapFacts_of (V := V) F6.RelChain.bdBd F6.RelChain.sesFacts
  have ex := F6.LesExact.exactRel_of F6.RelChain.bdBd F6.RelChain.sesFacts maps
    (A ∩ B) B (complex_inter hA hB) hB Finset.inter_subset_right i
  have hr := middle_zero (F10.relProjHom B (A ∩ B) i) (F10.connHom B (A ∩ B) i (i - 1)) ex
  have he : (A ∪ B) \ A = B \ (A ∩ B) := by ext; simp; tauto
  change Subsingleton (F1.homology (B \ (A ∩ B)) i) at hr
  have huv : Subsingleton (F10.relHomology (A ∪ B) A i) := by
    change Subsingleton (F1.homology ((A ∪ B) \ A) i)
    rw [he]
    exact hr
  exact middle_zero (F10.inclHom A (A ∪ B) i) (F10.relProjHom (A ∪ B) A i)
    (F6.LesExact.exactTotal_of F6.RelChain.bdBd F6.RelChain.sesFacts maps A (A ∪ B) hA
      (complex_union hA hB) Finset.subset_union_left i)

/-- Pure Cohen–Macaulay of a specified dimension. -/
def CMdim (A : Finset (Finset V)) (n : ℤ) := F1.IsPure A ∧ F1.IsCM A ∧ F1.dim A = n

theorem cm_glue {n : ℤ} (ha : CMdim A n) (hb : CMdim B n) (hc : CMdim (A ∩ B) (n - 1)) :
    CMdim (A ∪ B) n := by
  obtain ⟨pa, ca, da⟩ := ha
  obtain ⟨pb, cb, db⟩ := hb
  obtain ⟨pc, cc, dc⟩ := hc
  refine ⟨pure_union pa pb (da.trans db.symm), ⟨complex_union ca.1 cb.1, ?_⟩, by
    rw [dim_union, da, db, max_self]⟩
  intro C hC i hi
  rw [link_union ca.1 cb.1] at hi ⊢
  by_cases aC : C ∈ A
  · by_cases bC : C ∈ B
    · have iC := Finset.mem_inter.mpr ⟨aC,bC⟩
      have La := dim_link_of_pure ca.1 pa aC
      have Lb := dim_link_of_pure cb.1 pb bC
      have Li := dim_link_of_pure cc.1 pc iC
      rw [dim_union, La, Lb, da, db, max_self] at hi
      apply homology_union_zero (link_complex ca.1 aC) (link_complex cb.1 bC)
      · exact ca.2 C aC i (by omega)
      · exact cb.2 C bC i (by omega)
      · rw [← link_inter]
        exact cc.2 C iC (i-1) (by omega)
    · rw [link_empty_of_nonface cb.1 bC, Finset.union_empty] at hi ⊢
      exact ca.2 _ aC i hi
  · have bC := (Finset.mem_union.mp hC).resolve_left aC
    rw [link_empty_of_nonface ca.1 aC, Finset.empty_union] at hi ⊢
    exact cb.2 _ bC i hi

end Glue

section Cone

variable {V : Type} [LinearOrder V] [Fintype V]
variable {A : Finset (Finset V)} {v : V}

theorem mem_closedStar (hA : F1.IsComplex A) {C : Finset V} :
    C ∈ closedStar A v ↔ insert v C ∈ A := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
    Finset.mem_filter.mpr ⟨hA.2 _ h _ (Finset.subset_insert ..), h⟩⟩

theorem star_complex (hA : F1.IsComplex A) (hv : {v} ∈ A) :
    F1.IsComplex (closedStar A v) := by
  refine ⟨(mem_closedStar hA).mpr (by simpa using hv), ?_⟩
  intro C hC T hTC
  exact (mem_closedStar hA).mpr (hA.2 _ ((mem_closedStar hA).mp hC) _ (Finset.insert_subset_insert _ hTC))

theorem star_add (hA : F1.IsComplex A) {C : Finset V} (h : C ∈ closedStar A v) :
    insert v C ∈ closedStar A v := by
  simpa only [mem_closedStar hA, Finset.insert_idem] using h

private theorem star_link_at (hA : F1.IsComplex A) :
    F1.link (closedStar A v) {v} = F1.link A {v} := by
  ext C
  simp only [F1.link, Finset.mem_filter, Finset.union_singleton, Finset.disjoint_singleton_right,
    mem_closedStar hA, Finset.insert_idem]
  exact ⟨fun ⟨hi,hn,_⟩ => ⟨hA.2 _ hi _ (Finset.subset_insert ..),hn,hi⟩,
    fun ⟨_,hn,hi⟩ => ⟨hi,hn,hi⟩⟩

private theorem dim_star (hA : F1.IsComplex A) (hv : {v} ∈ A) :
    F1.dim (closedStar A v) = F1.dim (F1.link A {v}) + 1 := by
  let S := closedStar A v
  let L := F1.link A {v}
  obtain ⟨F, hF, hmax⟩ := S.exists_max_image Finset.card ⟨∅, (star_complex hA hv).1⟩
  have hFv : v ∈ F := by
    by_contra hn
    have h := hmax _ (star_add hA hF)
    simp [Finset.card_insert_of_notMem hn] at h
  have erase_in : F.erase v ∈ L := by
    apply Finset.mem_filter.mpr
    refine ⟨hA.2 F (Finset.mem_filter.mp hF).1 _ (Finset.erase_subset ..), by simp, ?_⟩
    simpa [hFv] using (Finset.mem_filter.mp hF).1
  have low : (F.erase v).card ≤ L.sup Finset.card := Finset.le_sup erase_in
  have up : L.sup Finset.card ≤ F.card - 1 := by
    apply Finset.sup_le
    intro T hT
    obtain ⟨_, hd, hU⟩ := Finset.mem_filter.mp hT
    have hs : insert v T ∈ S := (mem_closedStar hA).mpr (by simpa using hU)
    have h := hmax _ hs
    rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hd)] at h
    omega
  have hsup : S.sup Finset.card = F.card := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hF)
  have hcard := Finset.card_erase_add_one hFv
  change ((S.sup Finset.card : ℕ) : ℤ) - 1 = ((L.sup Finset.card : ℕ) : ℤ) - 1 + 1
  omega

theorem CMdim_closedStar (hA : F1.IsComplex A) (hv : {v} ∈ A) {n : ℤ}
    (hL : CMdim (F1.link A {v}) n) : CMdim (closedStar A v) (n+1) := by
  obtain ⟨pL, cL, dL⟩ := hL
  have hS := star_complex hA hv
  have dS := dim_star hA hv
  refine ⟨?_, ⟨hS, ?_⟩, by omega⟩
  · intro F hF
    simp only [F1.facets, Finset.mem_filter] at hF
    obtain ⟨hF, hmax⟩ := hF
    have he := hmax (insert v F) (star_add hA hF) (Finset.subset_insert ..)
    have hvF : v ∈ F := he ▸ Finset.mem_insert_self ..
    have hFL : F.erase v ∈ F1.link A {v} := by
      refine Finset.mem_filter.mpr ⟨hA.2 _ (Finset.mem_filter.mp hF).1 _ (Finset.erase_subset ..), by simp, ?_⟩
      simpa [hvF] using (Finset.mem_filter.mp hF).1
    have hfac : F.erase v ∈ F1.facets (F1.link A {v}) := by
      simp only [F1.facets, Finset.mem_filter]
      refine ⟨hFL, fun T hT hFT => ?_⟩
      obtain ⟨_, hd, hU⟩ := Finset.mem_filter.mp hT
      have hs : insert v T ∈ closedStar A v := (mem_closedStar hA).mpr (by simpa using hU)
      have hsub := Finset.insert_subset_insert v hFT
      rw [Finset.insert_erase hvF] at hsub
      rw [hmax _ hs hsub, Finset.erase_insert (Finset.disjoint_singleton_right.mp hd)]
    have p := pL _ hfac
    have hc := Finset.card_erase_add_one hvF
    omega
  · intro C hC i hi
    by_cases hvC : v ∈ C
    · rw [← link_erase hS hvC, star_link_at hA] at hi ⊢
      apply cL.2 _ _ i hi
      refine Finset.mem_filter.mpr ⟨hA.2 _ (Finset.mem_filter.mp hC).1 _ (Finset.erase_subset ..), by simp, ?_⟩
      simpa [hvC] using (Finset.mem_filter.mp hC).1
    · let L := F1.link (closedStar A v) C
      have add (T : Finset V) (hT : T ∈ L) : insert v T ∈ L := by
        obtain ⟨ht, hd, hu⟩ := Finset.mem_filter.mp hT
        apply Finset.mem_filter.mpr
        exact ⟨star_add hA ht, Finset.disjoint_insert_left.mpr ⟨hvC,hd⟩,
          by simpa [Finset.insert_union] using star_add hA hu⟩
      have hL := link_complex hS hC
      exact F10.Glueing.cone_acyclic L hL v (add ∅ hL.1) add i

end Cone

/-- A Boolean interval restricted to prescribed ranks and to sets meeting P.
Either endpoint cut of such a family is again of this form. -/
structure RankSelection (V : Type) [DecidableEq V] where
  Ω : Finset V
  X : Finset V
  P : Finset V
  rs : List ℕ
  sub : X ⊆ Ω
  extra : P ⊆ Ω \ X
  sorted : rs.Pairwise (· < ·)
  bounds : ∀ r ∈ rs, X.card < r ∧ r ≤ Ω.card

namespace RankSelection
variable {V : Type} [DecidableEq V] [Fintype V]

noncomputable def carrier (Z : RankSelection V) := selection Z.Ω Z.X Z.P Z.rs

theorem mem_carrier {Z : RankSelection V} {Y : Finset V} :
    Y ∈ Z.carrier ↔ Y ⊆ Z.Ω ∧ Z.X ⊆ Y ∧ Y.card ∈ Z.rs ∧ ∃ i ∈ Y, i ∈ Z.P := mem_selection

def below (Z : RankSelection V) (B : Finset V) (hB : B ∈ Z.carrier) : RankSelection V where
  Ω := B
  X := Z.X
  P := Z.P ∩ B
  rs := Z.rs.filter (· < B.card)
  sub := (mem_carrier.mp hB).2.1
  extra := fun _ hi => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2,
    (Finset.mem_sdiff.mp (Z.extra (Finset.mem_inter.mp hi).1)).2⟩
  sorted := Z.sorted.filter _
  bounds := by
    intro r hr
    obtain ⟨h, h'⟩ := List.mem_filter.mp hr
    exact ⟨(Z.bounds r h).1, (of_decide_eq_true h').le⟩

def above (Z : RankSelection V) (B : Finset V) (hB : B ∈ Z.carrier) : RankSelection V where
  Ω := Z.Ω
  X := B
  P := Z.Ω \ B
  rs := Z.rs.filter (B.card < ·)
  sub := (mem_carrier.mp hB).1
  extra := Finset.Subset.rfl
  sorted := Z.sorted.filter _
  bounds := by
    intro r hr
    obtain ⟨h, h'⟩ := List.mem_filter.mp hr
    exact ⟨of_decide_eq_true h', (Z.bounds r h).2⟩

theorem mem_below {Z : RankSelection V} {B Y : Finset V} (hb : B ∈ Z.carrier) :
    Y ∈ (Z.below B hb).carrier ↔ Y ∈ Z.carrier ∧ Y < B := by
  rw [mem_carrier, mem_carrier]
  simp only [below, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
  constructor
  · rintro ⟨hy, hx, ⟨hr,hlt⟩, i, hi, hp, _⟩
    exact ⟨⟨hy.trans (mem_carrier.mp hb).1,hx,hr,i,hi,hp⟩,
      lt_of_le_of_ne hy (fun e => hlt.ne (congrArg Finset.card e))⟩
  · rintro ⟨⟨_, hx, hr, i, hi, hp⟩, hlt⟩
    exact ⟨hlt.le, hx, ⟨hr, Finset.card_lt_card hlt⟩, i, hi, hp, hlt.le hi⟩

theorem mem_above {Z : RankSelection V} {B Y : Finset V} (hb : B ∈ Z.carrier) :
    Y ∈ (Z.above B hb).carrier ↔ Y ∈ Z.carrier ∧ B < Y := by
  rw [mem_carrier, mem_carrier]
  simp only [above, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
  obtain ⟨_, hxB, _, p, hp, hpP⟩ := mem_carrier.mp hb
  constructor
  · rintro ⟨hy, hx, ⟨hr,hlt⟩, _⟩
    exact ⟨⟨hy, hxB.trans hx, hr, p, hx hp, hpP⟩,
      lt_of_le_of_ne hx (fun e => hlt.ne (congrArg Finset.card e))⟩
  · rintro ⟨⟨hy, _, hr, _⟩, hlt⟩
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp (not_le_of_gt hlt)
    exact ⟨hy, hlt.le, ⟨hr, Finset.card_lt_card hlt⟩, i, hi, hy hi, hni⟩

theorem range_chart (Z : RankSelection V) {lo hi : Option (Finset V)}
    (h : properBounds Z.carrier lo hi) : ∃ W : RankSelection V,
      openRange Z.carrier lo hi = W.carrier := by
  cases hi with
  | none =>
    cases lo with
    | none => exact ⟨Z, by ext; simp [mem_openRange]⟩
    | some a =>
      exact ⟨Z.above a (h.1 a rfl), by ext; simp [mem_openRange, mem_above]⟩
  | some b =>
    let Z' := Z.below b (h.2.1 b rfl)
    cases lo with
    | none => exact ⟨Z', by ext; simp [Z', mem_openRange, mem_below]⟩
    | some a =>
      have ha : a ∈ Z'.carrier := (mem_below _).mpr ⟨h.1 a rfl, h.2.2 a rfl b rfl⟩
      exact ⟨Z'.above a ha, by ext; simp [Z', mem_openRange, mem_above, mem_below, and_comm, and_assoc, and_left_comm]⟩

private theorem card_image_eq {C : Finset (Finset V)} {Z : RankSelection V}
    (hC : C ∈ orderComplex Z.carrier) : (C.image Finset.card).card = C.card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB e
  rcases (mem_orderComplex.mp hC).2 A hA B hB with sub | sub
  · exact Finset.eq_of_subset_of_card_le sub e.ge
  · exact (Finset.eq_of_subset_of_card_le sub e.le).symm

theorem dim_le (Z : RankSelection V) :
    F1.dim (orderComplex Z.carrier) ≤ (Z.rs.length : ℤ) - 1 := by
  have h : (orderComplex Z.carrier).sup Finset.card ≤ Z.rs.length := by
    apply Finset.sup_le
    intro C hC
    have sub : C.image Finset.card ⊆ Z.rs.toFinset := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
      exact List.mem_toFinset.mpr (mem_carrier.mp ((mem_orderComplex.mp hC).1 ha)).2.2.1
    rw [← card_image_eq hC]
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  unfold F1.dim
  omega

theorem lower (Z : RankSelection V) (ord : LinearOrder (Finset V)) :
    @F11.LowerVanishing _ ord (orderComplex Z.carrier) := by
  classical
  intro i hi
  by_cases hn : Z.P.Nonempty
  · obtain ⟨d⟩ := booleanSelectionParts Z.rs Z.Ω Z.X Z.P Z.sub Z.extra hn Z.sorted Z.bounds
    have eqd : (inferInstance : DecidableEq (Finset V)) = ord.toDecidableEq := Subsingleton.elim _ _
    have d' : @Parts (Finset V) ord.toDecidableEq (fun C => C ∈ orderComplex Z.carrier) Z.rs.length :=
      eqd ▸ d
    have hd := Z.dim_le
    exact @Parts.vanish _ _ _ ord _ (orderComplex_isComplex _) d' i (by omega)
  · have hC (C) (hc : C ∈ orderComplex Z.carrier) : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨j,_,hj⟩ := (mem_carrier.mp ((mem_orderComplex.mp hc).1 ha)).2.2.2
      exact hn ⟨j,hj⟩
    have d : @Parts (Finset V) ord.toDecidableEq (fun C => C ∈ orderComplex Z.carrier) 0 :=
      @Parts.fixed _ ord.toDecidableEq _ _ (fun C h => by simp [hC C h])
    have hd : (orderComplex Z.carrier).sup Finset.card ≤ 0 := Finset.sup_le fun C h => by simp [hC C h]
    unfold F1.dim at hi
    exact @Parts.vanish _ _ _ ord _ (orderComplex_isComplex _) d i (by omega)

theorem cm (Z : RankSelection V) (ord : LinearOrder (Finset V)) :
    @F1.IsCM _ ord (orderComplex Z.carrier) := by
  apply cm_of_open_ranges
  intro lo hi hb
  obtain ⟨W, he⟩ := Z.range_chart hb
  rw [he]
  exact W.lower ord

private theorem insert_rank {Z : RankSelection V} {C : Finset (Finset V)} {r : ℕ}
    (hp : Z.P.Nonempty) (hc : C ∈ orderComplex Z.carrier) (hr : r ∈ Z.rs) :
    ∃ Y, Y.card = r ∧ insert Y C ∈ orderComplex Z.carrier := by
  classical
  obtain ⟨sub, ch⟩ := mem_orderComplex.mp hc
  have mono {A B} (ha : A ∈ C) (hb : B ∈ C) (hle : A.card ≤ B.card) : A ⊆ B := by
    rcases ch _ ha _ hb with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h hle) ▸ Finset.Subset.rfl
  let lower := C.filter (fun A => A.card < r)
  let upper := C.filter (fun A => r ≤ A.card)
  have first : ∃ L, Z.X ⊆ L ∧ L ⊆ Z.Ω ∧ L.card < r ∧
      (∀ A ∈ lower, A ⊆ L) ∧ ∀ B ∈ upper, L ⊆ B := by
    by_cases h : lower.Nonempty
    · obtain ⟨L, hl, hm⟩ := lower.exists_max_image Finset.card h
      obtain ⟨hcL, hLr⟩ := Finset.mem_filter.mp hl
      have hc' := mem_carrier.mp (sub hcL)
      exact ⟨L, hc'.2.1, hc'.1, hLr,
        fun A ha => mono (Finset.mem_filter.mp ha).1 hcL (hm _ ha),
        fun B hb => mono hcL (Finset.mem_filter.mp hb).1 (hLr.le.trans (Finset.mem_filter.mp hb).2)⟩
    · exact ⟨Z.X, Finset.Subset.rfl, Z.sub, (Z.bounds _ hr).1, fun A ha => (h ⟨A,ha⟩).elim,
        fun B hb => (mem_carrier.mp (sub (Finset.mem_filter.mp hb).1)).2.1⟩
  obtain ⟨L, hXL, hLΩ, hLr, hlow, hbelow⟩ := first
  have last : ∃ H, L ⊆ H ∧ H ⊆ Z.Ω ∧ r ≤ H.card ∧
      (∃ i ∈ H, i ∈ Z.P) ∧ ∀ B ∈ upper, H ⊆ B := by
    by_cases h : upper.Nonempty
    · obtain ⟨H, hm, hmin⟩ := upper.exists_min_image Finset.card h
      obtain ⟨hCH, hrH⟩ := Finset.mem_filter.mp hm
      have hh := mem_carrier.mp (sub hCH)
      exact ⟨H, hbelow _ hm, hh.1, hrH, hh.2.2.2,
        fun B hb => mono hCH (Finset.mem_filter.mp hb).1 (hmin _ hb)⟩
    · obtain ⟨i, hi⟩ := hp
      exact ⟨Z.Ω, hLΩ, Finset.Subset.rfl, (Z.bounds _ hr).2,
        ⟨i, (Finset.mem_sdiff.mp (Z.extra hi)).1, hi⟩, fun B hb => (h ⟨B,hb⟩).elim⟩
  obtain ⟨H, hLH, hHΩ, hrH, ⟨i, hi, hip⟩, hhigh⟩ := last
  obtain ⟨Y, hY, hYH, hYr⟩ := Finset.exists_subsuperset_card_eq (Finset.insert_subset hi hLH)
    ((Finset.card_insert_le ..).trans hLr) hrH
  have hLY := (Finset.subset_insert i L).trans hY
  refine ⟨Y, hYr, chain_insert hc (mem_carrier.mpr ⟨hYH.trans hHΩ, hXL.trans hLY, hYr ▸ hr,
    i, hY (Finset.mem_insert_self ..), hip⟩) ?_⟩
  intro A ha
  by_cases h : A.card < r
  · exact Or.inl ((hlow A (Finset.mem_filter.mpr ⟨ha,h⟩)).trans hLY)
  · exact Or.inr (hYH.trans (hhigh A (Finset.mem_filter.mpr ⟨ha, Nat.le_of_not_gt h⟩)))

theorem pure_dim (Z : RankSelection V) (ord : LinearOrder (Finset V)) (hp : Z.P.Nonempty) :
    @F1.IsPure _ ord (orderComplex Z.carrier) ∧
      F1.dim (orderComplex Z.carrier) = (Z.rs.length : ℤ) - 1 := by
  classical
  let K := orderComplex Z.carrier
  have facet (F) (hF : F ∈ @F1.facets _ ord K) : F.card = Z.rs.length := by
    simp only [F1.facets, Finset.mem_filter] at hF
    have e : F.image Finset.card = Z.rs.toFinset := by
      ext r
      constructor
      · intro h
        obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp h
        exact List.mem_toFinset.mpr (mem_carrier.mp ((mem_orderComplex.mp hF.1).1 hY)).2.2.1
      · intro h
        obtain ⟨Y, hr, hy⟩ := insert_rank hp hF.1 (List.mem_toFinset.mp h)
        have hY : Y ∈ F := (hF.2 _ hy (Finset.subset_insert ..)) ▸ Finset.mem_insert_self ..
        exact Finset.mem_image.mpr ⟨Y, hY, hr⟩
    have nodup := Z.sorted.imp_of_mem (by intro a _ b _ hab; exact ne_of_lt hab)
    rw [← card_image_eq hF.1, e, List.toFinset_card_of_nodup nodup]
  have hK : F1.IsComplex K := orderComplex_isComplex _
  obtain ⟨F,hF,hl⟩ := K.exists_max_image Finset.card ⟨∅, hK.1⟩
  have hf : F ∈ @F1.facets _ ord K := by
    simp only [F1.facets, Finset.mem_filter]
    exact ⟨hF, fun T ht hs => Finset.eq_of_subset_of_card_le hs (hl _ ht)⟩
  have high := facet F hf
  have ed : F1.dim K = (Z.rs.length : ℤ) - 1 := by
    rw [F1.dim, le_antisymm (Finset.sup_le hl) (Finset.le_sup hF), high]
  exact ⟨fun C hc => by rw [facet _ hc]; exact ed.symm, ed⟩

end RankSelection

/-- Two cones on a common base, expressed on the ambient vertex type. -/
theorem CMdim_suspension {V : Type} [LinearOrder V] [Fintype V] {L B : Finset (Finset V)}
    {a b : V} {n : ℤ} (hL : F1.IsComplex L) (ha : {a} ∈ L) (hb : {b} ∈ L)
    (la : F1.link L {a} = B) (lb : F1.link L {b} = B)
    (excl : ∀ C ∈ L, a ∈ C → b ∉ C)
    (rest : ∀ C ∈ L, a ∉ C → b ∉ C → C ∈ B) (hB : CMdim B n) : CMdim L (n+1) := by
  have star (v : V) (C : Finset V) :
      C ∈ closedStar L v ↔ C ∈ L ∧ (v ∈ C ∨ C ∈ F1.link L {v}) := by
    simp only [closedStar, F1.link, Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_singleton]
    constructor
    · rintro ⟨hc,hi⟩
      by_cases e : v ∈ C
      · exact ⟨hc,Or.inl e⟩
      · exact ⟨hc,Or.inr ⟨hc,e,hi⟩⟩
    · rintro ⟨hc,e | ⟨_,_,hi⟩⟩
      · exact ⟨hc,by simpa [Finset.insert_eq_of_mem e] using hc⟩
      · exact ⟨hc,hi⟩
  have unionEq : closedStar L a ∪ closedStar L b = L := by
    ext C
    simp only [Finset.mem_union, star, la, lb]
    constructor
    · rintro (⟨hc,_⟩ | ⟨hc,_⟩) <;> exact hc
    · intro hc
      by_cases e : a ∈ C
      · exact Or.inl ⟨hc, Or.inl e⟩
      · by_cases f : b ∈ C
        · exact Or.inr ⟨hc,Or.inl f⟩
        · exact Or.inr ⟨hc,Or.inr (rest C hc e f)⟩
  have meetEq : closedStar L a ∩ closedStar L b = B := by
    ext C
    simp only [Finset.mem_inter, star, la, lb]
    constructor
    · rintro ⟨⟨hc,ha | h⟩, ⟨_,hb | h'⟩⟩
      · exact (excl C hc ha hb).elim
      · exact h'
      · exact h
      · exact h
    · intro hc
      have h : C ∈ F1.link L {a} := la ▸ hc
      exact ⟨⟨(Finset.mem_filter.mp h).1,Or.inr hc⟩, (Finset.mem_filter.mp h).1,Or.inr hc⟩
  rw [← unionEq]
  apply cm_glue (CMdim_closedStar hL ha (la ▸ hB)) (CMdim_closedStar hL hb (lb ▸ hB))
  rw [meetEq, show n+1-1 = n by omega]
  exact hB

/-- Adding back a vertex whose link has codimension one. -/
theorem CMdim_attach_vertex {V : Type} [LinearOrder V] [Fintype V]
    {A : Finset (Finset V)} (hA : F1.IsComplex A) (v : V) (hv : {v} ∈ A) (d : ℤ)
    (old : CMdim (A.filter (fun C => v ∉ C)) d)
    (lk : CMdim (F1.link A {v}) (d-1)) : CMdim A d := by
  classical
  let B := A.filter (fun C => v ∉ C)
  have star : CMdim (closedStar A v) d := by
    simpa using CMdim_closedStar hA hv lk
  have cover : closedStar A v ∪ B = A := by
    ext C
    simp only [closedStar, B,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    · intro hc
      by_cases h : v ∈ C
      · exact Or.inl ⟨hc, by simpa [Finset.insert_eq_of_mem h] using hc⟩
      · exact Or.inr ⟨hc,h⟩
  have meet : closedStar A v ∩ B = F1.link A {v} := by
    ext C
    simp only [closedStar,B,F1.link,Finset.mem_inter,Finset.mem_filter,Finset.disjoint_singleton_right,
      Finset.union_singleton]
    tauto
  rw [← cover]
  exact cm_glue star old (by rw [meet]; exact lk)

/-- A finite family whose intersections have codimension one per new index. -/
theorem CMdim_cover {V ι : Type} [LinearOrder V] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (F : Finset ι → Finset (Finset V)) (d : ℤ)
    (meet : ∀ I J, F (I ∪ J) = F I ∩ F J)
    (ranks : ∀ I ⊆ S, I.Nonempty → CMdim (F I) (d + 1 - I.card)) :
    CMdim (S.biUnion (fun i => F {i})) d := by
  classical
  induction S using Finset.induction_on generalizing F d with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert i S hn ih =>
    have one := ranks {i} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)) (Finset.singleton_nonempty _)
    have ci : CMdim (F {i}) d := by simpa using one
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa using ci
    · have old := ih hs F d meet (fun I hI => ranks I (hI.trans (Finset.subset_insert ..)))
      let G (I : Finset ι) := F (insert i I)
      have meet' (I J : Finset ι) : G (I ∪ J) = G I ∩ G J := by
        simpa [G, Finset.insert_union, Finset.union_insert] using meet (insert i I) (insert i J)
      have cr (I : Finset ι) (hI : I ⊆ S) (_ : I.Nonempty) : CMdim (G I) (d-1+1-I.card) := by
        have e : i ∉ I := fun h => hn (hI h)
        have h := ranks (insert i I) (Finset.insert_subset_insert i hI) (Finset.insert_nonempty ..)
        rw [Finset.card_insert_of_notMem e, Nat.cast_add, Nat.cast_one] at h
        exact (show d+1-((I.card : ℤ)+1) = d-1+1-I.card by omega) ▸ h
      have hi := ih hs G (d-1) meet' cr
      have eq' : F {i} ∩ S.biUnion (fun j => F {j}) = S.biUnion (fun j => G {j}) := by
        ext C
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        have eqj j : G {j} = F {i} ∩ F {j} := by simpa [G] using meet {i} {j}
        simp_rw [eqj, Finset.mem_inter]
        constructor
        · rintro ⟨h,j,hj,h'⟩; exact ⟨j,hj,h,h'⟩
        · rintro ⟨j,hj,h,h'⟩; exact ⟨h,j,hj,h'⟩
      rw [Finset.biUnion_insert]
      exact cm_glue ci old (by rw [eq']; exact hi)

/-- Adjoining a least element to an order complex gives a cone and raises the
dimension by one, including when the original poset is empty. -/
theorem CMdim_adjoin_min {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V]
    (ord : LinearOrder V) {A : Finset V} (v : V) (hlo : ∀ x ∈ A, v < x) {n : ℤ}
    (hA : @CMdim V ord (orderComplex A) n) : @CMdim V ord (orderComplex (insert v A)) (n+1) := by
  classical
  let K' := orderComplex (insert v A)
  have hK : F1.IsComplex K' := orderComplex_isComplex _
  have hv : {v} ∈ K' := mem_orderComplex.mpr ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..),by simp⟩
  have add (C) (hC : C ∈ K') : insert v C ∈ K' := by
    apply chain_insert hC (Finset.mem_insert_self ..)
    intro x hx
    rcases Finset.mem_insert.mp ((mem_orderComplex.mp hC).1 hx) with rfl | h
    · exact Or.inl le_rfl
    · exact Or.inr (hlo _ h).le
  have deq : (inferInstance : DecidableEq V) = ord.toDecidableEq := Subsingleton.elim _ _
  have linkEq : @F1.link V ord K' {v} = orderComplex A := by
    ext C
    simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_singleton]
    rw [← deq]
    constructor
    · rintro ⟨hc,hn,_⟩
      obtain ⟨hs,hch⟩ := mem_orderComplex.mp hc
      exact mem_orderComplex.mpr ⟨fun x hx => (Finset.mem_insert.mp (hs hx)).resolve_left (fun e => hn (e ▸ hx)), hch⟩
    · intro hc
      obtain ⟨hs,hch⟩ := mem_orderComplex.mp hc
      have hi : C ∈ K' := mem_orderComplex.mpr ⟨hs.trans (Finset.subset_insert ..),hch⟩
      exact ⟨hi,fun hx => (lt_irrefl v) (hlo v (hs hx)), add C hi⟩
  have cm := @CMdim_closedStar V ord _ K' v hK hv n (by rw [linkEq]; exact hA)
  have eq' : @closedStar V ord.toDecidableEq K' v = K' := by
    rw [← deq]
    ext C
    simp only [closedStar, Finset.mem_filter, and_iff_left_iff_imp]
    exact add C
  rwa [eq'] at cm

private def Sized {V : Type} (K' : Finset (Finset V)) (d : ℤ) :=
  ∀ C ∈ K', ∃ F ∈ K', C ⊆ F ∧ (F.card : ℤ) - 1 = d

theorem sized_of_CMdim {V : Type} [LinearOrder V] {A : Finset (Finset V)} {d} (h : CMdim A d) :
    Sized A d := by
  classical
  intro C hc
  let K' := A.filter (C ⊆ ·)
  obtain ⟨F,hF,hm⟩ := K'.exists_max_image Finset.card ⟨C,Finset.mem_filter.mpr ⟨hc,Finset.Subset.rfl⟩⟩
  obtain ⟨hFA,hCF⟩ := Finset.mem_filter.mp hF
  have hf : F ∈ F1.facets A := by
    simp only [F1.facets,Finset.mem_filter]
    exact ⟨hFA,fun T ht hs => Finset.eq_of_subset_of_card_le hs (hm T (Finset.mem_filter.mpr ⟨ht,hCF.trans hs⟩))⟩
  exact ⟨F,hFA,hCF,(h.1 _ hf).trans h.2.2⟩

theorem CMdim_of_sized {V : Type} [LinearOrder V] {A : Finset (Finset V)} {d : ℤ}
    (hA : F1.IsCM A) (h : Sized A d) : CMdim A d := by
  obtain ⟨F,hF,hm⟩ := A.exists_max_image Finset.card ⟨∅,hA.1.1⟩
  obtain ⟨T,hT,hFT,e⟩ := h F hF
  have ec := Finset.eq_of_subset_of_card_le hFT (hm T hT)
  have ed : F1.dim A = d := by
    rw [F1.dim,le_antisymm (Finset.sup_le hm) (Finset.le_sup hF),ec,e]
  refine ⟨fun C hc => ?_,hA,ed⟩
  simp only [F1.facets, Finset.mem_filter] at hc
  obtain ⟨F,hF,hs,hc'⟩ := h C hc.1
  rw [hc.2 _ hF hs,ed,hc']

theorem CMdim_of_maps {V U : Type} [LinearOrder V] [LinearOrder U]
    {A : Finset (Finset V)} {B : Finset (Finset U)} {n : ℤ} (hA : F1.IsComplex A)
    (f : V → U) (g : U → V) (hf : ∀ C ∈ A, C.image f ∈ B) (hg : ∀ D ∈ B, D.image g ∈ A)
    (hgf : ∀ C ∈ A, ∀ x ∈ C, g (f x) = x) (hfg : ∀ D ∈ B, ∀ y ∈ D, f (g y) = y)
    (hb : CMdim B n) : CMdim A n := by
  classical
  have iso := simpIso_of_maps hA hb.2.1.1 f g hf hg hgf hfg
  apply CMdim_of_sized ((F11.simpIso_isCM A B iso).mpr hb.2.1)
  intro C hc
  obtain ⟨D,hd,hs,hr⟩ := sized_of_CMdim hb _ (hf C hc)
  have inj : Set.InjOn g (D : Set U) := by
    intro a ha b hb' eq
    simpa only [hfg D hd a ha,hfg D hd b hb'] using congrArg f eq
  refine ⟨D.image g,hg _ hd,fun x hx => ?_,by rwa [Finset.card_image_of_injOn inj]⟩
  exact Finset.mem_image.mpr ⟨f x,hs (Finset.mem_image_of_mem _ hx),hgf C hc x hx⟩

/-- A join on disjoint vertex sets in the original ambient type. -/
theorem CMdim_split {V : Type} [LinearOrder V] [Fintype V] {K' L U : Finset (Finset V)} {n m : ℤ}
    (hK : F1.IsComplex K') (P : V → Prop)
    (faces : ∀ C, C ∈ K' ↔ ∃ A ∈ L, ∃ B ∈ U, A ∪ B = C)
    (lo : ∀ A ∈ L, ∀ x ∈ A, P x) (hi : ∀ B ∈ U, ∀ x ∈ B, ¬ P x)
    (hL : CMdim L n) (hU : CMdim U m) : CMdim K' (n+m+1) := by
  classical
  letI : DecidableEq (Lex (Sum V V)) := (inferInstance : LinearOrder (Lex (Sum V V))).toDecidableEq
  let J := F2.join L U
  let f (x : V) := if P x then tagL x else tagR x
  have join (C : Finset (Lex (Sum V V))) :
      C ∈ J ↔ ∃ A ∈ L, ∃ B ∈ U, F2.joinFace A B = C := by
    constructor
    · intro h
      obtain ⟨⟨A,B⟩,h,e⟩ := Finset.mem_image.mp h
      exact ⟨A,(Finset.mem_product.mp h).1,B,(Finset.mem_product.mp h).2,e⟩
    · rintro ⟨A,ha,B,hb,rfl⟩
      exact Finset.mem_image.mpr ⟨(A,B),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have image (A B) (ha : A ∈ L) (hb : B ∈ U) : (A ∪ B).image f = F2.joinFace A B := by
    ext z; rw [mem_joinFace,Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl ⟨x,h,by simp [f,lo _ ha x h]⟩
      · exact Or.inr ⟨x,h,by simp [f,hi _ hb x h]⟩
    · rintro (⟨x,h,rfl⟩ | ⟨x,h,rfl⟩)
      · exact ⟨x,Finset.mem_union_left _ h,by simp [f,lo _ ha x h]⟩
      · exact ⟨x,Finset.mem_union_right _ h,by simp [f,hi _ hb x h]⟩
  have invf (x : V) : untag (f x) = x := by by_cases h : P x <;> simp [f,h,tagL,tagR,untag]
  have inv (A B : Finset V) (ha : A ∈ L) (hb : B ∈ U) : (F2.joinFace A B).image untag = A ∪ B := by
    rw [← image A B ha hb,Finset.image_image]
    simpa [Function.comp_def,invf]
  have cs := F2.join_isCM L U hL.2.1 hU.2.1
  have iso : F11.SimpIso K' J := by
    apply simpIso_of_maps hK cs.1 f untag
    · intro C h; obtain ⟨A,ha,B,hb,rfl⟩ := (faces C).mp h
      rw [image A B ha hb]; exact (join _).mpr ⟨_,ha,_,hb,rfl⟩
    · intro C h; obtain ⟨A,ha,B,hb,rfl⟩ := (join C).mp h
      rw [inv A B ha hb]; exact (faces _).mpr ⟨_,ha,_,hb,rfl⟩
    · exact fun _ _ x _ => invf x
    · intro C h z hz; obtain ⟨A,ha,B,hb,rfl⟩ := (join C).mp h
      rw [← image A B ha hb] at hz
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      rw [invf]
  apply CMdim_of_sized ((F11.simpIso_isCM _ _ iso).mpr cs)
  intro C hc
  obtain ⟨A,ha,B,hb,rfl⟩ := (faces C).mp hc
  obtain ⟨F,hF,hs,e⟩ := sized_of_CMdim hL _ ha
  obtain ⟨G,hG,ht,g⟩ := sized_of_CMdim hU _ hb
  have dis : Disjoint F G := Finset.disjoint_left.mpr (fun x hx hy => hi G hG x hy (lo F hF x hx))
  refine ⟨F ∪ G,(faces _).mpr ⟨F,hF,G,hG,rfl⟩,Finset.union_subset_union hs ht,?_⟩
  rw [Finset.card_union_of_disjoint dis,Nat.cast_add]; omega

theorem cm_glue_ge {V : Type} [LinearOrder V] {A B : Finset (Finset V)} {n k : ℤ} (ha : CMdim A n) (hb : CMdim B n) (hc : CMdim (A ∩ B) k) (hk : n-1 ≤ k) :
    CMdim (A ∪ B) n := by
  obtain ⟨pa, ca, da⟩ := ha
  obtain ⟨pb, cb, db⟩ := hb
  obtain ⟨pc, cc, dc⟩ := hc
  refine ⟨pure_union pa pb (da.trans db.symm), ⟨complex_union ca.1 cb.1, ?_⟩, by
    rw [dim_union, da, db, max_self]⟩
  intro C hC i hi
  rw [link_union ca.1 cb.1] at hi ⊢
  by_cases aC : C ∈ A
  · by_cases bC : C ∈ B
    · have iC := Finset.mem_inter.mpr ⟨aC,bC⟩
      have La := dim_link_of_pure ca.1 pa aC
      have Lb := dim_link_of_pure cb.1 pb bC
      have Li := dim_link_of_pure cc.1 pc iC
      rw [dim_union, La, Lb, da, db, max_self] at hi
      apply homology_union_zero (link_complex ca.1 aC) (link_complex cb.1 bC)
      · exact ca.2 C aC i (by omega)
      · exact cb.2 C bC i (by omega)
      · rw [← link_inter]
        exact cc.2 C iC (i-1) (by omega)
    · rw [link_empty_of_nonface cb.1 bC, Finset.union_empty] at hi ⊢
      exact ca.2 _ aC i hi
  · have bC := (Finset.mem_union.mp hC).resolve_left aC
    rw [link_empty_of_nonface ca.1 aC, Finset.empty_union] at hi ⊢
    exact cb.2 _ bC i hi

open L40ADM

private theorem wo_refl : ∀ x : WO, x.le x = true := by decide
private theorem wo_trans : ∀ x y z : WO, x.le y → y.le z → x.le z := by decide
private theorem wo_antisymm : ∀ x y : WO, x.le y → y.le x → x = y := by decide
private theorem we_refl : ∀ x : WE, x.le x = true := by decide
private theorem we_trans : ∀ x y z : WE, x.le y → y.le z → x.le z := by decide
private theorem we_antisymm : ∀ x y : WE, x.le y → y.le x → x = y := by decide

variable {a b c pA pB : ℕ} {κ : Bool}

theorem pLe_mk {p p' : Fin a → WO} {n n' : Fin b → WO} {e e' : Fin c → WE} :
    pLe (.mk p n e) (.mk p' n' e') = true ↔
      (∀ i, (p i).le (p' i) = true) ∧ (∀ i, (n i).le (n' i) = true) ∧
      (∀ i, (e i).le (e' i) = true) := by simp [pLe, and_assoc]

/-- Explicit order argument for order complexes. -/
def coordinateOrder (a b c : ℕ) : PartialOrder (El a b c) where
  le x y := pLe x y = true
  lt x y := pLe x y = true ∧ ¬ pLe y x = true
  le_refl := by
    rintro ⟨p,n,e⟩
    exact pLe_mk.mpr ⟨fun _ => wo_refl _, fun _ => wo_refl _, fun _ => we_refl _⟩
  le_trans := by
    rintro ⟨p,n,e⟩ ⟨q,m,f⟩ ⟨r,k,g⟩ h j
    obtain ⟨hp,hn,he⟩ := pLe_mk.mp h
    obtain ⟨jp,jn,je⟩ := pLe_mk.mp j
    exact pLe_mk.mpr ⟨fun i => wo_trans _ _ _ (hp i) (jp i),
      fun i => wo_trans _ _ _ (hn i) (jn i), fun i => we_trans _ _ _ (he i) (je i)⟩
  le_antisymm := by
    rintro ⟨p,n,e⟩ ⟨q,m,f⟩ h j
    obtain ⟨hp,hn,he⟩ := pLe_mk.mp h
    obtain ⟨jp,jn,je⟩ := pLe_mk.mp j
    have ep : p = q := funext fun i => wo_antisymm _ _ (hp i) (jp i)
    have en : n = m := funext fun i => wo_antisymm _ _ (hn i) (jn i)
    have ee : e = f := funext fun i => we_antisymm _ _ (he i) (je i)
    cases ep; cases en; cases ee; rfl

theorem deltaP_orderComplex (a b c pA pB : ℕ) (κ : Bool) :
    DeltaP a b c pA pB κ = @orderComplex _ (coordinateOrder a b c) (famP a b c pA pB κ) := by
  classical
  ext C
  simp only [DeltaP, Finset.mem_filter, Finset.mem_powerset, mem_orderComplex]
  rfl

theorem deltaP_complex (a b c pA pB : ℕ) (κ : Bool) : F1.IsComplex (DeltaP a b c pA pB κ) := by
  rw [deltaP_orderComplex]
  exact @orderComplex_isComplex _ (coordinateOrder a b c) _

def HasKind (pA pB : ℕ) (κ : Bool) (x : El a b c) : Fin 4 → Prop :=
  ![κ = true ∧ isCap x = true, isF pA x = true, isD x = true, isT pB x = true]

theorem mem_famP_iff {x : El a b c} :
    x ∈ famP a b c pA pB κ ↔ ∃ k, HasKind pA pB κ x k := by
  simp [famP, HasKind, Fin.exists_fin_succ, or_assoc, or_left_comm, or_comm]

private theorem full_parity {n p : ℕ} {f : Fin n → WO} {v : WO}
    (ha : (n + p) % 2 = 1) (h : (Finset.univ.filter (fun i => f i ≠ v)).card % 2 = p) :
    ∃ i, f i = v := by
  by_contra! hn
  simp [Finset.filter_true_of_mem (fun i _ => hn i)] at h
  omega

private theorem not_F_cap {x y : El a b c} (hf : isF pA x = true) (hc : isCap y = true) :
    ¬ pLe x y = true := by
  rcases x with ⟨p,n,e⟩; rcases y with ⟨q,m,f⟩
  simp only [isF, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_false_iff_not] at hf
  simp only [isCap, Bool.and_eq_true, decide_eq_true_eq] at hc
  intro h
  obtain ⟨hp, _, he⟩ := pLe_mk.mp h
  have zero : ∀ i, p i = .z := by
    intro i
    have := hp i
    rw [hc.1.1.1 i] at this
    have low : ∀ u : WO, u.le .z = true → u = .z := by decide
    exact low _ this
  have bot : ∀ i, e i = .bot := by
    intro i
    rcases hf.1.2 i with h | ⟨s,hs⟩
    · exact h
    · have hl := he i
      rcases hc.1.2 i with hb | ⟨x,y,hb⟩ <;> simp [hs, hb, WE.le] at hl
  simpa [isF, zero, bot] using (show isF pA (.mk p n e) = true by
    simpa only [isF, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_imp, decide_eq_false_iff_not] using hf)

private theorem not_D_cap {x y : El a b c} (hd : isD x = true) (hc : isCap y = true) :
    ¬ pLe x y = true := by
  rcases x with ⟨p,n,e⟩; rcases y with ⟨q,m,f⟩
  simp only [isD, isCap, Bool.and_eq_true, decide_eq_true_eq] at hd hc
  intro h
  obtain ⟨i,hi⟩ := hc.2
  obtain ⟨s,t,ht⟩ := (hc.1.2 i).resolve_left hi
  have hl := (pLe_mk.mp h).2.2 i
  obtain ⟨u, hu | hu⟩ := hd.2 i <;> simp [hu, ht, WE.le] at hl

private theorem not_D_F {x y : El a b c} (ha : (a + pA) % 2 = 1)
    (hd : isD x = true) (hf : isF pA y = true) : ¬ pLe x y = true := by
  rcases x with ⟨p,n,e⟩; rcases y with ⟨q,m,f⟩
  simp only [isD, isF, Bool.and_eq_true, decide_eq_true_eq] at hd hf
  obtain ⟨i,hi⟩ := full_parity ha hf.1.1.1.2
  obtain ⟨t,ht⟩ := hd.1.1 i
  intro h
  have hl := (pLe_mk.mp h).1 i
  simp [ht,hi,WO.le] at hl

private theorem not_T_earlier {x y : El a b c} (hb : (b + pB) % 2 = 1)
    (ht : isT pB x = true) (hy : isCap y = true ∨ isF pA y = true ∨ isD y = true) :
    ¬ pLe x y = true := by
  rcases x with ⟨p,n,e⟩; rcases y with ⟨q,m,f⟩
  simp only [isT, isCap, isF, isD, Bool.and_eq_true, decide_eq_true_eq] at ht hy
  obtain ⟨i,hi⟩ := full_parity hb ht.1.1.2
  intro h
  have hl := (pLe_mk.mp h).2.1 i
  rcases hy with hc | hf | hd
  · simp [hi, hc.1.1.2 i, WO.le] at hl
  · simp [hi, hf.1.1.2 i, WO.le] at hl
  · obtain ⟨s,hs⟩ := hd.1.2 i
    simp [hi,hs,WO.le] at hl

/-- This also gives disjointness by applying it in both directions at one vertex. -/
theorem kinds_mono {x y : El a b c} (h : Admissible a b pA pB κ)
    {i j : Fin 4} (hx : HasKind pA pB κ x i) (hy : HasKind pA pB κ y j)
    (hl : pLe x y = true) : i ≤ j := by
  obtain ⟨_,_,ha,hb,_⟩ := h
  fin_cases i <;> fin_cases j <;> first | decide | skip
  all_goals simp [HasKind] at hx hy
  · exact False.elim (not_F_cap hx hy.2 hl)
  · exact False.elim (not_D_cap hx hy.2 hl)
  · exact False.elim (not_D_F ha hx hy hl)
  · exact False.elim (not_T_earlier (pA := pA) hb hx (Or.inl hy.2) hl)
  · exact False.elim (not_T_earlier hb hx (Or.inr (Or.inl hy)) hl)
  · exact False.elim (not_T_earlier (pA := pA) hb hx (Or.inr (Or.inr hy)) hl)

theorem unique_kind (h : Admissible a b pA pB κ) {x : El a b c} (hx : x ∈ famP a b c pA pB κ) :
    ∃! k, HasKind pA pB κ x k := by
  obtain ⟨k,hk⟩ := mem_famP_iff.mp hx
  have hr : pLe x x = true := (coordinateOrder a b c).le_refl x
  exact ⟨k,hk,fun j hj => le_antisymm (kinds_mono h hj hk hr) (kinds_mono h hk hj hr)⟩

noncomputable def enumOrder (V : Type) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

def supportSelection {c : ℕ} (W : Finset (Fin c)) (r : ℕ) (hr : r ≤ W.card) : RankSelection (Fin c) where
  Ω := W
  X := ∅
  P := W
  rs := List.range' 1 r
  sub := Finset.empty_subset _
  extra := by simp
  sorted := by apply List.pairwise_lt_range' <;> decide
  bounds := by
    intro i hi
    obtain ⟨k,hk,e⟩ := List.mem_range'.mp hi
    simp at e
    simp; omega

theorem mem_supportSelection {c : ℕ} {W : Finset (Fin c)} {r : ℕ} (hr : r ≤ W.card)
    {A : Finset (Fin c)} : A ∈ (supportSelection W r hr).carrier ↔ A.Nonempty ∧ A ⊆ W ∧ A.card ≤ r := by
  simp only [RankSelection.mem_carrier,supportSelection,Finset.empty_subset,true_and,List.mem_range']
  constructor
  · rintro ⟨hw,⟨k,hk,he⟩,i,hi,_⟩
    refine ⟨⟨i,hi⟩,hw,?_⟩; simp at he; omega
  · rintro ⟨⟨i,hi⟩,hw,hc⟩
    have hp := Finset.card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    exact ⟨hw,⟨A.card-1,by omega,by simp; omega⟩,i,hi,hw hi⟩

theorem CMdim_supportSelection {c : ℕ} (W : Finset (Fin c)) (r : ℕ) (hr : r ≤ W.card) (hn : W.Nonempty) :
    @CMdim _ (enumOrder _) (orderComplex (supportSelection W r hr).carrier) ((r : ℤ)-1) := by
  let Z := supportSelection W r hr
  obtain ⟨hp,hd⟩ := Z.pure_dim (enumOrder _) hn
  exact ⟨hp,Z.cm _,by simpa [Z,supportSelection] using hd⟩

/-- Transfer the CM dimension of an order complex through a parametrization of its vertices. -/
theorem CMdim_order_chart {V U : Type} [PartialOrder V] [PartialOrder U] [Nonempty U]
    (ordV : LinearOrder V) (ordU : LinearOrder U) (A : Finset V) (B : Finset U) (g : U → V)
    (vertices : ∀ x, x ∈ A ↔ ∃ u ∈ B, x = g u)
    (order : ∀ u ∈ B, ∀ v ∈ B, g u ≤ g v ↔ u ≤ v) {d : ℤ}
    (hB : @CMdim U ordU (orderComplex B) d) : @CMdim V ordV (orderComplex A) d := by
  classical
  let f (x : V) := if hx : x ∈ A then ((vertices x).mp hx).choose else Classical.ofNonempty
  have inv {x} (hx : x ∈ A) : f x ∈ B ∧ x = g (f x) := by
    simpa [f, hx] using ((vertices x).mp hx).choose_spec
  have img {u} (hu : u ∈ B) : g u ∈ A := (vertices _).mpr ⟨u,hu,rfl⟩
  have inv' {u} (hu : u ∈ B) : f (g u) = u := by
    obtain ⟨ht,he⟩ := inv (img hu)
    exact le_antisymm ((order _ ht _ hu).mp he.symm.le) ((order _ hu _ ht).mp he.le)
  apply @CMdim_of_maps V U ordV ordU _ _ d (orderComplex_isComplex A) f g _ _ _ _ hB
  · intro C hc
    obtain ⟨hs,hp⟩ := mem_orderComplex.mp hc
    apply mem_orderComplex.mpr
    refine ⟨Finset.image_subset_iff.mpr (fun x hx => (inv (hs hx)).1),?_⟩
    rintro _ hh _ hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨tx,ex⟩ := inv (hs hx)
    obtain ⟨ty,ey⟩ := inv (hs hy)
    exact (hp x hx y hy).imp (fun h => (order _ tx _ ty).mp (ex ▸ ey ▸ h))
      (fun h => (order _ ty _ tx).mp (ex ▸ ey ▸ h))
  · intro C hc
    obtain ⟨hs,hp⟩ := mem_orderComplex.mp hc
    apply mem_orderComplex.mpr
    refine ⟨Finset.image_subset_iff.mpr (fun x hx => img (hs hx)),?_⟩
    rintro _ hh _ hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact (hp x hx y hy).imp (order _ (hs hx) _ (hs hy)).mpr (order _ (hs hy) _ (hs hx)).mpr
  · exact fun _ h _ hx => (inv ((mem_orderComplex.mp h).1 hx)).2.symm
  · exact fun _ h _ hx => inv' ((mem_orderComplex.mp h).1 hx)

/-- Proper part of a Boolean interval in a larger finite poset. -/
theorem CMdim_boolean_interval {V : Type} [PartialOrder V] (ord : LinearOrder V)
    {c : ℕ} (W : Finset (Fin c)) (hn : W.Nonempty) (A : Finset V) (g : Finset (Fin c) → V)
    (valid : ∀ S ⊆ W, S.Nonempty → g S ∈ A)
    (order : ∀ S ⊆ W, ∀ T ⊆ W, g S ≤ g T ↔ S ⊆ T)
    (onto : ∀ x ∈ A, g ∅ ≤ x → x ≤ g W → ∃ S ⊆ W, x = g S) :
    @CMdim V ord (orderComplex (openRange A (some (g ∅)) (some (g W)))) ((W.card : ℤ) - 2) := by
  classical
  let Z := supportSelection W (W.card-1) (Nat.sub_le ..)
  have bz {S} : S ∈ Z.carrier ↔ S.Nonempty ∧ S ⊆ W ∧ S.card ≤ W.card-1 := mem_supportSelection _
  have emp := Finset.empty_subset W
  have self := Finset.Subset.rfl (s := W)
  have hw := Finset.card_pos.mpr hn
  apply CMdim_order_chart ord (enumOrder _) _ Z.carrier g
  · intro x
    simp only [mem_openRange, Option.mem_some_iff, forall_eq, forall_eq']
    constructor
    · rintro ⟨hx,hl,hu⟩
      obtain ⟨S,hS,rfl⟩ := onto x hx hl.le hu.le
      have ns : ¬ S ⊆ ∅ := fun h => hl.not_ge ((order S hS ∅ emp).mpr h)
      have nw : S ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hS,fun e => by subst S; exact lt_irrefl _ hu⟩
      have hc := Finset.card_lt_card nw
      refine ⟨S,bz.mpr ⟨?_,hS,by omega⟩,rfl⟩
      rcases S.eq_empty_or_nonempty with e | h
      · subst S; exact (ns (Finset.empty_subset _)).elim
      · exact h
    · rintro ⟨S,hz,rfl⟩
      obtain ⟨non,hS,hc⟩ := bz.mp hz
      refine ⟨valid S hS non,lt_of_le_not_ge ((order ∅ emp S hS).mpr (Finset.empty_subset _)) ?_,
        lt_of_le_not_ge ((order S hS W self).mpr hS) ?_⟩
      · intro h
        obtain ⟨i,hi⟩ := non
        exact Finset.notMem_empty i ((order S hS ∅ emp).mp h hi)
      · intro h
        have := Finset.card_le_card ((order W self S hS).mp h)
        omega
  · exact fun S hs T ht => order S (bz.mp hs).2.1 T (bz.mp ht).2.1
  · have h := CMdim_supportSelection W (W.card-1) (Nat.sub_le ..) hn
    convert h using 1 <;> omega

private def dSupport (lo hi : Fin c → WE) : Finset (Fin c) := Finset.univ.filter (fun i => lo i ≠ hi i)
private def dPick (po : Fin a → WO) (no : Fin b → WO) (lo hi : Fin c → WE)
    (S : Finset (Fin c)) : El a b c := .mk po no (fun i => if i ∈ S then hi i else lo i)

private theorem dVal_interval : ∀ u v w : WE,
    (∃ s, u = .h s ∨ u = .o s) → (∃ t, w = .h t ∨ w = .o t) →
      u.le v → v.le w → v = u ∨ v = w := by
  rintro u v w ⟨s,rfl | rfl⟩ ⟨t,rfl | rfl⟩ <;>
    cases v <;> simp [WE.le] <;> aesop

private theorem dPick_order {p : Fin a → WO} {n : Fin b → WO} {l h : Fin c → WE}
    (lh : ∀ i, (l i).le (h i) = true)
    {S T : Finset (Fin c)} (hS : S ⊆ dSupport l h) (_hT : T ⊆ dSupport l h) :
    pLe (dPick p n l h S) (dPick p n l h T) = true ↔ S ⊆ T := by
  constructor
  · intro H i hi
    have he := (pLe_mk.mp H).2.2 i
    by_contra hj
    simp only [hi,hj,ite_true,ite_false] at he
    exact (Finset.mem_filter.mp (hS hi)).2 (we_antisymm _ _ (lh i) he)
  · intro sub
    apply pLe_mk.mpr
    refine ⟨fun _ => wo_refl _,fun _ => wo_refl _,fun i => ?_⟩
    by_cases hs : i ∈ S
    · simp only [hs,sub hs,ite_true]; exact we_refl _
    · by_cases ht : i ∈ T
      · simpa only [hs, ht, ite_true, ite_false] using lh i
      · simp only [hs,ht,ite_false]; exact we_refl _

private theorem dPick_top (p : Fin a → WO) (n : Fin b → WO) (l h : Fin c → WE) :
    dPick p n l h (dSupport l h) = .mk p n h := by
  unfold dPick
  congr 1
  funext i
  by_cases eq : l i = h i <;> simp [dSupport,eq]

private theorem dPick_bot (p : Fin a → WO) (n : Fin b → WO) (l h : Fin c → WE) :
    dPick p n l h ∅ = .mk p n l := by simp [dPick]

private theorem d_same_signs {p q : Fin a → WO}
    (hp : ∀ i, ∃ s, p i = .s s) (hq : ∀ i, ∃ t, q i = .s t)
    (hl : ∀ i, (p i).le (q i) = true) : p = q := by
  funext i
  obtain ⟨s,hs⟩ := hp i
  obtain ⟨t,ht⟩ := hq i
  have h := hl i
  simpa [hs,ht,WO.le] using h

noncomputable abbrev coordRange (A : Finset (El a b c)) (x y : Option (El a b c)) :=
  @openRange _ (coordinateOrder a b c) A x y

noncomputable abbrev coordComplex (A : Finset (El a b c)) := @orderComplex _ (coordinateOrder a b c) A

def peCoord (x : El a b c) : Fin c → WE := match x with | .mk _ _ e => e

/-- A coordinate box with two choices at each changing PE coordinate. -/
private theorem peBoolean_interval (p : Fin a → WO) (n : Fin b → WO) (l h : Fin c → WE)
    (A : Finset (El a b c)) (lh : ∀ i, (l i).le (h i) = true)
    (binary : ∀ i (v : WE), (l i).le v → v.le (h i) → v = l i ∨ v = h i)
    (ne : El.mk p n l ≠ .mk p n h)
    (valid : ∀ S ⊆ dSupport l h, S.Nonempty → dPick p n l h S ∈ A) :
    CMdim (coordComplex (coordRange A (some (.mk p n l)) (some (.mk p n h))))
      (((dSupport l h).card : ℤ)-2) := by
  let W := dSupport l h
  let g := dPick p n l h
  have e0 : g ∅ = .mk p n l := dPick_bot ..
  have e1 : g W = .mk p n h := dPick_top ..
  have hn : W.Nonempty := by
    rcases W.eq_empty_or_nonempty with he | non
    · exact (ne (e0.symm.trans (he ▸ e1))).elim
    · exact non
  have onto (v : El a b c) (hl : pLe (g ∅) v = true) (hu : pLe v (g W) = true) :
      ∃ S ⊆ W, v = g S := by
    rcases v with ⟨u,v,e⟩
    rw [e0] at hl; rw [e1] at hu
    obtain ⟨lp,ln,le⟩ := pLe_mk.mp hl
    obtain ⟨up,un,ue⟩ := pLe_mk.mp hu
    have ep : u = p := funext fun i => wo_antisymm _ _ (up i) (lp i)
    have en : v = n := funext fun i => wo_antisymm _ _ (un i) (ln i)
    subst u; subst v
    let S := dSupport l e
    have choice (i : Fin c) := binary i _ (le i) (ue i)
    refine ⟨S,fun i hi => ?_,?_⟩
    · have diff := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun eq => diff (eq.trans ((choice i).resolve_left (Ne.symm diff)).symm)⟩
    · change El.mk p n e = El.mk p n _
      congr 1
      funext i
      by_cases eq : l i = e i
      · simp [S,dSupport,eq]
      · simpa [S,dSupport,eq] using (choice i).resolve_left (Ne.symm eq)
  have cm := @CMdim_boolean_interval _ (coordinateOrder a b c) (inferInstance : LinearOrder (El a b c))
    c W hn A g valid
    (fun _ hS _ hT => dPick_order lh hS hT) (fun v _ => onto v)
  simpa only [e0,e1] using cm

theorem D_interval_CMdim {x y : El a b c}
    (dx : isD x = true) (dy : isD y = true) (xy : pLe x y = true) (ne : x ≠ y)
    (pA pB : ℕ) (κ : Bool) :
    CMdim (coordComplex (coordRange (famP a b c pA pB κ) (some x) (some y)))
      (((dSupport (peCoord x) (peCoord y)).card : ℤ) - 2) := by
  rcases x with ⟨p,n,l⟩; rcases y with ⟨q,m,h⟩
  simp only [isD, Bool.and_eq_true, decide_eq_true_eq] at dx dy
  have eqp := d_same_signs dx.1.1 dy.1.1 (pLe_mk.mp xy).1
  have eqn := d_same_signs dx.1.2 dy.1.2 (pLe_mk.mp xy).2.1
  subst q; subst m
  apply peBoolean_interval p n l h _ (pLe_mk.mp xy).2.2
    (fun i _ => dVal_interval _ _ _ (dx.2 i) (dy.2 i)) ne
  intro S _ _
  have hh : isD (dPick p n l h S) = true := by
    change isD (.mk p n (fun i => if i ∈ S then h i else l i)) = true
    simp only [isD, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true dx.1.1,decide_eq_true dx.1.2⟩,decide_eq_true ?_⟩
    intro i
    by_cases hi : i ∈ S
    · simpa only [hi,ite_true] using dy.2 i
    · simpa only [hi,ite_false] using dx.2 i
  simp [famP,hh]

def capPoint (a b : ℕ) (e : Fin c → WE) : El a b c :=
  .mk (fun _ => .z) (fun _ => .z) e

private theorem capPoint_form {x : El a b c} (hx : isCap x = true) :
    x = capPoint a b (peCoord x) ∧ (∀ i, peCoord x i = .bot ∨ ∃ s t, peCoord x i = .i s t) ∧
      ∃ i, peCoord x i ≠ .bot := by
  rcases x with ⟨p,n,e⟩
  simp only [isCap,Bool.and_eq_true,decide_eq_true_eq] at hx
  refine ⟨?_,hx.1.2,hx.2⟩
  change El.mk p n e = El.mk _ _ e
  rw [show p = fun _ => WO.z from funext hx.1.1.1, show n = fun _ => WO.z from funext hx.1.1.2]

private theorem we_below_bot : ∀ w : WE, w.le .bot → w = .bot := by decide

private theorem cap_binary : ∀ (w v : WE), (w = .bot ∨ ∃ s t, w = .i s t) →
    v.le w → v = .bot ∨ v = w := by
  rintro w v (rfl | ⟨s,t,rfl⟩)
  · exact fun h => Or.inl (we_below_bot _ h)
  · cases v <;> simp [WE.le]

theorem capBox {l h : Fin c → WE}
    (lo : ∀ i, l i = .bot ∨ ∃ s t, l i = .i s t)
    (hi : ∀ i, h i = .bot ∨ ∃ s t, h i = .i s t)
    (lh : ∀ i, (l i).le (h i) = true) (ne : capPoint a b l ≠ capPoint a b h) :
    CMdim (coordComplex (coordRange (famP a b c pA pB true) (some (capPoint a b l)) (some (capPoint a b h))))
      (((dSupport l h).card : ℤ)-2) := by
  refine peBoolean_interval _ _ _ _ _ lh ?_ ne ?_
  · intro i v lv vh
    rcases cap_binary _ _ (hi i) vh with rfl | rfl
    · exact Or.inl (we_below_bot _ lv).symm
    · exact Or.inr rfl
  · intro S hS non
    let f (i : Fin c) := if i ∈ S then h i else l i
    have ok (i) : f i = .bot ∨ ∃ s t, f i = .i s t := by
      dsimp [f]; split <;> first | exact hi i | exact lo i
    obtain ⟨i,hI⟩ := non
    have hb : h i ≠ .bot := by
      intro eq
      have bound := lh i
      rw [eq] at bound
      exact (Finset.mem_filter.mp (hS hI)).2 ((we_below_bot _ bound).trans eq.symm)
    have hv : isCap (capPoint a b f) = true := by
      simp only [capPoint,isCap,Bool.and_eq_true]
      exact ⟨⟨⟨by simp,by simp⟩,decide_eq_true ok⟩,
        decide_eq_true ⟨i,by simpa [f,hI] using hb⟩⟩
    exact mem_famP_iff.mpr ⟨0,show true = true ∧ isCap (capPoint a b f) = true from ⟨rfl,hv⟩⟩

theorem cap_interval_CMdim {x y : El a b c}
    (cx : isCap x = true) (cy : isCap y = true) (xy : pLe x y = true) (ne : x ≠ y) (pA pB : ℕ) :
    CMdim (coordComplex (coordRange (famP a b c pA pB true) (some x) (some y)))
      (((dSupport (peCoord x) (peCoord y)).card : ℤ)-2) := by
  obtain ⟨ex,sx,_⟩ := capPoint_form cx
  obtain ⟨ey,sy,_⟩ := capPoint_form cy
  have hl : ∀ i, (peCoord x i).le (peCoord y i) = true := by
    cases x; cases y; exact (pLe_mk.mp xy).2.2
  have neq : capPoint a b (peCoord x) ≠ capPoint a b (peCoord y) :=
    fun eq => ne (ex.trans (eq.trans ey.symm))
  have cm := capBox (pA := pA) (pB := pB) sx sy hl neq
  have same := congrArg₂ (fun u v => coordComplex (coordRange (famP a b c pA pB true) (some u) (some v))) ex ey
  rw [same]
  exact cm

theorem lower_cap_CMdim {y : El a b c} (cy : isCap y = true) (pA pB : ℕ) :
    CMdim (coordComplex (coordRange (famP a b c pA pB true) none (some y)))
      (((dSupport (fun _ => .bot) (peCoord y)).card : ℤ)-2) := by
  obtain ⟨ey,sy,⟨i,hi⟩⟩ := capPoint_form cy
  let bottom := capPoint a b (fun _ : Fin c => .bot)
  have hl (x : El a b c) : pLe bottom x = true := by
    cases x
    exact pLe_mk.mpr ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have ne : bottom ≠ capPoint a b (peCoord y) := by
    intro eq; exact hi (congrArg (fun x => peCoord x i) eq).symm
  have notMem : bottom ∉ famP a b c pA pB true := by
    have hd : ¬ ∀ u : Fin c, ∃ s : Bool, WE.bot = .h s ∨ WE.bot = .o s := by
      intro H; obtain ⟨s,hs⟩ := H i; simp at hs
    letI : Nonempty (Fin c) := ⟨i⟩
    simp [bottom,capPoint,famP,isCap,isF,isT,isD]
  have boxes : coordRange (famP a b c pA pB true) none (some y) =
      coordRange (famP a b c pA pB true) (some bottom) (some y) := by
    ext v
    simp only [coordRange,mem_openRange,Option.mem_some_iff,Option.not_mem_none,IsEmpty.forall_iff,
      forall_false,implies_true,true_and,forall_eq']
    constructor
    · rintro ⟨hv,hy⟩
      exact ⟨hv,⟨hl v,fun rev => notMem (((coordinateOrder a b c).le_antisymm _ _ (hl v) rev) ▸ hv)⟩,hy⟩
    · exact fun h => ⟨h.1,h.2.2⟩
  rw [boxes]
  have cm := capBox (pA := pA) (pB := pB) (fun _ => Or.inl rfl) sy (fun _ => rfl) ne
  have same := congrArg (fun v => coordComplex (coordRange (famP a b c pA pB true) (some bottom) (some v))) ey
  rw [same]
  exact cm

/-- Arithmetic part of coordinate deletion. An F endpoint removes its PO support and
switches off caps. A T endpoint removes its non-top NO support. -/
theorem residual_admissible (h : Admissible a b pA pB κ)
    (left right : Option ℕ)
    (hl : ∀ k ∈ left, k ≤ a ∧ k % 2 = pA)
    (hr : ∀ k ∈ right, k ≤ b ∧ k % 2 = pB) :
    Admissible (a - left.getD 0) (b - right.getD 0)
      (if left.isSome then 0 else pA) (if right.isSome then 0 else pB)
      (if left.isSome then false else κ) := by
  rcases h with ⟨pa,pb,ha,hb,hκ⟩
  cases left <;> cases right <;> simp_all [Admissible] <;> omega

theorem zero_NO_admissible (h : Admissible a b pA pB κ) : Admissible a 0 pA 1 κ :=
  ⟨h.1,by decide,h.2.2.1,by decide,h.2.2.2.2⟩

def poCoord (v : El a b c) : Fin a → WO := match v with | .mk p _ _ => p
def noCoord (v : El a b c) : Fin b → WO := match v with | .mk _ n _ => n
def poSet (v : El a b c) : Finset (Fin a) := Finset.univ.filter fun i => poCoord v i ≠ .z
def noSet (v : El a b c) : Finset (Fin b) := Finset.univ.filter fun i => noCoord v i ≠ .T

private def poOK (k : Fin 4) : WO → Bool :=
  ![fun v => decide (v = .z), fun v => decide (v ≠ .T),
    fun v => decide (∃ s, v = .s s), fun v => decide (v = .T)] k
private def noOK (k : Fin 4) : WO → Bool :=
  ![fun v => decide (v = .z), fun v => decide (v = .z),
    fun v => decide (∃ s, v = .s s), fun v => decide (v ≠ .z)] k
private def peOK (k : Fin 4) : WE → Bool :=
  ![fun v => decide (v = .bot ∨ ∃ s t, v = .i s t), fun v => decide (v = .bot ∨ ∃ s, v = .o s),
    fun v => decide (∃ s, v = .h s ∨ v = .o s), fun v => decide (v = .top ∨ ∃ s, v = .h s)] k
def peMark (k : Fin 4) : WE → Bool :=
  ![fun v => decide (v ≠ .bot), fun v => decide (∃ s, v = .o s),
    fun v => decide (∃ s, v = .o s), fun v => decide (v = .top)] k

def peSet (k : Fin 4) (v : El a b c) : Finset (Fin c) := Finset.univ.filter fun i => peMark k (peCoord v i)

private theorem allowed_coords {v : El a b c} {k : Fin 4} (hk : HasKind pA pB κ v k) :
    (∀ i, poOK k (poCoord v i) = true) ∧ (∀ i, noOK k (noCoord v i) = true) ∧
      (∀ i, peOK k (peCoord v i) = true) := by
  cases v with | mk p n e =>
    fin_cases k <;> simp [HasKind,poOK,noOK,peOK,poCoord,noCoord,peCoord,isCap,isF,isD,isT] at *
    all_goals first | exact ⟨hk.2.1.1.1,hk.2.1.1.2,hk.2.1.2⟩ | exact ⟨hk.1.1.1.1,hk.1.1.2,hk.1.2⟩ |
      exact ⟨hk.1.1,hk.1.2,hk.2⟩ | exact ⟨hk.1.1.1.1,hk.1.1.1.2,hk.1.2⟩

private theorem po_up : ∀ (v w : WO), v.le w → v ≠ .z → w ≠ .z := by decide
private theorem no_down : ∀ (v w : WO), v.le w → w ≠ .T → v ≠ .T := by decide
private theorem pe_up (k j : Fin 4) : ∀ v w : WE, k ≤ j → peOK k v → peOK j w →
    v.le w → peMark k v → peMark j w := by
  fin_cases k <;> fin_cases j <;> decide

private theorem coord_subsets {x y : El a b c} (h : Admissible a b pA pB κ)
    {k j : Fin 4} (hx : HasKind pA pB κ x k) (hy : HasKind pA pB κ y j) (hl : pLe x y = true) :
    poSet x ⊆ poSet y ∧ noSet y ⊆ noSet x ∧ peSet k x ⊆ peSet j y := by
  have kj := kinds_mono h hx hy hl
  have ex := (allowed_coords hx).2.2
  have ey := (allowed_coords hy).2.2
  cases x; cases y
  obtain ⟨lp,ln,le⟩ := pLe_mk.mp hl
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, po_up _ _ (lp i) (Finset.mem_filter.mp hi).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, no_down _ _ (ln i) (Finset.mem_filter.mp hi).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pe_up k j _ _ kj (ex i) (ey i) (le i) (Finset.mem_filter.mp hi).2⟩

private theorem po_determined (k : Fin 4) : ∀ v w : WO, poOK k v → poOK k w →
    v.le w → (v ≠ .z ↔ w ≠ .z) → v = w := by fin_cases k <;> decide
private theorem no_determined (k : Fin 4) : ∀ v w : WO, noOK k v → noOK k w →
    v.le w → (v ≠ .T ↔ w ≠ .T) → v = w := by fin_cases k <;> decide
private theorem pe_determined (k : Fin 4) : ∀ v w : WE, peOK k v → peOK k w →
    v.le w → (peMark k v = true ↔ peMark k w = true) → v = w := by fin_cases k <;> decide

private theorem filter_eq_iff_at {I : Type*} [Fintype I] {P Q : I → Prop}
    [DecidablePred P] [DecidablePred Q] (eq : Finset.univ.filter P = Finset.univ.filter Q) (i : I) :
    P i ↔ Q i := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp (eq ▸ (show i ∈ Finset.univ.filter P from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2
  · intro h
    exact (Finset.mem_filter.mp (eq.symm ▸ (show i ∈ Finset.univ.filter Q from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2

private theorem same_if_cards {x y : El a b c} (h : Admissible a b pA pB κ)
    {k : Fin 4} (hx : HasKind pA pB κ x k) (hy : HasKind pA pB κ y k) (hl : pLe x y = true)
    (cp : (poSet x).card = (poSet y).card) (cn : (noSet x).card = (noSet y).card)
    (ce : (peSet k x).card = (peSet k y).card) : x = y := by
  obtain ⟨sp,sn,se⟩ := coord_subsets h hx hy hl
  have ep := Finset.eq_of_subset_of_card_le sp cp.ge
  have en := Finset.eq_of_subset_of_card_le sn cn.le
  have ee := Finset.eq_of_subset_of_card_le se ce.ge
  obtain ⟨xp,xn,xe⟩ := allowed_coords hx
  obtain ⟨yp,yn,ye⟩ := allowed_coords hy
  rcases x with ⟨p,n,e⟩; rcases y with ⟨q,m,f⟩
  obtain ⟨lp,ln,le⟩ := pLe_mk.mp hl
  congr 1
  · funext i; apply po_determined k _ _ (xp i) (yp i) (lp i)
    exact filter_eq_iff_at ep i
  · funext i; apply no_determined k _ _ (xn i) (yn i) (ln i)
    exact (filter_eq_iff_at en i).symm
  · funext i; apply pe_determined k _ _ (xe i) (ye i) (le i)
    exact filter_eq_iff_at ee i

private def sizeRule (k : Fin 4) (a b pA pB P N : ℕ) : Prop :=
  ![P = 0 ∧ N = b, P % 2 = pA ∧ N = b, P = a ∧ N = b, P = a ∧ N % 2 = pB] k

private theorem coord_sizes {k : Fin 4} {v : El a b c} (hk : HasKind pA pB κ v k) :
    sizeRule k a b pA pB (poSet v).card (noSet v).card := by
  rcases v with ⟨p,n,e⟩
  fin_cases k
  · change κ = true ∧ isCap _ = true at hk
    simp only [isCap,Bool.and_eq_true,decide_eq_true_eq] at hk
    change _ = 0 ∧ _ = b
    simp [poSet,poCoord,noSet,noCoord,hk.2.1.1.1,hk.2.1.1.2]
  · change isF _ _ = true at hk
    simp only [isF,Bool.and_eq_true,decide_eq_true_eq] at hk
    exact ⟨hk.1.1.1.2,by simp [noSet,noCoord,hk.1.1.2]⟩
  · change isD _ = true at hk
    simp only [isD,Bool.and_eq_true,decide_eq_true_eq] at hk
    have hp (i) : p i ≠ .z := by obtain ⟨s,hs⟩ := hk.1.1 i; simp [hs]
    have hn (i) : n i ≠ .T := by obtain ⟨s,hs⟩ := hk.1.2 i; simp [hs]
    change _ = a ∧ _ = b
    simp [poSet,poCoord,noSet,noCoord,hp,hn]
  · change isT _ _ = true at hk
    simp only [isT,Bool.and_eq_true,decide_eq_true_eq] at hk
    exact ⟨by simp [poSet,poCoord,hk.1.1.1.1],hk.1.1.2⟩

/-- The rank is the sum of the contribution from the two sign blocks, a PE count,
and the offset of the middle or right part. On the right the marked PE values are tops. -/
private def rankAt (k : Fin 4) (a b P N E : ℕ) : ℕ :=
  ![0,(P+1)/2,a/2+1,a/2+(b/2-(N+1)/2)+2] k + E

def familyRank (k : Fin 4) (v : El a b c) : ℕ :=
  rankAt k a b (poSet v).card (noSet v).card (peSet k v).card

private theorem rankAt_rigid (k j : Fin 4) (P N E P' N' E' : ℕ)
    (ha : (a+pA)%2 = 1) (hb : (b+pB)%2 = 1)
    (cap : k = 0 → pA = 1) (hx : sizeRule k a b pA pB P N) (hy : sizeRule j a b pA pB P' N')
    (kp : k ≤ j) (mp : P ≤ P') (mn : N' ≤ N) (me : E ≤ E') (bp : P' ≤ a) (bn : N ≤ b)
    (hr : rankAt j a b P' N' E' ≤ rankAt k a b P N E) :
    k = j ∧ P = P' ∧ N = N' ∧ E = E' := by
  fin_cases k <;> fin_cases j <;> simp_all [rankAt,sizeRule] <;> omega

theorem familyRank_strict {x y : El a b c} (h : Admissible a b pA pB κ)
    {k j : Fin 4} (hx : HasKind pA pB κ x k) (hy : HasKind pA pB κ y j)
    (hl : pLe x y = true) (ne : x ≠ y) : familyRank k x < familyRank j y := by
  by_contra! hr
  obtain ⟨sp,sn,se⟩ := coord_subsets h hx hy hl
  have cap : k = 0 → pA = 1 := by
    rintro rfl
    exact h.2.2.2.2.mp (show κ = true ∧ isCap x = true from hx).1
  obtain ⟨rfl,cp,cn,ce⟩ := rankAt_rigid k j _ _ _ _ _ _ h.2.2.1 h.2.2.2.1 cap
    (coord_sizes hx) (coord_sizes hy) (kinds_mono h hx hy hl) (Finset.card_le_card sp)
    (Finset.card_le_card sn) (Finset.card_le_card se)
    (by simpa using Finset.card_le_univ (poSet y))
    (by simpa using Finset.card_le_univ (noSet x)) hr
  exact ne (same_if_cards h hx hy hl cp cn ce)

private theorem mark_pos {x : El a b c} {k : Fin 4} (hx : HasKind pA pB κ x k) :
    (k = 0 → 0 < (peSet k x).card) ∧
    (k = 1 → 0 < (poSet x).card ∨ 0 < (peSet k x).card) ∧
    (k = 3 → 0 < (noSet x).card ∨ (peSet k x).card < c) := by
  rcases x with ⟨p,n,e⟩
  constructor
  · rintro rfl
    change κ = true ∧ isCap _ = true at hx
    simp only [isCap,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨i,hi⟩ := hx.2.2
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hi⟩⟩
  constructor
  · rintro rfl
    change isF _ _ = true at hx
    by_contra! hn
    have hp (i) : p i = .z := by
      by_contra ne
      have := Finset.card_pos.mpr (show (poSet (.mk p n e)).Nonempty from
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩)
      omega
    have he (i) : e i = .bot := by
      have h := hx
      simp only [isF,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h.1.2 i with hh | ⟨s,hh⟩
      · exact hh
      · have := Finset.card_pos.mpr (show (peSet 1 (.mk p n e)).Nonempty from
          ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (show ∃ t, e i = .o t from ⟨s,hh⟩)⟩⟩)
        omega
    simpa [isF,hp,he] using hx
  · rintro rfl
    change isT _ _ = true at hx
    by_contra! hn
    have nz (i) : n i = .T := by
      by_contra ne
      have := Finset.card_pos.mpr (show (noSet (.mk p n e)).Nonempty from
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩)
      omega
    have univ := Finset.eq_univ_of_card _ (show (peSet 3 (.mk p n e)).card = Fintype.card (Fin c) by
      have := Finset.card_le_univ (peSet 3 (.mk p n e)); rw [Fintype.card_fin] at *; omega)
    have top (i) : e i = .top :=
      of_decide_eq_true (Finset.mem_filter.mp (show i ∈ peSet 3 (.mk p n e) by rw [univ]; simp)).2
    simpa [isT,nz,top] using hx

private theorem rankAt_bounds (k : Fin 4) (P N E : ℕ)
    (ha : (a+pA)%2 = 1) (hb : (b+pB)%2 = 1)
    (r : sizeRule k a b pA pB P N) (hp : P ≤ a) (hn : N ≤ b) (he : E ≤ c)
    (m : (k = 0 → 0 < E) ∧ (k = 1 → 0 < P ∨ 0 < E) ∧ (k = 3 → 0 < N ∨ E < c)) :
    1 ≤ rankAt k a b P N E ∧ rankAt k a b P N E ≤ a/2+b/2+c+1 := by
  fin_cases k <;> simp_all [sizeRule,rankAt] <;> omega

theorem familyRank_bounds {x : El a b c} (h : Admissible a b pA pB κ)
    {k : Fin 4} (hx : HasKind pA pB κ x k) :
    1 ≤ familyRank k x ∧ familyRank k x ≤ a/2+b/2+c+1 := by
  have hp : (poSet x).card ≤ a := by simpa using Finset.card_le_univ (poSet x)
  have hn : (noSet x).card ≤ b := by simpa using Finset.card_le_univ (noSet x)
  have he : (peSet k x).card ≤ c := by simpa using Finset.card_le_univ (peSet k x)
  exact rankAt_bounds k _ _ _ h.2.2.1 h.2.2.2.1 (coord_sizes hx) hp hn he (mark_pos hx)

noncomputable def kindOf (pA pB : ℕ) (κ : Bool) (v : El a b c) : Fin 4 := by
  classical
  exact if hv : v ∈ famP a b c pA pB κ then (mem_famP_iff.mp hv).choose else 0

theorem kindOf_spec {v : El a b c} (hv : v ∈ famP a b c pA pB κ) :
    HasKind pA pB κ v (kindOf pA pB κ v) := by
  classical
  simpa only [kindOf,dif_pos hv] using (mem_famP_iff.mp hv).choose_spec

noncomputable def rankOf (pA pB : ℕ) (κ : Bool) (v : El a b c) : ℕ := familyRank (kindOf pA pB κ v) v

theorem deltaP_dim_le (h : Admissible a b pA pB κ) :
    F1.dim (DeltaP a b c pA pB κ) ≤ (a/2 : ℕ) + ((b/2 : ℕ) : ℤ) + (c : ℤ) := by
  classical
  let r := @rankOf a b c pA pB κ
  have bound (C : Finset (El a b c)) (hc : C ∈ DeltaP a b c pA pB κ) : C.card ≤ a/2+b/2+c+1 := by
    obtain ⟨hs,hch⟩ := Finset.mem_filter.mp hc
    have hs' := Finset.mem_powerset.mp hs
    have inj : Set.InjOn r (C : Set (El a b c)) := by
      intro x hx y hy he
      by_contra ne
      rcases hch x hx y hy with hl | hl
      · exact (ne_of_lt (familyRank_strict h (kindOf_spec (hs' hx)) (kindOf_spec (hs' hy)) hl ne)) he
      · exact (ne_of_lt (familyRank_strict h (kindOf_spec (hs' hy)) (kindOf_spec (hs' hx)) hl (Ne.symm ne))) he.symm
    have sub : C.image r ⊆ Finset.Icc 1 (a/2+b/2+c+1) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Icc.mpr (familyRank_bounds h (kindOf_spec (hs' hx)))
    have hb := Finset.card_le_card sub
    rwa [Finset.card_image_of_injOn inj, Nat.card_Icc, Nat.add_sub_cancel] at hb
  have hm := Finset.sup_le bound
  unfold F1.dim
  omega

def initial (n m : ℕ) := (Finset.univ : Finset (Fin n)).filter fun i => i.val < m

private theorem initial_card {m n : ℕ} (h : m ≤ n) : (initial n m).card = m := by
  let f : Fin m ↪ Fin n := ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (fun z : Fin n => z.val) e)⟩
  have eq : initial n m = Finset.univ.map f := by
    ext i
    simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩; exact j.isLt
  rw [eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private def pathF (a b c m : ℕ) : El a b c :=
  .mk (fun i => if i.val < m then .s true else .z) (fun _ => .z) (fun _ => .bot)

private def pathD (a b c m : ℕ) : El a b c :=
  .mk (fun _ => .s true) (fun _ => .s true) (fun i => if i.val < m then .o true else .h true)

private def pathT (a b c m : ℕ) : El a b c :=
  .mk (fun _ => .T) (fun i => if i.val < m then .s true else .T) (fun _ => .top)

private theorem pathF_set (a b c m : ℕ) : poSet (pathF a b c m) = initial a m := by
  ext i; by_cases h : i.val < m <;> simp [poSet,pathF,poCoord,initial,h]

private theorem pathT_set (a b c m : ℕ) : noSet (pathT a b c m) = initial b m := by
  ext i; by_cases h : i.val < m <;> simp [noSet,pathT,noCoord,initial,h]

private theorem mkF {p : Fin a → WO} {n : Fin b → WO} {e : Fin c → WE}
    (hp : ∀ i, p i ≠ .T) (par : (poSet (.mk p n e)).card % 2 = pA)
    (hn : ∀ i, n i = .z) (he : ∀ i, e i = .bot ∨ ∃ u, e i = .o u)
    (non : ¬ ((∀ i, p i = .z) ∧ ∀ i, e i = .bot)) : HasKind pA pB κ (.mk p n e) 1 := by
  change isF pA _ = true
  simp only [isF,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨hp,par⟩,hn⟩,he⟩,?_⟩
  simp only [Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
  exact fun h₁ h₂ => non ⟨h₁,h₂⟩

private theorem mkT {p : Fin a → WO} {n : Fin b → WO} {e : Fin c → WE}
    (hp : ∀ i, p i = .T) (hn : ∀ i, n i ≠ .z) (par : (noSet (.mk p n e)).card % 2 = pB)
    (he : ∀ i, e i = .top ∨ ∃ u, e i = .h u)
    (non : ¬ ((∀ i, n i = .T) ∧ ∀ i, e i = .top)) : HasKind pA pB κ (.mk p n e) 3 := by
  change isT pB _ = true
  simp only [isT,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨hp,hn⟩,par⟩,he⟩,?_⟩
  simp only [Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
  exact fun h₁ h₂ => non ⟨h₁,h₂⟩

private theorem pathF_hasKind {m : ℕ} (hm : 0 < m) (hb : m ≤ a) (hp : m % 2 = pA) :
    HasKind pA pB κ (pathF a b c m) 1 := by
  refine mkF (fun i => by split <;> decide) ?_ (fun _ => rfl) (fun _ => Or.inl rfl) ?_
  · change (poSet (pathF a b c m)).card % 2 = pA
    rwa [pathF_set,initial_card hb]
  · intro ⟨hp',_⟩
    have h := hp' ⟨0, by omega⟩
    simp [hm] at h

private theorem pathT_hasKind {m : ℕ} (hm : 0 < m) (hb : m ≤ b) (hp : m % 2 = pB) :
    HasKind pA pB κ (pathT a b c m) 3 := by
  refine mkT (fun _ => rfl) (fun i => by split <;> decide) ?_ (fun _ => Or.inl rfl) ?_
  · change (noSet (pathT a b c m)).card % 2 = pB
    rwa [pathT_set,initial_card hb]
  · intro ⟨hn,_⟩
    have h := hn ⟨0, by omega⟩
    simp [hm] at h

private theorem pathD_hasKind (a b c m pA pB : ℕ) (κ : Bool) :
    HasKind pA pB κ (pathD a b c m) 2 := by
  change isD _ = true
  simp only [pathD,isD,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true (fun _ => ⟨true,rfl⟩),decide_eq_true (fun _ => ⟨true,rfl⟩)⟩,decide_eq_true ?_⟩
  exact fun i => ⟨true,by split <;> simp⟩

private theorem pathF_rank {m : ℕ} (hb : m ≤ a) : familyRank 1 (pathF a b c m) = (m+1)/2 := by
  have e : peSet 1 (pathF a b c m) = ∅ := by ext i; simp [peSet,peMark,pathF,peCoord]
  simp [familyRank,rankAt,pathF_set,initial_card hb,e]

private theorem pathD_rank {m : ℕ} (hb : m ≤ c) : familyRank 2 (pathD a b c m) = a/2+1+m := by
  have e : peSet 2 (pathD a b c m) = initial c m := by
    ext i; by_cases h : i.val < m <;> simp [peSet,peMark,pathD,peCoord,initial,h]
  simp [familyRank,rankAt,e,initial_card hb]

private theorem pathT_rank {m : ℕ} (hb : m ≤ b) :
    familyRank 3 (pathT a b c m) = a/2+(b/2-(m+1)/2)+2+c := by
  have e : peSet 3 (pathT a b c m) = Finset.univ := by ext i; simp [peSet,peMark,pathT,peCoord]
  simp [familyRank,rankAt,pathT_set,initial_card hb,e]

private theorem pathFF {u v : ℕ} (h : u ≤ v) : pLe (pathF a b c u) (pathF a b c v) = true := by
  apply pLe_mk.mpr
  refine ⟨fun i => ?_,fun _ => wo_refl _,fun _ => we_refl _⟩
  by_cases lo : i.val < u
  · simp [lo,lt_of_lt_of_le lo h,WO.le]
  · simp [lo,WO.le]

private theorem pathDD {u v : ℕ} (h : u ≤ v) : pLe (pathD a b c u) (pathD a b c v) = true := by
  apply pLe_mk.mpr
  refine ⟨fun _ => wo_refl _,fun _ => wo_refl _,fun i => ?_⟩
  by_cases lo : i.val < u
  · simp [lo,lt_of_lt_of_le lo h,WE.le]
  · by_cases hi : i.val < v <;> simp [lo,hi,WE.le]

private theorem pathTT {u v : ℕ} (h : v ≤ u) : pLe (pathT a b c u) (pathT a b c v) = true := by
  apply pLe_mk.mpr
  refine ⟨fun _ => wo_refl _,fun i => ?_,fun _ => we_refl _⟩
  by_cases hi : i.val < v
  · simp [hi,lt_of_lt_of_le hi h,WO.le]
  · by_cases lo : i.val < u <;> simp [lo,hi,WO.le]

private theorem pathFD (u v : ℕ) : pLe (pathF a b c u) (pathD a b c v) = true := by
  apply pLe_mk.mpr
  exact ⟨fun i => by split <;> rfl,fun _ => rfl,fun _ => rfl⟩

private theorem pathDT (u v : ℕ) : pLe (pathD a b c u) (pathT a b c v) = true := by
  apply pLe_mk.mpr
  exact ⟨fun _ => rfl,fun i => by split <;> rfl,fun i => by split <;> rfl⟩

private theorem pathFT (u v : ℕ) : pLe (pathF a b c u) (pathT a b c v) = true :=
  (coordinateOrder a b c).le_trans _ _ _ (pathFD u 0) (pathDT 0 v)

private def pathPoint (a b c pA pB t : ℕ) : El a b c :=
  if t < a/2 then pathF a b c (2*(t+1)-pA)
  else if t ≤ a/2+c then pathD a b c (t-a/2)
  else pathT a b c (2*(a/2+b/2+c+1-t)-pB)

private theorem pathPoint_kind_rank (h : Admissible a b pA pB κ) {t : ℕ} (ht : t ≤ a/2+b/2+c) :
    ∃ k, HasKind pA pB κ (pathPoint a b c pA pB t) k ∧ familyRank k (pathPoint a b c pA pB t) = t+1 := by
  obtain ⟨pa,pb,ha,hb,_⟩ := h
  unfold pathPoint
  split
  · refine ⟨1,pathF_hasKind (by omega) (by omega) (by omega),?_⟩
    rw [pathF_rank (by omega)]; omega
  split
  · refine ⟨2,pathD_hasKind ..,?_⟩
    rw [pathD_rank (by omega)]; omega
  · refine ⟨3,pathT_hasKind (by omega) (by omega) (by omega),?_⟩
    rw [pathT_rank (by omega)]; omega

private theorem pathPoint_order {s t : ℕ} (hst : s ≤ t) :
    pLe (pathPoint a b c pA pB s) (pathPoint a b c pA pB t) = true := by
  unfold pathPoint
  split <;> split <;> repeat' split
  all_goals first
    | omega
    | exact pathFF (by omega)
    | exact pathDD (by omega)
    | exact pathTT (by omega)
    | exact pathFD _ _
    | exact pathDT _ _
    | exact pathFT _ _

theorem deltaP_dim (h : Admissible a b pA pB κ) :
    F1.dim (DeltaP a b c pA pB κ) = (a/2 : ℕ) + ((b/2 : ℕ) : ℤ) + (c : ℤ) := by
  classical
  apply le_antisymm (deltaP_dim_le h)
  let d := a/2+b/2+c
  let v : Fin (d+1) → El a b c := fun i => pathPoint a b c pA pB i.val
  have spec (i : Fin (d+1)) := pathPoint_kind_rank (c := c) h (t := i.val) (Nat.le_of_lt_succ i.isLt)
  have inj : Function.Injective v := by
    intro i j he
    obtain ⟨k,hk,rk⟩ := spec i
    obtain ⟨l,hl,rl⟩ := spec j
    change v i = v j at he
    change HasKind pA pB κ (v i) k at hk
    change HasKind pA pB κ (v j) l at hl
    change familyRank k (v i) = i.val+1 at rk
    change familyRank l (v j) = j.val+1 at rl
    rw [he] at hk rk
    have r : pLe (v j) (v j) = true := (coordinateOrder a b c).le_refl _
    obtain rfl : k = l := le_antisymm (kinds_mono h hk hl r) (kinds_mono h hl hk r)
    exact Fin.ext (by omega)
  let C := Finset.univ.image v
  have face : C ∈ DeltaP a b c pA pB κ := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k,hk,_⟩ := spec i
      exact mem_famP_iff.mpr ⟨k,hk⟩
    · rintro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact (le_total i.val j.val).imp pathPoint_order pathPoint_order
  have card : C.card = d+1 := by simp [C,Finset.card_image_of_injective _ inj]
  have sz := Finset.le_sup (f := Finset.card) face
  rw [card] at sz
  unfold F1.dim
  dsimp [d] at sz
  omega

theorem lower_from_cm {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    (h : F1.IsCM K) : F11.LowerVanishing K := by
  have he : F1.link K ∅ = K := by ext; simp [F1.link]
  intro i hi
  rw [← he] at hi ⊢
  exact h.2 ∅ h.1.1 _ hi

/-- Every zero-dimensional complex is CM, including links with no vertices. -/
private theorem lower_small {V : Type} [LinearOrder V] [Fintype V] {K : Finset (Finset V)}
    (hK : F1.IsComplex K) (small : ∀ C ∈ K, C.card ≤ 1) : F11.LowerVanishing K := by
  classical
  intro i hi
  have dim := Finset.sup_le small
  unfold F1.dim at hi
  by_cases hv : ∃ v, ({v} : Finset V) ∈ K
  · obtain ⟨v,hv⟩ := hv
    have kill := vanishing_of_partition hK 0 (fun C : Finset V => C.erase v)
      (fun X => if X = ∅ then some v else none)
      (fun C _ D _ h => Finset.erase_subset_erase v h)
    apply kill _ _ _ i (by omega)
    · intro C hc w hp hw
      split at hp
      next he =>
        obtain rfl := Option.some.inj hp
        have eq : C = ∅ := by rwa [Finset.erase_eq_of_notMem hw] at he
        subst C; simpa using hv
      next => contradiction
    · intro C _ w hp _
      split at hp
      next => obtain rfl := Option.some.inj hp; simp
      next => contradiction
    · intro C hc hp
      split at hp
      next => contradiction
      next hn =>
        have nz : C.Nonempty := by
          rcases C.eq_empty_or_nonempty with rfl | hn'
          · simp at hn
          · exact hn'
        have := Finset.card_pos.mpr nz
        have := small C hc
        omega
  · have eq (C : Finset V) (hc : C ∈ K) : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hv ⟨x,hK.2 C hc {x} (Finset.singleton_subset_iff.mpr hx)⟩
    have mx : K.sup Finset.card ≤ 0 := Finset.sup_le (fun C hc => by simp [eq C hc])
    let M : Parts (fun C => C ∈ K) 0 := Parts.fixed (fun C hc => by simp [eq C hc])
    exact M.vanish hK i (by omega)

theorem cm_small {V : Type} [LinearOrder V] [Fintype V] {K : Finset (Finset V)}
    (hK : F1.IsComplex K) (dim : F1.dim K ≤ 0) : F1.IsCM K := by
  refine ⟨hK,?_⟩
  intro C hc
  apply lower_small (link_complex hK hc)
  intro T ht
  have le := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mp ht).1
  unfold F1.dim at dim
  omega

theorem CMdim_zero {V : Type} [LinearOrder V] [Fintype V] {K : Finset (Finset V)}
    (hK : F1.IsComplex K) (hd : F1.dim K = 0) : CMdim K 0 := by
  refine ⟨?_,cm_small hK hd.le,hd⟩
  intro C hC
  simp only [F1.facets,Finset.mem_filter] at hC
  obtain ⟨hc,maximal⟩ := hC
  have hc' := Finset.le_sup (f := Finset.card) hc
  rw [hd]
  unfold F1.dim at hd
  rcases C.eq_empty_or_nonempty with rfl | hn
  · have allEmpty (T : Finset V) (hT : T ∈ K) := maximal T hT (Finset.empty_subset T)
    have bound : K.sup Finset.card ≤ 0 := Finset.sup_le fun T hT => by rw [← allEmpty T hT]; simp
    omega
  · have := Finset.card_pos.mpr hn
    omega

theorem CMADM_zero (h : Admissible a b pA pB κ) (z : a/2+b/2+c = 0) :
    CMdim (DeltaP a b c pA pB κ) (((a/2 : ℕ) : ℤ)+((b/2 : ℕ) : ℤ)+(c : ℤ)) := by
  have hd := deltaP_dim (c := c) h
  have dim0 : (((a/2 : ℕ) : ℤ)+((b/2 : ℕ) : ℤ)+(c : ℤ)) = 0 := by omega
  rw [dim0] at hd ⊢
  exact CMdim_zero (deltaP_complex ..) hd

/-- Extend nested supports to a complete flag. The value at each used cardinality
recovers the original support, including the empty support. -/
private theorem extend_flag {n : ℕ} (C : Finset (Finset (Fin n)))
    (nested : ∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y ∨ Y ⊆ X) :
    ∃ f : ℕ → Finset (Fin n), (∀ i ≤ n, (f i).card = i) ∧
      (∀ i j, i ≤ j → j ≤ n → f i ⊆ f j) ∧ (∀ X ∈ C, f X.card = X) := by
  classical
  by_cases eq : n = 0
  · subst n
    exact ⟨fun _ => ∅,by simp,by simp,fun X _ => (Subsingleton.elim _ _)⟩
  let W := (Finset.univ : Finset (Fin n))
  have wc : W.card = n := by simp [W]
  have wn : W.Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let Z := supportSelection W n wc.ge
  have hZ : @CMdim _ (enumOrder _) (orderComplex Z.carrier) ((n : ℤ)-1) :=
    CMdim_supportSelection W n wc.ge wn
  have face : C.erase ∅ ∈ orderComplex Z.carrier := by
    apply mem_orderComplex.mpr
    refine ⟨fun X hx => ?_,fun X hx Y hy => nested X (Finset.mem_of_mem_erase hx) Y (Finset.mem_of_mem_erase hy)⟩
    exact (mem_supportSelection _).mpr ⟨Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hx),
      Finset.subset_univ _,by simpa using Finset.card_le_univ X⟩
  obtain ⟨F,hF,hCF,hcard⟩ := @sized_of_CMdim _ (enumOrder _) _ _ hZ _ face
  obtain ⟨hFV,hchain⟩ := mem_orderComplex.mp hF
  have included {X Y} (hx : X ∈ F) (hy : Y ∈ F) (sz : X.card ≤ Y.card) : X ⊆ Y := by
    rcases hchain X hx Y hy with sub | sub
    · exact sub
    · exact (Finset.eq_of_subset_of_card_le sub sz).symm.subset
  have inj : Set.InjOn Finset.card (F : Set _) := fun _ hx _ hy e =>
    Finset.eq_of_subset_of_card_le (included hx hy e.le) e.ge
  have ranks : F.image Finset.card = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hn,_,hb⟩ := (mem_supportSelection _).mp (hFV hx)
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hn,hb⟩
    · rw [Finset.card_image_of_injOn inj,Nat.card_Icc]; omega
  let f (i : ℕ) : Finset (Fin n) := if hi : ∃ X ∈ F, X.card = i then hi.choose else ∅
  have spec {i} (hi : 1 ≤ i) (hb : i ≤ n) : f i ∈ F ∧ (f i).card = i := by
    obtain ⟨X,hX,hr⟩ := Finset.mem_image.mp (show i ∈ F.image Finset.card by rw [ranks]; exact Finset.mem_Icc.mpr ⟨hi,hb⟩)
    have ex : ∃ X ∈ F, X.card = i := ⟨X,hX,hr⟩
    simpa [f,ex] using ex.choose_spec
  have zero : f 0 = ∅ := by
    have none : ¬ ∃ X ∈ F, X.card = 0 := by
      rintro ⟨X,hx,sz⟩; have := Finset.card_pos.mpr ((mem_supportSelection _).mp (hFV hx)).1; omega
    exact dif_neg none
  refine ⟨f,?_,?_,?_⟩
  · intro i hi; rcases Nat.eq_zero_or_pos i with rfl | pos
    · simp [zero]
    · exact (spec pos hi).2
  · intro i j le hb; rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [zero]; exact Finset.empty_subset _
    · obtain ⟨hI,eI⟩ := spec pos (le.trans hb)
      obtain ⟨hJ,eJ⟩ := spec (pos.trans_le le) hb
      exact included hI hJ (by omega)
  · intro X hx; rcases X.eq_empty_or_nonempty with rfl | non
    · simpa using zero
    · have hX := hCF (Finset.mem_erase.mpr ⟨non.ne_empty,hx⟩)
      obtain ⟨hI,eI⟩ := spec (Finset.card_pos.mpr non) (by simpa using Finset.card_le_univ X)
      exact Finset.eq_of_subset_of_card_le (included hI hX eI.le) eI.ge

private def readSign : WO → Option Bool | .s s => some s | _ => none
def readO : WE → Option Bool | .i s _ | .o s => some s | _ => none
def readH : WE → Option Bool | .h s => some s | _ => none
def readItem : WE → Option Bool | .i _ t => some t | _ => none

private def writePO (k : Fin 4) (s on : Bool) : WO :=
  ![.z, if on then .s s else .z, .s s, .T] k
private def writeNO (k : Fin 4) (s on : Bool) : WO :=
  ![.z,.z,.s s,if on then .s s else .T] k
private def writePE (k : Fin 4) (o h item on : Bool) : WE :=
  ![if on then .i o item else .bot, if on then .o o else .bot,
    if on then .o o else .h h, if on then .top else .h h] k

private def agreesWith (v : Option Bool) (s : Bool) : Prop := ∀ t, v = some t → s = t

private theorem fit_sign {I A : Type} (C : Finset I) (f : I → A) (le : A → A → Bool) (read : A → Option Bool)
    (cmp : ∀ x ∈ C, ∀ y ∈ C, le (f x) (f y) ∨ le (f y) (f x))
    (ok : ∀ x y, le x y → ∀ s t, read x = some s → read y = some t → s = t) :
    ∃ s, ∀ x ∈ C, agreesWith (read (f x)) s := by
  classical
  by_cases h : ∃ x ∈ C, read (f x) = some true
  · obtain ⟨x,hx,hs⟩ := h
    refine ⟨true,fun y hy t ht => ?_⟩
    rcases cmp x hx y hy with hl | hl
    · exact ok _ _ hl _ _ hs ht
    · exact (ok _ _ hl _ _ ht hs).symm
  · refine ⟨false,fun y hy t ht => ?_⟩
    cases t
    · rfl
    · exact (h ⟨y,hy,ht⟩).elim

private structure CompleteFlag (n : ℕ) where
  atSize : ℕ → Finset (Fin n)
  size : ∀ m ≤ n, (atSize m).card = m
  nested : ∀ m j, m ≤ j → j ≤ n → atSize m ⊆ atSize j

private structure FamilyChart (a b c : ℕ) where
  A : CompleteFlag a
  B : CompleteFlag b
  E : CompleteFlag c
  s : Fin a → Bool
  t : Fin b → Bool
  o : Fin c → Bool
  h : Fin c → Bool
  item : Fin c → Bool

private def rowKind (a pA r : ℕ) : Fin 4 :=
  if r = 0 ∧ pA = 1 then 0 else if r ≤ a/2 then 1 else if r = a/2+1 then 2 else 3

private def pCount (a pA r : ℕ) := min a (2*r-pA)
private def nCount (a b pB r : ℕ) := min b (2*(a/2+b/2+2-r)-pB)

def FamilyChart.vertex (G : FamilyChart a b c) (k : Fin 4)
    (P : Finset (Fin a)) (N : Finset (Fin b)) (U : Finset (Fin c)) : El a b c :=
  .mk (fun i => writePO k (G.s i) (decide (i ∈ P)))
    (fun i => writeNO k (G.t i) (decide (i ∈ N)))
    (fun i => writePE k (G.o i) (G.h i) (G.item i) (decide (i ∈ U)))

def FamilyChart.point (G : FamilyChart a b c) (pA pB r u : ℕ) : El a b c :=
  G.vertex (rowKind a pA r) (G.A.atSize (pCount a pA r)) (G.B.atSize (nCount a b pB r)) (G.E.atSize u)

private theorem write_order_po (k j : Fin 4) : ∀ s l h : Bool, k ≤ j → (l → h) →
    (writePO k s l).le (writePO j s h) = true := by fin_cases k <;> fin_cases j <;> decide

private theorem write_order_no (k j : Fin 4) : ∀ s l h : Bool, k ≤ j → (h → l) →
    (writeNO k s l).le (writeNO j s h) = true := by fin_cases k <;> fin_cases j <;> decide

private theorem write_order_pe (k j : Fin 4) : ∀ o h it u v : Bool, k ≤ j → (u → v) →
    (writePE k o h it u).le (writePE j o h it v) = true := by
  fin_cases k <;> fin_cases j <;> decide

private theorem FamilyChart.point_order (G : FamilyChart a b c) {r s u v : ℕ}
    (rs : r ≤ s) (uv : u ≤ v) (vc : v ≤ c) :
    pLe (G.point pA pB r u) (G.point pA pB s v) = true := by
  have kj : rowKind a pA r ≤ rowKind a pA s := by
    unfold rowKind
    split <;> split <;> repeat' split
    all_goals first | decide | omega
  have hs := G.A.nested _ _ (show pCount a pA r ≤ pCount a pA s by unfold pCount; omega) (min_le_left ..)
  have ht := G.B.nested _ _ (show nCount a b pB s ≤ nCount a b pB r by unfold nCount; omega) (min_le_left ..)
  have he := G.E.nested _ _ uv vc
  apply pLe_mk.mpr
  exact ⟨fun i => write_order_po _ _ _ _ _ kj (fun h => decide_eq_true (hs (of_decide_eq_true h))),
    fun i => write_order_no _ _ _ _ _ kj (fun h => decide_eq_true (ht (of_decide_eq_true h))),
    fun i => write_order_pe _ _ _ _ _ _ _ kj (fun h => decide_eq_true (he (of_decide_eq_true h)))⟩

private theorem FamilyChart.vertex_po (G : FamilyChart a b c) (P N U) :
    poSet (G.vertex 1 P N U) = P := by
  ext i; by_cases hi : i ∈ P <;> simp [FamilyChart.vertex,writePO,poSet,poCoord,hi]

private theorem FamilyChart.vertex_no (G : FamilyChart a b c) (P N U) :
    noSet (G.vertex 3 P N U) = N := by
  ext i; by_cases hi : i ∈ N <;> simp [FamilyChart.vertex,writeNO,noSet,noCoord,hi]

private theorem mark_write (k : Fin 4) : ∀ o h item on, peMark k (writePE k o h item on) = on := by
  fin_cases k <;> decide

private theorem FamilyChart.vertex_pe (G : FamilyChart a b c) (k : Fin 4) (P N U) :
    peSet k (G.vertex k P N U) = U := by
  ext i
  simp [peSet,FamilyChart.vertex,peCoord,mark_write]

private def rowValid (k : Fin 4) (pA pB : ℕ) (κ : Bool) (P N U c : ℕ) : Prop :=
  ![κ = true ∧ 0 < U, P%2 = pA ∧ (0 < P ∨ 0 < U), True, N%2 = pB ∧ (0 < N ∨ U < c)] k

private theorem FamilyChart.vertex_kind (G : FamilyChart a b c) {k : Fin 4} {P : Finset (Fin a)} {N : Finset (Fin b)} {U : Finset (Fin c)}
    (h : rowValid k pA pB κ P.card N.card U.card c) : HasKind pA pB κ (G.vertex k P N U) k := by
  fin_cases k
  · change κ = true ∧ 0 < U.card at h
    refine ⟨h.1,?_⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp h.2
    let e (i : Fin c) : WE := writePE 0 (G.o i) (G.h i) (G.item i) (decide (i ∈ U))
    have ok (u) : e u = .bot ∨ ∃ s t, e u = .i s t := by
      by_cases hi : u ∈ U
      · exact Or.inr ⟨G.o u,G.item u,by simp [e,writePE,hi]⟩
      · exact Or.inl (by simp [e,writePE,hi])
    change isCap (capPoint a b e) = true
    simp only [capPoint,isCap,Bool.and_eq_true]
    exact ⟨⟨⟨by simp,by simp⟩,decide_eq_true ok⟩,decide_eq_true ⟨i,by simp [e,writePE,hi]⟩⟩
  · change P.card%2 = pA ∧ (0 < P.card ∨ 0 < U.card) at h
    apply mkF
    · intro i; by_cases he : i ∈ P <;> simp [writePO,he]
    · change (poSet (G.vertex 1 P N U)).card%2 = pA
      rw [G.vertex_po]; exact h.1
    · exact fun _ => rfl
    · intro i
      by_cases hi : i ∈ U
      · exact Or.inr ⟨G.o i,by simp [writePE,hi]⟩
      · exact Or.inl (by simp [writePE,hi])
    · intro ⟨hz,hb⟩
      rcases h.2 with hp | hu
      · obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
        have := hz i; simp [writePO,hi] at this
      · obtain ⟨i,hi⟩ := Finset.card_pos.mp hu
        have := hb i; simp [writePE,hi] at this
  · change isD _ = true
    simp only [FamilyChart.vertex,isD,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (fun i => ⟨G.s i,rfl⟩),decide_eq_true (fun i => ⟨G.t i,rfl⟩)⟩,decide_eq_true ?_⟩
    intro i
    by_cases hi : i ∈ U
    · exact ⟨G.o i,Or.inr (by simp [writePE,hi])⟩
    · exact ⟨G.h i,Or.inl (by simp [writePE,hi])⟩
  · change N.card%2 = pB ∧ (0 < N.card ∨ U.card < c) at h
    apply mkT
    · exact fun _ => rfl
    · intro i; by_cases he : i ∈ N <;> simp [writeNO,he]
    · change (noSet (G.vertex 3 P N U)).card%2 = pB
      rw [G.vertex_no]; exact h.1
    · intro i; by_cases hi : i ∈ U
      · exact Or.inl (by simp [writePE,hi])
      · exact Or.inr ⟨G.h i,by simp [writePE,hi]⟩
    · intro ⟨ht,he⟩
      rcases h.2 with hn | hu
      · obtain ⟨i,hi⟩ := Finset.card_pos.mp hn
        have := ht i; simp [writeNO,hi] at this
      · have nex : ∃ i, i ∉ U := by
          by_contra! full
          have eq : U = Finset.univ := Finset.eq_univ_of_forall full
          simp [eq] at hu
        obtain ⟨i,hi⟩ := nex
        have := he i; simp [writePE,hi] at this

private theorem FamilyChart.vertex_rank (G : FamilyChart a b c) (k : Fin 4) (P N U) :
    familyRank k (G.vertex k P N U) = rankAt k a b P.card N.card U.card := by
  fin_cases k <;> simp [familyRank,rankAt,G.vertex_po,G.vertex_no,G.vertex_pe]

private theorem rows_valid (adm : Admissible a b pA pB κ) {r u : ℕ}
    (hr : r ≤ a/2+b/2+2-pB) (hu : u ≤ c) (lo : 0 < r+u) (hi : r+u ≤ a/2+b/2+c+1) :
    rowValid (rowKind a pA r) pA pB κ (pCount a pA r) (nCount a b pB r) u c ∧
      rankAt (rowKind a pA r) a b (pCount a pA r) (nCount a b pB r) u = r+u := by
  obtain ⟨pa,pb,ha,hb,hκ⟩ := adm
  unfold rowKind
  split <;> repeat' split
  all_goals simp_all [rowValid,rankAt,pCount,nCount] <;> omega

private theorem FamilyChart.point_kind_rank (G : FamilyChart a b c) (adm : Admissible a b pA pB κ) {r u : ℕ}
    (hr : r ≤ a/2+b/2+2-pB) (hu : u ≤ c) (lo : 0 < r+u) (hi : r+u ≤ a/2+b/2+c+1) :
    HasKind pA pB κ (G.point pA pB r u) (rowKind a pA r) ∧
      familyRank (rowKind a pA r) (G.point pA pB r u) = r+u := by
  obtain ⟨hv,he⟩ := rows_valid adm hr hu lo hi
  constructor
  · apply G.vertex_kind
    simpa only [G.A.size (pCount a pA r) (min_le_left ..),G.B.size (nCount a b pB r) (min_le_left ..),G.E.size _ hu] using hv
  · unfold point
    rwa [G.vertex_rank,G.A.size (pCount a pA r) (min_le_left ..),G.B.size (nCount a b pB r) (min_le_left ..),G.E.size _ hu]

private def rowAt (k : Fin 4) (x : El a b c) := rankAt k a b (poSet x).card (noSet x).card 0

private theorem row_and_marks (k : Fin 4) (x : El a b c) :
    rowAt k x + (peSet k x).card = familyRank k x := by simp [rowAt,rankAt,familyRank]

private theorem row_details (k : Fin 4) (P N : ℕ) (adm : Admissible a b pA pB κ) (cap : k = 0 → pA = 1)
    (sz : sizeRule k a b pA pB P N) (hp : P ≤ a) (hn : N ≤ b) :
    let r := rankAt k a b P N 0
    rowKind a pA r = k ∧ r ≤ a/2+b/2+2-pB ∧ (k = 1 → pCount a pA r = P) ∧ (k = 3 → nCount a b pB r = N) := by
  obtain ⟨pa,pb,ha,hb,hκ⟩ := adm
  fin_cases k <;> simp_all [rowKind,rankAt,sizeRule,pCount,nCount] <;> (try split_ifs) <;> omega

private theorem row_le {x y : El a b c} {k j : Fin 4} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x k) (hy : HasKind pA pB κ y j) (hl : pLe x y = true) :
    rowAt k x ≤ rowAt j y := by
  obtain ⟨sp,sn,_⟩ := coord_subsets adm hx hy hl
  have hp := Finset.card_le_card sp
  have hn := Finset.card_le_card sn
  have bp : (poSet y).card ≤ a := by simpa using Finset.card_le_univ (poSet y)
  have bn : (noSet x).card ≤ b := by simpa using Finset.card_le_univ (noSet x)
  have kLe := kinds_mono adm hx hy hl
  have sx := coord_sizes hx
  have sy := coord_sizes hy
  obtain ⟨pa,pb,ha,hb,hκ⟩ := adm
  fin_cases k <;> fin_cases j <;> simp_all [rowAt,rankAt,sizeRule] <;> omega

private theorem flag_for_image {V : Type} {n : ℕ} (C : Finset V) (g : V → Finset (Fin n))
    (cmp : ∀ x ∈ C, ∀ y ∈ C, g x ⊆ g y ∨ g y ⊆ g x) :
    ∃ F : CompleteFlag n, ∀ x ∈ C, F.atSize (g x).card = g x := by
  classical
  obtain ⟨f,hf,inc,ok⟩ := extend_flag (C.image g) (by
    rintro _ hA _ hB
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hB
    exact cmp x hx y hy)
  exact ⟨⟨f,hf,inc⟩,fun x hx => ok _ (Finset.mem_image_of_mem _ hx)⟩

private theorem signs_for_image {V A : Type} {n : ℕ} (C : Finset V) (g : V → Fin n → A)
    (le : A → A → Bool) (read : A → Option Bool)
    (cmp : ∀ i, ∀ x ∈ C, ∀ y ∈ C, le (g x i) (g y i) ∨ le (g y i) (g x i))
    (ok : ∀ x y, le x y → ∀ s t, read x = some s → read y = some t → s = t) :
    ∃ f : Fin n → Bool, ∀ x ∈ C, ∀ i, agreesWith (read (g x i)) (f i) := by
  choose f hf using fun i => fit_sign C (fun x => g x i) le read (cmp i) ok
  exact ⟨f,fun x hx i => hf i x hx⟩

private theorem projections {x y : El a b c} (h : pLe x y = true) :
    (∀ i, (poCoord x i).le (poCoord y i) = true) ∧ (∀ i, (noCoord x i).le (noCoord y i) = true) ∧
    (∀ i, (peCoord x i).le (peCoord y i) = true) := by
  cases x; cases y; exact pLe_mk.mp h

private theorem readPO_write (k : Fin 4) : ∀ (v : WO) (s on : Bool),
    poOK k v → (k = 1 → (on = true ↔ v ≠ .z)) →
    (∀ t, readSign v = some t → s = t) → writePO k s on = v := by fin_cases k <;> decide
private theorem readNO_write (k : Fin 4) : ∀ (v : WO) (s on : Bool),
    noOK k v → (k = 3 → (on = true ↔ v ≠ .T)) →
    (∀ t, readSign v = some t → s = t) → writeNO k s on = v := by fin_cases k <;> decide
private theorem readPE_write (k : Fin 4) (v : WE) : ∀ o h it : Bool,
    peOK k v → (∀ t, readO v = some t → o = t) →
    (∀ t, readH v = some t → h = t) → (∀ t, readItem v = some t → it = t) →
    writePE k o h it (peMark k v) = v := by cases v <;> fin_cases k <;> intro o h it <;>
  simp [peOK,readO,readH,readItem,peMark,writePE] <;> grind

private theorem chart_for_face {C : Finset (El a b c)} (adm : Admissible a b pA pB κ)
    (hc : C ∈ DeltaP a b c pA pB κ) :
    ∃ G : FamilyChart a b c, ∀ x ∈ C, let k := kindOf pA pB κ x
      G.point pA pB (rowAt k x) (peSet k x).card = x := by
  obtain ⟨hs,ch⟩ := Finset.mem_filter.mp hc
  have sub := Finset.mem_powerset.mp hs
  let k := kindOf (a := a) (b := b) (c := c) pA pB κ
  have tag {x} (hx : x ∈ C) : HasKind pA pB κ x (k x) := kindOf_spec (sub hx)
  have nested {x y} (hx : x ∈ C) (hy : y ∈ C) (hxy : pLe x y = true) := coord_subsets adm (tag hx) (tag hy) hxy
  obtain ⟨A,hA⟩ := flag_for_image C poSet (fun x hx y hy => (ch x hx y hy).imp
    (fun h => (nested hx hy h).1) (fun h => (nested hy hx h).1))
  obtain ⟨B,hB⟩ := flag_for_image C noSet (fun x hx y hy => (ch x hx y hy).symm.imp
    (fun h => (nested hy hx h).2.1) (fun h => (nested hx hy h).2.1))
  obtain ⟨E,hE⟩ := flag_for_image C (fun x => peSet (k x) x) (fun x hx y hy => (ch x hx y hy).imp
    (fun h => (nested hx hy h).2.2) (fun h => (nested hy hx h).2.2))
  obtain ⟨s,hs⟩ := signs_for_image C poCoord WO.le readSign (fun i x hx y hy => (ch x hx y hy).imp
    (fun h => (projections h).1 i) (fun h => (projections h).1 i)) (by decide)
  obtain ⟨t,ht⟩ := signs_for_image C noCoord WO.le readSign (fun i x hx y hy => (ch x hx y hy).imp
    (fun h => (projections h).2.1 i) (fun h => (projections h).2.1 i)) (by decide)
  have cmp (i : Fin c) (x) (hx : x ∈ C) (y) (hy : y ∈ C) := (ch x hx y hy).imp
    (fun h => (projections h).2.2 i) (fun h => (projections h).2.2 i)
  obtain ⟨o,ho⟩ := signs_for_image C peCoord WE.le readO cmp (by decide)
  obtain ⟨hh,hhf⟩ := signs_for_image C peCoord WE.le readH cmp (by decide)
  obtain ⟨it,hit⟩ := signs_for_image C peCoord WE.le readItem cmp (by decide)
  let G : FamilyChart a b c := ⟨A,B,E,s,t,o,hh,it⟩
  refine ⟨G,?_⟩
  intro x hx
  have H := tag hx
  have cap : k x = 0 → pA = 1 := by
    intro eq; rw [eq] at H; exact adm.2.2.2.2.mp (show κ = true ∧ isCap x = true from H).1
  obtain ⟨rk,_,pc,nc⟩ := row_details (k x) _ _ adm cap (coord_sizes H)
    (by simpa using Finset.card_le_univ (poSet x)) (by simpa using Finset.card_le_univ (noSet x))
  change rowKind a pA (rowAt (k x) x) = k x at rk
  change G.point pA pB (rowAt (k x) x) (peSet (k x) x).card = x
  rw [FamilyChart.point,rk]
  obtain ⟨pa,nb,ec⟩ := allowed_coords H
  have ep : ∀ i, poCoord (G.vertex (k x) (A.atSize (pCount a pA (rowAt (k x) x)))
      (B.atSize (nCount a b pB (rowAt (k x) x))) (E.atSize (peSet (k x) x).card)) i = poCoord x i := by
    intro i
    apply readPO_write (k x) _ _ _ (pa i) _ (hs x hx i)
    intro eq
    rw [rowAt,pc eq,hA _ hx]
    simp [poSet]
  have en : ∀ i, noCoord (G.vertex (k x) (A.atSize (pCount a pA (rowAt (k x) x)))
      (B.atSize (nCount a b pB (rowAt (k x) x))) (E.atSize (peSet (k x) x).card)) i = noCoord x i := by
    intro i
    apply readNO_write (k x) _ _ _ (nb i) _ (ht x hx i)
    intro eq
    rw [rowAt,nc eq,hB _ hx]
    simp [noSet]
  have ee : ∀ i, peCoord (G.vertex (k x) (A.atSize (pCount a pA (rowAt (k x) x)))
      (B.atSize (nCount a b pB (rowAt (k x) x))) (E.atSize (peSet (k x) x).card)) i = peCoord x i := by
    intro i
    rw [hE x hx]
    change writePE _ _ _ _ (decide (i ∈ peSet _ _)) = _
    have eq : decide (i ∈ peSet (k x) x) = peMark (k x) (peCoord x i) := by
      cases h : peMark (k x) (peCoord x i) <;> simp [peSet,h]
    rw [eq]
    exact readPE_write _ _ _ _ _ (ec i) (ho x hx i) (hhf x hx i) (hit x hx i)
  have ext {v w : El a b c} (hp : poCoord v = poCoord w) (hn : noCoord v = noCoord w)
      (he : peCoord v = peCoord w) : v = w := by
    cases v; cases w; cases hp; cases hn; cases he; rfl
  exact ext (funext ep) (funext en) (funext ee)

/-- Interpolate a chain in a rectangle by a path visiting each successive sum. -/
private theorem rectangle_path {V : Type} (C : Finset V) (row col : V → ℕ) (R U : ℕ)
    (bounds : ∀ x ∈ C, row x ≤ R ∧ col x ≤ U)
    (cmp : ∀ x ∈ C, ∀ y ∈ C, (row x ≤ row y ∧ col x ≤ col y) ∨ (row y ≤ row x ∧ col y ≤ col x)) :
    ∃ f g : ℕ → ℕ, Monotone f ∧ Monotone g ∧ (∀ i ≤ R+U, f i ≤ R ∧ g i ≤ U ∧ f i+g i=i) ∧
      ∀ x ∈ C, f (row x + col x) = row x ∧ g (row x + col x) = col x := by
  let h (i : ℕ) (x : V) := min (row x) (i-col x)
  let f (i : ℕ) := max (i-U) (C.sup (h i))
  have bot (i) : i-U ≤ f i := le_max_left ..
  have term (i) {x} (hx : x ∈ C) : h i x ≤ f i := (Finset.le_sup hx).trans (le_max_right ..)
  have mono : Monotone f := by
    intro i j le
    apply max_le
    · exact (Nat.sub_le_sub_right le _).trans (bot j)
    · apply Finset.sup_le
      intro x hx
      exact (show h i x ≤ h j x by dsimp [h]; omega).trans (term j hx)
  have lip {i j} (le : i ≤ j) : f j ≤ f i + (j-i) := by
    apply max_le
    · have := bot i; omega
    · apply Finset.sup_le
      intro x hx
      have := term i hx
      dsimp [h] at *; omega
  have fit (x) (hx : x ∈ C) : f (row x + col x) = row x := by
    apply le_antisymm
    · apply max_le
      · have := (bounds x hx).2; omega
      · apply Finset.sup_le
        intro y hy
        rcases cmp x hx y hy with hxy | hyx <;> dsimp [h] <;> omega
    · simpa [h] using term (row x + col x) hx
  refine ⟨f,fun i => i-f i,mono,fun i j le => ?_,?_,?_⟩
  · change i-f i ≤ j-f j
    have := lip le; omega
  · intro i hi
    have fr : f i ≤ R := max_le (by omega) (Finset.sup_le fun x hx => (min_le_left ..).trans (bounds x hx).1)
    have fi : f i ≤ i := max_le (Nat.sub_le ..) (Finset.sup_le fun x _ => (min_le_right ..).trans (Nat.sub_le ..))
    have := bot i
    change f i ≤ R ∧ i-f i ≤ U ∧ f i+(i-f i)=i
    exact ⟨fr,by omega,by omega⟩
  · intro x hx
    simp [fit x hx]

theorem deltaP_pure (adm : Admissible a b pA pB κ) : F1.IsPure (DeltaP a b c pA pB κ) := by
  classical
  let d := a/2+b/2+c
  let R := a/2+b/2+2-pB
  let A := famP a b c pA pB κ
  let kind := @kindOf a b c pA pB κ
  let r (x : El a b c) := rowAt (kind x) x
  let u (x : El a b c) := (peSet (kind x) x).card
  intro C hfac
  simp only [F1.facets,Finset.mem_filter] at hfac
  obtain ⟨hc,hm⟩ := hfac
  obtain ⟨G,fit⟩ := chart_for_face adm hc
  obtain ⟨hs,ch⟩ := Finset.mem_filter.mp hc
  have sub := Finset.mem_powerset.mp hs
  have tag {x} (hx : x ∈ C) : HasKind pA pB κ x (kind x) := kindOf_spec (sub hx)
  have bounds (x) (hx : x ∈ C) : r x ≤ R ∧ u x ≤ c := by
    have cap (eq : kind x = 0) : pA = 1 := by
      have h := tag hx; rw [eq] at h; exact adm.2.2.2.2.mp (show κ = true ∧ isCap x = true from h).1
    exact ⟨(row_details (kind x) _ _ adm cap (coord_sizes (tag hx))
      (by simpa using Finset.card_le_univ (poSet x)) (by simpa using Finset.card_le_univ (noSet x))).2.1,
      by simpa [u] using Finset.card_le_univ (peSet (kind x) x)⟩
  have inc {x y} (hx : x ∈ C) (hy : y ∈ C) (hl : pLe x y = true) : r x ≤ r y ∧ u x ≤ u y :=
    ⟨row_le adm (tag hx) (tag hy) hl,Finset.card_le_card (coord_subsets adm (tag hx) (tag hy) hl).2.2⟩
  obtain ⟨f,g,mf,mg,rg,through⟩ := rectangle_path C r u R c bounds
    (fun x hx y hy => (ch x hx y hy).imp (inc hx hy) (inc hy hx))
  have hr : d+1 ≤ R+c := by
    have := adm.2.1
    dsimp [d,R]; omega
  let v (i : Fin (d+1)) := G.point pA pB (f (i.val+1)) (g (i.val+1))
  have vSpec (i : Fin (d+1)) :
      HasKind pA pB κ (v i) (rowKind a pA (f (i.val+1))) ∧ rankOf pA pB κ (v i) = i.val+1 := by
    have hi : i.val+1 ≤ d+1 := i.isLt
    obtain ⟨br,bu,e⟩ := rg (i.val+1) (hi.trans hr)
    obtain ⟨tk,rank⟩ := G.point_kind_rank adm br bu (by omega) (by rw [e]; exact hi)
    have hv : v i ∈ A := mem_famP_iff.mpr ⟨_,tk⟩
    have un := unique_kind adm hv
    have eq := ExistsUnique.unique un (kindOf_spec hv) tk
    exact ⟨tk,by unfold rankOf; rw [eq]; exact rank.trans e⟩
  have inj : Function.Injective v := by
    intro i j eq
    have e := congrArg (rankOf pA pB κ) eq
    rw [(vSpec i).2,(vSpec j).2] at e
    exact Fin.ext (by omega)
  let T := Finset.univ.image v
  have tf : T ∈ DeltaP a b c pA pB κ := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact mem_famP_iff.mpr ⟨_,(vSpec i).1⟩
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      have ordered (m n : Fin (d+1)) (le : m.val+1 ≤ n.val+1) : pLe (v m) (v n) = true :=
        G.point_order (mf le) (mg le) (rg _ (n.isLt.trans_le hr)).2.1
      exact (le_total (i.val+1) (j.val+1)).imp (ordered i j) (ordered j i)
  have extendC : C ⊆ T := by
    intro x hx
    have boundsX := familyRank_bounds adm (tag hx)
    rw [← row_and_marks] at boundsX
    change 1 ≤ r x+u x ∧ r x+u x ≤ d+1 at boundsX
    let i : Fin (d+1) := ⟨r x+u x-1,by omega⟩
    have ei : i.val+1 = r x+u x := by dsimp [i]; omega
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    obtain ⟨ef,eg⟩ := through x hx
    change G.point pA pB (f (i.val+1)) (g (i.val+1)) = x
    rw [ei,ef,eg]; exact fit x hx
  have eq := hm T tf extendC
  have card : T.card = d+1 := by simp [T,Finset.card_image_of_injective _ inj]
  rw [eq,card,deltaP_dim adm]
  dsimp [d]; omega

abbrev coordinateBounds (A : Finset (El a b c)) (lo hi : Option (El a b c)) :=
  @properBounds _ (coordinateOrder a b c) A lo hi

def booleanEndpoints (κ : Bool) (lo hi : Option (El a b c)) : Prop :=
  (∃ x y, lo = some x ∧ hi = some y ∧ isD x = true ∧ isD y = true) ∨
    (κ = true ∧ ∃ y, hi = some y ∧ isCap y = true)

/-- The Boolean cases and
all intervals of dimension at most zero have already been discharged. -/
theorem deltaP_CM_of_remaining (adm : Admissible a b pA pB κ)
    (H : ∀ lo hi, coordinateBounds (famP a b c pA pB κ) lo hi →
      ¬ booleanEndpoints κ lo hi →
      let K := coordComplex (coordRange (famP a b c pA pB κ) lo hi)
      0 < F1.dim K → F11.LowerVanishing K) : F1.IsCM (DeltaP a b c pA pB κ) := by
  classical
  rw [deltaP_orderComplex]
  apply @cm_of_open_ranges _ (coordinateOrder a b c) _ (Classical.decRel _) (inferInstance : LinearOrder (El a b c))
  intro lo hi bounds
  let K := coordComplex (coordRange (famP a b c pA pB κ) lo hi)
  change F11.LowerVanishing K
  by_cases pos : 0 < F1.dim K
  · by_cases known : booleanEndpoints κ lo hi
    · rcases known with ⟨x,y,rfl,rfl,dx,dy⟩ | ⟨rfl,y,rfl,cy⟩
      · have xy := bounds.2.2 x rfl y rfl
        change pLe x y = true ∧ ¬ pLe y x = true at xy
        have ne : x ≠ y := by rintro rfl; exact xy.2 xy.1
        exact lower_from_cm (D_interval_CMdim dx dy xy.1 ne pA pB κ).2.1
      · cases lo with
        | none => exact lower_from_cm (lower_cap_CMdim cy pA pB).2.1
        | some x =>
          have xy := bounds.2.2 x rfl y rfl
          change pLe x y = true ∧ ¬ pLe y x = true at xy
          have ne : x ≠ y := by rintro rfl; exact xy.2 xy.1
          have hx := kindOf_spec (bounds.1 x rfl)
          have hy : HasKind pA pB true y 0 := ⟨rfl,cy⟩
          obtain eq : kindOf pA pB true x = 0 := Fin.le_zero_iff.mp (kinds_mono adm hx hy xy.1)
          rw [eq] at hx
          exact lower_from_cm (cap_interval_CMdim hx.2 cy xy.1 ne pA pB).2.1
    · exact H lo hi bounds known pos
  · exact lower_from_cm (cm_small (@orderComplex_isComplex _ (coordinateOrder a b c) _) (le_of_not_gt pos))

private theorem chain_rank_inj {V : Type} [PartialOrder V] {A C : Finset V} {r : V → ℕ}
    (strict : ∀ x ∈ A, ∀ y ∈ A, x < y → r x < r y) (hc : C ∈ orderComplex A) : Set.InjOn r (C : Set V) := by
  obtain ⟨hs,hch⟩ := mem_orderComplex.mp hc
  intro x hx y hy eq
  by_contra ne
  rcases hch x hx y hy with le | le
  · exact (ne_of_lt (strict x (hs hx) y (hs hy) (lt_of_le_of_ne le ne))) eq
  · exact (ne_of_lt (strict y (hs hy) x (hs hx) (lt_of_le_of_ne le (Ne.symm ne)))) eq.symm

private theorem fill_ranks {V : Type} [PartialOrder V] (ord : LinearOrder V) (A : Finset V) (r : V → ℕ) (n : ℕ)
    (pure : @F1.IsPure V ord (orderComplex A)) (dim : F1.dim (orderComplex A) = (n : ℤ)-1)
    (bounds : ∀ x ∈ A, 1 ≤ r x ∧ r x ≤ n)
    (strict : ∀ x ∈ A, ∀ y ∈ A, x < y → r x < r y) {C : Finset V} (hc : C ∈ orderComplex A) :
    ∃ F ∈ orderComplex A, C ⊆ F ∧ F.image r = Finset.Icc 1 n := by
  classical
  let K := orderComplex A
  let B := K.filter (C ⊆ ·)
  obtain ⟨F,hF,hm⟩ := B.exists_max_image Finset.card ⟨C,Finset.mem_filter.mpr ⟨hc,Finset.Subset.rfl⟩⟩
  obtain ⟨hf,hCF⟩ := Finset.mem_filter.mp hF
  have facet : F ∈ @F1.facets V ord K := by
    simp only [F1.facets,Finset.mem_filter]
    exact ⟨hf,fun T ht sub => Finset.eq_of_subset_of_card_le sub (hm T (Finset.mem_filter.mpr ⟨ht,hCF.trans sub⟩))⟩
  have sz := (pure F facet).trans dim
  refine ⟨F,hf,hCF,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr (bounds x ((mem_orderComplex.mp hf).1 hx))
  · rw [Finset.card_image_of_injOn (chain_rank_inj strict hf),Nat.card_Icc]; omega

private theorem pure_dim_of_sized {V : Type} [LinearOrder V] {K : Finset (Finset V)} {d : ℤ}
    (ne : K.Nonempty) (sz : Sized K d) : F1.IsPure K ∧ F1.dim K = d := by
  classical
  obtain ⟨F,hF,hm⟩ := K.exists_max_image Finset.card ne
  obtain ⟨T,hT,hFT,e⟩ := sz F hF
  have eq := Finset.eq_of_subset_of_card_le hFT (hm T hT)
  have ed : F1.dim K = d := by
    rw [F1.dim,le_antisymm (Finset.sup_le hm) (Finset.le_sup hF),eq,e]
  refine ⟨fun C hc => ?_,ed⟩
  simp only [F1.facets,Finset.mem_filter] at hc
  obtain ⟨F,hF,sub,hr⟩ := sz C hc.1
  rw [hc.2 _ hF sub,ed,hr]

private def lowerRank {V : Type} (r : V → ℕ) (lo : Option V) := (lo.map r).getD 0
private def upperRank {V : Type} (r : V → ℕ) (n : ℕ) (hi : Option V) := (hi.map r).getD (n+1)

/-- Every maximal chain of a proper open interval realizes all the intervening ranks. -/
private theorem graded_range {V : Type} [PartialOrder V] [DecidableEq V]
    (ord : LinearOrder V) (A : Finset V) (r : V → ℕ) (n : ℕ)
    (pure : @F1.IsPure V ord (orderComplex A)) (dim : F1.dim (orderComplex A) = (n : ℤ)-1)
    (bounds : ∀ x ∈ A, 1 ≤ r x ∧ r x ≤ n)
    (strict : ∀ x ∈ A, ∀ y ∈ A, x < y → r x < r y)
    {lo hi : Option V} (ends : properBounds A lo hi) :
    @F1.IsPure V ord (orderComplex (openRange A lo hi)) ∧
      F1.dim (orderComplex (openRange A lo hi)) = (upperRank r n hi : ℤ) - (lowerRank r lo : ℤ) - 2 := by
  classical
  let l := lowerRank r lo
  let h := upperRank r n hi
  have lh : l < h := by
    cases lo with
    | none =>
      cases hi with
      | none => exact Nat.zero_lt_succ _
      | some y => exact (bounds _ (ends.2.1 y rfl)).1
    | some x =>
      cases hi with
      | none => exact Nat.lt_succ_of_le (bounds _ (ends.1 x rfl)).2
      | some y => exact strict _ (ends.1 x rfl) _ (ends.2.1 y rfl) (ends.2.2 x rfl y rfl)
  have cap : h ≤ n+1 := by
    cases hi with
    | none => exact le_rfl
    | some y => exact (bounds _ (ends.2.1 y rfl)).2.trans (Nat.le_succ _)
  let I := openRange A lo hi
  apply @pure_dim_of_sized _ ord _ _ ⟨∅,(orderComplex_isComplex I).1⟩
  intro C hc
  obtain ⟨hs,hch⟩ := mem_orderComplex.mp hc
  have mem {x} (hx : x ∈ C) := mem_openRange.mp (hs hx)
  let F0 := C ∪ A.filter (fun x => x ∈ lo ∨ x ∈ hi)
  have F0_mem {x} : x ∈ F0 ↔ x ∈ C ∨ x ∈ lo ∨ x ∈ hi := by
    simp only [F0,Finset.mem_union,Finset.mem_filter]
    constructor
    · exact fun hh => hh.imp_right And.right
    · rintro (hc | hl | hu)
      · exact Or.inl hc
      · exact Or.inr ⟨ends.1 _ hl,Or.inl hl⟩
      · exact Or.inr ⟨ends.2.1 _ hu,Or.inr hu⟩
  have F0face : F0 ∈ orderComplex A := by
    apply mem_orderComplex.mpr
    constructor
    · intro x hx; rcases F0_mem.mp hx with hc | hl | hu
      · exact (mem hc).1
      · exact ends.1 _ hl
      · exact ends.2.1 _ hu
    · intro x hx y hy
      rcases F0_mem.mp hx with xc | xl | xu <;> rcases F0_mem.mp hy with yc | yl | yu
      · exact hch x xc y yc
      · exact Or.inr ((mem xc).2.1 y yl).le
      · exact Or.inl ((mem xc).2.2 y yu).le
      · exact Or.inl ((mem yc).2.1 x xl).le
      · cases lo <;> simp_all [Option.mem_some_iff]
      · exact Or.inl (ends.2.2 x xl y yu).le
      · exact Or.inr ((mem yc).2.2 x xu).le
      · exact Or.inr (ends.2.2 y yl x xu).le
      · cases hi <;> simp_all [Option.mem_some_iff]
  obtain ⟨F,hF,h0,Fall⟩ := fill_ranks ord A r n pure dim bounds strict F0face
  obtain ⟨Fsub,Fcmp⟩ := mem_orderComplex.mp hF
  have cuts (x) (hx : x ∈ F) : x ∈ I ↔ l < r x ∧ r x < h := by
    simp only [I,mem_openRange, Fsub hx,true_and]
    constructor
    · rintro ⟨lo_lt,lt_hi⟩
      constructor
      · cases lo with
        | none => exact (bounds _ (Fsub hx)).1
        | some z => exact strict _ (ends.1 z rfl) _ (Fsub hx) (lo_lt z rfl)
      · cases hi with
        | none => exact Nat.lt_succ_of_le (bounds _ (Fsub hx)).2
        | some z => exact strict _ (Fsub hx) _ (ends.2.1 z rfl) (lt_hi z rfl)
    · rintro ⟨lb,ub⟩
      have between {u v} (hu : u ∈ F) (hv : v ∈ F) (less : r u < r v) : u < v := by
        rcases Fcmp u hu v hv with h | h
        · exact lt_of_le_of_ne h (fun e => less.ne (congrArg r e))
        · rcases eq_or_lt_of_le h with eq | lt
          · exact (less.ne (congrArg r eq.symm)).elim
          · exact (less.asymm (strict _ (Fsub hv) _ (Fsub hu) lt)).elim
      constructor
      · intro z hz
        have hzF := h0 (F0_mem.mpr (Or.inr (Or.inl hz)))
        cases lo with
        | none => contradiction
        | some t => obtain rfl : t = z := Option.mem_some_iff.mp hz; exact between hzF hx lb
      · intro z hz
        have hzF := h0 (F0_mem.mpr (Or.inr (Or.inr hz)))
        cases hi with
        | none => contradiction
        | some t => obtain rfl : t = z := Option.mem_some_iff.mp hz; exact between hx hzF ub
  let T := F.filter (· ∈ I)
  have Tface : T ∈ orderComplex I := mem_orderComplex.mpr ⟨fun _ ht => (Finset.mem_filter.mp ht).2,
    fun x hx y hy => Fcmp x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1⟩
  have Trank : T.image r = Finset.Ioo l h := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hF,hI⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Ioo.mpr ((cuts x hF).mp hI)
    · intro hj
      obtain ⟨lb,ub⟩ := Finset.mem_Ioo.mp hj
      have hjF : j ∈ F.image r := by rw [Fall]; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hjF
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,(cuts x hx).mpr ⟨lb,ub⟩⟩,rfl⟩
  have hiT : Set.InjOn r (T : Set V) := (chain_rank_inj strict hF).mono (Finset.filter_subset _ _)
  have size := congrArg Finset.card Trank
  rw [Finset.card_image_of_injOn hiT,Nat.card_Ioo] at size
  exact ⟨T,Tface,fun x hx => Finset.mem_filter.mpr ⟨h0 (F0_mem.mpr (Or.inl hx)),hs hx⟩,by
    change (T.card : ℤ)-1 = (h : ℤ)-(l : ℤ)-2; omega⟩

/-- Grading of every proper open interval of the augmented family, including intervals
whose order complex consists only of the empty face. Missing endpoints have ranks 0 and d+2. -/
theorem coordinate_range_grade (adm : Admissible a b pA pB κ)
    {lo hi : Option (El a b c)} (ends : coordinateBounds (famP a b c pA pB κ) lo hi) :
    let K := coordComplex (coordRange (famP a b c pA pB κ) lo hi)
    let r := @rankOf a b c pA pB κ
    F1.IsPure K ∧ F1.dim K = (((hi.map r).getD (a/2+b/2+c+2) : ℕ) : ℤ) -
      (((lo.map r).getD 0 : ℕ) : ℤ) - 2 := by
  let r := @rankOf a b c pA pB κ
  let n := a/2+b/2+c+1
  let A := famP a b c pA pB κ
  have pure := deltaP_pure (c := c) adm
  have dim := deltaP_dim (c := c) adm
  rw [deltaP_orderComplex] at pure dim
  have hd : F1.dim (coordComplex A) = (n : ℤ)-1 := by
    change F1.dim (coordComplex A) = _ at dim; dsimp [n]; omega
  apply @graded_range _ (coordinateOrder a b c) _ (inferInstance : LinearOrder (El a b c)) A r n pure hd
  · exact fun _ hx => familyRank_bounds adm (kindOf_spec hx)
  · intro x hx y hy h
    change pLe x y = true ∧ ¬ pLe y x = true at h
    exact familyRank_strict adm (kindOf_spec hx) (kindOf_spec hy) h.1 (by rintro rfl; exact h.2 h.1)
  · exact ends

/-- A matching on the chains of one open interval supplies its lower-homology input.
The required terminal chain length is the difference of the endpoint ranks minus one. -/
theorem range_vanishing_of_parts (adm : Admissible a b pA pB κ)
    {lo hi : Option (El a b c)} (ends : coordinateBounds (famP a b c pA pB κ) lo hi)
    (M : let r := @rankOf a b c pA pB κ
      let K := coordComplex (coordRange (famP a b c pA pB κ) lo hi)
      @Parts (El a b c) (inferInstance : LinearOrder (El a b c)).toDecidableEq (fun C => C ∈ K)
        ((hi.map r).getD (a/2+b/2+c+2) - (lo.map r).getD 0 - 1)) :
    F11.LowerVanishing (coordComplex (coordRange (famP a b c pA pB κ) lo hi)) := by
  intro i hi'
  have eq := (coordinate_range_grade adm ends).2
  rw [eq] at hi'
  apply @Parts.vanish _ _ _ (inferInstance : LinearOrder (El a b c)) _
    (@orderComplex_isComplex _ (coordinateOrder a b c) _) M i
  omega

/- Coordinate deletion for principal open filters at a left label and open ideals at a T-label. -/
namespace Residual

inductive Side | cap | front | rear deriving DecidableEq

def Side.tag : Side → Fin 4 | .cap => 0 | .front => 1 | .rear => 3

def Side.compare {X : Type} (s : Side) (r : X → X → Bool) (x y : X) : Bool :=
  if s = .rear then r y x else r x y

def Side.permits (s : Side) (k : Fin 4) : Bool := !(s == .front && k == 0)

def Side.pa (s : Side) (p : ℕ) := if s = .front then 0 else p
def Side.pb (s : Side) (p : ℕ) := if s = .rear then 0 else p
def Side.caps (s : Side) (κ : Bool) := if s = .front then false else κ

def Shape (k : Fin 4) (v : El a b c) : Prop :=
  (∀ i, poOK k (poCoord v i) = true) ∧ (∀ i, noOK k (noCoord v i) = true) ∧ (∀ i, peOK k (peCoord v i) = true)

private theorem kind_iff {k : Fin 4} {v : El a b c} :
    HasKind pA pB κ v k ↔ Shape k v ∧ rowValid k pA pB κ (poSet v).card (noSet v).card (peSet k v).card c := by
  constructor
  · intro h
    refine ⟨allowed_coords h,?_⟩
    have hp := mark_pos h
    have sz := coord_sizes h
    fin_cases k
    · exact ⟨(show κ = true ∧ isCap v = true from h).1,hp.1 rfl⟩
    · exact ⟨sz.1,hp.2.1 rfl⟩
    · trivial
    · exact ⟨sz.2,hp.2.2 rfl⟩
  · rcases v with ⟨p,n,e⟩
    rintro ⟨⟨hp,hn,he⟩,live⟩
    fin_cases k
    · change κ = true ∧ 0 < _ at live
      obtain ⟨i,hi⟩ := Finset.card_pos.mp live.2
      refine ⟨live.1,?_⟩
      simp only [isCap,Bool.and_eq_true]
      exact ⟨⟨⟨decide_eq_true (fun j => of_decide_eq_true (hp j)),
        decide_eq_true (fun j => of_decide_eq_true (hn j))⟩,decide_eq_true (fun j => of_decide_eq_true (he j))⟩,
        decide_eq_true ⟨i,of_decide_eq_true (Finset.mem_filter.mp hi).2⟩⟩
    · change _ % 2 = pA ∧ (_ ∨ _) at live
      refine mkF (fun j => of_decide_eq_true (hp j)) live.1 (fun j => of_decide_eq_true (hn j))
        (fun j => of_decide_eq_true (he j)) ?_
      rintro ⟨pz,eb⟩
      rcases live.2 with h | h
      · obtain ⟨i,hi⟩ := Finset.card_pos.mp h; exact (Finset.mem_filter.mp hi).2 (pz i)
      · obtain ⟨i,hi⟩ := Finset.card_pos.mp h
        obtain ⟨t,ht⟩ := of_decide_eq_true ((Finset.mem_filter.mp hi).2 :
          decide (∃ t, e i = .o t) = true)
        change e i = .o t at ht
        rw [eb i] at ht; cases ht
    · change isD _ = true
      simp only [isD,Bool.and_eq_true]
      exact ⟨⟨decide_eq_true (fun j => of_decide_eq_true (hp j)),decide_eq_true (fun j => of_decide_eq_true (hn j))⟩,
        decide_eq_true (fun j => of_decide_eq_true (he j))⟩
    · change _ % 2 = pB ∧ (_ ∨ _) at live
      refine mkT (fun j => of_decide_eq_true (hp j)) (fun j => of_decide_eq_true (hn j)) live.1
        (fun j => of_decide_eq_true (he j)) ?_
      rintro ⟨nt,et⟩
      rcases live.2 with h | h
      · obtain ⟨i,hi⟩ := Finset.card_pos.mp h; exact (Finset.mem_filter.mp hi).2 (nt i)
      · have un : peSet 3 (El.mk p n e) = Finset.univ := by
          ext i; simp [peSet,peCoord,peMark,et]
        simp [un] at h

def pull {X : Type} {n : ℕ} (S : Finset (Fin n)) (f : Fin n → X) (i : Fin S.card) : X :=
  f ((S.orderIsoOfFin rfl i).val)

noncomputable def fill {X : Type} {n : ℕ} (S : Finset (Fin n)) (fixed : Fin n → X)
    (f : Fin S.card → X) (i : Fin n) : X :=
  if h : i ∈ S then f ((S.orderIsoOfFin rfl).symm ⟨i,h⟩) else fixed i

private theorem pull_fill {X : Type} {n : ℕ} (S : Finset (Fin n)) (fixed : Fin n → X) (f : Fin S.card → X) :
    pull S (fill S fixed f) = f := by
  funext i
  unfold pull fill
  rw [dif_pos (S.orderIsoOfFin rfl i).property]
  exact congrArg f ((S.orderIsoOfFin rfl).symm_apply_apply i)

private theorem fill_pull {X : Type} {n : ℕ} (S : Finset (Fin n)) (fixed f : Fin n → X)
    (off : ∀ i ∉ S, f i = fixed i) : fill S fixed (pull S f) = f := by
  funext i; by_cases h : i ∈ S <;> simp [fill,pull,h,off]

private theorem fill_pred {X : Type} {n : ℕ} {S : Finset (Fin n)} {fixed : Fin n → X} {f : Fin S.card → X}
    (P : Fin n → X → Prop) (outside : ∀ i ∉ S, P i (fixed i))
    (inside : ∀ i, P (S.orderIsoOfFin rfl i).val (f i)) : ∀ i, P i (fill S fixed f i) := by
  intro i; by_cases h : i ∈ S
  · simpa [fill,h] using inside ((S.orderIsoOfFin rfl).symm ⟨i,h⟩)
  · simpa [fill,h] using outside i h

theorem fill_rel {X : Type} {n : ℕ} {S : Finset (Fin n)} {fx fy : Fin n → X} {x y : Fin S.card → X}
    (P : X → X → Prop) (off : ∀ i ∉ S, P (fx i) (fy i)) (on : ∀ i, P (x i) (y i)) :
    ∀ i, P (fill S fx x i) (fill S fy y i) := by
  intro i; by_cases h : i ∈ S <;> simp only [fill,h,dif_pos,dif_neg]
  · exact on _
  · exact off _ h

def count {X : Type} {n : ℕ} (P : X → Bool) (f : Fin n → X) :=
  (Finset.univ.filter (fun i => P (f i) = true)).card

private theorem count_split {X : Type} {n : ℕ} (S : Finset (Fin n)) (P : X → Bool) (f : Fin n → X) (hot : Bool)
    (off : ∀ i ∉ S, P (f i) = hot) :
    count P f = count P (pull S f) + (if hot then n-S.card else 0) := by
  classical
  let Z := (Finset.univ : Finset (Fin n)).filter fun i => P (f i) = true
  have eq : (Z.filter (· ∈ S)).card = count P (pull S f) := by
    symm
    apply Finset.card_bij (fun i _ => (S.orderIsoOfFin rfl i).val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,
        (S.orderIsoOfFin rfl i).property⟩
    · intro i _ j _ h
      exact (S.orderIsoOfFin rfl).injective (Subtype.ext h)
    · intro i hi
      obtain ⟨hz,hS⟩ := Finset.mem_filter.mp hi
      refine ⟨(S.orderIsoOfFin rfl).symm ⟨i,hS⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simp⟩
      simpa [pull] using (Finset.mem_filter.mp hz).2
  have hsum := Finset.card_filter_add_card_filter_not (s := Z) (· ∈ S)
  rw [eq] at hsum
  change Z.card = _
  cases hot
  · have empty : Z.filter (· ∉ S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hz,hS⟩ := Finset.mem_filter.mp hi
      have p := (Finset.mem_filter.mp hz).2
      rw [off i hS] at p; contradiction
    simpa [empty] using hsum.symm
  · have compl : Z.filter (· ∉ S) = Sᶜ := by
      ext i; by_cases h : i ∈ S <;> simp [Z,h,off]
    simpa only [compl, Finset.card_compl, Fintype.card_fin,ite_true,Bool.true_eq] using hsum.symm

private def keepP (s : Side) (v : WO) := decide (s ≠ .front ∨ v = .z)
private def keepN (s : Side) (v : WO) := decide (s ≠ .rear ∨ v = .T)
private def keepE (s : Side) (v : WE) := decide (v = if s = .rear then .top else .bot)

private def fixedP (k : Fin 4) (v : WO) := if k = 3 then WO.T else v
private def fixedN (k : Fin 4) (v : WO) := if k ≤ 1 then WO.z else v
private def fixedE (s : Side) (k : Fin 4) (v : WE) : WE :=
  if s = .rear then (if k ≤ 1 then .bot else v) else if k = 3 then .top else
    match v with
    | .i o h => if k = 0 then .i o h else .o o
    | v => v

/-- The six coordinate tests used by restriction and extension. -/
structure Slot (X : Type) where
  le : X → X → Bool
  ok : Fin 4 → X → Bool
  keep : Side → X → Bool
  fixed : Side → Fin 4 → X → X

private def poSlot : Slot WO := ⟨WO.le,poOK,keepP,fun _ => fixedP⟩
private def noSlot : Slot WO := ⟨WO.le,noOK,keepN,fun _ => fixedN⟩
private def peSlot : Slot WE := ⟨WE.le,peOK,keepE,fixedE⟩

private structure SlotLaws {X : Type} (q : Slot X) : Prop where
  unique : ∀ s k e v, s.permits k → q.ok s.tag e → q.ok k v → s.compare q.le e v →
    q.keep s e = false → v = q.fixed s k e
  valid : ∀ s k e, s.permits k → q.ok s.tag e → q.keep s e = false → q.ok k (q.fixed s k e)
  boundOff : ∀ s k e, s.permits k → q.ok s.tag e → q.keep s e = false → s.compare q.le e (q.fixed s k e)
  boundOn : ∀ s k e v, s.permits k → q.ok s.tag e → q.keep s e → q.ok k v → s.compare q.le e v
  mono : ∀ s k j e, s.permits k → s.permits j → k ≤ j → q.ok s.tag e → q.keep s e = false →
    q.le (q.fixed s k e) (q.fixed s j e)

private theorem po_laws : SlotLaws poSlot := by
  constructor <;> intro s k <;> cases s <;> fin_cases k <;> first | decide | (intro j; fin_cases j <;> decide)
private theorem no_laws : SlotLaws noSlot := by
  constructor <;> intro s k <;> cases s <;> fin_cases k <;> first | decide | (intro j; fin_cases j <;> decide)
private theorem pe_laws : SlotLaws peSlot := by
  constructor <;> intro s k <;> cases s <;> fin_cases k <;> first | decide | (intro j; fin_cases j <;> decide)

def kept {X : Type} (q : Slot X) (s : Side) {n : ℕ} (f : Fin n → X) :=
  Finset.univ.filter fun i => q.keep s (f i) = true

private theorem kept_ok {X : Type} (q : Slot X) (s : Side) {n : ℕ} (e : Fin n → X) {i : Fin n} :
    i ∈ kept q s e ↔ q.keep s (e i) = true := by simp [kept]

private theorem restore_source {X : Type} {q : Slot X} (laws : SlotLaws q) {s : Side} {k : Fin 4}
    {n : ℕ} (e v : Fin n → X) (kp : s.permits k) (he : ∀ i, q.ok s.tag (e i))
    (hv : ∀ i, q.ok k (v i)) (hl : ∀ i, s.compare q.le (e i) (v i)) :
    fill (kept q s e) (fun i => q.fixed s k (e i)) (pull (kept q s e) v) = v := by
  apply fill_pull
  intro i hi
  exact laws.unique s k _ _ kp (he i) (hv i) (hl i) (Bool.eq_false_iff.mpr (fun h => hi ((kept_ok ..).mpr h)))

private theorem restore_valid {X : Type} {q : Slot X} (laws : SlotLaws q) {s : Side} {k : Fin 4}
    {n : ℕ} (e : Fin n → X) (v : Fin (kept q s e).card → X) (kp : s.permits k)
    (he : ∀ i, q.ok s.tag (e i)) (hv : ∀ i, q.ok k (v i)) :
    ∀ i, q.ok k (fill (kept q s e) (fun i => q.fixed s k (e i)) v i) := by
  apply fill_pred (fun _ w => q.ok k w = true) _ hv
  intro i hi
  exact laws.valid _ _ _ kp (he i) (Bool.eq_false_iff.mpr (fun h => hi ((kept_ok ..).mpr h)))

private theorem restore_bound {X : Type} {q : Slot X} (laws : SlotLaws q) {s : Side} {k : Fin 4}
    {n : ℕ} (e : Fin n → X) (v : Fin (kept q s e).card → X) (kp : s.permits k)
    (he : ∀ i, q.ok s.tag (e i)) (hv : ∀ i, q.ok k (v i)) :
    ∀ i, s.compare q.le (e i) (fill (kept q s e) (fun i => q.fixed s k (e i)) v i) := by
  apply fill_pred (fun i w => s.compare q.le (e i) w = true)
  · intro i hi
    exact laws.boundOff _ _ _ kp (he i) (Bool.eq_false_iff.mpr (fun h => hi ((kept_ok ..).mpr h)))
  · intro i
    exact laws.boundOn _ _ _ _ kp (he _) ((kept_ok ..).mp ((kept q s e).orderIsoOfFin rfl i).property) (hv i)

private theorem restore_mono {X : Type} {q : Slot X} (laws : SlotLaws q) {s : Side} {k j : Fin 4}
    {n : ℕ} (e : Fin n → X) (v w : Fin (kept q s e).card → X) (kp : s.permits k) (jp : s.permits j)
    (kj : k ≤ j) (he : ∀ i, q.ok s.tag (e i)) (rel : ∀ i, q.le (v i) (w i)) :
    ∀ i, q.le (fill (kept q s e) (fun i => q.fixed s k (e i)) v i)
      (fill (kept q s e) (fun i => q.fixed s j (e i)) w i) := by
  apply fill_rel (fun a b => q.le a b = true) _ rel
  intro i hi
  exact laws.mono _ _ _ _ kp jp kj (he i) (Bool.eq_false_iff.mpr (fun h => hi ((kept_ok ..).mpr h)))

def ps (s : Side) (x : El a b c) := kept poSlot s (poCoord x)
def ns (s : Side) (x : El a b c) := kept noSlot s (noCoord x)
def es (s : Side) (x : El a b c) := kept peSlot s (peCoord x)

abbrev ResidualEl (s : Side) (x : El a b c) := El (ps s x).card (ns s x).card (es s x).card

def project (s : Side) (x v : El a b c) : ResidualEl s x :=
  .mk (pull (ps s x) (poCoord v)) (pull (ns s x) (noCoord v)) (pull (es s x) (peCoord v))

noncomputable def extend (s : Side) (x : El a b c) (k : Fin 4) (v : ResidualEl s x) : El a b c :=
  .mk (fill (ps s x) (fun i => fixedP k (poCoord x i)) (poCoord v))
    (fill (ns s x) (fun i => fixedN k (noCoord x i)) (noCoord v))
    (fill (es s x) (fun i => fixedE s k (peCoord x i)) (peCoord v))

private theorem coord_ext {v w : El a b c} (hp : poCoord v = poCoord w) (hn : noCoord v = noCoord w)
    (he : peCoord v = peCoord w) : v = w := by cases v; cases w; cases hp; cases hn; cases he; rfl

private theorem proj_extend (s : Side) (x : El a b c) (k : Fin 4) (v : ResidualEl s x) :
    project s x (extend s x k v) = v :=
  by cases v; simp only [project,extend,poCoord,noCoord,peCoord,pull_fill]

private theorem project_mono (s : Side) (x : El a b c) {v w} (h : pLe v w = true) :
    pLe (project s x v) (project s x w) = true := by
  obtain ⟨hp,hn,he⟩ := projections h
  exact pLe_mk.mpr ⟨fun i => hp _,fun i => hn _,fun i => he _⟩

private theorem project_shape (s : Side) (x : El a b c) {v k} (h : Shape k v) : Shape k (project s x v) :=
  ⟨fun _ => h.1 _,fun _ => h.2.1 _,fun _ => h.2.2 _⟩

private theorem sided_iff (s : Side) (x v : El a b c) : s.compare pLe x v ↔
    (∀ i, s.compare WO.le (poCoord x i) (poCoord v i)) ∧ (∀ i, s.compare WO.le (noCoord x i) (noCoord v i)) ∧
    (∀ i, s.compare WE.le (peCoord x i) (peCoord v i)) := by
  cases x; cases v; cases s <;> exact pLe_mk

private theorem extend_proj {s : Side} {x v : El a b c} {k : Fin 4} (kp : s.permits k)
    (hx : Shape s.tag x) (hv : Shape k v) (hl : s.compare pLe x v) : extend s x k (project s x v) = v := by
  obtain ⟨lp,ln,le⟩ := (sided_iff ..).mp hl
  exact coord_ext (restore_source po_laws _ _ kp hx.1 hv.1 lp) (restore_source no_laws _ _ kp hx.2.1 hv.2.1 ln)
    (restore_source pe_laws _ _ kp hx.2.2 hv.2.2 le)

private theorem extend_shape {s : Side} {x : El a b c} {v : ResidualEl s x} {k : Fin 4} (kp : s.permits k)
    (hx : Shape s.tag x) (hv : Shape k v) : Shape k (extend s x k v) :=
  ⟨restore_valid po_laws _ _ kp hx.1 hv.1,restore_valid no_laws _ _ kp hx.2.1 hv.2.1,
    restore_valid pe_laws _ _ kp hx.2.2 hv.2.2⟩

private theorem extend_bounds {s : Side} {x : El a b c} {v : ResidualEl s x} {k : Fin 4} (kp : s.permits k)
    (hx : Shape s.tag x) (hv : Shape k v) : s.compare pLe x (extend s x k v) :=
  (sided_iff ..).mpr ⟨restore_bound po_laws _ _ kp hx.1 hv.1,restore_bound no_laws _ _ kp hx.2.1 hv.2.1,
    restore_bound pe_laws _ _ kp hx.2.2 hv.2.2⟩

private theorem extend_order {s : Side} {x : El a b c} {v w : ResidualEl s x} {k j : Fin 4}
    (kp : s.permits k) (jp : s.permits j) (kj : k ≤ j) (hx : Shape s.tag x) (hl : pLe v w) :
    pLe (extend s x k v) (extend s x j w) :=
  pLe_mk.mpr ⟨restore_mono po_laws _ _ _ kp jp kj hx.1 (projections hl).1,
    restore_mono no_laws _ _ _ kp jp kj hx.2.1 (projections hl).2.1,
    restore_mono pe_laws _ _ _ kp jp kj hx.2.2 (projections hl).2.2⟩

private def poBit (v : WO) := decide (v ≠ .z)
private def noBit (v : WO) := decide (v ≠ .T)

private theorem projected_counts {s : Side} {x v : El a b c} {k : Fin 4}
    (kp : s.permits k) (hx : Shape s.tag x) (hv : Shape k v) (hl : s.compare pLe x v) :
    let w := project s x v
    (poSet v).card = (poSet w).card + (a-(ps s x).card) ∧
    (noSet v).card = (noSet w).card + (b-(ns s x).card) ∧
    (peSet k v).card = (peSet k w).card + (if s = .rear then 0 else c-(es s x).card) := by
  obtain ⟨lp,ln,le⟩ := (sided_iff ..).mp hl
  have pLaw (s : Side) (k : Fin 4) : ∀ z v : WO, s.permits k → poOK s.tag z → poOK k v →
      s.compare WO.le z v → keepP s z = false → poBit v = true := by cases s <;> fin_cases k <;> decide
  have nLaw (s : Side) (k : Fin 4) : ∀ z v : WO, s.permits k → noOK s.tag z → noOK k v →
      s.compare WO.le z v → keepN s z = false → noBit v = true := by cases s <;> fin_cases k <;> decide
  have eLaw (s : Side) (k : Fin 4) : ∀ z v : WE, s.permits k → peOK s.tag z → peOK k v →
      s.compare WE.le z v → keepE s z = false → peMark k v = decide (s ≠ .rear) := by
    cases s <;> fin_cases k <;> decide
  have pp := count_split (ps s x) poBit (poCoord v) true (fun i hn => pLaw s k _ _ kp (hx.1 i) (hv.1 i) (lp i)
    (Bool.eq_false_iff.mpr fun h => hn ((kept_ok poSlot s _).mpr h)))
  have nn := count_split (ns s x) noBit (noCoord v) true (fun i hn => nLaw s k _ _ kp (hx.2.1 i) (hv.2.1 i) (ln i)
    (Bool.eq_false_iff.mpr fun h => hn ((kept_ok noSlot s _).mpr h)))
  have ee := count_split (es s x) (peMark k) (peCoord v) (decide (s ≠ .rear)) (fun i hn =>
    eLaw s k _ _ kp (hx.2.2 i) (hv.2.2 i) (le i) (Bool.eq_false_iff.mpr fun h => hn ((kept_ok peSlot s _).mpr h)))
  have po (z : El a b c) : count poBit (poCoord z) = (poSet z).card := by simp [count,poBit,poSet]
  have no (z : El a b c) : count noBit (noCoord z) = (noSet z).card := by simp [count,noBit,noSet]
  have P (z : ResidualEl s x) : count poBit (poCoord z) = (poSet z).card := by simp [count,poBit,poSet]
  have N (z : ResidualEl s x) : count noBit (noCoord z) = (noSet z).card := by simp [count,noBit,noSet]
  have p := P (project s x v)
  have n := N (project s x v)
  change count poBit (pull (ps s x) (poCoord v)) = _ at p
  change count noBit (pull (ns s x) (noCoord v)) = _ at n
  rw [p,po] at pp; rw [n,no] at nn
  refine ⟨pp,nn,?_⟩
  have eq : (if decide (s ≠ .rear) = true then c-(es s x).card else 0) =
      (if s = .rear then 0 else c-(es s x).card) := by cases s <;> rfl
  rw [eq] at ee
  exact ee

private structure Drop (s : Side) (a b c P N E a' b' c' : ℕ) : Prop where
  po : a' + (if s = .front then P else 0) = a
  no : b' + (if s = .rear then N else 0) = b
  pe : if s = .rear then c' = E else c'+E = c

private theorem drops {s : Side} {x : El a b c} (hx : Shape s.tag x) :
    Drop s a b c (poSet x).card (noSet x).card (peSet s.tag x).card (ps s x).card (ns s x).card (es s x).card := by
  have p : ps .front x = (poSet x)ᶜ := by ext i; simp [ps,kept,poSlot,keepP,poSet]
  have n : ns .rear x = (noSet x)ᶜ := by ext i; simp [ns,kept,noSlot,keepN,noSet]
  have per (s : Side) : ∀ e, peOK s.tag e →
      (keepE s e = true ↔ (if s = .rear then peMark s.tag e = true else peMark s.tag e = false)) := by cases s <;> decide
  have e : es s x = if s = .rear then peSet s.tag x else (peSet s.tag x)ᶜ := by
    ext i
    change (i ∈ kept peSlot s (peCoord x)) ↔ _
    rw [kept_ok]
    cases s <;>
      simpa only [reduceCtorEq,ite_false,ite_true,Finset.mem_compl,peSet,Finset.mem_filter,Finset.mem_univ,
        true_and,Bool.not_eq_true,peSlot] using per _ _ (hx.2.2 i)
  have bp : (poSet x).card ≤ a := by simpa using Finset.card_le_univ (poSet x)
  have bn : (noSet x).card ≤ b := by simpa using Finset.card_le_univ (noSet x)
  have be : (peSet s.tag x).card ≤ c := by simpa using Finset.card_le_univ (peSet s.tag x)
  constructor
  · cases s with
    | front => rw [p,Finset.card_compl,Fintype.card_fin]; simp; omega
    | cap => simp [ps,kept,poSlot,keepP]
    | rear => simp [ps,kept,poSlot,keepP]
  · cases s with
    | rear => rw [n,Finset.card_compl,Fintype.card_fin]; simp; omega
    | cap => simp [ns,kept,noSlot,keepN]
    | front => simp [ns,kept,noSlot,keepN]
  · rw [e]; split <;> simp_all [Finset.card_compl] <;> omega

theorem smaller {s : Side} {x : El a b c} (h : HasKind pA pB κ x s.tag) :
    (ps s x).card+(ns s x).card+(es s x).card < a+b+c := by
  obtain ⟨dp,dn,de⟩ := drops (allowed_coords h)
  have arith (t : Side) (P N E A B C : ℕ) (e : E ≤ c) (live : rowValid t.tag pA pB κ P N E c)
      (d : Drop t a b c P N E A B C) : A+B+C < a+b+c := by
    obtain ⟨dp,dn,de⟩ := d
    cases t <;> simp_all [Side.tag,rowValid] <;> omega
  exact arith s _ _ _ _ _ _ (by simpa using Finset.card_le_univ (peSet s.tag x)) (kind_iff.mp h).2 ⟨dp,dn,de⟩

theorem admissible {s : Side} {x : El a b c} (h : Admissible a b pA pB κ) (hx : HasKind pA pB κ x s.tag) :
    Admissible (ps s x).card (ns s x).card (s.pa pA) (s.pb pB) (s.caps κ) := by
  have sz := coord_sizes hx
  obtain ⟨dp,dn,_⟩ := drops (allowed_coords hx)
  rcases h with ⟨ha,hb,pa,pb,k⟩
  cases s <;> simp_all [Admissible,Side.tag,Side.pa,Side.pb,Side.caps,sizeRule] <;> omega

theorem along (s : Side) {x v : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) {k : Fin 4} (hv : HasKind pA pB κ v k) (rel : s.compare pLe x v) :
    s.permits k := by
  cases s
  · rfl
  · have le := kinds_mono adm hx hv rel
    fin_cases k <;> first | rfl | exact False.elim ((by decide : ¬ (1 : Fin 4) ≤ 0) le)
  · rfl

private theorem permits_residual {s : Side} {x : El a b c} {k : Fin 4} {w : ResidualEl s x}
    (hv : HasKind (s.pa pA) (s.pb pB) (s.caps κ) w k) : s.permits k := by
  cases s <;> fin_cases k <;> first | rfl | exact Bool.noConfusion (show false = true ∧ _ from hv).1

private def aboveCut (s : Side) (endpoint inner : ℕ) : Prop :=
  if s = .rear then inner < endpoint else endpoint < inner

private theorem counts_live (s : Side) (k : Fin 4) (px nx ex pp nn ee a' b' c' : ℕ)
    (adm : Admissible a b pA pB κ) (perm : s.permits k)
    (sx : sizeRule s.tag a b pA pB px nx)
    (vx : rowValid s.tag pA pB κ px nx ex c) (dp : Drop s a b c px nx ex a' b' c')
    (bp : pp ≤ a') (bn : nn ≤ b') (be : ee ≤ c') (ce : ex ≤ c) :
    let p := pp+(a-a')
    let n := nn+(b-b')
    let e := ee+(if s = .rear then 0 else c-c')
    let ry := rankAt k a b p n e
    let rx := rankAt s.tag a b px nx ex
    rowValid k (s.pa pA) (s.pb pB) (s.caps κ) pp nn ee c' ↔
      rowValid k pA pB κ p n e c ∧ aboveCut s rx ry := by
  obtain ⟨hA,hB,ha,hb,hκ⟩ := adm
  obtain ⟨dA,dB,dE⟩ := dp
  cases s <;> fin_cases k <;>
    simp_all [Side.tag,Side.permits,Side.pa,Side.pb,Side.caps,sizeRule,rowValid,rankAt,aboveCut] <;> omega

private theorem counts_shift (s : Side) (k : Fin 4) (px nx ex pp nn ee a' b' c' : ℕ)
    (adm : Admissible a b pA pB κ) (perm : s.permits k)
    (sx : sizeRule s.tag a b pA pB px nx)
    (vy : rowValid k (s.pa pA) (s.pb pB) (s.caps κ) pp nn ee c')
    (dp : Drop s a b c px nx ex a' b' c') (bn : nn ≤ b') :
    rankAt k a b (pp+(a-a')) (nn+(b-b')) (ee+(if s = .rear then 0 else c-c')) =
      rankAt k a' b' pp nn ee + (if s = .rear then 0 else rankAt s.tag a b px nx ex) := by
  obtain ⟨hA,hB,ha,hb,hκ⟩ := adm
  obtain ⟨dA,dB,dE⟩ := dp
  cases s <;> fin_cases k <;>
    simp_all [Side.tag,Side.permits,Side.pa,Side.pb,Side.caps,sizeRule,rowValid,rankAt] <;> omega

private theorem correspondence {s : Side} {k : Fin 4} {x v : El a b c}
    (adm : Admissible a b pA pB κ) (hx : HasKind pA pB κ x s.tag) (perm : s.permits k)
    (shape : Shape k v) (hl : s.compare pLe x v) :
    HasKind (s.pa pA) (s.pb pB) (s.caps κ) (project s x v) k ↔
      HasKind pA pB κ v k ∧ aboveCut s (familyRank s.tag x) (familyRank k v) := by
  obtain ⟨ep,en,ee⟩ := projected_counts perm (allowed_coords hx) shape hl
  let z := project s x v
  have ap := Finset.card_le_univ (poSet z)
  have bn := Finset.card_le_univ (noSet z)
  have ce := Finset.card_le_univ (peSet k z)
  have cx := Finset.card_le_univ (peSet s.tag x)
  simp only [Fintype.card_fin] at ap bn ce cx
  simp only [kind_iff,shape,project_shape s x shape,true_and,familyRank,ep,en,ee]
  exact counts_live s k _ _ _ _ _ _ _ _ _ adm perm (coord_sizes hx) (kind_iff.mp hx).2 (drops (allowed_coords hx)) ap bn ce cx

private theorem projected_rank {s : Side} {k : Fin 4} {x v : El a b c}
    (adm : Admissible a b pA pB κ) (hx : HasKind pA pB κ x s.tag) (perm : s.permits k)
    (shape : Shape k v) (hl : s.compare pLe x v)
    (hz : HasKind (s.pa pA) (s.pb pB) (s.caps κ) (project s x v) k) :
    familyRank k v = familyRank k (project s x v) + if s = .rear then 0 else familyRank s.tag x := by
  obtain ⟨ep,en,ee⟩ := projected_counts perm (allowed_coords hx) shape hl
  simp only [familyRank,ep,en,ee]
  apply counts_shift _ _ _ _ _ _ _ _ _ _ _ adm perm (coord_sizes hx) (kind_iff.mp hz).2 (drops (allowed_coords hx))
  simpa using Finset.card_le_univ (noSet (project s x v))

private theorem rank_side {s : Side} {k : Fin 4} {x v : El a b c}
    (adm : Admissible a b pA pB κ) (hx : HasKind pA pB κ x s.tag) (hv : HasKind pA pB κ v k)
    (hl : s.compare pLe x v) :
    aboveCut s (familyRank s.tag x) (familyRank k v) ↔ v ≠ x := by
  constructor
  · intro hr eq; subst v
    have le : pLe x x := (coordinateOrder a b c).le_refl x
    obtain rfl : k = s.tag := le_antisymm (kinds_mono adm hv hx le) (kinds_mono adm hx hv le)
    cases s <;> exact (lt_irrefl _ hr)
  · intro ne
    cases s
    · exact familyRank_strict adm hx hv hl (Ne.symm ne)
    · exact familyRank_strict adm hx hv hl (Ne.symm ne)
    · exact familyRank_strict adm hv hx hl ne

def Side.lo (s : Side) {X : Type} (x : X) : Option X := if s = .rear then none else some x
def Side.hi (s : Side) {X : Type} (x : X) : Option X := if s = .rear then some x else none

noncomputable abbrev carrier (s : Side) (x : El a b c) (pA pB : ℕ) (κ : Bool) :=
  coordRange (famP a b c pA pB κ) (s.lo x) (s.hi x)

abbrev family (s : Side) (x : El a b c) (pA pB : ℕ) (κ : Bool) :=
  famP (ps s x).card (ns s x).card (es s x).card (s.pa pA) (s.pb pB) (s.caps κ)

theorem mem_carrier {s : Side} {x v : El a b c} :
    v ∈ carrier s x pA pB κ ↔ v ∈ famP a b c pA pB κ ∧ s.compare pLe x v ∧ v ≠ x := by
  have lt (x y : El a b c) : (coordinateOrder a b c).lt x y ↔ pLe x y = true ∧ y ≠ x := by
    change (pLe x y = true ∧ ¬ pLe y x = true) ↔ _
    constructor
    · rintro ⟨h,hn⟩; exact ⟨h,fun e => hn (e ▸ (coordinateOrder a b c).le_refl x)⟩
    · rintro ⟨h,hn⟩; exact ⟨h,fun u => hn ((coordinateOrder a b c).le_antisymm y x u h)⟩
  cases s <;> simp [carrier,coordRange,mem_openRange,Side.lo,Side.hi,Side.compare,lt,ne_comm]

noncomputable def liftVertex (s : Side) (x : El a b c) (pA pB : ℕ) (κ : Bool) (z : ResidualEl s x) :=
  extend s x (kindOf (s.pa pA) (s.pb pB) (s.caps κ) z) z

private theorem lift_mem {s : Side} {x : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) {z : ResidualEl s x} (hz : z ∈ family s x pA pB κ) :
    liftVertex s x pA pB κ z ∈ carrier s x pA pB κ := by
  have hk := kindOf_spec hz
  have kp := permits_residual hk
  have extS := extend_shape kp (allowed_coords hx) (allowed_coords hk)
  have bound := extend_bounds kp (allowed_coords hx) (allowed_coords hk)
  have hp := proj_extend s x (kindOf (s.pa pA) (s.pb pB) (s.caps κ) z) z
  obtain ⟨hy,hr⟩ := (correspondence adm hx kp extS bound).mp (by rw [hp]; exact hk)
  exact mem_carrier.mpr ⟨mem_famP_iff.mpr ⟨_,hy⟩,bound,(rank_side adm hx hy bound).mp hr⟩

private theorem mem_project {s : Side} {x v : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) (hv : v ∈ carrier s x pA pB κ) :
    project s x v ∈ family s x pA pB κ ∧ liftVertex s x pA pB κ (project s x v) = v := by
  obtain ⟨mem,hl,ne⟩ := mem_carrier.mp hv
  have hk := kindOf_spec mem
  have kp := along s adm hx hk hl
  have rz := (correspondence adm hx kp (allowed_coords hk) hl).mpr ⟨hk,(rank_side adm hx hk hl).mpr ne⟩
  have hz := mem_famP_iff.mpr ⟨_,rz⟩
  have eq := (unique_kind (admissible adm hx) hz).unique (kindOf_spec hz) rz
  exact ⟨hz,by unfold liftVertex; rw [eq]; exact extend_proj kp (allowed_coords hx) (allowed_coords hk) hl⟩

private theorem lift_le {s : Side} {x : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) {u v : ResidualEl s x} (hu : u ∈ family s x pA pB κ) (hv : v ∈ family s x pA pB κ) :
    pLe (liftVertex s x pA pB κ u) (liftVertex s x pA pB κ v) = true ↔ pLe u v = true := by
  constructor
  · intro h; simpa only [liftVertex,proj_extend] using project_mono s x h
  · intro h
    exact extend_order (permits_residual (kindOf_spec hu)) (permits_residual (kindOf_spec hv))
      (kinds_mono (admissible adm hx) (kindOf_spec hu) (kindOf_spec hv) h) (allowed_coords hx) h

/-- Removing a nonempty left endpoint or a nonempty right T endpoint, as an isomorphism
of the two product-order relations on their finite carriers. -/
noncomputable def principalIso (s : Side) (x : El a b c) (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) :
    (fun u v : ↥(family s x pA pB κ) => pLe u.val v.val = true) ≃r
      (fun u v : ↥(carrier s x pA pB κ) => pLe u.val v.val = true) where
  toFun w := ⟨_,lift_mem adm hx w.property⟩
  invFun v := ⟨_,(mem_project adm hx v.property).1⟩
  left_inv w := Subtype.ext (proj_extend s x _ _)
  right_inv v := Subtype.ext (mem_project adm hx v.property).2
  map_rel_iff' := by intro u v; exact lift_le adm hx u.property v.property

theorem principal_rank_shift (s : Side) (x : El a b c) (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) (v : El a b c) (hv : v ∈ carrier s x pA pB κ) :
    rankOf pA pB κ v = rankOf (s.pa pA) (s.pb pB) (s.caps κ) (project s x v) +
      (if s = .rear then 0 else rankOf pA pB κ x) := by
  obtain ⟨mem,hl,ne⟩ := mem_carrier.mp hv
  have k := kindOf_spec mem
  have perm := along s adm hx k hl
  have rz := (correspondence adm hx perm (allowed_coords k) hl).mpr ⟨k,(rank_side adm hx k hl).mpr ne⟩
  have hz := mem_famP_iff.mpr ⟨_,rz⟩
  have eq := (unique_kind (admissible adm hx) hz).unique (kindOf_spec hz) rz
  have xm := mem_famP_iff.mpr ⟨_,hx⟩
  have ex := (unique_kind adm xm).unique (kindOf_spec xm) hx
  unfold rankOf; rw [eq,ex]
  exact projected_rank adm hx perm (allowed_coords k) hl rz

private def ltRel (s : Side) (v w : El a b c) := s.compare pLe v w = true ∧ v ≠ w

theorem c_lt_iff {x y : El a b c} : (coordinateOrder a b c).lt x y ↔ pLe x y = true ∧ x ≠ y := by
  change (_ ∧ ¬pLe y x = true) ↔ _
  constructor
  · rintro ⟨h,n⟩; exact ⟨h,fun e => n (e ▸ (coordinateOrder a b c).le_refl _)⟩
  · rintro ⟨h,n⟩; exact ⟨h,fun g => n ((coordinateOrder a b c).le_antisymm _ _ h g)⟩

private def loEnd {X : Type} (s : Side) (cut other : Option X) := if s = .rear then other else cut
private def hiEnd {X : Type} (s : Side) (cut other : Option X) := if s = .rear then cut else other

private theorem mem_segment {s : Side} {x v : El a b c} {q : Option (El a b c)} :
    v ∈ coordRange (famP a b c pA pB κ) (loEnd s (some x) q) (hiEnd s (some x) q) ↔
      v ∈ carrier s x pA pB κ ∧ ∀ y ∈ q, ltRel s v y := by
  cases s <;> cases q <;>
    simp only [coordRange,mem_openRange,loEnd,hiEnd,Side.lo,Side.hi,mem_carrier,Side.compare,ltRel,c_lt_iff,
      reduceCtorEq,ite_true,ite_false,Option.mem_some_iff,Option.not_mem_none,forall_false,implies_true,
      forall_eq',and_true,true_and] <;> tauto

private theorem mem_rest {x : El a b c} {s : Side} {q : Option (El a b c)} {v : ResidualEl s x} :
    let rq := q.map (project s x)
    v ∈ coordRange (family s x pA pB κ) (loEnd s none rq) (hiEnd s none rq) ↔
      v ∈ family s x pA pB κ ∧ ∀ y ∈ q, ltRel s v (project s x y) := by
  cases s <;> cases q <;>
    simp only [coordRange,mem_openRange,loEnd,hiEnd,Side.compare,ltRel,c_lt_iff,Option.map_none,Option.map_some,
      reduceCtorEq,ite_true,ite_false,Option.mem_some_iff,Option.not_mem_none,forall_false,implies_true,
      forall_eq',and_true,true_and] <;> tauto

private theorem proj_lt {s : Side} {x u v : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) (hu : u ∈ carrier s x pA pB κ) (hv : v ∈ carrier s x pA pB κ) :
    ltRel s (project s x u) (project s x v) ↔ ltRel s u v := by
  obtain ⟨pu,eu⟩ := mem_project adm hx hu
  obtain ⟨pv,ev⟩ := mem_project adm hx hv
  have uv := (lift_le adm hx pu pv).symm
  have vu := (lift_le adm hx pv pu).symm
  rw [eu,ev] at uv vu
  have neq : project s x u ≠ project s x v ↔ u ≠ v :=
    ⟨fun h e => h (congrArg _ e),fun h e => h (eu.symm.trans ((congrArg _ e).trans ev))⟩
  cases s <;> simp only [ltRel,Side.compare,reduceCtorEq,ite_false,ite_true] <;> tauto

private theorem segment_vertices (s : Side) {x : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) (q : Option (El a b c)) (hq : ∀ z ∈ q, z ∈ carrier s x pA pB κ) :
    let rq := q.map (project s x)
    ∀ v, v ∈ coordRange (famP a b c pA pB κ) (loEnd s (some x) q) (hiEnd s (some x) q) ↔
      ∃ w ∈ coordRange (family s x pA pB κ) (loEnd s none rq) (hiEnd s none rq), v = liftVertex s x pA pB κ w := by
  intro rq v
  rw [mem_segment]
  constructor
  · rintro ⟨hv,lt⟩
    obtain ⟨mem,inv⟩ := mem_project adm hx hv
    exact ⟨project s x v,mem_rest.mpr ⟨mem,fun z hz => (proj_lt adm hx hv (hq z hz)).mpr (lt z hz)⟩,inv.symm⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨mem,lt⟩ := mem_rest.mp hw
    have hv := lift_mem adm hx mem
    exact ⟨hv,fun z hz => (proj_lt adm hx hv (hq z hz)).mp (by simpa only [liftVertex,proj_extend] using lt z hz)⟩

private theorem rest_bounds (s : Side) {x : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) (q : Option (El a b c)) (hq : ∀ z ∈ q, z ∈ carrier s x pA pB κ) :
    let rq := q.map (project s x)
    coordinateBounds (family s x pA pB κ) (loEnd s none rq) (hiEnd s none rq) := by
  have mem (z) (hz : z ∈ q) := (mem_project adm hx (hq z hz)).1
  cases s <;> cases q <;> simp_all [coordinateBounds,properBounds,loEnd,hiEnd]

private theorem segment_cm (s : Side) {x : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) (q : Option (El a b c)) (hq : ∀ z ∈ q, z ∈ carrier s x pA pB κ)
    (rec : let rq := q.map (project s x)
      F1.IsCM (coordComplex (coordRange (family s x pA pB κ) (loEnd s none rq) (hiEnd s none rq)))) :
    F1.IsCM (coordComplex (coordRange (famP a b c pA pB κ) (loEnd s (some x) q) (hiEnd s (some x) q))) := by
  let rq := q.map (project s x)
  have ends := rest_bounds s adm hx q hq
  have gr := coordinate_range_grade (admissible adm hx) ends
  let I := coordRange (famP a b c pA pB κ) (loEnd s (some x) q) (hiEnd s (some x) q)
  let J := coordRange (family s x pA pB κ) (loEnd s none rq) (hiEnd s none rq)
  have dJ : CMdim (coordComplex J) (F1.dim (coordComplex J)) := ⟨gr.1,rec,rfl⟩
  letI : Nonempty (ResidualEl s x) := ⟨El.mk (fun _ => .z) (fun _ => .z) (fun _ => .bot)⟩
  have cm := @CMdim_order_chart _ _ (coordinateOrder a b c) (coordinateOrder ..) _ (inferInstance : LinearOrder (El a b c))
    (inferInstance : LinearOrder (ResidualEl s x)) I J (liftVertex s x pA pB κ) (segment_vertices s adm hx q hq)
    (fun _ hu _ hv => lift_le adm hx (mem_rest.mp hu).1 (mem_rest.mp hv).1) (F1.dim (coordComplex J)) dJ
  exact cm.2.1

abbrev RangeCM (a b c pA pB : ℕ) (κ : Bool) :=
  ∀ lo hi, coordinateBounds (famP a b c pA pB κ) lo hi →
    F1.IsCM (coordComplex (coordRange (famP a b c pA pB κ) lo hi))

abbrev SmallerCM (n : ℕ) :=
  ∀ (a b c pA pB : ℕ) (κ : Bool), a+b+c < n → Admissible a b pA pB κ → RangeCM a b c pA pB κ

private theorem segment_from_smaller (s : Side) {x : El a b c} (adm : Admissible a b pA pB κ)
    (hx : HasKind pA pB κ x s.tag) (q : Option (El a b c)) (hq : ∀ z ∈ q, z ∈ carrier s x pA pB κ)
    (ih : SmallerCM (a+b+c)) :
    F11.LowerVanishing (coordComplex (coordRange (famP a b c pA pB κ) (loEnd s (some x) q) (hiEnd s (some x) q))) := by
  apply lower_from_cm (segment_cm s adm hx q hq ?_)
  exact ih _ _ _ _ _ _ (smaller hx) (admissible adm hx) _ _ (rest_bounds s adm hx q hq)

inductive Core (pA pB : ℕ) : Option (El a b c) → Option (El a b c) → Prop
  | whole : Core pA pB none none
  | belowF (x) (hf : isF pA x = true) : Core pA pB none (some x)
  | belowD (x) (hd : isD x = true) : Core pA pB none (some x)
  | aboveT (x) (ht : isT pB x = true) : Core pA pB (some x) none
  | aboveD (x) (hd : isD x = true) : Core pA pB (some x) none

theorem all_ranges (adm : Admissible a b pA pB κ) (ih : SmallerCM (a+b+c))
    (core : ∀ lo hi, coordinateBounds (famP a b c pA pB κ) lo hi → Core pA pB lo hi →
      let K := coordComplex (coordRange (famP a b c pA pB κ) lo hi)
      0 < F1.dim K → F11.LowerVanishing K) : RangeCM a b c pA pB κ := by
  classical
  let A := famP a b c pA pB κ
  apply @cm_each_open_range _ (coordinateOrder a b c) _ (Classical.decRel _) (inferInstance : LinearOrder (El a b c)) A
  intro lo hi bd
  let K := coordComplex (coordRange A lo hi)
  change F11.LowerVanishing K
  by_cases pos : 0 < F1.dim K
  swap
  · exact lower_from_cm (cm_small (@orderComplex_isComplex _ (coordinateOrder a b c) _) (le_of_not_gt pos))
  have left {x : El a b c} (ex : lo = some x) (hx : HasKind pA pB κ x 0 ∨ HasKind pA pB κ x 1) :
      F11.LowerVanishing K := by
    have h (s : Side) (hs : s = .cap ∨ s = .front) (hx : HasKind pA pB κ x s.tag) : F11.LowerVanishing K := by
      have q : ∀ z ∈ hi, z ∈ carrier s x pA pB κ := by
        intro z hz
        have lt := c_lt_iff.mp (bd.2.2 x (by rw [ex]; rfl) z hz)
        apply mem_carrier.mpr
        cases hs with
        | inl eq => subst s; exact ⟨bd.2.1 z hz,lt.1,Ne.symm lt.2⟩
        | inr eq => subst s; exact ⟨bd.2.1 z hz,lt.1,Ne.symm lt.2⟩
      have res := segment_from_smaller s adm hx hi q ih
      rcases hs with rfl | rfl <;> simpa only [K,A,ex,loEnd,hiEnd,reduceCtorEq,ite_false] using res
    rcases hx with hc | hf
    · exact h .cap (Or.inl rfl) hc
    · exact h .front (Or.inr rfl) hf
  have right {y : El a b c} (ey : hi = some y) (hy : HasKind pA pB κ y 3) : F11.LowerVanishing K := by
    have q : ∀ z ∈ lo, z ∈ carrier .rear y pA pB κ := by
      intro z hz
      have lt := c_lt_iff.mp (bd.2.2 z hz y (by rw [ey]; rfl))
      exact mem_carrier.mpr ⟨bd.1 z hz,lt.1,lt.2⟩
    simpa only [K,A,ey,loEnd,hiEnd,ite_true] using segment_from_smaller .rear adm hy lo q ih
  cases elo : lo with
  | none =>
    cases ehi : hi with
    | none => exact core _ _ bd (by rw [elo,ehi]; exact Core.whole) pos
    | some y =>
      obtain ⟨k,hk⟩ := mem_famP_iff.mp (bd.2.1 y (by rw [ehi]; rfl))
      fin_cases k
      · obtain ⟨hκ,cy⟩ := (show κ = true ∧ isCap y = true from hk)
        simpa only [K,A,elo,ehi,hκ] using lower_from_cm (lower_cap_CMdim cy pA pB).2.1
      · exact core _ _ bd (by rw [elo,ehi]; exact .belowF _ hk) pos
      · exact core _ _ bd (by rw [elo,ehi]; exact .belowD _ hk) pos
      · exact right ehi hk
  | some x =>
    obtain ⟨k,hk⟩ := mem_famP_iff.mp (bd.1 x (by rw [elo]; rfl))
    by_cases hh : k ≤ 1
    · apply left elo
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr hk
      · exact False.elim ((by decide : ¬ (2 : Fin 4) ≤ 1) hh)
      · exact False.elim ((by decide : ¬ (3 : Fin 4) ≤ 1) hh)
    · cases ehi : hi with
      | none =>
        apply core _ _ bd _ pos
        rw [elo,ehi]
        fin_cases k <;> first | exact .aboveD x hk | exact .aboveT x hk | exact False.elim (hh (by decide))
      | some y =>
        obtain ⟨j,hj⟩ := mem_famP_iff.mp (bd.2.1 y (by rw [ehi]; rfl))
        have lt := c_lt_iff.mp (bd.2.2 x (by rw [elo]; rfl) y (by rw [ehi]; rfl))
        have kj := kinds_mono adm hk hj lt.1
        by_cases ej : j = 3
        · subst j; exact right ehi hj
        · have jk : j = 2 := Fin.ext (by omega)
          have kk : k = 2 := Fin.ext (by omega)
          subst j; subst k
          simpa only [K,A,elo,ehi] using lower_from_cm (D_interval_CMdim hk hj lt.1 lt.2 pA pB κ).2.1

theorem cmadm_of_core
    (core : ∀ (a b c pA pB : ℕ) (κ : Bool), Admissible a b pA pB κ → SmallerCM (a+b+c) →
      ∀ lo hi, coordinateBounds (famP a b c pA pB κ) lo hi → Core pA pB lo hi →
      let K := coordComplex (coordRange (famP a b c pA pB κ) lo hi)
      0 < F1.dim K → F11.LowerVanishing K) : L40ADM.CMADM := by
  have all (n : ℕ) : SmallerCM n := by
    induction n with
    | zero => intro a b c pA pB κ hn; omega
    | succ n ih =>
      intro a b c pA pB κ hn adm
      have sub : SmallerCM (a+b+c) := fun a' b' c' p q k h => ih _ _ _ p q k (by omega)
      exact all_ranges adm sub (core _ _ _ _ _ _ adm sub)
  intro a b c pA pB κ adm
  refine ⟨deltaP_pure adm,?_,deltaP_dim adm⟩
  have cm := all (a+b+c+1) a b c pA pB κ (by omega) adm none none (by simp [coordinateBounds,properBounds])
  have eq : coordRange (famP a b c pA pB κ) none none = famP a b c pA pB κ := by
    ext; simp [coordRange,mem_openRange]
  rw [deltaP_orderComplex]
  simpa only [eq] using cm
end Residual

namespace Peeling
attribute [local instance] Classical.propDecidable

abbrev Below {V : Type} [PartialOrder V] (ord : LinearOrder V) (P : Finset V) (t : ℤ) :=
  ∀ i < t, Subsingleton (@F1.homology V ord (orderComplex P) i)

theorem cone {V : Type} [PartialOrder V] [Fintype V] (ord : LinearOrder V)
    {P : Finset V} (p : V) (hp : p ∈ P) (cmp : ∀ x ∈ P, x ≤ p ∨ p ≤ x) (t : ℤ) : Below ord P t := by
  letI : DecidableEq V := ord.toDecidableEq
  let K := orderComplex P
  have add : ∀ C ∈ K, insert p C ∈ K := fun C hc => chain_insert hc hp (fun x hx => cmp x ((mem_orderComplex.mp hc).1 hx))
  have hK := orderComplex_isComplex P
  exact fun i _ => @F10.Glueing.cone_acyclic V ord _ K hK p (add ∅ hK.1) add i

noncomputable def near {V : Type} [PartialOrder V] (P : Finset V) (x : V) :=
  P.filter (fun y => y ≠ x ∧ (y ≤ x ∨ x ≤ y))

theorem mem_near {V : Type} [PartialOrder V] {P : Finset V} {x y : V} :
    y ∈ near P x ↔ y ∈ P ∧ y ≠ x ∧ (y ≤ x ∨ x ≤ y) := Finset.mem_filter

set_option maxHeartbeats 1000000 in
theorem add_vertex {V : Type} [PartialOrder V] [Fintype V] (ord : LinearOrder V)
    (P : Finset V) (x : V) (hx : x ∈ P) (t : ℤ)
    (old : Below ord (@Finset.erase V ord.toDecidableEq P x) t)
    (link : Below ord (near P x) (t-1)) : Below ord P t := by
  letI : DecidableEq V := ord.toDecidableEq
  let C := P.filter (fun y => y ≤ x ∨ x ≤ y)
  have xC : x ∈ C := Finset.mem_filter.mpr ⟨hx,Or.inl le_rfl⟩
  have side := cone ord x xC (fun _ hy => (Finset.mem_filter.mp hy).2) t
  let D := P.erase x
  have eq : orderComplex D ∪ orderComplex C = orderComplex P := by
    ext S
    simp only [Finset.mem_union,mem_orderComplex]
    constructor
    · rintro (⟨hs,hc⟩ | ⟨hs,hc⟩)
      · exact ⟨hs.trans (Finset.erase_subset ..),hc⟩
      · exact ⟨hs.trans (Finset.filter_subset ..),hc⟩
    · rintro ⟨hs,hc⟩
      by_cases h : x ∈ S
      · exact Or.inr ⟨fun y hy => Finset.mem_filter.mpr ⟨hs hy,hc y hy x h⟩,hc⟩
      · exact Or.inl ⟨fun y hy => Finset.mem_erase.mpr ⟨fun e => h (e ▸ hy),hs hy⟩,hc⟩
  have inter : orderComplex D ∩ orderComplex C = orderComplex (near P x) := by
    ext S
    simp only [Finset.mem_inter,mem_orderComplex]
    constructor
    · rintro ⟨⟨hD,hc⟩,hC,_⟩
      exact ⟨fun y hy => mem_near.mpr ⟨(Finset.mem_erase.mp (hD hy)).2,
        (Finset.mem_erase.mp (hD hy)).1,(Finset.mem_filter.mp (hC hy)).2⟩,hc⟩
    · rintro ⟨h,hc⟩
      exact ⟨⟨fun y hy => Finset.mem_erase.mpr ⟨(mem_near.mp (h hy)).2.1,(mem_near.mp (h hy)).1⟩,hc⟩,
        fun y hy => Finset.mem_filter.mpr ⟨(mem_near.mp (h hy)).1,(mem_near.mp (h hy)).2.2⟩,hc⟩
  intro i hi
  rw [← eq]
  apply @homology_union_zero _ ord _ _ (orderComplex_isComplex D) (orderComplex_isComplex C) i (old i hi) (side i hi)
  rw [inter]
  exact link _ (by omega)

/- Add an upper set in decreasing order. A newly added element has either a conical
link, with apex in the complementary lower set, or its link is its full open filter. -/
set_option maxHeartbeats 1200000 in
private theorem add_upper {V : Type} [PartialOrder V] [Fintype V] (ord : LinearOrder V)
    (A cold : Finset V) (sub : cold ⊆ A) (t : ℤ) (rank : V → ℕ)
    (strict : ∀ x ∈ A, ∀ y ∈ A, x < y → rank x < rank y)
    (old : Below ord cold t)
    (handler : ∀ z ∈ A, z ∉ cold →
      (∃ p ∈ cold, p < z ∧ ∀ y ∈ cold, y < z → y ≤ p) ∨
      ((∀ y ∈ cold, ¬ y < z) ∧ Below ord (A.filter (z < ·)) (t-1))) : Below ord A t := by
  letI : DecidableEq V := ord.toDecidableEq
  have grow (J : Finset V) (lo : cold ⊆ J) (up : J ⊆ A)
      (closed : ∀ x ∈ J, x ∉ cold → ∀ y ∈ A, x < y → y ∈ J) : Below ord J t := by
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      rcases (J \ cold).eq_empty_or_nonempty with eq | more
      · have e := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp eq) lo
        exact e ▸ old
      · obtain ⟨z,hz,minimal⟩ := (J \ cold).exists_min_image rank more
        obtain ⟨zJ,hot⟩ := Finset.mem_sdiff.mp hz
        have zA := up zJ
        have lower {y} (yJ : y ∈ J) (lt : y < z) : y ∈ cold := by
          by_contra hn
          exact (strict y (up yJ) z zA lt).not_ge (minimal y (Finset.mem_sdiff.mpr ⟨yJ,hn⟩))
        apply add_vertex ord J z zJ t
        · apply ih (J.erase z) (Finset.erase_ssubset zJ)
          · exact fun x hx => Finset.mem_erase.mpr ⟨fun e => hot (e ▸ hx),lo hx⟩
          · exact (Finset.erase_subset ..).trans up
          · intro x hx hn y hy lt
            have xJ := Finset.mem_of_mem_erase hx
            exact Finset.mem_erase.mpr ⟨fun e => hn (lower xJ (e ▸ lt)),closed x xJ hn y hy lt⟩
        · rcases handler z zA hot with ⟨p,pc,lt,top⟩ | ⟨none,above⟩
          · apply cone ord p (mem_near.mpr ⟨lo pc,lt.ne,Or.inl lt.le⟩)
            intro y hy
            obtain ⟨yJ,ne,le | ge⟩ := mem_near.mp hy
            · exact Or.inl (top y (lower yJ (lt_of_le_of_ne le ne)) (lt_of_le_of_ne le ne))
            · exact Or.inr (lt.le.trans ge)
          · have eq : near J z = A.filter (z < ·) := by
              ext y
              simp only [mem_near,Finset.mem_filter]
              constructor
              · rintro ⟨yJ,ne,le | ge⟩
                · have lt := lt_of_le_of_ne le ne
                  exact (none y (lower yJ lt) lt).elim
                · exact ⟨up yJ,lt_of_le_of_ne ge (Ne.symm ne)⟩
              · rintro ⟨yA,h⟩
                exact ⟨closed z zJ hot y yA h,h.ne.symm,Or.inr h.le⟩
            rw [eq]; exact above
  exact grow A sub Finset.Subset.rfl (fun _ _ _ _ hy _ => hy)
end Peeling

namespace Residual

private def paritySelection {n : ℕ} (W : Finset (Fin n)) (p : ℕ) : RankSelection (Fin n) where
  Ω := W
  X := ∅
  P := W
  rs := (List.range W.card).filter fun r => 0 < r ∧ r % 2 = p
  sub := Finset.empty_subset _
  extra := by simp
  sorted := List.pairwise_lt_range.filter _
  bounds := by intro r hr; simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at hr; simpa using And.intro hr.2.1 hr.1.le

private theorem mem_paritySelection {n : ℕ} {W S : Finset (Fin n)} {p : ℕ} :
    S ∈ (paritySelection W p).carrier ↔ S ⊆ W ∧ 0 < S.card ∧ S.card < W.card ∧ S.card % 2 = p := by
  simp only [RankSelection.mem_carrier,paritySelection,Finset.empty_subset,true_and,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hw,⟨lt,hp,par⟩,_⟩; exact ⟨hw,hp,lt,par⟩
  · rintro ⟨hw,hp,lt,par⟩; obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
    exact ⟨hw,⟨lt,hp,par⟩,i,hi,hw hi⟩

private def fSigned (x : El a b c) (S : Finset (Fin a)) : El a b c :=
  .mk (fun i => if i ∈ S then poCoord x i else .z) (fun _ => .z) (fun _ => .bot)

private theorem poSet_fSigned (x : El a b c) (S : Finset (Fin a)) (sub : S ⊆ poSet x) :
    poSet (fSigned x S) = S := by
  ext i
  by_cases hi : i ∈ S
  · have h := (Finset.mem_filter.mp (sub hi)).2
    simp [fSigned,poSet,poCoord,hi] at h ⊢
    exact h
  · simp [fSigned,poSet,poCoord,hi]

private theorem signed_le_f (x : El a b c) {S B : Finset (Fin a)} (sub : S ⊆ poSet x) :
    pLe (fSigned x S) (fSigned x B) = true ↔ S ⊆ B := by
  constructor
  · intro h i hi
    have hp := (projections h).1 i
    by_contra hn
    have hz : poCoord x i = .z := by
      have h' : (poCoord x i).le .z = true := by simpa [fSigned,poCoord,hi,hn] using hp
      exact (by decide : ∀ v : WO, v.le .z → v = .z) _ h'
    exact (Finset.mem_filter.mp (sub hi)).2 hz
  · intro h
    apply pLe_mk.mpr
    refine ⟨fun i => ?_,fun _ => rfl,fun _ => rfl⟩
    by_cases hi : i ∈ S
    · simp [hi,h hi,wo_refl]
    · simp [hi,WO.le]

private theorem f_signed_full {x : El a b c} (hf : HasKind pA pB κ x 1)
    (empty : ∀ i, peCoord x i = .bot) : fSigned x (poSet x) = x := by
  obtain ⟨_,hn,_⟩ := allowed_coords hf
  apply coord_ext
  · funext i
    change (if i ∈ poSet x then poCoord x i else .z) = poCoord x i
    simp only [poSet,Finset.mem_filter,Finset.mem_univ,true_and]; split <;> simp_all
  · funext i; exact (of_decide_eq_true (hn i)).symm
  · funext i; exact (empty i).symm

private theorem below_F_bare {x : El a b c} (adm : Admissible a b pA pB κ) (hf : HasKind pA pB κ x 1)
    (empty : ∀ i, peCoord x i = .bot) :
    F1.IsCM (coordComplex (coordRange (famP a b c pA pB κ) none (some x))) := by
  classical
  let W := poSet x
  let Z := paritySelection W pA
  have full := f_signed_full hf empty
  have positive {v : El a b c} (hv : HasKind pA pB κ v 1) (eb : ∀ i, peCoord v i = .bot) : 0 < (poSet v).card := by
    obtain h | h := (mark_pos hv).2.1 rfl
    · exact h
    · have eq : peSet 1 v = ∅ := by ext i; simp [peSet,peMark,eb]
      simp [eq] at h
  have hz := Z.pure_dim (enumOrder _) (Finset.card_pos.mp (positive hf empty))
  have ch (v : El a b c) : v ∈ coordRange (famP a b c pA pB κ) none (some x) ↔
      ∃ S ∈ Z.carrier, v = fSigned x S := by
    simp only [coordRange,mem_openRange,c_lt_iff,Option.not_mem_none,forall_false,implies_true,Option.mem_some_iff,forall_eq',true_and]
    constructor
    · rintro ⟨vm,le,ne⟩
      obtain ⟨k,hk⟩ := mem_famP_iff.mp vm
      have kj := kinds_mono adm hk hf le
      obtain ⟨pp,_,pe⟩ := projections le
      have eb : ∀ i, peCoord v i = .bot := fun i => we_below_bot _ (by simpa only [empty] using pe i)
      have ko : k = 1 := by
        have nz : k ≠ 0 := by
          rintro rfl
          have h := (mark_pos hk).1 rfl
          have eq : peSet 0 v = ∅ := by ext i; simp [peSet,peMark,eb]
          simp [eq] at h
        exact Fin.ext (by omega)
      subst k
      have sub := (coord_subsets adm hk hf le).1
      have inv : fSigned x (poSet v) = v := by
        apply coord_ext
        · funext i
          have vv := (allowed_coords hk).1 i
          have xx := (allowed_coords hf).1 i
          have pw := pp i
          change (if i ∈ poSet v then poCoord x i else .z) = poCoord v i
          simp only [poSet,Finset.mem_filter,Finset.mem_univ,true_and]
          exact (by decide : ∀ u w : WO, poOK 1 u → poOK 1 w → u.le w → (if u ≠ .z then w else .z) = u) _ _ vv xx pw
        · funext i; exact (of_decide_eq_true ((allowed_coords hk).2.1 i)).symm
        · funext i; exact (eb i).symm
      have lt : (poSet v).card < W.card := by
        by_contra! h
        exact ne (inv.symm.trans ((congrArg (fSigned x) (Finset.eq_of_subset_of_card_le sub h)).trans full))
      exact ⟨poSet v,mem_paritySelection.mpr ⟨sub,positive hk eb,lt,(coord_sizes hk).1⟩,inv.symm⟩
    · rintro ⟨S,hs,rfl⟩
      obtain ⟨sub,hp,lt,par⟩ := mem_paritySelection.mp hs
      have seteq := poSet_fSigned x S sub
      have hsF : HasKind pA pB κ (fSigned x S) 1 := by
        apply mkF
        · intro i; split <;> first | exact of_decide_eq_true ((allowed_coords hf).1 i) | decide
        · change (poSet (fSigned x S)).card % 2 = pA; rwa [seteq]
        · intro; rfl
        · intro; exact Or.inl rfl
        · rintro ⟨none,_⟩
          obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
          exact (Finset.mem_filter.mp (sub hi)).2 (by simpa [hi] using none i)
      refine ⟨mem_famP_iff.mpr ⟨1,hsF⟩,?_,?_⟩
      · have h := (signed_le_f x sub).mpr sub
        change pLe (fSigned x S) (fSigned x (poSet x)) = true at h
        rwa [full] at h
      · intro eq; have se := congrArg poSet eq; rw [seteq] at se
        exact lt.ne (congrArg Finset.card se)
  let B := coordRange (famP a b c pA pB κ) none (some x)
  have cm := @CMdim_order_chart _ _ (coordinateOrder a b c) _ _ (inferInstance : LinearOrder (El a b c))
    (enumOrder _) B Z.carrier (fSigned x) ch (fun _ hu _ _ => signed_le_f x (mem_paritySelection.mp hu).1)
    _ ⟨hz.1,Z.cm _,hz.2⟩
  exact cm.2.1

end Residual

namespace Residual

private def clearE (u : Fin c) (z : El a b c) : El a b c :=
  .mk (poCoord z) (noCoord z) (fun i => if i = u then .bot else peCoord z i)

private theorem clear_le (u : Fin c) (z : El a b c) : pLe (clearE u z) z = true := by
  cases z with
  | mk p n e =>
    apply pLe_mk.mpr
    exact ⟨fun i => wo_refl _,fun i => wo_refl _,fun i => by split <;> first | rfl | exact we_refl _⟩

private theorem le_clear {u : Fin c} {x y : El a b c} (hx : peCoord x u = .bot) (h : pLe x y = true) :
    pLe x (clearE u y) = true := by
  cases x with
  | mk p n e =>
    obtain ⟨hp,hn,he⟩ := projections h
    apply pLe_mk.mpr
    exact ⟨hp,hn,fun i => by split <;> rename_i eq <;> first | exact he i | subst i; change e u = .bot at hx; rw [hx]; rfl⟩

private theorem clear_lt {u : Fin c} {z : El a b c} (hot : peCoord z u ≠ .bot) :
    (coordinateOrder a b c).lt (clearE u z) z := by
  refine c_lt_iff.mpr ⟨clear_le _ _,?_⟩
  intro e
  exact hot (by simpa [clearE,peCoord] using (congrArg (fun x => peCoord x u) e).symm)

private theorem clear_or_atom {u : Fin c} {z : El a b c} {k : Fin 4} (hk : HasKind pA pB κ z k)
    (left : k ≤ 1) (hot : peCoord z u ≠ .bot) :
    HasKind pA pB κ (clearE u z) k ∨ familyRank k z = 1 := by
  obtain ⟨shape,live⟩ := kind_iff.mp hk
  have shapes : Shape k (clearE u z) := by
    refine ⟨shape.1,shape.2.1,fun i => ?_⟩
    by_cases h : i = u
    · simp only [clearE,peCoord,h,ite_true]
      exact (by decide : ∀ j : Fin 4, j ≤ 1 → peOK j .bot) k left
    · simpa only [clearE,peCoord,if_neg h] using shape.2.2 i
  have cc : peSet k (clearE u z) = (peSet k z).erase u := by
    ext i
    simp only [peSet,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    change (peMark k (if i = u then .bot else peCoord z i) = true) ↔ _
    by_cases h : i = u
    · subst i
      have hb := (by decide : ∀ j : Fin 4, j ≤ 1 → ¬ peMark j .bot) k left
      simp [hb]
    · simp [h]
  have hu : u ∈ peSet k z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(by decide :
    ∀ j : Fin 4, ∀ v : WE, j ≤ 1 → peOK j v → v ≠ .bot → peMark j v) _ _ left (shape.2.2 u) hot⟩
  have card : ((peSet k z).erase u).card + 1 = (peSet k z).card := Finset.card_erase_add_one hu
  have allshape : rowValid k pA pB κ (poSet z).card (noSet z).card ((peSet k z).erase u).card c ∨ familyRank k z = 1 := by
    fin_cases k
    · change κ = true ∧ 0 < _ at live
      change (κ = true ∧ 0 < _) ∨ 0 + (peSet 0 z).card = 1
      by_cases h : 0 < ((peSet 0 z).erase u).card
      · exact Or.inl ⟨live.1,h⟩
      · right; change ((peSet 0 z).erase u).card + 1 = (peSet 0 z).card at card
        change 0 + (peSet 0 z).card = 1; omega
    · change _ % 2 = pA ∧ (0 < _ ∨ 0 < _) at live
      change (_ % 2 = pA ∧ (0 < (poSet z).card ∨ 0 < ((peSet 1 z).erase u).card)) ∨
        ((poSet z).card+1)/2 + (peSet 1 z).card = 1
      by_cases h : 0 < (poSet z).card ∨ 0 < ((peSet 1 z).erase u).card
      · exact Or.inl ⟨live.1,h⟩
      · right; push_neg at h
        change ((peSet 1 z).erase u).card + 1 = (peSet 1 z).card at card
        change ((poSet z).card + 1)/2 + (peSet 1 z).card = 1; omega
    · exact False.elim ((by decide : ¬ (2 : Fin 4) ≤ 1) left)
    · exact False.elim ((by decide : ¬ (3 : Fin 4) ≤ 1) left)
  rcases allshape with hv | atom
  · exact Or.inl (kind_iff.mpr ⟨shapes,by rw [cc]; exact hv⟩)
  · exact Or.inr atom

private theorem below_F_occupied {x : El a b c} (adm : Admissible a b pA pB κ) (hf : HasKind pA pB κ x 1)
    (u : Fin c) (occupied : peCoord x u ≠ .bot) (ih : SmallerCM (a+b+c))
    (pos : 0 < F1.dim (coordComplex (coordRange (famP a b c pA pB κ) none (some x)))) :
    F11.LowerVanishing (coordComplex (coordRange (famP a b c pA pB κ) none (some x))) := by
  classical
  let O := coordinateOrder a b c
  let ord := (inferInstance : LinearOrder (El a b c))
  let A := famP a b c pA pB κ
  let J := coordRange A none (some x)
  let cold := J.filter (fun v => peCoord v u = .bot)
  let t := F1.dim (coordComplex J)
  let r := @rankOf a b c pA pB κ
  have xm : x ∈ A := mem_famP_iff.mpr ⟨_,hf⟩
  have ox : coordinateBounds A none (some x) := by simpa [coordinateBounds,properBounds] using xm
  have dt : t = (r x : ℤ) - 2 := by simpa [t,J,r] using (coordinate_range_grade adm ox).2
  have rkind {v : El a b c} {k : Fin 4} (h : HasKind pA pB κ v k) : r v = familyRank k v := by
    have hv := mem_famP_iff.mpr ⟨k,h⟩
    exact congrArg (fun j => familyRank j v) ((unique_kind adm hv).unique (kindOf_spec hv) h)
  have cs : ∀ {v}, v ∈ J ↔ v ∈ A ∧ O.lt v x := by intro v; simp [J,coordRange,mem_openRange,O]
  have hstrict {v w : El a b c} (vm : v ∈ A) (wm : w ∈ A) (lt : O.lt v w) : r v < r w :=
    familyRank_strict adm (kindOf_spec vm) (kindOf_spec wm) (c_lt_iff.mp lt).1 (c_lt_iff.mp lt).2
  have hasX : HasKind pA pB κ (clearE u x) 1 := by
    apply (clear_or_atom hf (by decide) occupied).resolve_right
    have rk := rkind hf
    change 0 < t at pos
    omega
  have cx : clearE u x ∈ cold := Finset.mem_filter.mpr ⟨cs.mpr ⟨mem_famP_iff.mpr ⟨_,hasX⟩,clear_lt occupied⟩,by simp [clearE,peCoord]⟩
  apply @Peeling.add_upper _ O _ ord J cold (Finset.filter_subset ..) t r
    (fun _ hy _ hz lt => hstrict (cs.mp hy).1 (cs.mp hz).1 lt)
  · apply @Peeling.cone _ O _ ord cold (clearE u x) cx
    intro v hv
    obtain ⟨vJ,off⟩ := Finset.mem_filter.mp hv
    exact Or.inl (le_clear off (c_lt_iff.mp (cs.mp vJ).2).1)
  · intro z zJ hot
    obtain ⟨zm,zx⟩ := cs.mp zJ
    have on : peCoord z u ≠ .bot := fun off => hot (Finset.mem_filter.mpr ⟨zJ,off⟩)
    obtain ⟨k,hk⟩ := mem_famP_iff.mp zm
    have kj := kinds_mono adm hk hf (c_lt_iff.mp zx).1
    obtain h | h := clear_or_atom hk kj on
    · left
      have cz := clear_lt on
      have cJ := cs.mpr ⟨mem_famP_iff.mpr ⟨_,h⟩,@lt_trans _ O.toPreorder _ _ _ cz zx⟩
      refine ⟨clearE u z,Finset.mem_filter.mpr ⟨cJ,by simp [clearE,peCoord]⟩,cz,?_⟩
      intro y yc yz
      exact le_clear (Finset.mem_filter.mp yc).2 (c_lt_iff.mp yz).1
    · right
      have rz : r z = 1 := (rkind hk).trans h
      constructor
      · intro y yc yz
        have ym := (cs.mp (Finset.mem_filter.mp yc).1).1
        have lo := (familyRank_bounds adm (kindOf_spec ym)).1
        have lt := hstrict ym zm yz
        change 0 < r y at lo
        omega
      · let I := coordRange A (some z) (some x)
        have eq : @Finset.filter _ (fun v => O.lt z v) (Classical.decPred _) J = I := by
          ext v; simp [I,J,coordRange,mem_openRange,O]; tauto
        have bounds : coordinateBounds A (some z) (some x) := by
          simpa [coordinateBounds,properBounds] using And.intro zm (And.intro xm zx)
        have di : F1.dim (coordComplex I) = t-1 := by
          have e := (coordinate_range_grade adm bounds).2
          change F1.dim (coordComplex I) = (r x : ℤ) - (r z : ℤ) - 2 at e
          omega
        have run (s : Side) (side : s = .cap ∨ s = .front) (tag : HasKind pA pB κ z s.tag) :
            F11.LowerVanishing (coordComplex I) := by
          have q : ∀ w ∈ some x, w ∈ carrier s z pA pB κ := by
            intro w hw
            obtain rfl := Option.mem_some_iff.mp hw
            apply mem_carrier.mpr
            rcases side with rfl | rfl <;> exact ⟨xm,(c_lt_iff.mp zx).1,(c_lt_iff.mp zx).2.symm⟩
          have sm := segment_from_smaller s adm tag (some x) q ih
          rcases side with rfl | rfl <;> exact sm
        have lower : F11.LowerVanishing (coordComplex I) := by
          by_cases k0 : k = 0
          · subst k; exact run .cap (Or.inl rfl) hk
          · have k1 : k = 1 := Fin.ext (by omega)
            subst k; exact run .front (Or.inr rfl) hk
        intro i hi
        convert lower i (by omega) using 3

end Residual

namespace Residual

def backwards {V : Type} (o : PartialOrder V) : PartialOrder V :=
  letI := o
  inferInstanceAs (PartialOrder (OrderDual V))

theorem reverse_complex {V : Type} (o : PartialOrder V) (A : Finset V) :
    @orderComplex _ (backwards o) A = @orderComplex _ o A := by
  ext C; simp only [mem_orderComplex]
  exact and_congr_right fun _ => ⟨fun h x hx y hy => (h x hx y hy).symm,fun h x hx y hy => (h x hx y hy).symm⟩

private def tSigned (x : El a b c) (S : Finset (Fin b)) : El a b c :=
  .mk (fun _ => .T) (fun i => if i ∈ S then noCoord x i else .T) (fun _ => .top)

private theorem noSet_tSigned (x : El a b c) (S : Finset (Fin b)) (sub : S ⊆ noSet x) :
    noSet (tSigned x S) = S := by
  ext i
  by_cases hi : i ∈ S
  · have h := (Finset.mem_filter.mp (sub hi)).2
    simp [tSigned,noSet,noCoord,hi] at h ⊢
    exact h
  · simp [tSigned,noSet,noCoord,hi]

private theorem signed_le_t (x : El a b c) {S B : Finset (Fin b)} (sub : S ⊆ noSet x) :
    pLe (tSigned x B) (tSigned x S) = true ↔ S ⊆ B := by
  constructor
  · intro h i hi
    have hn := (projections h).2.1 i
    by_contra hb
    have hz : noCoord x i = .T := by
      have h' : WO.T.le (noCoord x i) = true := by simpa [tSigned,noCoord,hi,hb] using hn
      exact (by decide : ∀ v : WO, WO.T.le v → v = .T) _ h'
    exact (Finset.mem_filter.mp (sub hi)).2 hz
  · intro h
    apply pLe_mk.mpr
    refine ⟨fun _ => rfl,fun i => ?_,fun _ => rfl⟩
    by_cases hi : i ∈ S
    · simp [hi,h hi,wo_refl]
    · simp only [if_neg hi]; exact (by decide : ∀ v : WO, v.le .T) _

private theorem t_signed_full {x : El a b c} (ht : HasKind pA pB κ x 3)
    (empty : ∀ i, peCoord x i = .top) : tSigned x (noSet x) = x := by
  obtain ⟨hp,_,_⟩ := allowed_coords ht
  apply coord_ext
  · funext i; exact (of_decide_eq_true (hp i)).symm
  · funext i
    change (if i ∈ noSet x then noCoord x i else .T) = noCoord x i
    simp only [noSet,Finset.mem_filter,Finset.mem_univ,true_and]; split <;> simp_all
  · funext i; exact (empty i).symm

private theorem above_T_bare {x : El a b c} (adm : Admissible a b pA pB κ) (ht : HasKind pA pB κ x 3)
    (empty : ∀ i, peCoord x i = .top) :
    F1.IsCM (coordComplex (coordRange (famP a b c pA pB κ) (some x) none)) := by
  classical
  let W := noSet x
  let Z := paritySelection W pB
  have full := t_signed_full ht empty
  have positive {v : El a b c} (hv : HasKind pA pB κ v 3) (eb : ∀ i, peCoord v i = .top) : 0 < (noSet v).card := by
    obtain h | h := (mark_pos hv).2.2 rfl
    · exact h
    · have eq : peSet 3 v = Finset.univ := by ext i; simp [peSet,peMark,eb]
      simp [eq] at h
  have hz := Z.pure_dim (enumOrder _) (Finset.card_pos.mp (positive ht empty))
  have ch (v : El a b c) : v ∈ coordRange (famP a b c pA pB κ) (some x) none ↔
      ∃ S ∈ Z.carrier, v = tSigned x S := by
    simp only [coordRange,mem_openRange,c_lt_iff,Option.not_mem_none,forall_false,implies_true,Option.mem_some_iff,forall_eq',and_true]
    constructor
    · rintro ⟨vm,le,ne⟩
      obtain ⟨k,hk⟩ := mem_famP_iff.mp vm
      have kj := kinds_mono adm ht hk le
      obtain ⟨_,nn,pe⟩ := projections le
      have eb : ∀ i, peCoord v i = .top := fun i => (by decide : ∀ w : WE, WE.top.le w → w = .top) _ (by simpa only [empty] using pe i)
      have ko : k = 3 := Fin.ext (by omega)
      subst k
      have sub := (coord_subsets adm ht hk le).2.1
      have inv : tSigned x (noSet v) = v := by
        apply coord_ext
        · funext i; exact (of_decide_eq_true ((allowed_coords hk).1 i)).symm
        · funext i
          have vv := (allowed_coords hk).2.1 i
          have xx := (allowed_coords ht).2.1 i
          change (if i ∈ noSet v then noCoord x i else .T) = noCoord v i
          simp only [noSet,Finset.mem_filter,Finset.mem_univ,true_and]
          exact (by decide : ∀ u w : WO, noOK 3 u → noOK 3 w → w.le u → (if u ≠ .T then w else .T) = u) _ _ vv xx (nn i)
        · funext i; exact (eb i).symm
      have lt : (noSet v).card < W.card := by
        by_contra! h
        exact ne ((inv.symm.trans ((congrArg (tSigned x) (Finset.eq_of_subset_of_card_le sub h)).trans full)).symm)
      exact ⟨noSet v,mem_paritySelection.mpr ⟨sub,positive hk eb,lt,(coord_sizes hk).2⟩,inv.symm⟩
    · rintro ⟨S,hs,rfl⟩
      obtain ⟨sub,hp,lt,par⟩ := mem_paritySelection.mp hs
      have seteq := noSet_tSigned x S sub
      have hsT : HasKind pA pB κ (tSigned x S) 3 := by
        apply mkT
        · intro; rfl
        · intro i; split <;> first | exact of_decide_eq_true ((allowed_coords ht).2.1 i) | decide
        · change (noSet (tSigned x S)).card % 2 = pB; rwa [seteq]
        · intro; exact Or.inl rfl
        · rintro ⟨none,_⟩
          obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
          exact (Finset.mem_filter.mp (sub hi)).2 (by simpa [hi] using none i)
      refine ⟨mem_famP_iff.mpr ⟨3,hsT⟩,?_,?_⟩
      · have e := (signed_le_t x sub).mpr sub
        change pLe (tSigned x (noSet x)) (tSigned x S) = true at e
        rwa [full] at e
      · intro eq; have se := congrArg noSet eq.symm; rw [seteq] at se
        exact lt.ne (congrArg Finset.card se)
  let B := coordRange (famP a b c pA pB κ) (some x) none
  have cm := @CMdim_order_chart _ _ (backwards (coordinateOrder a b c)) _ _ (inferInstance : LinearOrder (El a b c))
    (enumOrder _) B Z.carrier (tSigned x) ch (fun _ hu _ _ => signed_le_t x (mem_paritySelection.mp hu).1)
    _ ⟨hz.1,Z.cm _,hz.2⟩
  rw [reverse_complex] at cm
  exact cm.2.1

end Residual

namespace Residual

private def raiseE (u : Fin c) (z : El a b c) : El a b c :=
  .mk (poCoord z) (noCoord z) (fun i => if i = u then .top else peCoord z i)

private theorem le_raise (u : Fin c) (z : El a b c) : pLe z (raiseE u z) = true := by
  cases z with
  | mk p n e =>
    apply pLe_mk.mpr
    exact ⟨fun i => wo_refl _,fun i => wo_refl _,fun i => by
      split <;> first | exact (by decide : ∀ w : WE, w.le .top) _ | exact we_refl _⟩

private theorem raise_le {u : Fin c} {x y : El a b c} (hy : peCoord y u = .top) (h : pLe x y = true) :
    pLe (raiseE u x) y = true := by
  cases y with
  | mk p n e =>
    obtain ⟨hp,hn,he⟩ := projections h
    apply pLe_mk.mpr
    exact ⟨hp,hn,fun i => by split <;> rename_i eq <;> first | exact he i | subst i; change e u = .top at hy; rw [hy]; rfl⟩

private theorem lt_raise {u : Fin c} {z : El a b c} (hot : peCoord z u ≠ .top) :
    (coordinateOrder a b c).lt z (raiseE u z) := by
  refine c_lt_iff.mpr ⟨le_raise _ _,?_⟩
  intro e
  exact hot (by simpa [raiseE,peCoord] using congrArg (fun x => peCoord x u) e)

private theorem raise_or_coatom {u : Fin c} {z : El a b c} (hk : HasKind pA pB κ z 3)
    (hot : peCoord z u ≠ .top) :
    HasKind pA pB κ (raiseE u z) 3 ∨ familyRank 3 z = a/2+b/2+c+1 := by
  obtain ⟨shape,live⟩ := kind_iff.mp hk
  have shapes : Shape 3 (raiseE u z) := by
    refine ⟨shape.1,shape.2.1,fun i => ?_⟩
    by_cases h : i = u
    · simp only [raiseE,peCoord,h,ite_true]; decide
    · simpa only [raiseE,peCoord,if_neg h] using shape.2.2 i
  have cc : peSet 3 (raiseE u z) = insert u (peSet 3 z) := by
    ext i
    simp only [peSet,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
    change (peMark 3 (if i = u then .top else peCoord z i) = true) ↔ _
    by_cases h : i = u <;> simp [h,peMark]
  have hu : u ∉ peSet 3 z := fun h => hot (of_decide_eq_true (Finset.mem_filter.mp h).2)
  have card := Finset.card_insert_of_notMem hu
  have bound : (insert u (peSet 3 z)).card ≤ c := by simpa using Finset.card_le_univ (insert u (peSet 3 z))
  change _ % 2 = pB ∧ (0 < _ ∨ _ < c) at live
  by_cases h : 0 < (noSet z).card ∨ (insert u (peSet 3 z)).card < c
  · left; apply kind_iff.mpr
    refine ⟨shapes,?_⟩
    change (noSet z).card % 2 = pB ∧ (0 < (noSet z).card ∨ (peSet 3 (raiseE u z)).card < c)
    rw [cc]; exact ⟨live.1,h⟩
  · right; push_neg at h
    change a/2+(b/2-((noSet z).card+1)/2)+2+(peSet 3 z).card = _
    omega

private theorem above_T_occupied {x : El a b c} (adm : Admissible a b pA pB κ) (ht : HasKind pA pB κ x 3)
    (u : Fin c) (occupied : peCoord x u ≠ .top) (ih : SmallerCM (a+b+c))
    (pos : 0 < F1.dim (coordComplex (coordRange (famP a b c pA pB κ) (some x) none))) :
    F11.LowerVanishing (coordComplex (coordRange (famP a b c pA pB κ) (some x) none)) := by
  classical
  let O := coordinateOrder a b c
  let R := backwards O
  let ord := (inferInstance : LinearOrder (El a b c))
  let A := famP a b c pA pB κ
  let J := coordRange A (some x) none
  let cold := J.filter (fun v => peCoord v u = .top)
  let t := F1.dim (coordComplex J)
  let r := @rankOf a b c pA pB κ
  let n := a/2+b/2+c+2
  have xm : x ∈ A := mem_famP_iff.mpr ⟨_,ht⟩
  have ox : coordinateBounds A (some x) none := by simpa [coordinateBounds,properBounds] using xm
  have dt : t = (n : ℤ) - (r x : ℤ) - 2 := by simpa [t,J,r,n] using (coordinate_range_grade adm ox).2
  have rkind {v : El a b c} (h : HasKind pA pB κ v 3) : r v = familyRank 3 v := by
    have hv := mem_famP_iff.mpr ⟨3,h⟩
    exact congrArg (fun j => familyRank j v) ((unique_kind adm hv).unique (kindOf_spec hv) h)
  have cs : ∀ {v}, v ∈ J ↔ v ∈ A ∧ O.lt x v := by intro v; simp [J,coordRange,mem_openRange,O]
  have hstrict {v w : El a b c} (vm : v ∈ A) (wm : w ∈ A) (lt : O.lt v w) : r v < r w :=
    familyRank_strict adm (kindOf_spec vm) (kindOf_spec wm) (c_lt_iff.mp lt).1 (c_lt_iff.mp lt).2
  have bound {v} (vm : v ∈ A) : r v ≤ a/2+b/2+c+1 := (familyRank_bounds adm (kindOf_spec vm)).2
  have hasX : HasKind pA pB κ (raiseE u x) 3 := by
    apply (raise_or_coatom ht occupied).resolve_right
    have rk := rkind ht
    change 0 < t at pos
    dsimp [n] at dt; omega
  have cx : raiseE u x ∈ cold := Finset.mem_filter.mpr ⟨cs.mpr ⟨mem_famP_iff.mpr ⟨_,hasX⟩,lt_raise occupied⟩,by simp [raiseE,peCoord]⟩
  change @Peeling.Below _ O ord J t
  rw [show @Peeling.Below _ O ord J t ↔ @Peeling.Below _ R ord J t by
    unfold Peeling.Below; rw [reverse_complex]]
  apply @Peeling.add_upper _ R _ ord J cold (Finset.filter_subset ..) t (fun v => n-r v)
  · intro v hv w hw lt
    have hh := hstrict (cs.mp hw).1 (cs.mp hv).1 lt
    have h := bound (cs.mp hv).1; dsimp [n]; omega
  · apply @Peeling.cone _ R _ ord cold (raiseE u x) cx
    intro v hv
    obtain ⟨vJ,off⟩ := Finset.mem_filter.mp hv
    exact Or.inl (raise_le off (c_lt_iff.mp (cs.mp vJ).2).1)
  · intro z zJ hot
    obtain ⟨zm,xz⟩ := cs.mp zJ
    have on : peCoord z u ≠ .top := fun off => hot (Finset.mem_filter.mpr ⟨zJ,off⟩)
    obtain ⟨k,hk⟩ := mem_famP_iff.mp zm
    have kj := kinds_mono adm ht hk (c_lt_iff.mp xz).1
    have ke : k = 3 := Fin.ext (by omega)
    subst k
    obtain h | h := raise_or_coatom hk on
    · left
      have cz := lt_raise on
      have cJ := cs.mpr ⟨mem_famP_iff.mpr ⟨_,h⟩,@lt_trans _ O.toPreorder _ _ _ xz cz⟩
      refine ⟨raiseE u z,Finset.mem_filter.mpr ⟨cJ,by simp [raiseE,peCoord]⟩,cz,?_⟩
      intro y yc yz
      exact raise_le (Finset.mem_filter.mp yc).2 (c_lt_iff.mp yz).1
    · right
      have rz := (rkind hk).trans h
      constructor
      · intro y yc yz
        have ym := (cs.mp (Finset.mem_filter.mp yc).1).1
        have by' := bound ym
        have lt := hstrict zm ym yz
        omega
      · let I := coordRange A (some x) (some z)
        have eq : @Finset.filter _ (fun v => R.lt z v) (Classical.decPred _) J = I := by
          ext v
          change (v ∈ J.filter (fun y => O.lt y z)) ↔ _
          simp [I,J,coordRange,mem_openRange,and_assoc]
        have bounds : coordinateBounds A (some x) (some z) := by
          simpa [coordinateBounds,properBounds] using And.intro xm (And.intro zm xz)
        have di : F1.dim (coordComplex I) = t-1 := by
          have e := (coordinate_range_grade adm bounds).2
          change F1.dim (coordComplex I) = (r z : ℤ) - (r x : ℤ) - 2 at e
          dsimp [n] at dt; omega
        have q : ∀ w ∈ some x, w ∈ carrier .rear z pA pB κ := by
          intro w hw; obtain rfl := Option.mem_some_iff.mp hw
          exact mem_carrier.mpr ⟨xm,(c_lt_iff.mp xz).1,(c_lt_iff.mp xz).2⟩
        have lower : F11.LowerVanishing (coordComplex I) := segment_from_smaller .rear adm hk (some x) q ih
        intro i hi
        rw [show @orderComplex _ R _ = @orderComplex _ O _ from reverse_complex O _]
        convert lower i (by omega) using 3

end Residual

namespace Residual

/-- A strict principal ideal below an F-label, including labels with nonempty PE support. -/
theorem below_F_lower {x : El a b c} (adm : Admissible a b pA pB κ)
    (hf : isF pA x = true) (ih : SmallerCM (a+b+c))
    (pos : 0 < F1.dim (coordComplex (coordRange (famP a b c pA pB κ) none (some x)))) :
    F11.LowerVanishing (coordComplex (coordRange (famP a b c pA pB κ) none (some x))) := by
  classical
  by_cases h : ∀ i, peCoord x i = .bot
  · exact lower_from_cm (below_F_bare adm hf h)
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    exact below_F_occupied adm hf i hi ih pos

/-- A strict principal filter above a T-label, in the original order. -/
theorem above_T_lower {x : El a b c} (adm : Admissible a b pA pB κ)
    (ht : isT pB x = true) (ih : SmallerCM (a+b+c))
    (pos : 0 < F1.dim (coordComplex (coordRange (famP a b c pA pB κ) (some x) none))) :
    F11.LowerVanishing (coordComplex (coordRange (famP a b c pA pB κ) (some x) none)) := by
  classical
  by_cases h : ∀ i, peCoord x i = .top
  · exact lower_from_cm (above_T_bare adm ht h)
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    exact above_T_occupied adm ht i hi ih pos

/-- The three unbounded cases in the induction on the number of coordinates. -/
inductive DOrWhole : Option (El a b c) → Option (El a b c) → Prop
  | whole : DOrWhole none none
  | below (x) (hd : isD x = true) : DOrWhole none (some x)
  | above (x) (hd : isD x = true) : DOrWhole (some x) none

theorem cmadm_of_D_and_whole
    (h : ∀ (a b c pA pB : ℕ) (κ : Bool), Admissible a b pA pB κ → SmallerCM (a+b+c) →
      ∀ lo hi, coordinateBounds (famP a b c pA pB κ) lo hi → DOrWhole lo hi →
      let K := coordComplex (coordRange (famP a b c pA pB κ) lo hi)
      0 < F1.dim K → F11.LowerVanishing K) : L40ADM.CMADM := by
  apply cmadm_of_core
  intro a b c pA pB κ adm ih lo hi ends core
  dsimp only
  intro pos
  cases core with
  | whole => exact h _ _ _ _ _ _ adm ih _ _ ends .whole pos
  | belowF x hf => exact below_F_lower adm hf ih pos
  | belowD x hd => exact h _ _ _ _ _ _ adm ih _ _ ends (.below _ hd) pos
  | aboveT x ht => exact above_T_lower adm ht ih pos
  | aboveD x hd => exact h _ _ _ _ _ _ adm ih _ _ ends (.above _ hd) pos

end Residual

namespace Residual
private theorem CM_order_chart {V U : Type} [PartialOrder V] [PartialOrder U] [Nonempty U]
    (ordV : LinearOrder V) (ordU : LinearOrder U) (A : Finset V) (B : Finset U) (g : U → V)
    (vertices : ∀ x, x ∈ A ↔ ∃ u ∈ B, x = g u)
    (order : ∀ u ∈ B, ∀ v ∈ B, g u ≤ g v ↔ u ≤ v)
    (hB : @F1.IsCM U ordU (orderComplex B)) : @F1.IsCM V ordV (orderComplex A) := by
  classical
  let f (x : V) := if hx : x ∈ A then ((vertices x).mp hx).choose else Classical.ofNonempty
  have inv {x} (hx : x ∈ A) : f x ∈ B ∧ x = g (f x) := by
    simpa [f, hx] using ((vertices x).mp hx).choose_spec
  have img {u} (hu : u ∈ B) : g u ∈ A := (vertices _).mpr ⟨u,hu,rfl⟩
  have inv' {u} (hu : u ∈ B) : f (g u) = u := by
    obtain ⟨ht,he⟩ := inv (img hu)
    exact le_antisymm ((order _ ht _ hu).mp he.symm.le) ((order _ hu _ ht).mp he.le)
  apply (@F11.simpIso_isCM _ _ ordV ordU _ _ ?_).mpr hB
  apply @simpIso_of_maps _ _ ordV ordU _ _ (orderComplex_isComplex A) (orderComplex_isComplex B) f g
  · intro C hc
    obtain ⟨hs,hp⟩ := mem_orderComplex.mp hc
    apply mem_orderComplex.mpr
    refine ⟨Finset.image_subset_iff.mpr (fun x hx => (inv (hs hx)).1),?_⟩
    rintro _ hh _ hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨tx,ex⟩ := inv (hs hx)
    obtain ⟨ty,ey⟩ := inv (hs hy)
    exact (hp x hx y hy).imp (fun h => (order _ tx _ ty).mp (ex ▸ ey ▸ h))
      (fun h => (order _ ty _ tx).mp (ex ▸ ey ▸ h))
  · intro C hc
    obtain ⟨hs,hp⟩ := mem_orderComplex.mp hc
    apply mem_orderComplex.mpr
    refine ⟨Finset.image_subset_iff.mpr (fun x hx => img (hs hx)),?_⟩
    rintro _ hh _ hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact (hp x hx y hy).imp (order _ (hs hx) _ (hs hy)).mpr (order _ (hs hy) _ (hs hx)).mpr
  · exact fun _ h _ hx => (inv ((mem_orderComplex.mp h).1 hx)).2.symm
  · exact fun _ h _ hx => inv' ((mem_orderComplex.mp h).1 hx)

private def replaceE (u : Fin c) (w : WE) (z : El a b c) : El a b c :=
  .mk (poCoord z) (noCoord z) (Function.update (peCoord z) u w)

private theorem replace_at (u : Fin c) (w : WE) (z : El a b c) : peCoord (replaceE u w z) u = w :=
  Function.update_self ..
private theorem replace_same (u : Fin c) (z : El a b c) : replaceE u (peCoord z u) z = z := by
  refine coord_ext ?_ ?_ ?_ <;> try rfl
  exact Function.update_eq_self ..
private theorem replace_twice (u : Fin c) (w w' : WE) (z : El a b c) : replaceE u w' (replaceE u w z) = replaceE u w' z := by
  refine coord_ext ?_ ?_ ?_ <;> try rfl
  exact Function.update_idem ..
private theorem replace_le {u : Fin c} {v z : El a b c} {w w' : WE}
    (h : pLe v z = true) (hw : w.le w' = true) : pLe (replaceE u w v) (replaceE u w' z) = true := by
  obtain ⟨p,n,e⟩ := projections h
  apply pLe_mk.mpr
  exact ⟨p,n,fun i => by by_cases hi : i = u <;> simp [Function.update,hi,hw,e]⟩
private theorem replace_one_le {u : Fin c} {v z : El a b c} {w : WE}
    (h : pLe v z = true) (hw : w.le (peCoord z u) = true) : pLe (replaceE u w v) z = true := by
  simpa only [replace_same] using replace_le (u := u) h hw
private theorem le_replace_one {u : Fin c} {v z : El a b c} {w : WE}
    (h : pLe v z = true) (hw : (peCoord v u).le w = true) : pLe v (replaceE u w z) = true := by
  simpa only [replace_same] using replace_le (u := u) h hw
private theorem le_self' (v : El a b c) : pLe v v = true := (coordinateOrder ..).le_refl v
private theorem replace_shape {u : Fin c} {w : WE} {v : El a b c} {k : Fin 4}
    (h : Shape k v) (hw : peOK k w) : Shape k (replaceE u w v) :=
  ⟨h.1,h.2.1,fun i => by
    by_cases hi : i = u
    · subst i; simpa only [replace_at] using hw
    · simpa only [replaceE,peCoord,Function.update_of_ne hi] using h.2.2 i⟩
private theorem replace_D {u : Fin c} {w : WE} {v : El a b c} (h : HasKind pA pB κ v 2) (hw : peOK 2 w) :
    HasKind pA pB κ (replaceE u w v) 2 := kind_iff.mpr ⟨replace_shape (allowed_coords h) hw,trivial⟩

private theorem r_eq {x : El a b c} {k : Fin 4} (adm : Admissible a b pA pB κ) (hk : HasKind pA pB κ x k) :
    rankOf pA pB κ x = familyRank k x := by
  have hv := mem_famP_iff.mpr ⟨k,hk⟩
  exact congrArg (fun j => familyRank j x) ((unique_kind adm hv).unique (kindOf_spec hv) hk)

private theorem facts_D {v : El a b c} (h : isD v = true) :
    poSet v = Finset.univ ∧ noSet v = Finset.univ := by
  have shape := @allowed_coords _ _ _ 0 0 false v 2 h
  constructor
  · ext i; simp only [poSet,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (by decide : ∀ s : WO, poOK 2 s → s ≠ .z) _ (shape.1 i)
  · ext i; simp only [noSet,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (by decide : ∀ s : WO, noOK 2 s → s ≠ .T) _ (shape.2.1 i)

private theorem same_D {v x : El a b c} (hv : isD v = true) (hx : isD x = true) (le : pLe v x)
    (e : ∀ i, peCoord v i = peCoord x i) : v = x := by
  have l := projections le
  have p := @allowed_coords _ _ _ 0 0 false v 2 hv
  have q := @allowed_coords _ _ _ 0 0 false x 2 hx
  exact coord_ext (d_same_signs (fun i => of_decide_eq_true (p.1 i)) (fun i => of_decide_eq_true (q.1 i)) l.1)
    (d_same_signs (fun i => of_decide_eq_true (p.2.1 i)) (fun i => of_decide_eq_true (q.2.1 i)) l.2.1) (funext e)
private theorem below_D_bare {x : El a b c} (adm : Admissible a b pA pB κ) (hd : HasKind pA pB κ x 2)
    (empty : ∀ i, peMark 2 (peCoord x i) = false) :
    F1.IsCM (coordComplex (coordRange (famP a b c pA pB κ) none (some x))) := by
  classical
  let W := poSet x
  let Z := paritySelection W pA
  have full := facts_D hd
  have positive {v : El a b c} (hv : HasKind pA pB κ v 1) (eb : ∀ i, peCoord v i = .bot) : 0 < (poSet v).card := by
    obtain h | h := (mark_pos hv).2.1 rfl
    · exact h
    · have eq : peSet 1 v = ∅ := by ext i; simp [peSet,peMark,eb]
      simp [eq] at h
  have ch (v : El a b c) : v ∈ coordRange (famP a b c pA pB κ) none (some x) ↔
      ∃ S ∈ Z.carrier, v = fSigned x S := by
    simp only [coordRange,mem_openRange,c_lt_iff,Option.not_mem_none,forall_false,implies_true,Option.mem_some_iff,forall_eq',true_and]
    constructor
    · rintro ⟨vm,le,ne⟩
      obtain ⟨k,hk⟩ := mem_famP_iff.mp vm
      have kj := kinds_mono adm hk hd le
      have ⟨pp,_,pe⟩ := projections le
      have kd : k ≠ 2 := by
        rintro rfl
        apply ne (same_D hk hd le (fun i => (by decide : ∀ v x : WE, peOK 2 v → peOK 2 x → peMark 2 x = false → v.le x → v = x)
          _ _ ((allowed_coords hk).2.2 i) ((allowed_coords hd).2.2 i) (empty i) (pe i)))
      have left : k ≤ 1 := by omega
      have eb : ∀ i, peCoord v i = .bot := fun i => (by decide : ∀ k : Fin 4, ∀ v x : WE, k ≤ 1 → peOK k v → peOK 2 x →
        peMark 2 x = false → v.le x → v = .bot) _ _ _ left ((allowed_coords hk).2.2 i) ((allowed_coords hd).2.2 i) (empty i) (pe i)
      have ko : k = 1 := by
        have nz : k ≠ 0 := by
          rintro rfl
          have h := (mark_pos hk).1 rfl
          have eq : peSet 0 v = ∅ := by ext i; simp [peSet,peMark,eb]
          simp [eq] at h
        exact Fin.ext (by omega)
      subst k
      have sub := (coord_subsets adm hk hd le).1
      have inv : fSigned x (poSet v) = v := by
        apply coord_ext
        · funext i
          have vv := (allowed_coords hk).1 i
          have xx := (allowed_coords hd).1 i
          have pw := pp i
          change (if i ∈ poSet v then poCoord x i else .z) = poCoord v i
          simp only [poSet,Finset.mem_filter,Finset.mem_univ,true_and]
          exact (by decide : ∀ u w : WO, poOK 1 u → poOK 2 w → u.le w → (if u ≠ .z then w else .z) = u) _ _ vv xx pw
        · funext i; exact (of_decide_eq_true ((allowed_coords hk).2.1 i)).symm
        · funext i; exact (eb i).symm
      have lt : (poSet v).card < W.card := by
        have par : (poSet v).card % 2 = pA := (coord_sizes hk).1
        have card : W.card = a := by simp [W,full.1]
        have bd : (poSet v).card ≤ W.card := Finset.card_le_card sub
        have odd := adm.2.2.1
        omega
      exact ⟨poSet v,mem_paritySelection.mpr ⟨sub,positive hk eb,lt,(coord_sizes hk).1⟩,inv.symm⟩
    · rintro ⟨S,hs,rfl⟩
      obtain ⟨sub,hp,lt,par⟩ := mem_paritySelection.mp hs
      have seteq := poSet_fSigned x S sub
      have hsF : HasKind pA pB κ (fSigned x S) 1 := by
        apply mkF
        · intro i; split <;> first | exact (by decide : ∀ w : WO, poOK 2 w → w ≠ .T) _ ((allowed_coords hd).1 i) | decide
        · change (poSet (fSigned x S)).card % 2 = pA; rwa [seteq]
        · intro; rfl
        · intro; exact Or.inl rfl
        · rintro ⟨none,_⟩
          obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
          exact (Finset.mem_filter.mp (sub hi)).2 (by simpa [hi] using none i)
      refine ⟨mem_famP_iff.mpr ⟨1,hsF⟩,?_,?_⟩
      · cases x with
        | mk p n e =>
          apply pLe_mk.mpr
          exact ⟨fun i => by split <;> first | exact wo_refl _ | rfl,fun i => rfl,fun i => rfl⟩
      · intro eq; have se := congrArg poSet eq; rw [seteq] at se
        exact lt.ne (congrArg Finset.card se)
  let B := coordRange (famP a b c pA pB κ) none (some x)
  have cm := @CM_order_chart _ _ (coordinateOrder a b c) _ _ (inferInstance : LinearOrder (El a b c))
    (enumOrder _) B Z.carrier (fSigned x) ch (fun _ hu _ _ => signed_le_f x (mem_paritySelection.mp hu).1)
    (Z.cm _)
  exact cm

private theorem above_D_bare {x : El a b c} (adm : Admissible a b pA pB κ) (hd : HasKind pA pB κ x 2)
    (empty : ∀ i, peMark 2 (peCoord x i) = true) :
    F1.IsCM (coordComplex (coordRange (famP a b c pA pB κ) (some x) none)) := by
  classical
  let W := noSet x
  let Z := paritySelection W pB
  have full := facts_D hd
  have positive {v : El a b c} (hv : HasKind pA pB κ v 3) (eb : ∀ i, peCoord v i = .top) : 0 < (noSet v).card := by
    obtain h | h := (mark_pos hv).2.2 rfl
    · exact h
    · have eq : peSet 3 v = Finset.univ := by ext i; simp [peSet,peMark,eb]
      simp [eq] at h
  have ch (v : El a b c) : v ∈ coordRange (famP a b c pA pB κ) (some x) none ↔
      ∃ S ∈ Z.carrier, v = tSigned x S := by
    simp only [coordRange,mem_openRange,c_lt_iff,Option.not_mem_none,forall_false,implies_true,Option.mem_some_iff,forall_eq',and_true]
    constructor
    · rintro ⟨vm,le,ne⟩
      obtain ⟨k,hk⟩ := mem_famP_iff.mp vm
      have kj := kinds_mono adm hd hk le
      have ⟨_,nn,pe⟩ := projections le
      have kd : k ≠ 2 := by
        rintro rfl
        apply ne (same_D hd hk le (fun i => (by decide : ∀ x y : WE, peOK 2 x → peOK 2 y → peMark 2 x → x.le y → x = y)
          _ _ ((allowed_coords hd).2.2 i) ((allowed_coords hk).2.2 i) (empty i) (pe i)))
      have ko : k = 3 := Fin.ext (by omega)
      subst k
      have eb : ∀ i, peCoord v i = .top := fun i => (by decide : ∀ x y : WE, peOK 2 x → peOK 3 y → peMark 2 x → x.le y → y = .top)
        _ _ ((allowed_coords hd).2.2 i) ((allowed_coords hk).2.2 i) (empty i) (pe i)
      have sub := (coord_subsets adm hd hk le).2.1
      have inv : tSigned x (noSet v) = v := by
        apply coord_ext
        · funext i; exact (of_decide_eq_true ((allowed_coords hk).1 i)).symm
        · funext i
          have vv := (allowed_coords hk).2.1 i
          have xx := (allowed_coords hd).2.1 i
          change (if i ∈ noSet v then noCoord x i else .T) = noCoord v i
          simp only [noSet,Finset.mem_filter,Finset.mem_univ,true_and]
          exact (by decide : ∀ u w : WO, noOK 3 u → noOK 2 w → w.le u → (if u ≠ .T then w else .T) = u) _ _ vv xx (nn i)
        · funext i; exact (eb i).symm
      have lt : (noSet v).card < W.card := by
        have par : (noSet v).card % 2 = pB := (coord_sizes hk).2
        have card : W.card = b := by simp [W,full.2]
        have bd : (noSet v).card ≤ W.card := Finset.card_le_card sub
        have odd := adm.2.2.2.1
        omega
      exact ⟨noSet v,mem_paritySelection.mpr ⟨sub,positive hk eb,lt,(coord_sizes hk).2⟩,inv.symm⟩
    · rintro ⟨S,hs,rfl⟩
      obtain ⟨sub,hp,lt,par⟩ := mem_paritySelection.mp hs
      have seteq := noSet_tSigned x S sub
      have hsT : HasKind pA pB κ (tSigned x S) 3 := by
        apply mkT
        · intro; rfl
        · intro i; split <;> first | exact (by decide : ∀ w : WO, noOK 2 w → w ≠ .z) _ ((allowed_coords hd).2.1 i) | decide
        · change (noSet (tSigned x S)).card % 2 = pB; rwa [seteq]
        · intro; exact Or.inl rfl
        · rintro ⟨none,_⟩
          obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
          exact (Finset.mem_filter.mp (sub hi)).2 (by simpa [hi] using none i)
      refine ⟨mem_famP_iff.mpr ⟨3,hsT⟩,?_,?_⟩
      · cases x with
        | mk p n e =>
          apply pLe_mk.mpr
          exact ⟨fun i => (by decide : ∀ w : WO, w.le .T) _,fun i => by split <;> first | exact wo_refl _ | exact (by decide : ∀ w : WO, w.le .T) _,fun i => (by decide : ∀ w : WE, w.le .top) _⟩
      · intro eq; have se := congrArg noSet eq.symm; rw [seteq] at se
        exact lt.ne (congrArg Finset.card se)
  let B := coordRange (famP a b c pA pB κ) (some x) none
  have cm := @CM_order_chart _ _ (backwards (coordinateOrder a b c)) _ _ (inferInstance : LinearOrder (El a b c))
    (enumOrder _) B Z.carrier (tSigned x) ch (fun _ hu _ _ => signed_le_t x (mem_paritySelection.mp hu).1)
    (Z.cm _)
  rw [reverse_complex] at cm
  exact cm

/-- An open range with one PE coordinate prescribed by the kind of the vertex. -/
def outside (u : Fin c) := Finset.univ.erase u
private theorem outside_size (u : Fin c) : (outside u).card + 1 = c := by
  simpa [outside] using Finset.card_erase_add_one (Finset.mem_univ u)

private def thin (u : Fin c) (v : El a b c) : El a b (outside u).card :=
  .mk (poCoord v) (noCoord v) (pull (outside u) (peCoord v))

private noncomputable def thicken (u : Fin c) (e : WE) (v : El a b (outside u).card) : El a b c :=
  .mk (poCoord v) (noCoord v) (fill (outside u) (fun _ => e) (peCoord v))

private theorem thin_thick (u : Fin c) (e : WE) (v : El a b (outside u).card) :
    thin u (thicken u e v) = v := by
  apply coord_ext <;> first | rfl | exact pull_fill (outside u) (fun _ => e) (peCoord v)

private theorem thick_thin (u : Fin c) (v : El a b c) :
    thicken u (peCoord v u) (thin u v) = v := by
  refine coord_ext ?_ ?_ ?_ <;> try rfl
  apply fill_pull
  intro i hi
  have eq : i = u := by simpa [outside] using hi
  rw [eq]; rfl

private theorem thick_at (u : Fin c) (e : WE) (v : El a b (outside u).card) :
    peCoord (thicken u e v) u = e := by simp [thicken,peCoord,fill,outside]

private theorem thin_mono (u : Fin c) {v w : El a b c} (le : pLe v w) : pLe (thin u v) (thin u w) := by
  have h := projections le
  exact pLe_mk.mpr ⟨h.1,h.2.1,fun _ => h.2.2 _⟩

private theorem thick_mono (u : Fin c) {v w : El a b (outside u).card} {e f : WE} (ef : e.le f)
    (le : pLe v w) : pLe (thicken u e v) (thicken u f w) := by
  have h := projections le
  exact pLe_mk.mpr ⟨h.1,h.2.1,fill_rel (S := outside u) (fx := fun _ => e) (fy := fun _ => f) (x := peCoord v) (y := peCoord w) (fun x y => WE.le x y = true) (fun _ _ => ef) (h.2.2)⟩

private def neutral (d : WE) (k : Fin 4) : WE := if k ≤ 1 then .bot else if k = 2 then d else .top

private theorem neutral_used (u : Fin c) (v : El a b c) (k : Fin 4) :
    (peSet k v).card = (peSet k (thin u v)).card + (if peMark k (peCoord v u) then 1 else 0) := by
  have sz := outside_size u
  have eq : c - (outside u).card = 1 := by omega
  have h := count_split (outside u) (peMark k) (peCoord v) (peMark k (peCoord v u)) (fun i hi => by
    have e : i = u := by simpa [outside] using hi
    rw [e])
  have bridge {n} (v : El a b n) : count (peMark k) (peCoord v) = (peSet k v).card := by
    apply congrArg Finset.card
    ext i; simp [peSet,count]
  rw [eq,bridge] at h
  change _ = count (peMark k) (peCoord (thin u v)) + _ at h
  rwa [bridge] at h

private theorem neutral_kind_iff (u : Fin c) {v : El a b c} {k : Fin 4} {d : WE} (hd : peOK 2 d)
    (at_u : peCoord v u = neutral d k) :
    HasKind pA pB κ v k ↔ HasKind pA pB κ (thin u v) k := by
  have sz := outside_size u
  have cnt := neutral_used u v k
  rw [at_u] at cnt
  have ok : peOK k (neutral d k) := (by decide : ∀ k : Fin 4, ∀ d : WE, peOK 2 d → peOK k (neutral d k)) k d hd
  have shape : Shape k v ↔ Shape k (thin u v) := by
    constructor
    · exact fun h => ⟨h.1,h.2.1,fun _ => h.2.2 _⟩
    · intro h
      refine ⟨h.1,h.2.1,?_⟩
      have e := congrArg peCoord (thick_thin u v)
      rw [← e]
      apply fill_pred (fun _ w => peOK k w = true)
      · intro _ _; rwa [at_u]
      · exact h.2.2
  rw [kind_iff,kind_iff,shape]
  apply and_congr_right
  intro _
  change rowValid k pA pB κ (poSet v).card (noSet v).card (peSet k v).card c ↔
    rowValid k pA pB κ (poSet v).card (noSet v).card (peSet k (thin u v)).card (outside u).card
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) k with rfl | rfl | rfl | rfl
  · change (κ = true ∧ 0 < _) ↔ (κ = true ∧ 0 < _)
    change (peSet 0 v).card = (peSet 0 (thin u v)).card + 0 at cnt
    rw [cnt,Nat.add_zero]
  · change (_ % 2 = pA ∧ (0 < (poSet v).card ∨ 0 < _)) ↔ (_ % 2 = pA ∧ (0 < (poSet v).card ∨ 0 < _))
    change (peSet 1 v).card = (peSet 1 (thin u v)).card + 0 at cnt
    rw [cnt,Nat.add_zero]
  · rfl
  · change ((noSet v).card % 2 = pB ∧ (0 < (noSet v).card ∨ (peSet 3 v).card < c)) ↔
      ((noSet v).card % 2 = pB ∧ (0 < (noSet v).card ∨ (peSet 3 (thin u v)).card < (outside u).card))
    change (peSet 3 v).card = (peSet 3 (thin u v)).card + 1 at cnt
    omega

abbrev layer (a b c pA pB : ℕ) (κ : Bool) := famP a b c pA pB κ
private noncomputable abbrev knd (pA pB : ℕ) (κ : Bool) (v : El a b c) := kindOf pA pB κ v
theorem knownKind (adm : Admissible a b pA pB κ) {v : El a b c} {k : Fin 4}
    (hk : HasKind pA pB κ v k) : knd pA pB κ v = k :=
  (unique_kind adm (mem_famP_iff.mpr ⟨_,hk⟩)).unique (kindOf_spec (mem_famP_iff.mpr ⟨_,hk⟩)) hk

noncomputable def fibre (u : Fin c) (d : WE) (pA pB : ℕ) (κ : Bool) (P : Finset (El a b c)) :=
  P.filter (fun v => peCoord v u = neutral d (knd pA pB κ v))

private theorem mem_fibre {u : Fin c} {d : WE} {P : Finset (El a b c)} {v} :
    v ∈ fibre u d pA pB κ P ↔ v ∈ P ∧ peCoord v u = neutral d (knd pA pB κ v) := Finset.mem_filter

private noncomputable def lift0 (u : Fin c) (d : WE) (pA pB : ℕ) (κ : Bool) (v : El a b (outside u).card) :=
  thicken u (neutral d (knd pA pB κ v)) v

private theorem lift_mem0 (u : Fin c) {d : WE} (hd : peOK 2 d) (adm : Admissible a b pA pB κ)
    {v : El a b (outside u).card} (vm : v ∈ layer a b _ pA pB κ) :
    lift0 u d pA pB κ v ∈ fibre u d pA pB κ (layer a b c pA pB κ) := by
  have at_u := thick_at u (neutral d (knd pA pB κ v)) v
  have h := (neutral_kind_iff (pA := pA) (pB := pB) (κ := κ) u hd at_u).mpr (by
    rw [thin_thick]; exact kindOf_spec vm)
  exact mem_fibre.mpr ⟨mem_famP_iff.mpr ⟨_,h⟩,by simpa only [lift0,knownKind adm h] using at_u⟩

private theorem thin_mem0 (u : Fin c) {d : WE} (hd : peOK 2 d) (adm : Admissible a b pA pB κ)
    {v : El a b c} (vm : v ∈ fibre u d pA pB κ (layer a b c pA pB κ)) :
    thin u v ∈ layer a b _ pA pB κ ∧ lift0 u d pA pB κ (thin u v) = v := by
  obtain ⟨vm,vu⟩ := mem_fibre.mp vm
  have h := (neutral_kind_iff u hd vu).mp (kindOf_spec vm)
  exact ⟨mem_famP_iff.mpr ⟨_,h⟩,by rw [lift0,knownKind adm h,← vu,thick_thin]⟩

private theorem lift_order0 {u : Fin c} {d : WE} (adm : Admissible a b pA pB κ)
    {v w : El a b (outside u).card} (vm : v ∈ layer a b _ pA pB κ) (wm : w ∈ layer a b _ pA pB κ) :
    pLe (lift0 u d pA pB κ v) (lift0 u d pA pB κ w) = true ↔ pLe v w = true := by
  constructor
  · exact fun h => by simpa only [lift0,thin_thick] using thin_mono u h
  · intro h
    have kj := kinds_mono adm (kindOf_spec vm) (kindOf_spec wm) h
    exact thick_mono u ((by decide : ∀ d : WE, ∀ i j : Fin 4, i ≤ j → (neutral d i).le (neutral d j)) _ _ _ kj) h

private noncomputable def enum (a b c : ℕ) : LinearOrder (El a b c) := inferInstance
private abbrev Van (P : Finset (El a b c)) (t : ℤ) := @Peeling.Below _ (coordinateOrder a b c) (enum a b c) P t

def orient {X : Type} (o : PartialOrder X) (rev : Bool) := if rev then backwards o else o
def flip {X : Type} (rev : Bool) (le : X → X → Bool) (x y : X) := if rev then le y x else le x y
def ordC (a b c : ℕ) (rev : Bool) := orient (coordinateOrder a b c) rev
private theorem oriented_le (rev : Bool) (x y : El a b c) :
    (ordC a b c rev).le x y ↔ flip rev pLe x y = true := by cases rev <;> rfl
private theorem oriented_lt (rev : Bool) (x y : El a b c) :
    (ordC a b c rev).lt x y ↔ flip rev pLe x y = true ∧ x ≠ y := by
  cases rev
  · exact c_lt_iff
  · change (coordinateOrder a b c).lt y x ↔ _
    simpa only [flip,ite_true,ne_comm] using (@c_lt_iff a b c y x)
private theorem oriented_van {P : Finset (El a b c)} (rev : Bool) (t : ℤ) :
    @Peeling.Below _ (ordC a b c rev) (enum a b c) P t ↔ Van P t := by
  cases rev
  · rfl
  · change (∀ i < t, Subsingleton (@F1.homology _ (enum a b c) (@orderComplex _ (backwards (coordinateOrder a b c)) P) i)) ↔ _
    rw [reverse_complex]

private def dimRank (a b c : ℕ) := a/2+b/2+c+2
private noncomputable def depth (rev : Bool) (pA pB : ℕ) (κ : Bool) (v : El a b c) :=
  if rev then dimRank a b c - rankOf pA pB κ v else rankOf pA pB κ v
private theorem depth_pos (rev : Bool) {v : El a b c} (adm : Admissible a b pA pB κ) (hv : v ∈ layer a b c pA pB κ) :
    0 < depth rev pA pB κ v := by
  have h := familyRank_bounds adm (kindOf_spec hv)
  change 1 ≤ rankOf pA pB κ v ∧ rankOf pA pB κ v ≤ _ at h
  cases rev <;> simp [depth,dimRank] <;> omega
private theorem depth_strict (rev : Bool) {v w : El a b c} (adm : Admissible a b pA pB κ)
    (hv : v ∈ layer a b c pA pB κ) (hw : w ∈ layer a b c pA pB κ) (lt : (ordC a b c rev).lt v w) :
    depth rev pA pB κ v < depth rev pA pB κ w := by
  have g {v w : El a b c} (vm : v ∈ layer a b c pA pB κ) (wm : w ∈ layer a b c pA pB κ) (lt : (coordinateOrder a b c).lt v w) :
      rankOf pA pB κ v < rankOf pA pB κ w :=
    familyRank_strict adm (kindOf_spec vm) (kindOf_spec wm) (c_lt_iff.mp lt).1 (c_lt_iff.mp lt).2
  cases rev
  · exact g hv hw lt
  · have h := g hw hv lt
    have b := (familyRank_bounds adm (kindOf_spec hv)).2
    change rankOf pA pB κ v ≤ _ at b
    simp only [depth,ite_true,dimRank]; omega

private def botEnd {X : Type} (rev : Bool) (x : Option X) := if rev then x else none
private def topEnd {X : Type} (rev : Bool) (x : Option X) := if rev then none else x

noncomputable abbrev half (rev : Bool) (pA pB : ℕ) (κ : Bool) (x : Option (El a b c)) :=
  coordRange (layer a b c pA pB κ) (botEnd rev x) (topEnd rev x)
private theorem mem_half {rev : Bool} {x : Option (El a b c)} {v} :
    v ∈ half rev pA pB κ x ↔ v ∈ layer a b c pA pB κ ∧ ∀ z ∈ x, (ordC a b c rev).lt v z := by
  cases rev <;> cases x <;> simp only [half,coordRange,mem_openRange,botEnd,topEnd,Bool.false_eq_true,ite_false,ite_true,Option.mem_some_iff,forall_eq',Option.not_mem_none,forall_false,implies_true,and_true,true_and] <;> rfl
private theorem half_bounds (rev : Bool) {x : Option (El a b c)} (xm : ∀ z ∈ x, z ∈ layer a b c pA pB κ) :
    coordinateBounds (layer a b c pA pB κ) (botEnd rev x) (topEnd rev x) := by
  cases rev <;> simpa [coordinateBounds,properBounds,botEnd,topEnd] using xm
private noncomputable def height (rev : Bool) (pA pB : ℕ) (κ : Bool) (x : Option (El a b c)) :=
  (x.map (depth rev pA pB κ)).getD (dimRank a b c)
private theorem dim_half (rev : Bool) {x : Option (El a b c)} (adm : Admissible a b pA pB κ)
    (xm : ∀ z ∈ x, z ∈ layer a b c pA pB κ) :
    F1.dim (coordComplex (half rev pA pB κ x)) = (height rev pA pB κ x : ℤ)-2 := by
  have h := (coordinate_range_grade adm (half_bounds rev xm)).2
  cases x with
  | none => cases rev <;> simpa [height,dimRank,half,botEnd,topEnd] using h
  | some x =>
    have b := (familyRank_bounds adm (kindOf_spec (xm x rfl))).2
    change rankOf pA pB κ x ≤ _ at b
    cases rev <;> simp_all [height,half,botEnd,topEnd,depth,dimRank] <;> omega

private theorem thin_depth (rev : Bool) {u : Fin c} {d : WE} (adm : Admissible a b pA pB κ) {x : El a b c}
    (hx : HasKind pA pB κ x 2) (slot : peCoord x u = d) (hot : peMark 2 d = !rev) :
    depth rev pA pB κ x = depth rev pA pB κ (thin u x) + 1 := by
  have ok : peOK 2 d := slot ▸ (allowed_coords hx).2.2 u
  have hs := (neutral_kind_iff (k := 2) u ok (show peCoord x u = neutral d 2 from slot)).mp hx
  have used := neutral_used u x 2
  rw [slot,hot] at used
  have size := outside_size u
  have bd := (familyRank_bounds adm hx).2
  have bd' := (familyRank_bounds adm hs).2
  have r (v : El a b c) : familyRank 2 v = a/2+1+(peSet 2 v).card := rfl
  have r' : familyRank 2 (thin u x) = a/2+1+(peSet 2 (thin u x)).card := rfl
  cases rev <;> simp only [depth,Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true,
    r_eq adm hx,r_eq adm hs,dimRank,r,r'] at * <;> omega

private theorem fibre_half_van (rev : Bool) (u : Fin c) (d : WE) (hd : peOK 2 d) (hot : peMark 2 d = !rev)
    {x : Option (El a b c)} (ends : ∀ z ∈ x, HasKind pA pB κ z 2 ∧ peCoord z u = d)
    (adm : Admissible a b pA pB κ) (ih : SmallerCM (a+b+c)) :
    Van (fibre u d pA pB κ (half rev pA pB κ x)) ((height rev pA pB κ x : ℤ)-3) := by
  classical
  let y := x.map (thin u)
  let P := half rev pA pB κ x
  let Q := half rev pA pB κ y
  let f := @lift0 a b c u d pA pB κ
  let A := layer a b c pA pB κ
  let B := layer a b (outside u).card pA pB κ
  have inF {z} (hz : z ∈ x) : z ∈ fibre u d pA pB κ A := by
    obtain ⟨hk,he⟩ := ends z hz
    exact mem_fibre.mpr ⟨mem_famP_iff.mpr ⟨_,hk⟩,by rw [knownKind adm hk]; exact he⟩
  have bounds : ∀ z ∈ y, z ∈ B := by
    cases x with
    | none => simp [y]
    | some z =>
      intro w h; obtain rfl : thin u z = w := by simpa [y,Option.mem_some_iff] using h
      exact (thin_mem0 u hd adm (inF rfl)).1
  have cmp (v w) (hv : v ∈ B) (hw : w ∈ B) :
      (ordC a b c rev).lt (f v) (f w) ↔ (ordC a b _ rev).lt v w := by
    have e : f v ≠ f w ↔ v ≠ w := ⟨fun n h => n (congrArg f h),fun n h => n (by simpa only [f,lift0,thin_thick] using congrArg (thin u) h)⟩
    cases rev <;> simp only [oriented_lt,flip,ite_true,ite_false,Bool.false_eq_true,e] <;>
      exact and_congr_left (fun _ => lift_order0 adm (by assumption) (by assumption))
  have vert (v) : v ∈ fibre u d pA pB κ P ↔ ∃ w ∈ Q, v = f w := by
    constructor
    · intro h
      obtain ⟨vP,slot⟩ := mem_fibre.mp h
      obtain ⟨vm,vs⟩ := mem_half.mp vP
      obtain ⟨wB,inv⟩ := thin_mem0 u hd adm (mem_fibre.mpr ⟨vm,slot⟩)
      refine ⟨thin u v,mem_half.mpr ⟨wB,?_⟩,inv.symm⟩
      cases x with
      | none => simp [y]
      | some z =>
        intro w hw; obtain rfl : thin u z = w := by simpa [y,Option.mem_some_iff] using hw
        obtain ⟨wm,e⟩ := thin_mem0 u hd adm (inF (z := z) rfl)
        exact (cmp _ _ wB wm).mp (by simpa only [f,inv,e] using vs z rfl)
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨wm,ws⟩ := mem_half.mp hw
      obtain ⟨vm,slot⟩ := mem_fibre.mp (lift_mem0 u hd adm wm)
      refine mem_fibre.mpr ⟨mem_half.mpr ⟨vm,?_⟩,slot⟩
      intro z hz
      obtain ⟨zm,e⟩ := thin_mem0 u hd adm (inF hz)
      have h := (cmp _ _ wm zm).mpr (ws (thin u z) (by cases x <;> simp_all [y]))
      simpa only [f,e] using h
  have sz := outside_size u
  have sm := ih a b _ pA pB κ (by omega) adm _ _ (half_bounds rev bounds)
  have gr := coordinate_range_grade adm (half_bounds rev bounds)
  letI : Nonempty (El a b (outside u).card) := ⟨.mk (fun _ => .z) (fun _ => .z) (fun _ => .bot)⟩
  have ch := @CMdim_order_chart _ _ (coordinateOrder a b c) (coordinateOrder a b _) _ (enum a b c) (enum a b _) _
    Q f vert (fun _ hv _ hw => lift_order0 adm (mem_half.mp hv).1 (mem_half.mp hw).1) (F1.dim (coordComplex Q)) ⟨gr.1,sm,rfl⟩
  have dim := dim_half rev adm bounds
  have hgt : height rev pA pB κ x = height rev pA pB κ y + 1 := by
    cases x with
    | none => simp [y,height,dimRank]; omega
    | some z => exact thin_depth rev adm (ends z rfl).1 (ends z rfl).2 hot
  intro i hi
  apply lower_from_cm ch.2.1 i
  rw [ch.2.2]; change i < F1.dim (coordComplex (half rev pA pB κ y))
  rw [dim]; omega

private abbrev Loc := Fin 4 × WE
private abbrev Mask := Loc → Bool
def precedes (l m : Loc) : Bool := decide (l.1 ≤ m.1) && l.2.le m.2
private def precedesR (r : Bool) := flip r precedes
private noncomputable def labelAt (u : Fin c) (pA pB : ℕ) (κ : Bool) (x : El a b c) : Loc :=
  (knd pA pB κ x,peCoord x u)
private theorem slot_mono {x y : El a b c} (u : Fin c) (adm : Admissible a b pA pB κ)
    (hx : x ∈ layer a b c pA pB κ) (hy : y ∈ layer a b c pA pB κ)
    (h : pLe x y = true) : precedes (labelAt u pA pB κ x) (labelAt u pA pB κ y) := by
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (kinds_mono adm (kindOf_spec hx) (kindOf_spec hy) h),(projections h).2.2 u⟩

private noncomputable def patch (A : Finset (El a b c)) (u : Fin c) (pA pB : ℕ) (κ : Bool) (m : Mask) :=
  A.filter (fun v => m (labelAt u pA pB κ v) = true)
private theorem mem_patch {A : Finset (El a b c)} {u pA pB κ m v} :
    v ∈ patch A u pA pB κ m ↔ v ∈ A ∧ m (labelAt u pA pB κ v) = true := Finset.mem_filter
private theorem van_mono {P : Finset (El a b c)} {s t : ℤ} (le : s ≤ t) (h : Van P t) : Van P s :=
  fun i hi => h i (lt_of_lt_of_le hi le)

private theorem split_patch {A : Finset (El a b c)} (u : Fin c) (adm : Admissible a b pA pB κ)
    (sub : A ⊆ layer a b c pA pB κ) (m l r both : Mask)
    (cover : ∀ x ∈ A, let z := labelAt u pA pB κ x
      (m z ↔ l z ∨ r z) ∧ (both z ↔ l z ∧ r z))
    (sep : ∀ z w : Loc, precedes z w → (l z → ¬ r z → r w → l w) ∧ (r z → ¬ l z → l w → r w))
    (t : ℤ) (left : Van (patch A u pA pB κ l) t) (right : Van (patch A u pA pB κ r) t)
    (joint : Van (patch A u pA pB κ both) (t-1)) : Van (patch A u pA pB κ m) t := by
  classical
  let ord := enum a b c
  letI : DecidableEq (El a b c) := ord.toDecidableEq
  let C (m : Mask) := coordComplex (patch A u pA pB κ m)
  have union : C l ∪ C r = C m := by
    ext F
    simp only [C,Finset.mem_union,coordComplex,mem_orderComplex]
    constructor
    · rintro (⟨h,c⟩ | ⟨h,c⟩)
      · exact ⟨fun v hv => by obtain ⟨vm,hl⟩ := mem_patch.mp (h hv); exact mem_patch.mpr ⟨vm,(cover v vm).1.mpr (Or.inl hl)⟩,c⟩
      · exact ⟨fun v hv => by obtain ⟨vm,hr⟩ := mem_patch.mp (h hv); exact mem_patch.mpr ⟨vm,(cover v vm).1.mpr (Or.inr hr)⟩,c⟩
    · rintro ⟨h,c⟩
      by_cases hl : F ⊆ patch A u pA pB κ l
      · exact Or.inl ⟨hl,c⟩
      · obtain ⟨v,vF,vL⟩ := Finset.not_subset.mp hl
        obtain ⟨vA,hm⟩ := mem_patch.mp (h vF)
        have nl : ¬l (labelAt u pA pB κ v) := fun z => vL (mem_patch.mpr ⟨vA,z⟩)
        have vr := ((cover v vA).1.mp hm).resolve_left nl
        refine Or.inr ⟨?_,c⟩
        intro w wF
        obtain ⟨wA,wm⟩ := mem_patch.mp (h wF)
        refine mem_patch.mpr ⟨wA,?_⟩
        by_contra nw
        have wl := ((cover w wA).1.mp wm).resolve_right nw
        rcases c v vF w wF with vw | wv
        · exact nw ((sep _ _ (slot_mono u adm (sub vA) (sub wA) vw)).2 vr nl wl)
        · exact nl ((sep _ _ (slot_mono u adm (sub wA) (sub vA) wv)).1 wl nw vr)
  have inter : C l ∩ C r = C both := by
    ext F
    simp only [C,Finset.mem_inter,coordComplex,mem_orderComplex]
    constructor
    · rintro ⟨⟨h,c⟩,j,_⟩
      exact ⟨fun v hv => by obtain ⟨vm,hl⟩ := mem_patch.mp (h hv); exact mem_patch.mpr ⟨vm,(cover v vm).2.mpr ⟨hl,(mem_patch.mp (j hv)).2⟩⟩,c⟩
    · rintro ⟨h,c⟩
      have get {v} (hv : v ∈ F) := (cover v (mem_patch.mp (h hv)).1).2.mp (mem_patch.mp (h hv)).2
      exact ⟨⟨fun v hv => mem_patch.mpr ⟨(mem_patch.mp (h hv)).1,(get hv).1⟩,c⟩,
        fun v hv => mem_patch.mpr ⟨(mem_patch.mp (h hv)).1,(get hv).2⟩,c⟩
  intro i hi
  change Subsingleton (@F1.homology _ ord (C m) i)
  rw [← union]
  apply @homology_union_zero _ ord _ _ (@orderComplex_isComplex _ (coordinateOrder a b c) _)
    (@orderComplex_isComplex _ (coordinateOrder a b c) _) _ (left _ hi) (right _ hi)
  rw [inter]; exact joint _ (by omega)

private theorem change_live {v : El a b c} {k : Fin 4} {u : Fin c} {w : WE}
    (adm : Admissible a b pA pB κ) (hk : HasKind pA pB κ v k) (hw : peOK k w) :
    HasKind pA pB κ (replaceE u w v) k ∨
    (k ≤ 1 ∧ w = .bot ∧ depth false pA pB κ v = 1 ∧ (k = 1 → pA = 0)) ∨
    (k = 3 ∧ w = .top ∧ depth true pA pB κ v = 1 ∧ pB = 0) := by
  classical
  by_cases e : w = peCoord v u
  · subst w; rw [replace_same]; exact Or.inl hk
  have shape := replace_shape (u := u) (allowed_coords hk) hw
  have c₁ := neutral_used u v k
  have c₂ := neutral_used u (replaceE u w v) k
  have cut : thin u (replaceE u w v) = thin u v := by
    apply coord_ext <;> try rfl
    funext i
    have h := ((outside u).orderIsoOfFin rfl i).property
    have ne : ((outside u).orderIsoOfFin rfl i).val ≠ u := (Finset.mem_erase.mp h).1
    simp only [thin,peCoord,pull,replaceE,Function.update_of_ne ne]
  rw [cut,replace_at] at c₂
  have live := (kind_iff.mp hk).2
  by_cases new : rowValid k pA pB κ (poSet v).card (noSet v).card (peSet k (replaceE u w v)).card c
  · exact Or.inl (kind_iff.mpr ⟨shape,new⟩)
  right
  have used := (allowed_coords hk).2.2 u
  have sz := outside_size u
  have bd : (peSet k (thin u v)).card ≤ (outside u).card := by simpa using Finset.card_le_univ (peSet k (thin u v))
  simp only [depth,r_eq adm hk,dimRank,ite_true,Bool.false_eq_true,ite_false]
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) k with rfl | rfl | rfl | rfl
  · left
    change κ = true ∧ 0 < (peSet 0 v).card at live
    change ¬ (κ = true ∧ 0 < (peSet 0 (replaceE u w v)).card) at new
    have zero : (peSet 0 (replaceE u w v)).card = 0 := Nat.eq_zero_of_not_pos (fun h => new ⟨live.1,h⟩)
    have pos := live.2
    have ws : w = .bot := by by_contra wn; have h : peMark 0 w = true := decide_eq_true wn; simp only [h,ite_true] at c₂; omega
    refine ⟨by decide,ws,?_,by intro eq; cases eq⟩
    change 0 + (peSet 0 v).card = 1
    change (peSet 0 v).card = (peSet 0 (thin u v)).card + _ at c₁
    change (peSet 0 (replaceE u w v)).card = (peSet 0 (thin u v)).card + _ at c₂
    split at c₁ <;> split at c₂ <;> omega
  · left
    change (poSet v).card%2 = pA ∧ (0 < (poSet v).card ∨ 0 < (peSet 1 v).card) at live
    change ¬ ((poSet v).card%2 = pA ∧ (0 < (poSet v).card ∨ 0 < (peSet 1 (replaceE u w v)).card)) at new
    have wdim : (peSet 1 (replaceE u w v)).card = 0 := by omega
    have ps : (poSet v).card = 0 := by omega
    have ws : w = .bot := by
      by_contra wn
      have h : peMark 1 w := (by decide : ∀ v : WE, peOK 1 v → v ≠ .bot → peMark 1 v) _ hw wn
      change (peSet 1 (replaceE u w v)).card = (peSet 1 (thin u v)).card + (if peMark 1 w then 1 else 0) at c₂
      simp only [h,ite_true,ite_false,Bool.false_eq_true] at c₂; omega
    refine ⟨by decide,ws,?_,fun _ => by omega⟩
    change ((poSet v).card+1)/2 + (peSet 1 v).card = 1
    change (peSet 1 v).card = (peSet 1 (thin u v)).card + _ at c₁
    change (peSet 1 (replaceE u w v)).card = (peSet 1 (thin u v)).card + _ at c₂
    split at c₁ <;> split at c₂ <;> omega
  · exact (new trivial).elim
  · right
    change (noSet v).card%2 = pB ∧ (0 < (noSet v).card ∨ (peSet 3 v).card < c) at live
    change ¬ ((noSet v).card%2 = pB ∧ (0 < (noSet v).card ∨ (peSet 3 (replaceE u w v)).card < c)) at new
    have ns : (noSet v).card = 0 := by omega
    change (peSet 3 v).card = (peSet 3 (thin u v)).card + _ at c₁
    change (peSet 3 (replaceE u w v)).card = (peSet 3 (thin u v)).card + (if peMark 3 w then 1 else 0) at c₂
    change (peSet 3 (thin u v)).card ≤ _ at bd
    have ws : w = .top := by
      by_contra wn
      have h : peMark 3 w = false := by change decide (w = .top) = false; simp [wn]
      simp only [h,ite_true,ite_false,Bool.false_eq_true] at c₂; omega
    refine ⟨rfl,ws,?_,by omega⟩
    change _ - (a/2+(b/2-((noSet v).card+1)/2)+2+(peSet 3 v).card) = 1
    split at c₁ <;> split at c₂ <;> omega

private theorem exceptional_link (rev : Bool) {x : Option (El a b c)} {z : El a b c} (adm : Admissible a b pA pB κ)
    (ih : SmallerCM (a+b+c)) (xm : ∀ v ∈ x, v ∈ layer a b c pA pB κ) (hz : z ∈ half rev pA pB κ x)
    (tag : if rev then knd pA pB κ z = 3 else knd pA pB κ z ≤ 1)
    (atom : depth rev pA pB κ z = 1) :
    Van ((half rev pA pB κ x).filter (fun w => (flip rev pLe z w = true ∧ z ≠ w)))
      ((height rev pA pB κ x : ℤ)-3) := by
  classical
  let A := layer a b c pA pB κ
  obtain ⟨zm,zx⟩ := mem_half.mp hz

  have k : HasKind pA pB κ z (knd pA pB κ z) := kindOf_spec zm
  cases rev
  · let I := coordRange A (some z) x
    have eq : (half false pA pB κ x).filter (fun w => flip false pLe z w = true ∧ z ≠ w) = I := by
      ext v
      simp only [Finset.mem_filter,mem_half,oriented_lt,I,coordRange,mem_openRange,c_lt_iff,Option.mem_some_iff,forall_eq',flip,ite_true,ite_false,Bool.false_eq_true,A]
      tauto
    have bounds : coordinateBounds A (some z) x := by
      constructor
      · intro v hv; obtain rfl := Option.mem_some_iff.mp hv; exact zm
      constructor
      · exact xm
      · intro v hv w hw; obtain rfl := Option.mem_some_iff.mp hv; exact zx w hw
    have dim := (coordinate_range_grade adm bounds).2
    have d : (height false pA pB κ x : ℤ)-3 = F1.dim (coordComplex I) := by
      rw [show F1.dim (coordComplex I) = _ from dim]
      have b := (familyRank_bounds adm k).2
      change rankOf pA pB κ z ≤ _ at b
      cases x with
      | none => simp [height,depth,dimRank] at atom ⊢; omega
      | some w =>
        have b' := (familyRank_bounds adm (kindOf_spec (xm w rfl))).2
        change rankOf pA pB κ w ≤ _ at b'
        simp [height,depth,dimRank] at atom ⊢; omega
    rw [eq,d]
    have run (s : Side) (hs : s = .cap ∨ s = .front) (hk : HasKind pA pB κ z s.tag) :
        F11.LowerVanishing (coordComplex I) := by
      have q : ∀ v ∈ x, v ∈ carrier s z pA pB κ := by
        intro v hv
        rcases hs with rfl | rfl <;> exact mem_carrier.mpr ⟨xm v hv,(c_lt_iff.mp (zx v hv)).1,(c_lt_iff.mp (zx v hv)).2.symm⟩
      have r := segment_from_smaller s adm hk x q ih
      rcases hs with rfl | rfl <;> exact r
    change knd pA pB κ z ≤ 1 at tag
    by_cases hc : knd pA pB κ z = 0
    · exact run .cap (Or.inl rfl) (by change HasKind pA pB κ z 0; rwa [← hc])
    · have hf : knd pA pB κ z = 1 := Fin.ext (by omega)
      exact run .front (Or.inr rfl) (by change HasKind pA pB κ z 1; rwa [← hf])
  · let I := coordRange A x (some z)
    have eq : (half true pA pB κ x).filter (fun w => flip true pLe z w = true ∧ z ≠ w) = I := by
      ext v
      simp only [Finset.mem_filter,mem_half,oriented_lt,I,coordRange,mem_openRange,c_lt_iff,Option.mem_some_iff,forall_eq',flip,ite_true,ite_false,Bool.false_eq_true,A]
      simp only [ne_comm (a := z)]; tauto
    have bounds : coordinateBounds A x (some z) := by
      constructor
      · exact xm
      constructor
      · intro v hv; obtain rfl := Option.mem_some_iff.mp hv; exact zm
      · intro v hv w hw; obtain rfl := Option.mem_some_iff.mp hw; exact zx v hv
    have dim := (coordinate_range_grade adm bounds).2
    have d : (height true pA pB κ x : ℤ)-3 = F1.dim (coordComplex I) := by
      rw [show F1.dim (coordComplex I) = _ from dim]
      have b := (familyRank_bounds adm k).2
      change rankOf pA pB κ z ≤ _ at b
      cases x with
      | none => simp [height,depth,dimRank] at atom ⊢; omega
      | some w =>
        have b' := (familyRank_bounds adm (kindOf_spec (xm w rfl))).2
        change rankOf pA pB κ w ≤ _ at b'
        simp [height,depth,dimRank] at atom ⊢; omega
    rw [eq,d]
    change knd pA pB κ z = 3 at tag
    exact segment_from_smaller .rear adm (by change HasKind pA pB κ z 3; rwa [← tag]) x (fun v hv =>
      mem_carrier.mpr ⟨xm v hv,(c_lt_iff.mp (zx v hv)).1,(c_lt_iff.mp (zx v hv)).2⟩) ih

private def inScope (rev : Bool) (d : Option WE) (caps : Bool) (z : Loc) : Bool :=
  peOK z.1 z.2 && (z.1 != 0 || caps) &&
    (match d with | none => true | some w => precedesR rev z (2,w))

private theorem slot_scoped {rev : Bool} {x : Option (El a b c)} {u : Fin c}
    (adm : Admissible a b pA pB κ) (ends : ∀ z ∈ x, HasKind pA pB κ z 2)
    {v} (hv : v ∈ half rev pA pB κ x) :
    inScope rev (x.map (fun z => peCoord z u)) κ (labelAt u pA pB κ v) := by
  obtain ⟨vm,vs⟩ := mem_half.mp hv
  have h : HasKind pA pB κ v (knd pA pB κ v) := kindOf_spec vm
  have ok := (allowed_coords h).2.2 u
  have cap : knd pA pB κ v = 0 → κ = true := fun eq => (show HasKind pA pB κ v 0 from by rwa [← eq]).1
  simp only [inScope,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
  refine ⟨⟨ok,or_iff_not_imp_left.mpr (fun hn => cap (Classical.not_not.mp hn))⟩,?_⟩
  cases x with
  | none => rfl
  | some z =>
    have hz := ends z rfl
    have zm := mem_famP_iff.mpr ⟨_,hz⟩
    have kz := knownKind adm hz
    have lt := (oriented_lt rev v z).mp (vs z rfl)
    cases rev
    · simpa only [Option.map_some,precedesR,flip,Bool.false_eq_true,ite_false,ite_true,labelAt,kz] using slot_mono u adm vm zm lt.1
    · simpa only [Option.map_some,precedesR,flip,Bool.false_eq_true,ite_false,ite_true,labelAt,kz] using slot_mono u adm zm vm lt.1

private def stateUpdate (g : Loc → WE) (z : Loc) : Loc := (z.1,g z)
def keeps (g : Loc → WE) (z : Loc) := decide (g z = z.2)

/-- A valid replacement gives a cone vertex in the attaching link. The last two fields identify residual intervals when the replacement would produce an empty label. -/
private structure Clip (rev move : Bool) (d : Option WE) (caps oddB : Bool) (m cold : Mask) (g : Loc → WE) : Prop where
  subset : ∀ z, inScope rev d caps z → cold z → m z
  restrict : ∀ z, inScope rev d caps z → m z → ¬cold z →
    let z' := stateUpdate g z
    peOK z'.1 z'.2 ∧ cold z' ∧ precedesR move z' z ∧ z'.2 ≠ z.2 ∧
    (∀ w ∈ d, precedesR rev z' (2,w) ∧ (z'.1 ≠ 2 ∨ z'.2 ≠ w))
  greatest : ∀ y z, inScope rev d caps y → inScope rev d caps z → cold y → m z → ¬cold z →
    precedesR move y z → precedesR move y (stateUpdate g z)
  failLeft : ∀ z w, (inScope rev d caps z && m z && !cold z && decide (z.1 ≤ 1) && decide (g z = .bot) &&
      !(decide (z.1 = 1) && caps)) = true →
    move = false ∧ rev = false ∧ (inScope rev d caps w → precedesR false z w → m w)
  failRight : ∀ z, inScope rev d caps z → m z → ¬cold z → z.1 = 3 → g z = .top → oddB = false →
    move = true ∧ rev = true ∧ ∀ w, inScope rev d caps w → precedesR true z w → m w

private theorem replacement_below {u : Fin c} {y z : El a b c} {e : WE} (move : Bool)
    (le : flip move pLe y z) (localLe : flip move WE.le (peCoord y u) e) :
    flip move pLe y (replaceE u e z) := by
  cases move
  · exact le_replace_one le localLe
  · exact replace_one_le le localLe
private theorem replacement_above {u : Fin c} {y z : El a b c} {e : WE} (move : Bool)
    (le : flip move pLe z y) (localLe : flip move WE.le e (peCoord y u)) :
    flip move pLe (replaceE u e z) y := by
  cases move
  · exact replace_one_le le localLe
  · exact le_replace_one le localLe
private theorem precedes_slot (move : Bool) {z w : Loc} (h : precedesR move z w) :
    flip move WE.le z.2 w.2 := by cases move <;> exact (Bool.and_eq_true_iff.mp h).2
private theorem oriented_mono (move : Bool) (u : Fin c) (adm : Admissible a b pA pB κ)
    {z w : El a b c} (zm : z ∈ layer a b c pA pB κ) (wm : w ∈ layer a b c pA pB κ)
    (h : flip move pLe z w) : precedesR move (labelAt u pA pB κ z) (labelAt u pA pB κ w) := by
  cases move
  · exact slot_mono u adm zm wm h
  · exact slot_mono u adm wm zm h

private theorem clip_van (rev move : Bool) (u : Fin c) {x : Option (El a b c)} (ends : ∀ v ∈ x, HasKind pA pB κ v 2)
    (adm : Admissible a b pA pB κ) (ih : SmallerCM (a+b+c))
    {m cold : Mask} {g : Loc → WE} (cert : Clip rev move (x.map (fun v => peCoord v u)) κ (decide (pB = 1)) m cold g)
    {t : ℤ} (level : t ≤ (height rev pA pB κ x : ℤ)-2)
    (old : Van (patch (half rev pA pB κ x) u pA pB κ cold) t) :
    Van (patch (half rev pA pB κ x) u pA pB κ m) t := by
  classical
  let A := half rev pA pB κ x
  let P := patch A u pA pB κ m
  let C := patch A u pA pB κ cold
  let loc := @labelAt a b c u pA pB κ
  let ok {z} (h : z ∈ A) := slot_scoped adm ends h (u := u)
  have mem {z} (h : z ∈ A) := (mem_half.mp h).1
  have sub : C ⊆ P := fun z hz => mem_patch.mpr ⟨(mem_patch.mp hz).1,cert.subset _ (ok (mem_patch.mp hz).1) (mem_patch.mp hz).2⟩
  apply (oriented_van move t).mp
  apply @Peeling.add_upper _ (ordC a b c move) _ (enum a b c) P C sub t (depth move pA pB κ)
    (fun _ h _ h' => depth_strict move adm (mem (mem_patch.mp h).1) (mem (mem_patch.mp h').1)) ((oriented_van move t).mpr old)
  intro z zp zc
  obtain ⟨zA,hz⟩ := mem_patch.mp zp
  have nc : ¬cold (loc z) := fun h => zc (mem_patch.mpr ⟨zA,h⟩)
  obtain ⟨hw,hc,below,ne,endpoint⟩ := cert.restrict _ (ok zA) hz nc
  let w := replaceE u (g (loc z)) z
  have wz : (ordC a b c move).lt w z := by
    apply (oriented_lt ..).mpr
    exact ⟨replacement_above move (by cases move <;> exact le_self' z) (precedes_slot move below),
      fun eq => ne (by change g (loc z) = peCoord z u; simpa only [w,replace_at] using congrArg (fun v => peCoord v u) eq)⟩
  have rescue (r : Bool) (mv : move = r) (rv : rev = r)
      (cover : ∀ l, inScope rev (x.map (fun v => peCoord v u)) κ l → precedesR r (loc z) l → m l)
      (tag : if r then knd pA pB κ z = 3 else knd pA pB κ z ≤ 1)
      (atom : depth r pA pB κ z = 1) :
      (∀ y ∈ C, ¬ (ordC a b c move).lt y z) ∧
      @Peeling.Below _ (ordC a b c move) (enum a b c) (P.filter (fun y => (ordC a b c move).lt z y)) (t-1) := by
    subst move; subst rev
    refine ⟨?_,(oriented_van r _).mpr ?_⟩
    · intro y yc lt
      have ym := mem (mem_patch.mp yc).1
      have yp := depth_pos r adm ym
      have yl := depth_strict r adm ym (mem zA) lt
      omega
    · have eq : P.filter (fun y => (ordC a b c r).lt z y) = A.filter (fun y => flip r pLe z y = true ∧ z ≠ y) := by
        ext y
        simp only [P,Finset.mem_filter,mem_patch,oriented_lt]
        constructor
        · rintro ⟨⟨ya,_⟩,h⟩; exact ⟨ya,h⟩
        · rintro ⟨ya,h⟩
          exact ⟨⟨ya,cover _ (ok ya) (oriented_mono r u adm (mem zA) (mem ya) h.1)⟩,h⟩
      rw [eq]
      exact van_mono (by omega) (exceptional_link r adm ih (fun v hv => mem_famP_iff.mpr ⟨_,ends v hv⟩) zA tag atom)
  rcases change_live (u := u) adm (kindOf_spec (mem zA)) hw with good | ⟨k,e,atom,par⟩ | ⟨k,e,atom,par⟩
  · left
    have wl : loc w = stateUpdate g (loc z) := Prod.ext (knownKind adm good) (replace_at ..)
    have wA : w ∈ A := by
      refine mem_half.mpr ⟨mem_famP_iff.mpr ⟨_,good⟩,?_⟩
      intro v hv
      have eu : peCoord v u ∈ x.map (fun y => peCoord y u) := by cases x <;> simp_all
      have eh := endpoint _ eu
      apply (oriented_lt ..).mpr
      refine ⟨replacement_above rev ((oriented_lt ..).mp ((mem_half.mp zA).2 v hv)).1 (precedes_slot rev eh.1),?_⟩
      intro eq
      have hvk := knownKind adm (ends v hv)
      have eqk := congrArg (knd pA pB κ) eq
      have eqe := congrArg (fun v => peCoord v u) eq
      exact eh.2.elim (fun kn => kn ((knownKind adm good).symm.trans (eqk.trans hvk)))
        (fun en => en (by change g (loc z) = peCoord v u; simpa only [w,replace_at] using eqe))
    refine ⟨w,mem_patch.mpr ⟨wA,by change cold (loc w) = true; rw [wl]; exact hc⟩,wz,?_⟩
    intro y yc yz
    obtain ⟨yA,hc'⟩ := mem_patch.mp yc
    have yl := ((oriented_lt ..).mp yz).1
    exact (oriented_le ..).mpr (replacement_below move yl (precedes_slot move
      (cert.greatest _ _ (ok yA) (ok zA) hc' hz nc (oriented_mono move u adm (mem yA) (mem zA) yl))))
  · right
    have par' : (loc z).1 = 1 → κ = false := fun h => by
      have p := par h
      apply Bool.eq_false_iff.mpr; intro yes; have one := adm.2.2.2.2.mp yes; omega
    have okz := ok zA
    have elig : _ := fun w => @cert.failLeft (loc z) w (by
      simp only [Bool.and_eq_true, Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨okz,hz⟩,Bool.eq_false_iff.mpr nc⟩,k⟩,e⟩,par'⟩)
    exact rescue false (elig (loc z)).1 (elig (loc z)).2.1 (fun w => (elig w).2.2) k atom
  · right
    obtain ⟨mv,rv,cover⟩ := cert.failRight _ (ok zA) hz nc k e (by simp [par])
    exact rescue true mv rv cover k atom

set_option synthInstance.maxSize 2048

private def dHigh (rev q : Bool) : WE := if rev then .h q else .o q
private def dLow (rev h : Bool) : WE := if rev then .o h else .h h
private def lowAt (rev h : Bool) (k : Fin 4) : WE := if k = 2 then dLow rev h else if rev then .top else .bot
private def highAt (rev q i : Bool) (k : Fin 4) : WE :=
  if rev then .h q else if k = 0 then .i q i else .o q

private def allMask : Mask := fun _ => true
private def dBranch (rev h : Bool) : Mask := fun z => decide (z.1 ≠ 2 ∨ z.2 ≠ dLow rev (!h))
private def dJoint (rev : Bool) : Mask := fun z => dBranch rev true z && dBranch rev false z
private def lowMask (rev h : Bool) : Mask := fun z => decide (z.2 = lowAt rev h z.1)
private def orientCap : WE → Option Bool | .i _ i => some i | _ => none
private def capBranch (rev i : Bool) : Mask := fun z => dJoint rev z && decide (z.1 ≠ 0 ∨ orientCap z.2 ≠ some (!i))
private def capJoint (rev : Bool) : Mask := fun z => capBranch rev true z && capBranch rev false z
private def highMask (rev q i : Bool) : Mask := fun z => decide (z.2 = highAt rev q i z.1)
private def neutralMask (d : WE) : Mask := fun z => decide (z.2 = neutral d z.1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem d_branch_clip (rev q h caps oddB : Bool) :
    Clip rev rev (some (dHigh rev q)) caps oddB (dBranch rev h) (lowMask rev h) (fun z => lowAt rev h z.1) := by
  cases rev <;> cases q <;> cases h <;> constructor <;> revert caps oddB <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem cap_branch_clip (rev q i caps oddB : Bool) :
    Clip rev (!rev) (some (dHigh rev q)) caps oddB (capBranch rev i) (highMask rev q i) (fun z => highAt rev q i z.1) := by
  cases rev <;> cases q <;> cases i <;> constructor <;> revert caps oddB <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem joint_clip (rev q caps oddB : Bool) :
    Clip rev rev (some (dHigh rev q)) caps oddB (capJoint rev) (neutralMask (dHigh rev q)) (fun z => neutral (dHigh rev q) z.1) := by
  cases rev <;> cases q <;> constructor <;> revert caps oddB <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem upper_joint_clip (q caps : Bool) :
    Clip true true (some (dHigh true q)) caps true (dJoint true) (neutralMask (dHigh true q)) (fun z => neutral (dHigh true q) z.1) := by
  cases q <;> constructor <;> revert caps <;> decide

private theorem d_cold_cone (rev q h : Bool) (u : Fin c) (adm : Admissible a b pA pB κ) {x : El a b c}
    (hd : HasKind pA pB κ x 2) (atx : peCoord x u = dHigh rev q) (t : ℤ) :
    Van (patch (half rev pA pB κ (some x)) u pA pB κ (lowMask rev h)) t := by
  let v := replaceE u (dLow rev h) x
  have vm := replace_D (u := u) hd ((by decide : ∀ rev h, peOK 2 (dLow rev h)) rev h)
  have xv : (ordC a b c rev).lt v x := by
    apply (oriented_lt ..).mpr
    refine ⟨replacement_above rev (by cases rev <;> exact le_self' x) ?_,?_⟩
    · rw [atx]
      exact (by decide : ∀ r h q, flip r WE.le (dLow r h) (dHigh r q)) _ _ _
    · intro e; have ej := congrArg (fun z => peCoord z u) e
      rw [show peCoord v u = _ from replace_at ..,atx] at ej
      exact (by decide : ∀ r h q, dLow r h ≠ dHigh r q) _ _ _ ej
  have inc : v ∈ patch (half rev pA pB κ (some x)) u pA pB κ (lowMask rev h) := by
    apply mem_patch.mpr
    refine ⟨mem_half.mpr ⟨mem_famP_iff.mpr ⟨2,vm⟩,fun y hy => by obtain rfl := Option.mem_some_iff.mp hy; exact xv⟩,?_⟩
    simp only [lowMask,labelAt,show knd pA pB κ v = 2 from knownKind adm vm,show peCoord v u = _ from replace_at ..,decide_eq_true_eq]
    cases rev <;> rfl
  apply (oriented_van rev t).mp
  apply @Peeling.cone _ (ordC a b c rev) _ (enum a b c) _ v inc
  intro y hy
  obtain ⟨yA,low⟩ := mem_patch.mp hy
  obtain ⟨ym,yx⟩ := mem_half.mp yA
  have scope := slot_scoped adm (fun z (hz : z ∈ some x) => by obtain rfl := Option.mem_some_iff.mp hz; exact hd) yA (u := u)
  rw [Option.map_some,atx] at scope
  have old := ((oriented_lt ..).mp (yx x rfl)).1
  apply Or.inl
  apply (oriented_le ..).mpr (replacement_below rev old ?_)
  exact (by decide : ∀ r q h caps, ∀ z : Loc, inScope r (some (dHigh r q)) caps z → lowMask r h z →
    flip r WE.le z.2 (dLow r h)) _ _ _ _ _ scope low

def seed (u : Fin c) (rev q i caps : Bool) : El a b c :=
  if rev then .mk (fun _ => .T) (fun _ => .T) (fun j => if j = u then .h q else .top)
  else .mk (fun _ => .z) (fun _ => .z) (fun j => if j = u then (if caps then .i q i else .o q) else .bot)
private def seedKind (rev caps : Bool) : Fin 4 := if rev then 3 else if caps then 0 else 1
private theorem seed_kind (u : Fin c) (rev q i : Bool) (adm : Admissible a b pA pB κ) (even : rev = true → pB = 0) :
    HasKind pA pB κ (seed (a := a) (b := b) u rev q i κ) (seedKind rev κ) := by
  classical
  cases rev
  · cases κ
    · have pa : pA = 0 := by have hp := adm.1; have ne : pA ≠ 1 := fun h => Bool.noConfusion (adm.2.2.2.2.mpr h); omega
      apply mkF
      · intro; decide
      · simp [poSet,poCoord,pa]
      · intro; rfl
      · intro j; by_cases e : j = u <;> simp [e]
      · intro ⟨_,h⟩; have eq := h u; simp at eq
    · change true = true ∧ isCap _ = true
      refine ⟨rfl,?_⟩
      simp only [seed,Bool.false_eq_true,ite_false,ite_true,isCap,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨⟨fun _ => trivial,fun _ => trivial⟩,fun j => ?_⟩,u,by simp⟩
      by_cases e : j = u <;> simp [e]
  · apply mkT
    · intro; rfl
    · intro; decide
    · simp [noSet,noCoord,even rfl]
    · intro j; by_cases e : j = u <;> simp [e]
    · intro ⟨_,h⟩; have eq := h u; simp at eq

private theorem seed_below (rev q i caps : Bool) (u : Fin c) {y : El a b c}
    (h : flip rev WE.le (highAt rev q i (seedKind rev caps)) (peCoord y u)) :
    flip rev pLe (seed u rev q i caps) y := by
  cases y with
  | mk p n e =>
    cases rev
    · cases caps <;> simp only [flip,seed,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> apply pLe_mk.mpr <;>
        exact ⟨fun j => rfl,fun j => rfl,fun j => by
          by_cases eq : j = u
          · subst j; simpa [highAt,seedKind,peCoord] using h
          · simp [eq,WE.le]⟩
    · simp only [flip,seed,ite_true] at h ⊢
      apply pLe_mk.mpr
      exact ⟨fun j => (by decide : ∀ v : WO, v.le .T) _,fun j => (by decide : ∀ v : WO, v.le .T) _,fun j => by
        by_cases eq : j = u
        · subst j; simpa [seedKind,highAt,peCoord] using h
        · simp only [eq,ite_false]; exact (by decide : ∀ w : WE, w.le .top) _⟩

private theorem high_cone (rev q i : Bool) (u : Fin c) (adm : Admissible a b pA pB κ) {x : El a b c}
    (hd : HasKind pA pB κ x 2) (atx : peCoord x u = dHigh rev q) (even : rev = true → pB = 0) (t : ℤ) :
    Van (patch (half rev pA pB κ (some x)) u pA pB κ (highMask rev q i)) t := by
  let v := seed (a := a) (b := b) u rev q i κ
  have hv := seed_kind u rev q i adm even
  have k := knownKind adm hv
  have val : peCoord v u = highAt rev q i (seedKind rev κ) := by cases rev <;> cases κ <;> simp [v,seed,seedKind,highAt,peCoord]
  have inc : v ∈ patch (half rev pA pB κ (some x)) u pA pB κ (highMask rev q i) := by
    apply mem_patch.mpr
    refine ⟨mem_half.mpr ⟨mem_famP_iff.mpr ⟨_,hv⟩,?_⟩,?_⟩
    · intro y hy; obtain rfl := Option.mem_some_iff.mp hy
      apply (oriented_lt ..).mpr
      refine ⟨seed_below rev q i κ u ?_,?_⟩
      · rw [atx]
        exact (by decide : ∀ rev q i caps, flip rev WE.le (highAt rev q i (seedKind rev caps)) (dHigh rev q)) _ _ _ _
      · intro he
        exact (by decide : ∀ rev caps, seedKind rev caps ≠ 2) _ _ (k.symm.trans ((congrArg (knd pA pB κ) he).trans (knownKind adm hd)))
    · exact decide_eq_true (by change peCoord v u = highAt rev q i (knd pA pB κ v); rw [show knd pA pB κ v = _ from k,val])
  apply (oriented_van rev t).mp
  apply @Peeling.cone _ (ordC a b c rev) _ (enum a b c) _ v inc
  intro y hy
  obtain ⟨ym,e⟩ := mem_patch.mp hy
  have spec := slot_scoped adm (fun z (hz : z ∈ some x) => by obtain rfl := Option.mem_some_iff.mp hz; exact hd) ym (u := u)
  rw [Option.map_some,atx] at spec
  apply Or.inr
  apply (oriented_le ..).mpr (seed_below rev q i κ u ?_)
  exact (by decide : ∀ r q i caps, ∀ z : Loc, inScope r (some (dHigh r q)) caps z → highMask r q i z →
    flip r WE.le (highAt r q i (seedKind r caps)) z.2) _ _ _ _ _ spec e

private theorem patch_all (A : Finset (El a b c)) (u : Fin c) :
    patch A u pA pB κ allMask = A := by ext v; simp [mem_patch,allMask]
private theorem patch_neutral (A : Finset (El a b c)) (u : Fin c) (d : WE) :
    patch A u pA pB κ (neutralMask d) = fibre u d pA pB κ A := by
  ext v; rw [mem_patch,mem_fibre]; exact and_congr_right fun _ => decide_eq_true_iff

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem split_D_piece (rev : Bool) (u : Fin c) {x : El a b c} (adm : Admissible a b pA pB κ) (t : ℤ)
    (L : ∀ h, Van (patch (half rev pA pB κ (some x)) u pA pB κ (dBranch rev h)) t)
    (J : Van (patch (half rev pA pB κ (some x)) u pA pB κ (dJoint rev)) (t-1)) :
    Van (half rev pA pB κ (some x)) t := by
  rw [← patch_all (pA := pA) (pB := pB) (κ := κ) (half rev pA pB κ (some x)) u]
  apply split_patch u adm (fun _ hv => (mem_half.mp hv).1) _ _ _ _ _ _ t (L true) (L false) J
  · intro z _
    exact (by decide : ∀ r, ∀ z : Loc, (allMask z ↔ dBranch r true z ∨ dBranch r false z) ∧
      (dJoint r z ↔ dBranch r true z ∧ dBranch r false z)) _ _
  · cases rev <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem split_cap_piece (rev : Bool) (u : Fin c) {x : El a b c} (adm : Admissible a b pA pB κ) (t : ℤ)
    (L : ∀ i, Van (patch (half rev pA pB κ (some x)) u pA pB κ (capBranch rev i)) t)
    (J : Van (patch (half rev pA pB κ (some x)) u pA pB κ (capJoint rev)) (t-1)) :
    Van (patch (half rev pA pB κ (some x)) u pA pB κ (dJoint rev)) t := by
  apply split_patch u adm (fun _ hv => (mem_half.mp hv).1) _ _ _ _ _ _ t (L true) (L false) J
  · intro z _
    exact (by decide : ∀ r, ∀ z : Loc, (dJoint r z ↔ capBranch r true z ∨ capBranch r false z) ∧
      (capJoint r z ↔ capBranch r true z ∧ capBranch r false z)) _ _
  · cases rev <;> decide

private theorem D_active (rev q : Bool) (u : Fin c) {x : El a b c} (adm : Admissible a b pA pB κ)
    (ih : SmallerCM (a+b+c)) (hd : HasKind pA pB κ x 2) (atx : peCoord x u = dHigh rev q) :
    F11.LowerVanishing (coordComplex (half rev pA pB κ (some x))) := by
  let A := half rev pA pB κ (some x)
  let t : ℤ := (height rev pA pB κ (some x) : ℤ)-2
  have ends : ∀ z ∈ some x, HasKind pA pB κ z 2 := by simpa using hd
  have xm (z) (h : z ∈ some x) := mem_famP_iff.mpr ⟨_,ends z h⟩
  change Van A (F1.dim (coordComplex A))
  rw [show F1.dim (coordComplex A) = t from dim_half rev adm xm]
  have eq : (some x).map (fun z => peCoord z u) = some (dHigh rev q) := by simp [atx]
  have clip (r : Bool) {m cold : Mask} {g : Loc → WE} (cert : Clip rev r (some (dHigh rev q)) κ (decide (pB = 1)) m cold g)
      {s : ℤ} (le : s ≤ t) (h : Van (patch A u pA pB κ cold) s) : Van (patch A u pA pB κ m) s :=
    clip_van rev r u ends adm ih (by rw [eq]; exact cert) le h
  have fibreVan : Van (patch A u pA pB κ (neutralMask (dHigh rev q))) (t-1) := by
    rw [patch_neutral]
    have fv := fibre_half_van rev u (dHigh rev q) ((by decide : ∀ r q, peOK 2 (dHigh r q)) _ _)
      ((by decide : ∀ r q, peMark 2 (dHigh r q) = !r) _ _) (x := some x)
      (fun z hz => by obtain rfl := Option.mem_some_iff.mp hz; exact ⟨hd,atx⟩) adm ih
    exact van_mono (by dsimp [t]; omega) fv
  apply split_D_piece rev u adm t
  · intro h; exact clip rev (d_branch_clip ..) le_rfl (d_cold_cone rev q h u adm hd atx t)
  · by_cases odd : rev = true ∧ pB = 1
    · obtain ⟨rfl,odd⟩ := odd
      apply clip true (g := fun z => neutral (dHigh true q) z.1) _ (by omega) fibreVan
      simpa only [odd,decide_true] using upper_joint_clip q κ
    · have even : rev = true → pB = 0 := by
        intro hr
        have hb : pB ≤ 1 := adm.2.1
        have hn : pB ≠ 1 := fun h => odd ⟨hr,h⟩
        omega
      apply split_cap_piece rev u adm (t-1)
      · intro i; exact clip (!rev) (cap_branch_clip ..) (by omega) (high_cone rev q i u adm hd atx even (t-1))
      · exact clip rev (joint_clip ..) (by omega) (van_mono (by omega) fibreVan)

/-- Lower homology vanishes in both open half-intervals at a D-element. The flag selects the interval below the element or its order-dual above it. -/
theorem D_half_lower (rev : Bool) {x : El a b c} (adm : Admissible a b pA pB κ)
    (ih : SmallerCM (a+b+c)) (hd : isD x = true) : F11.LowerVanishing (coordComplex (half rev pA pB κ (some x))) := by
  classical
  by_cases hot : ∃ u q, peCoord x u = dHigh rev q
  · obtain ⟨u,q,atx⟩ := hot; exact D_active rev q u adm ih hd atx
  · have sh := (@allowed_coords _ _ _ pA pB κ x 2 hd).2.2
    cases rev
    · apply lower_from_cm (below_D_bare adm hd ?_)
      intro i
      exact (by decide : ∀ w : WE, peOK 2 w → (∀ q, w ≠ dHigh false q) → peMark 2 w = false)
        _ (sh i) (fun q eq => hot ⟨i,q,eq⟩)
    · apply lower_from_cm (above_D_bare adm hd ?_)
      intro i
      exact (by decide : ∀ w : WE, peOK 2 w → (∀ q, w ≠ dHigh true q) → peMark 2 w = true)
        _ (sh i) (fun q eq => hot ⟨i,q,eq⟩)

theorem cmadm_of_whole (whole : ∀ (a b c pA pB : ℕ) (κ : Bool), Admissible a b pA pB κ →
    SmallerCM (a+b+c) → 0 < F1.dim (DeltaP a b c pA pB κ) → F11.LowerVanishing (DeltaP a b c pA pB κ)) :
    L40ADM.CMADM := by
  apply cmadm_of_D_and_whole
  intro a b c pA pB κ adm ih lo hi ends core
  dsimp only
  intro pos
  cases core with
  | whole =>
    have eq : coordRange (famP a b c pA pB κ) none none = famP a b c pA pB κ := by ext; simp [coordRange,mem_openRange]
    have h := whole a b c pA pB κ adm ih
    rw [deltaP_orderComplex] at h
    rw [eq] at pos ⊢
    exact h pos
  | below x hd => exact D_half_lower false adm ih hd
  | above x hd => exact D_half_lower true adm ih hd

variable {n : ℕ}

/-- Windows of allowed signs on the PO and NO coordinates. -/
abbrev Signs (n : ℕ) := Fin n → Finset Bool
def supportSigns (X : Signs n) := Finset.univ.filter fun i => (X i).Nonempty
def freeSigns (X : Signs n) := Finset.univ.filter fun i => X i = Finset.univ
def partSign (X : Signs n) (u : Fin n) (s : Option Bool) : Signs n :=
  Function.update X u s.toFinset
private def permitsSigns (X : Signs n) (f : Fin n → WO) := ∀ j s, f j = .s s → s ∈ X j
def chooseSign (X : Signs n) (j : Fin n) := decide (true ∈ X j)
theorem chosen_sign {X : Signs n} {j : Fin n} (used : j ∈ supportSigns X) : chooseSign X j ∈ X j := by
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp used).2
  cases b <;> by_cases h : true ∈ X j <;> simp_all [chooseSign]
theorem only_sign {X : Signs n} (free : freeSigns X = ∅) {j : Fin n} {b : Bool} (hb : b ∈ X j) :
    chooseSign X j = b := by
  have ne : X j ≠ Finset.univ := fun h => by
    have m : j ∈ freeSigns X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simpa [free] using m
  cases b
  · apply decide_eq_false
    intro ht; apply ne
    ext s; cases s <;> simp [hb,ht]
  · exact decide_eq_true hb

theorem cut_free {X : Signs n} {u : Fin n} (h : u ∈ freeSigns X) (s : Option Bool) :
    freeSigns (partSign X u s) = (freeSigns X).erase u := by
  ext i
  simp only [freeSigns, Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  change (Function.update X u s.toFinset i = Finset.univ) ↔ i ≠ u ∧ X i = Finset.univ
  by_cases e : i = u
  · subst i
    have ne := (by decide : ∀ s : Option Bool, s.toFinset ≠ Finset.univ) s
    rw [Function.update_self]; exact ⟨fun a => (ne a).elim,fun a => (a.1 rfl).elim⟩
  · simp [Function.update_of_ne e,e]

theorem cut_support {X : Signs n} {u : Fin n} (h : u ∈ freeSigns X) (s : Option Bool) :
    supportSigns (partSign X u s) = if s.isSome then supportSigns X else (supportSigns X).erase u := by
  have full := (Finset.mem_filter.mp h).2
  cases s <;> ext i <;> by_cases e : i = u <;>
    simp [supportSigns,partSign,Function.update,e,full]

private def maskPermit (M : Bool) (X : Signs a) (Y : Signs b) (v : El a b c) :=
  permitsSigns X (poCoord v) ∧ permitsSigns Y (noCoord v) ∧ (M = true ∨ isD v = false)
private noncomputable def signedSet (X : Signs a) (Y : Signs b) (M : Bool) (pA pB : ℕ) (κ : Bool) : Finset (El a b 0) := by
  classical
  exact (famP a b 0 pA pB κ).filter (maskPermit M X Y)
private theorem mem_signed {X : Signs a} {Y : Signs b} {M : Bool} {v : El a b 0} :
    v ∈ signedSet X Y M pA pB κ ↔ v ∈ layer a b 0 pA pB κ ∧ maskPermit M X Y v := by classical exact Finset.mem_filter

private def hasMiddle (X : Signs a) (Y : Signs b) (M : Bool) := M && decide (supportSigns X = Finset.univ) && decide (supportSigns Y = Finset.univ)
private def baseLevel (X : Signs a) (Y : Signs b) (M : Bool) (pA pB : ℕ) : ℤ :=
  (((supportSigns X).card+pA)/2 : ℕ) + ((((supportSigns Y).card+pB)/2 : ℕ) : ℤ) - 1 + if hasMiddle X Y M then 1 else 0

def inclParity {n : ℕ} (W : Finset (Fin n)) (p : ℕ) (hp : p ≤ 1) : RankSelection (Fin n) where
  Ω := W
  X := ∅
  P := W
  rs := List.range' (2-p) ((W.card+p)/2) 2
  sub := Finset.empty_subset _
  extra := by simp
  sorted := by apply List.pairwise_lt_range' <;> decide
  bounds := by
    intro r hr; obtain ⟨i,hi,he⟩ := List.mem_range'.mp hr
    simp; omega
theorem mem_incl {W S : Finset (Fin n)} {p : ℕ} {hp : p ≤ 1} :
    S ∈ (inclParity W p hp).carrier ↔ S ⊆ W ∧ 0 < S.card ∧ S.card%2=p := by
  rw [RankSelection.mem_carrier]
  simp only [inclParity,Finset.empty_subset,true_and,List.mem_range']
  constructor
  · rintro ⟨sub,⟨i,hi,he⟩,j,hj,_⟩
    exact ⟨sub,Finset.card_pos.mpr ⟨j,hj⟩,by omega⟩
  · rintro ⟨sub,pos,par⟩
    have sz := Finset.card_le_card sub
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨sub,⟨(S.card+p)/2-1,by omega,by omega⟩,i,hi,sub hi⟩
theorem cm_incl (W : Finset (Fin n)) (p : ℕ) (hp : p ≤ 1) :
    @CMdim _ (enumOrder _) (orderComplex (inclParity W p hp).carrier) ((((W.card+p)/2 : ℕ) : ℤ)-1) := by
  let Z := inclParity W p hp
  by_cases non : W.Nonempty
  · have h := Z.pure_dim (enumOrder _) non
    exact ⟨h.1,Z.cm _,by simpa [Z,inclParity] using h.2⟩
  · have eq : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp non
    apply @CMdim_of_sized _ (enumOrder _) _ _ (Z.cm _)
    intro C h
    have ce : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨sub,pos,_⟩ := mem_incl.mp ((mem_orderComplex.mp h).1 hs)
      obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
      have m : j ∈ W := sub hj; rw [eq] at m; exact Finset.notMem_empty j m
    refine ⟨C,h,Finset.Subset.rfl,?_⟩
    simp [ce,eq]; omega

private def signedD (X : Signs a) (Y : Signs b) : El a b 0 :=
  .mk (fun j => .s (chooseSign X j)) (fun j => .s (chooseSign Y j)) (fun j => j.elim0)
private theorem signedD_kind (X : Signs a) (Y : Signs b) : HasKind pA pB κ (signedD X Y) 2 := by
  change isD _ = true
  simp [signedD,isD]
private def leftSigned (X : Signs a) (Y : Signs b) (S : Finset (Fin a)) := fSigned (signedD X Y) S
private def rightSigned (X : Signs a) (Y : Signs b) (S : Finset (Fin b)) := tSigned (signedD X Y) S
private noncomputable def sRow (X : Signs a) (Y : Signs b) (M : Bool) (k : Fin 4) (pA pB : ℕ) (κ : Bool) :=
  (signedSet X Y M pA pB κ).filter (fun v => knd pA pB κ v = k)
private theorem rowmem {X : Signs a} {Y : Signs b} {M : Bool} {k : Fin 4} {v} :
    v ∈ sRow X Y M k pA pB κ ↔ v ∈ signedSet X Y M pA pB κ ∧ knd pA pB κ v = k := Finset.mem_filter

private theorem kind_notD {v : El a b c} {k : Fin 4} (adm : Admissible a b pA pB κ)
    (h : HasKind pA pB κ v k) (ne : k ≠ 2) : isD v = false := by
  apply Bool.eq_false_iff.mpr
  intro d; exact ne ((knownKind adm h).symm.trans (knownKind adm (k := 2) d))

private theorem leftSigned_chart (X : Signs a) (Y : Signs b) (M : Bool) (adm : Admissible a b pA pB κ)
    (fixed : freeSigns X = ∅) :
    CMdim (coordComplex (sRow X Y M 1 pA pB κ)) (((((supportSigns X).card+pA)/2 : ℕ) : ℤ)-1) := by
  classical
  let Z := inclParity (supportSigns X) pA adm.1
  let R := sRow X Y M 1 pA pB κ
  let d := signedD X Y
  have sub (S : Finset (Fin a)) : S ⊆ poSet d := by rw [(facts_D (signedD_kind (pA := pA) (pB := pB) (κ := κ) X Y)).1]; exact Finset.subset_univ _
  have seteq (B : Finset (Fin a)) : poSet (leftSigned X Y B) = B := poSet_fSigned d B (sub B)
  have vertices (v : El a b 0) : v ∈ R ↔ ∃ B ∈ Z.carrier, v = leftSigned X Y B := by
    constructor
    · intro vm
      obtain ⟨sm,eq⟩ := rowmem.mp vm
      obtain ⟨m,ps,ns,mid⟩ := mem_signed.mp sm
      have hv : HasKind pA pB κ v 1 := by rw [← eq]; exact kindOf_spec m
      have par := (coord_sizes hv).1
      have shapes := allowed_coords hv
      have pos : 0 < (poSet v).card := by
        have h := (mark_pos hv).2.1 rfl
        apply h.resolve_right; have b := Finset.card_le_univ (peSet 1 v); simpa using b
      have atv (j : Fin a) (hn : poCoord v j ≠ .z) : ∃ t, poCoord v j = .s t ∧ t ∈ X j := by
        obtain ⟨t,ht⟩ := (by decide : ∀ w : WO, poOK 1 w → w ≠ .z → ∃ t, w = .s t) _ (shapes.1 j) hn
        exact ⟨t,ht,ps j t ht⟩
      refine ⟨poSet v,mem_incl.mpr ⟨?_,pos,par⟩,?_⟩
      · intro j hj; obtain ⟨t,_,mem⟩ := atv j (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,mem⟩
      · symm; apply coord_ext
        · funext j
          change (if j ∈ poSet v then WO.s (chooseSign X j) else .z) = poCoord v j
          simp only [poSet,Finset.mem_filter,Finset.mem_univ,true_and]
          by_cases ne : poCoord v j ≠ .z
          · obtain ⟨t,ht,mem⟩ := atv j ne
            simp [only_sign fixed mem,ht]
          · simp [ne,not_ne_iff.mp ne]
        · funext j; exact (of_decide_eq_true (shapes.2.1 j)).symm
        · funext j; exact j.elim0
    · rintro ⟨B,hm,rfl⟩
      obtain ⟨used,pos,par⟩ := mem_incl.mp hm
      have hv : HasKind pA pB κ (leftSigned X Y B) 1 := by
        apply mkF
        · intro j; split <;> simp [signedD,poCoord,noCoord]
        · change (poSet (leftSigned X Y B)).card%2 = pA; rwa [seteq]
        · intro j; rfl
        · intro j; exact j.elim0
        · rintro ⟨emp,_⟩; obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
          have e := emp j; simp [hj,signedD,poCoord] at e
      apply rowmem.mpr
      refine ⟨mem_signed.mpr ⟨mem_famP_iff.mpr ⟨_,hv⟩,?_,?_,Or.inr (kind_notD adm hv (by decide))⟩,knownKind adm hv⟩
      · intro j t e
        change (if j ∈ B then WO.s (chooseSign X j) else .z) = .s t at e
        by_cases hj : j ∈ B
        · simp [hj] at e; exact e ▸ chosen_sign (used hj)
        · simp [hj] at e
      · intro j t e; cases e
  have ch := @CMdim_order_chart _ _ (coordinateOrder a b 0) _ _ (enum a b 0)
    (enumOrder _) R Z.carrier (leftSigned X Y) vertices (fun B _ _ _ => signed_le_f d (sub B)) _ (cm_incl _ _ _)
  exact ch

private theorem rightSigned_chart (X : Signs a) (Y : Signs b) (M : Bool) (adm : Admissible a b pA pB κ)
    (fixed : freeSigns Y = ∅) :
    CMdim (coordComplex (sRow X Y M 3 pA pB κ)) (((((supportSigns Y).card+pB)/2 : ℕ) : ℤ)-1) := by
  classical
  let Z := inclParity (supportSigns Y) pB adm.2.1
  let R := sRow X Y M 3 pA pB κ
  let d := signedD X Y
  have sub (S : Finset (Fin b)) : S ⊆ noSet d := by rw [(facts_D (signedD_kind (pA := pA) (pB := pB) (κ := κ) X Y)).2]; exact Finset.subset_univ _
  have seteq (B : Finset (Fin b)) : noSet (rightSigned X Y B) = B := noSet_tSigned d B (sub B)
  have vertices (v : El a b 0) : v ∈ R ↔ ∃ B ∈ Z.carrier, v = rightSigned X Y B := by
    constructor
    · intro vm
      obtain ⟨sm,eq⟩ := rowmem.mp vm
      obtain ⟨m,ps,ns,mid⟩ := mem_signed.mp sm
      have hv : HasKind pA pB κ v 3 := by rw [← eq]; exact kindOf_spec m
      have par := (coord_sizes hv).2
      have shapes := allowed_coords hv
      have pos : 0 < (noSet v).card := by
        have h := (mark_pos hv).2.2 rfl
        exact h.resolve_right (by omega)
      have atv (j : Fin b) (hn : noCoord v j ≠ .T) : ∃ t, noCoord v j = .s t ∧ t ∈ Y j := by
        obtain ⟨t,ht⟩ := (by decide : ∀ w : WO, noOK 3 w → w ≠ .T → ∃ t, w = .s t) _ (shapes.2.1 j) hn
        exact ⟨t,ht,ns j t ht⟩
      refine ⟨noSet v,mem_incl.mpr ⟨?_,pos,par⟩,?_⟩
      · intro j hj; obtain ⟨t,_,mem⟩ := atv j (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,mem⟩
      · symm; apply coord_ext
        · funext j; exact (of_decide_eq_true (shapes.1 j)).symm
        · funext j
          change (if j ∈ noSet v then WO.s (chooseSign Y j) else .T) = noCoord v j
          simp only [noSet,Finset.mem_filter,Finset.mem_univ,true_and]
          by_cases ne : noCoord v j ≠ .T
          · obtain ⟨t,ht,mem⟩ := atv j ne
            simp [only_sign fixed mem,ht]
          · simp [ne,not_ne_iff.mp ne]
        · funext j; exact j.elim0
    · rintro ⟨B,hm,rfl⟩
      obtain ⟨used,pos,par⟩ := mem_incl.mp hm
      have hv : HasKind pA pB κ (rightSigned X Y B) 3 := by
        apply mkT
        · intro j; rfl
        · intro j; split <;> simp [signedD,poCoord,noCoord]
        · change (noSet (rightSigned X Y B)).card%2 = pB; rwa [seteq]
        · intro j; exact j.elim0
        · rintro ⟨emp,_⟩; obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
          have e := emp j; simp [hj,signedD,noCoord] at e
      apply rowmem.mpr
      refine ⟨mem_signed.mpr ⟨mem_famP_iff.mpr ⟨_,hv⟩,?_,?_,Or.inr (kind_notD adm hv (by decide))⟩,knownKind adm hv⟩
      · intro j t e; cases e
      · intro j t e
        change (if j ∈ B then WO.s (chooseSign Y j) else .T) = .s t at e
        by_cases hj : j ∈ B
        · simp [hj] at e; exact e ▸ chosen_sign (used hj)
        · simp [hj] at e
  have ch := @CMdim_order_chart _ _ (backwards (coordinateOrder a b 0)) _ _ (enum a b 0)
    (enumOrder _) R Z.carrier (rightSigned X Y) vertices (fun B _ _ _ => signed_le_t d (sub B)) _ (cm_incl _ _ _)
  rw [reverse_complex] at ch
  exact ch

private theorem ordinal_join {L R : Finset (El a b c)} {m n : ℤ} (dis : ∀ y ∈ R, y ∉ L)
    (cross : ∀ x ∈ L, ∀ y ∈ R, pLe x y) (lc : CMdim (coordComplex L) m) (rc : CMdim (coordComplex R) n) :
    CMdim (coordComplex (L ∪ R)) (m+n+1) := by
  classical
  letI : DecidableEq (El a b c) := (enum a b c).toDecidableEq
  have same : @Union.union _ (@Finset.instUnion _ (enum a b c).toDecidableEq) L R = L ∪ R := by ext; simp
  apply CMdim_split (@orderComplex_isComplex _ (coordinateOrder a b c) _) (· ∈ L) _ _ _ lc rc
  · intro C
    simp only [coordComplex,mem_orderComplex]
    constructor
    · rintro ⟨sub,ch⟩
      refine ⟨C ∩ L,⟨Finset.inter_subset_right,fun x hx y hy => ch x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1⟩,
        C ∩ R,⟨Finset.inter_subset_right,fun x hx y hy => ch x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1⟩,?_⟩
      ext x; simp only [Finset.mem_union,Finset.mem_inter]
      have h (hx : x ∈ C) : x ∈ L ∨ x ∈ R := by have hh := sub hx; simpa only [Finset.mem_union] using hh
      tauto
    · rintro ⟨A,⟨al,ac⟩,B,⟨br,bc⟩,rfl⟩
      refine ⟨fun v hv => ?_,?_⟩
      · simp only [Finset.mem_union] at hv ⊢; exact hv.imp (fun h => al h) (fun h => br h)
      intro x hx y hy
      rcases Finset.mem_union.mp hx with xa | xb <;> rcases Finset.mem_union.mp hy with ya | yb
      · exact ac _ xa _ ya
      · exact Or.inl (cross _ (al xa) _ (br yb))
      · exact Or.inr (cross _ (al ya) _ (br xb))
      · exact bc _ xb _ yb
  · exact fun C h x hx => (@mem_orderComplex _ (coordinateOrder ..) _ _).mp h |>.1 hx
  · exact fun C h x hx => dis x ((@mem_orderComplex _ (coordinateOrder ..) _ _).mp h |>.1 hx)

private theorem middle_of_D {X : Signs a} {Y : Signs b} {M : Bool} {v : El a b 0} (hd : isD v = true)
    (h : maskPermit M X Y v) : hasMiddle X Y M = true := by
  obtain ⟨p,n,m⟩ := h
  have sh := (@allowed_coords _ _ _ 0 0 false v 2 hd)
  have sup {n} {X : Signs n} {f : Fin n → WO} (h : ∀ i, ∃ t, f i = .s t) (p : permitsSigns X f) :
      supportSigns X = Finset.univ := by
    ext i; simp only [supportSigns,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    obtain ⟨t,ht⟩ := h i; exact ⟨t,p i t ht⟩
  simp [hasMiddle,m.resolve_right (by simp [hd]),sup (fun i => of_decide_eq_true (sh.1 i)) p,
    sup (fun i => of_decide_eq_true (sh.2.1 i)) n]

/-- With no PE coordinates and all signs fixed, a surviving D-element is a cone vertex. Otherwise the left and right parity selections form an ordinal sum. -/
private theorem fixed_base (X : Signs a) (Y : Signs b) (M : Bool) (adm : Admissible a b pA pB κ)
    (xf : freeSigns X = ∅) (yf : freeSigns Y = ∅) :
    Van (signedSet X Y M pA pB κ) (baseLevel X Y M pA pB) := by
  classical
  let A := signedSet X Y M pA pB κ
  by_cases mid : hasMiddle X Y M = true
  · obtain ⟨⟨yes,sx⟩,sy⟩ := (show (M = true ∧ supportSigns X = Finset.univ) ∧ supportSigns Y = Finset.univ by simpa [hasMiddle] using mid)
    let d := signedD X Y
    have dk : HasKind pA pB κ d 2 := signedD_kind X Y
    have perm {n} {W : Signs n} (h : supportSigns W = Finset.univ) : permitsSigns W (fun i => .s (chooseSign W i)) := by
      intro i t eq; cases eq
      apply chosen_sign; rw [h]; exact Finset.mem_univ _
    have dm : d ∈ A := mem_signed.mpr ⟨mem_famP_iff.mpr ⟨_,dk⟩,perm sx,perm sy,Or.inl yes⟩
    apply @Peeling.cone _ (coordinateOrder ..) _ (enum a b 0) A d dm
    intro v hv
    obtain ⟨vm,p,n,_⟩ := mem_signed.mp hv
    obtain ⟨k,hk⟩ := mem_famP_iff.mp vm
    have fixed {l : ℕ} {W : Signs l} (free : freeSigns W = ∅) {v : Fin l → WO} (h : permitsSigns W v) :
        ∀ i t, v i = .s t → chooseSign W i = t := fun i t eq => only_sign free (h i t eq)
    have sp := fixed xf p
    have sn := fixed yf n
    have sh := allowed_coords hk
    have low (kk : k ≤ 2) : pLe v d := by
      cases v with
      | mk p n e =>
        apply pLe_mk.mpr
        have rule : ∀ k : Fin 4, ∀ w : WO, ∀ t : Bool, k ≤ 2 → (poOK k w ∨ noOK k w) →
            (∀ s, w = .s s → t = s) → w.le (.s t) := by decide
        exact ⟨fun i => rule k _ _ kk (Or.inl (sh.1 i)) (sp i),
          fun i => rule k _ _ kk (Or.inr (sh.2.1 i)) (sn i),fun i => i.elim0⟩
    by_cases kk : k ≤ 2
    · exact Or.inl (low kk)
    · have eq : k = 3 := Fin.ext (by omega)
      subst k
      right
      cases v with
      | mk p n e =>
        apply pLe_mk.mpr
        have rule : ∀ w : WO, ∀ t : Bool, (poOK 3 w ∨ noOK 3 w) → (∀ s, w = .s s → t = s) → (WO.s t).le w := by decide
        exact ⟨fun i => rule _ _ (Or.inl (sh.1 i)) (sp i),fun i => rule _ _ (Or.inr (sh.2.1 i)) (sn i),fun i => i.elim0⟩
  · let L := sRow X Y M 1 pA pB κ
    let R := sRow X Y M 3 pA pB κ
    have eq : A = L ∪ R := by
      ext v
      simp only [L,R,Finset.mem_union,rowmem]
      constructor
      · intro h
        obtain ⟨m,allowed⟩ := mem_signed.mp h
        obtain ⟨k,hk⟩ := mem_famP_iff.mp m
        rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) k with rfl | rfl | rfl | rfl
        · have cap := (mark_pos hk).1 rfl
          have b : (peSet 0 v).card ≤ 0 := by simpa only [Fintype.card_fin] using Finset.card_le_univ (peSet 0 v)
          exact False.elim (Nat.not_lt_of_ge b cap)
        · exact Or.inl ⟨h,knownKind adm hk⟩
        · exact False.elim (mid (middle_of_D hk allowed))
        · exact Or.inr ⟨h,knownKind adm hk⟩
      · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    have cross {v w : El a b 0} (hl : v ∈ L) (hr : w ∈ R) : pLe v w := by
      obtain ⟨vA,ve⟩ := rowmem.mp hl
      obtain ⟨wA,we⟩ := rowmem.mp hr
      have fv := kindOf_spec (mem_signed.mp vA).1
      have tw := kindOf_spec (mem_signed.mp wA).1
      change HasKind pA pB κ v (knd pA pB κ v) at fv
      change HasKind pA pB κ w (knd pA pB κ w) at tw
      rw [ve] at fv; rw [we] at tw
      have f := allowed_coords fv; have h := allowed_coords tw
      cases v; cases w
      exact pLe_mk.mpr ⟨fun i => (by decide : ∀ v w, poOK 1 v → poOK 3 w → WO.le v w) _ _ (f.1 i) (h.1 i),
        fun i => (by decide : ∀ v w, noOK 1 v → noOK 3 w → WO.le v w) _ _ (f.2.1 i) (h.2.1 i),fun i => i.elim0⟩
    have join := ordinal_join (fun y (r : y ∈ R) (l : y ∈ L) => (by decide : (1 : Fin 4) ≠ 3)
      ((rowmem.mp l).2.symm.trans (rowmem.mp r).2)) (fun _ h _ h' => cross h h')
      (leftSigned_chart X Y M adm xf) (rightSigned_chart X Y M adm yf)
    rw [show signedSet X Y M pA pB κ = _ from eq]
    intro i hi
    apply lower_from_cm join.2.1 i
    rw [join.2.2]
    convert hi using 1
    unfold baseLevel
    rw [if_neg mid]
    ring

def meets (r : Option Bool) (w : WO) := ∀ t, w = WO.s t → t ∈ r
private theorem permits_cut {X : Signs n} {u : Fin n} (full : u ∈ freeSigns X) (s : Option Bool) (f : Fin n → WO) :
    permitsSigns (partSign X u s) f ↔ permitsSigns X f ∧ meets s (f u) := by
  have xu := (Finset.mem_filter.mp full).2
  constructor
  · intro h
    constructor
    · intro j t eq; by_cases e : j = u
      · subst j; rw [xu]; exact Finset.mem_univ _
      · simpa [partSign,e] using h j t eq
    · intro t eq; simpa [partSign] using h u t eq
  · rintro ⟨h,m⟩ j t eq
    by_cases e : j = u
    · subst j; simpa [partSign] using m t eq
    · simpa [partSign,e] using h j t eq

private theorem sign_glue {A : Finset (El a b c)} {B : Option Bool → Finset (El a b c)}
    (g : El a b c → WO) (slice : ∀ s v, v ∈ B s ↔ v ∈ A ∧ meets s (g v))
    (mon : ∀ x ∈ A, ∀ y ∈ A, pLe x y → (g x).le (g y)) {t : ℤ}
    (single : ∀ s, Van (B (some s)) t) (empty : Van (B none) (t-1)) : Van A t := by
  let O := enum a b c
  letI : DecidableEq (El a b c) := O.toDecidableEq
  let C (s : Option Bool) := coordComplex (B s)
  have tab : (∀ w : WO, (WO.s true).le w → meets (some true) w) ∧ (∀ w : WO, w.le (.s true) → meets (some true) w) ∧ (∀ w : WO, w ≠ .s true → meets (some false) w) ∧ (∀ w : WO, meets none w ↔ meets (some true) w ∧ meets (some false) w) := by
    unfold meets; decide
  have chart {f} (h : f ∈ coordComplex A) : ∃ s : Bool, ∀ v ∈ f, meets (some s) (g v) := by
    by_cases ex : ∃ v ∈ f, g v = .s true
    · obtain ⟨v,vf,e⟩ := ex
      refine ⟨true,?_⟩
      intro w wf
      obtain ⟨sub,ordered⟩ := (@mem_orderComplex _ (coordinateOrder ..) _ _).mp h
      rcases ordered v vf w wf with vw | wv
      · have q := mon _ (sub vf) _ (sub wf) vw
        rw [e] at q; exact tab.1 _ q
      · have q := mon _ (sub wf) _ (sub vf) wv
        rw [e] at q; exact tab.2.1 _ q
    · exact ⟨false,fun v hv => tab.2.2.1 _ (fun e => ex ⟨_,hv,e⟩)⟩
  have union : C (some true) ∪ C (some false) = coordComplex A := by
    ext F; simp only [C,Finset.mem_union,coordComplex,mem_orderComplex]
    constructor
    · rintro (⟨sub,c⟩ | ⟨sub,c⟩) <;> exact ⟨fun v hv => ((slice _ _).mp (sub hv)).1,c⟩
    · rintro ⟨sub,c⟩
      obtain ⟨s,h⟩ := chart ((@mem_orderComplex _ (coordinateOrder ..) _ _).mpr ⟨sub,c⟩)
      have inside : F ⊆ B (some s) := fun v hv => (slice _ _).mpr ⟨sub hv,h v hv⟩
      cases s
      · exact Or.inr ⟨inside,c⟩
      · exact Or.inl ⟨inside,c⟩
  have inter : C (some true) ∩ C (some false) = C none := by
    have e (w : WO) : meets none w ↔ meets (some true) w ∧ meets (some false) w := tab.2.2.2 w
    ext F; simp only [C,Finset.mem_inter,coordComplex,mem_orderComplex]
    constructor
    · rintro ⟨⟨h,c⟩,j,_⟩
      exact ⟨fun v hv => (slice _ _).mpr ⟨((slice _ _).mp (h hv)).1,(e _).mpr ⟨((slice _ _).mp (h hv)).2,((slice _ _).mp (j hv)).2⟩⟩,c⟩
    · rintro ⟨h,c⟩
      have get {v} (hv : v ∈ F) := (e _).mp (((slice _ _).mp (h hv)).2)
      exact ⟨⟨fun v hv => (slice _ _).mpr ⟨((slice _ _).mp (h hv)).1,(get hv).1⟩,c⟩,fun v hv =>
        (slice _ _).mpr ⟨((slice _ _).mp (h hv)).1,(get hv).2⟩,c⟩
  intro i hi; change Subsingleton (@F1.homology _ O (coordComplex A) i)
  rw [← union]
  apply @homology_union_zero _ O _ _ (@orderComplex_isComplex _ (coordinateOrder a b c) _)
    (@orderComplex_isComplex _ (coordinateOrder a b c) _) _ (single true i hi) (single false i hi)
  rw [inter]; exact empty _ (by omega)

private theorem first_drop (n p z : ℕ) (hp : p ≤ 1) (odd : (n+p)%2 = 1) (pos : 0 < z) (le : z ≤ n) :
    (z+p)/2 ≤ (z-1+p)/2 + (if z=n then 0 else 1) := by split <;> omega

private theorem level_P (X : Signs a) (Y : Signs b) (M : Bool) (adm : Admissible a b pA pB κ)
    {u} (h : u ∈ freeSigns X) :
    (∀ s, baseLevel (partSign X u (some s)) Y M pA pB = baseLevel X Y M pA pB) ∧
    baseLevel X Y M pA pB - 1 ≤ baseLevel (partSign X u none) Y M pA pB := by
  have us : u ∈ supportSigns X := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [(Finset.mem_filter.mp h).2]; exact Finset.univ_nonempty⟩
  constructor
  · intro s; simp [baseLevel,hasMiddle,cut_support h]
  · have drop := Finset.card_erase_add_one us
    have pos := Finset.card_pos.mpr ⟨u,us⟩
    have bd : (supportSigns X).card ≤ a := by simpa using Finset.card_le_univ (supportSigns X)
    have ne : (supportSigns X).erase u ≠ Finset.univ := fun eq => (Finset.notMem_erase u _) (eq ▸ Finset.mem_univ u)
    have fo := first_drop _ _ _ adm.1 adm.2.2.1 pos bd
    simp only [baseLevel,hasMiddle,cut_support h,Option.isSome_none,Bool.false_eq_true,ite_false,ne,decide_false,Bool.and_false,Bool.false_and]
    by_cases eq : supportSigns X = Finset.univ
    · have sz : (supportSigns X).card = a := by simp [eq]
      simp only [sz,ite_true] at fo
      split_ifs <;> omega
    · simp [eq]; omega

private theorem level_N (X : Signs a) (Y : Signs b) (M : Bool) (adm : Admissible a b pA pB κ)
    {u} (h : u ∈ freeSigns Y) :
    (∀ s, baseLevel X (partSign Y u (some s)) M pA pB = baseLevel X Y M pA pB) ∧
    baseLevel X Y M pA pB - 1 ≤ baseLevel X (partSign Y u none) M pA pB := by
  have us : u ∈ supportSigns Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [(Finset.mem_filter.mp h).2]; exact Finset.univ_nonempty⟩
  constructor
  · intro s; simp [baseLevel,hasMiddle,cut_support h]
  · have drop := Finset.card_erase_add_one us
    have pos := Finset.card_pos.mpr ⟨u,us⟩
    have bd : (supportSigns Y).card ≤ b := by simpa using Finset.card_le_univ (supportSigns Y)
    have ne : (supportSigns Y).erase u ≠ Finset.univ := fun eq => (Finset.notMem_erase u _) (eq ▸ Finset.mem_univ u)
    have fo := first_drop _ _ _ adm.2.1 adm.2.2.2.1 pos bd
    simp only [baseLevel,hasMiddle,cut_support h,Option.isSome_none,Bool.false_eq_true,ite_false,ne,decide_false,Bool.and_false,Bool.false_and]
    by_cases eq : supportSigns Y = Finset.univ
    · have sz : (supportSigns Y).card = b := by simp [eq]
      simp only [sz,ite_true] at fo
      split_ifs <;> omega
    · simp [eq]; omega

private theorem sign_base (X : Signs a) (Y : Signs b) (M : Bool) (adm : Admissible a b pA pB κ) :
    Van (signedSet X Y M pA pB κ) (baseLevel X Y M pA pB) := by
  classical
  generalize e : (freeSigns X).card+(freeSigns Y).card = n
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain xf | ⟨u,uf⟩ := (freeSigns X).eq_empty_or_nonempty
    · obtain yf | ⟨u,uf⟩ := (freeSigns Y).eq_empty_or_nonempty
      · exact fixed_base X Y M adm xf yf
      · let B (s : Option Bool) := signedSet X (partSign Y u s) M pA pB κ
        have smallerChart (s : Option Bool) : Van (B s) (baseLevel X (partSign Y u s) M pA pB) := by
          apply ih ((freeSigns X).card+(freeSigns (partSign Y u s)).card) _ X (partSign Y u s) rfl
          have card := Finset.card_erase_add_one uf
          rw [cut_free uf]; omega
        obtain ⟨single,empty⟩ := level_N X Y M adm uf
        apply sign_glue (B := B) (fun v => noCoord v u) _ (fun _ _ _ _ h => (projections h).2.1 u)
          (fun s => (single s) ▸ smallerChart (some s)) (van_mono empty (smallerChart none))
        intro s v
        simp only [B,mem_signed,maskPermit,permits_cut uf]
        tauto
    · let B (s : Option Bool) := signedSet (partSign X u s) Y M pA pB κ
      have smallerChart (s : Option Bool) : Van (B s) (baseLevel (partSign X u s) Y M pA pB) := by
        apply ih ((freeSigns (partSign X u s)).card+(freeSigns Y).card) _ (partSign X u s) Y rfl
        have card := Finset.card_erase_add_one uf
        rw [cut_free uf]; omega
      obtain ⟨single,empty⟩ := level_P X Y M adm uf
      apply sign_glue (B := B) (fun v => poCoord v u) _ (fun _ _ _ _ h => (projections h).1 u)
        (fun s => (single s) ▸ smallerChart (some s)) (van_mono empty (smallerChart none))
      intro s v
      simp only [B,mem_signed,maskPermit,permits_cut uf]
      tauto

def signedUniverse (n : ℕ) : Signs n := fun _ => Finset.univ
theorem support_univ (n : ℕ) : supportSigns (signedUniverse n) = Finset.univ := by
  ext i; simp [supportSigns,signedUniverse]
private theorem base_zero (adm : Admissible a b pA pB κ) (M : Bool) :
    Van ((famP a b 0 pA pB κ).filter (fun z => M = true ∨ isD z = false))
      (((a/2 : ℕ) : ℤ) + ((b/2 : ℕ) : ℤ) - 1 + if M then 1 else 0) := by
  have z := sign_base (signedUniverse a) (signedUniverse b) M adm
  have eq : signedSet (signedUniverse a) (signedUniverse b) M pA pB κ =
      (famP a b 0 pA pB κ).filter (fun z => M = true ∨ isD z = false) := by
    ext v; simp [mem_signed,maskPermit,permitsSigns,signedUniverse,layer]
  rw [eq] at z
  have ha : (a+pA)/2 = a/2 := by have x := adm.1; have y := adm.2.2.1; omega
  have hb : (b+pB)/2 = b/2 := by have x := adm.2.1; have y := adm.2.2.2.1; omega
  simpa [baseLevel,hasMiddle,support_univ,ha,hb] using z
private theorem Van_order_chart {V U : Type} [PartialOrder V] [PartialOrder U] [Nonempty U]
    (ordV : LinearOrder V) (ordU : LinearOrder U) (A : Finset V) (B : Finset U) (g : U → V)
    (vertices : ∀ x, x ∈ A ↔ ∃ u ∈ B, x = g u)
    (order : ∀ u ∈ B, ∀ v ∈ B, g u ≤ g v ↔ u ≤ v)
    (t : ℤ) (hB : @Peeling.Below _ _ ordU B t) : @Peeling.Below _ _ ordV A t := by
  classical
  let f (x : V) := if hx : x ∈ A then ((vertices x).mp hx).choose else Classical.ofNonempty
  have inv {x} (hx : x ∈ A) : f x ∈ B ∧ x = g (f x) := by
    simpa [f, hx] using ((vertices x).mp hx).choose_spec
  have img {u} (hu : u ∈ B) : g u ∈ A := (vertices _).mpr ⟨u,hu,rfl⟩
  have inv' {u} (hu : u ∈ B) : f (g u) = u := by
    obtain ⟨ht,he⟩ := inv (img hu)
    exact le_antisymm ((order _ ht _ hu).mp he.symm.le) ((order _ hu _ ht).mp he.le)
  suffices iso : @F11.SimpIso _ ordV _ ordU (orderComplex A) (orderComplex B) by
    intro i hi
    have h := @F11.Iso.siFacts.homIso V U ordV ordU _ _ iso
    obtain ⟨e⟩ := h.2 i
    letI := hB i hi
    exact e.injective.subsingleton
  apply @simpIso_of_maps _ _ ordV ordU _ _ (orderComplex_isComplex A) (orderComplex_isComplex B) f g
  · intro C hc
    obtain ⟨hs,hp⟩ := mem_orderComplex.mp hc
    apply mem_orderComplex.mpr
    refine ⟨Finset.image_subset_iff.mpr (fun x hx => (inv (hs hx)).1),?_⟩
    rintro _ hh _ hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨tx,ex⟩ := inv (hs hx)
    obtain ⟨ty,ey⟩ := inv (hs hy)
    exact (hp x hx y hy).imp (fun h => (order _ tx _ ty).mp (ex ▸ ey ▸ h))
      (fun h => (order _ ty _ tx).mp (ex ▸ ey ▸ h))
  · intro C hc
    obtain ⟨hs,hp⟩ := mem_orderComplex.mp hc
    apply mem_orderComplex.mpr
    refine ⟨Finset.image_subset_iff.mpr (fun x hx => img (hs hx)),?_⟩
    rintro _ hh _ hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact (hp x hx y hy).imp (order _ (hs hx) _ (hs hy)).mpr (order _ (hs hy) _ (hs hx)).mpr
  · exact fun _ h _ hx => (inv ((mem_orderComplex.mp h).1 hx)).2.symm
  · exact fun _ h _ hx => inv' ((mem_orderComplex.mp h).1 hx)

/-- The induction treats the full family and the family with every D-element removed. Removing the middle rank lowers the required vanishing degree by one. -/
def degree (a b c : ℕ) (M : Bool) : ℤ := ((a/2 : ℕ) : ℤ) + ((b/2 : ℕ) : ℤ) + (c : ℤ) - if M then 0 else 1
private noncomputable def globalSet (a b c pA pB : ℕ) (κ M : Bool) :=
  (layer a b c pA pB κ).filter (fun v => M = true ∨ knd pA pB κ v ≠ 2)
private theorem mem_global {v : El a b c} {M : Bool} :
    v ∈ globalSet a b c pA pB κ M ↔ v ∈ layer a b c pA pB κ ∧ (M = true ∨ knd pA pB κ v ≠ 2) := Finset.mem_filter
private abbrev GlobalIH (n : ℕ) := ∀ a b c pA pB κ M, a+b+c < n → Admissible a b pA pB κ →
  Van (globalSet a b c pA pB κ M) (degree a b c M)
private theorem global_zero (M : Bool) (adm : Admissible a b pA pB κ) :
    Van (globalSet a b 0 pA pB κ M) (degree a b 0 M) := by
  have eq : globalSet a b 0 pA pB κ M = (famP a b 0 pA pB κ).filter (fun z => M = true ∨ isD z = false) := by
    ext v; rw [mem_global,Finset.mem_filter]; apply and_congr_right; intro vm
    apply or_congr_right
    have h := kindOf_spec vm
    exact ⟨fun n => kind_notD adm h n,fun hd eq => by
      have d : isD v = true := (show HasKind pA pB κ v 2 from by rw [← eq]; exact h)
      simp [hd] at d⟩
  rw [eq]; have h := base_zero adm M; cases M <;> simpa [degree] using h

private theorem residual_degree (s : Side) {v : El a b c} (adm : Admissible a b pA pB κ)
    (hv : HasKind pA pB κ v s.tag) (atom : depth (decide (s = .rear)) pA pB κ v = 1) (M : Bool) :
    degree (ps s v).card (ns s v).card (es s v).card M = degree a b c M - 1 := by
  obtain ⟨ep,en,ee⟩ := drops (allowed_coords hv)
  have live := coord_sizes hv
  have b := (familyRank_bounds adm hv).2
  obtain ⟨p,q,ha,hb,caps⟩ := adm
  have rv : rankOf pA pB κ v = familyRank s.tag v := r_eq (by exact ⟨p,q,ha,hb,by assumption⟩) hv
  rw [depth,rv] at atom
  cases s <;> simp_all [Side.tag,depth,dimRank,rankAt,familyRank,sizeRule,degree] <;> omega

set_option maxHeartbeats 2000000 in
private theorem exceptional_global (rev : Bool) {z : El a b c} {M} (adm : Admissible a b pA pB κ)
    (ih : GlobalIH (a+b+c)) (zm : z ∈ globalSet a b c pA pB κ M)
    (tag : if rev then knd pA pB κ z = 3 else knd pA pB κ z ≤ 1)
    (atom : depth rev pA pB κ z = 1) :
    Van ((globalSet a b c pA pB κ M).filter (fun y => flip rev pLe z y = true ∧ z ≠ y)) (degree a b c M-1) := by
  classical
  have zk := kindOf_spec (mem_global.mp zm).1
  have run (s : Side) (r : decide (s = .rear) = rev) (hz : HasKind pA pB κ z s.tag) :
      Van ((globalSet a b c pA pB κ M).filter (fun y => flip rev pLe z y = true ∧ z ≠ y)) (degree a b c M-1) := by
    let P := (globalSet a b c pA pB κ M).filter (fun y => flip rev pLe z y = true ∧ z ≠ y)
    let Q := globalSet (ps s z).card (ns s z).card (es s z).card (s.pa pA) (s.pb pB) (s.caps κ) M
    let g := liftVertex s z pA pB κ
    have equiv (v : El a b c) : v ∈ P ↔ v ∈ carrier s z pA pB κ ∧ (M = true ∨ knd pA pB κ v ≠ 2) := by
      have cmp : flip rev pLe z v = s.compare pLe z v := by subst rev; cases s <;> rfl
      simp only [P,Finset.mem_filter,mem_global,mem_carrier,cmp]
      constructor
      · rintro ⟨⟨vm,allow⟩,le,ne⟩; exact ⟨⟨vm,le,ne.symm⟩,allow⟩
      · rintro ⟨⟨vm,le,ne⟩,allow⟩; exact ⟨⟨vm,allow⟩,le,ne.symm⟩
    have ksame {w} (hw : w ∈ family s z pA pB κ) : knd pA pB κ (g w) = knd (s.pa pA) (s.pb pB) (s.caps κ) w := by
      have hk := kindOf_spec hw
      have kp := permits_residual hk
      have sh := extend_shape kp (allowed_coords hz) (allowed_coords hk)
      have bo := extend_bounds kp (allowed_coords hz) (allowed_coords hk)
      apply knownKind adm
      apply ((correspondence adm hz kp sh bo).mp ?_).1
      rwa [proj_extend]
    have vert (v : El a b c) : v ∈ P ↔ ∃ w ∈ Q, v = g w := by
      rw [equiv]
      constructor
      · rintro ⟨vp,allowed⟩
        obtain ⟨wq,eq⟩ := mem_project adm hz vp
        refine ⟨project s z v,mem_global.mpr ⟨wq,?_⟩,eq.symm⟩
        simpa only [← ksame wq,show g (project s z v) = v from eq] using allowed
      · rintro ⟨w,wm,rfl⟩
        obtain ⟨wm,allow⟩ := mem_global.mp wm
        exact ⟨lift_mem adm hz wm,by rwa [ksame wm]⟩
    letI : Nonempty (ResidualEl s z) := ⟨.mk (fun _ => .z) (fun _ => .z) (fun _ => .bot)⟩
    have sm := ih _ _ _ _ _ _ M (smaller hz) (admissible adm hz)
    rw [residual_degree s adm hz (r ▸ atom) M] at sm
    exact @Van_order_chart _ _ (coordinateOrder a b c) (coordinateOrder ..) _ (enum a b c) (enum ..) P Q g vert
      (fun _ hu _ hv => lift_le adm hz (mem_global.mp hu).1 (mem_global.mp hv).1) _ sm
  cases rev
  · change knd pA pB κ z ≤ 1 at tag
    by_cases e : knd pA pB κ z = 0
    · exact run .cap rfl (by change HasKind pA pB κ z 0; rwa [← e])
    · have f : knd pA pB κ z = 1 := Fin.ext (by omega)
      exact run .front rfl (by change HasKind pA pB κ z 1; rwa [← f])
  · change knd pA pB κ z = 3 at tag
    exact run .rear rfl (by change HasKind pA pB κ z 3; rwa [← tag])

private theorem global_scope (move : Bool) (u : Fin c) {M} {z : El a b c} (adm : Admissible a b pA pB κ) (zm : z ∈ globalSet a b c pA pB κ M) :
    inScope move none κ (labelAt u pA pB κ z) := by
  exact slot_scoped (rev := move) (x := none) adm (by simp) (mem_half.mpr ⟨(mem_global.mp zm).1,by simp⟩)

private theorem clip_global (move : Bool) (u : Fin c) {M} (adm : Admissible a b pA pB κ)
    (ih : GlobalIH (a+b+c)) {m cold : Mask} {g : Loc → WE}
    (cert : Clip move move none κ (decide (pB = 1)) m cold g) {t : ℤ} (level : t ≤ degree a b c M)
    (old : Van (patch (globalSet a b c pA pB κ M) u pA pB κ cold) t) :
    Van (patch (globalSet a b c pA pB κ M) u pA pB κ m) t := by
  classical
  let A := globalSet a b c pA pB κ M
  let P := patch A u pA pB κ m
  let C := patch A u pA pB κ cold
  let loc := @labelAt a b c u pA pB κ
  let ok {z} (h : z ∈ A) := global_scope move u adm h
  have mem {z} (h : z ∈ A) := (mem_global.mp h).1
  have sub : C ⊆ P := fun z hz => mem_patch.mpr ⟨(mem_patch.mp hz).1,cert.subset _ (ok (mem_patch.mp hz).1) (mem_patch.mp hz).2⟩
  apply (oriented_van move t).mp
  apply @Peeling.add_upper _ (ordC a b c move) _ (enum a b c) P C sub t (depth move pA pB κ)
    (fun _ h _ h' => depth_strict move adm (mem (mem_patch.mp h).1) (mem (mem_patch.mp h').1)) ((oriented_van move t).mpr old)
  intro z zp zc
  obtain ⟨zA,hz⟩ := mem_patch.mp zp
  have nc : ¬cold (loc z) := fun h => zc (mem_patch.mpr ⟨zA,h⟩)
  obtain ⟨hw,hc,below,ne,endpoint⟩ := cert.restrict _ (ok zA) hz nc
  let w := replaceE u (g (loc z)) z
  have wz : (ordC a b c move).lt w z := by
    apply (oriented_lt ..).mpr
    exact ⟨replacement_above move (by cases move <;> exact le_self' z) (precedes_slot move below),
      fun eq => ne (by change g (loc z) = peCoord z u; simpa only [w,replace_at] using congrArg (fun v => peCoord v u) eq)⟩
  have rescue (r : Bool) (mv : move = r)
      (cover : ∀ l, inScope move none κ l → precedesR r (loc z) l → m l)
      (tag : if r then knd pA pB κ z = 3 else knd pA pB κ z ≤ 1)
      (atom : depth r pA pB κ z = 1) :
      (∀ y ∈ C, ¬ (ordC a b c move).lt y z) ∧
      @Peeling.Below _ (ordC a b c move) (enum a b c) (P.filter (fun y => (ordC a b c move).lt z y)) (t-1) := by
    subst move
    refine ⟨?_,(oriented_van r _).mpr ?_⟩
    · intro y yc lt
      have ym := mem (mem_patch.mp yc).1
      have yp := depth_pos r adm ym
      have yl := depth_strict r adm ym (mem zA) lt
      omega
    · have eq : P.filter (fun y => (ordC a b c r).lt z y) = A.filter (fun y => flip r pLe z y = true ∧ z ≠ y) := by
        ext y
        simp only [P,Finset.mem_filter,mem_patch,oriented_lt]
        constructor
        · rintro ⟨⟨ya,_⟩,h⟩; exact ⟨ya,h⟩
        · rintro ⟨ya,h⟩
          exact ⟨⟨ya,cover _ (ok ya) (oriented_mono r u adm (mem zA) (mem ya) h.1)⟩,h⟩
      rw [eq]
      exact van_mono (by omega) (exceptional_global r adm ih zA tag atom)
  rcases change_live (u := u) adm (kindOf_spec (mem zA)) hw with good | ⟨k,e,atom,par⟩ | ⟨k,e,atom,par⟩
  · left
    have wl : loc w = stateUpdate g (loc z) := Prod.ext (knownKind adm good) (replace_at ..)
    have wA : w ∈ A := mem_global.mpr ⟨mem_famP_iff.mpr ⟨_,good⟩,by
      change M = true ∨ knd pA pB κ w ≠ 2
      rw [show knd pA pB κ w = _ from knownKind adm good]
      exact (mem_global.mp zA).2⟩
    refine ⟨w,mem_patch.mpr ⟨wA,by change cold (loc w) = true; rw [wl]; exact hc⟩,wz,?_⟩
    intro y yc yz
    obtain ⟨yA,hc'⟩ := mem_patch.mp yc
    have yl := ((oriented_lt ..).mp yz).1
    exact (oriented_le ..).mpr (replacement_below move yl (precedes_slot move
      (cert.greatest _ _ (ok yA) (ok zA) hc' hz nc (oriented_mono move u adm (mem yA) (mem zA) yl))))
  · right
    have par' : (loc z).1 = 1 → κ = false := fun h => by
      have p := par h
      apply Bool.eq_false_iff.mpr; intro yes; have one := adm.2.2.2.2.mp yes; omega
    have okz := ok zA
    have elig : _ := fun w => @cert.failLeft (loc z) w (by
      simp only [Bool.and_eq_true, Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨okz,hz⟩,Bool.eq_false_iff.mpr nc⟩,k⟩,e⟩,par'⟩)
    exact rescue false (elig (loc z)).1 (fun w => (elig w).2.2) k atom
  · right
    obtain ⟨mv,rv,cover⟩ := cert.failRight _ (ok zA) hz nc k e (by simp [par])
    exact rescue true mv cover k atom

def profile (d e : WE) (k : Fin 4) := if k ≤ 1 then .bot else if k = 2 then d else e
private def profileMask (d e : WE) : Mask := fun z => decide (z.2 = profile d e z.1)

private theorem prof_kind {u : Fin c} {v : El a b c} {k : Fin 4} {d e : WE} (hd : peOK 2 d) (he : peOK 3 e)
    (guard : e = .top ∨ pB = 1) (at_u : peCoord v u = profile d e k) :
    HasKind pA pB κ v k ↔ HasKind pA pB κ (thin u v) k := by
  by_cases k3 : k = 3
  swap
  · apply neutral_kind_iff u hd
    rwa [show profile d e k = neutral d k from (by decide : ∀ d e : WE, ∀ k : Fin 4, k ≠ 3 → profile d e k = neutral d k) d e k k3] at at_u
  subst k
  rcases guard with rfl | odd
  · exact neutral_kind_iff u hd at_u
  · change peCoord v u = e at at_u
    rw [kind_iff,kind_iff]
    have shape : Shape 3 v ↔ Shape 3 (thin u v) := by
      constructor
      · exact fun h => ⟨h.1,h.2.1,fun _ => h.2.2 _⟩
      · intro h
        refine ⟨h.1,h.2.1,?_⟩
        have re := congrArg peCoord (thick_thin u v)
        rw [← re]
        apply fill_pred (fun _ w => peOK 3 w = true)
        · intro _ _; rwa [at_u]
        · exact h.2.2
    rw [shape]
    apply and_congr_right
    intro _
    change ((noSet v).card%2 = pB ∧ (0 < (noSet v).card ∨ _)) ↔
      ((noSet v).card%2 = pB ∧ (0 < (noSet v).card ∨ _))
    omega

private theorem profile_van {u : Fin c} {d e : WE} (hd : peOK 2 d) (he : peOK 3 e) (guard : e = .top ∨ pB = 1)
    (order : ∀ i j : Fin 4, i ≤ j → (profile d e i).le (profile d e j))
    (adm : Admissible a b pA pB κ) (ih : GlobalIH (a+b+c)) (M : Bool) :
    Van (patch (globalSet a b c pA pB κ M) u pA pB κ (profileMask d e)) (degree a b c M-1) := by
  classical
  let P := patch (globalSet a b c pA pB κ M) u pA pB κ (profileMask d e)
  let Q := globalSet a b (outside u).card pA pB κ M
  let g (w : El a b (outside u).card) := thicken u (profile d e (knd pA pB κ w)) w
  have eqk {w} (wm : w ∈ Q) : knd pA pB κ (g w) = knd pA pB κ w := by
    have at_u := thick_at u (profile d e (knd pA pB κ w)) w
    apply knownKind adm
    apply (prof_kind hd he guard at_u).mpr
    simpa only [thin_thick] using kindOf_spec (mem_global.mp wm).1
  have vert (v) : v ∈ P ↔ ∃ w ∈ Q, v = g w := by
    constructor
    · intro h
      obtain ⟨vm,hp⟩ := mem_patch.mp h
      obtain ⟨vf,allow⟩ := mem_global.mp vm
      have eq : peCoord v u = profile d e (knd pA pB κ v) := of_decide_eq_true hp
      have wk := (prof_kind hd he guard eq).mp (kindOf_spec vf)
      have ew := knownKind adm wk
      exact ⟨thin u v,mem_global.mpr ⟨mem_famP_iff.mpr ⟨_,wk⟩,by rwa [ew]⟩,by simp only [g,ew,← eq,thick_thin]⟩
    · rintro ⟨w,wm,rfl⟩
      have at_u := thick_at u (profile d e (knd pA pB κ w)) w
      have hk := (prof_kind (pA := pA) (κ := κ) hd he guard at_u).mpr (by rw [thin_thick]; exact kindOf_spec (mem_global.mp wm).1)
      refine mem_patch.mpr ⟨mem_global.mpr ⟨mem_famP_iff.mpr ⟨_,hk⟩,by rw [eqk wm]; exact (mem_global.mp wm).2⟩,?_⟩
      exact decide_eq_true (show peCoord (g w) u = profile d e (knd pA pB κ (g w)) by rw [eqk wm]; exact at_u)
  have cmp {v w} (hm : v ∈ Q) (hn : w ∈ Q) : pLe (g v) (g w) = true ↔ pLe v w = true := by
    constructor
    · exact fun h => by simpa only [g,thin_thick] using thin_mono u h
    · intro vw
      have ij := kinds_mono adm (kindOf_spec (mem_global.mp hm).1) (kindOf_spec (mem_global.mp hn).1) vw
      exact thick_mono u (order _ _ ij) vw
  have sz := outside_size u
  have smaller := ih a b (outside u).card pA pB κ M (by omega) adm
  letI : Nonempty (El a b (outside u).card) := ⟨.mk (fun _ => .z) (fun _ => .z) (fun _ => .bot)⟩
  apply @Van_order_chart _ _ (coordinateOrder a b c) (coordinateOrder ..) _ (enum ..) (enum ..) P Q g vert (fun _ hv _ hw => cmp hv hw)
  apply van_mono _ smaller
  unfold degree; omega

def compat (t s : Option Bool) : Bool := t.isNone || decide (t = s)
private def cutMask (base : Mask) (read : WE → Option Bool) (s : Option Bool) : Mask :=
  fun z => base z && compat (read z.2) s
def og (s : Option Bool) := cutMask allMask readO s
private def oi (q : Bool) (i : Option Bool) := cutMask (og (some q)) readItem i
private def oih (q : Bool) (h : Option Bool) := cutMask (oi q none) readH h
private def oh (h : Option Bool) := cutMask (og none) readH h

private def fillHigh (q i : Bool) (k : Fin 4) := if k = 3 then WE.top else highAt false q i k
def gh (q i : Bool) : Mask := fun z => decide (z.2 = fillHigh q i z.1)
def gl (h : Bool) := profileMask (.h h) (.h h)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem go_high (q i caps pb : Bool) :
    Clip true true none caps pb (oi q (some i)) (gh q i) (fun z => fillHigh q i z.1) := by
  cases q <;> cases i <;> constructor <;> revert caps pb <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem go_low (q h caps pb : Bool) :
    Clip false false none caps pb (oih q (some h)) (gl h) (fun z => profile (.h h) (.h h) z.1) := by
  cases q <;> cases h <;> constructor <;> revert caps pb <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem go_low' (h caps pb : Bool) :
    Clip false false none caps pb (oh (some h)) (gl h) (fun z => profile (.h h) (.h h) z.1) := by
  cases h <;> constructor <;> revert caps pb <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem go_neutral (q caps pb : Bool) :
    Clip false false none caps pb (oih q none) (profileMask (.o q) .top) (fun z => profile (.o q) .top z.1) := by
  cases q <;> constructor <;> revert caps pb <;> decide

private def Coherent (read : WE → Option Bool) := ∀ x y p q, x.le y → read x = some p → read y = some q → p = q

private theorem split_read {A : Finset (El a b c)} (u : Fin c) (adm : Admissible a b pA pB κ)
    (sub : A ⊆ layer a b c pA pB κ) (m : Mask) (read : WE → Option Bool) (coh : Coherent read) (t : ℤ)
    (branch : ∀ q, Van (patch A u pA pB κ (cutMask m read (some q))) t)
    (common : Van (patch A u pA pB κ (cutMask m read none)) (t-1)) : Van (patch A u pA pB κ m) t := by
  apply split_patch u adm sub m _ _ _ _ _ t (branch true) (branch false) common
  · intro v _
    let z := labelAt u pA pB κ v
    exact (by decide : ∀ b : Bool, ∀ v : Option Bool,
      (b ↔ (b && compat v (some true)) ∨ (b && compat v (some false))) ∧
      ((b && compat v none) ↔ (b && compat v (some true)) ∧ (b && compat v (some false)))) (m z) (read z.2)
  · intro z w h
    have c (p q : Bool) : read z.2 = some p → read w.2 = some q → p = q := coh _ _ _ _ (Bool.and_eq_true_iff.mp h).2
    exact (by decide : ∀ b b' : Bool, ∀ v w : Option Bool, (∀ p q, v = some p → w = some q → p = q) →
      ((b && compat v (some true)) → ¬(b && compat v (some false)) → (b' && compat w (some false)) → (b' && compat w (some true))) ∧
      ((b && compat v (some false)) → ¬(b && compat v (some true)) → (b' && compat w (some true)) → (b' && compat w (some false))))
      _ _ _ _ c

private theorem scope_global_cones (u : Fin c) (q i : Bool) (M : Bool) (adm : Admissible a b pA pB κ) :
    (∀ t, Van (patch (globalSet a b c pA pB κ M) u pA pB κ (gh q i)) t) ∧
    (pB = 0 → ∀ t, Van (patch (globalSet a b c pA pB κ M) u pA pB κ (gl q)) t) := by
  have seedM (r : Bool) (even : r = true → pB = 0) :
      seed (a := a) (b := b) u r q i κ ∈ globalSet a b c pA pB κ M := by
    have h := seed_kind u r q i adm even
    exact mem_global.mpr ⟨mem_famP_iff.mpr ⟨_,h⟩,Or.inr (by rw [knownKind adm h]; exact (by decide : ∀ r caps, seedKind r caps ≠ 2) _ _)⟩
  constructor
  · intro t
    let v := seed (a := a) (b := b) u false q i κ
    have even : false = true → pB = 0 := by simp
    have k := knownKind adm (seed_kind u false q i adm even)
    have val : peCoord v u = highAt false q i (seedKind false κ) := by cases κ <;> simp [v,seed,highAt,seedKind,peCoord]
    apply @Peeling.cone _ (coordinateOrder a b c) _ (enum ..) _ v
    · apply mem_patch.mpr; refine ⟨seedM false even,?_⟩
      apply decide_eq_true
      change peCoord v u = fillHigh q i (knd pA pB κ v)
      rw [show knd pA pB κ v = _ from k,val]; cases κ <;> rfl
    · intro y h; obtain ⟨hy,atY⟩ := mem_patch.mp h
      have scope := global_scope false u adm hy
      apply Or.inr
      apply seed_below false q i κ u
      exact (by decide : ∀ q i caps, ∀ z : Loc, inScope false none caps z → gh q i z →
        flip false WE.le (highAt false q i (seedKind false caps)) z.2) _ _ _ _ scope atY
  · intro pb t
    let v := seed (a := a) (b := b) u true q i κ
    have k := knownKind adm (seed_kind u true q i adm (fun _ => pb))
    have val : peCoord v u = WE.h q := by simp [v,seed,peCoord]
    apply @Peeling.cone _ (coordinateOrder a b c) _ (enum ..) _ v
    · apply mem_patch.mpr; refine ⟨seedM true (fun _ => pb),?_⟩
      apply decide_eq_true
      change peCoord v u = profile (.h q) (.h q) (knd pA pB κ v)
      rw [show knd pA pB κ v = _ from k,val]; rfl
    · intro y h; obtain ⟨hy,atY⟩ := mem_patch.mp h
      have scope := global_scope true u adm hy
      apply Or.inl
      apply seed_below true q i κ u
      exact (by decide : ∀ q i caps, ∀ z : Loc, inScope true none caps z → gl q z →
        flip true WE.le (highAt true q i (seedKind true caps)) z.2) _ _ _ _ scope atY

private theorem no_middle_patch (u : Fin c) (M : Bool) (adm : Admissible a b pA pB κ) :
    patch (globalSet a b c pA pB κ M) u pA pB κ (oh none) =
      patch (globalSet a b c pA pB κ false) u pA pB κ (profileMask (.o false) .top) := by
  ext v; simp only [mem_patch,mem_global]
  by_cases vm : v ∈ layer a b c pA pB κ
  · simp only [vm,true_and,Bool.false_eq_true,false_or]
    have sh := (allowed_coords (kindOf_spec vm)).2.2 u
    exact (by decide : ∀ M : Bool, ∀ z : Loc, peOK z.1 z.2 → (((M = true ∨ z.1 ≠ 2) ∧ oh none z) ↔
      (z.1 ≠ 2 ∧ profileMask (.o false) .top z))) M (labelAt u pA pB κ v) sh
  · simp [vm]

/-- Split chains by the orientation, item sign, and half sign at one PE coordinate. Cells common to both sign choices use a vanishing bound one degree lower. -/
private theorem global_active (u : Fin c) (M : Bool) (adm : Admissible a b pA pB κ) (ih : GlobalIH (a+b+c)) :
    Van (globalSet a b c pA pB κ M) (degree a b c M) := by
  let A := globalSet a b c pA pB κ M
  let t := degree a b c M
  have sub : A ⊆ layer a b c pA pB κ := fun _ hv => (mem_global.mp hv).1
  have low (h : Bool) : Van (patch A u pA pB κ (gl h)) (t-1) := by
    by_cases pb : pB = 0
    · exact (scope_global_cones u h false M adm).2 pb _
    · have odd : pB = 1 := by have b := adm.2.1; omega
      exact profile_van ((by decide : ∀ h : Bool, peOK 2 (.h h)) h) ((by decide : ∀ h : Bool, peOK 3 (.h h)) h) (Or.inr odd)
        ((by decide : ∀ h : Bool, ∀ i j : Fin 4, i ≤ j → (profile (.h h) (.h h) i).le (profile (.h h) (.h h) j)) h) adm ih M
  have neut (q : Bool) : Van (patch A u pA pB κ (profileMask (.o q) .top)) (t-1) := by
    exact profile_van ((by decide : ∀ q : Bool, peOK 2 (.o q)) _) (by decide) (Or.inl rfl)
      ((by decide : ∀ q : Bool, ∀ i j : Fin 4, i ≤ j → (profile (.o q) .top i).le (profile (.o q) .top j)) _) adm ih M
  have glue (m : Mask) (r : WE → Option Bool) (hr : Coherent r) (s : ℤ) := @split_read _ _ _ pA pB κ A u adm sub m r hr s
  change Van A t
  rw [← patch_all (pA := pA) (pB := pB) (κ := κ) A u]
  apply glue allMask readO (by unfold Coherent; decide) t
  · intro q
    apply glue (og (some q)) readItem (by unfold Coherent; decide) t
    · intro i
      exact clip_global true u adm ih (go_high ..) le_rfl ((scope_global_cones u q i M adm).1 t)
    · apply glue (oi q none) readH (by unfold Coherent; decide) (t-1)
      · intro h
        exact clip_global false u adm ih (go_low ..) (by omega) (low h)
      · exact clip_global false u adm ih (go_neutral ..) (by omega) (van_mono (by omega) (neut q))
  · apply glue (og none) readH (by unfold Coherent; decide) (t-1)
    · intro h; exact clip_global false u adm ih (go_low' ..) (by omega) (low h)
    · change Van (patch (globalSet a b c pA pB κ M) u pA pB κ (oh none)) _
      rw [no_middle_patch u M adm]
      have v := profile_van (u := u) (d := .o false) (e := .top) (by decide) (by decide) (Or.inl rfl) (by decide) adm ih false
      apply van_mono _ v
      dsimp [t,degree]; cases M <;> simp <;> omega

private theorem global_all (n : ℕ) : GlobalIH n := by
  induction n with
  | zero => intro a b c pA pB κ M lt; omega
  | succ n ind =>
    intro a b c pA pB κ M lt adm
    cases c with
    | zero => exact global_zero M adm
    | succ c =>
      apply global_active (⟨0,by omega⟩ : Fin (c+1)) M adm
      exact fun a' b' c' p q k m h => ind a' b' c' p q k m (by omega)

/-- The full-family instance of the simultaneous induction gives lower integral homology vanishing for the entire order complex. -/
theorem whole_lower (adm : Admissible a b pA pB κ) : F11.LowerVanishing (DeltaP a b c pA pB κ) := by
  have h := global_all (a+b+c+1) a b c pA pB κ true (by omega) adm
  have eq : globalSet a b c pA pB κ true = famP a b c pA pB κ := by ext; simp [mem_global,layer]
  rw [eq] at h
  intro i hi
  rw [deltaP_orderComplex]
  apply h
  rw [deltaP_dim adm] at hi
  simpa [degree] using hi

end Residual
end CMADMAux

theorem unitProof_CMADM : L40ADM.CMADM := by
  apply CMADMAux.Residual.cmadm_of_whole
  intro a b c pA pB κ adm _ _
  exact CMADMAux.Residual.whole_lower adm
