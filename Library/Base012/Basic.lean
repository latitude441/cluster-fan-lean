/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## Joins on a linearly ordered disjoint sum -/

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- The face `s ⊔ t` of a join: the disjoint union of `s ⊆ V` and `t ⊆ V'`, as a finite subset of
the lexicographically ordered sum `V ⊕ₗ V'`. -/
def joinFace (s : Finset V) (t : Finset V') : Finset (V ⊕ₗ V') :=
  (s.disjSum t).map toLex.toEmbedding

/-- The join `K * L = {s ⊔ t : s ∈ K, t ∈ L}` (the empty face allowed in each factor, so `K` and `L`
are subcomplexes of `K * L`). -/
def join (K : Finset (Finset V)) (L : Finset (Finset V')) : Finset (Finset (V ⊕ₗ V')) :=
  (K ×ˢ L).image (fun p => joinFace p.1 p.2)

end Join

/-! ## Lower vanishing and homology isomorphism -/

section LV

variable {V : Type*} [LinearOrder V]

/-- `Δ` has lower vanishing: `H~_i(Δ; ℤ) = 0` for every `i < dim Δ`. -/
def LowerVanishing (Δ : Finset (Finset V)) : Prop :=
  ∀ i : ℤ, i < dim Δ → Subsingleton (homology Δ i)

/-- `K` (on `V`) and `L` (on `V'`) have the same dimension and isomorphic reduced homology over `ℤ`
in every degree. -/
def HomIso {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) : Prop :=
  dim K = dim L ∧ ∀ i : ℤ, Nonempty (homology K i ≃ₗ[ℤ] homology L i)

end LV

/-! ## The map induced by the inclusion of a subcomplex -/

section Incl

variable {V : Type*} [LinearOrder V]

/-- Extension of chains by zero: an `n`-chain of `A` as an `n`-chain of `B` (a face of `B` that is not
an `n`-face of `A` gets coefficient `0`). -/
def extZero (A B : Finset (Finset V)) (n : ℤ) : Chains A n →ₗ[ℤ] Chains B n where
  toFun c t := if h : (t : Finset V) ∈ faces A n then c ⟨t, h⟩ else 0
  map_add' a b := by
    funext t
    by_cases h : (t : Finset V) ∈ faces A n <;> simp [h]
  map_smul' r a := by
    funext t
    by_cases h : (t : Finset V) ∈ faces A n <;> simp [h]

/-- Extension by zero commutes with the boundary when `A` is closed under subsets and `A ⊆ B`
(needed to define `inclHom`). -/
theorem bd_extZero {A B : Finset (Finset V)} (hA : ∀ s ∈ A, ∀ t, t ⊆ s → t ∈ A) (hAB : A ⊆ B)
    (m n : ℤ) (c : Chains A m) :
    bd B m n (extZero A B m c) = extZero A B n (bd A m n c) := by
  have hfm : faces A m ⊆ faces B m := fun s hs => by
    simp only [faces, Finset.mem_filter] at hs ⊢
    exact ⟨hAB hs.1, hs.2⟩
  funext t
  let g : Finset V → ℤ := fun s =>
    (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) *
      (if h : s ∈ faces A m then c ⟨s, h⟩ else 0)
  have hL : bd B m n (extZero A B m c) t = ∑ s ∈ faces B m, g s := by
    simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix, extZero,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_coe_sort (faces B m) g
  rw [hL]
  by_cases ht : (t : Finset V) ∈ faces A n
  · have hR : extZero A B n (bd A m n c) t = ∑ s ∈ faces A m, g s := by
      simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left ht, bd, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, bdMatrix]
      rw [← Finset.sum_coe_sort (faces A m) g]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [g, dite_eq_left s.2]
    rw [hR]
    symm
    apply Finset.sum_subset hfm
    intro s _ hs
    simp only [g, dite_eq_right hs, mul_zero]
  · have hR : extZero A B n (bd A m n c) t = 0 := by
      simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right ht]
    rw [hR]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s ∈ faces A m
    · have h0 : (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]
        intro hv
        apply ht
        have ht2 := t.2
        simp only [faces, Finset.mem_filter] at hs ht2 ⊢
        exact ⟨hA s hs.1 _ (hv ▸ Finset.erase_subset v s), ht2.2⟩
      simp only [g, h0, zero_mul]
    · simp only [g, dite_eq_right hs, mul_zero]

/-- The map `H~_n(A; ℤ) → H~_n(B; ℤ)` induced by the inclusion of the subcomplex `A ⊆ B`: the class of
a cycle `z` of `A` goes to the class of `z` extended by zero. (The zero map unless `A` is a complex
contained in `B`.) -/
noncomputable def inclHom (A B : Finset (Finset V)) (n : ℤ) : homology A n →ₗ[ℤ] homology B n :=
  open Classical in
  if h : IsComplex A ∧ A ⊆ B then
    Submodule.mapQ _ _
      (LinearMap.codRestrict (LinearMap.ker (bd B n (n - 1)))
        ((extZero A B n).comp (LinearMap.ker (bd A n (n - 1))).subtype)
        (fun z => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, bd_extZero h.1.2 h.2,
            Submodule.subtype_apply, LinearMap.mem_ker.1 z.2, map_zero]))
      (fun z hz => by
        rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range] at hz
        obtain ⟨y, hy⟩ := hz
        refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (LinearMap.mem_range.2
          ⟨extZero A B (n + 1) y, ?_⟩))
        rw [bd_extZero h.1.2 h.2, hy]
        rfl)
  else 0

/-- `σ_n`: the sum over the caps `c ∈ C` of the maps `H~_n(lk_Δ {c}) → H~_n(Δ[V \ C])` induced by the
inclusions, on the product of the `H~_n(lk_Δ {c})`. -/
noncomputable def capSum [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ) :
    ((c : C) → homology (link Δ {(c : V)}) n) →ₗ[ℤ] homology (induced Δ Cᶜ) n :=
  ∑ c : C, (inclHom (link Δ {(c : V)}) (induced Δ Cᶜ) n).comp (LinearMap.proj c)

end Incl

/-! ## Vertex sets and simplicial isomorphisms -/

section Iso

variable {V : Type*} [LinearOrder V]

/-- The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`. (The vertex
type may contain elements that are not vertices.) -/
def verts (X : Finset (Finset V)) : Finset V :=
  (X.biUnion id).filter (fun v => ({v} : Finset V) ∈ X)

/-- `e` is a simplicial isomorphism from `X` (on `V`) to `Y` (on `W`): -/
def IsSimpIsoMap {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y) : Prop :=
  (∀ s ∈ X, s ⊆ verts X) ∧ (∀ t ∈ Y, t ⊆ verts Y) ∧
    ∀ s : Finset (verts X), s.map (Function.Embedding.subtype (· ∈ verts X)) ∈ X ↔
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) ∈ Y

/-- `X ≅ Y`: there is a simplicial isomorphism from `X` to `Y` (the vertex types may differ). -/
def SimpIso {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) : Prop :=
  ∃ e : verts X ≃ verts Y, IsSimpIsoMap X Y e

end Iso

section Comp

variable {V : Type*} [LinearOrder V]

/-- The vertex set of the connected component of `c` in `Δ`: the vertices `v` of `Δ` joined to `c` by a
path of edges of `Δ` (a finite chain `c = v₀, v₁, …, v_k = v` with `{v_{j-1}, v_j} ∈ Δ`). Empty if `c` is
not a vertex of `Δ`. -/
noncomputable def compVerts (Δ : Finset (Finset V)) (c : V) : Finset V :=
  open Classical in
  (Δ.biUnion id).filter (fun v => Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) c v)

/-- The connected component of `c` in `Δ`: the faces of `Δ` all of whose vertices lie in
`compVerts Δ c` (the induced subcomplex on the component's vertices; `{∅}` if `c` is no vertex). -/
noncomputable def component (Δ : Finset (Finset V)) (c : V) : Finset (Finset V) :=
  induced Δ (compVerts Δ c)

end Comp

section Basic12

variable {V : Type*} [LinearOrder V]

/-- `Δ` has a vertex: some `v` with `{v} ∈ Δ`. -/
def HasVertex (Δ : Finset (Finset V)) : Prop :=
  ∃ v : V, ({v} : Finset V) ∈ Δ

/-- `M` is an independent set of `Δ`: -/
def IsIndependent (Δ : Finset (Finset V)) (M : Finset V) : Prop :=
  ∀ u ∈ M, ∀ u' ∈ M, u ≠ u' → ({u, u'} : Finset V) ∉ Δ

/-- `v` is an isolated vertex of `Δ`: `{v}` is a face and `v` lies on no edge of `Δ`. -/
def IsIsolated (Δ : Finset (Finset V)) (v : V) : Prop :=
  ({v} : Finset V) ∈ Δ ∧ ∀ w : V, w ≠ v → ({v, w} : Finset V) ∉ Δ

/-- `Δ` is connected: -/
def IsConnected (Δ : Finset (Finset V)) : Prop :=
  ∀ c : V, ({c} : Finset V) ∈ Δ → component Δ c = Δ

/-- (The empty face is excluded: its link is `X` itself.) -/
def LinksCM (X : Finset (Finset V)) : Prop :=
  ∀ s ∈ X, s.Nonempty → IsCM (link X s)

end Basic12

section Block

variable {VA VB : Type*} [LinearOrder VA] [LinearOrder VB]

/--
`X = {a ⊔ b : a ∈ A, b ∈ B, a ∩ MA = ∅ or b ∩ MB = ∅}` on `VA ⊕ₗ VB`. -/
def blockComplex (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) : Finset (Finset (VA ⊕ₗ VB)) :=
  ((A ×ˢ B).filter (fun p => p.1 ∩ MA = ∅ ∨ p.2 ∩ MB = ∅)).image (fun p => joinFace p.1 p.2)

/-- `{a ⊔ b : a ∈ A, b ∈ B, no G-edge between a and b}`, the
bad graph `G` given by its set of cross pairs `(y, z)`. -/
def noEdgeComplex (A : Finset (Finset VA)) (B : Finset (Finset VB)) (G : Finset (VA × VB)) :
    Finset (Finset (VA ⊕ₗ VB)) :=
  ((A ×ˢ B).filter (fun p => ∀ y ∈ p.1, ∀ z ∈ p.2, (y, z) ∉ G)).image (fun p => joinFace p.1 p.2)

variable [Fintype VA] [Fintype VB]

/-- `dim X = p' + q' + 2`, `AD` and `BD` have a vertex each, every facet of
`A` meets `MA` and every facet of `B` meets `MB`. -/
def Covered (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) :
    Prop :=
  dim (blockComplex A B MA MB) = dim (induced A MAᶜ) + dim (induced B MBᶜ) + 2 ∧
    HasVertex (induced A MAᶜ) ∧ HasVertex (induced B MBᶜ) ∧
    (∀ a ∈ facets A, (a ∩ MA).Nonempty) ∧ (∀ b ∈ facets B, (b ∩ MB).Nonempty)

/-- if exactly one of `AD`, `BD` has no vertex, no vertex of the other side's bad
set is an isolated vertex of its complex (`BD` without a vertex: no `y ∈ MA` isolated in `A`; `AD`
without a vertex: no `z ∈ MB` isolated in `B`). -/
def Conn0 (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA) (MB : Finset VB) :
    Prop :=
  (HasVertex (induced A MAᶜ) → ¬ HasVertex (induced B MBᶜ) → ∀ y ∈ MA, ¬ IsIsolated A y) ∧
    (¬ HasVertex (induced A MAᶜ) → HasVertex (induced B MBᶜ) → ∀ z ∈ MB, ¬ IsIsolated B z)

end Block

end F12
