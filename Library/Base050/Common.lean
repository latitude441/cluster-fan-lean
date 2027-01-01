/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace Common

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Exports

/-- `pact` on a Sigma pair: definitional. -/
theorem pact_mk {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (j : Fin pres.r)
    (v : CPFVtx (pres.Q j).B) :
    pact pres g (toLex ⟨j, v⟩) = toLex ⟨j, act (pres.Q j).cs (g j) v⟩ := by
  rfl

/-- `pact` keeps the factor index (definitional). -/
theorem fst_pact {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (x : PVtx pres) :
    (ofLex (pact pres g x)).1 = (ofLex x).1 := by
  rfl

theorem pact_one {B W : Type} [Group W] (pres : ParaPres B W) (x : PVtx pres) : pact pres 1 x = x := by
  obtain ⟨k, v⟩ := x
  show (toLex ⟨k, act (pres.Q k).cs 1 v⟩ : PVtx pres) = toLex ⟨k, v⟩
  rw [F18.OptApi.act_one_apply]

theorem pact_mul {B W : Type} [Group W] (pres : ParaPres B W) (g h : ∀ j, (pres.Q j).G) (x : PVtx pres) :
    pact pres g (pact pres h x) = pact pres (g * h) x := by
  obtain ⟨k, v⟩ := x
  show (toLex ⟨k, act (pres.Q k).cs (g k) (act (pres.Q k).cs (h k) v)⟩ : PVtx pres) =
    toLex ⟨k, act (pres.Q k).cs ((g * h) k) v⟩
  rw [F18.OptApi.act_act]
  rfl

/-- `g⁻¹.(g.x) = x`. -/
theorem pact_inv_pact {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (x : PVtx pres) :
    pact pres g⁻¹ (pact pres g x) = x := by
  rw [pact_mul, inv_mul_cancel, pact_one]

/-- `g.(g⁻¹.x) = x`. -/
theorem pact_pact_inv {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (x : PVtx pres) :
    pact pres g (pact pres g⁻¹ x) = x := by
  rw [pact_mul, mul_inv_cancel, pact_one]

/-- a tuple supported on the factor `j` acts
trivially on every vertex over another factor. -/
theorem pact_eq_self_of_ne {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ k, (pres.Q k).G) (j : Fin pres.r)
    (hg : ∀ k, k ≠ j → g k = 1) (x : PVtx pres) (hx : (ofLex x).1 ≠ j) : pact pres g x = x := by
  obtain ⟨k, v⟩ := x
  have hk : k ≠ j := hx
  show (toLex ⟨k, act (pres.Q k).cs (g k) v⟩ : PVtx pres) = toLex ⟨k, v⟩
  rw [hg k hk, F18.OptApi.act_one_apply]

/-- a tuple supported on the factor `j` is `Pi.mulSingle j (g j)`. -/
theorem eq_mulSingle_of_ne {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ k, (pres.Q k).G) (j : Fin pres.r)
    (hg : ∀ k, k ≠ j → g k = 1) : g = Pi.mulSingle j (g j) := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hk, hg k hk]

theorem mem_verts_cpfP {B W : Type} [Group W] (pres : ParaPres B W) (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) :
    (toLex ⟨j, v⟩ : PVtx pres) ∈ verts (cpfP pres) ↔ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) := by
  exact F18.mem_verts_joinF (fun i => cpf (pres.Q i).cs (pres.Q i).chi) (fun _ => F16.cpf_isComplex _ _) j v

theorem pact_mem_verts {B W : Type} [Group W] (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (x : PVtx pres)
    (hx : x ∈ verts (cpfP pres)) : pact pres g x ∈ verts (cpfP pres) := by
  obtain ⟨k, v⟩ := x
  have hv : v ∈ verts (cpf (pres.Q k).cs (pres.Q k).chi) := (mem_verts_cpfP pres k v).mp hx
  exact (mem_verts_cpfP pres k _).mpr (F18.OptApi.act_mem_verts (pres.Q k).cs (pres.Q k).chi (g k) v hv)

theorem pelt_mulSingle {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (q : (pres.Q j).G) : pelt pres (Pi.mulSingle j q) = pres.iota j q := by
  have hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y) :=
    fun j k hjk x x' => F18.OptApi.iota_commute cs χ σ pres hP hjk x x'
  rw [F18.OptApi.pelt_eq_noncommPiCoprod pres hcomm, MonoidHom.noncommPiCoprod_mulSingle]

theorem pelt_mul {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (g h : ∀ j, (pres.Q j).G) :
    pelt pres (g * h) = pelt pres g * pelt pres h := by
  have hcomm : Pairwise fun i j => ∀ x y, Commute (pres.iota i x) (pres.iota j y) :=
    fun j k hjk x x' => F18.OptApi.iota_commute cs χ σ pres hP hjk x x'
  simp only [F18.OptApi.pelt_eq_noncommPiCoprod pres hcomm, map_mul]

theorem mem_stabF_pelt {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (g : ∀ j, (pres.Q j).G) :
    pelt pres g ∈ stabF cs σ := by
  have h := (F18.OptApi.pelt_injective_range cs χ σ pres hP).2
  have hg : pelt pres g ∈ Set.range (pelt pres) := ⟨g, rfl⟩
  rw [h] at hg
  exact hg

theorem exists_pelt {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (u : W) (hu : u ∈ stabF cs σ) :
    ∃ g : ∀ j, (pres.Q j).G, pelt pres g = u := by
  have h := (F18.OptApi.pelt_injective_range cs χ σ pres hP).2
  rw [← SetLike.mem_coe, ← h] at hu
  exact hu

theorem neg_simple_mem_verts {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    (⟨-F16.simpleRoot i, F16.xv χ (-F16.simpleRoot i)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
  rw [F18.OptApi.mem_verts_iff_singleton, F16.singleton_mem_cpf]
  exact ⟨(F16.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩), 1, by rw [map_one, Module.End.one_apply]⟩

/-- no hypothesis on `X`. -/
theorem mem_verts_link {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (τ : Finset V) (v : V) :
    v ∈ verts (link X τ) ↔ v ∈ verts X ∧ v ∉ τ ∧ insert v τ ∈ X := by
  rw [F18.OptApi.mem_verts_iff_singleton, F18.OptApi.mem_verts_iff_singleton, F1.Sphere.mem_link,
    Finset.disjoint_singleton_left, ← Finset.insert_eq]

/-- the vertices of a link are vertices. -/
theorem verts_link_subset {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (τ : Finset V) :
    verts (link X τ) ⊆ verts X := by
  intro v hv
  exact ((mem_verts_link X τ v).mp hv).1

end Exports

end Common

end F50
