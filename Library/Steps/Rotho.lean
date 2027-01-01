/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap52
public import Library.Steps.P4thiv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ROTHO

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The top cycles `H` of `CPF(Q)`: the kernel of the boundary on the top chains. -/
noncomputable def topCyc (Q : CoxFactor) : Submodule ℤ (Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) :=
  LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1))

/-- The rotation `R` on the top chains: the chain map of the vertex map `Rx`. -/
noncomputable def rotC (Q : CoxFactor) :
    Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) →ₗ[ℤ] Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) :=
  P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi)

/-- The lattice `H^{R = e}` of the top cycles `z` with `R z = e z`. -/
noncomputable def eigTop (Q : CoxFactor) (e : ℤ) : Submodule ℤ (Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) :=
  topCyc Q ⊓ LinearMap.ker (rotC Q - e • LinearMap.id)

/-- `R` preserves the top cycles, and the two lattices `H^{R=1}` and `H^{R=-1}` are disjoint. -/
def UNIT_ROTHO : Prop :=
  ∀ Q : CoxFactor, (∀ z ∈ topCyc Q, rotC Q z ∈ topCyc Q) ∧ Disjoint (eigTop Q 1) (eigTop Q (-1))

end ROTHO

namespace HXROTHOAux

open Finset F1 F16 F18 ROTHO

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem boundary_pushC_of_isSimpAut {V : Type} [LinearOrder V]
    (Δ : Finset (Finset V)) (f : V → V) (hf : IsSimpAut Δ f)
    (face_vertices : ∀ s ∈ Δ, s ⊆ verts Δ) (m n : ℤ) (z : Chains Δ m) :
    bd Δ m n (P4THIV.pushC Δ m f z) = P4THIV.pushC Δ n f (bd Δ m n z) := by
  classical
  let g : Equiv.Perm ↥(verts Δ) := Set.BijOn.equiv f hf.1
  let p : Equiv.Perm V := Equiv.Perm.ofSubtype g
  have onFace (s : Finset V) (hs : s ∈ Δ) : ∀ x ∈ s, f x = p x := by
    intro x hx
    exact (Equiv.Perm.ofSubtype_apply_of_mem g (face_vertices s hs hx)).symm
  have face_image (s : Finset V) (hs : s ∈ Δ) : s.image f = s.map p.toEmbedding := by
    rw [Finset.map_eq_image, Equiv.coe_toEmbedding]
    exact Finset.image_congr (onFace s hs)
  have face_sign (s : Finset V) (hs : s ∈ Δ) : P4THIV.isgn f s = F4.RelChain.relSign p s := by
    unfold P4THIV.isgn F4.RelChain.relSign
    congr 2
    apply Finset.filter_congr
    intro pair hpair
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
    rw [onFace s hs _ ha, onFace s hs _ hb]
  have relabel_eq : F4.relabel p Δ = Δ := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      rw [← face_image s hs]
      exact (hf.2 s (face_vertices s hs)).mp hs
    · simp [F4.relabel, Finset.card_image_of_injective _ (Finset.map_injective _)]
  -- Compare the matrix action with the library's signed relabelling on chains.
  have relabeled_boundary (Y : Finset (Finset V)) (hY : F4.relabel p Δ = Y) :
      bd Y m n (fun t => ∑ s : faces Δ m,
          (if s.1.image f = t.1 then P4THIV.isgn f s.1 else 0) * z s) =
        fun t => ∑ s : faces Δ n,
          (if s.1.image f = t.1 then P4THIV.isgn f s.1 else 0) * bd Δ m n z s := by
    subst Y
    have row (k : ℤ) (c : Chains Δ k) :
        (fun t : faces (F4.relabel p Δ) k => ∑ s : faces Δ k,
          (if s.1.image f = t.1 then P4THIV.isgn f s.1 else 0) * c s) =
        F4.RelChain.chainEquiv p Δ k c := by
      funext t
      obtain ⟨a, rfl⟩ := (F4.RelChain.faceEquiv p Δ k).surjective t
      rw [F4.RelChain.chainEquiv_apply_fe]
      have image_eq (s : faces Δ k) : s.1.image f = s.1.map p.toEmbedding :=
        face_image s.1 (Finset.mem_filter.mp s.2).1
      have sign_eq (s : faces Δ k) : P4THIV.isgn f s.1 = F4.RelChain.relSign p s.1 :=
        face_sign s.1 (Finset.mem_filter.mp s.2).1
      simp only [image_eq, sign_eq]
      simp [F4.RelChain.faceEquiv_coe, ite_mul]
    simpa only [row] using F4.RelChain.bd_chainEquiv p Δ m n z
  have coordinates (k : ℤ) (c : Chains Δ k) :
      P4THIV.pushC Δ k f c = fun t => ∑ s : faces Δ k,
        (if s.1.image f = t.1 then P4THIV.isgn f s.1 else 0) * c s := by
    funext t
    simp [P4THIV.pushC, P4THIV.pushMatrix, Matrix.mulVec, dotProduct]
  simpa only [coordinates] using relabeled_boundary Δ relabel_eq

theorem rot_mem_topCyc (Q : CoxFactor) : ∀ z ∈ topCyc Q, rotC Q z ∈ topCyc Q := by
  intro z hz
  unfold topCyc at hz ⊢
  rw [LinearMap.mem_ker] at hz ⊢
  rw [rotC, boundary_pushC_of_isSimpAut _ _ (F56.Rot.rx_isSimpAut Q)
    (F56.Base.cpf_face_verts Q), hz, map_zero]

theorem eigTop_disjoint (Q : CoxFactor) : Disjoint (eigTop Q 1) (eigTop Q (-1)) := by
  rw [Submodule.disjoint_def]
  intro z hp hm
  have eigenvalue (e : ℤ) (hz : z ∈ eigTop Q e) : rotC Q z = e • z := by
    unfold eigTop at hz
    have h := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2
    apply sub_eq_zero.mp
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using h
  have hpos : rotC Q z = z := by simpa only [one_smul] using eigenvalue 1 hp
  have hneg : rotC Q z = -z := by simpa only [neg_one_smul] using eigenvalue (-1) hm
  funext s
  have h : z s = -(z s) := congrFun (hpos.symm.trans hneg) s
  change z s = (0 : ℤ)
  omega

end HXROTHOAux

theorem ROTHO.unitProof_ROTHO : ROTHO.UNIT_ROTHO := by
  intro Q
  exact ⟨HXROTHOAux.rot_mem_topCyc Q, HXROTHOAux.eigTop_disjoint Q⟩
