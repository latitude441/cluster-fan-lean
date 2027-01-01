/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base063.Basic
public import Library.Base013.Main
public import Library.Base013.Glue
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base039.Main
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base059.Main
public import Library.Base059.BaseApi
public import Library.Base059.Orb
public import Library.Base056.Main
public import Library.Base056.Base
public import Library.Base056.Rot
public import Library.Base056.Half
public import Library.Base056.MKind
public import Library.Base056.Conj
public import Library.Base056.Ocj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F63

namespace MemberMirror

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- simple roots are injective. -/
theorem isOpp_apply (Q : CoxFactor) (op : Equiv.Perm Q.B) (hop : F56.IsOpp Q op) (i : Q.B) :
    op i = F16.opp Q.cs Set.univ i := by
  have h := F59.BaseApi.longest_simpleRoot Q.cs Set.univ (Set.mem_univ i)
  rw [hop i] at h
  exact F59.BaseApi.bh_simpleRoot_injective (neg_injective h)

theorem isOpp_mul_self (Q : CoxFactor) (op : Equiv.Perm Q.B) (hop : F56.IsOpp Q op) : op * op = 1 := by
  ext i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rw [F56.Base.isOpp_invol Q op hop i]

theorem isOpp_comm (Q : CoxFactor) (op θ : Equiv.Perm Q.B) (hop : F56.IsOpp Q op) (hθ : IsColDiag Q θ) :
    θ * op = op * θ := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  rw [isOpp_apply Q op hop, isOpp_apply Q op hop,
    F59.BaseApi.opp_diag Q.cs θ hθ.1 Set.univ (by simp) (Set.mem_univ i)]

theorem even_of_isOpp (Q : CoxFactor) (op : Equiv.Perm Q.B) (hop : F56.IsOpp Q op) (hopc : IsColDiag Q op) :
    Q.chi.order % 2 = 0 := by
  refine (F59.orb_c Q).1 (fun i => ?_)
  rw [← isOpp_apply Q op hop]
  exact hopc.2 i

theorem exists_isOpp (Q : CoxFactor) (heven : Q.chi.order % 2 = 0) :
    ∃ op : Equiv.Perm Q.B, F56.IsOpp Q op ∧ IsColDiag Q op := by
  have hinv : Function.Involutive (F16.opp Q.cs Set.univ) :=
    fun i => F59.BaseApi.opp_opp Q.cs Set.univ (Set.mem_univ i)
  refine ⟨Function.Involutive.toPerm _ hinv, fun i => ?_, ⟨fun i j => ?_, fun i => ?_⟩⟩
  · exact F59.BaseApi.longest_simpleRoot Q.cs Set.univ (Set.mem_univ i)
  · exact (F13.Glue.opp_univ_involutive Q.cs).2 i j
  · exact (F59.orb_c Q).2 heven i

/--  Route: -/
theorem mirror_member (Q : CoxFactor) (op : Equiv.Perm Q.B) (hop : F56.IsOpp Q op) (hopc : IsColDiag Q op)
    (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) :
    ∀ v ∈ verts (cpf Q.cs Q.chi),
      (F16.Rx Q.chi)^[F56.mIdx Q F] (pieceT Q (some F) u δ v) =
        pieceT Q (some (F56.Fpp Q F)) (u * F16.longest Q.cs Set.univ) (op * δ)
          ((F16.Rx Q.chi)^[F56.mIdx Q F] v) := by
  intro v hv
  have heven := even_of_isOpp Q op hop hopc
  have hTA := F56.Half.twist_absorb_of_half Q op hop heven (F56.Half.lemma_half Q op hop heven)
  have hδ' : IsColDiag Q (op * δ) :=
    ⟨fun i i' => by simp only [Equiv.Perm.mul_apply]; rw [hopc.1, hδ.1],
      fun i => by simp only [Equiv.Perm.mul_apply]; rw [hopc.2, hδ.2]⟩
  have h1 := hTA F u (op * δ) hδ' v hv
  rw [← mul_assoc, isOpp_mul_self Q op hop, one_mul] at h1
  rw [h1]
  exact F56.Conj.conj_TD Q F (u * F16.longest Q.cs Set.univ) hδ' v hv

theorem mirror_eig (Q : CoxFactor) (op : Equiv.Perm Q.B) (hop : F56.IsOpp Q op) (u : Q.G) (δ : Equiv.Perm Q.B)
    (v w : CPFVtx Q.B) (hw : w.pt = v.pt ∨ w.pt = -v.pt) (ε : ℝ) :
    eigH Q (u * F16.longest Q.cs Set.univ) (op * δ) w ε ↔ eigH Q u δ v (-ε) := by
  have key : eigH Q (u * F16.longest Q.cs Set.univ) (op * δ) w ε ↔ eigH Q u δ w (-ε) := by
    show F16.CoxeterSystem.geometricRepresentation Q.cs (u * F16.longest Q.cs Set.univ)
        (Finsupp.mapDomain (op * δ) w.pt) = ε • w.pt ↔
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ w.pt) = (-ε) • w.pt
    rw [F16.Glue.geometricRepresentation_mul_apply, F56.Base.sig_w0_eq Q op hop, map_neg,
      ← F56.Base.mapDomain_mul, ← mul_assoc, isOpp_mul_self Q op hop, one_mul, neg_smul, neg_eq_iff_eq_neg]
  rw [key]
  rcases hw with h | h
  · exact F56.Rot.eigH_smul Q u δ v w 1 one_ne_zero (by rw [h, one_smul]) (-ε)
  · exact F56.Rot.eigH_smul Q u δ v w (-1) (by norm_num) (by rw [h, neg_one_smul]) (-ε)

end MemberMirror

end F63
