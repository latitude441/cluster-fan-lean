/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7p52d
public import Library.Steps.P7p57c
public import Library.Steps.P7c56mod2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7LIBF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The facts on the parking complex `CPF`, its vertex maps `R` (`Rx`), `S` (`Sx`), `F ∈ {S, SR}` (`Fx`) and the action of `W` (`act`). -/
def PARK : Prop :=
  ∀ Q : CoxFactor,
    -- `CPF` is a simplicial complex; each vertex of a face is a vertex; a face has at most one vertex over a label
    (IsComplex (cpf Q.cs Q.chi) ∧ (∀ s ∈ cpf Q.cs Q.chi, s ⊆ verts (cpf Q.cs Q.chi)) ∧
      ∀ s ∈ cpf Q.cs Q.chi, ∀ v ∈ s, ∀ v' ∈ s, v.root = v'.root → v = v') ∧
    -- `W` acts by simplicial automorphisms
    ((∀ v : CPFVtx Q.B, act Q.cs 1 v = v) ∧ (∀ (u u' : Q.G) (v : CPFVtx Q.B), act Q.cs (u * u') v = act Q.cs u (act Q.cs u' v)) ∧
      ∀ u : Q.G, IsSimpAut (cpf Q.cs Q.chi) (act Q.cs u)) ∧
    -- `F` is an involutive simplicial automorphism that commutes with `W`
    (∀ F : Refl, IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) ∧ (∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (Fx Q.chi F v) = v) ∧
      ∀ (u : Q.G), ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (act Q.cs u v) = act Q.cs u (Fx Q.chi F v)) ∧
    -- `R` and its powers are simplicial automorphisms; `R` commutes with `W`; `R^(h+2) = 1` and `R S R = S` on the vertices
    ((∀ k : ℕ, IsSimpAut (cpf Q.cs Q.chi) ((Rx Q.chi)^[k])) ∧ (∀ (u : Q.G), ∀ v ∈ verts (cpf Q.cs Q.chi), Rx Q.chi (act Q.cs u v) = act Q.cs u (Rx Q.chi v)) ∧
      (∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[Q.chi.order + 2] v = v) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), Rx Q.chi (Sx Q.chi (Rx Q.chi v)) = Sx Q.chi v)

/-- The general facts: simplicial automorphisms compose; an order embedding of the vertices keeps the boundary coefficients; a bijection of the vertices carries oriented chains to oriented chains, with the sign of the reordering, and commutes
with the boundary; the faces of an orbit complex are, through the union of atoms, the faces mapped onto themselves. -/
def GEN : Prop :=
  (∀ (V : Type) [LinearOrder V] (X : Finset (Finset V)) (T T' : V → V), IsSimpAut X T → IsSimpAut X T' → IsSimpAut X (T ∘ T')) ∧
  (∀ (V V' : Type) [LinearOrder V] [LinearOrder V'] (f : V' ↪o V) (S T : Finset V'),
    (∑ v ∈ S.map f.toEmbedding, if (S.map f.toEmbedding).erase v = T.map f.toEmbedding then sign (S.map f.toEmbedding) v else 0) =
      ∑ v ∈ S, if S.erase v = T then sign S v else 0) ∧
  (∀ (V V' : Type) [LinearOrder V] [LinearOrder V'] (e : V ≃ V') (Δ : Finset (Finset V)),
    (∀ (n : ℤ) (c : Chains Δ n) (s : faces Δ n), F4.RelChain.chainEquiv e Δ n c (F4.RelChain.faceEquiv e Δ n s) = F4.RelChain.relSign e (s : Finset V) * c s) ∧
    (∀ (n : ℤ) (s : faces Δ n), ((F4.RelChain.faceEquiv e Δ n s : faces (F4.relabel e Δ) n) : Finset V') = (s : Finset V).map e.toEmbedding) ∧
    ∀ (m n : ℤ) (c : Chains Δ m), bd (F4.relabel e Δ) m n (F4.RelChain.chainEquiv e Δ m c) = F4.RelChain.chainEquiv e Δ n (bd Δ m n c)) ∧
  (∀ (V : Type) [LinearOrder V] (X : Finset (Finset V)) (T : V → V), IsComplex X →
    IsComplex (orbitC X T) ∧ (∀ a ∈ atoms X T, ∀ b ∈ atoms X T, ∀ v ∈ a, v ∈ b → a = b) ∧
    (orbitC X T).image (fun A => A.biUnion AtomOf.val) = X.filter (fun s => s.image T = s) ∧
    Set.InjOn (fun A : Finset (AtomOf V) => A.biUnion AtomOf.val) (orbitC X T : Set (Finset (AtomOf V))))

def UNIT_P7LIBF : Prop := PARK ∧ GEN

end P7LIBF

namespace P7LIBF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem unitProof_P7LIBF : UNIT_P7LIBF := by
  refine ⟨fun Q => ⟨⟨F16.cpf_isComplex _ _, F56.Base.cpf_face_verts Q, F16.cpf_root_injOn _ _⟩,
    ⟨F52.Shared.act_one _, F52.Shared.act_mul _, F52.Shared.act_isSimpAut Q⟩,
    fun F => ⟨F52.Shared.fx_isSimpAut Q F, fun v hv => F52.Shared.fx_fx Q F hv, fun u v hv => F52.Shared.fx_act Q F u hv⟩,
    ⟨F56.Rot.iterate_rx_isSimpAut Q, fun u v hv => F52.Shared.rx_act Q u hv, fun v hv => F52.Shared.rx_period Q hv, fun v hv => F52.Shared.rx_sx_rx Q hv⟩⟩,
    fun V _ X T T' h h' => F52.Shared.isSimpAut_comp X h h', fun V V' _ _ f S T => F10.Stellar.bdSum_map f S T, fun V V' _ _ e Δ => ⟨fun n c s => F4.RelChain.chainEquiv_apply_fe e Δ n c s,
      fun n s => F4.RelChain.faceEquiv_coe e Δ n s, fun m n c => F4.RelChain.bd_chainEquiv e Δ m n c⟩,
    fun V _ X T h => ⟨F16.OrbitApi.orbitC_isComplex X T h, fun a ha b hb v hva hvb => F16.OrbitApi.atom_eq_of_mem h ha hb hva hvb, F16.OrbitApi.orbitC_faces X T h⟩⟩

end P7LIBF
