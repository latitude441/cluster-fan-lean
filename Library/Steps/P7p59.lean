/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7smod
public import Library.Steps.P7twom
public import Library.Steps.P7chis
public import Library.Steps.Rotho
public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P59

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The boundary map over `ℂ`: -/
noncomputable def bdC {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ((faces Δ m) → ℂ) →ₗ[ℂ] ((faces Δ n) → ℂ) :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → ℂ)).mulVecLin

/-- The chain map over `ℂ` of a vertex map `φ`: -/
noncomputable def pushMapC {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) :
    ((faces Δ k) → ℂ) →ₗ[ℂ] ((faces Δ k) → ℂ) :=
  ((P4THIV.pushMatrix Δ k φ).map (Int.cast : ℤ → ℂ)).mulVecLin

/-- `U = H^{R = (-1)^(n+1)}`: the top cycles `z` over `ℂ` with `R z = (-1)^(n+1) z`, `n` the rank. -/
noncomputable def Uall (Q : CoxFactor) : Submodule ℂ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  LinearMap.ker (bdC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ⊓
    LinearMap.ker (pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) -
      ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • LinearMap.id)

/-- `U^+ = U ∩ ker (S - 1)`. -/
noncomputable def Uplus (Q : CoxFactor) : Submodule ℂ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  Uall Q ⊓ LinearMap.ker (pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) - LinearMap.id)

/-- `U^- = U ∩ ker (S + 1)`. -/
noncomputable def Uminus (Q : CoxFactor) : Submodule ℂ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  Uall Q ⊓ LinearMap.ker (pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) + LinearMap.id)

/-- The chain map of the vertex action of `w ∈ W`. -/
noncomputable def wAct (Q : CoxFactor) (w : Q.G) :
    ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) →ₗ[ℂ] ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (act Q.cs w)

/-- `w S`: `S` first, then `w`. -/
noncomputable def wS (Q : CoxFactor) (w : Q.G) :
    ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) →ₗ[ℂ] ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  wAct Q w * pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi)

/-- The printed Proposition 5.7 (One vanishing trace), as a named premise: -/
def VANISH : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ w : Q.G, ∀ hU : ∀ x ∈ Uall Q, wS Q w x ∈ Uall Q,
    (SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w ↔ LinearMap.trace ℂ (Uall Q) ((wS Q w).restrict hU) = 0)

def UNIT_P7P59 : Prop :=
  (∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    ((∀ w : Q.G, ∀ x ∈ Uplus Q, wAct Q w x ∈ Uplus Q) ∧ (∀ w : Q.G, ∀ x ∈ Uminus Q, wAct Q w x ∈ Uminus Q)) ∧
    (Uplus Q ⊔ Uminus Q = Uall Q ∧ Uplus Q ⊓ Uminus Q = ⊥)) ∧
  (∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ w : Q.G,
    ∀ (hU : ∀ x ∈ Uall Q, wS Q w x ∈ Uall Q) (hp : ∀ x ∈ Uplus Q, wAct Q w x ∈ Uplus Q) (hm : ∀ x ∈ Uminus Q, wAct Q w x ∈ Uminus Q),
      LinearMap.trace ℂ (Uall Q) ((wS Q w).restrict hU) =
        LinearMap.trace ℂ (Uplus Q) ((wAct Q w).restrict hp) - LinearMap.trace ℂ (Uminus Q) ((wAct Q w).restrict hm)) ∧
  (VANISH →
    ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
      ((∀ w : Q.G, SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w) ↔
        ∃ e : Uplus Q ≃ₗ[ℂ] Uminus Q, ∀ (w : Q.G) (x : Uplus Q) (hx : wAct Q w x ∈ Uplus Q),
          wAct Q w (e x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = (e ⟨wAct Q w x, hx⟩ : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ)))

end P7P59

namespace HXP7P59Aux

open Finset F1 F16 F18 F52.Shared P7P59

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

-- Reuse the integral identities from the installed chain proofs before casting to ℂ.
open private signed_push_product orientation_agrees from Library.Steps.P7smod
open private boundary_pushC_of_isSimpAut from Library.Steps.Rotho

private theorem push_comp {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f g : V → V}
    (hf : IsSimpAut Δ f) (hg : IsSimpAut Δ g) (k : ℤ) :
    pushMapC Δ k (f ∘ g) = pushMapC Δ k f * pushMapC Δ k g := by
  change ((P4THIV.pushMatrix Δ k (f ∘ g)).map (Int.castRingHom ℂ)).mulVecLin =
    ((P4THIV.pushMatrix Δ k f).map (Int.castRingHom ℂ)).mulVecLin.comp
      ((P4THIV.pushMatrix Δ k g).map (Int.castRingHom ℂ)).mulVecLin
  rw [signed_push_product hfaces hf hg, Matrix.map_mul, Matrix.mulVecLin_mul]

private theorem push_congr {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) (k : ℤ) {f g : V → V}
    (h : ∀ v ∈ verts Δ, f v = g v) :
    pushMapC Δ k f = pushMapC Δ k g := by
  have hm : P4THIV.pushMatrix Δ k f = P4THIV.pushMatrix Δ k g := by
    ext t s : 1
    have hs : ∀ v ∈ s.val, f v = g v :=
      fun v hv => h v (hfaces s.val (Finset.mem_filter.mp s.property).1 hv)
    simp only [P4THIV.pushMatrix, Finset.image_congr hs, orientation_agrees hs]
  simp only [pushMapC, hm]

private theorem push_id {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) :
    pushMapC Δ k id = 1 := by
  classical
  have hm : P4THIV.pushMatrix Δ k id = 1 := by
    ext t s : 1
    have hnone (a b : V) : ¬ (a < b ∧ b < a) := fun h => lt_asymm h.1 h.2
    have hsign : P4THIV.isgn (id : V → V) s.val = 1 := by
      simp [P4THIV.isgn, hnone]
    have heq : (s.val = t.val) ↔ t = s :=
      ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
    simp [P4THIV.pushMatrix, Matrix.one_apply, hsign, heq]
  change ((P4THIV.pushMatrix Δ k id).map (Int.castRingHom ℂ)).mulVecLin = LinearMap.id
  rw [hm, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one]

private theorem bd_push {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f : V → V} (hf : IsSimpAut Δ f) (m n : ℤ)
    (z : faces Δ m → ℂ) :
    bdC Δ m n (pushMapC Δ m f z) = pushMapC Δ n f (bdC Δ m n z) := by
  let D := bdMatrix Δ m n
  let A := P4THIV.pushMatrix Δ m f
  let B := P4THIV.pushMatrix Δ n f
  have hb : D * A = B * D := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have h := boundary_pushC_of_isSimpAut Δ f hf hfaces m n v
    change D.mulVec (A.mulVec v) = B.mulVec (D.mulVec v) at h
    simpa only [Matrix.mulVec_mulVec] using h
  change (D.map (Int.castRingHom ℂ)).mulVec ((A.map (Int.castRingHom ℂ)).mulVec z) =
    (B.map (Int.castRingHom ℂ)).mulVec ((D.map (Int.castRingHom ℂ)).mulVec z)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hb]

private noncomputable abbrev parking (Q : CoxFactor) := cpf Q.cs Q.chi
private abbrev TopChains (Q : CoxFactor) := faces (parking Q) (dim (parking Q)) → ℂ
private noncomputable abbrev rotation (Q : CoxFactor) : Module.End ℂ (TopChains Q) :=
  pushMapC (parking Q) (dim (parking Q)) (Rx Q.chi)
private noncomputable abbrev reflectionOnChains (Q : CoxFactor) : Module.End ℂ (TopChains Q) :=
  pushMapC (parking Q) (dim (parking Q)) (Sx Q.chi)
private noncomputable abbrev rotationEigenvalue (Q : CoxFactor) : ℂ :=
  (-1) ^ (Fintype.card Q.B + 1)

private theorem reflection_sq (Q : CoxFactor) : reflectionOnChains Q * reflectionOnChains Q = 1 := by
  let k := dim (parking Q)
  let A := P4THIV.pushMatrix (parking Q) k (Sx Q.chi)
  have hT : Tmap Q.chi Refl.S 1 = Sx Q.chi := by
    funext x
    exact congrArg (Sx Q.chi) (act_one Q.cs x)
  have hsq : A * A = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    have h := HXP4THIVAux.pushC_sq Q Refl.S (w := (1 : Q.G)) (by simp) k z
    rw [hT] at h
    change A.mulVec (A.mulVec z) = z at h
    simpa only [Matrix.mulVec_mulVec, Matrix.one_mulVec] using h
  change (A.map (Int.castRingHom ℂ)).mulVecLin.comp (A.map (Int.castRingHom ℂ)).mulVecLin =
    LinearMap.id
  rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, hsq,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one]

private theorem rotate_reflect_rotate (Q : CoxFactor) (z : TopChains Q) :
    rotation Q (reflectionOnChains Q (rotation Q z)) = reflectionOnChains Q z := by
  have hf := F56.Base.cpf_face_verts Q
  have hr := rx_isSimpAut Q
  have hs : IsSimpAut (parking Q) (Sx Q.chi) := fx_isSimpAut Q Refl.S
  have h : rotation Q * (reflectionOnChains Q * rotation Q) = reflectionOnChains Q := by
    change pushMapC (parking Q) (dim (parking Q)) (Rx Q.chi) *
      (pushMapC (parking Q) (dim (parking Q)) (Sx Q.chi) *
        pushMapC (parking Q) (dim (parking Q)) (Rx Q.chi)) =
      pushMapC (parking Q) (dim (parking Q)) (Sx Q.chi)
    rw [← push_comp hf hs hr, ← push_comp hf hr (isSimpAut_comp _ hs hr)]
    exact push_congr hf _ (fun _ hv => rx_sx_rx Q hv)
  exact DFunLike.congr_fun h z

private theorem push_commutes_act (Q : CoxFactor) (w : Q.G) {f : CPFVtx Q.B → CPFVtx Q.B}
    (hf : IsSimpAut (parking Q) f)
    (h : ∀ v ∈ verts (parking Q), f (act Q.cs w v) = act Q.cs w (f v)) :
    pushMapC (parking Q) (dim (parking Q)) f * wAct Q w =
      wAct Q w * pushMapC (parking Q) (dim (parking Q)) f := by
  have hfaces := F56.Base.cpf_face_verts Q
  have hw := act_isSimpAut Q w
  unfold wAct
  rw [← push_comp hfaces hf hw, ← push_comp hfaces hw hf]
  exact push_congr hfaces _ h

private theorem wAct_one (Q : CoxFactor) : wAct Q 1 = 1 := by
  unfold wAct
  rw [push_congr (F56.Base.cpf_face_verts Q) _ (g := id) (fun v _ => act_one Q.cs v), push_id]

private theorem wAct_mul (Q : CoxFactor) (u v : Q.G) :
    wAct Q (u * v) = wAct Q u * wAct Q v := by
  have hf := F56.Base.cpf_face_verts Q
  unfold wAct
  rw [← push_comp hf (act_isSimpAut Q u) (act_isSimpAut Q v)]
  exact push_congr hf _ (fun x _ => act_mul Q.cs u v x)

private theorem mem_Uall_iff (Q : CoxFactor) (z : TopChains Q) :
    z ∈ Uall Q ↔ bdC (parking Q) (dim (parking Q)) (dim (parking Q) - 1) z = 0 ∧
      rotation Q z = rotationEigenvalue Q • z := by
  simp only [Uall, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

private theorem mem_Uplus_iff (Q : CoxFactor) (z : TopChains Q) :
    z ∈ Uplus Q ↔ z ∈ Uall Q ∧ reflectionOnChains Q z = z := by
  simp only [Uplus, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

private theorem mem_Uminus_iff (Q : CoxFactor) (z : TopChains Q) :
    z ∈ Uminus Q ↔ z ∈ Uall Q ∧ reflectionOnChains Q z = -z := by
  simp only [Uminus, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.id_apply, add_eq_zero_iff_eq_neg]

private theorem reflection_stable (Q : CoxFactor) :
    ∀ z ∈ Uall Q, reflectionOnChains Q z ∈ Uall Q := by
  intro z hz
  obtain ⟨hb, hz⟩ := (mem_Uall_iff Q z).mp hz
  refine (mem_Uall_iff Q _).mpr ⟨?_, ?_⟩
  · exact (bd_push (F56.Base.cpf_face_verts Q) (fx_isSimpAut Q Refl.S) _ _ z).trans
      (by rw [hb, map_zero])
  · have he : rotationEigenvalue Q * rotationEigenvalue Q = 1 := by
      change (-1 : ℂ) ^ (Fintype.card Q.B + 1) * (-1) ^ (Fintype.card Q.B + 1) = 1
      rw [← mul_pow]
      norm_num
    calc
      rotation Q (reflectionOnChains Q z) =
          rotationEigenvalue Q • (rotationEigenvalue Q • rotation Q (reflectionOnChains Q z)) := by
        rw [smul_smul, he, one_smul]
      _ = rotationEigenvalue Q • rotation Q (reflectionOnChains Q (rotation Q z)) := by
        rw [hz, map_smul, map_smul]
      _ = rotationEigenvalue Q • reflectionOnChains Q z := by rw [rotate_reflect_rotate]

private theorem all_stable (Q : CoxFactor) (w : Q.G) : ∀ z ∈ Uall Q, wAct Q w z ∈ Uall Q := by
  intro z hz
  obtain ⟨hb, hz⟩ := (mem_Uall_iff Q z).mp hz
  refine (mem_Uall_iff Q _).mpr ⟨?_, ?_⟩
  · exact (bd_push (F56.Base.cpf_face_verts Q) (act_isSimpAut Q w) _ _ z).trans
      (by rw [hb, map_zero])
  · have h : rotation Q (wAct Q w z) = wAct Q w (rotation Q z) :=
      DFunLike.congr_fun (push_commutes_act Q w (rx_isSimpAut Q) (fun _ hv => rx_act Q w hv)) z
    rw [h, hz, map_smul]

private theorem s_commutes (Q : CoxFactor) (w : Q.G) (z : TopChains Q) :
    reflectionOnChains Q (wAct Q w z) = wAct Q w (reflectionOnChains Q z) :=
  DFunLike.congr_fun (push_commutes_act Q w (fx_isSimpAut Q Refl.S) (fun _ hv => sx_act Q w hv)) z

private theorem plus_stable (Q : CoxFactor) (w : Q.G) : ∀ z ∈ Uplus Q, wAct Q w z ∈ Uplus Q := by
  intro z hz
  obtain ⟨hu, hs⟩ := (mem_Uplus_iff Q z).mp hz
  exact (mem_Uplus_iff Q _).mpr ⟨all_stable Q w z hu, by rw [s_commutes, hs]⟩

private theorem minus_stable (Q : CoxFactor) (w : Q.G) : ∀ z ∈ Uminus Q, wAct Q w z ∈ Uminus Q := by
  intro z hz
  obtain ⟨hu, hs⟩ := (mem_Uminus_iff Q z).mp hz
  exact (mem_Uminus_iff Q _).mpr ⟨all_stable Q w z hu, by rw [s_commutes, hs, map_neg]⟩

private noncomputable def actionOn (Q : CoxFactor) (P : Submodule ℂ (TopChains Q))
    (hP : ∀ w : Q.G, ∀ z ∈ P, wAct Q w z ∈ P) : Representation ℂ Q.G P where
  toFun w := (wAct Q w).restrict (hP w)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (wAct_one Q) (x : TopChains Q)
  map_mul' u v := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (wAct_mul Q u v) (x : TopChains Q)

private theorem conj_of_intertwining {A B : Type} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] (e : A ≃ₗ[ℂ] B) (f : Module.End ℂ A) (g : Module.End ℂ B)
    (h : ∀ x, e (f x) = g (e x)) : e.conj f = g := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact h x

set_option maxHeartbeats 800000 in
private theorem split_and_trace (Q : CoxFactor) :
    (Uplus Q ⊔ Uminus Q = Uall Q ∧ Uplus Q ⊓ Uminus Q = ⊥) ∧
    (∀ (w : Q.G) (hU : ∀ z ∈ Uall Q, wS Q w z ∈ Uall Q)
      (hp : ∀ z ∈ Uplus Q, wAct Q w z ∈ Uplus Q)
      (hm : ∀ z ∈ Uminus Q, wAct Q w z ∈ Uminus Q),
      LinearMap.trace ℂ (Uall Q) ((wS Q w).restrict hU) =
        LinearMap.trace ℂ (Uplus Q) ((wAct Q w).restrict hp) -
          LinearMap.trace ℂ (Uminus Q) ((wAct Q w).restrict hm)) := by
  let s : Module.End ℂ (Uall Q) := (reflectionOnChains Q).restrict (reflection_stable Q)
  let ρ := actionOn Q (Uall Q) (all_stable Q)
  have hsq : s * s = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (reflection_sq Q) (x : TopChains Q)
  have hcomm (w : Q.G) : s * ρ w = ρ w * s := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact s_commutes Q w x
  obtain ⟨hcompl, htrace, _⟩ := P7V.unitProof_P7TWOM Q.G (Uall Q) ρ s hsq hcomm
  let Kp := LinearMap.ker (s - 1)
  let Km := LinearMap.ker (s + 1)
  let i := (Uall Q).subtype
  have hP : Kp = (Uplus Q).comap i := by
    ext x
    change x ∈ LinearMap.ker (s - 1) ↔ (x : TopChains Q) ∈ Uplus Q
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      mem_Uplus_iff, x.property, true_and]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hM : Km = (Uminus Q).comap i := by
    ext x
    change x ∈ LinearMap.ker (s + 1) ↔ (x : TopChains Q) ∈ Uminus Q
    simp only [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg,
      mem_Uminus_iff, x.property, true_and]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hMapP : Kp.map i = Uplus Q := by
    rw [hP, Submodule.map_comap_subtype, inf_of_le_right (show Uplus Q ≤ Uall Q from inf_le_left)]
  have hMapM : Km.map i = Uminus Q := by
    rw [hM, Submodule.map_comap_subtype, inf_of_le_right (show Uminus Q ≤ Uall Q from inf_le_left)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc
      Uplus Q ⊔ Uminus Q = (Kp ⊔ Km).map i := by rw [Submodule.map_sup, hMapP, hMapM]
      _ = Uall Q := by rw [hcompl.sup_eq_top, Submodule.map_subtype_top]
  · calc
      Uplus Q ⊓ Uminus Q = (Kp ⊓ Km).map i := by
        rw [Submodule.map_inf i (Uall Q).subtype_injective, hMapP, hMapM]
      _ = ⊥ := by rw [hcompl.inf_eq_bot, Submodule.map_bot]
  · intro w hU hp hm
    have hp' : ∀ x ∈ Kp, ρ w x ∈ Kp := by
      intro x hx
      rw [hP] at hx ⊢
      change (x : TopChains Q) ∈ Uplus Q at hx
      change wAct Q w (x : TopChains Q) ∈ Uplus Q
      exact hp (x : TopChains Q) hx
    have hm' : ∀ x ∈ Km, ρ w x ∈ Km := by
      intro x hx
      rw [hM] at hx ⊢
      change (x : TopChains Q) ∈ Uminus Q at hx
      change wAct Q w (x : TopChains Q) ∈ Uminus Q
      exact hm (x : TopChains Q) hx
    let ep : Kp ≃ₗ[ℂ] Uplus Q :=
      (Submodule.equivMapOfInjective i (Uall Q).subtype_injective Kp).trans
        (LinearEquiv.ofEq _ _ hMapP)
    let em : Km ≃ₗ[ℂ] Uminus Q :=
      (Submodule.equivMapOfInjective i (Uall Q).subtype_injective Km).trans
        (LinearEquiv.ofEq _ _ hMapM)
    have hcp : ep.conj ((ρ w).restrict hp') = (wAct Q w).restrict hp := by
      refine conj_of_intertwining (A := ↥Kp) (B := ↥(Uplus Q)) ep _ _ ?_
      intro x
      exact Subtype.ext rfl
    have hcm : em.conj ((ρ w).restrict hm') = (wAct Q w).restrict hm := by
      refine conj_of_intertwining (A := ↥Km) (B := ↥(Uminus Q)) em _ _ ?_
      intro x
      exact Subtype.ext rfl
    have hrestrict : (wS Q w).restrict hU = ρ w * s := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext rfl
    have htp := LinearMap.trace_conj' (R := ℂ) (M := ↥Kp) (N := ↥(Uplus Q))
      ((ρ w).restrict hp') ep
    have htm := LinearMap.trace_conj' (R := ℂ) (M := ↥Km) (N := ↥(Uminus Q))
      ((ρ w).restrict hm') em
    rw [hrestrict, htrace w hp' hm', ← hcp, ← hcm, htp, htm]

private theorem count_iff_equiv (vanish : VANISH) (Q : CoxFactor) (hRank : 2 ≤ Fintype.card Q.B) :
    (∀ w : Q.G, SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w) ↔
      ∃ e : Uplus Q ≃ₗ[ℂ] Uminus Q, ∀ (w : Q.G) (x : Uplus Q) (hx : wAct Q w x ∈ Uplus Q),
        wAct Q w (e x : TopChains Q) = (e ⟨wAct Q w x, hx⟩ : TopChains Q) := by
  let ρp := actionOn Q (Uplus Q) (plus_stable Q)
  let ρm := actionOn Q (Uminus Q) (minus_stable Q)
  have hChar (w : Q.G) : SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w ↔
      LinearMap.trace ℂ (Uplus Q) (ρp w) = LinearMap.trace ℂ (Uminus Q) (ρm w) := by
    have hU : ∀ x ∈ Uall Q, wS Q w x ∈ Uall Q :=
      fun x hx => all_stable Q w _ (reflection_stable Q x hx)
    have h := vanish Q hRank w hU
    rw [(split_and_trace Q).2 w hU (plus_stable Q w) (minus_stable Q w), sub_eq_zero] at h
    exact h
  constructor
  · intro h
    obtain ⟨e, he⟩ := P7V.unitProof_P7CHIS Q.G (Uplus Q) (Uminus Q) ρp ρm
      (fun w => (hChar w).mp (h w))
    refine ⟨e, ?_⟩
    intro w x hx
    exact (congrArg Subtype.val (he w x)).symm
  · rintro ⟨e, he⟩ w
    apply (hChar w).mpr
    have hc : e.conj (ρp w) = ρm w := by
      refine conj_of_intertwining (A := ↥(Uplus Q)) (B := ↥(Uminus Q)) e _ _ ?_
      intro x
      apply Subtype.ext
      exact (he w x (plus_stable Q w x x.property)).symm
    rw [← hc, LinearMap.trace_conj']

end HXP7P59Aux

theorem P7P59.unitProof_P7P59 : P7P59.UNIT_P7P59 := by
  refine ⟨?_, ?_, HXP7P59Aux.count_iff_equiv⟩
  · intro Q _
    exact ⟨⟨HXP7P59Aux.plus_stable Q, HXP7P59Aux.minus_stable Q⟩,
      (HXP7P59Aux.split_and_trace Q).1⟩
  · intro Q _
    exact (HXP7P59Aux.split_and_trace Q).2
