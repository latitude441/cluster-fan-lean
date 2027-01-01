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

namespace P7SMOD

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The boundary map over `ℚ`: -/
noncomputable def bdQ {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ((faces Δ m) → ℚ) →ₗ[ℚ] ((faces Δ n) → ℚ) :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → ℚ)).mulVecLin

/-- The chain map over `ℚ` of a vertex map `φ`: -/
noncomputable def pushQ {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) :
    ((faces Δ k) → ℚ) →ₗ[ℚ] ((faces Δ k) → ℚ) :=
  ((P4THIV.pushMatrix Δ k φ).map (Int.cast : ℤ → ℚ)).mulVecLin

/-- The top cycles `H` of `CPF(Q)` over `ℚ`: the kernel of the boundary on the top chains. -/
noncomputable def topQ (Q : CoxFactor) : Submodule ℚ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℚ) :=
  LinearMap.ker (bdQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1))

/-- The top cycles `z` over `ℚ` with `X z = e z` for the chain map of the vertex map `X`. -/
noncomputable def eigQ (Q : CoxFactor) (X : CPFVtx Q.B → CPFVtx Q.B) (e : ℚ) :
    Submodule ℚ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℚ) :=
  topQ Q ⊓ LinearMap.ker (pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) X - e • LinearMap.id)

/-- The first sentences of "The two modules" over `ℚ`, with `e = (-1)^(n+1)`, `U = H^{R = e}`, `U^± = U ∩ ker (S ∓ 1)`. -/
def UNIT_P7SMOD : Prop :=
  ∀ Q : CoxFactor,
    (∀ z ∈ topQ Q, pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) z ∈ topQ Q ∧
      pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) z ∈ topQ Q) ∧
    (∀ z ∈ eigQ Q (Rx Q.chi) ((-1 : ℚ) ^ (Fintype.card Q.B + 1)),
      pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) z ∈ eigQ Q (Rx Q.chi) ((-1 : ℚ) ^ (Fintype.card Q.B + 1))) ∧
    (eigQ Q (Rx Q.chi) ((-1 : ℚ) ^ (Fintype.card Q.B + 1)) ⊓
        LinearMap.ker (pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) - LinearMap.id) ⊔
      eigQ Q (Rx Q.chi) ((-1 : ℚ) ^ (Fintype.card Q.B + 1)) ⊓
        LinearMap.ker (pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) + LinearMap.id) =
      eigQ Q (Rx Q.chi) ((-1 : ℚ) ^ (Fintype.card Q.B + 1))) ∧
    (eigQ Q (Rx Q.chi) ((-1 : ℚ) ^ (Fintype.card Q.B + 1)) ⊓
        LinearMap.ker (pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) - LinearMap.id) ⊓
      (eigQ Q (Rx Q.chi) ((-1 : ℚ) ^ (Fintype.card Q.B + 1)) ⊓
        LinearMap.ker (pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi) + LinearMap.id)) = ⊥)

end P7SMOD

namespace HXP7SMODAux

open Finset F1 F16 F18 P4THIV P7SMOD
open F4.RelChain (relSign relSign_sign)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem faceSign_sq {V : Type} [LinearOrder V] (s : Finset V) (v : V) :
    F1.sign s v * F1.sign s v = 1 := by
  unfold F1.sign
  rw [← mul_pow]
  norm_num

private theorem relSign_insert {V : Type} [LinearOrder V] (p : Equiv.Perm V)
    {s : Finset V} {v : V} (hv : v ∉ s) :
    relSign p (insert v s) =
      F1.sign (insert v s) v * F1.sign ((insert v s).map p.toEmbedding) (p v) * relSign p s := by
  have h := relSign_sign p (insert v s) v (Finset.mem_insert_self v s)
  rw [Finset.erase_insert hv] at h
  calc
    relSign p (insert v s) =
        (relSign p (insert v s) * F1.sign ((insert v s).map p.toEmbedding) (p v)) *
          F1.sign ((insert v s).map p.toEmbedding) (p v) := by
      rw [mul_assoc, faceSign_sq, mul_one]
    _ = _ := by rw [h]; ring

/-- Multiplicativity of the orientation sign, using the deletion formula for each inserted vertex. -/
private theorem relSign_trans {V : Type} [LinearOrder V] (p q : Equiv.Perm V) (s : Finset V) :
    relSign (p.trans q) s = relSign q (s.map p.toEmbedding) * relSign p s := by
  induction s using Finset.induction_on with
  | empty => simp [relSign]
  | @insert v s hv ih =>
    have hv' : p v ∉ s.map p.toEmbedding :=
      fun h => hv ((Finset.mem_map' p.toEmbedding).mp h)
    have hq := relSign_insert q hv'
    have hm : insert (p v) (s.map p.toEmbedding) = (insert v s).map p.toEmbedding :=
      (Finset.map_insert _ _ _).symm
    rw [hm] at hq
    have hmap : ((insert v s).map p.toEmbedding).map q.toEmbedding =
        (insert v s).map (p.trans q).toEmbedding := Finset.map_map _ _ _
    rw [relSign_insert (p.trans q) hv, ih, relSign_insert p hv, hq, hmap]
    simp only [Equiv.trans_apply]
    have hs := faceSign_sq ((insert v s).map p.toEmbedding) (p v)
    linear_combination -(F1.sign (insert v s) v *
      F1.sign ((insert v s).map (p.trans q).toEmbedding) (q (p v)) *
      relSign q (s.map p.toEmbedding) * relSign p s) * hs

private theorem orientation_agrees {V : Type} [LinearOrder V] {f g : V → V} {s : Finset V}
    (h : ∀ x ∈ s, f x = g x) : isgn f s = isgn g s := by
  unfold isgn
  have hfilter : (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1) =
      (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact and_congr_right fun hab => by rw [h a hab.1, h b hab.2]
  rw [hfilter]

private theorem exists_vertex_permutation {V : Type} [LinearOrder V]
    {Δ : Finset (Finset V)} {f : V → V} (hf : IsSimpAut Δ f) :
    ∃ p : Equiv.Perm V, ∀ v ∈ verts Δ, p v = f v := by
  classical
  let g : verts Δ → verts Δ := fun v => ⟨f v.1, hf.1.mapsTo v.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact Subtype.ext (hf.1.injOn x.2 y.2 (congrArg Subtype.val h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := hf.1.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let p := Equiv.ofBijective g hg
  exact ⟨Equiv.Perm.ofSubtype p, fun _ hv => Equiv.Perm.ofSubtype_apply_of_mem p hv⟩

private theorem orientation_comp {V : Type} [LinearOrder V]
    {Δ : Finset (Finset V)} {f g : V → V} (hf : IsSimpAut Δ f) (hg : IsSimpAut Δ g)
    {s : Finset V} (hs : s ⊆ verts Δ) :
    isgn (f ∘ g) s = isgn f (s.image g) * isgn g s := by
  obtain ⟨p, hp⟩ := exists_vertex_permutation hg
  obtain ⟨q, hq⟩ := exists_vertex_permutation hf
  have hp' : ∀ v ∈ s, p v = g v := fun v hv => hp v (hs hv)
  have hq' : ∀ v ∈ s.image g, q v = f v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact hq _ (hg.1.mapsTo (hs hu))
  have hcomp : ∀ v ∈ s, (p.trans q) v = (f ∘ g) v := by
    intro v hv
    change q (p v) = f (g v)
    rw [hp' v hv, hq' _ (Finset.mem_image_of_mem _ hv)]
  have hmap : s.map p.toEmbedding = s.image g := by
    rw [Finset.map_eq_image, Equiv.coe_toEmbedding]
    exact Finset.image_congr hp'
  calc
    isgn (f ∘ g) s = relSign (p.trans q) s := (orientation_agrees hcomp).symm
    _ = relSign q (s.map p.toEmbedding) * relSign p s := relSign_trans p q s
    _ = _ := by
      rw [hmap]
      exact congrArg₂ (· * ·) (orientation_agrees hq') (orientation_agrees hp')

private theorem signed_push_product {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f g : V → V}
    (hf : IsSimpAut Δ f) (hg : IsSimpAut Δ g) (k : ℤ) :
    pushMatrix Δ k (f ∘ g) = pushMatrix Δ k f * pushMatrix Δ k g := by
  classical
  ext t s : 1
  have hs := Finset.mem_filter.mp s.property
  have hv := hfaces s.val hs.1
  let u : faces Δ k := ⟨s.val.image g, Finset.mem_filter.mpr ⟨(hg.2 _ hv).mp hs.1, by
    rw [Finset.card_image_iff.mpr (hg.1.injOn.mono hv)]
    exact hs.2⟩⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · have himage : (s.val.image g).image f = s.val.image (f ∘ g) := Finset.image_image
    simp only [pushMatrix, u, himage, orientation_comp hf hg hv]
    split_ifs <;> simp
  · intro w _ hw
    have hne : s.val.image g ≠ w.val := fun h => hw (Subtype.ext h.symm)
    simp [pushMatrix, hne]
  · simp

private theorem pushQ_comp {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f g : V → V}
    (hf : IsSimpAut Δ f) (hg : IsSimpAut Δ g) (k : ℤ) :
    pushQ Δ k (f ∘ g) = (pushQ Δ k f).comp (pushQ Δ k g) := by
  change ((pushMatrix Δ k (f ∘ g)).map (Int.castRingHom ℚ)).mulVecLin =
    ((pushMatrix Δ k f).map (Int.castRingHom ℚ)).mulVecLin.comp
      ((pushMatrix Δ k g).map (Int.castRingHom ℚ)).mulVecLin
  rw [signed_push_product hfaces hf hg, Matrix.map_mul, Matrix.mulVecLin_mul]

private theorem pushQ_agrees {V : Type} [LinearOrder V] {Δ : Finset (Finset V)}
    (hfaces : ∀ s ∈ Δ, s ⊆ verts Δ) {f g : V → V} (k : ℤ)
    (h : ∀ v ∈ verts Δ, f v = g v) : pushQ Δ k f = pushQ Δ k g := by
  have hm : pushMatrix Δ k f = pushMatrix Δ k g := by
    ext t s : 1
    have hs : ∀ v ∈ s.val, f v = g v := fun v hv =>
      h v (hfaces s.val (Finset.mem_filter.mp s.property).1 hv)
    simp only [pushMatrix, Finset.image_congr hs, orientation_agrees hs]
  simp only [pushQ, hm]

/-- Transfer the integral chain identities for the two reflections to rational chains. -/
private theorem refl_chain_relations (Q : CoxFactor) (F : Refl) (m n : ℤ) :
    let Δ := cpf Q.cs Q.chi
    let T := Fx Q.chi F
    (∀ z, bdQ Δ m n (pushQ Δ m T z) = pushQ Δ n T (bdQ Δ m n z)) ∧
      Function.Involutive (pushQ Δ m T) := by
  classical
  let Δ := cpf Q.cs Q.chi
  let T := Fx Q.chi F
  let D := bdMatrix Δ m n
  let A := pushMatrix Δ m T
  let B := pushMatrix Δ n T
  have ht : Tmap Q.chi F 1 = T := by
    funext v
    exact congrArg (Fx Q.chi F) (F52.Shared.act_one Q.cs v)
  have hb : D * A = B * D := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    have h := HXP4THIVAux.boundary_pushC Q F 1 m n z
    rw [ht] at h
    change D.mulVec (A.mulVec z) = B.mulVec (D.mulVec z) at h
    simpa only [Matrix.mulVec_mulVec] using h
  have hsq : A * A = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    have h := HXP4THIVAux.pushC_sq Q F (w := (1 : Q.G)) (by simp) m z
    rw [ht] at h
    change A.mulVec (A.mulVec z) = z at h
    simpa only [Matrix.mulVec_mulVec, Matrix.one_mulVec] using h
  constructor
  · intro z
    change (D.map (Int.castRingHom ℚ)).mulVec ((A.map (Int.castRingHom ℚ)).mulVec z) =
      (B.map (Int.castRingHom ℚ)).mulVec ((D.map (Int.castRingHom ℚ)).mulVec z)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hb]
  · intro z
    change (A.map (Int.castRingHom ℚ)).mulVec ((A.map (Int.castRingHom ℚ)).mulVec z) = z
    have hone : (1 : Matrix (faces Δ m) (faces Δ m) ℤ).map (Int.castRingHom ℚ) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hsq, hone, Matrix.one_mulVec]

private theorem mem_eigQ_iff (Q : CoxFactor) (f : CPFVtx Q.B → CPFVtx Q.B) (e : ℚ)
    (z : faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) → ℚ) :
    z ∈ eigQ Q f e ↔ z ∈ topQ Q ∧ pushQ (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) f z = e • z := by
  simp only [eigQ, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

private theorem split_involution {M : Type} [AddCommGroup M] [Module ℚ M]
    (S : M →ₗ[ℚ] M) (hSS : Function.Involutive S) (U : Submodule ℚ M)
    (hSU : ∀ z ∈ U, S z ∈ U) :
    ((U ⊓ LinearMap.ker (S - LinearMap.id)) ⊔ (U ⊓ LinearMap.ker (S + LinearMap.id)) = U) ∧
      ((U ⊓ LinearMap.ker (S - LinearMap.id)) ⊓ (U ⊓ LinearMap.ker (S + LinearMap.id)) = ⊥) := by
  constructor
  · apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro z hz
    have hsz := hSU z hz
    apply Submodule.mem_sup.mpr
    refine ⟨(1 / 2 : ℚ) • (z + S z), ⟨U.smul_mem _ (U.add_mem hz hsz), ?_⟩,
      (1 / 2 : ℚ) • (z - S z), ⟨U.smul_mem _ (U.sub_mem hz hsz), ?_⟩, ?_⟩
    · apply LinearMap.mem_ker.mpr
      change S ((1 / 2 : ℚ) • (z + S z)) - (1 / 2 : ℚ) • (z + S z) = 0
      rw [map_smul, map_add, hSS z, add_comm (S z) z, sub_self]
    · apply LinearMap.mem_ker.mpr
      change S ((1 / 2 : ℚ) • (z - S z)) + (1 / 2 : ℚ) • (z - S z) = 0
      have hneg : S z - z = -(z - S z) := by abel
      rw [map_smul, map_sub, hSS z, hneg, smul_neg, neg_add_cancel]
    · rw [← smul_add]
      have htwo : z + S z + (z - S z) = (2 : ℚ) • z := by rw [two_smul]; abel
      rw [htwo, smul_smul]
      norm_num
  · apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    have hplus : S z - z = 0 := LinearMap.mem_ker.mp hz.1.2
    have hminus : S z + z = 0 := LinearMap.mem_ker.mp hz.2.2
    rw [sub_eq_zero.mp hplus, ← two_smul ℚ z] at hminus
    exact (smul_eq_zero.mp hminus).resolve_left (by norm_num)

theorem prove_unit : UNIT_P7SMOD := by
  intro Q
  let Δ := cpf Q.cs Q.chi
  let k := dim Δ
  let R := pushQ Δ k (Rx Q.chi)
  let S := pushQ Δ k (Sx Q.chi)
  let T := pushQ Δ k (SRx Q.chi)
  let e := (-1 : ℚ) ^ (Fintype.card Q.B + 1)
  let U := eigQ Q (Rx Q.chi) e
  have hfaces : ∀ s ∈ Δ, s ⊆ verts Δ := fun _ hs => HXLTJAux.face_sub_verts Q hs
  have hRmap : R = S.comp T := by
    change pushQ Δ k (Rx Q.chi) = S.comp T
    rw [pushQ_agrees hfaces k (g := Sx Q.chi ∘ SRx Q.chi) (fun v hv =>
      (F52.Shared.sx_sx Q (F52.Shared.rx_mem_verts Q hv)).symm)]
    exact pushQ_comp hfaces (F52.Shared.fx_isSimpAut Q Refl.S) (F52.Shared.fx_isSimpAut Q Refl.SR) k
  have hR (z) : R z = S (T z) := DFunLike.congr_fun hRmap z
  have hSS : Function.Involutive S := (refl_chain_relations Q Refl.S k (k - 1)).2
  have hTT : Function.Involutive T := (refl_chain_relations Q Refl.SR k (k - 1)).2
  have hRef (F : Refl) (z) (hz : z ∈ topQ Q) : pushQ Δ k (Fx Q.chi F) z ∈ topQ Q := by
    change bdQ Δ k (k - 1) (pushQ Δ k (Fx Q.chi F) z) = 0
    rw [(refl_chain_relations Q F k (k - 1)).1 z, show bdQ Δ k (k - 1) z = 0 from hz, map_zero]
  have hStop (z) (hz : z ∈ topQ Q) : S z ∈ topQ Q := hRef Refl.S z hz
  have hRtop (z) (hz : z ∈ topQ Q) : R z ∈ topQ Q := by
    rw [hR]
    exact hStop _ (hRef Refl.SR z hz)
  have hRSR (z) : R (S (R z)) = S z := by
    rw [hR z, hSS (T z), hR (T z), hTT z]
  have he : e * e = 1 := by
    dsimp only [e]
    rw [← mul_pow]
    norm_num
  have hSU (z) (hz : z ∈ U) : S z ∈ U := by
    obtain ⟨hztop, hze⟩ := (mem_eigQ_iff Q (Rx Q.chi) e z).mp hz
    refine (mem_eigQ_iff Q (Rx Q.chi) e (S z)).mpr ⟨hStop _ hztop, ?_⟩
    change R (S z) = e • S z
    change R z = e • z at hze
    calc
      R (S z) = e • (e • R (S z)) := by rw [smul_smul, he, one_smul]
      _ = e • R (S (R z)) := by rw [hze, map_smul, map_smul]
      _ = e • S z := by rw [hRSR]
  exact ⟨fun z hz => ⟨hRtop z hz, hStop z hz⟩, hSU, split_involution S hSS U hSU⟩

end HXP7SMODAux

theorem P7SMOD.unitProof_P7SMOD : P7SMOD.UNIT_P7SMOD := by
  exact HXP7SMODAux.prove_unit
