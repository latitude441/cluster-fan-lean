/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5l312r
public import Library.Base044.Main
public import Library.Base052.Shared
public import Library.Base056.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7REFL

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The colour of the class of the simple roots whose negatives `F` fixes: `F_J = SR` has the class `J` (colour `true`), `F_{J'} = S` the class `J'` (colour `false`). -/
def fixCls : Refl → Bool
  | Refl.S => false
  | Refl.SR => true

/-- The vector `λ(a) = c_{J'} x(a)`, `x(a) = xv a`. -/
noncomputable def lamv (Q : CoxFactor) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)

/-- The face `[T, g] = {(b, g λ(b)) : b ∈ T}` in the frame `λ`. -/
noncomputable def lamFace (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (g : Q.G) : Finset (CPFVtx Q.B) :=
  T.image fun b => (⟨b, CoxeterSystem.geometricRepresentation Q.cs g (lamv Q b)⟩ : CPFVtx Q.B)

/-- `u_T = c_{J \ J_T}`: the product of the commuting simple reflections `s_j`, `j ∈ J`, with `-α_j ∉ T`. -/
noncomputable def uJ (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) : Q.G := by
  classical
  exact (((Finset.univ : Finset Q.B).filter fun j => Q.chi.colour j = true ∧ -simpleRoot j ∉ T).toList.map Q.cs.simple).prod

open Classical in
/-- The label map of `F_J`: `-α_j` is fixed for `j ∈ J`, every other label goes to `c_{J'} a`. -/
noncomputable def labJ (Q : CoxFactor) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  if ∃ j, Q.chi.colour j = true ∧ a = -simpleRoot j then a else CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) a

open Classical in
/-- **Lemma 5.1 of the earlier paper on parabolic geometry and homology (The two reflections)**, whole. For every finite irreducible bicoloured Coxeter system:
(0) the frame: `λ` is linear, and `λ(α_j) = ω_j` for `j ∈ J`, `λ(α_i) = -ω_i` for `i ∈ J'`, with `(α_j, ω_i) = δ_ij |α_i|² / 2` (in the library `|α_i|² = 1`);
(1) `F` fixes the vertices `(-α_i, y)` with `i` in its class and sends every other vertex `(a, y)` to `(c a, -y)`, `c` the product of the simple reflections of the other class;
(2) `F` is an involutive automorphism of `CPF` that commutes with `W`;
(3) `F_J [T, g] = [F_J T, g u_T]` for every face `T` of the cluster complex and every `g ∈ W`. -/
def UNIT_P7REFL : Prop :=
  ∀ Q : CoxFactor,
    -- (0)
    ((∀ (a b : Q.B →₀ ℝ) (r : ℝ), lamv Q (r • a + b) = r • lamv Q a + lamv Q b) ∧
      ∀ ω : Q.B → Q.B →₀ ℝ, (∀ i j, CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 / 2 else 0) →
        ∀ i, lamv Q (simpleRoot i) = if Q.chi.colour i = true then ω i else -ω i) ∧
    -- (1)
    (∀ F : Refl, ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F v =
      if ∃ i, Q.chi.colour i = fixCls F ∧ v.root = -simpleRoot i then v
      else ⟨CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod (!fixCls F)) v.root, -v.pt⟩) ∧
    -- (2)
    (∀ F : Refl, IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) ∧ (∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (Fx Q.chi F v) = v) ∧
      ∀ (w : Q.G), ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F (act Q.cs w v) = act Q.cs w (Fx Q.chi F v)) ∧
    -- (3)
    ∀ T ∈ gammaC Q.chi, ∀ g : Q.G, lamFace Q T g ∈ cpf Q.cs Q.chi ∧ T.image (labJ Q) ∈ gammaC Q.chi ∧
      (lamFace Q T g).image (Fx Q.chi Refl.SR) = lamFace Q (T.image (labJ Q)) (g * uJ Q T)

end P7REFL

namespace P7REFL

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem xv_lin (a b : Q.B →₀ ℝ) (r : ℝ) : xv Q.chi (r • a + b) = r • xv Q.chi a + xv Q.chi b := by
  rw [F44.Bridge.xv_eq_iff, map_add, map_smul]
  have h1 := F44.Bridge.xv_sub Q.cs Q.chi a
  have h2 := F44.Bridge.xv_sub Q.cs Q.chi b
  have h3 : r • a + b = r • (xv Q.chi a - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a)) + (xv Q.chi b - ρ Q.cs (Q.chi.prod true * Q.chi.prod false) (xv Q.chi b)) := by
    rw [h1, h2]
  rw [h3]
  module

theorem partZero : (∀ (a b : Q.B →₀ ℝ) (r : ℝ), lamv Q (r • a + b) = r • lamv Q a + lamv Q b) ∧
    ∀ ω : Q.B → Q.B →₀ ℝ, (∀ i j, CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 / 2 else 0) →
      ∀ i, lamv Q (simpleRoot i) = if Q.chi.colour i = true then ω i else -ω i := by
  refine ⟨fun a b r => ?_, fun ω hω i => ?_⟩
  · unfold lamv
    rw [xv_lin, map_add, map_smul]
  · have h2 : ∀ i j, CoxeterMatrix.geometricForm Q.M (simpleRoot j) ((2 : ℝ) • ω i) = if j = i then 1 else 0 := fun i j => by
      rw [map_smul, hω]
      by_cases h : j = i <;> simp [h]
    have hne : ∀ b : Bool, Q.chi.colour i ≠ b → ρ Q.cs (Q.chi.prod b) (ω i) = ω i := fun b hb => by
      have h := F44.Orth.prod_weight_ne Q.cs Q.chi (ω := fun i => (2 : ℝ) • ω i) h2 hb
      rw [map_smul] at h
      exact smul_right_injective _ (two_ne_zero' ℝ) h
    have heq : ∀ b : Bool, Q.chi.colour i = b → ρ Q.cs (Q.chi.prod b) (ω i) = ω i - simpleRoot i := fun b hb => by
      have h := F44.Orth.prod_weight_eq Q.cs Q.chi (ω := fun i => (2 : ℝ) • ω i) h2 hb
      rw [map_smul, ← smul_sub] at h
      exact smul_right_injective _ (two_ne_zero' ℝ) h
    have hinv : ∀ (b : Bool) (x : Q.B →₀ ℝ), ρ Q.cs (Q.chi.prod b) (ρ Q.cs (Q.chi.prod b) x) = x := fun b x => by
      rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]
    unfold lamv
    cases hc : Q.chi.colour i
    · have hx : xv Q.chi (simpleRoot i) = -ρ Q.cs (Q.chi.prod false) (ω i) := by
        rw [F44.Bridge.xv_eq_iff, F16.Glue.geometricRepresentation_mul_apply, map_neg, map_neg, hinv, hne true (by rw [hc]; simp), heq false hc]
        abel
      rw [hx, map_neg, hinv]
      simp
    · have hx : xv Q.chi (simpleRoot i) = ω i := by
        rw [F44.Bridge.xv_eq_iff, F16.Glue.geometricRepresentation_mul_apply, hne false (by rw [hc]; simp), heq true hc]
        abel
      rw [hx, hne false (by rw [hc]; simp)]
      simp

theorem sphi_ite (a : Q.B →₀ ℝ) : (open Classical in Sphi Q.chi a = if ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i then a else ρ Q.cs (Q.chi.prod true) a) := by
  classical
  rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi]
  unfold F32.tauC
  have h : (∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ a = -F32.simpleRoot i) ↔ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i :=
    exists_congr fun i => and_congr (Bool.not_eq_true _ ▸ Iff.rfl) Iff.rfl
  by_cases hc : ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i
  · rw [ite_eq_left (h.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (mt h.1 hc), ite_eq_right hc]
    rfl

theorem srphi_ite {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : Sphi Q.chi (Rphi Q.chi a) = labJ Q a := by
  classical
  rw [F44.Bridge.srphi_eq_tau Q.cs Q.chi ha]
  unfold F32.tauC labJ
  have h : (∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ false ∧ a = -F32.simpleRoot i) ↔ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i :=
    exists_congr fun i => and_congr (Bool.not_eq_false _ ▸ Iff.rfl) Iff.rfl
  by_cases hc : ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i
  · rw [ite_eq_left (h.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (mt h.1 hc), ite_eq_right hc]
    rfl

open Classical in
theorem partOne (F : Refl) : ∀ v ∈ verts (cpf Q.cs Q.chi), Fx Q.chi F v =
    if ∃ i, Q.chi.colour i = fixCls F ∧ v.root = -simpleRoot i then v
    else ⟨ρ Q.cs (Q.chi.prod (!fixCls F)) v.root, -v.pt⟩ := by
  intro v hv
  cases F with
  | S =>
    change Sx Q.chi v = _
    rw [F44.sx_eq Q.cs Q.chi v hv, sphi_ite]
    change _ = if ∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i then v else (⟨ρ Q.cs (Q.chi.prod true) v.root, -v.pt⟩ : CPFVtx Q.B)
    by_cases h : ∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  | SR =>
    change SRx Q.chi v = _
    rw [(F44.rx_eq Q.cs Q.chi (F56.Base.levelsL1_44 Q) v hv).2, srphi_ite Q ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1]
    unfold labJ
    change _ = if ∃ i, Q.chi.colour i = true ∧ v.root = -simpleRoot i then v else (⟨ρ Q.cs (Q.chi.prod false) v.root, -v.pt⟩ : CPFVtx Q.B)
    by_cases h : ∃ i, Q.chi.colour i = true ∧ v.root = -simpleRoot i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]

/-- The twist in the frame `λ`. -/
theorem twistLam (T : Finset (Q.B →₀ ℝ)) : Q.chi.prod false * P5L312R.uTR Q.chi T = uJ Q T * Q.chi.prod false := by
  classical
  have hu : P5L312R.uTR Q.chi T = (Q.chi.prod true * Q.chi.prod false)⁻¹ * uJ Q T * (Q.chi.prod true * Q.chi.prod false) := by
    unfold P5L312R.uTR uJ LFNBT.cox
    congr!
  have hc : Commute (Q.chi.prod true) (uJ Q T) := by
    unfold uJ
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj' := (Finset.mem_filter.1 (Finset.mem_toList.1 hj)).2.1
    unfold Bicolouring.prod
    refine (Finset.noncommProd_commute _ _ _ _ fun i hi => ?_).symm
    exact Q.chi.comm j i (hj'.trans (Finset.mem_filter.1 hi).2.symm)
  have h1 := F44.Bridge.prod_mul_self Q.cs Q.chi true
  have h2 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have h3 : (Q.chi.prod true)⁻¹ = Q.chi.prod true := inv_eq_of_mul_eq_one_left h1
  have h4 : (Q.chi.prod false)⁻¹ = Q.chi.prod false := inv_eq_of_mul_eq_one_left h2
  rw [hu, mul_inv_rev, h3, h4]
  calc Q.chi.prod false * (Q.chi.prod false * Q.chi.prod true * uJ Q T * (Q.chi.prod true * Q.chi.prod false))
      = (Q.chi.prod false * Q.chi.prod false) * ((Q.chi.prod true * uJ Q T) * (Q.chi.prod true * Q.chi.prod false)) := by group
    _ = uJ Q T * (Q.chi.prod true * Q.chi.prod true) * Q.chi.prod false := by rw [h2, hc.eq]; group
    _ = _ := by rw [h1, mul_one]

theorem lamFace_eq (T : Finset (Q.B →₀ ℝ)) (g : Q.G) : lamFace Q T g = P5L312R.faceTg Q.chi T (g * Q.chi.prod false) := by
  classical
  unfold lamFace P5L312R.faceTg lamv
  ext v
  simp only [Finset.mem_image, F16.Glue.geometricRepresentation_mul_apply]

/-- Source: Remark 5.15 of the paper on the doubled fan (the maps S_1 and S_2 in terms of pairs, and the
maps of Josuat-Verges).

Hand proof: (0) The map a -> x(a) is linear because it is the inverse of 1 - gamma, and lambda is x
followed by the product c_1 or c_0 of one colour. For a simple root the equation (1 - gamma) x =
alpha_i is solved by omega_i or by minus the image of omega_i, because the product of one colour
maps omega_i to omega_i - alpha_i for i of that colour and fixes the other omega_i. (1) By the
formula for the maps on the labels, F fixes a negative simple root of its own class, and the vertex
with it; on every other label it acts by the product of the reflections of the other class, and it
changes the sign of the point y. (2) That F is an automorphism, an involution and commutes with W is
the theorem on the maps R, S_1, S_2. (3) A face [T,g] in the frame lambda is the face with the
element g c of the first frame, c the product of one colour. There the image of a face is known,
with the element u_T replaced by its conjugate under gamma. As the simple reflections of one colour
commute, moving c through gives the element g u_T. The set F_J T is a face of the cluster complex
because its image is a face of CPF(W) and a face of CPF(W) determines its set of labels.

Fidelity: Clause (1) is the formula of the remark, for both maps. The remark also compares these
maps with those of Josuat-Verges, with R, S and SR; clause (3), the action on the faces [T,g] by the
products of reflections of a face, is the formal side of this comparison for one of the two
reflections only. The sentence on the dihedral group is in the statement on R, S_1, S_2. -/
theorem unitProof_P7REFL : UNIT_P7REFL := by
  classical
  intro Q
  refine ⟨partZero Q, partOne Q, fun F => ⟨F52.Shared.fx_isSimpAut Q F, fun v hv => F52.Shared.fx_fx Q F hv, fun w v hv => F52.Shared.fx_act Q F w hv⟩, fun T hT g => ?_⟩
  have hTa : ∀ a ∈ T, a ∈ aPos Q.cs := fun a ha => ((F44.Bridge.mem_gammaC_iff Q.chi T).1 hT).1 ha
  have himg : T.image (P5L312R.SRphi Q.chi) = T.image (labJ Q) := Finset.image_congr fun a ha => srphi_ite Q (hTa a ha)
  have hface : ∀ (U : Finset (Q.B →₀ ℝ)) (h : Q.G), U ∈ gammaC Q.chi → P5L312R.faceTg Q.chi U h ∈ cpf Q.cs Q.chi := fun U h hU => by
    rw [F44.Bridge.mem_cpf_iff]
    refine ⟨U, hU, h, fun v => ?_⟩
    unfold P5L312R.faceTg
    rw [Finset.mem_image]
  have hf : (P5L312R.faceTg Q.chi T (g * Q.chi.prod false)).image (Fx Q.chi Refl.SR) = P5L312R.faceTg Q.chi (T.image (labJ Q)) (g * uJ Q T * Q.chi.prod false) := by
    have h := (P5L312R.unitProof_P5L312R.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi 1 (g * Q.chi.prod false) T hT).2
    have h1 : Tmap Q.chi Refl.SR 1 = Fx Q.chi Refl.SR := funext fun v => by
      unfold Tmap
      rw [F52.Shared.act_one]
    rw [h1, one_mul, mul_assoc, twistLam, ← mul_assoc] at h
    rw [← himg]
    convert h
  refine ⟨by rw [lamFace_eq]; exact hface T _ hT, ?_, by rw [lamFace_eq, lamFace_eq, hf]⟩
  rw [F44.Bridge.mem_gammaC_iff]
  have hm : (P5L312R.faceTg Q.chi T (g * Q.chi.prod false)).image (Fx Q.chi Refl.SR) ∈ cpf Q.cs Q.chi :=
    ((F52.Shared.fx_isSimpAut Q Refl.SR).2 _ (F56.Base.cpf_face_verts Q _ (hface T _ hT))).1 (hface T _ hT)
  rw [hf, F44.Bridge.mem_cpf_iff] at hm
  obtain ⟨f, hfm, u, hu⟩ := hm
  have hTf : T.image (labJ Q) = f := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := (hu ⟨a, ρ Q.cs (g * uJ Q T * Q.chi.prod false) (xv Q.chi a)⟩).1 (by
        unfold P5L312R.faceTg
        exact Finset.mem_image_of_mem _ ha)
      have : b = a := congrArg CPFVtx.root he
      exact this ▸ hb
    · intro ha
      have := (hu ⟨a, ρ Q.cs u (xv Q.chi a)⟩).2 ⟨a, ha, rfl⟩
      unfold P5L312R.faceTg at this
      obtain ⟨b, hb, he⟩ := Finset.mem_image.1 this
      have : b = a := congrArg CPFVtx.root he
      exact this ▸ hb
  rw [hTf]
  exact (F44.Bridge.mem_gammaC_iff Q.chi f).1 hfm

end P7REFL
