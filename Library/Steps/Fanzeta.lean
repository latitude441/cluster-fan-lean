/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sign1fan
public import Library.Steps.Rotcm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANZETA

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Multiplication by `ζ = exp(iπ/(h+2))` on `V ⊕ iV` (pairs of a real and an imaginary part). -/
noncomputable def zmul (χ : Bicolouring cs) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • z.1 - Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • z.2,
    Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • z.1 + Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • z.2)

/-- Complex conjugation on `V ⊕ iV`. -/
noncomputable def conj (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) := (z.1, -z.2)

/-- An element `w` of the group on `V ⊕ iV`. -/
noncomputable def wmul (cs : CoxeterSystem M W) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (F16.CoxeterSystem.geometricRepresentation cs w z.1, F16.CoxeterSystem.geometricRepresentation cs w z.2)

/-- The set of the cones of the doubled cluster fan. -/
noncomputable def cones [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) := {K | ∃ c ∈ Xi cs χ ω k, K = coneOf (xiRay χ k) c}

end Defs

/-- For every finite irreducible Coxeter system, every colouring, the fundamental weights and every decoration, the set of the cones of the doubled
cluster fan is invariant (1) under each `w` in `W`, (2) under `ζ = exp(iπ/(h+2))` and (3) under complex conjugation. On the rays `ρ₁(v)` (`half = false`) and
`ρ₂(v)` (`half = true`), for a vertex `v` of `CPF(W)`: `w ρ_ν(v) = ρ_ν(w v)`, `ζ ρ₁(v) = ρ₂(v)`, `ζ ρ₂(v) = ρ₁(R v)`, `conj ρ₁(v) = ρ₁(S v)` and
`conj ρ₂(v) = ρ₂(S R v)`, and `w v`, `R v`, `S v`, `S R v` are vertices of `CPF(W)`.

Source. Theorem B(3) of the paper on the doubled cluster fan, which is Theorem 2.13(3) of the paper on its geometry;
and a step towards Proposition 9.9.

Hand proof. Put zeta = exp(pi i/(h+2)). For a vertex v the ray rho_2(v) is the ray rho_1(v) turned by zeta: zeta
rho_1(v) = rho_2(v). Applying zeta once more, zeta rho_2(v) = zeta^2 rho_1(v) = rho_1(R v), because R adds 2 to the
time of a vertex. W acts linearly, so w rho_nu(v) = rho_nu(w v). Conjugation z -> conj z changes the sign of the
angle, which gives conj rho_1(v) = rho_1(S_1 v) and conj rho_2(v) = rho_2(S_2 v). A maximal cone belongs to a linked
pair (A, A'), with rays rho_1(A) and rho_2(A'). Multiplication by zeta sends the pair (A, A') to (R A', A), which is
again linked, and W and conjugation also keep the linked pairs. An injective linear map that sends ray vectors to ray
vectors maps the cone of a face onto the cone of the image face. So the cone of each face goes to a cone of the fan.
The maps of vertices permute a finite complex, so the set of all cones is mapped onto itself.

Fidelity. Only part (3) of the theorem, that W, zeta and conjugation keep the fan, with the formulas for the rays
(Lemma 5.14(2) for m = 1). The printed S_2 is written in the formal statement as a product of S and R.
-/
def UNIT_FANZETA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ((∀ w : W, (fun K => wmul cs w '' K) '' cones cs χ ω k = cones cs χ ω k) ∧
        (fun K => zmul χ '' K) '' cones cs χ ω k = cones cs χ ω k ∧
        (fun K => conj '' K) '' cones cs χ ω k = cones cs χ ω k) ∧
      ∀ v ∈ verts (cpf cs χ),
        (∀ w : W, act cs w v ∈ verts (cpf cs χ) ∧ ∀ b, wmul cs w (xiRay χ k ⟨b, v⟩) = xiRay χ k ⟨b, act cs w v⟩) ∧
        (Rx χ v ∈ verts (cpf cs χ) ∧ zmul χ (xiRay χ k ⟨false, v⟩) = xiRay χ k ⟨true, v⟩ ∧ zmul χ (xiRay χ k ⟨true, v⟩) = xiRay χ k ⟨false, Rx χ v⟩) ∧
        Sx χ v ∈ verts (cpf cs χ) ∧ SRx χ v ∈ verts (cpf cs χ) ∧ conj (xiRay χ k ⟨false, v⟩) = xiRay χ k ⟨false, Sx χ v⟩ ∧
          conj (xiRay χ k ⟨true, v⟩) = xiRay χ k ⟨true, SRx χ v⟩

end FANZETA

namespace FANZETA

open F1 F16 F74
open HXT41 (levIdx)
open ROTCM (altInv rev_omega wrap_omega)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Cone
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}

/-- a linear injective map that sends the rays of a face to the rays of the image face sends the cone to the cone -/
theorem image_cone {c : Finset ι} (hI : LinearIndependent ℝ fun a : c => ρ (a : ι)) (L : U →ₗ[ℝ] U) (hL : Function.Injective L) (Z : ι → ι)
    (hZ : ∀ a ∈ c, ρ (Z a) = L (ρ a)) : L '' coneOf ρ c = coneOf ρ (c.image Z) := by
  have hinj : Set.InjOn Z c := by
    intro a ha b hb h
    have h1 : ρ a = ρ b := hL (by rw [← hZ a ha, ← hZ b hb, h])
    exact congrArg Subtype.val (hI.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h1)
  ext x
  constructor
  · rintro ⟨y, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨fun b => ∑ a ∈ c, if Z a = b then l a else 0, fun b _ => Finset.sum_nonneg fun a ha => by split_ifs; exacts [hl a ha, le_rfl], ?_⟩
    rw [Finset.sum_image hinj, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, hZ a ha]
    congr 1
    show l a = ∑ x ∈ c, if Z x = Z a then l x else 0
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
    · intro b hb hne; rw [ite_eq_right fun h => hne (hinj hb ha h)]
    · intro h; exact absurd ha h
  · rintro ⟨l, hl, rfl⟩
    refine ⟨∑ a ∈ c, l (Z a) • ρ a, ⟨fun a => l (Z a), fun a ha => hl _ (Finset.mem_image_of_mem _ ha), rfl⟩, ?_⟩
    rw [Finset.sum_image hinj, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hZ a ha]

theorem image_cones {Φ : Finset (Finset ι)} (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι)) (L : U →ₗ[ℝ] U) (hL : Function.Injective L) (Z : ι → ι)
    (hZ : ∀ c ∈ Φ, ∀ a ∈ c, ρ (Z a) = L (ρ a)) (hΦ : ∀ c ∈ Φ, c.image Z ∈ Φ) :
    (fun K => L '' K) '' {K | ∃ c ∈ Φ, K = coneOf ρ c} = {K | ∃ c ∈ Φ, K = coneOf ρ c} := by
  have hfin : {K | ∃ c ∈ Φ, K = coneOf ρ c}.Finite := by
    refine (Φ.finite_toSet.image (coneOf ρ)).subset ?_
    rintro K ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ hfin
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, hΦ c hc, image_cone (hI c hc) L hL Z (hZ c hc)⟩
  · rw [Set.ncard_image_of_injective _ (Set.image_injective.2 hL)]

end Cone

section Zeta
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the rule of the mixed pairs under the quarter of the rotation: -/
theorem adj_zeta (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ))
    (h : mixedAdj cs χ ω k v w) : mixedAdj cs χ ω k (Rx χ w) v := by
  have hDEC := HXT41.eq_kDec_of_isDecoration cs hM χ hk
  have hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := HXT41.levIdx_spec cs hM χ
  have hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs hM χ
  have hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs → absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs :=
    HXT43.absDk_eq cs χ k hDEC hSPEC
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  have hINV : ∀ (e : Bool) (L : ℕ), (altProd (χ.prod e) (χ.prod (!e)) L)⁻¹ =
      if L % 2 = 0 then altProd (χ.prod (!e)) (χ.prod e) L else altProd (χ.prod e) (χ.prod (!e)) L := fun e L => altInv (hsq e) (hsq _) L
  have hFIX : ∀ (e : Bool) {j : B}, χ.colour j ≠ e → CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω j) = ω j := HXT71.prod_omega cs χ hω
  have hRED : ∀ (e : Bool) (L : ℕ) {j : B}, (Even L ↔ χ.colour j ≠ e) →
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) (L + 1)) (ω j) =
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod e) (χ.prod (!e)) L) (ω j) := HXT71.altProd_succ_omega cs χ hω
  have hAW : χ.AWWord := (F16.Glue.awWord_iff_F9 χ).mpr (F9.lemmaAW_word cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ))
  have hW0 := HXT71.longest_mul_longest cs
  have hROOT : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) → v.root ∈ aPos cs := fun h => ((F44.Vert.mem_verts_cpf cs χ _).1 h).1
  have htop := F44.top_levels cs χ hL
  have hRXV : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) → Rx χ w ∈ verts (cpf cs χ) := F47.OptApi.rx_mem_verts cs χ
  have hRX : ∀ {w : CPFVtx B}, w ∈ verts (cpf cs χ) → Rx χ w = ⟨Rphi χ w.root, if χ.order ≤ levIdx χ w.root then -w.pt else w.pt⟩ := by
    intro w hw
    rw [(F44.rx_eq cs χ hL w hw).1]
    have hr := hROOT hw
    have hiff : ((∃ i, χ.colour i = false ∧ w.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i) ↔ χ.order ≤ levIdx χ w.root := by
      constructor
      · rintro (h | h)
        · have : w.root ∈ lev χ χ.order := by rw [htop.1]; exact h
          rw [hLEV (by omega) this]
        · have : w.root ∈ lev χ (χ.order + 1) := by rw [htop.2]; exact h
          rw [hLEV (by omega) this]; omega
      · intro h
        obtain ⟨h1, h2⟩ := hSPEC hr
        rcases (show levIdx χ w.root = χ.order ∨ levIdx χ w.root = χ.order + 1 by omega) with e | e
        · rw [e, htop.1] at h2; exact Or.inl h2
        · rw [e, htop.2] at h2; exact Or.inr h2
    by_cases h : χ.order ≤ levIdx χ w.root
    · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.1 h')]
  have hLEVR : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ (Rphi χ a) = if levIdx χ a < χ.order then levIdx χ a + 2 else levIdx χ a - χ.order := by
    intro a ha
    obtain ⟨h1, h2⟩ := hSPEC ha
    have h3 : Rphi χ a ∈ lev χ ((levIdx χ a + 2) % (χ.order + 2)) := by
      rw [← hL.2.2 _ h1]; exact ⟨a, h2, rfl⟩
    have h4 := hLEV (by have := Nat.mod_lt (levIdx χ a + 2) (show 0 < χ.order + 2 by omega); omega) h3
    rw [h4]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show levIdx χ a + 2 = (levIdx χ a - χ.order) + (χ.order + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact ROTCM.mixedAdj_zeta cs hM χ hω k (rev_omega cs χ hINV hFIX hRED) (wrap_omega cs χ hINV hFIX hRED hW0 (HXT71.altProd_mul_longest cs hM χ) hAW)
      hROOT (fun ha => (hSPEC ha).1) hABS hRX hRXV hLEVR
      (HXT70.colour_label cs χ hω hSPEC (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω)) hW0 (HXT71.longest_omega cs hω) hv hw h

/-- the vertex map of `ζ` -/
noncomputable def Zv {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : XiVtx B) : XiVtx B := if v.half then ⟨false, Rx χ v.vtx⟩ else ⟨true, v.vtx⟩

theorem Zv_false {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) : Zv χ ⟨false, v⟩ = ⟨true, v⟩ := rfl
theorem Zv_true {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) : Zv χ ⟨true, v⟩ = ⟨false, Rx χ v⟩ := rfl

theorem zmul_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zmul χ z = ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) z := rfl

theorem ray_true {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : CPFVtx B) :
    xiRay χ k ⟨true, v⟩ = zmul χ (xiRay χ k ⟨false, v⟩) := by
  have e : xiAngle χ k ⟨true, v⟩ = Real.pi / ((χ.order : ℝ) + 2) + xiAngle χ k ⟨false, v⟩ := by unfold xiAngle; simp; ring
  unfold xiRay zmul
  rw [e, Real.cos_add, Real.sin_add]
  simp only [smul_smul, ← sub_smul, ← add_smul]

theorem ray_R0 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : xiRay χ k ⟨false, Rx χ v⟩ = zmul χ (xiRay χ k ⟨true, v⟩) := by
  rw [ROTCM.ray_R cs χ k hk false hv, ray_true, zmul_eq, zmul_eq, ← ROTCM.rotL_add]
  congr 2; ring

theorem Xi_zeta (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : c.image (Zv χ) ∈ Xi cs χ ω k := by
  classical
  unfold Xi at hc ⊢
  obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
  unfold xiFacets at hf
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨hq', hadj⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq'
  have hV : ∀ {s : Finset (CPFVtx B)}, s ∈ F1.facets (cpf cs χ) → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun hs v hv =>
    cpf_face_subset_verts cs χ _ (Finset.mem_filter.1 hs).1 hv
  have hR := ROTCM.facet_R (F18.CoxFactor.mk B M W cs χ hM) h2
  refine Finset.mem_biUnion.2 ⟨(q.2.image (Rx χ)).image (XiVtx.mk false) ∪ q.1.image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨(q.2.image (Rx χ), q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hR, h1⟩, ?_⟩, rfl⟩
    intro v hv v' hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    exact adj_zeta cs hM χ hω k hk (hV h1 _ hv') (hV h2 x hx) (hadj _ hv' x hx)
  · rw [Finset.mem_powerset] at hcf ⊢
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 (hcf hv) with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy))

theorem rotL_inj (θ : ℝ) : Function.Injective (ROTCM.rotL B θ) := by
  have h : ∀ z, ROTCM.rotL B (-θ) (ROTCM.rotL B θ z) = z := fun z => by
    rw [← ROTCM.rotL_add, neg_add_cancel, ROTCM.rotL_apply]; simp
  exact Function.LeftInverse.injective h

end Zeta

theorem unitProof_FANZETA : UNIT_FANZETA := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hvx : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, v.vtx ∈ verts (cpf cs χ) := fun c hc v hv => F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hv
  have hwr : ∀ (w : W) (v : XiVtx B), xiRay χ k ⟨v.half, act cs w v.vtx⟩ = LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs w)
      (F16.CoxeterSystem.geometricRepresentation cs w) (xiRay χ k v) := fun w v => by
    simp only [xiRay, xiAngle, act, LinearMap.prodMap_apply, map_smul]
  have hconj : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), sigmaW cs 1 z = conj z := fun z => by simp [sigmaW, conj]
  have hS : ∀ v : XiVtx B, v.vtx ∈ verts (cpf cs χ) → xiRay χ k (xiT χ 1 v) = conj (xiRay χ k v) := fun v hv => by
    rw [F74.Equivar.xiRay_xiT_vtx cs χ k hk 1 v hv, hconj]
  have hTf : ∀ v : CPFVtx B, xiT χ (1 : W) ⟨false, v⟩ = ⟨false, Sx χ v⟩ := fun v => by
    have := F74.Def.act_one cs v
    simp only [xiT, Tmap, this]; rfl
  have hTt : ∀ v : CPFVtx B, xiT χ (1 : W) ⟨true, v⟩ = ⟨true, SRx χ v⟩ := fun v => by
    have := F74.Def.act_one cs v
    simp only [xiT, Tmap, this]; rfl
  have hSym : ∀ c ∈ Xi cs χ ω k, c.image (xiT χ (1 : W)) ∈ Xi cs χ ω k := fun c hc => by
    have h := F78.xiSym_glue B W M cs hM χ ω hω k hk 1
    unfold XiSymAt at h
    rw [← h]; exact Finset.mem_image_of_mem _ hc
  refine ⟨⟨fun w => ?_, ?_, ?_⟩, fun v hv => ⟨fun w => ⟨F44.Vert.act_mem_verts cs χ w hv, fun b => (hwr w ⟨b, v⟩).symm⟩,
    ⟨F47.OptApi.rx_mem_verts cs χ hv, (ray_true χ k v).symm, (ray_R0 cs χ k hk hv).symm⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact image_cones hF.2.2.1 (LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs w) (F16.CoxeterSystem.geometricRepresentation cs w))
      (Function.Injective.prodMap (F16.Glue.geometricRepresentation_apply_injective cs w) (F16.Glue.geometricRepresentation_apply_injective cs w))
      (ROTCM.liftXi (act cs w)) (fun c _ v _ => hwr w v) (fun c hc => ROTCM.Xi_act cs χ ω k w hc)
  · refine image_cones hF.2.2.1 (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2))) (rotL_inj _) (Zv χ) (fun c hc v hv => ?_) (fun c hc => Xi_zeta cs hM χ hω k hk hc)
    have h := hvx c hc v hv
    obtain ⟨b, v⟩ := v
    cases b
    · exact ray_true χ k v
    · exact ray_R0 cs χ k hk h
  · have h := image_cones hF.2.2.1 (sigmaW cs 1) (fun x y h => by
        rw [hconj, hconj] at h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext h1 (neg_injective h2)) (xiT χ 1)
      (fun c hc v hv => F74.Equivar.xiRay_xiT_vtx cs χ k hk 1 v (hvx c hc v hv)) hSym
    have e : (fun K => conj '' K) = fun K : Set ((B →₀ ℝ) × (B →₀ ℝ)) => sigmaW cs 1 '' K := by
      funext K; exact congrArg (fun f => f '' K) (funext fun z => (hconj z).symm)
    rw [e]; exact h
  · exact F52.Shared.sx_mem_verts (F18.CoxFactor.mk B M W cs χ hM) hv
  · exact F52.Shared.srx_mem_verts (F18.CoxFactor.mk B M W cs χ hM) hv
  · rw [← hTf, hS _ hv]
  · rw [← hTt, hS _ hv]

end FANZETA
