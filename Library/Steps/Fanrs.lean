/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanpairs
public import Library.Steps.Fanreal
public import Library.Steps.Fancount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANRS

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `f` is an automorphism of the complex `X`: it permutes the vertices, and a set `A` of vertices is a face if and only if its image is a face. -/
def IsAut {B : Type} (X : Finset (Finset (CPFVtx B))) (f : CPFVtx B → CPFVtx B) : Prop :=
  Set.BijOn f (verts X) (verts X) ∧ ∀ A : Finset (CPFVtx B), A ⊆ verts X → (A ∈ X ↔ A.image f ∈ X)

/-- in the library `Rx`, `Sx` and `SRx`. (1) The formulas in terms of places: for a place `x` (the
lift number `m` of a label `b`, at the time `t`) and `y` in the orbit of `l_x`, there is a place `x'` with `y` in the orbit of `l_x'` and
`R[x;y] = [x';y]`, `t' = t + 2`; one with `S₁[x;y] = [x';y]`, `t' = -t`; and one with `S₂[x;y] = [x';y]`, `t' = -t - 2`. (2) The three maps are
automorphisms of the complex. (3) They commute with `W`. (4) On the vertices, `S₁² = S₂² = 1`, `R S₂ = S₁` (so `S₂ = R⁻¹ S₁`), `R S₁ R S₁ = 1`
(so `S₁ R S₁ = R⁻¹`) and `R^(h+2) = 1`. -/
def UNIT_FANRS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ b ∈ aPos cs, ∀ (m : ℤ) (g : W), ∀ y, y = F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ b)) →
      (∃ b' ∈ aPos cs, ∃ m' : ℤ, time χ b' m' = time χ b m + 2 ∧ (∃ g', y = F16.CoxeterSystem.geometricRepresentation cs g' (lft χ m' (xv χ b'))) ∧
        Rx χ (FANPAIRS.cls b m y) = FANPAIRS.cls b' m' y) ∧
      (∃ b' ∈ aPos cs, ∃ m' : ℤ, time χ b' m' = -time χ b m ∧ (∃ g', y = F16.CoxeterSystem.geometricRepresentation cs g' (lft χ m' (xv χ b'))) ∧
        Sx χ (FANPAIRS.cls b m y) = FANPAIRS.cls b' m' y) ∧
      ∃ b' ∈ aPos cs, ∃ m' : ℤ, time χ b' m' = -time χ b m - 2 ∧ (∃ g', y = F16.CoxeterSystem.geometricRepresentation cs g' (lft χ m' (xv χ b'))) ∧
        SRx χ (FANPAIRS.cls b m y) = FANPAIRS.cls b' m' y) ∧
    (IsAut (cpf cs χ) (Rx χ) ∧ IsAut (cpf cs χ) (Sx χ) ∧ IsAut (cpf cs χ) (SRx χ)) ∧
    (∀ (w : W), ∀ v ∈ verts (cpf cs χ), Rx χ (act cs w v) = act cs w (Rx χ v) ∧ Sx χ (act cs w v) = act cs w (Sx χ v) ∧ SRx χ (act cs w v) = act cs w (SRx χ v)) ∧
    ∀ v ∈ verts (cpf cs χ), Sx χ (Sx χ v) = v ∧ SRx χ (SRx χ v) = v ∧ Rx χ (SRx χ v) = Sx χ v ∧ Rx χ (Sx χ (Rx χ (Sx χ v))) = v ∧ (Rx χ)^[χ.order + 2] v = v

end FANRS

namespace FANRS

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- two rays with angles `π p / L`, `π q / L` over real vectors agree only if `p = q + n L`, and then the vectors differ by the sign `(-1)^n` -/
theorem ray_cmp {V : Type} [AddCommGroup V] [Module ℝ V] {L : ℤ} (hL : 0 < L) {p q : ℤ} {y y' : V} (hy : y' ≠ 0)
    (h1 : Real.cos (Real.pi * p / L) • y = Real.cos (Real.pi * q / L) • y') (h2 : Real.sin (Real.pi * p / L) • y = Real.sin (Real.pi * q / L) • y') :
    ∃ n : ℤ, p = q + n * L ∧ y' = ((-1 : ℝ) ^ n) • y := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h3 : Real.sin (Real.pi * p / L - Real.pi * q / L) • y' = 0 := by
    have e : (Real.sin (Real.pi * p / L) * Real.cos (Real.pi * q / L)) • y' - (Real.cos (Real.pi * p / L) * Real.sin (Real.pi * q / L)) • y' = 0 := by
      rw [mul_smul, mul_smul, ← h1, ← h2, smul_smul, smul_smul, mul_comm, sub_self]
    rw [Real.sin_sub, sub_smul]; exact e
  have h4 : Real.sin (Real.pi * p / L - Real.pi * q / L) = 0 := (smul_eq_zero.1 h3).resolve_right hy
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h4
  have h5 : (p : ℝ) = q + n * L := by
    have := Real.pi_pos
    field_simp at hn
    linarith
  have h6 : p = q + n * L := by exact_mod_cast h5
  refine ⟨n, h6, ?_⟩
  have e : Real.pi * p / L = Real.pi * q / L + n * Real.pi := by rw [h5]; field_simp
  rw [e, Real.cos_add_int_mul_pi] at h1
  rw [e, Real.sin_add_int_mul_pi] at h2
  have hs : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← zpow_add₀ (by norm_num)]; exact (FANPAIRS.even_add_self n).neg_one_zpow
  have t1 : (Real.cos (Real.pi * q / L)) • (y' - ((-1 : ℝ) ^ n) • y) = 0 := by
    rw [smul_sub, ← h1, smul_smul, mul_comm, sub_self]
  have t2 : (Real.sin (Real.pi * q / L)) • (y' - ((-1 : ℝ) ^ n) • y) = 0 := by
    rw [smul_sub, ← h2, smul_smul, mul_comm, sub_self]
  rcases smul_eq_zero.1 t1 with h | h
  · rcases smul_eq_zero.1 t2 with h' | h'
    · have := Real.sin_sq_add_cos_sq (Real.pi * q / L)
      rw [h, h'] at this; norm_num at this
    · exact sub_eq_zero.1 h'
  · exact sub_eq_zero.1 h

theorem aut_of {B : Type} {X : Finset (Finset (CPFVtx B))} {f g : CPFVtx B → CPFVtx B} (hf : ∀ v ∈ verts X, f v ∈ verts X) (hg : ∀ v ∈ verts X, g v ∈ verts X)
    (hgf : ∀ v ∈ verts X, g (f v) = v) (hfg : ∀ v ∈ verts X, f (g v) = v) (hF : ∀ A ∈ X, A.image f ∈ X) (hG : ∀ A ∈ X, A.image g ∈ X) : IsAut X f := by
  refine ⟨⟨hf, fun v hv v' hv' h => by rw [← hgf v hv, h, hgf v' hv'], fun v hv => ⟨g v, hg v hv, hfg v hv⟩⟩, fun A hA => ⟨hF A, fun h => ?_⟩⟩
  have := hG _ h
  rwa [Finset.image_image, show A.image (g ∘ f) = A by
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr fun v hv => hgf v (hA hv)] at this

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

/-- the point `z ↦ conj z` and the rotation as maps on the rays -/
theorem ray_int (hM : IsIrreducible M) (hk : IsDecoration cs χ k) (h : Bool) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) :
    xiRay χ k ⟨h, v⟩ = (Real.cos (Real.pi * ((levIdx χ v.root + (if h then 1 else 0) : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v.pt,
      Real.sin (Real.pi * ((levIdx χ v.root + (if h then 1 else 0) : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v.pt) := by
  unfold xiRay
  rw [F79.Rays.xiAngle_of_isDecoration cs hM χ k hk h v ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1]
  cases h <;> simp

include hM hω hk in
theorem ray_inj {v v' : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hv' : v' ∈ verts (cpf cs χ)) (h : xiRay χ k ⟨false, v⟩ = xiRay χ k ⟨false, v'⟩) : v = v' := by
  by_contra hne
  exact ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.2.2.1.2 ⟨false, v⟩ ⟨false, v'⟩ hv hv' (fun h => hne (congrArg XiVtx.vtx h)) 1 one_pos (by rw [one_smul]; exact h)

theorem pt_ne {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : v.pt ≠ 0 := by
  obtain ⟨h1, g, h2⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  intro h0
  rw [h0] at h2
  have h3 : xv χ v.root = 0 := F16.Glue.geometricRepresentation_apply_injective cs g (by rw [← h2, map_zero])
  have h4 := FANCUTF.sub_gam cs χ 0 v.root
  rw [FANPAIRS.lft_zero, FANPAIRS.lft_zero, h3, FANCUTF.gam, map_zero, sub_zero] at h4
  exact F60.StabAux.ne_zero_of_mem_aPos cs h1 h4.symm

include hM hk in
/-- a map on the vertices that changes the angle to `p` keeps the point of the class and moves the place to the time of `p` -/
theorem move {f : CPFVtx B → CPFVtx B} {b : B →₀ ℝ} (hb : b ∈ aPos cs) (m : ℤ) (g : W) {h : Bool} {e p : ℤ} (he : e = 1 ∨ e = -1)
    (hf : f (FANPAIRS.cls b m (ρ g (lft χ m (xv χ b)))) ∈ verts (cpf cs χ))
    (hr : xiRay χ k ⟨h, f (FANPAIRS.cls b m (ρ g (lft χ m (xv χ b))))⟩ =
      (Real.cos (Real.pi * ((e * levIdx χ b + p + (if h then 1 else 0) : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • (FANPAIRS.cls b m (ρ g (lft χ m (xv χ b)))).pt,
        Real.sin (Real.pi * ((e * levIdx χ b + p + (if h then 1 else 0) : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • (FANPAIRS.cls b m (ρ g (lft χ m (xv χ b)))).pt)) :
    ∃ b' ∈ aPos cs, ∃ m' : ℤ, time χ b' m' = e * time χ b m + p ∧ (∃ g', ρ g (lft χ m (xv χ b)) = ρ g' (lft χ m' (xv χ b'))) ∧
      f (FANPAIRS.cls b m (ρ g (lft χ m (xv χ b)))) = FANPAIRS.cls b' m' (ρ g (lft χ m (xv χ b))) := by
  set v := FANPAIRS.cls b m (ρ g (lft χ m (xv χ b))) with hvdef
  obtain ⟨h1, g', h2⟩ := (F44.Vert.mem_verts_cpf cs χ (f v)).1 hf
  rw [ray_int cs χ hM hk h hf, Prod.mk.injEq] at hr
  obtain ⟨n, hn1, hn2⟩ := ray_cmp (L := (χ.order + 2 : ℤ)) (by positivity) (pt_ne cs χ hf) hr.1.symm hr.2.symm
  have hpt : v.pt = ((-1 : ℝ) ^ m) • ρ g (lft χ m (xv χ b)) := rfl
  have hfv : f v = FANPAIRS.cls (f v).root (e * m + n) (ρ g (lft χ m (xv χ b))) := by
    have : (f v).pt = ((-1 : ℝ) ^ (e * m + n)) • ρ g (lft χ m (xv χ b)) := by
      rw [hn2, hpt, FANPAIRS.neg1_mul]
      congr 1
      rcases he with rfl | rfl
      · congr 1; ring
      · rw [show n + m = (-1 * m + n) + (m + m) by ring, zpow_add₀ (by norm_num), (FANPAIRS.even_add_self m).neg_one_zpow, mul_one]
    unfold FANPAIRS.cls
    rw [← this]
  refine ⟨(f v).root, h1, e * m + n, ?_, ?_, hfv⟩
  · unfold time; linear_combination (-1 : ℤ) * hn1
  · have h3 : ((-1 : ℝ) ^ (e * m + n)) • ρ g (lft χ m (xv χ b)) = ρ g' (xv χ (f v).root) := by rw [← h2]; exact (congrArg CPFVtx.pt hfv).symm
    refine ⟨g' * ((χ.prod true * χ.prod false) ^ (e * m + n))⁻¹, ?_⟩
    have h4 := congrArg (fun z => ((-1 : ℝ) ^ (e * m + n)) • z) h3
    simp only [FANPAIRS.neg1_mul, (FANPAIRS.even_add_self (e * m + n)).neg_one_zpow, one_smul] at h4
    rw [h4]
    unfold lft
    rw [map_smul, ← FANFLIP.mul_ap, inv_mul_cancel_right]

end

/-- Source: Lemma 5.14 of the paper on the doubled fan and Lemma 2.12 of the paper on the geometry (the
maps R, S_1, S_2).

Hand proof: Send a vertex v of CPF(W) to its first ray in V + iV. This map is injective on the
vertices. The multiplication by zeta^2 and the complex conjugation permute the rays of the first
copy up to the step between the two copies, and R, S_1 and S_2 are the maps of the vertices that
belong to z -> zeta^2 z, z -> conj(z) and z -> zeta^(-2) conj(z). A vertex [x;y] has the ray (cos(pi
t/(h+2)) y, sin(pi t/(h+2)) y), t = t_x. If two rays of this form with angles p and q, in units of
pi/(h+2), and with vectors y, y' not 0 agree, then p = q + n (h+2) and y' = (-1)^n y. So the image
of [x;y] is [x';y] with t_x' = t+2, -t or -t-2. The relations S_1^2 = S_2^2 = 1, R S_2 = S_1, R S_1
R S_1 = 1 and R^(h+2) = 1 hold because the maps of the plane satisfy them and v is determined by its
ray. The three maps commute with W because W acts on both coordinates of a ray. The multiplication
by zeta and the conjugation map cones of the doubled fan to cones, so R and S_1 map faces to faces,
and so does S_2. Each of the maps has an inverse of this kind (S_1 and S_2 are involutions, and
R^(h+1) is the inverse of R), so they are automorphisms.

Fidelity: The place x' is given by its time and its orbit, not by its node; the node is in the other
formal statement on this lemma. The statement says R^(h+2) = 1, not that h+2 is the exact order. The
printed clauses on linked pairs and on the cones are not here. m = 1. -/
theorem unitProof_FANRS : UNIT_FANRS := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  have hZ := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2
  have hinj := fun {v v'} hv hv' h => ray_inj cs χ hM hω hk (v := v) (v' := v') hv hv' h
  have vR : ∀ v ∈ verts (cpf cs χ), Rx χ v ∈ verts (cpf cs χ) := fun v hv => (hZ v hv).2.1.1
  have vS : ∀ v ∈ verts (cpf cs χ), Sx χ v ∈ verts (cpf cs χ) := fun v hv => (hZ v hv).2.2.1
  have vT : ∀ v ∈ verts (cpf cs χ), SRx χ v ∈ verts (cpf cs χ) := fun v hv => (hZ v hv).2.2.2.1
  have rR : ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, Rx χ v⟩ = FANREAL.zpw χ 2 (xiRay χ k ⟨false, v⟩) := fun v hv => by
    rw [← (hZ v hv).2.1.2.2, ← (hZ v hv).2.1.2.1, ← FANREAL.zpw_one, ← FANREAL.zpw_add]; rfl
  have rS : ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, Sx χ v⟩ = FANZETA.conj (xiRay χ k ⟨false, v⟩) := fun v hv => ((hZ v hv).2.2.2.2.1).symm
  have conj_z : ∀ (n : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)), FANZETA.conj (FANREAL.zpw χ n z) = FANREAL.zpw χ (-n) (FANZETA.conj z) := fun n z => by
    unfold FANZETA.conj FANREAL.zpw
    simp only [Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg, sub_neg_eq_add]
    refine Prod.ext ?_ ?_
    · simp only [sub_eq_add_neg]
    · simp only [neg_add]
  have conj_conj : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), FANZETA.conj (FANZETA.conj z) = z := fun z => by simp [FANZETA.conj]
  have rT : ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, SRx χ v⟩ = FANREAL.zpw χ (-2) (FANZETA.conj (xiRay χ k ⟨false, v⟩)) := fun v hv => by
    change xiRay χ k ⟨false, Sx χ (Rx χ v)⟩ = _
    rw [rS _ (vR v hv), rR v hv, conj_z]
  have relS : ∀ v ∈ verts (cpf cs χ), Sx χ (Sx χ v) = v := fun v hv => hinj (vS _ (vS v hv)) hv (by rw [rS _ (vS v hv), rS v hv, conj_conj])
  have relT : ∀ v ∈ verts (cpf cs χ), SRx χ (SRx χ v) = v := fun v hv => hinj (vT _ (vT v hv)) hv (by
    rw [rT _ (vT v hv), rT v hv, conj_z, conj_conj, ← FANREAL.zpw_add]; exact (congrArg (fun n => FANREAL.zpw χ n _) (by norm_num)).trans (FANREAL.zpw_zero cs χ _))
  have relRT : ∀ v ∈ verts (cpf cs χ), Rx χ (SRx χ v) = Sx χ v := fun v hv => hinj (vR _ (vT v hv)) (vS v hv) (by
    rw [rR _ (vT v hv), rT v hv, ← FANREAL.zpw_add, rS v hv]; exact (congrArg (fun n => FANREAL.zpw χ n _) (by norm_num)).trans (FANREAL.zpw_zero cs χ _))
  have relRS : ∀ v ∈ verts (cpf cs χ), Rx χ (Sx χ (Rx χ (Sx χ v))) = v := fun v hv => hinj (vR _ (vS _ (vR _ (vS v hv)))) hv (by
    rw [rR _ (vS _ (vR _ (vS v hv))), rS _ (vR _ (vS v hv)), rR _ (vS v hv), rS v hv, conj_z, conj_conj, ← FANREAL.zpw_add]; exact (congrArg (fun n => FANREAL.zpw χ n _) (by norm_num)).trans (FANREAL.zpw_zero cs χ _))
  have itv : ∀ (n : ℕ), ∀ v ∈ verts (cpf cs χ), (Rx χ)^[n] v ∈ verts (cpf cs χ) ∧ xiRay χ k ⟨false, (Rx χ)^[n] v⟩ = FANREAL.zpw χ (2 * n) (xiRay χ k ⟨false, v⟩) := by
    intro n
    induction n with
    | zero => intro v hv; exact ⟨hv, by simp [FANREAL.zpw_zero]⟩
    | succ n ih =>
      intro v hv
      obtain ⟨h1, h2⟩ := ih v hv
      rw [Function.iterate_succ_apply']
      refine ⟨vR _ h1, ?_⟩
      rw [rR _ h1, h2, ← FANREAL.zpw_add]; congr 1; push_cast; ring
  have full : ∀ z, FANREAL.zpw χ (2 * ((χ.order + 2 : ℕ) : ℤ)) z = z := fun z => by
    unfold FANREAL.zpw
    have e : ((2 * ((χ.order + 2 : ℕ) : ℤ) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = 2 * Real.pi := by
      have : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp
    rw [e, Real.cos_two_pi, Real.sin_two_pi]; simp
  have relN : ∀ v ∈ verts (cpf cs χ), (Rx χ)^[χ.order + 2] v = v := fun v hv => hinj (itv _ v hv).1 hv (by rw [(itv _ v hv).2, full])
  -- faces
  have hH := F74.xi_half_faces cs χ ω k (ROTCM.u1e B W M cs hM χ ω hω k hk)
  have fR : ∀ A ∈ cpf cs χ, A.image (Rx χ) ∈ cpf cs χ := fun A hA => by
    rw [← hH false]
    have := FANZETA.Xi_zeta cs hM χ hω k hk ((hH true A).2 hA)
    rw [Finset.image_image] at this ⊢
    exact this
  have fS : ∀ A ∈ cpf cs χ, A.image (Sx χ) ∈ cpf cs χ := fun A hA => by
    rw [← hH false]
    have h := F78.xiSym_glue B W M cs hM χ ω hω k hk 1
    unfold XiSymAt at h
    have h2 := Finset.mem_image_of_mem (Finset.image (xiT χ (1 : W))) ((hH false A).2 hA)
    rw [h, Finset.image_image] at h2
    rw [Finset.image_image]
    have e : (XiVtx.mk false ∘ Sx χ : CPFVtx B → XiVtx B) = xiT χ (1 : W) ∘ XiVtx.mk false := by
      funext v
      have := F74.Def.act_one cs v
      simp only [Function.comp_apply, xiT, Tmap, this]; rfl
    rw [e]; exact h2
  have fT : ∀ A ∈ cpf cs χ, A.image (SRx χ) ∈ cpf cs χ := fun A hA => by
    have := fS _ (fR A hA)
    rwa [Finset.image_image] at this
  have fN : ∀ n, ∀ A ∈ cpf cs χ, A.image ((Rx χ)^[n]) ∈ cpf cs χ := by
    intro n
    induction n with
    | zero => intro A hA; simpa using hA
    | succ n ih => intro A hA; rw [Function.iterate_succ', ← Finset.image_image]; exact fR _ (ih A hA)
  -- the action
  have aR : ∀ (w : W), ∀ v ∈ verts (cpf cs χ), Rx χ (act cs w v) = act cs w (Rx χ v) := fun w v hv => by
    have h1 := ((hZ v hv).1 w).1
    refine hinj (vR _ h1) ((hZ _ (vR v hv)).1 w).1 ?_
    rw [rR _ h1, ← ((hZ v hv).1 w).2, ← ((hZ _ (vR v hv)).1 w).2, rR v hv]
    simp only [FANREAL.zpw, FANZETA.wmul, map_add, map_sub, map_smul]
  have aS : ∀ (w : W), ∀ v ∈ verts (cpf cs χ), Sx χ (act cs w v) = act cs w (Sx χ v) := fun w v hv => by
    have h1 := ((hZ v hv).1 w).1
    refine hinj (vS _ h1) ((hZ _ (vS v hv)).1 w).1 ?_
    rw [rS _ h1, ← ((hZ v hv).1 w).2, ← ((hZ _ (vS v hv)).1 w).2, rS v hv]
    simp only [FANZETA.conj, FANZETA.wmul, map_neg]
  refine ⟨fun b hb m g y hy => ?_, ⟨?_, aut_of vS vS relS relS fS fS, aut_of vT vT relT relT fT fT⟩, fun w v hv => ⟨aR w v hv, aS w v hv, ?_⟩,
    fun v hv => ⟨relS v hv, relT v hv, relRT v hv, relRS v hv, relN v hv⟩⟩
  · subst hy
    have hv : FANPAIRS.cls b m (F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ b))) ∈ verts (cpf cs χ) :=
      ((FANPAIRS.unitProof_FANPAIRS.1 B W M cs hM χ).2.1.1 _).2 ⟨b, hb, m, g, rfl⟩
    have hr : FANPAIRS.cls b m (F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ b))) = FANPAIRS.cls b m (F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ b))) := rfl
    have hLne : (((χ.order + 2 : ℤ) : ℝ)) ≠ 0 := by positivity
    have key : ∀ (p q : ℤ) (v : B →₀ ℝ), FANREAL.zpw χ p (Real.cos (Real.pi * (q : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v, Real.sin (Real.pi * (q : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v) =
        (Real.cos (Real.pi * ((q + p : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v, Real.sin (Real.pi * ((q + p : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v) := fun p q v => by
      have e : Real.pi * ((q + p : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ) = (p : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) + Real.pi * (q : ℝ) / ((χ.order + 2 : ℤ) : ℝ) := by
        push_cast; ring
      unfold FANREAL.zpw
      rw [e, Real.cos_add, Real.sin_add]
      simp only [smul_smul, ← sub_smul, ← add_smul]

    have ckey : ∀ (q : ℤ) (v : B →₀ ℝ), FANZETA.conj (Real.cos (Real.pi * (q : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v, Real.sin (Real.pi * (q : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v) =
        (Real.cos (Real.pi * ((-q : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v, Real.sin (Real.pi * ((-q : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) • v) := fun q v => by
      have e : Real.pi * ((-q : ℤ) : ℝ) / ((χ.order + 2 : ℤ) : ℝ) = -(Real.pi * (q : ℝ) / ((χ.order + 2 : ℤ) : ℝ)) := by push_cast; ring
      rw [e, Real.cos_neg, Real.sin_neg]; simp [FANZETA.conj]
    have h0 := ray_int cs χ hM hk false hv
    have hroot : (FANPAIRS.cls b m (F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ b)))).root = b := rfl
    rw [hroot] at h0
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨b', h1, m', h2, h3⟩ := move cs χ hM hk (f := Rx χ) hb m g (h := false) (e := 1) (p := 2) (Or.inl rfl) (vR _ hv) (by
        rw [rR _ hv, h0, key]; simp only [Bool.false_eq_true, ite_false, add_zero, one_mul])
      exact ⟨b', h1, m', by rw [h2]; ring, h3⟩
    · obtain ⟨b', h1, m', h2, h3⟩ := move cs χ hM hk (f := Sx χ) hb m g (h := false) (e := -1) (p := 0) (Or.inr rfl) (vS _ hv) (by
        rw [rS _ hv, h0, ckey]; simp only [Bool.false_eq_true, ite_false, add_zero, neg_one_mul])
      exact ⟨b', h1, m', by rw [h2]; ring, h3⟩
    · obtain ⟨b', h1, m', h2, h3⟩ := move cs χ hM hk (f := SRx χ) hb m g (h := false) (e := -1) (p := -2) (Or.inr rfl) (vT _ hv) (by
        rw [rT _ hv, h0, ckey, key]; simp only [Bool.false_eq_true, ite_false, add_zero, neg_one_mul])
      exact ⟨b', h1, m', by rw [h2]; ring, h3⟩
  · refine aut_of (g := (Rx χ)^[χ.order + 1]) vR (fun v hv => (itv _ v hv).1) (fun v hv => ?_) (fun v hv => ?_) fR (fN _)
    · rw [← Function.iterate_succ_apply]; exact relN v hv
    · rw [← Function.iterate_succ_apply' (Rx χ)]; exact relN v hv
  · change Sx χ (Rx χ (act cs w v)) = act cs w (Sx χ (Rx χ v))
    rw [aR w v hv, aS w _ (vR v hv)]

end FANRS
