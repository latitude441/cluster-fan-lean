/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Tvoc
public import Library.StepsL3s.Tdim
public import Library.StepsL3s.Stb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SNV

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `Y`: the component of `V - O` that contains `v0`; `O` is the union of the cones of the fan inside the hyperplanes of the roots of `N(q)`. -/
def Yc (Q : CoxFactor) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {v | ⇑v ∈ connectedComponentIn (HXU06.ZN Q (HXU06.Nq Q q))ᶜ ⇑v0}

/-- `VX`: the roots `d ∈ N(q)` with `ε (d, y) > 0` for all `y ∈ Y`. -/
def VX (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {d | d ∈ HXU06.Nq Q q ∧ ∀ y ∈ Yc Q q v0, 0 < epsJ F * bf Q d y}

/-- The common face of the walls `t_k = 0`, `k ∈ Z`, of the cone of the `r_k`. -/
def FaceZ (Q : CoxFactor) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (Z : Set (Fin n)) : Set (Q.B →₀ ℝ) :=
  {v | v ∈ STR.ConeR Q n r ∧ ∀ k ∈ Z, v ∈ STR.WallR Q n r k}

/-- `⟨d, c_J d'⟩ = 0` for `d, d' ∈ V`; `⟨ , ⟩` is the form `E`. -/
def N1 (Q : CoxFactor) (F : F16.Refl) (V : Set (Q.B →₀ ℝ)) : Prop :=
  ∀ d ∈ V, ∀ d' ∈ V, DIMC.EF Q F d (grp Q (DIMC.cJ Q F) d') = 0

/-- for every `d ∈ V` there is a combination, with positive coefficients, of a nonempty finite set `B` of roots
`b ∈ V` with `⟨b, g⟩ = 0` for all roots `g` of `Φ_G` orthogonal to `A`, whose values on `A` are not larger than those of `d` (for `B = {d'}` and the coefficient `1`: one
root `d'`). -/
def N2 (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (V A : Set (Q.B →₀ ℝ)) : Prop :=
  ∀ d ∈ V, ∃ (B : Finset (Q.B →₀ ℝ)) (c : (Q.B →₀ ℝ) → ℝ), B.Nonempty ∧ (∀ b ∈ B, b ∈ V ∧ 0 < c b ∧
    ∀ g ∈ RSD.PhiG Q q, (∀ z ∈ A, bf Q g z = 0) → DIMC.EF Q F b g = 0) ∧
    ∀ z ∈ A, epsJ F * ∑ b ∈ B, c b * bf Q b z ≤ epsJ F * bf Q d z

/-- `X` is the set of the points of the cone at which all roots of `V` are positive (up to `ε`). -/
def N4 (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ) (V : Set (Q.B →₀ ℝ)) : Prop :=
  ∀ v, v ∈ STR.Xc Q q n r v0 ↔ v ∈ STR.ConeR Q n r ∧ ∀ d ∈ V, 0 < epsJ F * bf Q d v

def HasCore (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ) : Prop :=
  ∃ VV : Finset (Q.B →₀ ℝ), (↑VV : Set (Q.B →₀ ℝ)) ⊆ VX Q F q v0 ∧ N4 Q F q n r v0 ↑VV ∧ N1 Q F ↑VV ∧
    ∀ Z : Set (Fin n), (∀ k ∈ Z, ∃ v ∈ STR.Xc Q q n r v0, v ∈ STR.WallR Q n r k) → N2 Q F q ↑VV (FaceZ Q n r Z)

def CoreAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ), STR.Setting Q F q w n r v0 → HasCore Q F q n r v0

def SNM_A : Prop := ∀ Q : CoxFactor, CoreAt Q → STR.StarAt Q

/-- finite sets of roots of `N(q)`, and `Y` is the set of the `y` with `ε (d, y) > 0` for `d ∈ P` and `ε (d, y) < 0` for `d ∈ M`. -/
def Pres (Q : CoxFactor) (F : F16.Refl) (q v0 : Q.B →₀ ℝ) (P M : Finset (Q.B →₀ ℝ)) : Prop :=
  (∀ d ∈ P, d ∈ HXU06.Nq Q q) ∧ (∀ d ∈ M, d ∈ HXU06.Nq Q q) ∧
    Yc Q q v0 = {y | (∀ d ∈ P, 0 < epsJ F * bf Q d y) ∧ ∀ d ∈ M, epsJ F * bf Q d y < 0}

def NFO_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ), STR.Setting Q F q w n r v0 →
    ∀ P M : Finset (Q.B →₀ ℝ), Pres Q F q v0 P M → N4 Q F q n r v0 ↑P

/-- `Y` has a presentation. -/
def NFO_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G) (n : ℕ) (r : Fin n → (Q.B →₀ ℝ)) (v0 : Q.B →₀ ℝ), STR.Setting Q F q w n r v0 →
    ∃ P M, Pres Q F q v0 P M

end SNV

namespace NFO

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_NFO : Prop := RSD.RSD_2 → WAL.WAL_A → WAL.WAL_B → FRC.FRC_A → FRC.FRC_B → CVX.CVX_A → SNV.NFO_A ∧ SNV.NFO_B

end NFO

namespace HXNFOAux

section Halfspaces

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma dense_off_kernel (a : E →ₗ[ℝ] ℝ) (ha : a ≠ 0) :
    Dense {x | a x ≠ 0} := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  intro x
  by_cases hx : a x = 0
  · apply closure_mono (s := openSegment ℝ x v) _ (segment_subset_closure_openSegment
        (left_mem_segment ℝ x v))
    rintro _ ⟨s, t, _, ht, _, rfl⟩
    simpa [hx, smul_eq_mul] using mul_ne_zero ht.ne' hv
  · exact subset_closure hx

/-- A hyperplane meeting an open convex set cannot contain a whole local patch of
its frontier. In a ball where the frontier lies in that hyperplane, join a nearby
interior point on the hyperplane to each point of the ball off the hyperplane. -/
lemma frontier_not_locally_in_kernel {Y : Set E} (ho : IsOpen Y) (hc : Convex ℝ Y)
    (a : E →ₗ[ℝ] ℝ) (ha : a ≠ 0) {c z : E} (hcY : c ∈ Y) (hac : a c = 0)
    (hz : z ∈ frontier Y) {r : ℝ} (hr : 0 < r)
    (hwall : ∀ w ∈ Metric.ball z r, w ∈ frontier Y → a w = 0) : False := by
  have hzb := Metric.mem_ball_self hr (x := z)
  have haz := hwall z hzb hz
  have hcz : z ∈ closure (openSegment ℝ c z) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ c z)
  obtain ⟨p, hpb, hpseg⟩ := mem_closure_iff.mp hcz _ Metric.isOpen_ball hzb
  have hpY : p ∈ Y := by
    rw [← ho.interior_eq]
    exact hc.openSegment_interior_closure_subset_interior (ho.interior_eq.symm ▸ hcY)
      (frontier_subset_closure hz) hpseg
  have hap : a p = 0 := by
    obtain ⟨s, t, _, _, _, rfl⟩ := hpseg
    simp [hac, haz]
  have hoff : Metric.ball z r ∩ {x | a x ≠ 0} ⊆ Y := by
    rintro x ⟨hxb, hax⟩
    have hs : segment ℝ p x ⊆ Y := by
      apply (convex_segment (𝕜 := ℝ) p x).isPreconnected.subset_of_closure_inter_subset ho
        ⟨p, left_mem_segment ℝ p x, hpY⟩
      rintro w ⟨hwcl, hwseg⟩
      by_contra hw
      have hwf : w ∈ frontier Y := ⟨hwcl, fun hi ↦ hw (interior_subset hi)⟩
      have haw := hwall w ((convex_ball z r).segment_subset hpb hxb hwseg) hwf
      obtain ⟨s, t, _, _, hst, rfl⟩ := hwseg
      simp only [map_add, map_smul, hap, smul_eq_mul, mul_zero, zero_add] at haw
      have ht := (mul_eq_zero.mp haw).resolve_right hax
      subst t
      simp only [add_zero] at hst
      apply hw
      simpa [hst] using hpY
    exact hs (right_mem_segment ℝ p x)
  have hbcl : Metric.ball z r ⊆ closure Y := fun x hx ↦
    closure_mono hoff (Metric.isOpen_ball.inter_closure ⟨hx, dense_off_kernel a ha x⟩)
  have hzi := (Metric.isOpen_ball.subset_interior_iff.mpr hbcl) hzb
  rw [hc.interior_closure_eq_interior_of_nonempty_interior
    (ho.interior_eq.symm ▸ (show Y.Nonempty from ⟨c, hcY⟩))] at hzi
  exact hz.2 hzi

variable [FiniteDimensional ℝ E]

/-- Discard hyperplanes that meet the component, preserving the finite frontier cover. -/
lemma exists_avoiding_cover {Y : Set E} (ho : IsOpen Y) (hc : Convex ℝ Y)
    (A : Finset (E →ₗ[ℝ] ℝ)) (hn : ∀ a ∈ A, a ≠ 0)
    (hcover : ∀ z ∈ frontier Y, ∃ a ∈ A, a z = 0) :
    ∃ B ⊆ A, (∀ a ∈ B, ∀ x ∈ Y, a x ≠ 0) ∧
      ∀ z ∈ frontier Y, ∃ a ∈ B, a z = 0 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∀ a ∈ A, ∀ x ∈ Y, a x ≠ 0
    · exact ⟨A, Finset.Subset.rfl, h, hcover⟩
    push Not at h
    obtain ⟨a, ha, c, hcY, hac⟩ := h
    have hrem : ∀ z ∈ frontier Y, ∃ b ∈ A.erase a, b z = 0 := by
      intro z hz
      by_contra! hbad
      let U : Set E := ⋂ b ∈ A.erase a, {x | b x ≠ 0}
      have hU : IsOpen U := isOpen_biInter_finset fun b _ ↦
        isOpen_ne_fun b.continuous_of_finiteDimensional continuous_const
      have hzU : z ∈ U := by simpa [U] using hbad
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
      apply frontier_not_locally_in_kernel ho hc a (hn a ha) hcY hac hz hr
      intro w hwb hw
      obtain ⟨b, hb, hbw⟩ := hcover w hw
      by_cases he : b = a
      · simpa [he] using hbw
      · have hwU := hball hwb
        have hne : ∀ d ∈ A.erase a, d w ≠ 0 := by simpa [U] using hwU
        exact (hne b (Finset.mem_erase.mpr ⟨he, hb⟩) hbw).elim
    obtain ⟨B, hB, havoids, hcov⟩ := ih (A.erase a) (Finset.erase_ssubset ha)
      (fun b hb ↦ hn b (Finset.mem_of_mem_erase hb)) hrem
    exact ⟨B, fun b hb ↦ Finset.mem_of_mem_erase (hB hb), havoids, hcov⟩

theorem halfspaces (A : Finset (E →ₗ[ℝ] ℝ)) (Z : Set E)
    (hn : ∀ a ∈ A, a ≠ 0) (hZ : IsClosed Z) (hZA : ∀ y ∈ Z, ∃ a ∈ A, a y = 0)
    (y0 : E) (hy0 : y0 ∉ Z) (hc : Convex ℝ (connectedComponentIn Zᶜ y0)) :
    ∃ Ls : Finset (E →ₗ[ℝ] ℝ), (∀ l ∈ Ls, l ∈ A ∨ -l ∈ A) ∧
      connectedComponentIn Zᶜ y0 = {y | ∀ l ∈ Ls, 0 < l y} := by
  classical
  let Y := connectedComponentIn Zᶜ y0
  have hy : y0 ∈ Y := mem_connectedComponentIn hy0
  have ho : IsOpen Y := hZ.isOpen_compl.connectedComponentIn
  have hpre : IsPreconnected Y := isPreconnected_connectedComponentIn
  have hcover : ∀ z ∈ frontier Y, ∃ a ∈ A, a z = 0 := by
    intro z hz
    apply hZA
    by_contra hout
    have hi : IsPreconnected (insert z Y) :=
      hpre.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset (frontier_subset_closure hz) subset_closure)
    have hsub : insert z Y ⊆ Zᶜ :=
      Set.insert_subset hout (connectedComponentIn_subset _ _)
    have hzY : z ∈ Y := hi.subset_connectedComponentIn (Set.mem_insert_of_mem _ hy) hsub
      (Set.mem_insert _ _)
    exact hz.2 (ho.interior_eq.symm ▸ hzY)
  obtain ⟨B, hBA, havoid, hcov⟩ := exists_avoiding_cover ho hc A hn hcover
  let Ls := (B ∪ B.image Neg.neg).filter (fun l ↦ ∀ x ∈ Y, 0 < l x)
  refine ⟨Ls, ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro l hl
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hl).1 with h | h
    · exact Or.inl (hBA h)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (by simpa using hBA ha)
  · intro x hx l hl
    exact (Finset.mem_filter.mp hl).2 x hx
  · let H : Set E := {x | ∀ l ∈ Ls, 0 < l x}
    have hH : Convex ℝ H := by
      intro x hx y hy s t hs ht hst l hl
      exact convex_halfSpace_gt l.isLinear 0 (hx l hl) (hy l hl) hs ht hst
    apply hH.isPreconnected.subset_of_closure_inter_subset ho
      ⟨y0, fun l hl ↦ (Finset.mem_filter.mp hl).2 _ hy, hy⟩
    rintro z ⟨hzcl, hzH⟩
    by_contra hz
    obtain ⟨a, ha, haz⟩ := hcov z ⟨hzcl, fun hi ↦ hz (interior_subset hi)⟩
    rcases hpre.mapsTo_Ioi_or_Iio a.continuous_of_finiteDimensional.continuousOn
        (havoid a ha) with hpos | hneg
    · have hmem : a ∈ Ls := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ ha, fun _ hx ↦ hpos hx⟩
      exact (ne_of_gt (hzH a hmem)) haz
    · have hmem : -a ∈ Ls := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha),
          fun x hx ↦ show 0 < -(a x) from neg_pos.mpr (hneg hx : a x < 0)⟩
      simpa [haz] using hzH (-a) hmem

end Halfspaces

open F1 F16 F18 HXT486 HXRF HXU06 HXU06.U06dAux STR
open Set

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor)
local notation "V" => (Q.B →₀ ℝ)
local notation "E" => (Q.B → ℝ)

theorem zn_closed (Q : CoxFactor) (N : Set (Q.B →₀ ℝ)) : IsClosed (ZN Q N) := by
  have h : (U06dAux.lamHomeo Q).toHomeomorph ⁻¹' ZN Q N = U06dAux.Bad Q N :=
    Set.ext fun x => (U06dAux.bad_iff Q N x).symm
  rw [← (U06dAux.lamHomeo Q).toHomeomorph.isClosed_preimage, h]
  exact U06dAux.bad_closed Q N

theorem actCol_q0 {F : F16.Refl} {q : Q.B →₀ ℝ} (h : FRC.QJ0 Q F q) : actCol Q (jcol F) q = q := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
  rw [F44.Bridge.prod_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hh := h i ((colorJ Q F i).mpr (Finset.mem_filter.mp hi).2)
  change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) q = 0 at hh
  simp [hh]

theorem Nq_stable0 {F : F16.Refl} {q r : Q.B →₀ ℝ} (hq : FRC.QJ0 Q F q) (hr : r ∈ Nq Q q) :
    actCol Q (jcol F) r ∈ Nq Q q := by
  refine ⟨F20.TauApi.prod_mem_positiveRoots Q.cs (F20.Glue.ofF16 Q.chi) _ _ hr.1 ?_, ?_⟩
  · intro j hj eq
    have hz := hq j ((colorJ Q F j).mpr hj)
    exact hr.2.ne (eq ▸ hz)
  · have hi : gf Q (actCol Q (jcol F) r) (actCol Q (jcol F) q) = gf Q r q :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs _ r q
    rw [actCol_q0 Q hq] at hi
    exact hi.trans_lt hr.2

section Rotation
variable (F : F16.Refl)

theorem bad_sigma0 {q : Q.B →₀ ℝ} (hq : FRC.QJ0 Q F q) {x : Q.B → ℝ}
    (hR : x ∈ sector Q F) (hx : x ∈ Bad Q (Nq Q q)) : sigmaL Q F x ∈ Bad Q (Nq Q q) := by
  classical
  obtain ⟨r,hr,T,hT,hp,t,ht,rfl⟩ := hx
  let S := T.image (kAct Q F)
  have hS := rot_support Q F hT ht hR
  have hinj : Function.Injective (kAct Q F) := F16.Glue.geometricRepresentation_apply_injective Q.cs _
  let u := fun b : Q.B →₀ ℝ => weight Q t (kAct Q F b)
  have he : kAct Q F (mix Q (fun a : T => a.val) t) = ∑ b ∈ S, u b • b := by
    rw [expand, map_sum, Finset.sum_image hinj.injOn]
    simp only [u,map_smul,actCol_twice,kAct]
  rw [sigma_coe,he]
  apply mem_bad_of_sum Q (Nq_stable0 Q hq hr) hS
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    change gf Q (actCol Q (jcol F) r) (lam Q (actCol Q (!(jcol F)) a)) = 0
    rw [lam_actCol, map_neg]
    have hi : gf Q (actCol Q (jcol F) r) (actCol Q (jcol F) (lam Q a)) = gf Q r (lam Q a) :=
      F16.Glue.geometricForm_geometricRepresentation Q.cs _ _ _
    rw [hi, hp a ha, neg_zero]
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa [u, kAct, actCol_twice, weight,ha] using (ht ⟨a,ha⟩).le

end Rotation

theorem class_neg (F : Refl) {v : V} (hv : v ∈ FRC.C0v Q F) :
    grp Q (Q.chi.prod (jcol F)) v = -v := by
  obtain ⟨t,_,h,rfl⟩ := hv
  rw [map_smul,map_sum,← smul_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : InJ Q F j
  · have col := (U06dAux.colorJ Q F j).mp hj
    rw [map_smul,← col,U09b2Aux.own_colour_neg,smul_neg]
  · simp [h j hj]

theorem eval_coe (r v : V) : rootForm Q r (⇑v : Q.B → ℝ) = bf Q r v := by
  change gf Q r ((U06dAux.toPi Q).symm ((U06dAux.toPi Q) v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl
noncomputable def form (F : Refl) (d : V) : E →ₗ[ℝ] ℝ := epsJ F • rootForm Q d

@[simp] theorem form_coe (F : Refl) (d v : V) :
    form Q F d (toPi Q v) = epsJ F * bf Q d v := by
  exact congrArg (epsJ F * ·) (eval_coe Q d v)

theorem form_shift_neg (F : Refl) {d q : V} (hd : d ∈ Nq Q q) :
    form Q F d (epsJ F • toPi Q q) < 0 := by
  rw [map_smul, form_coe, smul_eq_mul]
  have h : bf Q d q < 0 := hd.2
  cases F <;> simpa [epsJ] using h

theorem new_iff_out (wa : WAL.WAL_A) (fa : FRC.FRC_A) (F : Refl) (q v : V)
    (hv : v ∈ FRC.C0v Q F) : NewV Q q v ↔ (toPi Q v) ∉ ZN Q (Nq Q q) := by
  obtain ⟨T, hc, _⟩ := (((fa Q F).1 v hv).1)
  obtain ⟨hT, t, ht, he⟩ := hc
  have hmin := ((((fa Q F).1 v hv).2 T ⟨hT,t,ht,he⟩).2)
  have hs : IsS Q T v := ⟨hT.1, ⟨t, fun b hb => (ht b hb).le, he⟩, hmin⟩
  have wall (d : V) (hd : d ∈ Nq Q q) :
      WAL.Perp Q T d ↔ toPi Q v ∈ SigmaT Q d := by
    obtain ⟨ew, ew'⟩ := wa Q F d hd.1
    rw [ew, he]
    exact ew' T hT.1 t ht
  constructor
  · rintro ⟨S,hS,hn⟩ ⟨d,hd,hw⟩
    have eq := Finset.Subset.antisymm (hS.2.2 T hs.1 hs.2.1) (hs.2.2 S hS.1 hS.2.1)
    subst S
    exact hn d hd ((wall d hd).mpr hw)
  · intro hout
    exact ⟨T, hs, fun d hd hp => hout ⟨d, hd, (wall d hd).mp hp⟩⟩

theorem exists_presentation (wa : WAL.WAL_A) (fa : FRC.FRC_A) (cv : CVX.CVX_A) : SNV.NFO_B := by
  classical
  intro Q F q w n r v0 setting
  obtain ⟨_, _, _, chart, hk, hn, _⟩ := setting
  have hv := (new_iff_out Q wa fa F q v0 (chart.2.1 hk)).mp hn
  let D := (aPos Q.cs).filter (· ∈ Nq Q q)
  have hD (d : Q.B →₀ ℝ) : d ∈ D ↔ d ∈ Nq Q q :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
      Finset.mem_filter.mpr ⟨(F16.mem_aPos Q.cs d).mpr (Or.inl h.1),h⟩⟩
  let A := D.image (form Q F)
  have hA : ∀ l ∈ A, l ≠ 0 := by
    rintro l hl he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hl
    have h := form_shift_neg Q F ((hD d).mp hd)
    rw [he] at h
    exact lt_irrefl _ h
  have hcover : ∀ y ∈ ZN Q (Nq Q q), ∃ l ∈ A, l y = 0 := by
    rintro y ⟨d,hd,hwall⟩
    refine ⟨_, Finset.mem_image_of_mem _ ((hD d).mpr hd), ?_⟩
    rw [(wa Q F d hd.1).1] at hwall
    change epsJ F * rootForm Q d y = 0
    rw [hwall.1, mul_zero]
  obtain ⟨L,hL,hY⟩ := halfspaces A _ hA (zn_closed Q _) hcover _ hv (cv Q q _ hv).2
  let P := D.filter (fun d => form Q F d ∈ L)
  let M := D.filter (fun d => -(form Q F d) ∈ L)
  refine ⟨P,M,fun d hd => (hD d).mp (Finset.mem_filter.mp hd).1,
    fun d hd => (hD d).mp (Finset.mem_filter.mp hd).1, ?_⟩
  ext y
  change (toPi Q y ∈ connectedComponentIn (ZN Q (Nq Q q))ᶜ (toPi Q v0)) ↔ _
  rw [hY]
  constructor
  · intro hy
    constructor
    · intro d hd
      exact (form_coe Q F d y) ▸ hy _ (Finset.mem_filter.mp hd).2
    · intro d hd
      have h := hy _ (Finset.mem_filter.mp hd).2
      change 0 < -(form Q F d (toPi Q y)) at h
      simpa using neg_pos.mp h
  · rintro ⟨hp,hm⟩ l hl
    rcases hL l hl with hlA | hlA
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hlA
      rw [form_coe]
      exact hp _ (Finset.mem_filter.mpr ⟨hd,hl⟩)
    · obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hlA
      have e : l = -(form Q F d) := by simp [he]
      rw [e] at hl ⊢
      change 0 < -(form Q F d (toPi Q y))
      rw [neg_pos,form_coe]
      exact hm _ (Finset.mem_filter.mpr ⟨hd,hl⟩)

/-- The sector where the rotation of labels is linear, in fan coordinates. -/
noncomputable def fanSector (F : Refl) : Set E := (lamHomeo Q).symm ⁻¹' sector Q F

noncomputable def mirror (F : Refl) : E →ₗ[ℝ] E :=
  (lamHomeo Q).toLinearEquiv.toLinearMap.comp ((sigmaL Q F).comp
    (lamHomeo Q).symm.toLinearEquiv.toLinearMap)

theorem mirror_lam (F : Refl) (x : E) :
    mirror Q F (lamHomeo Q x) = lamHomeo Q (sigmaL Q F x) := by
  change lamHomeo Q (sigmaL Q F ((lamHomeo Q).symm (lamHomeo Q x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem mirror_coe (F : Refl) (v : V) :
    mirror Q F (toPi Q v) = toPi Q (-actCol Q (jcol F) v) := by
  obtain ⟨a,rfl⟩ := (lamE Q).surjective v
  change mirror Q F (⇑(lam Q a)) = _
  rw [← lamHomeo_coe, mirror_lam, sigma_coe, lamHomeo_coe, lam_actCol]
  rfl

theorem sector_c0 (fa : FRC.FRC_A) (F : Refl) {v : V} (hv : v ∈ FRC.C0v Q F) :
    toPi Q v ∈ fanSector Q F := by
  obtain ⟨T, ⟨hT,t,ht,rfl⟩, _⟩ := (((fa Q F).1 v hv).1)
  let a : V := ∑ b ∈ T, t b • b
  have he : lamHomeo Q (toPi Q a) = toPi Q (∑ b ∈ T, t b • lam Q b) := by
    rw [show toPi Q a = ⇑a from rfl, lamHomeo_coe]
    apply congrArg DFunLike.coe
    change lamE Q (∑ b ∈ T, t b • b) = _
    simp only [map_sum, map_smul]
    rfl
  rw [← he]
  change (lamHomeo Q).symm (lamHomeo Q (toPi Q a)) ∈ sector Q F
  rw [ContinuousLinearEquiv.symm_apply_apply]
  intro j _
  change 0 ≤ (∑ b ∈ T, t b • b) j
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun b hb => mul_nonneg (ht b hb).le ((hT.2.1 b hb).1.2 j)

theorem sector_shift (F : Refl) {q : V} (hq : FRC.QJ0 Q F q) {x : E}
    (hx : x ∈ fanSector Q F) (t : ℝ) : x + t • (toPi Q q) ∈ fanSector Q F := by
  obtain ⟨a,ha⟩ := (lamE Q).surjective q
  change lam Q a = q at ha
  have hpre : (lamHomeo Q).symm (toPi Q q) = toPi Q a := by
    apply (lamHomeo Q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, show toPi Q a = ⇑a from rfl, lamHomeo_coe, ha]
    rfl
  intro j hj
  have hj0 : a j = 0 := by
    rw [← pair_lam Q a j, ha, show gf Q (simpleRoot j) q = 0 from hq j hj, mul_zero]
  change 0 ≤ (lamHomeo Q).symm (x + t • (toPi Q q)) j
  simpa only [map_add, map_smul, hpre, Pi.add_apply, Pi.smul_apply,
    show (toPi Q a) j = a j from rfl, hj0, smul_zero, add_zero] using
    (show 0 ≤ (lamHomeo Q).symm x j from hx j hj)

theorem mirror_out (F : Refl) {q : V} (hq : FRC.QJ0 Q F q) {x : E}
    (hs : x ∈ fanSector Q F) (hx : x ∉ ZN Q (Nq Q q)) :
    mirror Q F x ∉ ZN Q (Nq Q q) := by
  obtain ⟨z,rfl⟩ := (lamHomeo Q).surjective x
  change (lamHomeo Q).symm (lamHomeo Q z) ∈ sector Q F at hs
  rw [ContinuousLinearEquiv.symm_apply_apply] at hs
  rw [mirror_lam, ← bad_iff]
  intro hbad
  obtain ⟨v,rfl⟩ := (toPi Q).surjective z
  have he : sigmaL Q F (toPi Q v) = toPi Q (kAct Q F v) := sigma_coe Q F v
  have hsr : sigmaL Q F (toPi Q v) ∈ sector Q F := by
    rw [he]
    intro j hj
    change 0 ≤ kAct Q F v j
    rw [show kAct Q F v j = v j from kcoord Q F v ⟨j,hj⟩]
    exact hs j hj
  have h := bad_sigma0 Q F hq hsr hbad
  rw [he, show toPi Q (kAct Q F v) = ⇑(kAct Q F v) from rfl, sigma_coe,
    show kAct Q F (kAct Q F v) = v from actCol_twice Q _ v] at h
  exact hx ((bad_iff Q _ _).mp h)

theorem mirror_component (fa : FRC.FRC_A) (cv : CVX.CVX_A) (F : Refl) {q v0 : V}
    (hq : FRC.QJ0 Q F q) (hv0 : v0 ∈ FRC.C0v Q F) (hout : toPi Q v0 ∉ ZN Q (Nq Q q)) :
    let Y := connectedComponentIn (ZN Q (Nq Q q))ᶜ (toPi Q v0)
    ∀ x ∈ Y, x ∈ fanSector Q F → mirror Q F x ∈ Y := by
  intro Y x hx hs
  have hc := (cv Q q _ hout).2
  have hsconv : Convex ℝ (sector Q F) := by
    intro u hu v hv b c hb hc _ j hj
    exact add_nonneg (mul_nonneg hb (hu j hj)) (mul_nonneg hc (hv j hj))
  have hsc : Convex ℝ (fanSector Q F) :=
    hsconv.linear_preimage (lamHomeo Q).symm.toLinearEquiv.toLinearMap
  have him := (hc.inter hsc).isPreconnected.image (mirror Q F)
      (mirror Q F).continuous_of_finiteDimensional.continuousOn
  apply him.subset_connectedComponentIn _ _ ⟨x,⟨hx,hs⟩,rfl⟩
  · refine ⟨toPi Q v0, ⟨mem_connectedComponentIn hout,sector_c0 Q fa F hv0⟩,?_⟩
    rw [mirror_coe, show actCol Q (jcol F) v0 = -v0 from class_neg Q F hv0,neg_neg]
  · rintro _ ⟨u,⟨hu,hR⟩,rfl⟩
    exact mirror_out Q F hq hR (connectedComponentIn_subset _ _ hu)

theorem cone_convex (n : ℕ) (r : Fin n → V) : Convex ℝ (ConeR Q n r) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ b c hb hc _
  refine ⟨fun k => b * t k + c * u k, fun k => add_nonneg (mul_nonneg hb (ht k)) (mul_nonneg hc (hu k)), ?_⟩
  simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]

theorem pres_pi (F : Refl) {q v0 : V} {P M : Finset V} (hp : SNV.Pres Q F q v0 P M)
    (x : E) : x ∈ connectedComponentIn (ZN Q (Nq Q q))ᶜ (toPi Q v0) ↔
    (∀ d ∈ P, 0 < form Q F d x) ∧ ∀ d ∈ M, form Q F d x < 0 := by
  obtain ⟨v,rfl⟩ := (toPi Q).surjective x
  change v ∈ SNV.Yc Q q v0 ↔ _
  rw [hp.2.2]
  simp only [Set.mem_ofPred_eq,form_coe]

theorem positive_part (wa : WAL.WAL_A) (fa : FRC.FRC_A) (cv : CVX.CVX_A) : SNV.NFO_A := by
  classical
  intro Q F q w n r v0 setting P M pres v
  obtain ⟨hq, _, _, chart, hK0, hn0, _⟩ := setting
  let Z := ZN Q (Nq Q q)
  let Y := connectedComponentIn Zᶜ (toPi Q v0)
  let K := (toPi Q) '' ConeR Q n r
  let Pos : Set (Q.B → ℝ) := {x | ∀ d ∈ P, 0 < form Q F d x}
  have memY (x : Q.B → ℝ) : x ∈ Y ↔ x ∈ Pos ∧ ∀ d ∈ M, form Q F d x < 0 :=
    pres_pi Q F pres x
  have hK (z : Q.B →₀ ℝ) : toPi Q z ∈ K ↔ z ∈ ConeR Q n r := by
    exact (toPi Q).injective.mem_set_image
  have hnK : NewK Q q n r = K ∩ Zᶜ := by
    ext x
    obtain ⟨z,rfl⟩ := (toPi Q).surjective x
    constructor
    · rintro ⟨u,he,hu,hn⟩
      have e : u = z := (toPi Q).injective he
      subst u
      exact ⟨(hK z).mpr hu,(new_iff_out Q wa fa F q z (chart.2.1 hu)).mp hn⟩
    · rintro ⟨hz,ho⟩
      have hk := (hK z).mp hz
      exact ⟨z,rfl,hk,(new_iff_out Q wa fa F q z (chart.2.1 hk)).mpr ho⟩
  have hv0 := chart.2.1 hK0
  have ho0 := (new_iff_out Q wa fa F q v0 hv0).mp hn0
  have h0 : toPi Q v0 ∈ Y := mem_connectedComponentIn ho0
  have h0K := (hK v0).mpr hK0
  have h0P := ((memY _).mp h0).1
  have hKY : Convex ℝ K := (cone_convex Q n r).linear_image (toPi Q).toLinearMap
  have yo : IsOpen Y := (cv Q q _ ho0).1
  have yc : Convex ℝ Y := (cv Q q _ ho0).2
  have hpos : IsOpen Pos := by
    have eqn : Pos = ⋂ d ∈ P, {x | 0 < form Q F d x} := by ext; simp [Pos]
    rw [eqn]
    exact isOpen_biInter_finset fun d _ => isOpen_lt continuous_const (form Q F d).continuous_of_finiteDimensional
  have hpc : Convex ℝ Pos := by
    intro a ha b hb s t hs ht hst d hd
    exact convex_halfSpace_gt (form Q F d).isLinear 0 (ha d hd) (hb d hd) hs ht hst
  have hsub : K ∩ Pos ⊆ Y := by
    apply (hKY.inter hpc).isPreconnected.subset_of_closure_inter_subset yo
      ⟨_, ⟨h0K,h0P⟩,h0⟩
    rintro x ⟨hxcl,⟨⟨p,hp,rfl⟩,hposp⟩⟩
    let x := toPi Q p
    let u := epsJ F • toPi Q q
    have hdir (d : Q.B →₀ ℝ) (hd : d ∈ M) : form Q F d u < 0 :=
      form_shift_neg Q F (pres.2.1 d hd)
    have hweak (d : Q.B →₀ ℝ) (hd : d ∈ M) : form Q F d x ≤ 0 := by
      exact closure_minimal (t := {y | form Q F d y ≤ 0})
        (fun y hy => (((memY y).mp hy).2 d hd).le)
        (isClosed_le (form Q F d).continuous_of_finiteDimensional continuous_const) hxcl
    have hcont : Continuous (fun t : ℝ => x + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnear : {t : ℝ | x + t • u ∈ Pos} ∈ nhds 0 :=
      (hpos.preimage hcont).mem_nhds (by simpa [x] using hposp)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
    let s := δ / 2
    have hs : 0 < s := half_pos hδ
    have hsP : x + s • u ∈ Pos := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
      exact half_lt_self hδ)
    have hplus : x + s • u ∈ Y := (memY _).mpr ⟨hsP,fun d hd => by
      rw [map_add,map_smul,smul_eq_mul]
      exact add_neg_of_nonpos_of_neg (hweak d hd) (mul_neg_of_pos_of_neg hs (hdir d hd))⟩
    have hcp := chart.2.1 hp
    have hsct : x + s • u ∈ fanSector Q F := by
      dsimp only [u]
      rw [smul_smul]
      exact sector_shift Q F hq (sector_c0 Q fa F hcp) _
    have hminus := mirror_component Q fa cv F hq hv0 ho0 _ hplus hsct
    have hfx : mirror Q F x = x := by
      rw [show x = toPi Q p from rfl, mirror_coe,
        show actCol Q (jcol F) p = -p from class_neg Q F hcp,neg_neg]
    have hfu : mirror Q F u = -u := by
      dsimp only [u]
      rw [map_smul,mirror_coe,actCol_q0 Q hq,map_neg,smul_neg]
    rw [map_add,map_smul,hfx,hfu] at hminus
    have hmid := yc hplus hminus (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    have he : (1/2:ℝ) • (x + s • u) + (1/2:ℝ) • (x + s • -u) = x := by module
    rwa [he] at hmid
  change toPi Q v ∈ connectedComponentIn (NewK Q q n r) (toPi Q v0) ↔ _
  rw [hnK]
  constructor
  · intro hx
    have hkv := (connectedComponentIn_subset _ _ hx).1
    have hy : toPi Q v ∈ Y :=
      (isPreconnected_connectedComponentIn (F := K ∩ Zᶜ) (x := toPi Q v0)).subset_connectedComponentIn
        (mem_connectedComponentIn ⟨h0K,ho0⟩) (fun _ h => (connectedComponentIn_subset _ _ h).2) hx
    exact ⟨(hK v).mp hkv,fun d hd => (form_coe Q F d v) ▸ ((memY _).mp hy).1 d hd⟩
  · rintro ⟨hv,hp⟩
    have hnew : K ∩ Pos ⊆ K ∩ Zᶜ := fun _ hx =>
      ⟨hx.1,connectedComponentIn_subset _ _ (hsub hx)⟩
    apply (hKY.inter hpc).isPreconnected.subset_connectedComponentIn ⟨h0K,h0P⟩ hnew
    exact ⟨(hK v).mpr hv,fun d hd => (form_coe Q F d v).symm ▸ hp d hd⟩

end HXNFOAux

theorem NFO.unitProof_NFO : NFO.UNIT_NFO := by
  intro _ walls _ faces _ convex
  exact ⟨HXNFOAux.positive_part walls faces convex, HXNFOAux.exists_presentation walls faces convex⟩
