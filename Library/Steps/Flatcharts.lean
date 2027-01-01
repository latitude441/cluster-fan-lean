/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fliso3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemmas B.4 and B.5: the flat charts and the charts of the cluster stability space

Source: the paper on the geometry of the doubled cluster fan, Appendix B. The definitions of `St(P)`, of the chart `Q^P` (formula (B.1)) and of a flat chart are those of the text. The existence and the uniqueness of the flat chart are proved here (`flat_ex`, `flat_eq`). The hand
proofs and the comparison with the text are in the comments of the theorems `compare` (Lemma B.4) and `pi_cover` (Lemma B.5).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter

namespace APPB
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP FLISO3
open FANCHAR (Lists lft time mem_ap)
open JOIN68 (labFun IsPi)

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- `St(P)` for the facet `P = [C, g]_0`: the union of the maximal cones `τ(C, D, g)` over all clusters `D`. The list `c` is `C`, the list `b` is `D`; the point has the coefficients `y` on the first copy and `x` on the second copy. -/
def St (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : B → B →₀ ℝ) (g : W) : Set (VC cs) :=
  {u | ∃ (b : B → B →₀ ℝ) (r : W) (y x : B → ℝ), Lists χ b ∧ IsTrans χ c b r ∧ (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ x j) ∧ u = toVC cs (CLSTAB.act cs g (pt cs χ k c b r y x))}

variable {cs χ}

/-- formula (B.1): `Q^P(z) = ψ|_C + i q_C(φ)`, `(φ, ψ) = Π(z)`, for a facet `P` over the cluster `C` with the list `c` -/
noncomputable def QP (P : VC cs → TT χ × TT χ) {c : B → B →₀ ℝ} (hc : Lists χ c) (u : VC cs) : B → ℂ :=
  fun i => ((P u).2.1 (CLHALF.lab hc i) : ℂ) + Complex.I * (q χ c (P u).1.1 i : ℂ)

/-- `Q` is a flat chart at `u₀` that belongs to the facet `P_* = [C, g]_0`: near `u₀` it is continuous, `Q = Q^(P_*)` on `St(P_*)`, and for each facet `P` at `u₀` there is a real invertible matrix `T_P` with `Q = T_P Q^P` on `St(P)`. -/
def IsFlatChart (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (P : VC cs → TT χ × TT χ) (u₀ : VC cs) {c : B → B →₀ ℝ} (hc : Lists χ c) (g : W) (Q : VC cs → B → ℂ) : Prop :=
  (∀ᶠ u in 𝓝 u₀, ContinuousAt Q u) ∧ (∀ᶠ u in 𝓝 u₀, u ∈ St cs χ k c g → Q u = QP P hc u) ∧
  ∀ (c' : B → B →₀ ℝ) (hc' : Lists χ c') (g' : W), u₀ ∈ St cs χ k c' g' →
    ∃ T : Matrix B B ℝ, IsUnit T ∧ ∀ᶠ u in 𝓝 u₀, u ∈ St cs χ k c' g' → Q u = (T.map ((↑) : ℝ → ℂ)).mulVec (QP P hc' u)

/-- `i · conj w`, coordinate by coordinate -/
noncomputable def ic (w : B → ℂ) : B → ℂ := fun i => Complex.I * starRingEnd ℂ (w i)

end Def

/-! ### A rigidity lemma for maps that are linear on pieces -/
section PL
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem gen_dense {ι : Type} [Finite ι] (K : ι → Submodule ℝ V) (hK : ∀ i, K i ≠ ⊤) : Dense (⋂ i, ((K i : Set V)ᶜ)) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine dense_iInter_of_isOpen (fun i => (Submodule.closed_of_finiteDimensional (K i)).isOpen_compl) fun i => ?_
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra h
  exact hK i (Submodule.eq_top_of_nonempty_interior' (K i) (Set.nonempty_iff_ne_empty.2 h))

/-- Let `G` be continuous on a convex open set `D`, let `G(q)` be one of finitely many complex linear maps `A j` at `q`, for each `q ∈ D`, and let `G` be zero on a nonempty open subset of `D`. Then `G = 0` on `D`.
Hand proof: take `q₁ ∈ D` with `A j q₁ ≠ 0` for each `j` with `A j ≠ 0`. Choose `p` in the open subset with `A j p ∉ ℝ A j q₁` for these `j`; this is possible, because `{p | A j p ∈ ℝ A j q₁}` is a real subspace that does not contain `i q₁`. On the
segment from `p` to `q₁` no `A j ≠ 0` is zero, so the sets `{G = 0}` and `{G = A j for some A j ≠ 0}` are closed and disjoint, and they cover the segment. So `G(q₁) = 0`. Such `q₁` are dense in `D`. -/
theorem pl_rigid {ι : Type} [Finite ι] {D : Set V} (hD : IsOpen D) (hc : Convex ℝ D) {G : V → V} (hG : ContinuousOn G D) (A : ι → V →ₗ[ℂ] V) (h : ∀ q ∈ D, ∃ j, G q = A j q)
    {O : Set V} (hO : IsOpen O) (hOD : O ⊆ D) (hne : O.Nonempty) (h0 : ∀ q ∈ O, G q = 0) : ∀ q ∈ D, G q = 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  let J := {j : ι // A j ≠ 0}
  have key : ∀ q₁ ∈ D, (∀ j : J, A j.1 q₁ ≠ 0) → G q₁ = 0 := by
    intro q₁ hq1 hq
    let K : J → Submodule ℝ V := fun j => (Submodule.span ℝ {A j.1 q₁}).comap ((A j.1).restrictScalars ℝ)
    have hK : ∀ j, K j ≠ ⊤ := fun j hj => by
      have h1 : Complex.I • q₁ ∈ K j := by rw [hj]; trivial
      have h2 : A j.1 (Complex.I • q₁) ∈ Submodule.span ℝ {A j.1 q₁} := h1
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h2
      rw [map_smul] at ht
      have h3 : ((t : ℂ) - Complex.I) • A j.1 q₁ = 0 := by
        rw [sub_smul, sub_eq_zero, ← ht]; exact (Complex.coe_smul t _)
      rcases smul_eq_zero.1 h3 with h4 | h4
      · have := congrArg Complex.im h4; simp at this
      · exact hq j h4
    obtain ⟨p, hp1, hp2⟩ := (gen_dense K hK).inter_open_nonempty O hO hne
    have hp : ∀ j : J, A j.1 p ∉ Submodule.span ℝ {A j.1 q₁} := fun j => Set.mem_iInter.1 hp2 j
    let γ : ℝ → V := fun t => (1 - t) • p + t • q₁
    have hγ : Continuous γ := by fun_prop
    have hγD : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => hc (hOD hp1) hq1 (by linarith [ht.2]) ht.1 (by ring)
    have hnz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : J, A j.1 (γ t) ≠ 0 := by
      intro t ht j h1
      have h2 : (1 - t) • A j.1 p + t • A j.1 q₁ = 0 := by
        have e := h1
        simp only [γ] at e
        rw [map_add] at e
        rwa [show A j.1 ((1 - t) • p) = (1 - t) • A j.1 p from ((A j.1).restrictScalars ℝ).map_smul _ _, show A j.1 (t • q₁) = t • A j.1 q₁ from ((A j.1).restrictScalars ℝ).map_smul _ _] at e
      by_cases h3 : 1 - t = 0
      · have h4 : t = 1 := by linarith
        rw [h4] at h2; simp only [sub_self, zero_smul, one_smul, zero_add] at h2
        exact hq j h2
      · refine hp j (Submodule.mem_span_singleton.2 ⟨-(t / (1 - t)), ?_⟩)
        have h5 : (1 - t) • A j.1 p = -(t • A j.1 q₁) := eq_neg_of_add_eq_zero_left h2
        have h6 : A j.1 p = (1 - t)⁻¹ • -(t • A j.1 q₁) := by rw [← h5, smul_smul, inv_mul_cancel₀ h3, one_smul]
        rw [h6, smul_neg, smul_smul, neg_smul]; congr 2; field_simp
    have hcont : ContinuousOn (fun t => G (γ t)) (Set.Icc (0 : ℝ) 1) := hG.comp hγ.continuousOn hγD
    have hI := isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
    let S₀ : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t | G (γ t) = 0}
    let S₁ : Set ℝ := ⋃ j : J, Set.Icc (0 : ℝ) 1 ∩ {t | G (γ t) = A j.1 (γ t)}
    have c0 : IsClosed S₀ := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have c1 : IsClosed S₁ := isClosed_iUnion_of_finite fun j => by
      have h1 : ContinuousOn (fun t => G (γ t) - A j.1 (γ t)) (Set.Icc (0 : ℝ) 1) :=
        hcont.sub (((A j.1).continuous_of_finiteDimensional.comp hγ).continuousOn)
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : V)))
      convert h2 using 1
      ext t; simp [sub_eq_zero]
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ S₀ ∪ S₁ := fun t ht => by
      obtain ⟨j, hj⟩ := h _ (hγD t ht)
      by_cases hz : A j = 0
      · left; refine ⟨ht, ?_⟩; show G (γ t) = 0; rw [hj, hz]; rfl
      · right; exact Set.mem_iUnion.2 ⟨⟨j, hz⟩, ht, hj⟩
    have hdis : ¬ (Set.Icc (0 : ℝ) 1 ∩ (S₀ ∩ S₁)).Nonempty := by
      rintro ⟨t, ht, ⟨-, h1⟩, h2⟩
      obtain ⟨j, -, h3⟩ := Set.mem_iUnion.1 h2
      exact hnz t ht j (h3.symm.trans h1)
    have g0 : γ 0 = p := by simp [γ]
    have g1 : γ 1 = q₁ := by simp [γ]
    by_contra hbad
    refine hdis (isPreconnected_closed_iff.1 hI S₀ S₁ c0 c1 hcov ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩)
    · show G (γ 0) = 0; rw [g0]; exact h0 p hp1
    · rcases hcov (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) with h1 | h1
      · exact absurd (by have := h1.2; simpa [g1] using this) hbad
      · exact h1
  intro q hq
  have hdense := gen_dense (fun j : J => (LinearMap.ker (A j.1)).restrictScalars ℝ) fun j hj => j.2 (LinearMap.ext fun v => by
    have : v ∈ (LinearMap.ker (A j.1)).restrictScalars ℝ := by rw [hj]; trivial
    simpa using this)
  by_contra hbad
  have ho : IsOpen (D ∩ G ⁻¹' {0}ᶜ) := hG.isOpen_inter_preimage hD isOpen_compl_singleton
  obtain ⟨q', h1, h2⟩ := hdense.inter_open_nonempty _ ho ⟨q, hq, hbad⟩
  exact h1.2 (key q' h1.1 fun j hj => Set.mem_iInter.1 h2 j (by simpa using hj))

end PL

/-! ### The points over a facet -/
section Fa
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem labFun_own {b : B → B →₀ ℝ} (hb : Lists χ b) {φ : Lbl cs → ℝ} (h : ∀ v : Lbl cs, φ v ≠ 0 → ∃ j, b j = v.1) : labFun cs b (fun j => φ (CLHALF.lab hb j)) = φ := by
  funext v
  unfold labFun
  by_cases hv : ∃ j, b j = v.1
  · obtain ⟨j, hj⟩ := hv
    have e : CLHALF.lab hb j = v := Subtype.ext hj
    rw [Finset.sum_eq_single j, ite_eq_left hj]
    · exact congrArg φ e
    · intro i _ hi; exact ite_eq_right fun h1 => hi (hb.1 (h1.trans hj.symm))
    · simp
  · have h1 : φ v = 0 := by by_contra h0; exact hv (h v h0)
    rw [h1]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h2 => hv ⟨j, h2⟩

theorem labFun_lab {b : B → B →₀ ℝ} (hb : Lists χ b) (x : B → ℝ) (j : B) : labFun cs b x (CLHALF.lab hb j) = x j := by
  unfold labFun
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left rfl
  · intro i _ hi; exact ite_eq_right fun h => hi (hb.1 h)
  · simp

theorem labFun_supp {b : B → B →₀ ℝ} (x : B → ℝ) {v : Lbl cs} (h : labFun cs b x v ≠ 0) : ∃ j, b j = v.1 := by
  by_contra hc; push Not at hc
  exact h (Finset.sum_eq_zero fun j _ => ite_eq_right (hc j))

/-- the vector over the label `v` in the second copy, for the sheet of the cluster `c`: `r_{CD} l_v` for each cluster `D` that contains `v` -/
noncomputable def Yv (χ : Bicolouring cs) (c : B → B →₀ ℝ) (v : Lbl cs) : B →₀ ℝ := ∑ i, (uu χ (c i) v.1 * col cs χ c v.1 i) • xv χ (c i)

/-- the point over `(φ, ψ)` in the union of the cones `τ(C, D, 1)`, for `supp ψ ⊆ C` -/
noncomputable def sg (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {c : B → B →₀ ℝ} (hc : Lists χ c) (z : TT χ × TT χ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ∑ i, z.2.1 (CLHALF.lab hc i) • xiRay χ k ⟨false, ⟨c i, xv χ (c i)⟩⟩ + ∑ v : Lbl cs, z.1.1 v • xiRay χ k ⟨true, ⟨v.1, Yv χ c v⟩⟩

variable (hM : IsIrreducible M)
include hM

theorem pt_sg (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {c b : B → B →₀ ℝ} (hc : Lists χ c) (hb : Lists χ b) {r : W} (hr : IsTrans χ c b r) {y x : B → ℝ} {z : TT χ × TT χ}
    (h1 : z.1.1 = labFun cs b x) (h2 : z.2.1 = labFun cs c y) : pt cs χ k c b r y x = sg k hc z := by
  unfold pt sg
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [h2, labFun_lab hc]
  · rw [h1]
    have e : ∀ v : Lbl cs, labFun cs b x v • xiRay χ k ⟨true, ⟨v.1, Yv χ c v⟩⟩ = ∑ j, if CLHALF.lab hb j = v then x j • xiRay χ k ⟨true, ⟨b j, σ r (xv χ (b j))⟩⟩ else 0 := fun v => by
      unfold labFun
      refine (Finset.sum_smul (R := ℝ) (M := (B →₀ ℝ) × (B →₀ ℝ))).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : CLHALF.lab hb j = v
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (show b j = (CLHALF.lab hb j).1 from rfl), CLSTAB.trans_col cs χ hM hc hb hr j]; rfl
      · rw [ite_eq_right h, ite_eq_right (show ¬ b j = v.1 from fun h3 => h (Subtype.ext h3)), zero_smul]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]; simp

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {P : VC cs → TT χ × TT χ} (hP : IsPi cs χ k P)

include hP in
theorem St_iff {c : B → B →₀ ℝ} (hc : Lists χ c) (g : W) (u : VC cs) : u ∈ St cs χ k c g ↔ (P u).2.1 ∈ TTD χ c ∧ u = g • toVC cs (sg k hc (P u)) := by
  constructor
  · rintro ⟨b, r, y, x, hb, hr, hy, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hP g c b r y x hc hb hr hy hx
    refine ⟨?_, ?_⟩
    · rw [h2]; exact (TTD_iff cs χ hc).2 ⟨(JOIN68.labFun_TT cs hc hy).1, fun v hv => labFun_supp y hv⟩
    · rw [smul_toVC, ← pt_sg hM k hc hb hr h1 h2]
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hb, h3⟩ := TT_list cs χ (P u).1.2
    obtain ⟨r, hr, -⟩ := trans_exists cs χ hM hc hb
    refine ⟨b, r, fun i => (P u).2.1 (CLHALF.lab hc i), fun j => (P u).1.1 (CLHALF.lab hb j), hb, hr, fun i => (P u).2.2.1 _, fun j => (P u).1.2.1 _, ?_⟩
    rw [pt_sg hM k hc hb hr (labFun_own hb h3.2).symm (labFun_own hc h1.2).symm, ← smul_toVC]; exact h2

include hP in
theorem P_sg {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} (h : z.2.1 ∈ TTD χ c) : P (toVC cs (sg k hc z)) = z := by
  obtain ⟨b, hb, h3⟩ := TT_list cs χ z.1.2
  obtain ⟨r, hr, -⟩ := trans_exists cs χ hM hc hb
  have h4 := hP 1 c b r (fun i => z.2.1 (CLHALF.lab hc i)) (fun j => z.1.1 (CLHALF.lab hb j)) hc hb hr (fun i => z.2.2.1 _) fun j => z.1.2.1 _
  rw [pt_sg hM k hc hb hr (labFun_own hb h3.2).symm (labFun_own hc h.2).symm, labFun_own hb h3.2, labFun_own hc h.2] at h4
  have h5 : CLSTAB.act cs 1 (sg k hc z) = sg k hc z := by unfold CLSTAB.act; rw [LinearMap.prodMap_apply, map_one]; rfl
  rw [h5] at h4
  exact Prod.ext (Subtype.ext h4.1) (Subtype.ext h4.2)

include hk in
/-- `Π` is the projection of the library -/
theorem P_eq : ∃ p : VC cs → (B → ℝ) × (B → ℝ), ∃ ω, IsFundamentalWeights M ω ∧ IsForget cs χ k p ∧ ∀ P : VC cs → TT χ × TT χ, IsPi cs χ k P → P = PP cs χ hM p := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p, hp, -⟩ := forget_unique cs χ hM hω hk
  refine ⟨p, ω, hω, hp, fun P hP => (((JOIN68.viii_10_5 cs hM χ).2 k hk).1.unique hP ?_)⟩
  intro g a b r y x ha hb hr hy hx
  have h := forget_eq cs χ hM hp (g := g) ha hb hr hy hx
  have hO := lists_O cs χ
  have key : ∀ (b : B → B →₀ ℝ) (hb : Lists χ b) (x : B → ℝ) (hx : ∀ j, 0 ≤ x j), (hq cs χ hM hO).symm (CLSTAB.Q cs χ CLCHART.O (vec b x)) = ⟨labFun cs b x, JOIN68.labFun_TT cs hb hx⟩ := by
    intro b hb x hx
    rw [Homeomorph.symm_apply_eq, hq_apply]
    show _ = qC (GG cs χ CLCHART.O) (labFun cs b x)
    rw [← Q_ofF cs χ, JOIN68.ofF_labFun cs hb]
  unfold PP
  rw [h]
  exact ⟨congrArg Subtype.val (key b hb x hx), congrArg Subtype.val (key a ha y hy)⟩


include hk hP in
theorem P_fib (u v : VC cs) : P u = P v ↔ ∃ g : W, g • v = u := by
  obtain ⟨p, ω, hω, hp, h⟩ := P_eq hM hk
  rw [h P hP]; exact PP_fibre cs χ hM hω hk hp u v

include hk hP in
theorem P_reg (u : VC cs) : P u ∈ CS χ ↔ u ∈ Reg cs := by
  obtain ⟨p, ω, hω, hp, h⟩ := P_eq hM hk
  rw [h P hP]; exact PP_reg cs χ hM hω hk hp u

include hk hP in
theorem P_cont : Continuous P := (((JOIN68.viii_10_5 cs hM χ).2 k hk).2 P hP).1.1

include hk in
theorem free {u : VC cs} (hu : u ∈ Reg cs) {g : W} (h : g • u = u) : g = 1 := by
  obtain ⟨p, ω, hω, hp, -⟩ := P_eq hM hk
  exact ((preimage_S cs χ hM hω hk hp u).2.1 hu) g h

include hk hP in
/-- each point with `supp ψ ⊆ C` is in `St(P)` for some facet `P` over `C` -/
theorem St_ex {c : B → B →₀ ℝ} (hc : Lists χ c) {u : VC cs} (h : (P u).2.1 ∈ TTD χ c) : ∃ g : W, u ∈ St cs χ k c g := by
  obtain ⟨g, hg⟩ := (P_fib hM hk hP u (toVC cs (sg k hc (P u)))).1 (P_sg hM hP hc h).symm
  exact ⟨g, (St_iff hM hP hc g u).2 ⟨h, hg.symm⟩⟩

include hk hP in
/-- a regular point is in `St(P)` for at most one facet `P` over `C` -/
theorem St_free {c : B → B →₀ ℝ} (hc : Lists χ c) {u : VC cs} (hu : u ∈ Reg cs) {g g' : W} (h : u ∈ St cs χ k c g) (h' : u ∈ St cs χ k c g') : g' = g := by
  have h1 := ((St_iff hM hP hc g u).1 h).2
  have h2 := ((St_iff hM hP hc g' u).1 h').2
  have h3 : g'⁻¹ • u = toVC cs (sg k hc (P u)) := inv_smul_eq_iff.2 h2
  have h4 : (g * g'⁻¹) • u = u := by rw [mul_smul, h3]; exact h1.symm
  exact (mul_inv_eq_one.1 (free hM hk hu h4)).symm

include hk hP in
theorem sg_cont {c : B → B →₀ ℝ} (hc : Lists χ c) : Continuous fun u : VC cs => toVC cs (sg k hc (P u)) := by
  have hPc := P_cont hM hk hP
  have e : (fun u : VC cs => toVC cs (sg k hc (P u))) = fun u => ∑ i, (P u).2.1 (CLHALF.lab hc i) • toVC cs (xiRay χ k ⟨false, ⟨c i, xv χ (c i)⟩⟩) +
      ∑ v : Lbl cs, (P u).1.1 v • toVC cs (xiRay χ k ⟨true, ⟨v.1, Yv χ c v⟩⟩) := by
    funext u; unfold sg; simp only [map_add, map_sum, map_smul]
  rw [e]
  refine (continuous_finsetSum _ fun i _ => ?_).add (continuous_finsetSum _ fun v _ => ?_)
  · exact ((cont_at cs χ _).comp (continuous_snd.comp hPc)).smul continuous_const
  · exact ((cont_at cs χ _).comp (continuous_fst.comp hPc)).smul continuous_const

include hk hP in
theorem St_closed {c : B → B →₀ ℝ} (hc : Lists χ c) (g : W) : IsClosed (St cs χ k c g) := by
  have hPc := P_cont hM hk hP
  have e : St cs χ k c g = (⋂ v : Lbl cs, {u | (¬ ∃ j, c j = v.1) → (P u).2.1 v = 0}) ∩ {u | u = g • toVC cs (sg k hc (P u))} := by
    ext u
    rw [St_iff hM hP hc g u]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine and_congr_left fun _ => ⟨fun h v hv => ?_, fun h => ⟨(P u).2.2, fun v hv => ?_⟩⟩
    · by_contra h0; exact hv (h.2 v h0)
    · by_contra h0; exact hv (h v h0)
  rw [e]
  refine (isClosed_iInter fun v => ?_).inter (isClosed_eq continuous_id ((cont_smul cs g).comp (sg_cont hM hk hP hc)))
  by_cases hv : ∃ j, c j = v.1
  · simp [hv]
  · simp only [hv, not_false_eq_true, forall_const]
    exact isClosed_eq ((cont_at cs χ _).comp (continuous_snd.comp hPc)) continuous_const

include hk hP in
/-- a facet at a point near `u₀` is a facet at `u₀` -/
theorem near_St (u₀ : VC cs) : ∀ᶠ u in 𝓝 u₀, ∀ (c : B → B →₀ ℝ) (_ : Lists χ c) (g : W), u ∈ St cs χ k c g → u₀ ∈ St cs χ k c g := by
  have h : ∀ i : (B → Lbl cs) × W, ∀ᶠ u in 𝓝 u₀, Lists χ (fun j => (i.1 j).1) → u ∈ St cs χ k (fun j => (i.1 j).1) i.2 → u₀ ∈ St cs χ k (fun j => (i.1 j).1) i.2 := by
    intro i
    by_cases h1 : Lists χ (fun j => (i.1 j).1)
    · by_cases h2 : u₀ ∈ St cs χ k (fun j => (i.1 j).1) i.2
      · exact Filter.Eventually.of_forall fun u _ _ => h2
      · filter_upwards [(St_closed hM hk hP h1 i.2).isOpen_compl.mem_nhds h2] with u hu _ h3 using absurd h3 hu
    · exact Filter.Eventually.of_forall fun u h3 => absurd h3 h1
  filter_upwards [Filter.eventually_all.2 h] with u hu c hc g hg
  exact hu (CLHALF.lab hc, g) hc hg

omit hM in
theorem ic_ic (w : B → ℂ) : ic (ic w) = w := by
  funext i
  unfold ic
  rw [map_mul, Complex.conj_conj, Complex.conj_I]
  linear_combination -(w i) * Complex.I_mul_I

omit hM in
theorem ic_mul (G : Matrix B B ℝ) (w : B → ℂ) : ic ((G.map ((↑) : ℝ → ℂ)).mulVec w) = (G.map ((↑) : ℝ → ℂ)).mulVec (ic w) := by
  funext i
  unfold ic Matrix.mulVec dotProduct
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show Complex.I * starRingEnd ℂ ((G i j : ℂ) * w j) = (G i j : ℂ) * (Complex.I * starRingEnd ℂ (w j))
  rw [map_mul, Complex.conj_ofReal]; ring

/-- `Q^P = G(C, C_*) (i · conj (w_(C_*) ∘ Π))` at the points with `Π(z) ∈ U(C_*, A)` and `supp ψ ⊆ C` -/
theorem QP_eq {α : CLHALF.Idx χ} {c : B → B →₀ ℝ} (hc : Lists χ c) {u : VC cs} (hu : P u ∈ Ut χ α) (h : (P u).2.1 ∈ TTD χ c) :
    QP P hc u = ((Gm cs χ c α.1.1).map ((↑) : ℝ → ℂ)).mulVec (ic (wm χ α (P u))) := by
  rw [← ic_mul, ← chart_eq cs χ hM hu hc h, q_own cs χ hM hc h]
  funext i
  unfold QP ic cx
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  linear_combination ((P u).2.1 (CLHALF.lab hc i) : ℂ) * Complex.I_mul_I

/-- `w ↦ i · conj w` as a homeomorphism -/
noncomputable def icH (B : Type) [Fintype B] [DecidableEq B] : (B → ℂ) ≃ₜ (B → ℂ) where
  toFun := ic
  invFun := ic
  left_inv := ic_ic
  right_inv := ic_ic
  continuous_toFun := continuous_pi fun i => continuous_const.mul (Complex.continuous_conj.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => continuous_const.mul (Complex.continuous_conj.comp (continuous_apply i))

include hk hP in
/-- near a regular point the map `i · conj (w_α ∘ Π)` is a homeomorphism onto an open set -/
theorem loc (u₀ : Reg cs) (α : CLHALF.Idx χ) : ∃ e : OpenPartialHomeomorph (Reg cs) (B → ℂ), u₀ ∈ e.source ∧ ∀ u : Reg cs, e u = ic (wm χ α (P u.1)) := by
  obtain ⟨p, ω, hω, hp, h⟩ := P_eq hM hk
  obtain ⟨Ψ, hΨ⟩ := PP_homeo cs χ hM hω hk hp
  have hl : IsLocalHomeomorph (oc cs) := isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
  have h1 : IsLocalHomeomorph fun u : Reg cs => icH B (wm χ α (Ψ (oc cs u)).1) :=
    (icH B).isLocalHomeomorph.comp ((CLMFD.wm_emb χ hM α).isLocalHomeomorph.comp (Ψ.isLocalHomeomorph.comp hl))
  obtain ⟨e, he, he'⟩ := h1 u₀
  refine ⟨e, he, fun u => ?_⟩
  rw [← he', h P hP, ← hΨ u]; rfl

theorem Gm_unit {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) : IsUnit (Gm cs χ a c) := IsUnit.of_mul_eq_one _ (Gm_op cs χ hM ha hc)

include hk hP in
/-- **the uniqueness of the flat chart**: near `u₀` it is `G(C, C_*) (i · conj (w_(C_*) ∘ Π))` for each set `U(C_*, A)` that contains `Π(u₀)` -/
theorem flat_eq {u₀ : VC cs} (h0 : u₀ ∈ Reg cs) {c : B → B →₀ ℝ} (hc : Lists χ c) {g : W} (hg : u₀ ∈ St cs χ k c g) {α : CLHALF.Idx χ} (hα : P u₀ ∈ Ut χ α)
    {Q : VC cs → B → ℂ} (hQ : IsFlatChart k P u₀ hc g Q) : ∀ᶠ u in 𝓝 u₀, Q u = ((Gm cs χ c α.1.1).map ((↑) : ℝ → ℂ)).mulVec (ic (wm χ α (P u))) := by
  classical
  have hPc := P_cont hM hk hP
  obtain ⟨e, he, hev⟩ := loc hM hk hP ⟨u₀, h0⟩ α
  obtain ⟨q1, q2, q3⟩ := hQ
  let J : Type := {i : (B → Lbl cs) × W // Lists χ (fun j => (i.1 j).1) ∧ u₀ ∈ St cs χ k (fun j => (i.1 j).1) i.2}
  choose T hT1 hT2 using fun j : J => q3 _ j.2.1 j.1.2 j.2.2
  let L : (B → ℂ) →ₗ[ℂ] (B → ℂ) := ((Gm cs χ c α.1.1).map ((↑) : ℝ → ℂ)).mulVecLin
  let A : J → (B → ℂ) →ₗ[ℂ] (B → ℂ) := fun j => ((T j).map ((↑) : ℝ → ℂ)).mulVecLin ∘ₗ ((Gm cs χ (fun i => (j.1.1 i).1) α.1.1).map ((↑) : ℝ → ℂ)).mulVecLin - L
  have hE : ∀ᶠ u in 𝓝 u₀, (ContinuousAt Q u ∧ P u ∈ Ut χ α) ∧ (∀ (c : B → B →₀ ℝ) (_ : Lists χ c) (g : W), u ∈ St cs χ k c g → u₀ ∈ St cs χ k c g) ∧
      (u ∈ St cs χ k c g → Q u = QP P hc u) ∧ ∀ j : J, u ∈ St cs χ k (fun i => (j.1.1 i).1) j.1.2 → Q u = ((T j).map ((↑) : ℝ → ℂ)).mulVec (QP P j.2.1 u) :=
    (q1.and (hPc.continuousAt.eventually ((Ut_open cs χ α).mem_nhds hα))).and ((near_St hM hk hP u₀).and (q2.and (Filter.eventually_all.2 hT2)))
  have hmap : Filter.map (Subtype.val : Reg cs → VC cs) (𝓝 ⟨u₀, h0⟩) = 𝓝 u₀ := (isOpen_reg cs).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨u₀, h0⟩
  rw [← hmap, Filter.eventually_map] at hE
  have hs : Tendsto e.symm (𝓝 (e ⟨u₀, h0⟩)) (𝓝 ⟨u₀, h0⟩) := by
    have := e.continuousAt_symm (e.map_source he)
    unfold ContinuousAt at this
    rwa [e.left_inv he] at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((e.open_target.eventually_mem (e.map_source he)).and (hs.eventually hE))
  have hr : ∀ w ∈ Metric.ball (e ⟨u₀, h0⟩) ρ, ic (wm χ α (P (e.symm w).1)) = w := fun w hw => by rw [← hev]; exact e.right_inv (hball w hw).1
  have hsc : ContinuousOn (fun w => (e.symm w).1) (Metric.ball (e ⟨u₀, h0⟩) ρ) := continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.mono fun w hw => (hball w hw).1)
  let G : (B → ℂ) → B → ℂ := fun w => Q (e.symm w).1 - L w
  have hGc : ContinuousOn G (Metric.ball (e ⟨u₀, h0⟩) ρ) := by
    refine ContinuousOn.sub (fun w hw => ?_) L.continuous_of_finiteDimensional.continuousOn
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => (e.symm w).1) (g := Q) (hball w hw).2.1.1 (hsc w hw)
  have hG : ∀ w ∈ Metric.ball (e ⟨u₀, h0⟩) ρ, ∃ j, G w = A j w := by
    intro w hw
    obtain ⟨-, ⟨-, e1⟩, e2, -, e4⟩ := hball w hw
    obtain ⟨d, hd, hy⟩ := TT_list cs χ (P (e.symm w).1).2.2
    obtain ⟨g', hg'⟩ := St_ex hM hk hP hd hy
    refine ⟨⟨(CLHALF.lab hd, g'), hd, e2 d hd g' hg'⟩, ?_⟩
    have h5 := e4 ⟨(CLHALF.lab hd, g'), hd, e2 d hd g' hg'⟩ hg'
    have h6 := QP_eq hM (P := P) hd e1 hy
    rw [hr w hw] at h6
    refine congrArg (· - L w) (h5.trans ?_)
    exact congrArg _ h6
  let fO : (B → ℂ) → B → ℝ := fun w => CLHALF.q χ c (P (e.symm w).1).2.1
  have hfO : ContinuousOn fO (Metric.ball (e ⟨u₀, h0⟩) ρ) := ((q_cont cs χ χ c).comp (continuous_snd.comp hPc)).comp_continuousOn hsc
  have hpos : IsOpen {v : B → ℝ | ∀ i, 0 < v i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hOo : IsOpen (Metric.ball (e ⟨u₀, h0⟩) ρ ∩ fO ⁻¹' {v : B → ℝ | ∀ i, 0 < v i}) := hfO.isOpen_inter_preimage Metric.isOpen_ball hpos
  have hne : (Metric.ball (e ⟨u₀, h0⟩) ρ ∩ fO ⁻¹' {v : B → ℝ | ∀ i, 0 < v i}).Nonempty := by
    have hc0 : (P u₀).2.1 ∈ TTD χ c := ((St_iff hM hP hc g u₀).1 hg).1
    let z : ℝ → TT χ × TT χ := fun t => ((P u₀).1, (hq cs χ hM hc).symm (fun i => CLHALF.q χ c (P u₀).2.1 i + t))
    have hz : Continuous z := continuous_const.prodMk ((hq cs χ hM hc).symm.continuous.comp (by fun_prop))
    have hz0 : z 0 = P u₀ := Prod.ext rfl (by
      show (hq cs χ hM hc).symm _ = _
      rw [Homeomorph.symm_apply_eq, hq_apply]; funext i; simp)
    have hw : Continuous fun t => ic (wm χ α (z t)) := (icH B).continuous.comp ((wH cs χ hM α).continuous.comp hz)
    have h7 : ∀ᶠ t in 𝓝 (0 : ℝ), ic (wm χ α (z t)) ∈ Metric.ball (e ⟨u₀, h0⟩) ρ := by
      refine hw.continuousAt.eventually (Metric.isOpen_ball.eventually_mem ?_)
      show ic (wm χ α (z 0)) ∈ _
      rw [hz0, ← hev ⟨u₀, h0⟩]; exact Metric.mem_ball_self hρ
    obtain ⟨t, h8, h9⟩ := ((h7.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi 0)).exists
    have h10 : P (e.symm (ic (wm χ α (z t)))).1 = z t := (wH cs χ hM α).injective ((icH B).injective (hr _ h8))
    refine ⟨_, h8, fun i => ?_⟩
    show 0 < CLHALF.q χ c (P (e.symm (ic (wm χ α (z t)))).1).2.1 i
    rw [h10]
    have h11 : CLHALF.q χ c (z t).2.1 = fun i => CLHALF.q χ c (P u₀).2.1 i + t := (hq cs χ hM hc).apply_symm_apply _
    rw [h11, q_own cs χ hM hc hc0]
    exact add_pos_of_nonneg_of_pos (hc0.1.1 _) h9
  have hz : ∀ w ∈ Metric.ball (e ⟨u₀, h0⟩) ρ ∩ fO ⁻¹' {v : B → ℝ | ∀ i, 0 < v i}, G w = 0 := by
    rintro w ⟨hw, hp⟩
    obtain ⟨-, ⟨-, e1⟩, e2, e3, -⟩ := hball w hw
    have hy := cone_of_nonneg cs χ hM hc (fun i => (hp i).le)
    obtain ⟨g', hg'⟩ := St_ex hM hk hP hc hy
    obtain rfl := St_free hM hk hP hc h0 hg (e2 c hc g' hg')
    have h6 := QP_eq hM (P := P) hc e1 hy
    rw [hr w hw] at h6
    exact sub_eq_zero.2 ((e3 hg').trans h6)
  have fin := pl_rigid Metric.isOpen_ball (convex_ball _ _) hGc A hG hOo Set.inter_subset_left hne hz
  rw [← hmap, Filter.eventually_map]
  filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he).eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hρ))] with u hu hw
  have h12 := sub_eq_zero.1 (fin _ hw)
  rw [e.left_inv hu, hev] at h12
  exact h12

include hk hP in
/-- **the existence of the flat chart** -/
theorem flat_ex {u₀ : VC cs} {c : B → B →₀ ℝ} (hc : Lists χ c) (g : W) {α : CLHALF.Idx χ} (hα : P u₀ ∈ Ut χ α) :
    IsFlatChart k P u₀ hc g fun u => ((Gm cs χ c α.1.1).map ((↑) : ℝ → ℂ)).mulVec (ic (wm χ α (P u))) := by
  have hPc := P_cont hM hk hP
  have hU : ∀ᶠ u in 𝓝 u₀, P u ∈ Ut χ α := hPc.continuousAt.eventually ((Ut_open cs χ α).mem_nhds hα)
  refine ⟨Filter.Eventually.of_forall fun u => ?_, ?_, fun c' hc' g' _ => ⟨Gm cs χ c α.1.1 * Gm cs (QGFan.op χ) α.1.1 c', ?_, ?_⟩⟩
  · have h1 : Continuous (((Gm cs χ c α.1.1).map ((↑) : ℝ → ℂ)).mulVecLin) := LinearMap.continuous_of_finiteDimensional _
    exact (h1.comp ((icH B).continuous.comp ((wH cs χ hM α).continuous.comp hPc))).continuousAt
  · filter_upwards [hU] with u hu hs
    exact (QP_eq hM hc hu ((St_iff hM hP hc g u).1 hs).1).symm
  · exact (Gm_unit hM hc α.1.2).mul (IsUnit.of_mul_eq_one _ (Gm_op' cs χ hM hc' α.1.2))
  · filter_upwards [hU] with u hu hs
    rw [QP_eq hM hc' hu ((St_iff hM hP hc' g' u).1 hs).1, map_mulc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ ((Gm cs (QGFan.op χ) α.1.1 c').map _), ← map_mulc,
      Gm_op' cs χ hM hc' α.1.2, map_onec, Matrix.one_mulVec]

/-- the coordinates `Q^P` at a point of `τ(C, D, g)`: the coefficient `y_a` on the first copy, and `i ∑_b G_ab x_b` for the coefficients `x_b` on the second copy; `d_b = ∑_a G_ab d_a` over the lifts of `C` in the window of `b` -/
theorem QP_pt (hP : IsPi cs χ k P) {c b : B → B →₀ ℝ} (hc : Lists χ c) (hb : Lists χ b) {r g : W} (hr : IsTrans χ c b r) {y x : B → ℝ} (hy : ∀ i, 0 ≤ y i) (hx : ∀ j, 0 ≤ x j)
    {G : Matrix B B ℝ} (hG : FANCHAR.IsWindow χ c b G) (i : B) :
    QP P hc (toVC cs (CLSTAB.act cs g (pt cs χ k c b r y x))) i = (y i : ℂ) + Complex.I * ((∑ j, G i j * x j : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hP g c b r y x hc hb hr hy hx
  unfold QP
  rw [h1, h2, labFun_lab hc]
  congr 3
  show qC (GG cs χ c) (labFun cs b x) i = _
  rw [← Q_ofF cs χ, JOIN68.ofF_labFun cs hb, Q_vec]
  exact Finset.sum_congr rfl fun j _ => by rw [col_win cs χ hM hc hb hG, mul_comm]

include hk hP in
/-- **Lemma B.4.** Let `z₀ ∈ V_ℂ^reg`, `(φ₀, ψ₀) = Π(z₀)` and `A₀ = supp ψ₀`.
(1) There are a cluster `C_* ⊇ A₀` with `Π(z₀) ∈ U(C_*, A₀)` and a facet `P_* = [C_*, g]_0` at `z₀`.
(2) Let `P_*` be a facet at `z₀` over `C_*`, with `Π(z₀) ∈ U(C_*, A)`. There is a flat chart at `z₀` that belongs to `P_*`, and each such flat chart `Q` is `i · conj (w_(C_*) ∘ Π)` near `z₀`.

HAND PROOF. (1) No reflection fixes `z₀`, so `Π(z₀) ∈ S_W`. So some cluster `C_*` has all its numbers `q_(C_*)(φ₀)_a + i q_(C_*)(ψ₀)_a` in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`. The numbers `q_(C_*)(ψ₀)_a` are `≥ 0`, so `supp ψ₀ ⊆ C_*`, and
`Π(z₀) ∈ U(C_*, A₀)`. A point `z₁` of `τ(C_*, D, 1)`, for a cluster `D ⊇ supp φ₀`, has `Π(z₁) = Π(z₀)`, so `z₀ = g z₁` with `g ∈ W`, and `[C_*, g]_0` is at `z₀`.
(2) Put `Q' = i · conj (w_(C_*) ∘ Π)`. It is continuous. For a facet `P` over `C` and `z ∈ St(P)` near `z₀` we have `supp ψ ⊆ C`, so `q_C(φ) + i ψ|_C = G(C, C_*) w_(C_*)(Π(z))`. The conjugate times `i` is `Q^P(z) = G(C, C_*) Q'(z)`. The matrix is real
and invertible, and it is `1` for `C = C_*`. So `Q'` is a flat chart that belongs to `P_*`. The uniqueness: near `z₀` the map `Q'` is a homeomorphism onto an open set, because `w_(C_*)` is a homeomorphism and `Π` is a covering map there. Take a ball
`D` around `Q'(z₀)`, and let `Q` be a flat chart that belongs to `P_*`. On `D` the map `Q ∘ Q'⁻¹ - 1` is continuous, at each point it is one of finitely many complex linear maps, and it is zero on a nonempty open subset of `D`: the points
of `St(P_*)` with `ψ(a) > 0` for all `a ∈ C_*`; here we use that `z₀` is in `St(P)` for only one facet `P` over `C_*`, as `W` acts freely on `V_ℂ^reg`. By `pl_rigid` it is zero on `D`: two different complex linear maps agree only on a complex
subspace, and such a subspace does not separate the ball.

FIDELITY. `P` is the map `Π` of the paper (`IsPi`, the definition of the formal theorem for Theorem 8.2), `k` is the decoration by the times of the labels, `Reg cs` is `V_ℂ^reg`, `St` is the union of the maximal cones `τ(C, D, g)` over all `D`, `UA` is
`U(C, A)` with the subset `A` given by its indices, and `wC χ c K` is the chart `w_C` with the numbers `K_ab`. `IsFlatChart` is the property of the text before the lemma, with `Q^P` of formula (B.1); `QP_pt` shows that these are the numbers `y_a + i ∑_b G_ab x_b`
of the cited paper. The text takes the existence and the uniqueness of the flat chart from Lemma A.10 of the cited paper; here both are proved, and no cited theorem is a hypothesis. In (2) `A` can be any set with `Π(z₀) ∈ U(C_*, A)`; `A = A₀` is the printed case. -/
theorem compare {z₀ : VC cs} (h0 : z₀ ∈ Reg cs) :
    (∃ (c : B → B →₀ ℝ) (hc : Lists χ c), (∀ v : Lbl cs, (P z₀).2.1 v ≠ 0 → ∃ i, c i = v.1) ∧ P z₀ ∈ UA χ hc (Finset.univ.filter fun i => (P z₀).2.1 (CLHALF.lab hc i) ≠ 0) ∧ ∃ g : W, z₀ ∈ St cs χ k c g) ∧
    ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) (g : W), P z₀ ∈ UA χ hc β → z₀ ∈ St cs χ k c g →
      (∃ Q, IsFlatChart k P z₀ hc g Q) ∧
      ∀ Q, IsFlatChart k P z₀ hc g Q → ∀ K, IsK χ c K → ∀ᶠ z in 𝓝 z₀, ∀ i, Q z i = Complex.I * starRingEnd ℂ (wC χ c K (P z) i) := by
  constructor
  · obtain ⟨c, hc, h⟩ := (P_reg hM hk hP z₀).2 h0
    have hF := Fp_of_H cs χ hM hc h
    refine ⟨c, hc, hF.1.2, ?_, St_ex hM hk hP hc hF.1⟩
    refine ⟨fun i hi => lt_of_le_of_ne ((P z₀).2.2.1 _) (Ne.symm (Finset.mem_filter.1 hi).2), fun i hi => hF.2 i ?_⟩
    by_contra h1
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩)
  · intro c hc β g hβ hg
    refine ⟨⟨_, flat_ex hM hk hP hc g (α := (⟨c, hc⟩, β)) hβ⟩, fun Q hQ K hK => ?_⟩
    obtain rfl := (isK_GG hM hc K).1 hK
    filter_upwards [flat_eq hM hk hP h0 hc hg (α := (⟨c, hc⟩, β)) hβ hQ] with z hz i
    rw [hz, Gm_self cs χ hM hc, map_onec, Matrix.one_mulVec]; rfl

omit hM in
/-- a real matrix as an invertible complex linear map -/
theorem mat_inv {N N' : Matrix B B ℝ} (h1 : N * N' = 1) (w : B → ℂ) : (N.map ((↑) : ℝ → ℂ)).mulVec ((N'.map ((↑) : ℝ → ℂ)).mulVec w) = w := by
  rw [Matrix.mulVec_mulVec, ← map_mulc, h1, map_onec, Matrix.one_mulVec]

include hk hP in
/-- **The complex structure of the flat charts.** Let `Q` be a flat chart at `z₀ ∈ V_ℂ^reg`. (a) Near `z₀`, `Q` is a homeomorphism onto an open subset of `ℂ^n`. (b) For each point `z₁` near `z₀` and each flat chart `Q₁` at `z₁` there is a real invertible
matrix `N` with `Q₁ = N Q` near `z₁`. So the flat charts are the charts of a complex structure `M°` on `V_ℂ^reg`.
Hand proof: `Q = G(C, C_*) (i · conj (w_(C_*) ∘ Π))` near `z₀` by `flat_eq`; the map in the bracket is a local homeomorphism, and `G(C, C_*)` is real and invertible. The set `U(C_*, A)` is open, so the same formula holds for the flat charts at `z₁`, with the
same `C_*`. -/
theorem flat_atlas {z₀ : VC cs} (h0 : z₀ ∈ Reg cs) {c : B → B →₀ ℝ} (hc : Lists χ c) {g : W} (hg : z₀ ∈ St cs χ k c g) {Q : VC cs → B → ℂ} (hQ : IsFlatChart k P z₀ hc g Q) :
    (∃ e : OpenPartialHomeomorph (Reg cs) (B → ℂ), (⟨z₀, h0⟩ : Reg cs) ∈ e.source ∧ ∀ z ∈ e.source, e z = Q z.1) ∧
    ∀ᶠ z₁ in 𝓝 z₀, ∀ (_ : z₁ ∈ Reg cs) (c₁ : B → B →₀ ℝ) (hc₁ : Lists χ c₁) (g₁ : W) (_ : z₁ ∈ St cs χ k c₁ g₁) (Q₁ : VC cs → B → ℂ), IsFlatChart k P z₁ hc₁ g₁ Q₁ →
      ∃ N : Matrix B B ℝ, IsUnit N ∧ ∀ᶠ z in 𝓝 z₁, Q₁ z = (N.map ((↑) : ℝ → ℂ)).mulVec (Q z) := by
  have hPc := P_cont hM hk hP
  obtain ⟨α, hα⟩ := (CS_iff cs χ hM _).1 ((P_reg hM hk hP z₀).2 h0)
  have hE := flat_eq hM hk hP h0 hc hg hα hQ
  constructor
  · obtain ⟨e, he, hev⟩ := loc hM hk hP ⟨z₀, h0⟩ α
    let H : (B → ℂ) ≃ₜ (B → ℂ) :=
      { toFun := ((Gm cs χ c α.1.1).map ((↑) : ℝ → ℂ)).mulVecLin
        invFun := ((Gm cs (QGFan.op χ) α.1.1 c).map ((↑) : ℝ → ℂ)).mulVecLin
        left_inv := fun w => mat_inv (Gm_op' cs χ hM hc α.1.2) w
        right_inv := fun w => mat_inv (Gm_op cs χ hM hc α.1.2) w
        continuous_toFun := LinearMap.continuous_of_finiteDimensional _
        continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
    obtain ⟨S, hS1, hS2, hS3⟩ := mem_nhds_iff.1 ((continuous_subtype_val.continuousAt (x := (⟨z₀, h0⟩ : Reg cs))).eventually hE)
    refine ⟨(e.transHomeomorph H).restrOpen S hS2, ⟨he, hS3⟩, fun z hz => ?_⟩
    have h1 : Q z.1 = _ := hS1 hz.2
    rw [h1, ← hev]; rfl
  · have hU : ∀ᶠ z in 𝓝 z₀, P z ∈ Ut χ α := hPc.continuousAt.eventually ((Ut_open cs χ α).mem_nhds hα)
    filter_upwards [hU, eventually_eventually_nhds.2 hE] with z₁ h1 h2 h3 c₁ hc₁ g₁ hg₁ Q₁ hQ₁
    refine ⟨Gm cs χ c₁ α.1.1 * Gm cs (QGFan.op χ) α.1.1 c, (Gm_unit hM hc₁ α.1.2).mul (IsUnit.of_mul_eq_one _ (Gm_op' cs χ hM hc α.1.2)), ?_⟩
    filter_upwards [h2, flat_eq hM hk hP h3 hc₁ hg₁ h1 hQ₁] with z h4 h5
    rw [h5, h4, map_mulc, ← Matrix.mulVec_mulVec, mat_inv (Gm_op' cs χ hM hc α.1.2)]

include hk hP in
/-- **Lemma B.5.** The restriction `Π : M° → S_W` is a covering map, its fibres are the orbits of `W`, and it is antiholomorphic: in each flat chart `Q` at a point `z₀` and each chart `w_C` of `S_W` at `Π(z₀)`, `Π` is the complex conjugate of an invertible complex
linear map.

HAND PROOF. `V_ℂ^reg` is the inverse image of `S_W` under `Π`, and `Π` induces a homeomorphism of the orbit space `V_ℂ^reg / W` onto `S_W`. The group acts freely, so the quotient map is a covering map, with the orbits as fibres. Let `Q` be a flat chart at `z₀`,
over the cluster `C'`, and let `Π(z₀) ∈ U(C, A)`. By the proof of Lemma B.4, `Q = G(C', C) (i · conj (w_C ∘ Π))` near `z₀`, with a real invertible matrix. So `w_C ∘ Π = conj (-i G(C', C)⁻¹ Q)`.

FIDELITY. `M°` is `V_ℂ^reg` with the complex structure that has the flat charts as charts (`flat_atlas`). The charts of the complex structure of `S_W` are the maps `w_C` on the sets `U(C, A)`, as in Lemma 8.6 and Theorem 8.7(1). A map is
antiholomorphic if in charts it is the complex conjugate of a holomorphic map; the statement gives it for all flat charts and all charts `w_C` at each point. `IsQuotientCoveringMap _ W` says that the map is the covering quotient map of the action of `W`. No cited
theorem is a hypothesis. -/
theorem pi_cover :
    (∀ z : VC cs, P z ∈ CS χ ↔ z ∈ Reg cs) ∧
    (∀ h : ∀ z : Reg cs, P z.1 ∈ CS χ, IsCoveringMap (fun z : Reg cs => (⟨P z.1, h z⟩ : CS χ)) ∧ IsQuotientCoveringMap (fun z : Reg cs => (⟨P z.1, h z⟩ : CS χ)) W ∧ Function.Surjective (fun z : Reg cs => (⟨P z.1, h z⟩ : CS χ))) ∧
    (∀ z z' : Reg cs, P z.1 = P z'.1 ↔ ∃ g : W, g • z' = z) ∧
    ∀ z₀ ∈ Reg cs, ∀ (c' : B → B →₀ ℝ) (hc' : Lists χ c') (g : W), z₀ ∈ St cs χ k c' g → ∀ Q, IsFlatChart k P z₀ hc' g Q →
      ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) (K : B → Lbl cs → ℝ), IsK χ c K → P z₀ ∈ UA χ hc β →
        ∃ L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ), ∀ᶠ z in 𝓝 z₀, ∀ i, wC χ c K (P z) i = starRingEnd ℂ (L (Q z) i) := by
  refine ⟨P_reg hM hk hP, fun h => ?_, fun z z' => ?_, ?_⟩
  · obtain ⟨p, ω, hω, hp, hPP⟩ := P_eq hM hk
    obtain ⟨Ψ, hΨ⟩ := PP_homeo cs χ hM hω hk hp
    have e : (fun z : Reg cs => (⟨P z.1, h z⟩ : CS χ)) = fun z => Ψ (oc cs z) := funext fun z => Subtype.ext (by rw [hΨ z, ← hPP P hP])
    rw [e]
    have h1 : IsQuotientCoveringMap (fun z : Reg cs => Ψ (oc cs z)) W := HOLALL.oc_cov.homeomorph_comp Ψ
    exact ⟨h1.isCoveringMap, h1, Ψ.surjective.comp (oc_surj cs)⟩
  · rw [P_fib hM hk hP]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩, fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩⟩
  · intro z₀ h0 c' hc' g hg Q hQ c hc β K hK hβ
    obtain rfl := (isK_GG hM hc K).1 hK
    let N := (Gm cs (QGFan.op χ) c c').map ((↑) : ℝ → ℂ)
    let N' := (Gm cs χ c' c).map ((↑) : ℝ → ℂ)
    let L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.ofLinearMap ((-Complex.I) • N.mulVecLin) (Complex.I • N'.mulVecLin)
      (LinearMap.ext fun w => by
        show (-Complex.I) • N.mulVec (Complex.I • N'.mulVec w) = w
        rw [Matrix.mulVec_smul, mat_inv (Gm_op' cs χ hM hc' hc), smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul])
      (LinearMap.ext fun w => by
        show Complex.I • N'.mulVec ((-Complex.I) • N.mulVec w) = w
        rw [Matrix.mulVec_smul, mat_inv (Gm_op cs χ hM hc' hc), smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul])
    refine ⟨L, ?_⟩
    filter_upwards [flat_eq hM hk hP h0 hc' hg (α := (⟨c, hc⟩, β)) hβ hQ] with z hz i
    have h1 : L (Q z) = (-Complex.I) • ic (wm χ (⟨c, hc⟩, β) (P z)) := by
      rw [hz]
      show (-Complex.I) • N.mulVec (N'.mulVec _) = _
      rw [mat_inv (Gm_op' cs χ hM hc' hc)]
    rw [h1]
    show wm χ (⟨c, hc⟩, β) (P z) i = starRingEnd ℂ (-Complex.I * (Complex.I * starRingEnd ℂ (wm χ (⟨c, hc⟩, β) (P z) i)))
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.conj_conj]

end Fa
end APPB
