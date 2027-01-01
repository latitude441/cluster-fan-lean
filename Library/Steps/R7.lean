/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R6
public import Library.Steps.R4
public import Library.Steps.G5
public import Library.Steps.G1
public import Library.Steps.G2
public import Library.Steps.F2bc
public import Library.Steps.F2a
public import Library.Steps.Lyr
public import Library.Steps.G4
public import Library.Steps.R2
public import Library.Steps.R5
public import Library.Steps.W2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R7

open F26

/-- a cluster face `S` is new (for `q`) if `N(q)` does not meet `Φ_S`: -/
def IsNew {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (S : Finset (B →₀ ℝ)) : Prop :=
  ∀ γ ∈ R0.NQ cs q, γ ∉ G3.PhiS χ e S

/-- the set `{v ∈ H : S(v) is new}` for a set `H` (in Theorem 7.7 `H = B̂`): -/
def NewSet {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (H : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {v | v ∈ H ∧ ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ IsNew χ e q S}

/-- let `C` be a chart cone, `g ∈ G` with `g⁻¹ C = Ĉ` (that is,
`g⁻¹ C ⊆ D_q`), and `X` a connected component of `{v ∈ Ĉ : S(v) is new}`.  If `S(v)` is realised at `g` for one
`v ∈ X`, then for all `v ∈ X`.  Connectedness is taken in `B → ℝ` (product topology, the Euclidean topology of `V`): `v` and
`v₀` lie in one component iff the coordinate vector of `v` lies in the connected component, in the image of the set, of that
of `v₀`. -/
def UNIT_R7 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C →
    ∀ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C ⊆ R2.Dq χ e q →
    ∀ v₀ ∈ NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C),
    ∀ v ∈ NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C),
      ((v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (v₀ : B → ℝ)) →
      (∃ S₀ : Finset (B →₀ ℝ), G4.IsCarrier χ e v₀ S₀ ∧ R0B.IsRealised χ e u g S₀) →
      ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S → R0B.IsRealised χ e u g S

end R7

namespace HXR7

open F26

/-- Topological step: a predicate `P` that is locally constant on `A` (in the sense `∀ᶠ y in 𝓝 x, y ∈ A → (P y ↔ P x)`) and
holds at one point of a preconnected `X ⊆ A` holds on all of `X`. -/
theorem topo_const {E : Type*} [TopologicalSpace E] {A X : Set E} (hX : IsPreconnected X) (hXA : X ⊆ A)
    {P : E → Prop} (hloc : ∀ x ∈ A, ∀ᶠ y in nhds x, y ∈ A → (P y ↔ P x)) {x0 : E} (hx0 : x0 ∈ X) (hP : P x0) :
    ∀ x ∈ X, P x := by
  have hu : IsOpen {x | ∀ᶠ y in nhds x, y ∈ A → P y} := isOpen_setOf_eventually_nhds
  have hv : IsOpen {x | ∀ᶠ y in nhds x, y ∈ A → ¬ P y} := isOpen_setOf_eventually_nhds
  have hcov : X ⊆ {x | ∀ᶠ y in nhds x, y ∈ A → P y} ∪ {x | ∀ᶠ y in nhds x, y ∈ A → ¬ P y} := by
    intro x hx
    have h := hloc x (hXA hx)
    by_cases hpx : P x
    · left
      exact h.mono fun y hy hyA => (hy hyA).2 hpx
    · right
      exact h.mono fun y hy hyA hpy => hpx ((hy hyA).1 hpy)
  have hdisj : X ∩ ({x | ∀ᶠ y in nhds x, y ∈ A → P y} ∩ {x | ∀ᶠ y in nhds x, y ∈ A → ¬ P y}) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, h1, h2⟩
    have h3 := (h1.and h2).self_of_nhds
    exact h3.2 (hXA hx) (h3.1 (hXA hx))
  rcases isPreconnected_iff_subset_of_disjoint.1 hX _ _ hu hv hcov hdisj with h | h
  · intro x hx
    exact (h hx).self_of_nhds (hXA hx)
  · exact absurd hP ((h hx0).self_of_nhds (hXA hx0))

theorem ball_mem {B : Type} [Fintype B] (x : B → ℝ) {ε : ℝ} (hε : 0 < ε) :
    {y : B → ℝ | ∀ i, |y i - x i| < ε} ∈ nhds x := by
  have h : {y : B → ℝ | ∀ i, |y i - x i| < ε} = Metric.ball x ε := by
    ext y
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_pi_lt_iff hε, Real.dist_eq]
  rw [h]
  exact Metric.ball_mem_nhds x hε

/-- The connectedness argument: if the predicate `Pv` is locally constant on `N` (for the sup-distance of coordinates), it is
constant on the part of `N` in one connected component (in `B → ℝ`) of the image of `N`. -/
theorem main_gen {B : Type} [Fintype B] {N : Set (B →₀ ℝ)} {Pv : (B →₀ ℝ) → Prop}
    (hloc : ∀ w ∈ N, ∃ ε : ℝ, 0 < ε ∧ ∀ w' ∈ N, (∀ i : B, |w' i - w i| < ε) → (Pv w ↔ Pv w'))
    {v₀ v : B →₀ ℝ} (hv₀ : v₀ ∈ N)
    (hcomp : (v : B → ℝ) ∈ connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) '' N) (v₀ : B → ℝ))
    (h0 : Pv v₀) : Pv v := by
  have hinj : Function.Injective (fun x : B →₀ ℝ => (x : B → ℝ)) := DFunLike.coe_injective
  let P : (B → ℝ) → Prop := fun y => ∃ w ∈ N, (w : B → ℝ) = y ∧ Pv w
  have hP : ∀ w ∈ N, P (w : B → ℝ) ↔ Pv w := by
    intro w hw
    constructor
    · rintro ⟨w2, hw2, he, hp⟩
      have h2 : w2 = w := hinj he
      rw [h2] at hp
      exact hp
    · intro hp
      exact ⟨w, hw, rfl, hp⟩
  have hmem : (v : B → ℝ) ∈ (fun x : B →₀ ℝ => (x : B → ℝ)) '' N := connectedComponentIn_subset _ _ hcomp
  obtain ⟨vv, hvvN, hvv⟩ := hmem
  have hvv' : vv = v := hinj hvv
  subst hvv'
  have key := topo_const (A := (fun x : B →₀ ℝ => (x : B → ℝ)) '' N)
    (X := connectedComponentIn ((fun x : B →₀ ℝ => (x : B → ℝ)) '' N) (v₀ : B → ℝ))
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (P := P) ?_
    (mem_connectedComponentIn ⟨v₀, hv₀, rfl⟩) ((hP v₀ hv₀).2 h0) (vv : B → ℝ) hcomp
  · exact (hP vv hvvN).1 key
  · rintro x ⟨w, hw, rfl⟩
    obtain ⟨ε, hε, hεw⟩ := hloc w hw
    filter_upwards [ball_mem (w : B → ℝ) hε] with y hy hyA
    obtain ⟨w', hw', rfl⟩ := hyA
    show P (w' : B → ℝ) ↔ P (w : B → ℝ)
    rw [hP w' hw', hP w hw]
    exact (hεw w' hw' hy).symm

section Gen

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- A face of `S(v)`: -/
theorem carriers_eq (χ : Bicolouring cs) (e : Bool) {y : B →₀ ℝ} {S S' : Finset (B →₀ ℝ)}
    (h : G4.IsCarrier χ e y S) (h' : G4.IsCarrier χ e y S') : S = S' := by
  obtain ⟨hSg, t, ht, hsum⟩ := h
  obtain ⟨hSg', t', ht', hsum'⟩ := h'
  exact ((F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).2 S hSg S' hSg' t t' ht ht' (hsum.symm.trans hsum')).1

theorem realised_of_Phi (χ : Bicolouring cs) (e : Bool) {q v : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {u g : W}
    (hu : R0B.IsElliptic cs q u) (hg : g ∈ R0B.Stab cs q) (hv : v ∈ R0.C0 χ e) {S : Finset (B →₀ ℝ)}
    (hS : G4.IsCarrier χ e v S)
    (hgv : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) v = -v)
    (hΦ : ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ v = 0 → ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0) :
    R0B.IsRealised χ e u g S := by
  obtain ⟨hSg, t, ht, hsum⟩ := hS
  intro b hb
  have hzs : R0B.conj u g ∈ R0B.Stab cs q :=
    HXR4Aux.stab_mul (HXR4Aux.stab_mul (HXR4Aux.stab_inv hg) hu.1) hg
  have hwst : χ.prod e * R0B.conj u g ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.cJ_stab χ e hq) hzs
  have hwv : CoxeterSystem.geometricRepresentation cs (χ.prod e * R0B.conj u g) v = v := by
    rw [F26.Glue.geometricRepresentation_mul_apply, hgv, map_neg, HXR4Aux.cJ_neg χ e hv, neg_neg]
  have h1 := HXR4Aux.fix_lam χ e hΦ hwst hwv b hb
  rw [F26.Glue.geometricRepresentation_mul_apply] at h1
  have h2 : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (E1.lamP (Glue.toF16 χ) e b) =
      CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP (Glue.toF16 χ) e b) := by
    have h3 := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod e)) h1
    rwa [← F26.Glue.geometricRepresentation_mul_apply, F26.Glue.prod_mul_self,
      F26.Glue.geometricRepresentation_one_apply] at h3
  show CoxeterSystem.geometricRepresentation cs (R0B.conj u g) (E1.lamP (Glue.toF16 χ) e b) = _
  rw [h2, HXR4Aux.lamF χ e hv hSg ht hsum hb, neg_neg]

/-- The hat of a chart cone: -/
theorem hat_props (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool)
    {q : B →₀ ℝ} (hq : R0.IsBlockVec χ e q) {u : W} {C : Set (B →₀ ℝ)} (hC : R6.IsChartCone χ e q u C)
    {g : W} (hg : g ∈ R0B.Stab cs q)
    (hgD : (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C ⊆ R2.Dq χ e q) :
    ∀ x ∈ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C,
      x ∈ R2.Dq χ e q ∧ x ∈ R0.C0 χ e ∧
      CoxeterSystem.geometricRepresentation cs (R0B.conj u g) x = -x := by
  obtain ⟨hFan, hL, h, hh, hhD, hhC⟩ := hC
  rintro _ ⟨y, hy, rfl⟩
  have hgy : CoxeterSystem.geometricRepresentation cs g⁻¹ y ∈ R2.Dq χ e q := hgD ⟨y, hy, rfl⟩
  refine ⟨hgy, ?_, ?_⟩
  · have hmul : h⁻¹ * g ∈ R0B.Stab cs q := HXR4Aux.stab_mul (HXR4Aux.stab_inv hh) hg
    have hmem : CoxeterSystem.geometricRepresentation cs (h⁻¹ * g)
        (CoxeterSystem.geometricRepresentation cs g⁻¹ y) ∈ R2.Dq χ e q := by
      rw [HXR5.rep_mul, HXR5.rep_rep_inv]
      exact hhD ⟨y, hy, rfl⟩
    have h1 := HXR5.face_fix cs q (HXR6.Dq_isFan hirr hcard χ e hq) hmul hgy hmem
    rw [HXR5.rep_mul, HXR5.rep_rep_inv] at h1
    rw [← h1]
    exact hhC ⟨y, hy, rfl⟩
  · have hyL : CoxeterSystem.geometricRepresentation cs u y = -y := hL hy
    show CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) (CoxeterSystem.geometricRepresentation cs g⁻¹ y) = _
    rw [HXR5.rep_mul, HXR5.rep_mul, HXR5.rep_rep_inv, hyL, map_neg]

end Gen

end HXR7

namespace HXR7

open F26

section Gen2

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The open step of the proof of Theorem 7.7: near a point `v` of `C_0` with a new realised face `S`, every root of `Φ_q` that
is orthogonal to a point `v'` of `D_q` near `v` lies in `Φ_{S'}` for every face `S'` of `v'`. -/
theorem open_step (hirr : IsIrreducible M) (hcard : 1 < Fintype.card B) (χ : Bicolouring cs) (e : Bool) {q : B →₀ ℝ}
    (hq : R0.IsBlockVec χ e q) {u : W} (hu : R0B.IsElliptic cs q u) {g : W} (hg : g ∈ R0B.Stab cs q)
    {v : B →₀ ℝ} (hv0 : v ∈ R0.C0 χ e) {S : Finset (B →₀ ℝ)} (hS : G4.IsCarrier χ e v S)
    (hnew : R7.IsNew χ e q S) (hreal : R0B.IsRealised χ e u g S)
    (hgv : CoxeterSystem.geometricRepresentation cs (R0B.conj u g) v = -v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v' ∈ R2.Dq χ e q, (∀ i : B, |v' i - v i| < ε) →
      ∀ S' : Finset (B →₀ ℝ), G4.IsCarrier χ e v' S' → ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ v' = 0 →
        ∀ b ∈ S', E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 := by
  classical
  have hR4 := ((R4.unitProof_R4 B W M cs hirr hcard χ e q hq u hu v hv0 S hS g hg hgv).2 hreal).1
  obtain ⟨ε₁, hε₁, hnr⟩ := HXG5Aux.near_roots cs v
  have hG5 := (G5.unitProof_G5 B W M cs χ e v S hS).2.2
  have hrf : (roots cs).Finite := HXG5Aux.roots_fin cs
  have hc : ∀ γ ∈ hrf.toFinset, ∃ ε : ℝ, 0 < ε ∧ (γ ∈ G5.Ro χ e v → ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) →
      (x ∈ G2.Wall χ e γ ↔ E1.formP M γ x = 0 ∧
        ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → Ψ ⊆ G3.PhiS χ e S → G1.IsNonBasic cs Ψ γ →
          ∀ β₁ : B →₀ ℝ, G2.IsFirst χ e Ψ β₁ → E1.formP M β₁ x ≤ 0)) := by
    intro γ _
    by_cases hγ : γ ∈ G5.Ro χ e v
    · obtain ⟨ε, hε, hx⟩ := hG5 γ hγ
      exact ⟨ε, hε, fun _ x hx' => (hx x hx').1⟩
    · exact ⟨1, one_pos, fun h => absurd h hγ⟩
  choose! εf hεf hεP using hc
  obtain ⟨ε₂, hε₂, hε₂f⟩ := HXG5Aux.pos_min hrf.toFinset εf hεf
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro v' hv'D hnear S' hS' γ hγ hγv' b hb
  have hnear1 : ∀ i : B, |v' i - v i| < ε₁ := fun i => lt_of_lt_of_le (hnear i) (min_le_left _ _)
  have hnear2 : ∀ i : B, |v' i - v i| < ε₂ := fun i => lt_of_lt_of_le (hnear i) (min_le_right _ _)
  have key : ∀ γ ∈ R0.PhiQpos cs q, E1.formP M γ v' = 0 → γ ∈ G3.PhiS χ e S' := by
    intro γ hγp hγv'
    have hγpos : γ ∈ positiveRoots cs := hγp.1
    have hγroots : γ ∈ roots cs := hγpos.1
    have hγv : E1.formP M γ v = 0 := by
      by_contra hne
      have h := hnr v' hnear1 γ hγroots hne
      rw [hγv', zero_sub, abs_neg] at h
      exact lt_irrefl _ h
    have hγS : γ ∈ G3.PhiS χ e S := hR4 γ ⟨hγroots, hγp.2⟩ hγv
    have hwall : v ∈ G2.Wall χ e γ := ((G4.unitProof_G4 B W M cs χ e γ hγpos).1 v S hS).1 hγS
    have hRo : γ ∈ G5.Ro χ e v := ⟨hγpos, hwall⟩
    have hmemF : γ ∈ hrf.toFinset := hrf.mem_toFinset.2 hγroots
    have hW := (hεP γ hmemF hRo v' (fun i => lt_trans (hnear2 i) (hε₂f γ hmemF))).2 ⟨hγv', ?_⟩
    · exact ((G4.unitProof_G4 B W M cs χ e γ hγpos).1 v' S' hS').2 hW
    · intro Ψ hΨ hΨS hnb β₁ hfirst
      obtain ⟨hb1, β₂, hb2, hne, hE⟩ := hfirst
      have hγnb : G1.IsNonBasic cs Ψ γ := hnb
      obtain ⟨a, a', ha, ha', hγeq⟩ := HXG2Aux.rank2 hΨ hγnb hb1 hb2 hne
      obtain ⟨c, c', hc0, hc', hγeq2⟩ := HXG2Aux.rank2 hΨ hγnb hb2 hb1 hne.symm
      have h0 : (a - c') • β₁ + (a' - c) • β₂ = (a • β₁ + a' • β₂) - (c • β₂ + c' • β₁) := by
        simp only [sub_smul]
        abel
      have hind := HXG2Aux.indep hb1 hb2 hne (a - c') (a' - c) (by
        rw [h0, ← hγeq, ← hγeq2, sub_self])
      have hac : a' = c := by linarith [hind.2]
      have ha'pos : 0 < a' := by rw [hac]; exact hc0
      have hq1 : 0 ≤ E1.formP M β₁ q := by
        by_contra hlt
        push_neg at hlt
        exact hnew β₁ ⟨hb1.2.1, hlt⟩ (hΨS hb1.1)
      have hq2 : 0 ≤ E1.formP M β₂ q := by
        by_contra hlt
        push_neg at hlt
        exact hnew β₂ ⟨hb2.2.1, hlt⟩ (hΨS hb2.1)
      have hγq : E1.formP M γ q = 0 := hγp.2
      rw [hγeq, HXG2Aux.formP_comb] at hγq
      have hx0 : E1.formP M β₁ q = 0 := by
        by_contra hne0
        have hxp : 0 < E1.formP M β₁ q := lt_of_le_of_ne hq1 (Ne.symm hne0)
        nlinarith [mul_pos ha hxp, mul_nonneg ha'pos.le hq2]
      have hy0 : E1.formP M β₂ q = 0 := by
        by_contra hne0
        have hyp : 0 < E1.formP M β₂ q := lt_of_le_of_ne hq2 (Ne.symm hne0)
        nlinarith [mul_pos ha'pos hyp, mul_nonneg ha.le hq1]
      have hLYR := LYR.unitProof_LYR B W M cs hirr χ e
      obtain ⟨s1, hs1⟩ := (hLYR.2.2.1 β₁ hb1.2.1).exists
      obtain ⟨s2, hs2⟩ := (hLYR.2.2.1 β₂ hb2.2.1).exists
      have hlt : s1 < s2 := by
        obtain ⟨β1', β2', hne', hbas, hE1, hE2, -, hlay⟩ :=
          G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨γ, hγnb⟩
        rcases (hbas β₁).1 hb1 with h1 | h1 <;> rcases (hbas β₂).1 hb2 with h2 | h2
        · exact absurd (h2.trans h1.symm) hne
        · rw [h1] at hs1
          rw [h2] at hs2
          exact hlay hirr s1 s2 hs1 hs2
        · rw [h1, h2] at hE
          exact absurd hE (not_lt.2 hE2)
        · exact absurd (h2.trans h1.symm) hne
      have h1D := hv'D.2 β₁ ⟨hb1.2.1, hx0⟩ s1 hs1
      have h2D := hv'D.2 β₂ ⟨hb2.2.1, hy0⟩ s2 hs2
      by_cases hm : s1 ≤ χ.order / 2
      · exact h1D.1 hm
      · have hm1 : χ.order / 2 < s1 := not_le.1 hm
        have a2 := h2D.2 (lt_trans hm1 hlt)
        have hz : E1.formP M γ v' = 0 := hγv'
        rw [hγeq, HXG2Aux.formP_comb] at hz
        by_contra hx
        push_neg at hx
        nlinarith [mul_pos ha hx, mul_nonneg ha'pos.le a2]
  rcases HXG1Aux.pos_or_neg hγ.1 with hpos | hneg
  · exact (key γ ⟨⟨hγ.1, hpos⟩, hγ.2⟩ hγv').2 b hb
  · have hneg' := HXR6.neg_phiq hγ
    have h := (key (-γ) ⟨⟨hneg'.1, hneg⟩, hneg'.2⟩
      (by rw [HXR4Aux.formP_neg_left, hγv', neg_zero])).2 b hb
    rw [HXR4Aux.formP_neg_left, neg_eq_zero] at h
    exact h

end Gen2

end HXR7

open F26

theorem R7.unitProof_R7 : R7.UNIT_R7 := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu C hC g hg hgC v₀ hv₀ v hv hcomp hreal₀ S hS
  classical
  have hHp := HXR7.hat_props hirr hcard χ e hq hC hg hgC
  let Pv : (B →₀ ℝ) → Prop := fun w => ∀ S' : Finset (B →₀ ℝ), G4.IsCarrier χ e w S' → R0B.IsRealised χ e u g S'
  have hloc : ∀ w ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C),
      ∃ ε : ℝ, 0 < ε ∧ ∀ w' ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C),
        (∀ i : B, |w' i - w i| < ε) → (Pv w ↔ Pv w') := by
    intro w hw
    obtain ⟨hwH, S1, hS1, hnew1⟩ := hw
    obtain ⟨hwD, hw0, hwg⟩ := hHp w hwH
    by_cases hPw : Pv w
    · obtain ⟨ε, hε, hεw⟩ := HXR7.open_step hirr hcard χ e hq hu hg hw0 hS1 hnew1 (hPw S1 hS1) hwg
      refine ⟨ε, hε, fun w' hw' hnear => ⟨fun _ => ?_, fun _ => hPw⟩⟩
      obtain ⟨hw'H, -⟩ := hw'
      obtain ⟨hw'D, hw'0, hw'g⟩ := hHp w' hw'H
      intro S2 hS2
      exact HXR7.realised_of_Phi χ e hq hu hg hw'0 hS2 hw'g
        (fun γ hγ hγv b hb => hεw w' hw'D hnear S2 hS2 γ hγ hγv b hb)
    · obtain ⟨hSg1, t1, ht1, hsum1⟩ := hS1
      obtain ⟨ε, hε, hεP⟩ := (F2BC.unitProof_F2BC B W M cs (Glue.toF16 χ) e).2.2 w S1 hSg1 t1 ht1 hsum1
      refine ⟨ε, hε, fun w' hw' hnear => ⟨fun h => absurd h hPw, fun hP' => ?_⟩⟩
      obtain ⟨-, S', hS', -⟩ := hw'
      obtain ⟨hT', t', ht', hsum'⟩ := hS'
      have hsub : S1 ⊆ S' := hεP w' hnear S' hT' t' ht' hsum'
      have hr : R0B.IsRealised χ e u g S' := hP' S' ⟨hT', t', ht', hsum'⟩
      intro S2 hS2
      have h12 := HXR7.carriers_eq χ e hS2 ⟨hSg1, t1, ht1, hsum1⟩
      rw [h12]
      exact fun b hb => hr b (hsub hb)
  have hPv0 : Pv v₀ := by
    obtain ⟨S₀, hS₀, hr₀⟩ := hreal₀
    intro S2 hS2
    have h12 := HXR7.carriers_eq χ e hS2 hS₀
    rw [h12]
    exact hr₀
  exact HXR7.main_gen hloc hv₀ hcomp hPv0 S hS
