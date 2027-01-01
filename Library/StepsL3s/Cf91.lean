/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXNQ

open F1 F16 F18 HXT486 HXRF

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `c_J`: the product of the simple reflections of `J`, the colour of `N_F` (white for `F = S`, black for `F = SR`; as `InJ`). -/
noncomputable def cJ (Q : CoxFactor) (F : F16.Refl) : Q.G :=
  Q.chi.prod (match F with | F16.Refl.S => false | F16.Refl.SR => true)

/-- a nonempty face of `U_β` not in `O_β`. -/
def NewNEFace (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  ∃ σ ∈ Ublk Q F u δ L b, σ.Nonempty ∧ σ ∉ Oblk Q F u δ L tb b

/-- for every N-free block
`Q_L b` with a new nonempty face of a member in twisted normal form of a Weyl factor, every frame `y ∈ Q_L b c_w` of the block has
`Fix(y⁻¹ p y) ⊆ Fix(c_J δ)`. -/
def FixInc : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), IsCryst Q → IsColDiag Q δ →
    δ * δ = 1 → IsNF Q L u δ → ∀ tb, IsBlockOrder Q L tb → ∀ b, Ablk Q F u δ L b = ∅ → NewNEFace Q F u δ L tb b →
      ∀ y, (∃ g ∈ F16.parabolic Q.cs ↑L, y = g * b * cw Q) → ∀ x,
        grp Q y⁻¹ (pLin Q u δ (grp Q y x)) = x → grp Q (cJ Q F) (dlin Q δ x) = x

end HXNQ

namespace HXAP

open F1 F16 F18 HXT486 HXRF

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `V_I = span{α_i : i ∈ I}`. -/
noncomputable def VI (Q : CoxFactor) (I : Finset Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ ((fun i => simpleRoot i) '' (↑I : Set Q.B))

/-- `b = dim Fix(-p)`, `p = pLin Q u δ` (`Fix(-p)` = the kernel of `p + 1`). -/
noncomputable def bdim (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (pLin Q u δ + LinearMap.id))

/-- `x ∈ M = Fix(-h)`, `h = c_J D`: `c_J (D x) = -x`. -/
def InM (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) (x : Q.B →₀ ℝ) : Prop :=
  grp Q (HXNQ.cJ Q F) (dlin Q δ x) = -x

/-- `x ∈ M` and `ε_j (x, α_j) ≥ 0` for every `j ∈ J`. -/
def InC (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) (x : Q.B →₀ ℝ) : Prop :=
  InM Q F δ x ∧ ∀ j, InJ Q F j → 0 ≤ epsJ F * bf Q x (simpleRoot j)

def InNdisc (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (z : Q.G) (x : Q.B →₀ ℝ) : Prop :=
  grp Q z⁻¹ (pLin Q u δ (grp Q z x)) = -x ∧ ∀ m, InM Q F δ m → bf Q x m = 0

def InX (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (z : Q.G) (x : Q.B →₀ ℝ) : Prop :=
  InC Q F δ x ∧ ∀ d, IsPosRoot Q d → InNdisc Q F u δ z d → ⇑x ∈ HXU06.SigmaT Q d

def NewZVtx (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G) : Prop :=
  ∃ A, ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b ∧ InSheet Q (z * (cw Q)⁻¹) {A} ∧
    ({A} : Finset (AtomOf (CPFVtx Q.B))) ∉ Oblk Q F u δ L tb b

/-- every connected component of every sheet `g * b` (`g ∈ Q_L`) of `β = Q_L b` holds an old
vertex: every vertex of the sheet is joined, by a path of edges (two-atom faces of `U_β`) of the same sheet, to a vertex in `O_β`. -/
def Sheet0 (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B) (tb : Q.G → ℕ) (b : Q.G) : Prop :=
  ∀ g ∈ F16.parabolic Q.cs ↑L, ∀ A : AtomOf (CPFVtx Q.B),
    ({A} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b → InSheet Q (g * b) {A} →
      ∃ A', ({A'} : Finset (AtomOf (CPFVtx Q.B))) ∈ Oblk Q F u δ L tb b ∧
        Relation.ReflTransGen (fun x y => ({x, y} : Finset (AtomOf (CPFVtx Q.B))) ∈ Ublk Q F u δ L b ∧
          InSheet Q (g * b) {x, y}) A A'

-- with its final newline)

def AVGPAR : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B), IsColDiag Q δ → δ * δ = 1 →
    IsNF Q L u δ → (∀ x, pLin Q u δ (pLin Q u δ x) = x) → 3 ≤ bdim Q u δ → dim (piece Q (some F) u δ) = 1 →
      ∀ tb, IsBlockOrder Q L tb → ∀ b z, IsBlockMin Q L b z → IsCoreBlock Q F u δ L b z → z ≠ 1 →
        NewZVtx Q F u δ L tb b z →
          ∀ I : Finset Q.B, (∀ i, i ∈ I ↔ δ i ∈ I) → (∀ j, InJ Q F j → j ∈ I) →
            (∀ x, InNdisc Q F u δ z x → x ∈ VI Q I) →
            ∀ lamL : Q.B →₀ ℝ, (∀ i, 0 ≤ bf Q lamL (simpleRoot i)) → (∀ i, bf Q lamL (simpleRoot i) = 0 ↔ i ∈ L) →
              (∃ i ∈ I, bf Q (grp Q z⁻¹ lamL) (simpleRoot i) ≠ 0) →
              (∀ i ∈ I, bf Q (grp Q z⁻¹ lamL + dlin Q δ (grp Q z⁻¹ lamL)) (simpleRoot i) ≤ 0) →
                (∃ η, InNinv Q z η ∧ ∃ x, x ≠ 0 ∧ InX Q F u δ z x ∧ ⇑x ∈ HXU06.SigmaT Q η) ∧
                  Sheet0 Q F u δ L tb b

end HXAP

namespace HXAPC

open F1 F16 F18 HXT486 HXRF
open scoped NNReal

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- its hypotheses, verbatim and in the same order. -/
def APSetting (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B) (tb : Q.G → ℕ)
    (b z : Q.G) : Prop :=
  IsColDiag Q δ ∧ δ * δ = 1 ∧ IsNF Q L u δ ∧ (∀ x, pLin Q u δ (pLin Q u δ x) = x) ∧ 3 ≤ HXAP.bdim Q u δ ∧
    dim (piece Q (some F) u δ) = 1 ∧ IsBlockOrder Q L tb ∧ IsBlockMin Q L b z ∧ IsCoreBlock Q F u δ L b z ∧ z ≠ 1 ∧
      HXAP.NewZVtx Q F u δ L tb b z

/-- Fomin-Zelevinsky, Ann. of Math. 158 (2003), Theorem 1.10; Reading-Speyer, J. Eur. Math. Soc. 11
(2009), Section 5 and Theorem 9.1]: the cluster fan is complete -- for every finite irreducible Coxeter factor, every vector
of `V` (root coordinates) is a nonnegative combination of the roots of one face of the cluster complex `gammaC`. -/
def CLUSTERFAN : Prop :=
  ∀ (Q : CoxFactor) (x : Q.B →₀ ℝ), ∃ T ∈ gammaC Q.chi, ∃ c : (Q.B →₀ ℝ) → ℝ≥0, x = ∑ a ∈ T, c a • a

/-- `M = Fix(-h)`, `h = c_J D`, as a subspace: -/
noncomputable def Msub (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker ((grp Q (HXNQ.cJ Q F)).comp (dlin Q δ) + LinearMap.id)

/-- A fan of closed cones (`ℝ≥0`-submodules) in `V`, containing the origin cone, in which a cone meets another cone in a face
of it (if `x, y ∈ K` and `x + y ∈ G` then `x ∈ G`). -/
structure SubsystemFan (Q : CoxFactor) where
  cones : Set (Submodule ℝ≥0 (Q.B →₀ ℝ))
  origin : ⊥ ∈ cones
  face : ∀ K ∈ cones, ∀ G ∈ cones, ∀ x ∈ K, ∀ y ∈ K, x + y ∈ G → x ∈ G

/-- `y` lies in the closed face of the Coxeter fan of `Q_I` (in `V_I`) whose relative interior holds `m`: `y ∈ V_I`, and every
positive root `r` of `Φ_I` that is `≥ 0` (resp. `≤ 0`) at `m` is `≥ 0` (resp. `≤ 0`) at `y`. -/
def InChamberFace (Q : CoxFactor) (I : Finset Q.B) (m y : Q.B →₀ ℝ) : Prop :=
  y ∈ HXAP.VI Q I ∧ ∀ r, IsPosRoot Q r → r ∈ HXAP.VI Q I →
    (0 ≤ bf Q r m → 0 ≤ bf Q r y) ∧ (bf Q r m ≤ 0 → bf Q r y ≤ 0)

/-- `U` is a flat of `Q_I`: the points of `V_I` on a set of root hyperplanes of positive roots of `Φ_I`. -/
def RootFlat (Q : CoxFactor) (I : Finset Q.B) (U : Submodule ℝ (Q.B →₀ ℝ)) : Prop :=
  ∃ A : Set (Q.B →₀ ℝ), (∀ r ∈ A, IsPosRoot Q r ∧ r ∈ HXAP.VI Q I) ∧
    ∀ x, x ∈ U ↔ x ∈ HXAP.VI Q I ∧ ∀ r ∈ A, bf Q r x = 0

/-- every
subface cone and its `D`-image is a cone of `G`; the span of every set of its rays is a flat of `Q_I`. -/
structure ChamberPatch (Q : CoxFactor) (I : Finset Q.B) (G : SubsystemFan Q) (δ : Equiv.Perm Q.B)
    (m : Q.B →₀ ℝ) (n : ℕ) where
  ray : Fin n → Q.B →₀ ℝ
  independent : LinearIndependent ℝ ray
  unitLength : ∀ i, bf Q (ray i) (ray i) = 1
  interior : ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ m = ∑ i, t i • ray i
  chamber : ∀ y, InChamberFace Q I m y ↔
    ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ y = ∑ i, t i • ray i
  faces : ∀ S : Set (Fin n), Submodule.span ℝ≥0 (ray '' S) ∈ G.cones
  images : ∀ S : Set (Fin n), Submodule.span ℝ≥0 ((fun i => dlin Q δ (ray i)) '' S) ∈ G.cones
  flats : ∀ S : Set (Fin n), RootFlat Q I (Submodule.span ℝ (ray '' S))

/-- The germ of `G` at a point `p` of `M` (the signed Perron point): for every direction `v` of `M`, the points `p + t v`,
`0 < t` small, satisfy every `J`-inequality strictly and carry a `ChamberPatch`. -/
def PerronFaces (Q : CoxFactor) (F : F16.Refl) (δ : Equiv.Perm Q.B) (I : Finset Q.B) (G : SubsystemFan Q) : Prop :=
  ∃ p, HXAP.InM Q F δ p ∧ ∀ v, HXAP.InM Q F δ v →
    ∃ e > (0 : ℝ), ∀ t ∈ Set.Ioo 0 e,
      (∀ j, InJ Q F j → 0 < epsJ F * bf Q (p + t • v) (simpleRoot j)) ∧
      ∃ n, Nonempty (ChamberPatch Q I G δ (p + t • v) n)

/-- `w = pr_I y`, the orthogonal projection onto `V_I`: `w ∈ V_I` and `(w, α_i) = (y, α_i)` for every `i ∈ I` (unique, the form
being positive definite). -/
def IsParProj (Q : CoxFactor) (I : Finset Q.B) (y w : Q.B →₀ ℝ) : Prop :=
  w ∈ HXAP.VI Q I ∧ ∀ i ∈ I, bf Q w (simpleRoot i) = bf Q y (simpleRoot i)

end HXAPC

namespace HXRF.PERRONLOCAux

open F16 F18
open scoped NNReal

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem prod_coord (Q : CoxFactor) (c : Bool) (r : Q.B →₀ ℝ) (j : Q.B) :
    grp Q (Q.chi.prod c) r j =
      r j - (if Q.chi.colour j = c then 2 * bf Q (simpleRoot j) r else 0) := by
  classical
  unfold grp
  rw [F44.Bridge.prod_apply]
  simp [bf, simpleRoot, Finsupp.single_apply]

private theorem cw_lam (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    grp Q (cw Q) (lam Q a) = xv Q.chi a := by
  change (grp Q (cw Q) * grp Q (cw Q)) (xv Q.chi a) = _
  unfold grp cw
  rw [← map_mul, F44.Bridge.prod_mul_self, map_one]
  rfl

private theorem signed_coord (Q : CoxFactor) (a : Q.B →₀ ℝ) (j : Q.B) :
    2 * bf Q (simpleRoot j) (lam Q a) = if Q.chi.colour j then a j else -(a j) := by
  have heq : grp Q (Q.chi.prod false) (lam Q a) - grp Q (Q.chi.prod true) (lam Q a) = a := by
    rw [show Q.chi.prod false = cw Q from rfl, cw_lam]
    simpa only [map_mul, Module.End.mul_apply, lam, grp, cw] using F44.Bridge.xv_sub Q.cs Q.chi a
  have hj := DFunLike.congr_fun heq j
  rw [Finsupp.sub_apply, prod_coord, prod_coord] at hj
  cases hc : Q.chi.colour j <;> simp [hc] at hj ⊢ <;> linarith

private theorem bf_comm (Q : CoxFactor) (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x := by
  exact F16.Glue.geometricForm_comm x y

/-- The signed simple-root coordinates of a weight in the parabolic subsystem. -/
noncomputable def rootCoords (Q : CoxFactor) (I : Finset Q.B) :
    (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap.comp (LinearMap.pi fun j =>
    if j ∈ I then (if Q.chi.colour j then (2 : ℝ) else -2) •
      (CoxeterMatrix.geometricForm Q.M).flip (simpleRoot j) else 0)

theorem rootCoords_apply (Q : CoxFactor) (I : Finset Q.B) (w : Q.B →₀ ℝ) (j : Q.B) :
    rootCoords Q I w j = if j ∈ I then
      (if Q.chi.colour j then (2 : ℝ) else -2) * bf Q w (simpleRoot j) else 0 := by
  classical
  by_cases h : j ∈ I <;> cases hc : Q.chi.colour j <;> simp [rootCoords, bf, h, hc]

theorem rootCoords_of_proj (Q : CoxFactor) (I : Finset Q.B) (a w : Q.B →₀ ℝ)
    (hw : HXAPC.IsParProj Q I (lam Q a) w) :
    rootCoords Q I w = a.filter (· ∈ I) := by
  ext j
  rw [rootCoords_apply, Finsupp.filter_apply]
  by_cases hj : j ∈ I
  · simp only [ite_eq_left hj, hw.2 j hj, bf_comm Q (lam Q a) (simpleRoot j)]
    have h := signed_coord Q a j
    cases hc : Q.chi.colour j <;> simp [hc] at h ⊢ <;> linarith
  · simp [hj]

/-- Pull a root-coordinate cone back to weights in the parabolic span. -/
noncomputable def coneInVI (Q : CoxFactor) (I : Finset Q.B)
    (C : Submodule ℝ≥0 (Q.B →₀ ℝ)) : Submodule ℝ≥0 (Q.B →₀ ℝ) :=
  (HXAP.VI Q I).restrictScalars ℝ≥0 ⊓ C.comap ((rootCoords Q I).restrictScalars ℝ≥0)

theorem proj_mem_cone_iff (Q : CoxFactor) (I : Finset Q.B) (a w : Q.B →₀ ℝ)
    (hw : HXAPC.IsParProj Q I (lam Q (a.filter (· ∈ I))) w)
    (C : Submodule ℝ≥0 (Q.B →₀ ℝ)) :
    w ∈ coneInVI Q I C ↔ a.filter (· ∈ I) ∈ C := by
  change (w ∈ HXAP.VI Q I ∧ rootCoords Q I w ∈ C) ↔ _
  rw [rootCoords_of_proj Q I _ w hw, and_iff_right hw.1]
  convert Iff.rfl using 2
  ext j
  by_cases hj : j ∈ I <;> simp [hj]

theorem coneInVI_bot (Q : CoxFactor) (I : Finset Q.B) : coneInVI Q I ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  rintro x ⟨hx, hzero⟩
  change rootCoords Q I x = 0 at hzero
  change x = 0
  by_contra hn
  have hker : HXAP.VI Q I ≤ LinearMap.ker (CoxeterMatrix.geometricForm Q.M x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change bf Q x (simpleRoot j) = 0
    change j ∈ I at hj
    have hjzero := DFunLike.congr_fun hzero j
    rw [rootCoords_apply, ite_eq_left hj] at hjzero
    cases hc : Q.chi.colour j <;> simpa [hc] using hjzero
  exact (ne_of_gt (F16.Glue.geometricForm_pos Q.cs x hn)) (hker hx)

/-- Transport an ambient root-coordinate fan into the parabolic weight space. -/
noncomputable def restrictFan (Q : CoxFactor) (I : Finset Q.B) (A : HXAPC.SubsystemFan Q) :
    HXAPC.SubsystemFan Q where
  cones := coneInVI Q I '' A.cones
  origin := ⟨⊥, A.origin, coneInVI_bot Q I⟩
  face := by
    rintro _ ⟨K, hK, rfl⟩ _ ⟨G, hG, rfl⟩ x hx y hy hxy
    refine ⟨hx.1, A.face K hK G hG _ hx.2 _ hy.2 ?_⟩
    change rootCoords Q I x + rootCoords Q I y ∈ G
    rw [← map_add]
    exact hxy.2

noncomputable def rootCone (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) :
    Submodule ℝ≥0 (Q.B →₀ ℝ) :=
  Submodule.span ℝ≥0 (T : Set (Q.B →₀ ℝ))

/-- Ambient compatible faces supported on the parabolic nodes. -/
def supportedFaces (Q : CoxFactor) (I : Finset Q.B) : Set (Finset (Q.B →₀ ℝ)) :=
  {T | T ∈ F16.gammaC Q.chi ∧ ∀ a ∈ T, a.support ⊆ I}

theorem origin_in_rootCones (Q : CoxFactor) (I : Finset Q.B) :
    (⊥ : Submodule ℝ≥0 (Q.B →₀ ℝ)) ∈ rootCone Q '' supportedFaces Q I := by
  classical
  exact ⟨∅, by simp [supportedFaces, F16.gammaC], by simp [rootCone]⟩

private theorem rot_mem (Q : CoxFactor) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    Rphi Q.chi a ∈ aPos Q.cs := by
  exact F61.RankApi.IndepAux.Rphi_mem_aPos Q.cs Q.chi ha

private theorem rot_inj (Q : CoxFactor) :
    Set.InjOn (Rphi Q.chi) (aPos Q.cs : Set _) := by
  exact fun _ ha _ hb he => F61.RankApi.IndepAux.Rphi_injOn Q.cs Q.chi ha hb he

private theorem face_apos (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    {a} (ha : a ∈ T) : a ∈ aPos Q.cs := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hT
  exact hT.1 ha

private theorem face_compat (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    {a b} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) : Compat Q.chi a b := by
  classical
  simp only [gammaC, Finset.mem_filter] at hT
  exact hT.2 a ha b hb hne

private theorem iter_mem (Q : CoxFactor) {a} (ha : a ∈ aPos Q.cs) (k : ℕ) :
    (Rphi Q.chi)^[k] a ∈ aPos Q.cs := by
  induction k with
  | zero => exact ha
  | succ k ih => exact Function.iterate_succ_apply' _ _ _ ▸ rot_mem Q _ ih

private theorem iter_inj (Q : CoxFactor) (k : ℕ) :
    Set.InjOn ((Rphi Q.chi)^[k]) (aPos Q.cs : Set _) := by
  induction k with
  | zero => exact fun _ _ _ _ h => h
  | succ k ih =>
    intro a ha b hb h
    simp only [Function.iterate_succ_apply'] at h
    exact ih ha hb (rot_inj Q (iter_mem Q ha k) (iter_mem Q hb k) h)

private theorem neg_coord_root (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    {j} (hj : a j < 0) : a = -simpleRoot j := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨_, hnn⟩ | ⟨i, rfl⟩
  · exact False.elim ((hnn j).not_gt hj)
  · by_contra he
    have hij : i ≠ j := fun h => he (by rw [h])
    simp [simpleRoot, hij] at hj

private theorem orbit_sign (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (k : ℕ) (j : Q.B) :
    (∀ a ∈ T, 0 ≤ ((Rphi Q.chi)^[k] a) j) ∨ (∀ a ∈ T, ((Rphi Q.chi)^[k] a) j ≤ 0) := by
  classical
  by_cases h : ∀ a ∈ T, 0 ≤ ((Rphi Q.chi)^[k] a) j
  · exact Or.inl h
  · push Not at h
    obtain ⟨a, ha, hj⟩ := h
    have hm := face_apos Q hT ha
    have he := neg_coord_root Q (iter_mem Q hm k) hj
    refine Or.inr (fun b hb => ?_)
    by_cases hab : a = b
    · subst b
      exact hj.le
    · exact le_of_eq (((F49.C1Api.compat_c1 Q.cs Q.chi).2 a hm b (face_apos Q hT hb)
        k j he).1 (face_compat Q hT ha hb hab))

/-- The nonpositive coordinates of one colour, used to extend the rotation to cones. -/
private noncomputable def negPart (Q : CoxFactor) (c : Bool) (x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm (fun j =>
    if Q.chi.colour j = c then min (x j) 0 else 0)

private theorem negPart_apply (Q : CoxFactor) (c : Bool) (x : Q.B →₀ ℝ) (j : Q.B) :
    negPart Q c x j = if Q.chi.colour j = c then min (x j) 0 else 0 := rfl

private theorem negPart_zero (Q : CoxFactor) (c : Bool) {a} (ha : a ∈ aPos Q.cs)
    (h : ¬∃ i, Q.chi.colour i = c ∧ a = -simpleRoot i) : negPart Q c a = 0 := by
  ext j
  rw [negPart_apply]
  by_cases hj : Q.chi.colour j = c
  · have hn : 0 ≤ a j := le_of_not_gt (fun hn => h ⟨j, hj, neg_coord_root Q ha hn⟩)
    simp [hj, min_eq_right hn]
  · simp [hj]

private theorem negPart_negSimple (Q : CoxFactor) (c : Bool) (j : Q.B) (hj : Q.chi.colour j = c) :
    negPart Q c (-simpleRoot j) = -simpleRoot j := by
  ext i
  rw [negPart_apply]
  by_cases hi : j = i
  · subst i
    simp [hj, simpleRoot]
  · simp [simpleRoot, hi]

private theorem negPart_sum (Q : CoxFactor) (c : Bool) {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (f : (Q.B →₀ ℝ) → ℝ≥0) (k : ℕ) :
    negPart Q c (∑ a ∈ T, f a • (Rphi Q.chi)^[k] a) =
      ∑ a ∈ T, f a • negPart Q c ((Rphi Q.chi)^[k] a) := by
  classical
  ext j
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, negPart_apply, NNReal.smul_def,
    smul_eq_mul]
  by_cases hc : Q.chi.colour j = c
  · simp only [ite_eq_left hc]
    rcases orbit_sign Q hT k j with h | h
    · rw [min_eq_right (Finset.sum_nonneg (fun a ha => mul_nonneg (f a).coe_nonneg (h a ha)))]
      symm
      exact Finset.sum_eq_zero (fun a ha => by rw [min_eq_right (h a ha), mul_zero])
    · rw [min_eq_left (Finset.sum_nonpos (fun a ha => mul_nonpos_of_nonneg_of_nonpos (f a).coe_nonneg (h a ha)))]
      exact Finset.sum_congr rfl (fun a ha => by rw [min_eq_left (h a ha)])
  · simp [hc]

private theorem negPart_simple (Q : CoxFactor) (c : Bool) (j : Q.B) :
    negPart Q c (simpleRoot j) = 0 := by
  ext i
  by_cases hj : j = i <;> simp [negPart_apply, simpleRoot, hj]

private noncomputable abbrev colMap (Q : CoxFactor) (c : Bool) := grp Q (Q.chi.prod c)

private theorem colMap_self (Q : CoxFactor) (i : Q.B) :
    colMap Q (Q.chi.colour i) (simpleRoot i) = -simpleRoot i :=
  F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi _ rfl

private noncomputable def beforeRot (Q : CoxFactor) (x : Q.B →₀ ℝ) :=
  colMap Q true (colMap Q false (x - negPart Q true x) + negPart Q true x)

private noncomputable def afterRot (Q : CoxFactor) (y : Q.B →₀ ℝ) :=
  y - negPart Q false y + colMap Q true (negPart Q false y)

/-- The black reflections preserve white coordinates, so the white correction can be
recovered from its corrected vector. -/
private theorem afterRot_injective (Q : CoxFactor) : Function.Injective (afterRot Q) := by
  intro x y h
  have hpart : negPart Q false x = negPart Q false y := by
    ext j
    by_cases hj : Q.chi.colour j = false
    · have e := DFunLike.congr_fun h j
      simp only [afterRot, Finsupp.add_apply, Finsupp.sub_apply, colMap, prod_coord, hj,
        Bool.false_eq_true, ite_false, sub_zero, sub_add_cancel] at e
      simp [negPart_apply, hj, e]
    · simp [negPart_apply, hj]
  simpa only [afterRot, hpart, add_left_inj, sub_left_inj] using h

private theorem rot_identity (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    afterRot Q (Rphi Q.chi a) = beforeRot Q a := by
  classical
  by_cases hw : ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i
  · have hr : Rphi Q.chi a = -a := by simp [Rphi, hw]
    obtain ⟨i, hi, rfl⟩ := hw
    have hs := colMap_self Q i
    rw [hi] at hs
    simp [afterRot, beforeRot, hr, negPart_negSimple Q false i hi, negPart_simple, hs]
  by_cases hb : ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i
  · have hr : Rphi Q.chi a = -a := by simp [Rphi, hw, hb]
    obtain ⟨i, hi, rfl⟩ := hb
    have hs := colMap_self Q i
    rw [hi] at hs
    simp [afterRot, beforeRot, hr, negPart_negSimple Q true i hi, negPart_simple, hs]
  have hout : ¬∃ i, Q.chi.colour i = false ∧ Rphi Q.chi a = -simpleRoot i := by
    rintro ⟨i, hi, he⟩
    have hs : simpleRoot i ∈ aPos Q.cs :=
      (F16.mem_aPos Q.cs _).2 (Or.inl (F61.RankApi.IndepAux.simpleRoot_mem_positiveRoots Q.cs i))
    have rotS : Rphi Q.chi (simpleRoot i) = -simpleRoot i := by
      rw [Rphi, ite_eq_left (show ∃ j, Q.chi.colour j = false ∧ simpleRoot i = simpleRoot j from ⟨i, hi, rfl⟩)]
    exact hw ⟨i, hi, rot_inj Q ha hs (he.trans rotS.symm)⟩
  simp only [afterRot, beforeRot, negPart_zero Q false (rot_mem Q _ ha) hout,
    negPart_zero Q true ha hb, map_zero, sub_zero, add_zero]
  simp [Rphi, hw, hb, colMap, grp, Module.End.mul_apply]

private theorem rot_sum_step (Q : CoxFactor) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi)
    (f : (Q.B →₀ ℝ) → ℝ≥0) (k : ℕ) :
    afterRot Q (∑ a ∈ T, f a • (Rphi Q.chi)^[k+1] a) =
      beforeRot Q (∑ a ∈ T, f a • (Rphi Q.chi)^[k] a) := by
  unfold afterRot beforeRot
  rw [negPart_sum Q false hT f (k+1), negPart_sum Q true hT f k]
  simp only [Function.iterate_succ_apply',
    NNReal.smul_def, map_add, map_sub, map_sum, map_smul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
  apply Finset.sum_congr rfl
  intro a ha
  have he := rot_identity Q (iter_mem Q (face_apos Q hT ha) k)
  simp only [beforeRot, afterRot, map_add, map_sub] at he
  rw [he]

private theorem rotate_expansions (Q : CoxFactor) {T U : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (hU : U ∈ gammaC Q.chi) (f g : (Q.B →₀ ℝ) → ℝ≥0)
    (h : ∑ a ∈ T, f a • a = ∑ a ∈ U, g a • a) (k : ℕ) :
    ∑ a ∈ T, f a • (Rphi Q.chi)^[k] a = ∑ a ∈ U, g a • (Rphi Q.chi)^[k] a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply afterRot_injective Q
    rw [rot_sum_step Q hT, rot_sum_step Q hU, ih]

/-- Rotate the chosen label to a negative simple root. Its coefficient is then read
from a single coordinate, which is nonnegative throughout the other expansion. -/
private theorem coeff_zero_off_face (Q : CoxFactor) {T U : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (hU : U ∈ gammaC Q.chi) (f g : (Q.B →₀ ℝ) → ℝ≥0)
    (h : ∑ a ∈ T, f a • a = ∑ a ∈ U, g a • a) {a} (ha : a ∈ T) (hau : a ∉ U) :
    f a = 0 := by
  classical
  have hm := face_apos Q hT ha
  obtain ⟨k, j, hneg⟩ := F49.C1Api.iterate_neg Q.cs Q.chi a hm
  have hn : ∀ b ∈ U, 0 ≤ ((Rphi Q.chi)^[k] b) j := by
    intro b hb
    apply le_of_not_gt
    intro hlt
    have hbm := face_apos Q hU hb
    have he := neg_coord_root Q (iter_mem Q hbm k) hlt
    exact hau (iter_inj Q k hbm hm (he.trans hneg.symm) ▸ hb)
  have hrot := DFunLike.congr_fun (rotate_expansions Q hT hU f g h k) j
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, NNReal.smul_def, smul_eq_mul] at hrot
  rw [Finset.sum_eq_single_of_mem a ha, hneg] at hrot
  · have hge := Finset.sum_nonneg (s := U)
        (fun b hb => mul_nonneg (g b).coe_nonneg (hn b hb))
    rw [← hrot] at hge
    have hle : (f a : ℝ) ≤ 0 := by simpa [simpleRoot] using hge
    exact_mod_cast le_antisymm hle (f a).coe_nonneg
  · intro b hb hba
    have hbj := ((F49.C1Api.compat_c1 Q.cs Q.chi).2 a hm b (face_apos Q hT hb) k j hneg).1
      (face_compat Q hT ha hb (Ne.symm hba))
    rw [hbj, mul_zero]

/-- Compatible root cones meet along faces, before any parabolic restriction. -/
theorem rootCone_face (Q : CoxFactor) {U V : Finset (Q.B →₀ ℝ)}
    (hU : U ∈ gammaC Q.chi) (hV : V ∈ gammaC Q.chi)
    {x y} (hx : x ∈ rootCone Q U) (hy : y ∈ rootCone Q U) (hxy : x + y ∈ rootCone Q V) :
    x ∈ rootCone Q V := by
  classical
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hx
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  obtain ⟨d, _, hd⟩ := Submodule.mem_span_finset.mp hxy
  have he : ∑ a ∈ U, (f a + g a) • a = ∑ a ∈ V, d a • a := by
    calc
      _ = ∑ a ∈ U, (f a • a + g a • a) := Finset.sum_congr rfl fun a _ => by
        simp only [NNReal.smul_def, NNReal.coe_add, add_smul]
      _ = _ := by rw [Finset.sum_add_distrib, hf, hg, hd]
  rw [← hf]
  apply Submodule.sum_mem
  intro a ha
  by_cases hav : a ∈ V
  · exact Submodule.smul_mem _ _ (Submodule.subset_span hav)
  · have hz : f a + g a = 0 := coeff_zero_off_face Q hU hV (fun b => f b + g b) d he ha hav
    simp [(add_eq_zero.mp hz).1]

/-- The weight-coordinate cones arising from compatible faces supported in the subsystem. -/
noncomputable def parabolicFan (Q : CoxFactor) (I : Finset Q.B) : HXAPC.SubsystemFan Q :=
  restrictFan Q I {
    cones := rootCone Q '' supportedFaces Q I
    origin := origin_in_rootCones Q I
    face := by
      rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ x hx y hy hxy
      exact rootCone_face Q hU.1 hV.1 hx hy hxy
  }

private theorem pos_mem (Q : CoxFactor) (j : Q.B) : simpleRoot j ∈ aPos Q.cs :=
  (F16.mem_aPos Q.cs _).2 (Or.inl (F61.RankApi.IndepAux.simpleRoot_mem_positiveRoots Q.cs j))

private theorem neg_mem (Q : CoxFactor) (j : Q.B) : -simpleRoot j ∈ aPos Q.cs :=
  (F16.mem_aPos Q.cs _).2 (Or.inr ⟨j, rfl⟩)

private theorem compat_rotate (Q : CoxFactor) {a b : Q.B →₀ ℝ}
    (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs) (h : Compat Q.chi a b) :
    Compat Q.chi (Rphi Q.chi a) (Rphi Q.chi b) := by
  obtain ⟨k, i, hi⟩ := F49.C1Api.iterate_neg Q.cs Q.chi _ (rot_mem Q _ ha)
  have he : (Rphi Q.chi)^[k+1] a = -simpleRoot i := by
    simpa only [Function.iterate_succ_apply] using hi
  refine ⟨k, i, hi, ?_⟩
  simpa only [Function.iterate_succ_apply] using
    (((F49.C1Api.compat_c1 Q.cs Q.chi).2 a ha b hb (k+1) i he).1 h)

private theorem pos_compat_same_colour (Q : CoxFactor) {i j : Q.B}
    (hc : Q.chi.colour i = Q.chi.colour j) (hne : i ≠ j) :
    Compat Q.chi (simpleRoot i) (simpleRoot j) := by
  classical
  cases hi : Q.chi.colour i
  · have hj := hc.symm.trans hi
    have rot (l : Q.B) (hl : Q.chi.colour l = false) :
        Rphi Q.chi (simpleRoot l) = -simpleRoot l := by
      rw [Rphi, ite_eq_left (show ∃ k, Q.chi.colour k = false ∧ simpleRoot l = simpleRoot k from ⟨l, hl, rfl⟩)]
    refine ⟨1, i, rot i hi, ?_⟩
    change Rphi Q.chi (simpleRoot j) i = 0
    rw [rot j hj]
    simp [simpleRoot, Ne.symm hne]
  · have hj := hc.symm.trans hi
    have rot (l : Q.B) (hl : Q.chi.colour l = true) :
        Rphi Q.chi (-simpleRoot l) = simpleRoot l := by
      rw [Rphi]
      split
      · exact neg_neg _
      · rw [ite_eq_left (show ∃ k, Q.chi.colour k = true ∧ -simpleRoot l = -simpleRoot k from ⟨l, hl, rfl⟩), neg_neg]
    have hneg := (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ (neg_mem Q j)).2
      (by simp [simpleRoot, Ne.symm hne])
    simpa only [rot i hi, rot j hj] using compat_rotate Q (neg_mem Q i) (neg_mem Q j) hneg

open Classical in
private noncomputable def signedSimple (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (i : Q.B) :
    Q.B →₀ ℝ := if ∀ a ∈ T, 0 ≤ a i then simpleRoot i else -simpleRoot i

private theorem signedSimple_apos (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (i : Q.B) :
    signedSimple Q T i ∈ aPos Q.cs := by
  unfold signedSimple
  split
  · exact pos_mem Q i
  · exact neg_mem Q i

private theorem signedSimple_other (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) {i j : Q.B}
    (h : i ≠ j) : signedSimple Q T i j = 0 := by
  unfold signedSimple
  split <;> simp [simpleRoot, h]

/-- When the subsystem has one colour, coordinate sign coherence supplies one orthant
for the entire truncation, including isolated rank-one components. -/
theorem trunc_monochromatic (Q : CoxFactor) (I : Finset Q.B) (c : Bool)
    (hc : ∀ i ∈ I, Q.chi.colour i = c) {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi) :
    ∃ U ∈ supportedFaces Q I, ∀ a ∈ T, a.filter (· ∈ I) ∈ rootCone Q U := by
  classical
  let U := I.image (signedSimple Q T)
  have hU : U ∈ gammaC Q.chi := by
    simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro _ h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact signedSimple_apos Q T i
    · rintro _ ha _ hb hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hij : i ≠ j := fun e => hn (congrArg _ e)
      by_cases pi : ∀ a ∈ T, 0 ≤ a i
      · rw [signedSimple, ite_eq_left pi]
        by_cases pj : ∀ a ∈ T, 0 ≤ a j
        · rw [signedSimple, ite_eq_left pj]
          exact pos_compat_same_colour Q ((hc i hi).trans (hc j hj).symm) hij
        · rw [signedSimple, ite_eq_right pj]
          apply ((F49.C1Api.compat_c1 Q.cs Q.chi).1 _ (pos_mem Q i) _ (neg_mem Q j)).2
          apply (F49.C1Api.compat_neg_simple Q.cs Q.chi j _ (pos_mem Q i)).2
          simp [simpleRoot, hij]
      · rw [signedSimple, ite_eq_right pi]
        apply (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ (signedSimple_apos Q T j)).2
        exact signedSimple_other Q T (Ne.symm hij)
  refine ⟨U, ⟨hU, ?_⟩, ?_⟩
  · rintro _ h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    intro j hj
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hj) (signedSimple_other Q T (fun e => hn (e ▸ hi)))
  · intro a ha
    have term (i : Q.B) (hi : i ∈ I) : a i • simpleRoot i ∈ rootCone Q U := by
      have hs : signedSimple Q T i ∈ rootCone Q U :=
        Submodule.subset_span (Finset.mem_image_of_mem _ hi : signedSimple Q T i ∈ U)
      by_cases hp : ∀ b ∈ T, 0 ≤ b i
      · rw [signedSimple, ite_eq_left hp] at hs
        exact (rootCone Q U).smul_mem (⟨a i, hp a ha⟩ : ℝ≥0) hs
      · rcases orbit_sign Q hT 0 i with h | h
        · exact False.elim (hp h)
        · rw [signedSimple, ite_eq_right hp] at hs
          have ht := (rootCone Q U).smul_mem (⟨-a i, neg_nonneg.mpr (h a ha)⟩ : ℝ≥0) hs
          change (-a i) • (-simpleRoot i) ∈ rootCone Q U at ht
          simpa using ht
    have he : a.filter (· ∈ I) = ∑ i ∈ I, a i • simpleRoot i := by
      ext j
      simp [Finsupp.filter_apply, simpleRoot, Finsupp.single_apply]
    rw [he]
    exact Submodule.sum_mem _ term

private theorem filter_of_support (Q : CoxFactor) {a : Q.B →₀ ℝ} {I : Finset Q.B}
    (ha : a.support ⊆ I) : a.filter (· ∈ I) = a := by
  ext j
  by_cases hj : j ∈ I
  · simp [hj]
  · have hz := Finsupp.notMem_support_iff.mp (fun h => hj (ha h))
    simp [hj, hz]

private theorem trunc_supported (Q : CoxFactor) {I : Finset Q.B} {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ supportedFaces Q I) :
    ∃ U ∈ supportedFaces Q I, ∀ a ∈ T, a.filter (· ∈ I) ∈ rootCone Q U := by
  refine ⟨T, hT, fun a ha => ?_⟩
  rw [filter_of_support Q (hT.2 a ha)]
  exact Submodule.subset_span ha

private theorem prune_support (Q : CoxFactor) (I : Finset Q.B)
    {U : Finset (Q.B →₀ ℝ)} (hU : U ∈ gammaC Q.chi)
    {x : Q.B →₀ ℝ} (hx : x ∈ rootCone Q U) (hs : x.support ⊆ I) :
    x ∈ rootCone Q (U.filter (fun b => b.support ⊆ I)) := by
  classical
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hx
  rw [← hf]
  apply Submodule.sum_mem
  intro b hb
  by_cases hbi : b.support ⊆ I
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_filter.mpr ⟨hb, hbi⟩))
  · obtain ⟨j, hj, hji⟩ := Finset.not_subset.mp hbi
    have he := DFunLike.congr_fun hf j
    have hz : x j = 0 := Finsupp.notMem_support_iff.mp (fun h => hji (hs h))
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, NNReal.smul_def, smul_eq_mul, hz] at he
    have hbz : (f b : ℝ) * b j = 0 := by
      rcases orbit_sign Q hU 0 j with hn | hn
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => mul_nonneg (f a).coe_nonneg (hn a ha))).mp he b hb
      · exact (Finset.sum_eq_zero_iff_of_nonpos (fun a ha => mul_nonpos_of_nonneg_of_nonpos
          (f a).coe_nonneg (hn a ha))).mp he b hb
    have hfb : f b = 0 := by
      exact_mod_cast (mul_eq_zero.mp hbz).resolve_right (Finsupp.mem_support_iff.mp hj)
    simp [hfb]

private theorem filtered_face (Q : CoxFactor) (I : Finset Q.B)
    {U : Finset (Q.B →₀ ℝ)} (hU : U ∈ gammaC Q.chi) :
    U.filter (fun b => b.support ⊆ I) ∈ supportedFaces Q I := by
  classical
  refine ⟨?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hU ⊢
  exact ⟨fun a ha => hU.1 (Finset.mem_filter.mp ha).1, fun a ha b hb =>
    hU.2 a ha.1 b hb.1⟩

private theorem erase_cone (Q : CoxFactor) (j : Q.B) {U V : Finset (Q.B →₀ ℝ)}
    (h : ∀ a ∈ U, a.erase j ∈ rootCone Q V) {x} (hx : x ∈ rootCone Q U) :
    x.erase j ∈ rootCone Q V := by
  apply Submodule.span_induction (p := fun x _ => x.erase j ∈ rootCone Q V) _ _ _ _ hx
  · exact h
  · simp
  · intro a b _ _ ha hb
    simpa only [Finsupp.erase_add] using (rootCone Q V).add_mem ha hb
  · intro t a _ ha
    have he : (t • a).erase j = t • a.erase j := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [he]
    exact (rootCone Q V).smul_mem t ha

private theorem erase_nonpositive (Q : CoxFactor) (j : Q.B) {V : Finset (Q.B →₀ ℝ)}
    (hV : V ∈ gammaC Q.chi) (h : ∀ a ∈ V, a j ≤ 0) :
    ∃ U ∈ gammaC Q.chi, ∀ a ∈ V, Finsupp.erase j a ∈ rootCone Q U := by
  classical
  refine ⟨V, hV, fun a ha => ?_⟩
  by_cases hz : a j = 0
  · have he : a.erase j = a := by
      ext i
      by_cases hi : i = j <;> simp_all
    rw [he]
    exact Submodule.subset_span ha
  · have he := neg_coord_root Q (face_apos Q hV ha) (lt_of_le_of_ne (h a ha) hz)
    rw [he]
    have hz' : (-simpleRoot j : Q.B →₀ ℝ).erase j = 0 := by
      ext i
      by_cases hi : i = j <;> simp_all [simpleRoot]
    rw [hz']
    exact Submodule.zero_mem _

/-- One-node deletion suffices. Zero coordinates of a nonnegative compatible expansion
allow all labels using those coordinates to be discarded. -/
theorem trunc_from_deletions (Q : CoxFactor) (I : Finset Q.B)
    (hdel : ∀ j ∉ I, ∀ T ∈ gammaC Q.chi, ∃ U ∈ gammaC Q.chi,
      ∀ a ∈ T, Finsupp.erase j a ∈ rootCone Q U)
    {T : Finset (Q.B →₀ ℝ)} (hT : T ∈ gammaC Q.chi) :
    ∃ U ∈ supportedFaces Q I, ∀ a ∈ T, a.filter (· ∈ I) ∈ rootCone Q U := by
  classical
  have walk (D : Finset Q.B) (hd : ∀ j ∈ D, j ∉ I) :
      ∃ U ∈ gammaC Q.chi, ∀ a ∈ T, a.filter (· ∉ D) ∈ rootCone Q U := by
    induction D using Finset.induction_on with
    | empty =>
      refine ⟨T, hT, fun a ha => ?_⟩
      have he : a.filter (· ∉ (∅ : Finset Q.B)) = a := by ext i; simp
      rw [he]
      exact Submodule.subset_span ha
    | @insert j D hj ih =>
      obtain ⟨U, hu, htu⟩ := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      obtain ⟨V, hv, huv⟩ := hdel j (hd j (Finset.mem_insert_self _ _)) U hu
      refine ⟨V, hv, fun a ha => ?_⟩
      have he : a.filter (· ∉ insert j D) = (a.filter (· ∉ D)).erase j := by
        ext i
        by_cases hi : i = j <;> by_cases hiD : i ∈ D <;> simp_all
      rw [he]
      exact erase_cone Q j huv (htu a ha)
  obtain ⟨U, hu, htu⟩ := walk (Finset.univ \ I) (fun j hj => (Finset.mem_sdiff.mp hj).2)
  refine ⟨_, filtered_face Q I hu, fun a ha => prune_support Q I hu ?_ ?_⟩
  · convert htu a ha using 2
    ext i
    by_cases hi : i ∈ I <;> simp [hi]
  · intro j hj
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hj) (by simp [hn])

open Classical in
/-- A signed sum of colour-class roots. The coefficients may be chosen componentwise. -/
noncomputable def signedJsum (Q : CoxFactor) (F : Refl) (w : Q.B → ℝ) : Q.B →₀ ℝ :=
  ∑ i, (if InJ Q F i then epsJ F * w i else 0) • simpleRoot i

private theorem negates_Jsum (Q : CoxFactor) (F : Refl) (w : Q.B → ℝ) :
    grp Q (HXNQ.cJ Q F) (signedJsum Q F w) = -signedJsum Q F w := by
  classical
  unfold signedJsum
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : InJ Q F i
  · have he : grp Q (HXNQ.cJ Q F) (simpleRoot i) = -simpleRoot i :=
      F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi _ hi
    simp [hi, he]
  · simp [hi]

private theorem Jsum_pair (Q : CoxFactor) (F : Refl) (w : Q.B → ℝ) {j : Q.B} (hj : InJ Q F j) :
    epsJ F * bf Q (signedJsum Q F w) (simpleRoot j) = w j := by
  classical
  have h := DFunLike.congr_fun (negates_Jsum Q F w) j
  have hc : HXNQ.cJ Q F = Q.chi.prod (Q.chi.colour j) := congrArg Q.chi.prod (Eq.symm hj)
  rw [hc, prod_coord, ite_eq_left rfl, Finsupp.neg_apply] at h
  have hv : signedJsum Q F w j = epsJ F * w j := by
    unfold signedJsum
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp [hj, simpleRoot]
    · intro i _ hij
      by_cases hi : InJ Q F i <;> simp [hi, simpleRoot, hij]
    · simp
  have he : bf Q (simpleRoot j) (signedJsum Q F w) = epsJ F * w j := by linarith
  rw [bf_comm, he]
  cases F <;> simp [epsJ]

private theorem Jsum_inM (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (w : Q.B → ℝ)
    (hcol : ∀ i, Q.chi.colour (δ i) = Q.chi.colour i)
    (hw : ∀ i, InJ Q F i → w (δ i) = w i) :
    HXAP.InM Q F δ (signedJsum Q F w) := by
  classical
  have hd : dlin Q δ (signedJsum Q F w) = signedJsum Q F w := by
    unfold signedJsum
    rw [map_sum]
    calc
      _ = ∑ i, (if InJ Q F (δ i) then epsJ F * w (δ i) else 0) • simpleRoot (δ i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hj : InJ Q F (δ i) ↔ InJ Q F i := by simp only [InJ, hcol]
        have hs : dlin Q δ (simpleRoot i) = simpleRoot (δ i) := by simp [dlin, simpleRoot]
        by_cases hi : InJ Q F i <;> simp [hj, hi, hs, hw]
      _ = _ := Equiv.sum_comp δ (fun i => (if InJ Q F i then epsJ F * w i else 0) • simpleRoot i)
  unfold HXAP.InM
  rw [hd, negates_Jsum]

open Filter Topology in
private theorem strict_germ (Q : CoxFactor) (F : Refl) (p v : Q.B →₀ ℝ)
    (h : ∀ j, InJ Q F j → 0 < epsJ F * bf Q p (simpleRoot j)) :
    ∃ e > (0 : ℝ), ∀ t ∈ Set.Ioo 0 e, ∀ j, InJ Q F j →
      0 < epsJ F * bf Q (p + t • v) (simpleRoot j) := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, InJ Q F j →
      0 < epsJ F * (bf Q p (simpleRoot j) + t * bf Q v (simpleRoot j)) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : InJ Q F j
    · have hc : Continuous (fun t : ℝ => epsJ F * (bf Q p (simpleRoot j) + t * bf Q v (simpleRoot j))) := by fun_prop
      have hv := (isOpen_lt continuous_const hc).mem_nhds (x := (0 : ℝ))
        (show (0 : ℝ) < epsJ F * (bf Q p (simpleRoot j) + 0 * bf Q v (simpleRoot j)) by simpa using h j hj)
      filter_upwards [hv] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall (fun _ hj' => (hj hj').elim)
  obtain ⟨e, he, hv⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨e, he, fun t ht j hj => ?_⟩
  have hn : dist t 0 < e := by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  simpa [bf] using hv hn j hj

/-- Positive coefficients on the J-nodes may be normalized separately on the
components, provided that diagram transport preserves the coefficients. -/
theorem perronFaces_of_Jsum_patches (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B)
    (I : Finset Q.B) (G : HXAPC.SubsystemFan Q) (w : Q.B → ℝ)
    (hcol : ∀ i, Q.chi.colour (δ i) = Q.chi.colour i)
    (hw : ∀ j, InJ Q F j → 0 < w j ∧ w (δ j) = w j)
    (hpatch : ∀ v, HXAP.InM Q F δ v → ∃ e > (0 : ℝ), ∀ t ∈ Set.Ioo 0 e,
      ∃ n, Nonempty (HXAPC.ChamberPatch Q I G δ (signedJsum Q F w + t • v) n)) :
    HXAPC.PerronFaces Q F δ I G := by
  refine ⟨signedJsum Q F w, Jsum_inM Q F δ w hcol (fun j hj => (hw j hj).2), ?_⟩
  intro v hv
  obtain ⟨e, he, hs⟩ := strict_germ Q F (signedJsum Q F w) v (fun j hj => Jsum_pair Q F w hj ▸ (hw j hj).1)
  obtain ⟨d, hd, hp⟩ := hpatch v hv
  exact ⟨min e d, lt_min he hd, fun t ht =>
    ⟨hs t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left ..)⟩,
     hp t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right ..)⟩⟩⟩

private theorem root_expansion (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    r = ∑ i, r i • simpleRoot i := by
  classical
  ext i
  simp [simpleRoot]

private theorem pair_erase (Q : CoxFactor) (j : Q.B) (a r : Q.B →₀ ℝ) (hr : r j = 0) :
    bf Q r (lam Q (a.erase j)) = bf Q r (lam Q a) := by
  classical
  conv_lhs => arg 2; rw [root_expansion Q r]
  conv_rhs => arg 2; rw [root_expansion Q r]
  unfold bf
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [hr]
  · have he := signed_coord Q (a.erase j) i
    have he' := signed_coord Q a i
    rw [Finsupp.erase_ne hi] at he
    exact congrArg (r i * ·) (show bf Q (simpleRoot i) (lam Q (a.erase j)) = bf Q (simpleRoot i) (lam Q a) by linarith)

private theorem parabolic_coordinate (Q : CoxFactor) (j : Q.B) {g : Q.G}
    (hg : g ∈ F16.parabolic Q.cs {i | i ≠ j}) (y : Q.B →₀ ℝ) :
    grp Q g y j = y j := by
  change g ∈ Subgroup.closure (Q.cs.simple '' {i | i ≠ j}) at hg
  induction hg using Subgroup.closure_induction generalizing y with
  | mem g h =>
    obtain ⟨i, hij, rfl⟩ := h
    change i ≠ j at hij
    simp [grp, F16.Glue.geometricRepresentation_simple_apply, simpleRoot, hij]
  | one => simp [grp]
  | mul g k _ _ ihg ihk =>
    rw [show grp Q (g * k) y = grp Q g (grp Q k y) from F16.Glue.geometricRepresentation_mul_apply ..]
    rw [ihg, ihk]
  | inv g _ ih =>
    have e := ih (grp Q g⁻¹ y)
    rw [grp_inv_apply] at e
    exact e.symm

/-- A Coxeter chamber in the signed weight coordinates of the cluster fan. -/
def InWeightChamber (Q : CoxFactor) (g : Q.G) (a : Q.B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ bf Q (grp Q g (simpleRoot i)) (lam Q a)

/-- The chamber indexed by a parabolic element after dropping node j. -/
def InDeletedChamber (Q : CoxFactor) (j : Q.B) (g : Q.G) (a : Q.B →₀ ℝ) : Prop :=
  a j = 0 ∧ ∀ i, i ≠ j → 0 ≤ bf Q (grp Q g (simpleRoot i)) (lam Q a)

private theorem chamber_pair_nonneg (Q : CoxFactor) {a : Q.B →₀ ℝ} {w : Q.G}
    (ha : InWeightChamber Q w a) (r : Q.B →₀ ℝ) (hr : IsNonneg r) :
    0 ≤ bf Q (grp Q w r) (lam Q a) := by
  rw [root_expansion Q r]
  unfold bf
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (ha i)

/-- Deletion maps the whole ambient chamber into the
chamber of its left parabolic factor. -/
theorem erase_chamber (Q : CoxFactor) (j : Q.B) {w g : Q.G}
    (hg : HXU06.IsParFactor Q.cs {i | i ≠ j} w g) {a : Q.B →₀ ℝ}
    (ha : InWeightChamber Q w a) : InDeletedChamber Q j g (a.erase j) := by
  classical
  refine ⟨by simp, fun i hij => ?_⟩
  have hlen := hg.2 i hij
  have hinv : Q.cs.length (g⁻¹ * w)⁻¹ < Q.cs.length ((g⁻¹ * w)⁻¹ * Q.cs.simple i) := by
    simpa only [mul_inv_rev, Q.cs.inv_simple, Q.cs.length_inv] using
      (show Q.cs.length (g⁻¹ * w)⁻¹ < Q.cs.length (Q.cs.simple i * (g⁻¹ * w))⁻¹ by
        simpa only [Q.cs.length_inv] using hlen)
  have hpos := F16.Glue.nonneg_of_length_lt Q.cs _ i hinv
  have h := chamber_pair_nonneg Q ha _ hpos
  have he : grp Q w (grp Q (g⁻¹ * w)⁻¹ (simpleRoot i)) = grp Q g (simpleRoot i) := by
    change (grp Q w * grp Q (g⁻¹ * w)⁻¹) (simpleRoot i) = _
    unfold grp
    rw [← map_mul]
    simp
  change 0 ≤ bf Q (grp Q w (grp Q (g⁻¹ * w)⁻¹ (simpleRoot i))) (lam Q a) at h
  rw [he] at h
  rw [pair_erase Q j a _ (by rw [parabolic_coordinate Q j hg.1]; simp [simpleRoot, hij])]
  exact h

private theorem parFactor_exists (Q : CoxFactor) (j : Q.B) (w : Q.G) :
    ∃ g, HXU06.IsParFactor Q.cs {i | i ≠ j} w g := by
  classical
  let H := F16.parabolic Q.cs {i | i ≠ j}
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨g, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset H)
    (fun k => Q.cs.length ((k : Q.G)⁻¹ * w)) Finset.univ_nonempty
  refine ⟨g, g.property, fun i hi => ?_⟩
  have hs : Q.cs.simple i ∈ H := Subgroup.subset_closure ⟨i, hi, rfl⟩
  have hle := hmin (g * ⟨_, hs⟩) (Finset.mem_univ _)
  change Q.cs.length ((g : Q.G)⁻¹ * w) ≤ Q.cs.length (((g : Q.G) * Q.cs.simple i)⁻¹ * w) at hle
  rw [mul_inv_rev, Q.cs.inv_simple, mul_assoc] at hle
  exact lt_of_le_of_ne hle (Q.cs.length_simple_mul_ne _ _).symm

/-- Every label vector has its weight in a closed Coxeter chamber. -/
theorem weightChamber_exists (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    ∃ w, InWeightChamber Q w a := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let v := (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm (fun i => if Q.chi.colour i then (1 : ℝ) else -1)
  let ρ := lam Q v
  have hρ (i : Q.B) : 2 * bf Q (simpleRoot i) ρ = 1 := by
    rw [show ρ = lam Q v from rfl, signed_coord]
    cases hc : Q.chi.colour i <;> simp [v, hc]
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (Finset.univ : Finset Q.G)
    (fun w => bf Q (grp Q w ρ) (lam Q a)) Finset.univ_nonempty
  refine ⟨w, fun i => ?_⟩
  have he : grp Q (w * Q.cs.simple i) ρ = grp Q w ρ - grp Q w (simpleRoot i) := by
    unfold grp
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply]
    change (grp Q w) (ρ - (2 * bf Q (simpleRoot i) ρ) • simpleRoot i) = _
    rw [hρ, one_smul, map_sub]
    rfl
  have h := hw (w * Q.cs.simple i) (Finset.mem_univ _)
  rw [he] at h
  simpa [bf] using h

/-- The sign makes the negative simple ray point into the dominant side of the
deleted wall in either colouring. -/
private def towardNeg (Q : CoxFactor) (j : Q.B) : ℝ := if Q.chi.colour j then -1 else 1

def InDirectedChamber (Q : CoxFactor) (j : Q.B) (w : Q.G) (a : Q.B →₀ ℝ) : Prop :=
  InWeightChamber Q w (towardNeg Q j • a)

private theorem translated_pair (Q : CoxFactor) (j : Q.B) (r x : Q.B →₀ ℝ) (t : ℝ) :
    2 * bf Q r (lam Q (towardNeg Q j • (x - t • simpleRoot j))) =
      2 * bf Q r (lam Q (towardNeg Q j • x)) + r j * t := by
  let y := towardNeg Q j • (x - t • simpleRoot j)
  let z := towardNeg Q j • x
  have hs (i : Q.B) : 2 * bf Q (simpleRoot i) (lam Q y) =
      2 * bf Q (simpleRoot i) (lam Q z) + simpleRoot i j * t := by
    rw [signed_coord, signed_coord]
    by_cases hi : i = j
    · subst i
      cases hc : Q.chi.colour j <;> simp [y, z, towardNeg, simpleRoot, hc] <;> ring
    · cases Q.chi.colour i <;> simp [y, z, simpleRoot, hi, Ne.symm hi]
  change 2 * bf Q r (lam Q y) = 2 * bf Q r (lam Q z) + r j * t
  conv_lhs => arg 2; arg 2; rw [root_expansion Q r]
  conv_rhs =>
    arg 1; arg 2; arg 2; rw [root_expansion Q r]
  have hv : r j * t = ∑ i, r i * (simpleRoot i j * t) := by
    classical
    simp [simpleRoot, Finsupp.single_apply, mul_ite, ite_mul]
  rw [hv]
  unfold bf at hs ⊢
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination r i * hs i

/-- A translate of the deleted vector on the negative-j side belongs to the
ambient chamber indexed by its parabolic factor. -/
theorem lift_erasure (Q : CoxFactor) (j : Q.B) {a} {w g : Q.G}
    (ha : InDirectedChamber Q j w a) (hg : HXU06.IsParFactor Q.cs {i | i ≠ j} w g) :
    ∃ y : Q.B →₀ ℝ, InDirectedChamber Q j g y ∧ y j < 0 ∧ y.erase j = a.erase j := by
  let x := a.erase j
  let d := bf Q (grp Q g (simpleRoot j)) (lam Q (towardNeg Q j • x))
  let t := 2 * (|d| + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨x - t • simpleRoot j, ?_, ?_, ?_⟩
  · intro i
    have e := translated_pair Q j (grp Q g (simpleRoot i)) x t
    rw [parabolic_coordinate Q j hg.1] at e
    by_cases hi : i = j
    · subst i
      rw [F16.Glue.simpleRoot_apply_self, one_mul] at e
      change 2 * _ = 2 * d + t at e
      dsimp only [t] at e
      linarith [neg_le_abs d]
    · have hp := (erase_chamber Q j hg ha).2 i hi
      have he : (towardNeg Q j • a).erase j = towardNeg Q j • x := by
        ext k
        by_cases hk : k = j <;> simp [x, hk]
      rw [he] at hp
      rw [show (simpleRoot i : Q.B →₀ ℝ) j = 0 by simp [simpleRoot, hi], zero_mul, add_zero] at e
      linarith
  · simpa [x, simpleRoot] using ht
  · ext i
    by_cases hi : i = j <;> simp [x, simpleRoot, hi]

/-- All coordinates other than j in a negative-j point of a compatible cone
already belong to that same cone. -/
theorem erase_of_negative_point (Q : CoxFactor) {U : Finset (Q.B →₀ ℝ)} (hU : U ∈ gammaC Q.chi)
    {y : Q.B →₀ ℝ} {j : Q.B} (hy : y ∈ rootCone Q U) (hneg : y j < 0) :
    y.erase j ∈ rootCone Q U := by
  classical
  have hn : ∀ a ∈ U, a j ≤ 0 := by
    rcases orbit_sign Q hU 0 j with h | h
    · have hny : 0 ≤ y j := by
        apply Submodule.span_induction (p := fun v _ => 0 ≤ v j) _ _ _ _ hy
        · exact h
        · simp
        · intro a b _ _ ha hb
          exact add_nonneg ha hb
        · intro c a _ ha
          exact mul_nonneg c.coe_nonneg ha
      exact False.elim (hny.not_gt hneg)
    · exact h
  apply erase_cone Q j _ hy
  intro a ha
  by_cases hz : a j = 0
  · have he : a.erase j = a := by ext i; by_cases hi : i = j <;> simp_all
    rw [he]
    exact Submodule.subset_span ha
  · rw [neg_coord_root Q (face_apos Q hU ha) (lt_of_le_of_ne (hn a ha) hz)]
    have he : (-simpleRoot j : Q.B →₀ ℝ).erase j = 0 := by
      ext i
      by_cases hi : i = j <;> simp_all [simpleRoot]
    rw [he]
    exact Submodule.zero_mem _

private theorem left_signs (Q : CoxFactor) (w : Q.G) (i : Q.B) :
    (Q.cs.length w < Q.cs.length (Q.cs.simple i * w) ↔ IsNonneg (grp Q w⁻¹ (simpleRoot i))) ∧
    (Q.cs.length (Q.cs.simple i * w) < Q.cs.length w ↔ IsNonneg (-(grp Q w⁻¹ (simpleRoot i)))) := by
  have pos (v : Q.G) (h : Q.cs.length v < Q.cs.length (Q.cs.simple i * v)) :
      IsNonneg (grp Q v⁻¹ (simpleRoot i)) := by
    apply F16.Glue.nonneg_of_length_lt
    simpa only [mul_inv_rev, Q.cs.inv_simple] using
      (show Q.cs.length v⁻¹ < Q.cs.length (Q.cs.simple i * v)⁻¹ by
        simpa only [Q.cs.length_inv] using h)
  have neg (h : Q.cs.length (Q.cs.simple i * w) < Q.cs.length w) :
      IsNonneg (-grp Q w⁻¹ (simpleRoot i)) := by
    have he := pos (Q.cs.simple i * w) (by simpa only [← mul_assoc,
      Q.cs.simple_mul_simple_self, one_mul] using h)
    simpa only [mul_inv_rev, Q.cs.inv_simple, grp, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg] using he
  have disj (h₁ : IsNonneg (grp Q w⁻¹ (simpleRoot i))) (h₂ : IsNonneg (-grp Q w⁻¹ (simpleRoot i))) : False := by
    apply root_ne_zero' Q (show grp Q w⁻¹ (simpleRoot i) ∈ roots Q.cs from ⟨w⁻¹, i, rfl⟩)
    ext k
    exact le_antisymm (neg_nonneg.mp (h₂ k)) (h₁ k)
  rcases lt_or_gt_of_ne (Q.cs.length_simple_mul_ne w i) with h | h
  · exact ⟨⟨pos _, fun h₁ => (disj h₁ (neg h)).elim⟩, ⟨neg, fun _ => h⟩⟩
  · exact ⟨⟨pos _, fun _ => h⟩, ⟨neg, fun h₂ => (disj (pos _ h) h₂).elim⟩⟩

private theorem sign_of_columns (Q : CoxFactor) (J : Set Q.B) (g : Q.G) (s : ℝ)
    (h : ∀ i ∈ J, IsNonneg (s • grp Q g (simpleRoot i))) {r : Q.B →₀ ℝ}
    (hr : IsNonneg r) (hz : ∀ i ∉ J, r i = 0) : IsNonneg (s • grp Q g r) := by
  classical
  intro k
  rw [root_expansion Q r]
  simp only [map_sum, map_smul, Finset.smul_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : i ∈ J
  · have h' : 0 ≤ s * (grp Q g (simpleRoot i)) k := h i hi k
    nlinarith only [mul_nonneg (hr i) h']
  · simp [hz i hi]

/-- Length is additive on a minimal parabolic coset representative and subtractive
at a representative with all parabolic simple left descents. -/
private theorem parabolic_length (Q : CoxFactor) (J : Set Q.B) (v : Q.G) (up : Bool)
    (hv : ∀ i ∈ J, IsNonneg ((if up then (1 : ℝ) else -1) • grp Q v⁻¹ (simpleRoot i)))
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs J) :
    (Q.cs.length (g * v) : ℤ) = (if up then (1 : ℤ) else -1) * Q.cs.length g + Q.cs.length v := by
  let D (k : Q.G) : ℤ := Q.cs.length (k * v) - (if up then (1 : ℤ) else -1) * Q.cs.length k
  have forward (i : Q.B) (hi : i ∈ J) (k : Q.G) (hk : k ∈ F16.parabolic Q.cs J)
      (h : Q.cs.length k < Q.cs.length (Q.cs.simple i * k)) : D (Q.cs.simple i * k) = D k := by
    have hz (l : Q.B) (hl : l ∉ J) : grp Q k⁻¹ (simpleRoot i) l = 0 := by
      have sub : J ⊆ {a | a ≠ l} := fun a ha eq => hl (eq ▸ ha)
      have hsub := Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) sub)
      rw [parabolic_coordinate Q l (hsub ((F16.parabolic Q.cs J).inv_mem hk))]
      simp [simpleRoot, show i ≠ l from sub hi]
    have hsgn := sign_of_columns Q J v⁻¹ _ hv ((left_signs Q k i).1.mp h) hz
    have he : grp Q v⁻¹ (grp Q k⁻¹ (simpleRoot i)) = grp Q (k*v)⁻¹ (simpleRoot i) := by
      rw [mul_inv_rev]
      exact (F16.Glue.geometricRepresentation_mul_apply ..).symm
    rw [he] at hsgn
    have h1 := Q.cs.length_simple_mul k i
    have h2 := Q.cs.length_simple_mul (k * v) i
    cases up
    · have hd := (left_signs Q (k*v) i).2.mpr (by simpa using hsgn)
      simp [D, mul_assoc]
      omega
    · have hu := (left_signs Q (k*v) i).1.mpr (by simpa using hsgn)
      simp [D, mul_assoc]
      omega
  have step (i : Q.B) (hi : i ∈ J) (k : Q.G) (hk : k ∈ F16.parabolic Q.cs J) :
      D (Q.cs.simple i * k) = D k := by
    rcases lt_or_gt_of_ne (Q.cs.length_simple_mul_ne k i) with h | h
    · have hs : Q.cs.simple i ∈ F16.parabolic Q.cs J := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have hk' := (F16.parabolic Q.cs J).mul_mem hs hk
      have hh : Q.cs.simple i * (Q.cs.simple i * k) = k := by rw [← mul_assoc, Q.cs.simple_mul_simple_self, one_mul]
      simpa only [hh] using (forward i hi _ hk' (by rwa [hh])).symm
    · exact forward i hi k hk h
  have const : D g = Q.cs.length v := by
    change g ∈ Subgroup.closure (Q.cs.simple '' J) at hg
    induction hg using Subgroup.closure_induction_left with
    | one => simp [D]
    | mul_left x hx k hk ih =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact (step i hi k hk).trans ih
    | inv_mul_cancel x hx k hk ih =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Q.cs.inv_simple]
      exact (step i hi k hk).trans ih
  dsimp only [D] at const
  omega

/-- The prefix relation in right weak order. -/
def WeakPrefix (Q : CoxFactor) (a b : Q.G) : Prop :=
  Q.cs.length b = Q.cs.length a + Q.cs.length (a⁻¹ * b)

/-- Greatest common prefix in right weak order. -/
def IsWeakMeet (Q : CoxFactor) (a b m : Q.G) : Prop :=
  WeakPrefix Q m a ∧ WeakPrefix Q m b ∧
    ∀ k, WeakPrefix Q k a → WeakPrefix Q k b → WeakPrefix Q k m

private theorem prefix_parFactor (Q : CoxFactor) (j : Q.B) {w g : Q.G}
    (hg : HXU06.IsParFactor Q.cs {i | i ≠ j} w g) {k : Q.G}
    (hk : k ∈ F16.parabolic Q.cs {i | i ≠ j}) :
    WeakPrefix Q k w ↔ WeakPrefix Q k g := by
  let v := g⁻¹ * w
  have hv (i : Q.B) (hi : i ≠ j) : IsNonneg ((if true then (1 : ℝ) else -1) • grp Q v⁻¹ (simpleRoot i)) := by
    simpa using (left_signs Q v i).1.mp (hg.2 i hi)
  have h1 := parabolic_length Q {i | i ≠ j} v true hv hg.1
  have h2 := parabolic_length Q {i | i ≠ j} v true hv
    ((F16.parabolic Q.cs {i | i ≠ j}).mul_mem ((F16.parabolic Q.cs {i | i ≠ j}).inv_mem hk) hg.1)
  simp [v, mul_assoc] at h1 h2
  unfold WeakPrefix
  omega

private theorem inv_length_swap (Q : CoxFactor) (a b : Q.G) :
    Q.cs.length (a⁻¹*b) = Q.cs.length (b⁻¹*a) := by
  rw [← Q.cs.length_inv (a⁻¹*b), mul_inv_rev, inv_inv]

private theorem parabolic_interval (Q : CoxFactor) (j : Q.B) :
    ∃ m : Q.G, ∀ k, WeakPrefix Q k m ↔ k ∈ F16.parabolic Q.cs {i | i ≠ j} := by
  classical
  let H := F16.parabolic Q.cs {i | i ≠ j}
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset H)
    (fun g => Q.cs.length (g : Q.G)) Finset.univ_nonempty
  have hneg (i : Q.B) (hi : i ≠ j) : IsNonneg ((if false then (1 : ℝ) else -1) • grp Q (m : Q.G)⁻¹ (simpleRoot i)) := by
    have hs : Q.cs.simple i ∈ H := Subgroup.subset_closure ⟨i, hi, rfl⟩
    have hle := hmax (⟨_, hs⟩ * m) (Finset.mem_univ _)
    have hd : Q.cs.length (Q.cs.simple i * (m : Q.G)) < Q.cs.length m :=
      lt_of_le_of_ne hle (Q.cs.length_simple_mul_ne _ _)
    simpa using (left_signs Q m i).2.mp hd
  have below (k : Q.G) (hk : k ∈ H) : WeakPrefix Q k m := by
    have hl := parabolic_length Q {i | i ≠ j} m false hneg (H.inv_mem hk)
    simp only [Bool.false_eq_true, ite_false, neg_one_mul, Q.cs.length_inv] at hl
    unfold WeakPrefix
    omega
  refine ⟨m, fun k => ⟨?_, below k⟩⟩
  intro hk
  obtain ⟨g, hg⟩ := parFactor_exists Q j k
  let v := g⁻¹*k
  have hv (i : Q.B) (hi : i ≠ j) : IsNonneg ((if true then (1 : ℝ) else -1) • grp Q v⁻¹ (simpleRoot i)) := by
    simpa using (left_signs Q v i).1.mp (hg.2 i hi)
  have h1 := parabolic_length Q {i | i ≠ j} v true hv hg.1
  have h2 := parabolic_length Q {i | i ≠ j} v true hv (H.mul_mem (H.inv_mem m.property) hg.1)
  have h3 := below g hg.1
  simp [v, mul_assoc] at h1 h2
  rw [inv_length_swap Q (m : Q.G) k, inv_length_swap Q (m : Q.G) g] at h2
  unfold WeakPrefix at hk h3
  have hv0 : Q.cs.length (g⁻¹*k) = 0 := by omega
  have he : g⁻¹*k = 1 := Q.cs.length_eq_zero_iff.mp hv0
  have hkg : k = g := by simpa using congrArg (g * ·) he
  exact hkg ▸ hg.1

/-- the left parabolic factor is the meet with the longest element
of the standard parabolic, in right weak order. -/
theorem parFactor_meet (Q : CoxFactor) (j : Q.B) :
    ∃ m, ∀ w g, HXU06.IsParFactor Q.cs {i | i ≠ j} w g → IsWeakMeet Q w m g := by
  obtain ⟨m, hm⟩ := parabolic_interval Q j
  refine ⟨m, fun w g hg => ⟨?_, (hm g).2 hg.1, ?_⟩⟩
  · exact (prefix_parFactor Q j hg hg.1).2 (by simp [WeakPrefix])
  · intro k hw hkm
    exact (prefix_parFactor Q j hg ((hm k).1 hkm)).1 hw

private theorem pair_affine (Q : CoxFactor) (r x d : Q.B →₀ ℝ) (t : ℝ) :
    bf Q r (lam Q (x + t • d)) = bf Q r (lam Q x) + t * bf Q r (lam Q d) := by
  have hs (i : Q.B) : bf Q (simpleRoot i) (lam Q (x + t • d)) =
      bf Q (simpleRoot i) (lam Q x) + t * bf Q (simpleRoot i) (lam Q d) := by
    have h₁ := signed_coord Q (x+t•d) i
    have h₂ := signed_coord Q x i
    have h₃ := signed_coord Q d i
    cases h : Q.chi.colour i <;> simp [h] at h₁ h₂ h₃ <;> nlinarith [congrArg (t * ·) h₃]
  rw [root_expansion Q r]
  unfold bf at hs ⊢
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [hs]; ring)

open Filter Topology in
private theorem chamber_near (Q : CoxFactor) (x d : Q.B →₀ ℝ) :
    ∃ t > (0 : ℝ), ∃ w, InWeightChamber Q w x ∧ InWeightChamber Q w (x+t•d) := by
  let l (w : Q.G) (i : Q.B) (a : Q.B →₀ ℝ) := bf Q (grp Q w (simpleRoot i)) (lam Q a)
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ w i, l w i x < 0 → l w i x + t * l w i d < 0 := by
    apply Filter.eventually_all.mpr
    intro w
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : l w i x < 0
    · have hc : Continuous (fun t : ℝ => l w i x + t * l w i d) := by fun_prop
      have he := (isOpen_lt hc continuous_const).mem_nhds (x := (0 : ℝ))
        (show l w i x + 0 * l w i d < 0 by simpa using h)
      filter_upwards [he] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall (fun _ hn => (h hn).elim)
  obtain ⟨e, he, hv⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨w, hw⟩ := weightChamber_exists Q (x + (e/2) • d)
  refine ⟨e/2, half_pos he, w, fun i => ?_, hw⟩
  apply le_of_not_gt
  intro h
  have ht : dist (e/2) 0 < e := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos he)]
    exact half_lt_self he
  have hn := hv ht w i h
  have hp := hw i
  rw [pair_affine] at hp
  exact hp.not_gt hn

private theorem chamber_cover_of_refinement (Q : CoxFactor) (s : ℝ) (cls : Q.G → Finset (Q.B →₀ ℝ))
    (hcls : ∀ w, cls w ∈ gammaC Q.chi)
    (hold : ∀ w a, InWeightChamber Q w (s • a) → a ∈ rootCone Q (cls w))
    {V : Finset (Q.B →₀ ℝ)} (hV : V ∈ gammaC Q.chi) :
    ∃ u, ∀ a ∈ V, ∃ w, cls w = cls u ∧ InWeightChamber Q w (s • a) := by
  classical
  let S := (gammaC Q.chi).filter (V ⊆ ·)
  have hs : V ∈ S := Finset.mem_filter.mpr ⟨hV, Finset.Subset.rfl⟩
  obtain ⟨W, hW, hm⟩ := Finset.exists_max_image S Finset.card ⟨V, hs⟩
  obtain ⟨hWc, hVW⟩ := Finset.mem_filter.mp hW
  have chamber (a : Q.B →₀ ℝ) (ha : a ∈ V) : ∃ w, cls w = W ∧ InWeightChamber Q w (s • a) := by
    let d := ∑ b ∈ W, b
    obtain ⟨t, ht, w, hw, hp⟩ := chamber_near Q (s • a) (s • d)
    refine ⟨w, ?_, hw⟩
    have he : s • (a + t • d) = s • a + t • (s • d) := by rw [smul_add, smul_comm s t d]
    have hh := hold w (a + t • d) (he ▸ hp)
    let f (b : Q.B →₀ ℝ) : ℝ≥0 :=
      ⟨(if b = a then 1 else 0) + t, add_nonneg (by split <;> norm_num) ht.le⟩
    have hsum : ∑ b ∈ W, f b • b = a + t • d := by
      calc
        _ = ∑ b ∈ W, ((if b = a then b else 0) + t • b) := by
          apply Finset.sum_congr rfl
          intro b _
          change (((if b = a then 1 else 0) + t : ℝ) • b) = _
          by_cases hb : b = a <;> simp [hb, add_smul]
        _ = _ := by simp [Finset.sum_add_distrib, hVW ha, d, Finset.smul_sum]
    obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hh
    have hsub : W ⊆ cls w := by
      intro b hb
      by_contra hnot
      have hz := coeff_zero_off_face Q hWc (hcls w) f g (hsum.trans hg.symm) hb hnot
      have htf : (f b : ℝ) > 0 := add_pos_of_nonneg_of_pos (by split <;> norm_num) ht
      simp [hz] at htf
    exact (Finset.eq_of_subset_of_card_le hsub (hm _ (Finset.mem_filter.mpr ⟨hcls w, hVW.trans hsub⟩))).symm
  by_cases hn : V.Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨u, hu, _⟩ := chamber a ha
    exact ⟨u, fun b hb => by simpa only [hu] using chamber b hb⟩
  · exact ⟨1, fun a ha => (hn ⟨a, ha⟩).elim⟩

/-- The ambient chamber-to-cluster correspondence, with the meet clause of
the Cambrian lattice congruence. The scalar chooses the chamber convention.
This statement involves only the ambient system. -/
def ChamberCongruence (Q : CoxFactor) (s : ℝ) : Prop :=
  ∃ cls : Q.G → Finset (Q.B →₀ ℝ),
    (∀ w, cls w ∈ gammaC Q.chi) ∧
    (∀ w a, InWeightChamber Q w (s • a) → a ∈ rootCone Q (cls w)) ∧
    ∀ u w m p q, cls u = cls w → IsWeakMeet Q u m p → IsWeakMeet Q w m q → cls p = cls q

/-- Single-node deletion from the ambient Cambrian correspondence. All the
parabolic factors land in one ambient class. The negative-j lift makes its
cone closed under erasing the coordinate of each lifted point. -/
theorem erase_of_chamberCongruence (Q : CoxFactor) (j : Q.B)
    (hc : ChamberCongruence Q (towardNeg Q j)) {V : Finset (Q.B →₀ ℝ)} (hV : V ∈ gammaC Q.chi) :
    ∃ U ∈ gammaC Q.chi, ∀ a ∈ V, Finsupp.erase j a ∈ rootCone Q U := by
  obtain ⟨cls, hcls, hold, meet⟩ := hc
  obtain ⟨u, hu⟩ := chamber_cover_of_refinement Q _ cls hcls hold hV
  obtain ⟨m, hm⟩ := parFactor_meet Q j
  obtain ⟨p, hp⟩ := parFactor_exists Q j u
  refine ⟨cls p, hcls p, fun a ha => ?_⟩
  obtain ⟨w, hwu, hw⟩ := hu a ha
  obtain ⟨g, hg⟩ := parFactor_exists Q j w
  have hgp := meet w u m g p hwu (hm w g hg) (hm u p hp)
  obtain ⟨y, hy, hj, he⟩ := lift_erasure Q j hw hg
  rw [← he, ← hgp]
  exact erase_of_negative_point Q (hcls g) (hold g y hy) hj

private theorem parabolic_univ (Q : CoxFactor) : F16.parabolic Q.cs Set.univ = ⊤ := by
  simp only [F16.parabolic, Set.image_univ]
  exact CoxeterSystem.subgroup_closure_range_simple Q.cs

private theorem longest_reversal (Q : CoxFactor) :
    ∃ z : Q.G, z*z = 1 ∧ (∀ a b, WeakPrefix Q (a*z) (b*z) ↔ WeakPrefix Q b a) ∧
      ∀ w a, InWeightChamber Q w (-a) → InWeightChamber Q (w*z) a := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨z, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset Q.G)
    Q.cs.length Finset.univ_nonempty
  have hneg (i : Q.B) : IsNonneg (-grp Q z⁻¹ (simpleRoot i)) := by
    apply (left_signs Q z i).2.mp
    exact lt_of_le_of_ne (hm _ (Finset.mem_univ _)) (Q.cs.length_simple_mul_ne z i)
  have hr (g : Q.G) : Q.cs.length (g*z) + Q.cs.length g = Q.cs.length z := by
    have hl := parabolic_length Q Set.univ z false (fun i _ => by simpa using hneg i)
      (show g ∈ F16.parabolic Q.cs Set.univ by rw [parabolic_univ]; trivial)
    simp only [Bool.false_eq_true, ite_false, neg_one_mul] at hl
    omega
  have hz : z*z = 1 := Q.cs.length_eq_zero_iff.mp (by have := hr z; omega)
  have hinv : z⁻¹ = z := by
    calc z⁻¹ = z⁻¹ * (z*z) := by rw [hz, mul_one]
         _ = z := inv_mul_cancel_left z z
  have hl (g : Q.G) : Q.cs.length (z*g) + Q.cs.length g = Q.cs.length z := by
    simpa only [← Q.cs.length_inv (z*g), mul_inv_rev, hinv, Q.cs.length_inv g] using hr g⁻¹
  have conjlen (g : Q.G) : Q.cs.length (z*g*z) = Q.cs.length g := by
    have := hr (z*g)
    have := hl g
    omega
  refine ⟨z, hz, fun a b => ?_, fun w a h i => ?_⟩
  · have he : Q.cs.length ((a*z)⁻¹*(b*z)) = Q.cs.length (b⁻¹*a) := by
      calc
        _ = Q.cs.length (z * (a⁻¹*b) * z) := by simp only [mul_inv_rev, hinv, mul_assoc]
        _ = _ := (conjlen _).trans (inv_length_swap Q a b)
    have ha := hr a
    have hb := hr b
    unfold WeakPrefix
    rw [he]
    omega
  · have he : IsNonneg (-grp Q z (simpleRoot i)) := hinv ▸ hneg i
    have hp := chamber_pair_nonneg Q h _ he
    have hn (r : Q.B →₀ ℝ) : bf Q r (lam Q (-a)) = -bf Q r (lam Q a) := by
      have h0 := pair_affine Q r 0 0 1
      simp at h0
      simpa [h0] using pair_affine Q r 0 a (-1)
    rw [map_neg, hn] at hp
    simpa only [grp, F16.Glue.geometricRepresentation_mul_apply, bf, map_neg, LinearMap.neg_apply,
      neg_neg] using hp

/-- Least common upper bound in right weak order. -/
def IsWeakJoin (Q : CoxFactor) (a b u : Q.G) : Prop :=
  WeakPrefix Q a u ∧ WeakPrefix Q b u ∧
    ∀ k, WeakPrefix Q a k → WeakPrefix Q b k → WeakPrefix Q u k

/-- The ordinary bipartite Cambrian realization: the Coxeter chambers are labelled
by compatible cones that contain them, and equality of labels is a weak-order
lattice congruence (Reading; Reading--Speyer, Theorem 9.1). -/
def BipartiteCambrian (Q : CoxFactor) : Prop :=
  ∃ cls : Q.G → Finset (Q.B →₀ ℝ),
    (∀ w, cls w ∈ gammaC Q.chi) ∧
    (∀ w a, InWeightChamber Q w a → a ∈ rootCone Q (cls w)) ∧
    (∀ u w m p q, cls u = cls w → IsWeakMeet Q u m p → IsWeakMeet Q w m q → cls p = cls q) ∧
    ∀ u w m p q, cls u = cls w → IsWeakJoin Q u m p → IsWeakJoin Q w m q → cls p = cls q

/-- Changing the orientation uses right multiplication by the longest element.
It exchanges meets and joins, so the same ambient realization handles both colours. -/
private theorem congruence_towardNeg (Q : CoxFactor) (j : Q.B) (h : BipartiteCambrian Q) :
    ChamberCongruence Q (towardNeg Q j) := by
  obtain ⟨cls, hcls, hold, hmeet, hjoin⟩ := h
  cases hc : Q.chi.colour j
  · exact ⟨cls, hcls, fun w a ha => hold w a (by simpa [towardNeg, hc] using ha), hmeet⟩
  · obtain ⟨z, hz, hr, hflip⟩ := longest_reversal Q
    have dual {a b p : Q.G} (hm : IsWeakMeet Q a b p) : IsWeakJoin Q (a*z) (b*z) (p*z) := by
      refine ⟨(hr _ _).2 hm.1, (hr _ _).2 hm.2.1, ?_⟩
      intro k ha hb
      have hka := (hr a (k*z)).1 (by simpa only [mul_assoc, hz, mul_one] using ha)
      have hkb := (hr b (k*z)).1 (by simpa only [mul_assoc, hz, mul_one] using hb)
      simpa only [mul_assoc, hz, mul_one] using (hr p (k*z)).2 (hm.2.2 _ hka hkb)
    exact ⟨fun w => cls (w*z), fun w => hcls _, fun w a ha =>
      hold _ _ (hflip w a (by simpa [towardNeg, hc] using ha)), fun u w m p q he hp hq =>
      hjoin _ _ _ _ _ he (dual hp) (dual hq)⟩

theorem one_node_deletion_of_cambrian (Q : CoxFactor) (hc : BipartiteCambrian Q) (j : Q.B)
    {V : Finset (Q.B →₀ ℝ)} (hV : V ∈ gammaC Q.chi) :
    ∃ U ∈ gammaC Q.chi, ∀ a ∈ V, Finsupp.erase j a ∈ rootCone Q U :=
  erase_of_chamberCongruence Q j (congruence_towardNeg Q j hc) hV

private theorem mem_VI (Q : CoxFactor) (I : Finset Q.B) (x : Q.B →₀ ℝ) :
    x ∈ HXAP.VI Q I ↔ ∀ i ∉ I, x i = 0 := by
  classical
  constructor
  · intro hx i hi
    apply Submodule.span_induction (p := fun y _ => y i = 0) _ _ _ _ hx
    · rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [simpleRoot, hji]
    · rfl
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro t a _ ha
      simp [ha]
  · intro hx
    rw [root_expansion Q x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hx i hi]

private theorem mono_pair (Q : CoxFactor) (F : Refl) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) {x} (hx : x ∈ HXAP.VI Q I) {i} (hi : i ∈ I) :
    bf Q (simpleRoot i) x = x i := by
  have he : grp Q (HXNQ.cJ Q F) x = -x := by
    apply Submodule.span_induction (p := fun y _ => grp Q (HXNQ.cJ Q F) y = -y) _ _ _ _ hx
    · rintro _ ⟨j, hj, rfl⟩
      exact F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi _ (hc j hj)
    · simp
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, neg_add]
    · intro t a _ ha
      rw [map_smul, ha, smul_neg]
  have h := DFunLike.congr_fun he i
  have hj : HXNQ.cJ Q F = Q.chi.prod (Q.chi.colour i) := congrArg Q.chi.prod (Eq.symm (hc i hi))
  rw [hj, prod_coord, ite_eq_left rfl, Finsupp.neg_apply] at h
  linarith

private theorem eps_sq (F : Refl) : epsJ F * epsJ F = 1 := by cases F <;> norm_num [epsJ]

private noncomputable def sector (Q : CoxFactor) (F : Refl) (S : Set Q.B) :
    Submodule ℝ≥0 (Q.B →₀ ℝ) :=
  Submodule.span ℝ≥0 ((fun i => epsJ F • simpleRoot i) '' S)

private theorem sector_mem (Q : CoxFactor) (F : Refl) (S : Set Q.B) (x : Q.B →₀ ℝ) :
    x ∈ sector Q F S ↔ (∀ i ∉ S, x i = 0) ∧ ∀ i ∈ S, 0 ≤ epsJ F * x i := by
  classical
  constructor
  · intro hx
    apply Submodule.span_induction (p := fun y _ =>
        (∀ i ∉ S, y i = 0) ∧ ∀ i ∈ S, 0 ≤ epsJ F * y i) _ _ _ _ hx
    · rintro _ ⟨j, hj, rfl⟩
      constructor
      · intro i hi
        simp [simpleRoot, show j ≠ i from fun e => hi (e ▸ hj)]
      · intro i _
        by_cases h : j = i
        · subst i
          simp [simpleRoot, eps_sq]
        · simp [simpleRoot, h]
    · simp
    · intro a b _ _ ha hb
      exact ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi], fun i hi => by
        simpa only [Finsupp.add_apply, mul_add] using add_nonneg (ha.2 i hi) (hb.2 i hi)⟩
    · intro t a _ ha
      refine ⟨fun i hi => by simp [ha.1 i hi], fun i hi => ?_⟩
      change 0 ≤ epsJ F * (t * a i)
      nlinarith only [mul_nonneg t.coe_nonneg (ha.2 i hi)]
  · rintro ⟨hout, hsign⟩
    rw [root_expansion Q x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ S
    · have hr : epsJ F • simpleRoot i ∈ sector Q F S := Submodule.subset_span ⟨i, hi, rfl⟩
      have ht := (sector Q F S).smul_mem (⟨epsJ F * x i, hsign i hi⟩ : ℝ≥0) hr
      change (epsJ F * x i) • (epsJ F • simpleRoot i) ∈ sector Q F S at ht
      have he : epsJ F * x i * epsJ F = x i := by
        calc _ = (epsJ F * epsJ F) * x i := by ring
             _ = _ := by rw [eps_sq, one_mul]
      rwa [smul_smul, he] at ht
    · simp [hout i hi]

private theorem simple_in_VI (Q : CoxFactor) {I : Finset Q.B} {i : Q.B} (hi : i ∈ I) :
    simpleRoot i ∈ HXAP.VI Q I := Submodule.subset_span ⟨i, hi, rfl⟩

private theorem simple_pos (Q : CoxFactor) (i : Q.B) : IsPosRoot Q (simpleRoot i) :=
  F61.RankApi.IndepAux.simpleRoot_mem_positiveRoots Q.cs i

private theorem mono_coord (Q : CoxFactor) (F : Refl) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) {x} (hx : x ∈ HXAP.VI Q I) (i : Q.B) :
    rootCoords Q I x i = 2 * (epsJ F * x i) := by
  rw [rootCoords_apply]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, bf_comm, mono_pair Q F hc hx hi]
    have hcol := hc i hi
    cases F <;> simp [InJ] at hcol <;> simp [epsJ, hcol]
  · simp [hi, (mem_VI Q I x).mp hx i hi]

private theorem sector_in_fan (Q : CoxFactor) (F : Refl) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) (S : Set Q.B) (hS : S ⊆ I) :
    sector Q F S ∈ (parabolicFan Q I).cones := by
  classical
  let U := S.toFinset.image (simpleRoot (B := Q.B))
  have hU : U ∈ supportedFaces Q I := by
    constructor
    · simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro _ hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        exact pos_mem Q j
      · rintro _ ha _ hb hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact pos_compat_same_colour Q ((hc i (hS (Set.mem_toFinset.mp hi))).trans
          (hc j (hS (Set.mem_toFinset.mp hj))).symm) (fun e => hn (congrArg _ e))
    · rintro _ hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      intro j hj
      by_contra hn
      have hij : i ≠ j := fun e => hn (e ▸ hS (Set.mem_toFinset.mp hi))
      exact Finsupp.mem_support_iff.mp hj (by simp [simpleRoot, hij])
  have he : rootCone Q U = sector Q .SR S := by simp [rootCone, sector, U, epsJ]
  refine ⟨rootCone Q U, ⟨U, hU, rfl⟩, ?_⟩
  ext x
  change (x ∈ HXAP.VI Q I ∧ rootCoords Q I x ∈ rootCone Q U) ↔ _
  rw [he, sector_mem, sector_mem]
  constructor
  · rintro ⟨hx, hz, hp⟩
    simp only [mono_coord Q F hc hx, show epsJ .SR = 1 from rfl, one_mul] at hz hp
    constructor
    · intro i hi
      have hn := hz i hi
      cases F <;> simpa [epsJ] using hn
    · intro i hi
      linarith [hp i hi]
  · rintro ⟨hz, hp⟩
    have hx := (mem_VI Q I x).2 (fun i hi => hz i (fun hs => hi (hS hs)))
    refine ⟨hx, ?_, ?_⟩
    · intro i hi
      rw [mono_coord Q F hc hx, hz i hi, mul_zero, mul_zero]
    · intro i hi
      simpa only [epsJ, one_mul, mono_coord Q F hc hx] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hp i hi))

private theorem signed_pair_sum (Q : CoxFactor) (F : Refl) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) {r x : Q.B →₀ ℝ}
    (hr : r ∈ HXAP.VI Q I) (hx : x ∈ HXAP.VI Q I) :
    epsJ F * bf Q r x = ∑ i ∈ I, r i * (epsJ F * x i) := by
  have he : r = ∑ i ∈ I, r i • simpleRoot i := by
    ext j
    by_cases hj : j ∈ I <;> simp [simpleRoot, Finsupp.single_apply, hj, (mem_VI Q I r).1 hr]
  conv_lhs => arg 2; arg 2; rw [he]
  simp only [bf, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change epsJ F * (r i * bf Q (simpleRoot i) x) = _
  rw [mono_pair Q F hc hx hi]
  ring

private theorem chamber_sector (Q : CoxFactor) (F : Refl) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) {m} (hm : m ∈ HXAP.VI Q I)
    (hs : ∀ i ∈ I, 0 < epsJ F * m i) (y : Q.B →₀ ℝ) :
    HXAPC.InChamberFace Q I m y ↔ y ∈ sector Q F I := by
  rw [sector_mem]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨(mem_VI Q I y).mp hy, fun i hi => ?_⟩
    have hp := h _ (simple_pos Q i) (simple_in_VI Q hi)
    rw [mono_pair Q F hc hm hi, mono_pair Q F hc hy hi] at hp
    have hv := hs i hi
    cases F <;> simp [epsJ] at hv ⊢
    · exact hp.2 hv.le
    · exact hp.1 hv.le
  · rintro ⟨hz, hy⟩
    have hY := (mem_VI Q I y).2 hz
    refine ⟨hY, fun r hr hR => ?_⟩
    obtain ⟨j, hj, hjp⟩ : ∃ j ∈ I, 0 < r j := by
      by_contra! hn
      apply root_ne_zero' Q hr.1
      ext j
      by_cases hj : j ∈ I
      · exact le_antisymm (hn j hj) (hr.2 j)
      · exact (mem_VI Q I r).mp hR j hj
    have hmp : 0 < epsJ F * bf Q r m := by
      rw [signed_pair_sum Q F hc hR hm]
      exact Finset.sum_pos' (fun i hi => mul_nonneg (hr.2 i) (hs i hi).le)
        ⟨j, hj, mul_pos hjp (hs j hj)⟩
    have hyp : 0 ≤ epsJ F * bf Q r y := by
      rw [signed_pair_sum Q F hc hR hY]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (hr.2 i) (hy i hi)
    cases F <;> simp [epsJ] at hmp hyp <;> constructor <;> intro <;> linarith

private theorem sector_flat (Q : CoxFactor) (F : Refl) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) (S : Set Q.B) (hS : S ⊆ I) :
    HXAPC.RootFlat Q I (Submodule.span ℝ ((fun i => epsJ F • simpleRoot i) '' S)) := by
  classical
  have hspan : Submodule.span ℝ ((fun i => epsJ F • simpleRoot i) '' S) = HXAP.VI Q S.toFinset := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.smul_mem _ _ (simple_in_VI Q (Set.mem_toFinset.mpr hi))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      have hx : epsJ F • simpleRoot i ∈ Submodule.span ℝ ((fun j => epsJ F • simpleRoot j) '' S) :=
        Submodule.subset_span ⟨i, Set.mem_toFinset.mp hi, rfl⟩
      change simpleRoot i ∈ Submodule.span ℝ ((fun j => epsJ F • simpleRoot j) '' S)
      simpa only [smul_smul, eps_sq, one_smul] using Submodule.smul_mem _ (epsJ F) hx
  rw [hspan]
  refine ⟨simpleRoot '' ((I : Set Q.B) \ S), ?_, fun x => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨simple_pos Q i, simple_in_VI Q hi.1⟩
  · rw [mem_VI]
    simp only [Set.mem_toFinset]
    constructor
    · intro hz
      have hx := (mem_VI Q I x).2 (fun i hi => hz i (fun hs => hi (hS hs)))
      refine ⟨hx, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      exact (mono_pair Q F hc hx hi.1).trans (hz i hi.2)
    · rintro ⟨hx, hr⟩ i hi
      by_cases hj : i ∈ I
      · rw [← mono_pair Q F hc hx hj]
        exact hr _ ⟨i, ⟨hj, hi⟩, rfl⟩
      · exact (mem_VI Q I x).mp hx i hj

/-- On a parabolic subsystem consisting of isolated J-nodes, the strict J-sector
is a Coxeter chamber. Its coordinate faces and their diagram images are cluster cones. -/
theorem monochromatic_patch (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) {I : Finset Q.B}
    (hc : ∀ i ∈ I, InJ Q F i) (hd : ∀ i ∈ I, δ i ∈ I)
    {m} (hm : m ∈ HXAP.VI Q I) (hs : ∀ i ∈ I, 0 < epsJ F * m i) :
    ∃ n, Nonempty (HXAPC.ChamberPatch Q I (parabolicFan Q I) δ m n) := by
  classical
  let n := Fintype.card (↥I)
  let e : Fin n ≃ ↥I := (Fintype.equivFin ↥I).symm
  let idx : Fin n → Q.B := fun k => (e k).val
  let ray : Fin n → Q.B →₀ ℝ := fun k => epsJ F • simpleRoot (idx k)
  have hi (k) : idx k ∈ I := (e k).property
  have hinj : Function.Injective idx := Subtype.val_injective.comp e.injective
  have hsum (x : Q.B →₀ ℝ) (hx : x ∈ HXAP.VI Q I) :
      x = ∑ k, (epsJ F * x (idx k)) • ray k := by
    have term (j : Q.B) : (epsJ F * x j) • (epsJ F • simpleRoot j) = x j • simpleRoot j := by
      rw [smul_smul, mul_right_comm, eps_sq, one_mul]
    simp only [ray, term]
    change x = ∑ k, (fun j : ↥I => x j • simpleRoot (j : Q.B)) (e k)
    rw [Equiv.sum_comp e (fun j : ↥I => x j • simpleRoot (j : Q.B)),
      Finset.sum_coe_sort I (fun j => x j • simpleRoot j)]
    ext j
    by_cases hj : j ∈ I <;> simp [simpleRoot, Finsupp.single_apply, hj, (mem_VI Q I x).1 hx]
  have img (S : Set (Fin n)) : ray '' S = (fun i => epsJ F • simpleRoot i) '' (idx '' S) := by
    rw [Set.image_image]
  have sub (S : Set (Fin n)) : idx '' S ⊆ (I : Set Q.B) := by
    rintro _ ⟨k, _, rfl⟩
    exact hi k
  refine ⟨n, ⟨{ ray := ray, independent := ?_, unitLength := ?_, interior := ?_,
                  chamber := ?_, faces := ?_, images := ?_, flats := ?_ }⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have he := DFunLike.congr_fun hg (idx k)
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k] at he
    · cases F <;> simpa [ray, simpleRoot, epsJ] using he
    · intro j _ hj
      simp [ray, simpleRoot, show idx j ≠ idx k from fun h => hj (hinj h)]
    · simp
  · intro k
    have hp := mono_pair Q F hc (simple_in_VI Q (hi k)) (hi k)
    change bf Q (simpleRoot (idx k)) (simpleRoot (idx k)) = _ at hp
    rw [show (simpleRoot (idx k)) (idx k) = 1 by simp [simpleRoot]] at hp
    change (CoxeterMatrix.geometricForm Q.M) (epsJ F • _) (epsJ F • _) = 1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change epsJ F * (epsJ F * bf Q (simpleRoot (idx k)) (simpleRoot (idx k))) = 1
    rw [hp, mul_one, eps_sq]
  · exact ⟨_, fun k => hs _ (hi k), hsum m hm⟩
  · intro y
    rw [chamber_sector Q F hc hm hs]
    constructor
    · intro hy
      obtain ⟨hz, hp⟩ := (sector_mem Q F I y).1 hy
      exact ⟨_, fun k => hp _ (hi k), hsum y ((mem_VI Q I y).2 hz)⟩
    · rintro ⟨g, hg, rfl⟩
      apply Submodule.sum_mem
      intro k _
      exact (sector Q F I).smul_mem (⟨g k, hg k⟩ : ℝ≥0) (Submodule.subset_span ⟨idx k, hi k, rfl⟩)
  · intro S
    rw [img]
    exact sector_in_fan Q F hc _ (sub S)
  · intro S
    have he : (fun i => dlin Q δ (ray i)) '' S =
        (fun i => epsJ F • simpleRoot i) '' ((fun i => δ (idx i)) '' S) := by
      rw [Set.image_image]
      simp [ray, dlin, simpleRoot]
    rw [he]
    apply sector_in_fan Q F hc
    rintro _ ⟨k, _, rfl⟩
    exact hd _ (hi k)
  · intro S
    rw [img]
    exact sector_flat Q F hc _ (sub S)

theorem perronFaces_monochromatic (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (I : Finset Q.B)
    (hc : ∀ i ∈ I, InJ Q F i) (hcol : ∀ i, Q.chi.colour (δ i) = Q.chi.colour i)
    (hd : ∀ i ∈ I, δ i ∈ I) (hM : ∀ x, HXAP.InM Q F δ x → x ∈ HXAP.VI Q I) :
    HXAPC.PerronFaces Q F δ I (parabolicFan Q I) := by
  let w : Q.B → ℝ := fun _ => 1
  have hp := Jsum_inM Q F δ w hcol (fun _ _ => rfl)
  apply perronFaces_of_Jsum_patches Q F δ I _ w hcol (fun j _ => ⟨zero_lt_one, rfl⟩)
  intro v hv
  obtain ⟨e, he, h⟩ := strict_germ Q F (signedJsum Q F w) v (fun j hj => by
    rw [Jsum_pair Q F w hj]
    exact zero_lt_one)
  refine ⟨e, he, fun t ht => ?_⟩
  have hm := (HXAP.VI Q I).add_mem (hM _ hp) ((HXAP.VI Q I).smul_mem t (hM _ hv))
  apply monochromatic_patch Q F δ hc hd hm
  intro i hi
  simpa only [bf_comm Q _ (simpleRoot i), mono_pair Q F hc hm hi] using h t ht i (hc i hi)

theorem perronloc_monochromatic (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (I : Finset Q.B)
    (hc : ∀ i ∈ I, InJ Q F i) (hcol : ∀ i, Q.chi.colour (δ i) = Q.chi.colour i)
    (hd : ∀ i ∈ I, δ i ∈ I) (hM : ∀ x, HXAP.InM Q F δ x → x ∈ HXAP.VI Q I) :
    ∃ G : HXAPC.SubsystemFan Q,
      (∀ T ∈ gammaC Q.chi, ∃ K ∈ G.cones, ∀ a ∈ T, ∀ w,
        HXAPC.IsParProj Q I (lam Q (a.filter (· ∈ I))) w → w ∈ K) ∧ HXAPC.PerronFaces Q F δ I G := by
  refine ⟨parabolicFan Q I, ?_, perronFaces_monochromatic Q F δ I hc hcol hd hM⟩
  intro T hT
  obtain ⟨U, hU, hu⟩ := trunc_monochromatic Q I _ hc hT
  exact ⟨coneInVI Q I (rootCone Q U), ⟨_, ⟨U, hU, rfl⟩, rfl⟩,
    fun a ha w hw => (proj_mem_cone_iff Q I a w hw _).2 (hu a ha)⟩

private theorem col_other (Q : CoxFactor) (c : Bool) (x : Q.B →₀ ℝ) {k}
    (hk : Q.chi.colour k ≠ c) : colMap Q c x k = x k := by
  simp [colMap, prod_coord, hk]

private theorem col_negates (Q : CoxFactor) (c : Bool) (x : Q.B →₀ ℝ)
    (hx : ∀ i, Q.chi.colour i ≠ c → x i = 0) : colMap Q c x = -x := by
  rw [root_expansion Q x]
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Q.chi.colour i = c
  · have h := colMap_self Q i
    rw [hi] at h
    simp only [map_smul, h, smul_neg]
  · simp [hx i hi]

private theorem rot_cases (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    (∃ i, Q.chi.colour i = false ∧ a = simpleRoot i ∧ Rphi Q.chi a = -a) ∨
    (∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i ∧ Rphi Q.chi a = -a) ∨
    Rphi Q.chi a = colMap Q true (colMap Q false a) := by
  unfold Rphi
  split
  next h => obtain ⟨i, hi, he⟩ := h; exact Or.inl ⟨i, hi, he, rfl⟩
  next =>
    split
    next h => obtain ⟨i, hi, he⟩ := h; exact Or.inr (Or.inl ⟨i, hi, he, rfl⟩)
    next => exact Or.inr (Or.inr (by simp [colMap, grp, Module.End.mul_apply]))

private theorem forward_white (Q : CoxFactor) {i : Q.B} (hi : Q.chi.colour i = false) :
    Rphi Q.chi (simpleRoot i) = -simpleRoot i := by
  rw [Rphi, ite_eq_left (show ∃ j, Q.chi.colour j = false ∧ simpleRoot i = simpleRoot j from ⟨i, hi, rfl⟩)]

private theorem forward_black (Q : CoxFactor) {i : Q.B} (hi : Q.chi.colour i = true) :
    Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
  rw [Rphi]
  split
  · exact neg_neg _
  · rw [ite_eq_left (show ∃ j, Q.chi.colour j = true ∧ -simpleRoot i = -simpleRoot j from ⟨i, hi, rfl⟩), neg_neg]

private theorem unrotate (Q : CoxFactor) {a b : Q.B →₀ ℝ}
    (h : Compat Q.chi (Rphi Q.chi a) (Rphi Q.chi b)) : Compat Q.chi a b := by
  obtain ⟨k, i, hi, hz⟩ := h
  exact ⟨k+1, i, by simpa only [Function.iterate_succ_apply] using hi,
    by simpa only [Function.iterate_succ_apply] using hz⟩

private theorem rot_preimage (Q : CoxFactor) {a} (ha : a ∈ aPos Q.cs) :
    ∃ b ∈ aPos Q.cs, Rphi Q.chi b = a := by
  let f : ↥(aPos Q.cs) → ↥(aPos Q.cs) := fun b => ⟨_, rot_mem Q _ b.property⟩
  have hf : Function.Injective f := fun {x y} h => Subtype.ext (rot_inj Q x.property y.property (congrArg Subtype.val h))
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective hf ⟨a, ha⟩
  exact ⟨b, b.property, congrArg Subtype.val hb⟩

private theorem sparse_of_neg (Q : CoxFactor) {a b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs)
    {c : Bool} (h : ∀ i, Q.chi.colour i = c → a i = -b i)
    {j k} (hj : Q.chi.colour j = c) (hk : Q.chi.colour k = c) (hp : 0 < a j)
    (hne : j ≠ k) : a k = 0 := by
  rw [h j hj] at hp
  have he := neg_coord_root Q hb (neg_pos.mp hp)
  simp [h k hk, he, simpleRoot, hne]

/-- Compatibility with all the positive J-simples forces a positive coefficient
outside J to be the only nonzero coefficient of that colour. -/
private theorem sparse_opposite (Q : CoxFactor) (F : Refl) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs)
    (h : ∀ i, InJ Q F i → Compat Q.chi (simpleRoot i) a)
    {j k} (hj : ¬ InJ Q F j) (hk : ¬ InJ Q F k) (hp : 0 < a j) (hne : j ≠ k) : a k = 0 := by
  cases F with
  | S =>
    simp [InJ] at hj hk
    let b := Rphi Q.chi a
    have hzero (i) (hi : Q.chi.colour i = false) : b i = 0 := by
      have hcomp := compat_rotate Q (pos_mem Q i) ha (h i hi)
      rw [forward_white Q hi] at hcomp
      exact (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ (rot_mem Q a ha)).1 hcomp
    rcases rot_cases Q a with ⟨i, hi, he, _⟩ | ⟨i, _, he, _⟩ | he
    · have hij : i ≠ j := fun e => by simp [e, hj] at hi
      simp [he, simpleRoot, hij] at hp
    · by_cases hij : i = j <;> norm_num [he, simpleRoot, hij] at hp
    · have hb : colMap Q true b = -b := col_negates Q true b (fun i hi => hzero i (by simpa using hi))
      have hlin : colMap Q false a = -b := by
        change b = _ at he
        rw [he] at hb
        simpa only [colMap, grp, ← Module.End.mul_apply, ← map_mul, F44.Bridge.prod_mul_self,
          ← mul_assoc, one_mul, map_one, Module.End.one_apply] using hb.trans (congrArg Neg.neg he.symm)
      apply sparse_of_neg Q (rot_mem Q a ha) _ hj hk hp hne
      intro i hi
      have eq := DFunLike.congr_fun hlin i
      simpa only [col_other Q false a (k := i) (by simp [hi]), Finsupp.neg_apply] using eq
  | SR =>
    simp [InJ] at hj hk
    obtain ⟨b, hb, he⟩ := rot_preimage Q ha
    have hzero (i) (hi : Q.chi.colour i = true) : b i = 0 := by
      have hcomp := h i hi
      rw [← he, ← forward_black Q hi] at hcomp
      exact (F49.C1Api.compat_neg_simple Q.cs Q.chi i _ hb).1 (unrotate Q hcomp)
    rcases rot_cases Q b with ⟨i, _, hi, hr⟩ | ⟨i, hi, hb', _⟩ | hr
    · rw [← he, hr, hi] at hp
      by_cases hij : i = j <;> norm_num [simpleRoot, hij] at hp
    · have hz := hzero i hi
      simp [hb', simpleRoot] at hz
    · have hb' := col_negates Q false b (fun i hi => hzero i (by simpa using hi))
      apply sparse_of_neg Q hb _ hj hk hp hne
      intro i hi
      rw [← he, hr, col_other Q true _ (by simp [hi]), hb', Finsupp.neg_apply]

/-- Parabolic truncation for a face that extends to a compatible set containing
the positive simple roots of J, with either colouring and arbitrary retained nodes. -/
theorem trunc_with_colour_simples (Q : CoxFactor) (F : Refl) (I : Finset Q.B)
    (hJ : ∀ j, InJ Q F j → j ∈ I) {T W : Finset (Q.B →₀ ℝ)}
    (hW : W ∈ gammaC Q.chi) (hTW : T ⊆ W) (hs : ∀ j, InJ Q F j → simpleRoot j ∈ W) :
    ∃ U ∈ supportedFaces Q I, ∀ a ∈ T, a.filter (· ∈ I) ∈ rootCone Q U := by
  classical
  refine ⟨_, filtered_face Q I hW, fun a ha => ?_⟩
  have haw := hTW ha
  have ham := face_apos Q hW haw
  apply prune_support Q I hW
  · by_cases hall : a.support ⊆ I
    · rw [filter_of_support Q hall]
      exact Submodule.subset_span haw
    obtain ⟨j, hj, hji⟩ := Finset.not_subset.mp hall
    have hn := Finsupp.mem_support_iff.mp hj
    have hjJ : ¬ InJ Q F j := fun h => hji (hJ _ h)
    have hcomp (i) (hi : InJ Q F i) : Compat Q.chi (simpleRoot i) a := by
      apply face_compat Q hW (hs i hi) haw
      rintro rfl
      have hij : i ≠ j := fun e => hji (e ▸ hJ i hi)
      simp [simpleRoot, hij] at hn
    by_cases hp : a j < 0
    · rw [neg_coord_root Q ham hp]
      have he : (-simpleRoot j : Q.B →₀ ℝ).filter (· ∈ I) = 0 := by
        ext k
        by_cases h : j = k <;> simp_all [simpleRoot]
      exact he ▸ Submodule.zero_mem _
    have hjp := lt_of_le_of_ne (le_of_not_gt hp) (Ne.symm hn)
    have he : a.filter (· ∈ I) = ∑ i ∈ I, a i • simpleRoot i := by
      ext i
      simp [Finsupp.filter_apply, simpleRoot, Finsupp.single_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i hi
    have hji' : j ≠ i := fun e => hji (e ▸ hi)
    by_cases hiJ : InJ Q F i
    · have hp' : 0 ≤ a i := by
        by_contra! hlt
        have eq := neg_coord_root Q ham hlt
        simp [eq, simpleRoot, Ne.symm hji'] at hn
      exact (rootCone Q W).smul_mem (⟨_, hp'⟩ : ℝ≥0) (Submodule.subset_span (hs i hiJ))
    · simp [sparse_opposite Q F ham hcomp hjJ hiJ hjp hji']
  · intro k hk
    by_contra hn
    exact Finsupp.mem_support_iff.mp hk (by simp [hn])

open Filter Topology in
private theorem stable_root_signs (Q : CoxFactor) (p v : Q.B →₀ ℝ) :
    ∃ e > (0 : ℝ), ∀ t ∈ Set.Ioo 0 e, ∀ r, IsPosRoot Q r →
      (0 < bf Q r p → 0 < bf Q r (p + t • v)) ∧
      (bf Q r p < 0 → bf Q r (p + t • v) < 0) := by
  classical
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ r : ↥(aPos Q.cs),
      (0 < bf Q r p → 0 < bf Q r p + t * bf Q r v) ∧
      (bf Q r p < 0 → bf Q r p + t * bf Q r v < 0) := by
    apply Filter.eventually_all.mpr
    intro r
    have hc : Continuous (fun t : ℝ => bf Q r p + t * bf Q r v) := by fun_prop
    rcases lt_trichotomy (0 : ℝ) (bf Q r p) with h | h | h
    · have he := (isOpen_lt continuous_const hc).mem_nhds (x := (0 : ℝ))
          (show 0 < bf Q r p + 0 * bf Q r v by simpa using h)
      filter_upwards [he] with t ht
      exact ⟨fun _ => ht, fun h' => (h.not_gt h').elim⟩
    · exact Eventually.of_forall (fun _ => ⟨fun h' => (h'.ne h).elim, fun h' => (h'.ne' h).elim⟩)
    · have he := (isOpen_lt hc continuous_const).mem_nhds (x := (0 : ℝ))
          (show bf Q r p + 0 * bf Q r v < 0 by simpa using h)
      filter_upwards [he] with t ht
      exact ⟨fun h' => (h.not_gt h').elim, fun _ => ht⟩
  obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨e, he, fun t ht r hr => ?_⟩
  have ht' : dist t 0 < e := by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  simpa only [bf, map_add, map_smul, smul_eq_mul] using
    h ht' ⟨r, (F16.mem_aPos Q.cs _).2 (Or.inl hr)⟩

private theorem chamber_trans (Q : CoxFactor) {I : Finset Q.B} {a b y}
    (hab : HXAPC.InChamberFace Q I a b) (hby : HXAPC.InChamberFace Q I b y) :
    HXAPC.InChamberFace Q I a y := by
  refine ⟨hby.1, fun r hr hI => ?_⟩
  exact ⟨(hby.2 r hr hI).1 ∘ (hab.2 r hr hI).1, (hby.2 r hr hI).2 ∘ (hab.2 r hr hI).2⟩

private theorem chamber_extend (Q : CoxFactor) {I : Finset Q.B} {x y}
    (hy : y ∈ HXAP.VI Q I) (hx : HXAPC.InChamberFace Q I y x) :
    ∃ s > (0 : ℝ), HXAPC.InChamberFace Q I y (y + s • (y - x)) := by
  obtain ⟨e, he, h⟩ := stable_root_signs Q y (y-x)
  let s := e/2
  have hs : s ∈ Set.Ioo 0 e := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  refine ⟨s, hs.1, (HXAP.VI Q I).add_mem hy ((HXAP.VI Q I).smul_mem s ((HXAP.VI Q I).sub_mem hy hx.1)), ?_⟩
  intro r hr hrI
  have H := h s hs r hr
  rcases lt_trichotomy (bf Q r y) 0 with hn | hz | hp
  · exact ⟨fun h' => (hn.not_ge h').elim, fun _ => (H.2 hn).le⟩
  · have hh := hx.2 r hr hrI
    have hx0 : bf Q r x = 0 := le_antisymm (hh.2 hz.le) (hh.1 hz.ge)
    simp [bf] at hz hx0 ⊢
    simp [hz, hx0]
  · exact ⟨fun _ => (H.1 hp).le, fun h' => (hp.not_ge h').elim⟩

/-- A patch belongs to the entire relative interior of its Coxeter face. -/
private theorem patch_transfer (Q : CoxFactor) {I : Finset Q.B} {G : HXAPC.SubsystemFan Q}
    {δ : Equiv.Perm Q.B} {m y : Q.B →₀ ℝ} {n : ℕ}
    (P : HXAPC.ChamberPatch Q I G δ m n)
    (hmy : HXAPC.InChamberFace Q I m y) (hym : HXAPC.InChamberFace Q I y m) :
    Nonempty (HXAPC.ChamberPatch Q I G δ y n) := by
  obtain ⟨s, hs, h⟩ := chamber_extend Q hmy.1 hym
  let z := y + s • (y - m)
  obtain ⟨f, hf, hz⟩ := (P.chamber z).1 (chamber_trans Q hmy h)
  obtain ⟨g, hg, hm⟩ := P.interior
  have hface (x) : HXAPC.InChamberFace Q I y x ↔ HXAPC.InChamberFace Q I m x :=
    ⟨chamber_trans Q hmy, chamber_trans Q hym⟩
  refine ⟨{ P with chamber := fun x => (hface x).trans (P.chamber x), interior := ?_ }⟩
  have hpos : 0 < (1+s : ℝ) := by positivity
  refine ⟨fun i => (1+s)⁻¹ * (f i + s * g i),
    fun i => mul_pos (inv_pos.mpr hpos) (add_pos_of_nonneg_of_pos (hf i) (mul_pos hs (hg i))), ?_⟩
  have he : z + s • m = (1+s) • y := by simp only [z, smul_sub, add_smul, one_smul]; abel
  have hsum := congrArg₂ (fun a b : Q.B →₀ ℝ => a + s • b) hz hm
  calc
    y = (1+s)⁻¹ • (z + s • m) := by rw [he, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = _ := by
      rw [hsum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul s, ← add_smul, smul_smul]

private theorem face_segment (Q : CoxFactor) {I : Finset Q.B} {p y}
    (hp : HXAPC.InChamberFace Q I y p) (hy : y ∈ HXAP.VI Q I) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HXAPC.InChamberFace Q I (p + t • (y-p)) y ∧ HXAPC.InChamberFace Q I y (p + t • (y-p)) := by
  let q := p + t • (y-p)
  have hq := (HXAP.VI Q I).add_mem hp.1 ((HXAP.VI Q I).smul_mem t ((HXAP.VI Q I).sub_mem hy hp.1))
  have coef : 0 < 1-t := sub_pos.mpr ht.2
  have signs (r) (hr : IsPosRoot Q r) (hI : r ∈ HXAP.VI Q I) :
      (0 ≤ bf Q r q ↔ 0 ≤ bf Q r y) ∧ (bf Q r q ≤ 0 ↔ bf Q r y ≤ 0) := by
    have eq : bf Q r q = (1-t) * bf Q r p + t * bf Q r y := by simp [q, bf]; ring
    obtain ⟨hp', hn'⟩ := hp.2 r hr hI
    rcases lt_trichotomy (bf Q r y) 0 with hn | hz | hpos
    · have hqn : bf Q r q < 0 := eq.trans_lt (add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos coef.le (hn' hn.le)) (mul_neg_of_pos_of_neg ht.1 hn))
      simp [hn.le, hqn.le, not_le.mpr hn, not_le.mpr hqn]
    · have hp0 := le_antisymm (hn' hz.le) (hp' hz.ge)
      simp [eq, hp0, hz]
    · have hqp : 0 < bf Q r q := eq ▸ add_pos_of_nonneg_of_pos
          (mul_nonneg coef.le (hp' hpos.le)) (mul_pos ht.1 hpos)
      simp [hpos.le, hqp.le, not_le.mpr hpos, not_le.mpr hqp]
  exact ⟨⟨hy, fun r hr hI => ⟨(signs r hr hI).1.mp, (signs r hr hI).2.mp⟩⟩,
    ⟨hq, fun r hr hI => ⟨(signs r hr hI).1.mpr, (signs r hr hI).2.mpr⟩⟩⟩

/-- The directional patch requirement is exactly the static requirement on
Coxeter faces incident to p and meeting M in their relative interior. -/
theorem patch_germ_iff_incident (Q : CoxFactor) (I : Finset Q.B) (G : HXAPC.SubsystemFan Q)
    (δ : Equiv.Perm Q.B) (M : Submodule ℝ (Q.B →₀ ℝ)) (hM : M ≤ HXAP.VI Q I) {p} (hp : p ∈ M) :
    (∀ v ∈ M, ∃ e > (0 : ℝ), ∀ t ∈ Set.Ioo 0 e, ∃ n, Nonempty (HXAPC.ChamberPatch Q I G δ (p + t • v) n)) ↔
      ∀ y ∈ M, HXAPC.InChamberFace Q I y p → ∃ n, Nonempty (HXAPC.ChamberPatch Q I G δ y n) := by
  constructor
  · intro h y hy hpy
    obtain ⟨e, he, hpatch⟩ := h _ (M.sub_mem hy hp)
    let t := min e 1 / 2
    have hmin := lt_min he (zero_lt_one : (0 : ℝ) < 1)
    have ht : 0 < t := half_pos hmin
    have hsmall := half_lt_self hmin
    obtain ⟨n, ⟨P⟩⟩ := hpatch t ⟨ht, hsmall.trans_le (min_le_left ..)⟩
    obtain ⟨h₁, h₂⟩ := face_segment Q hpy (hM hy) ⟨ht, hsmall.trans_le (min_le_right ..)⟩
    exact ⟨n, patch_transfer Q P h₁ h₂⟩
  · intro h v hv
    obtain ⟨e, he, hs⟩ := stable_root_signs Q p v
    refine ⟨e, he, fun t ht => h _ (M.add_mem hp (M.smul_mem t hv)) ⟨hM hp, ?_⟩⟩
    intro r hr _
    have hh := hs t ht r hr
    exact ⟨fun h' => le_of_not_gt fun hn => (hh.2 hn).not_ge h',
      fun h' => le_of_not_gt fun hp' => (hh.1 hp').not_ge h'⟩

private theorem mem_msub (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (x : Q.B →₀ ℝ) :
    x ∈ HXAPC.Msub Q F δ ↔ HXAP.InM Q F δ x := by
  change _ + x = 0 ↔ _ = -x
  exact add_eq_zero_iff_eq_neg

/-- No edge of the Coxeter diagram joins these two sets of nodes. -/
def OrthNodes (Q : CoxFactor) (A B : Finset Q.B) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, bf Q (simpleRoot i) (simpleRoot j) = 0

private theorem orthNodes_symm (Q : CoxFactor) {A B} (h : OrthNodes Q A B) : OrthNodes Q B A :=
  fun j hj i hi => (bf_comm Q _ _).trans (h i hi j hj)

private theorem orthNodes_disjoint (Q : CoxFactor) {A B} (h : OrthNodes Q A B) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (F16.Glue.geometricForm_pos Q.cs _ (root_ne_zero' Q (simple_pos Q i).1)).ne' (h i hi i hj)

private theorem vi_mono (Q : CoxFactor) {A B : Finset Q.B} (h : A ⊆ B) : HXAP.VI Q A ≤ HXAP.VI Q B :=
  fun _ hx => (mem_VI Q B _).2 fun i hi => (mem_VI Q A _).1 hx i (fun ha => hi (h ha))

private theorem orth_pair (Q : CoxFactor) {A B} (h : OrthNodes Q A B)
    {x y} (hx : x ∈ HXAP.VI Q A) (hy : y ∈ HXAP.VI Q B) : bf Q x y = 0 := by
  have hr (i) (hi : i ∈ A) : bf Q (simpleRoot i) y = 0 := by
    conv_lhs => arg 3; rw [root_expansion Q y]
    simp only [bf, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    change y j * bf Q (simpleRoot i) (simpleRoot j) = 0
    by_cases hj : j ∈ B
    · rw [h i hi j hj, mul_zero]
    · rw [(mem_VI Q B y).mp hy j hj, zero_mul]
  conv_lhs => arg 2; rw [root_expansion Q x]
  simp only [bf, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  change x i * bf Q (simpleRoot i) y = 0
  by_cases hi : i ∈ A
  · rw [hr i hi, mul_zero]
  · rw [(mem_VI Q A x).mp hx i hi, zero_mul]

private theorem vi_filter (Q : CoxFactor) (A : Finset Q.B) (x : Q.B →₀ ℝ) :
    x.filter (· ∈ A) ∈ HXAP.VI Q A := by
  apply (mem_VI Q A _).2
  intro i hi
  simp [hi]

private theorem split_filter (Q : CoxFactor) {A B} (hd : Disjoint A B)
    {x} (hx : x ∈ HXAP.VI Q (A ∪ B)) :
    x.filter (· ∈ A) + x.filter (· ∈ B) = x := by
  ext i
  by_cases ha : i ∈ A
  · simp [ha, Finset.disjoint_left.mp hd ha]
  · by_cases hb : i ∈ B
    · simp [ha, hb]
    · simp [ha, hb, (mem_VI Q _ x).1 hx i (by simp [ha, hb])]

private theorem par_fixes_orth (Q : CoxFactor) {A B} (h : OrthNodes Q A B)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs (A : Set Q.B))
    {y} (hy : y ∈ HXAP.VI Q B) : grp Q g y = y := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    have hz := orth_pair Q h (simple_in_VI Q hi) hy
    simp [grp, F16.Glue.geometricRepresentation_simple_apply, bf] at hz ⊢
    simp [hz]
  | one => simp [grp]
  | mul a b _ _ ha hb =>
    rw [show grp Q (a*b) y = grp Q a (grp Q b y) from F16.Glue.geometricRepresentation_mul_apply .., hb, ha]
  | inv a _ ha =>
    simpa only [grp, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] using congrArg (grp Q a⁻¹) ha.symm

private theorem root_signs (Q : CoxFactor) {x} (hx : x ∈ roots Q.cs) : IsNonneg x ∨ IsNonneg (-x) := by
  obtain ⟨w, i, rfl⟩ := hx
  rcases lt_or_gt_of_ne (Q.cs.length_simple_mul_ne w⁻¹ i).symm with h | h
  · exact Or.inl (by simpa only [inv_inv, grp] using (left_signs Q w⁻¹ i).1.mp h)
  · exact Or.inr (by simpa only [inv_inv, grp] using (left_signs Q w⁻¹ i).2.mp h)

/-- Every positive root supported in an orthogonal union lies in one summand. -/
theorem root_in_orth_union (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {r}
    (hr : IsPosRoot Q r) (hI : r ∈ HXAP.VI Q (A ∪ B)) : r ∈ HXAP.VI Q A ∨ r ∈ HXAP.VI Q B := by
  classical
  let H := F16.parabolic Q.cs (A : Set Q.B)
  let : Fintype H := Fintype.ofFinite _
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset H)
    (fun g => Q.cs.length (g : Q.G)) Finset.univ_nonempty
  have hneg (i : Q.B) (hi : i ∈ A) : IsNonneg ((-1 : ℝ) • grp Q (m : Q.G)⁻¹ (simpleRoot i)) := by
    have hs : Q.cs.simple i ∈ H := Subgroup.subset_closure ⟨i, hi, rfl⟩
    have hle := hmax (⟨_, hs⟩ * m) (Finset.mem_univ _)
    simpa using (left_signs Q m i).2.mp (lt_of_le_of_ne hle (Q.cs.length_simple_mul_ne _ _))
  let a := r.filter (· ∈ A)
  let b := r.filter (· ∈ B)
  have ha := vi_filter Q A r
  have hb := vi_filter Q B r
  have hab : a + b = r := split_filter Q (orthNodes_disjoint Q h) hI
  let g := (m : Q.G)⁻¹
  have hg : g ∈ H := H.inv_mem m.property
  have hgb : grp Q g b = b := par_fixes_orth Q h hg hb
  have hga : IsNonneg (-grp Q g a) := by
    simpa using sign_of_columns Q A g (-1) hneg (r := a)
      (fun i => by by_cases hi : i ∈ A <;> simp [a, hi, hr.2]) ((mem_VI Q A _).1 ha)
  have hgr : grp Q g r ∈ roots Q.cs := by
    obtain ⟨w, i, he⟩ := hr.1
    exact ⟨g*w, i, by simpa only [grp, F16.Glue.geometricRepresentation_mul_apply] using congrArg (grp Q g) he⟩
  have hoff (i : Q.B) (hi : i ∉ A) : grp Q g a i = 0 := by
    have hg' : g ∈ F16.parabolic Q.cs {j | j ≠ i} :=
      Subgroup.closure_mono (Set.image_mono (show (A : Set Q.B) ⊆ {j | j ≠ i} from
        fun j hj e => hi (e ▸ hj))) hg
    rw [parabolic_coordinate Q i hg', (mem_VI Q A _).1 ha i hi]
  rcases root_signs Q hgr with hpos | hminus
  · right
    have hz : grp Q g a = 0 := by
      ext i
      by_cases hi : i ∈ A
      · have hp := hpos i
        rw [← hab, map_add, hgb, Finsupp.add_apply, (mem_VI Q B _).1 hb i
          (Finset.disjoint_left.mp (orthNodes_disjoint Q h) hi), add_zero] at hp
        exact le_antisymm (neg_nonneg.mp (hga i)) hp
      · exact hoff i hi
    have ha0 : a = 0 := by
      have eq := congrArg (grp Q g⁻¹) hz
      simpa only [grp, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply, map_zero] using eq
    simpa only [← hab, ha0, zero_add] using (show b ∈ HXAP.VI Q B from hb)
  · left
    have hb0 : b = 0 := by
      ext i
      by_cases hi : i ∈ B
      · have hn := hminus i
        rw [← hab, map_add, hgb, Finsupp.neg_apply, Finsupp.add_apply,
          hoff i (Finset.disjoint_right.mp (orthNodes_disjoint Q h) hi), zero_add] at hn
        exact le_antisymm (neg_nonneg.mp hn) (by simpa [b, hi] using hr.2 i)
      · exact (mem_VI Q B _).1 hb i hi
    simpa only [← hab, hb0, add_zero] using (show a ∈ HXAP.VI Q A from ha)

theorem chamber_orth_product (Q : CoxFactor) {A B} (h : OrthNodes Q A B)
    {a a' b b' : Q.B →₀ ℝ} (ha : a ∈ HXAP.VI Q A) (ha' : a' ∈ HXAP.VI Q A)
    (hb : b ∈ HXAP.VI Q B) (hb' : b' ∈ HXAP.VI Q B) :
    HXAPC.InChamberFace Q (A ∪ B) (a+b) (a'+b') ↔
      HXAPC.InChamberFace Q A a a' ∧ HXAPC.InChamberFace Q B b b' := by
  have left (r) (hr : r ∈ HXAP.VI Q A) (x y : Q.B →₀ ℝ) (hy : y ∈ HXAP.VI Q B) :
      bf Q r (x+y) = bf Q r x := by
    simp only [bf, map_add]
    rw [show (CoxeterMatrix.geometricForm Q.M) r y = 0 from orth_pair Q h hr hy, add_zero]
  have right (r) (hr : r ∈ HXAP.VI Q B) (x y : Q.B →₀ ℝ) (hx : x ∈ HXAP.VI Q A) :
      bf Q r (x+y) = bf Q r y := by
    simp only [bf, map_add]
    rw [show (CoxeterMatrix.geometricForm Q.M) r x = 0 from orth_pair Q (orthNodes_symm Q h) hr hx, zero_add]
  constructor
  · intro hc
    refine ⟨⟨ha', ?_⟩, ⟨hb', ?_⟩⟩
    · intro r hr hA
      have e := hc.2 r hr (vi_mono Q (Finset.subset_union_left (s₂ := B)) hA)
      rwa [left r hA a b hb, left r hA a' b' hb'] at e
    · intro r hr hB
      have e := hc.2 r hr (vi_mono Q (Finset.subset_union_right (s₁ := A)) hB)
      rwa [right r hB a b ha, right r hB a' b' ha'] at e
  · rintro ⟨ca, cb⟩
    refine ⟨Submodule.add_mem _ (vi_mono Q Finset.subset_union_left ha') (vi_mono Q Finset.subset_union_right hb'), ?_⟩
    intro r hr hI
    rcases root_in_orth_union Q h hr hI with hA | hB
    · simpa only [left r hA a b hb, left r hA a' b' hb'] using ca.2 r hr hA
    · simpa only [right r hB a b ha, right r hB a' b' ha'] using cb.2 r hr hB

private theorem filter_left (Q : CoxFactor) {A B : Finset Q.B} (hd : Disjoint A B)
    {a b} (ha : a ∈ HXAP.VI Q A) (hb : b ∈ HXAP.VI Q B) :
    (a+b).filter (· ∈ A) = a := by
  ext i
  by_cases hi : i ∈ A
  · simp [hi, (mem_VI Q B b).1 hb i (Finset.disjoint_left.mp hd hi)]
  · simp [hi, (mem_VI Q A a).1 ha i hi]

private theorem unique_orth_add (Q : CoxFactor) {A B : Finset Q.B} (hd : Disjoint A B)
    {a a' b b'} (ha : a ∈ HXAP.VI Q A) (ha' : a' ∈ HXAP.VI Q A)
    (hb : b ∈ HXAP.VI Q B) (hb' : b' ∈ HXAP.VI Q B) (eq : a+b = a'+b') :
    a = a' ∧ b = b' := by
  have e := congrArg (Finsupp.filter (· ∈ A)) eq
  rw [filter_left Q hd ha hb, filter_left Q hd ha' hb'] at e
  exact ⟨e, add_left_cancel (e ▸ eq)⟩

private theorem coords_vi (Q : CoxFactor) (A : Finset Q.B) (x : Q.B →₀ ℝ) : rootCoords Q A x ∈ HXAP.VI Q A := by
  apply (mem_VI Q A _).2
  intro i hi
  simp [rootCoords_apply, hi]

private theorem coords_union_left (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {a}
    (ha : a ∈ HXAP.VI Q A) : rootCoords Q (A ∪ B) a = rootCoords Q A a := by
  ext i
  by_cases hi : i ∈ A
  · simp [rootCoords_apply, hi]
  · by_cases hj : i ∈ B
    · simp [rootCoords_apply, hi, hj, orth_pair Q h ha (simple_in_VI Q hj)]
    · simp [rootCoords_apply, hi, hj]

private theorem coords_orth_add (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {a b}
    (ha : a ∈ HXAP.VI Q A) (hb : b ∈ HXAP.VI Q B) :
    rootCoords Q (A ∪ B) (a+b) = rootCoords Q A a + rootCoords Q B b := by
  rw [map_add, coords_union_left Q h ha]
  exact congrArg (_ + ·) (by simpa only [Finset.union_comm B A] using coords_union_left Q (orthNodes_symm Q h) hb)

private theorem rootCone_vi (Q : CoxFactor) {A T} (hT : T ∈ supportedFaces Q A) {r} (hr : r ∈ rootCone Q T) :
    r ∈ HXAP.VI Q A := by
  have h : rootCone Q T ≤ (HXAP.VI Q A).restrictScalars ℝ≥0 := by
    apply Submodule.span_le.mpr
    intro a ha
    exact (mem_VI Q A a).2 (fun i hi => Finsupp.notMem_support_iff.mp (fun h => hi (hT.2 a ha h)))
  exact h hr

private theorem cone_orth_union (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {T U}
    (hT : T ∈ supportedFaces Q A) (hU : U ∈ supportedFaces Q B) :
    coneInVI Q (A ∪ B) (rootCone Q (T ∪ U)) =
      coneInVI Q A (rootCone Q T) ⊔ coneInVI Q B (rootCone Q U) := by
  classical
  have hu : rootCone Q (T ∪ U) = rootCone Q T ⊔ rootCone Q U := by
    simp only [rootCone, Finset.coe_union, Submodule.span_union]
  ext x
  change (x ∈ HXAP.VI Q (A ∪ B) ∧ rootCoords Q (A ∪ B) x ∈ rootCone Q (T ∪ U)) ↔ _
  rw [hu]
  constructor
  · rintro ⟨hx, hrc⟩
    let a := x.filter (· ∈ A)
    let b := x.filter (· ∈ B)
    have ha := vi_filter Q A x
    have hb := vi_filter Q B x
    have e : a+b = x := split_filter Q (orthNodes_disjoint Q h) hx
    obtain ⟨p, hp, q, hq, ep⟩ := Submodule.mem_sup.mp hrc
    rw [← e, coords_orth_add Q h ha hb] at ep
    obtain ⟨ep₁, ep₂⟩ := unique_orth_add Q (orthNodes_disjoint Q h) (rootCone_vi Q hT hp)
      (coords_vi Q A a) (rootCone_vi Q hU hq) (coords_vi Q B b) ep
    rw [ep₁] at hp
    rw [ep₂] at hq
    exact Submodule.mem_sup.mpr ⟨a, ⟨ha, hp⟩, b, ⟨hb, hq⟩, e⟩
  · intro hx
    obtain ⟨a, ⟨ha, hp⟩, b, ⟨hb, hq⟩, rfl⟩ := Submodule.mem_sup.mp hx
    change a ∈ HXAP.VI Q A at ha
    change b ∈ HXAP.VI Q B at hb
    rw [coords_orth_add Q h ha hb]
    exact ⟨Submodule.add_mem _ (vi_mono Q Finset.subset_union_left ha) (vi_mono Q Finset.subset_union_right hb),
      Submodule.add_mem_sup hp hq⟩

private theorem flat_orth_product (Q : CoxFactor) {A B} (h : OrthNodes Q A B)
    {U V : Submodule ℝ (Q.B →₀ ℝ)} (hu : HXAPC.RootFlat Q A U) (hv : HXAPC.RootFlat Q B V) :
    HXAPC.RootFlat Q (A ∪ B) (U ⊔ V) := by
  obtain ⟨D, hD, hU⟩ := hu
  obtain ⟨E, hE, hV⟩ := hv
  refine ⟨D ∪ E, ?_, fun x => ?_⟩
  · rintro r (hr | hr)
    · exact ⟨(hD _ hr).1, vi_mono Q Finset.subset_union_left (hD _ hr).2⟩
    · exact ⟨(hE _ hr).1, vi_mono Q Finset.subset_union_right (hE _ hr).2⟩
  · constructor
    · rintro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨hA, hd⟩ := (hU a).1 ha
      obtain ⟨hB, he⟩ := (hV b).1 hb
      refine ⟨Submodule.add_mem _ (vi_mono Q Finset.subset_union_left hA) (vi_mono Q Finset.subset_union_right hB), ?_⟩
      rintro r (hr | hr)
      · change (CoxeterMatrix.geometricForm Q.M) r (a+b) = 0
        rw [map_add]
        change bf Q r a + bf Q r b = 0
        rw [hd r hr, orth_pair Q h (hD _ hr).2 hB, add_zero]
      · change (CoxeterMatrix.geometricForm Q.M) r (a+b) = 0
        rw [map_add]
        change bf Q r a + bf Q r b = 0
        rw [he r hr, orth_pair Q (orthNodes_symm Q h) (hE _ hr).2 hA, add_zero]
    · rintro ⟨hI, hz⟩
      let a := x.filter (· ∈ A)
      let b := x.filter (· ∈ B)
      have hab : a+b = x := split_filter Q (orthNodes_disjoint Q h) hI
      refine Submodule.mem_sup.mpr ⟨a, (hU _).2 ⟨vi_filter Q A x, ?_⟩,
        b, (hV _).2 ⟨vi_filter Q B x, ?_⟩, hab⟩
      · intro r hr
        have eq := hz r (Or.inl hr)
        rw [← hab] at eq
        simpa only [bf, map_add, show (CoxeterMatrix.geometricForm Q.M) r b = 0 from
          orth_pair Q h (hD _ hr).2 (vi_filter Q B x), add_zero] using eq
      · intro r hr
        have eq := hz r (Or.inr hr)
        rw [← hab] at eq
        simpa only [bf, map_add, show (CoxeterMatrix.geometricForm Q.M) r a = 0 from
          orth_pair Q (orthNodes_symm Q h) (hE _ hr).2 (vi_filter Q A x), zero_add] using eq

private theorem vi_disjoint (Q : CoxFactor) {A B : Finset Q.B} (hd : Disjoint A B) :
    Disjoint (HXAP.VI Q A) (HXAP.VI Q B) := by
  rw [Submodule.disjoint_def]
  intro x ha hb
  ext i
  by_cases hi : i ∈ A
  · exact (mem_VI Q B x).1 hb i (Finset.disjoint_left.mp hd hi)
  · exact (mem_VI Q A x).1 ha i hi

private theorem patch_ray_vi (Q : CoxFactor) {A G δ m n} (P : HXAPC.ChamberPatch Q A G δ m n) (i : Fin n) :
    P.ray i ∈ HXAP.VI Q A := by
  have h := (P.chamber (P.ray i)).2
  refine (h ⟨fun k => if k = i then 1 else 0, fun k => by by_cases hk : k = i <;> simp [hk], ?_⟩).1
  simp [ite_smul]

private theorem patch_cone_mem (Q : CoxFactor) {A G δ m n} (P : HXAPC.ChamberPatch Q A G δ m n)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    HXAPC.InChamberFace Q A m (∑ i, g i • P.ray i) := (P.chamber _).2 ⟨g, hg, rfl⟩

private abbrev colouring26 (Q : CoxFactor) : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩

private theorem tau_off (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {x}
    (hx : x ∈ HXAP.VI Q A) {j} (hj : j ∈ B) : F26.tauC (colouring26 Q) true x j = 0 := by
  have hz := (mem_VI Q A x).1 hx j (Finset.disjoint_right.mp (orthNodes_disjoint Q h) hj)
  have hp := orth_pair Q (orthNodes_symm Q h) (simple_in_VI Q hj) hx
  unfold F26.tauC
  split
  · exact hz
  · change grp Q (Q.chi.prod true) x j = 0
    simp [prod_coord, hp, hz]

private theorem compat_orth (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {a b}
    (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs)
    (hs : a ∈ HXAP.VI Q A) (ht : b ∈ HXAP.VI Q B) (hne : a ≠ b) : Compat Q.chi a b := by
  apply (F49.C1Api.compat_iff_fzDC Q.cs Q.chi (colouring26 Q) rfl a ha b hb).2
  refine ⟨?_, hne⟩
  have e1 : F26.epsForm Q.chi.colour a (F26.tauC (colouring26 Q) true b) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ A
    · simp [tau_off Q (orthNodes_symm Q h) ht hi]
    · simp [(mem_VI Q A a).1 hs i hi]
  have e2 : F26.epsForm Q.chi.colour (F26.tauC (colouring26 Q) true a) b = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ B
    · simp [tau_off Q h hs hi]
    · simp [(mem_VI Q B b).1 ht i hi]
  simp only [F26.fzDC, e1, e2, max_self]

private theorem supported_union (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {T U}
    (hT : T ∈ supportedFaces Q A) (hU : U ∈ supportedFaces Q B) :
    T ∪ U ∈ supportedFaces Q (A ∪ B) := by
  classical
  have hv {Z V} (hZ : Z ∈ supportedFaces Q V) {a} (ha : a ∈ Z) : a ∈ HXAP.VI Q V :=
    rootCone_vi Q hZ (Submodule.subset_span ha)
  refine ⟨?_, ?_⟩
  · simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro a ha
      rcases Finset.mem_union.mp ha with ht | hu
      · exact face_apos Q hT.1 ht
      · exact face_apos Q hU.1 hu
    · intro a ha b hb hn
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact face_compat Q hT.1 ha hb hn
      · exact compat_orth Q h (face_apos Q hT.1 ha) (face_apos Q hU.1 hb) (hv hT ha) (hv hU hb) hn
      · exact compat_orth Q (orthNodes_symm Q h) (face_apos Q hU.1 ha) (face_apos Q hT.1 hb) (hv hU ha) (hv hT hb) hn
      · exact face_compat Q hU.1 ha hb hn
  · intro a ha
    rcases Finset.mem_union.mp ha with ht | hu
    · exact (hT.2 _ ht).trans Finset.subset_union_left
    · exact (hU.2 _ hu).trans Finset.subset_union_right

private theorem fan_sup (Q : CoxFactor) {A B} (h : OrthNodes Q A B) {K H}
    (hK : K ∈ (parabolicFan Q A).cones) (hH : H ∈ (parabolicFan Q B).cones) :
    K ⊔ H ∈ (parabolicFan Q (A ∪ B)).cones := by
  obtain ⟨_, ⟨T, hT, rfl⟩, rfl⟩ := hK
  obtain ⟨_, ⟨U, hU, rfl⟩, rfl⟩ := hH
  exact ⟨_, ⟨T ∪ U, supported_union Q h hT hU, rfl⟩, cone_orth_union Q h hT hU⟩

/-- The cones of an orthogonal parabolic union are exactly the sums of cones
of its two factors, all embedded in the original space. -/
theorem fan_orth_product (Q : CoxFactor) {A B} (h : OrthNodes Q A B) (K : Submodule ℝ≥0 (Q.B →₀ ℝ)) :
    K ∈ (parabolicFan Q (A ∪ B)).cones ↔
      ∃ P ∈ (parabolicFan Q A).cones, ∃ R ∈ (parabolicFan Q B).cones, P ⊔ R = K := by
  classical
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    let U := T.filter (fun a => a.support ⊆ A)
    let V := T.filter (fun a => a.support ⊆ B)
    have hU : U ∈ supportedFaces Q A := filtered_face Q A hT.1
    have hV : V ∈ supportedFaces Q B := filtered_face Q B hT.1
    have hUV : U ∪ V = T := by
      ext a
      simp only [U, V, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha
        have hm := face_apos Q hT.1 ha
        have hv : a ∈ HXAP.VI Q (A ∪ B) := rootCone_vi Q hT (Submodule.subset_span ha)
        have hf {D : Finset Q.B} (hx : a ∈ HXAP.VI Q D) : a.support ⊆ D := by
          intro i hi
          by_contra hn
          exact Finsupp.mem_support_iff.mp hi ((mem_VI Q D a).1 hx i hn)
        rcases (F16.mem_aPos Q.cs a).1 hm with hr | ⟨i, he⟩
        · rcases root_in_orth_union Q h hr hv with hx | hx
          · exact Or.inl ⟨ha, hf hx⟩
          · exact Or.inr ⟨ha, hf hx⟩
        · subst a
          have hi := hT.2 _ ha (show i ∈ (-simpleRoot i : Q.B →₀ ℝ).support by simp [simpleRoot])
          rcases Finset.mem_union.mp hi with hi | hi
          · exact Or.inl ⟨ha, hf (Submodule.neg_mem _ (simple_in_VI Q hi))⟩
          · exact Or.inr ⟨ha, hf (Submodule.neg_mem _ (simple_in_VI Q hi))⟩
    refine ⟨_, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, _, ⟨_, ⟨V, hV, rfl⟩, rfl⟩, ?_⟩
    rw [← cone_orth_union Q h hU hV, hUV]
  · rintro ⟨P, hp, R, hr, rfl⟩
    exact fan_sup Q h hp hr

/-- Glue chamber patches across an orthogonal cut. For a diagram action which
exchanges summands one first glues with the identity diagram action. -/
theorem chamberPatch_orth_product (Q : CoxFactor) {A B} (h : OrthNodes Q A B)
    {δ : Equiv.Perm Q.B} {a b : Q.B →₀ ℝ} {n k : ℕ}
    (ha : a ∈ HXAP.VI Q A) (hb : b ∈ HXAP.VI Q B)
    (P : HXAPC.ChamberPatch Q A (parabolicFan Q A) δ a n)
    (R : HXAPC.ChamberPatch Q B (parabolicFan Q B) δ b k) :
    Nonempty (HXAPC.ChamberPatch Q (A ∪ B) (parabolicFan Q (A ∪ B)) δ (a+b) (n+k)) := by
  classical
  let e : Fin n ⊕ Fin k ≃ Fin (n+k) := finSumFinEquiv
  let r : Fin n ⊕ Fin k → Q.B →₀ ℝ := Sum.elim P.ray R.ray
  let rays := r ∘ e.symm
  let coeff (f : Fin n → ℝ) (g : Fin k → ℝ) := (Sum.elim f g) ∘ e.symm
  have heval (f : Fin (n+k) → ℝ) :
      ∑ i, f i • rays i = (∑ i, f (e (.inl i)) • P.ray i) + ∑ j, f (e (.inr j)) • R.ray j := by
    rw [← e.sum_comp (fun i => f i • rays i), Fintype.sum_sum_type]
    simp [rays, r]
  have heval' (f : Fin n → ℝ) (g : Fin k → ℝ) :
      ∑ i, coeff f g i • rays i = (∑ i, f i • P.ray i) + ∑ j, g j • R.ray j := by
    rw [heval]
    simp [coeff]
  have hp (i) := patch_ray_vi Q P i
  have hr (j) := patch_ray_vi Q R j
  have himg {X : Type} (f : (Q.B →₀ ℝ) → X) (S : Set (Fin (n+k))) :
      (fun i => f (rays i)) '' S =
        (fun i => f (P.ray i)) '' ((fun i => e (.inl i)) ⁻¹' S) ∪
        (fun j => f (R.ray j)) '' ((fun j => e (.inr j)) ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with u | v
      · exact Or.inl ⟨u, hi, by simp [rays, r]⟩
      · exact Or.inr ⟨v, hi, by simp [rays, r]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨e (.inl i), hi, by simp [rays, r]⟩
      · exact ⟨e (.inr j), hj, by simp [rays, r]⟩
  refine ⟨{ ray := rays, independent := ?_, unitLength := ?_, interior := ?_,
             chamber := ?_, faces := ?_, images := ?_, flats := ?_ }⟩
  · have hd := (vi_disjoint Q (orthNodes_disjoint Q h)).mono
        (show Submodule.span ℝ (Set.range P.ray) ≤ HXAP.VI Q A from
          Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hp i))
        (show Submodule.span ℝ (Set.range R.ray) ≤ HXAP.VI Q B from
          Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hr j))
    have hl : LinearIndependent ℝ r := linearIndependent_sum.mpr ⟨P.independent, R.independent, hd⟩
    exact hl.comp e.symm e.symm.injective
  · intro i
    obtain ⟨z, rfl⟩ := e.surjective i
    rcases z with i | j
    · simpa [rays, r] using P.unitLength i
    · simpa [rays, r] using R.unitLength j
  · obtain ⟨f, hf, hfa⟩ := P.interior
    obtain ⟨g, hg, hgb⟩ := R.interior
    refine ⟨coeff f g, ?_, (congrArg₂ (· + ·) hfa hgb).trans (heval' f g).symm⟩
    intro i
    rcases eqn : e.symm i with u | v
    · simpa [coeff, eqn] using hf u
    · simpa [coeff, eqn] using hg v
  · intro y
    constructor
    · intro hy
      have he := split_filter Q (orthNodes_disjoint Q h) hy.1
      have hc := (chamber_orth_product Q h ha (vi_filter Q A y) hb (vi_filter Q B y)).1
        (he.symm ▸ hy)
      obtain ⟨f, hf, hfy⟩ := (P.chamber _).1 hc.1
      obtain ⟨g, hg, hgy⟩ := (R.chamber _).1 hc.2
      refine ⟨coeff f g, ?_, he.symm.trans ((congrArg₂ (· + ·) hfy hgy).trans (heval' f g).symm)⟩
      intro i
      rcases eqn : e.symm i with u | v
      · simpa [coeff, eqn] using hf u
      · simpa [coeff, eqn] using hg v
    · rintro ⟨f, hf, rfl⟩
      rw [heval]
      have hP := patch_cone_mem Q P (fun i => f (e (.inl i))) (fun i => hf _)
      have hR := patch_cone_mem Q R (fun j => f (e (.inr j))) (fun j => hf _)
      exact (chamber_orth_product Q h ha hP.1 hb hR.1).2 ⟨hP,hR⟩
  · intro S
    have he := himg id S
    simp only [id_eq] at he
    rw [he, Submodule.span_union]
    exact fan_sup Q h (P.faces _) (R.faces _)
  · intro S
    rw [himg (dlin Q δ) S, Submodule.span_union]
    exact fan_sup Q h (P.images _) (R.images _)
  · intro S
    have he := himg id S
    simp only [id_eq] at he
    rw [he, Submodule.span_union]
    exact flat_orth_product Q h (P.flats _) (R.flats _)

private def gramSum {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * K i j * y j

private def squareSum {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem gram_scale {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (x : ι → ℝ) (s : ℝ) :
    gramSum K (s • x) (s • x) = s ^ 2 * gramSum K x x := by
  simp only [gramSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem square_scale {ι : Type} [Fintype ι] (x : ι → ℝ) (s : ℝ) :
    squareSum (s • x) = s ^ 2 * squareSum x := by
  simp only [squareSum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]

private theorem gram_add_right {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (x y z : ι → ℝ) :
    gramSum K x (y+z) = gramSum K x y + gramSum K x z := by
  simp [gramSum, mul_add, Finset.sum_add_distrib]

private theorem gram_symm {ι : Type} [Fintype ι] (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i) (x y : ι → ℝ) :
    gramSum K x y = gramSum K y x := by
  unfold gramSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  ring

private theorem gram_single {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    gramSum K (Pi.single i t) x = t * ∑ j, K i j * x j := by
  unfold gramSum
  rw [Finset.sum_eq_single i]
  · simp [Finset.mul_sum, mul_assoc]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The argument includes an isolated one-node matrix. -/
private theorem nonnegative_eigenvector {ι : Type} [Fintype ι] [Nonempty ι] (K : ι → ι → ℝ)
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) :
    ∃ (u : ι → ℝ) (lmax : ℝ), squareSum u = 1 ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i, ∑ j, K i j * u j = lmax * u i := by
  classical
  let S : Set (ι → ℝ) := {x | squareSum x = 1}
  have cs : Continuous (squareSum (ι := ι)) := by unfold squareSum; fun_prop
  have cq : Continuous (fun x : ι → ℝ => gramSum K x x) := by unfold gramSum; fun_prop
  have hc : IsCompact S := by
    apply (isCompact_Icc (a := fun _ : ι => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq cs continuous_const)
    intro x hx
    change squareSum x = 1 at hx
    have bound (i) : x i ^ 2 ≤ 1 := hx ▸ Finset.single_le_sum
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    exact ⟨fun i => by dsimp; nlinarith [bound i, sq_nonneg (x i + 1)],
      fun i => by dsimp; nlinarith [bound i, sq_nonneg (x i - 1)]⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ne : S.Nonempty := ⟨Pi.single i₀ 1, by simp [S, squareSum, Pi.single_apply, ite_pow]⟩
  obtain ⟨z, hz, hzmax⟩ := hc.exists_isMaxOn ne cq.continuousOn
  let u (i) := |z i|
  have hu : squareSum u = 1 := by simpa [u, squareSum] using (show squareSum z = 1 from hz)
  have huq : gramSum K z z ≤ gramSum K u u := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    simpa only [u, abs_mul, abs_of_nonneg (hn i j)] using le_abs_self (z i * K i j * z j)
  let l := gramSum K u u
  have upper (x : ι → ℝ) : gramSum K x x ≤ l * squareSum x := by
    have hn0 : 0 ≤ squareSum x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    rcases hn0.eq_or_lt with hzero | hpos
    · have hx : x = 0 := by
        funext i
        have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1
          (show ∑ j, x j ^ 2 = 0 from hzero.symm) i (Finset.mem_univ _)
        simpa using e
      simp [hx, gramSum, squareSum]
    · let s := Real.sqrt (squareSum x)
      have hsp : 0 < s := Real.sqrt_pos.mpr hpos
      have hs2 : s ^ 2 = squareSum x := Real.sq_sqrt hn0
      have hunit : s⁻¹ • x ∈ S := by
        change squareSum _ = 1
        rw [square_scale, ← hs2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hsp.ne')]
      have hh := (hzmax hunit).trans huq
      change gramSum K (s⁻¹ • x) (s⁻¹ • x) ≤ l at hh
      rw [gram_scale, inv_pow] at hh
      calc
        _ = s ^ 2 * ((s ^ 2)⁻¹ * gramSum K x x) := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hsp.ne'), one_mul]
        _ ≤ s ^ 2 * l := mul_le_mul_of_nonneg_left hh (sq_nonneg s)
        _ = _ := by rw [hs2, mul_comm]
  refine ⟨u, l, hu, fun i => abs_nonneg _, fun i => ?_⟩
  let b := ∑ j, K i j * u j
  have quad (t : ℝ) : 2*t*(b - l*u i) ≤ (l-K i i)*t^2 := by
    let v : ι → ℝ := Pi.single i t
    have hv : gramSum K v v = t * K i i * t := by
      rw [gram_single]
      simp [v, Pi.single_apply, mul_ite]
      ring
    have hq : gramSum K (u+v) (u+v) = l + 2*t*b + t*K i i*t := by
      rw [gram_add_right, gram_symm K hs (u+v) u, gram_symm K hs (u+v) v,
        gram_add_right, gram_add_right, gram_symm K hs u v, hv, gram_single]
      dsimp only [l, b]
      ring
    have hd : squareSum (u+v) = 1 + 2*t*u i + t^2 := by
      change ∑ j, (u j + v j)^2 = _
      simp only [add_sq, Finset.sum_add_distrib, ← show ∑ j, u j ^ 2 = 1 from hu]
      simp [v, Pi.single_apply, ite_pow, mul_comm]
      ring
    have hh := upper (u+v)
    rw [hq, hd] at hh
    linarith
  let d := b-l*u i
  let k := |l-K i i|+1
  have hk : 0 < k := by dsimp [k]; positivity
  have h := quad (d/k)
  change 2*(d/k)*d ≤ (l-K i i)*(d/k)^2 at h
  field_simp [hk.ne'] at h
  have hk' : l-K i i < 2*k := by dsimp [k]; linarith [le_abs_self (l-K i i), abs_nonneg (l-K i i)]
  have hd : d = 0 := by
    by_contra hne
    have hp := mul_pos (sub_pos.mpr hk') (sq_pos_of_ne_zero hne)
    nlinarith
  exact sub_eq_zero.mp hd

private theorem diag_coord (Q : CoxFactor) (δ : Equiv.Perm Q.B) (x : Q.B →₀ ℝ) (i) :
    dlin Q δ x (δ i) = x i := by
  change Finsupp.mapDomain (⇑δ) x (δ i) = _
  rw [Finsupp.mapDomain_equiv_apply, δ.symm_apply_apply]

private theorem diag_simple (Q : CoxFactor) (δ : Equiv.Perm Q.B) (i : Q.B) :
    dlin Q δ (simpleRoot i) = simpleRoot (δ i) := by simp [dlin, simpleRoot]

private theorem diag_pair (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) (i) (x : Q.B →₀ ℝ) :
    bf Q (simpleRoot (δ i)) (dlin Q δ x) = bf Q (simpleRoot i) x := by
  have base (j) : bf Q (simpleRoot (δ i)) (simpleRoot (δ j)) = bf Q (simpleRoot i) (simpleRoot j) := by
    simp only [bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, hd.1]
  rw [root_expansion Q x]
  simp only [map_sum, map_smul, diag_simple, bf, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (x j * ·) (base j)

private theorem diag_inj (Q : CoxFactor) (δ : Equiv.Perm Q.B) : Function.Injective (dlin Q δ) := by
  intro x y eq
  ext i
  simpa only [diag_coord] using DFunLike.congr_fun eq (δ i)

private theorem diag_colour (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) (c : Bool) (x : Q.B →₀ ℝ) :
    dlin Q δ (colMap Q c x) = colMap Q c (dlin Q δ x) := by
  ext i
  obtain ⟨i, rfl⟩ := δ.surjective i
  simp only [diag_coord, colMap, prod_coord, hd.2, diag_pair Q hd]

private theorem diag_root (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) {x}
    (hx : x ∈ roots Q.cs) : dlin Q δ x ∈ roots Q.cs := by
  have act (g : Q.G) {y} (hy : y ∈ roots Q.cs) : grp Q g y ∈ roots Q.cs := by
    obtain ⟨w, i, rfl⟩ := hy
    exact ⟨g*w, i, F16.Glue.geometricRepresentation_mul_apply ..⟩
  have comm (i) (y : Q.B →₀ ℝ) :
      dlin Q δ (grp Q (Q.cs.simple i) y) = grp Q (Q.cs.simple (δ i)) (dlin Q δ y) := by
    simp only [grp, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, diag_simple]
    rw [show ((CoxeterMatrix.geometricForm Q.M) (simpleRoot (δ i))) (dlin Q δ y) =
       bf Q (simpleRoot i) y from diag_pair Q hd i y]
    rfl
  have H (g : Q.G) (hg : g ∈ Subgroup.closure (Set.range Q.cs.simple)) :
      ∀ y, dlin Q δ (grp Q g y) ∈ roots Q.cs ↔ dlin Q δ y ∈ roots Q.cs := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      intro y
      rw [comm]
      refine ⟨fun h => ?_, act _⟩
      have h' := act (Q.cs.simple (δ i)) h
      have he : grp Q (Q.cs.simple (δ i)) (grp Q (Q.cs.simple (δ i)) (dlin Q δ y)) = dlin Q δ y := by
        unfold grp
        rw [← F16.Glue.geometricRepresentation_mul_apply, Q.cs.simple_mul_simple_self]
        simp
      exact he ▸ h'
    | one => simp [grp]
    | mul g k _ _ hg hk =>
      intro y
      rw [show grp Q (g*k) y = grp Q g (grp Q k y) from F16.Glue.geometricRepresentation_mul_apply ..,
        hg, hk]
    | inv g _ hg => intro y; simpa only [grp_inv_apply] using (hg (grp Q g⁻¹ y)).symm
  obtain ⟨g, i, rfl⟩ := hx
  apply (H g (by rw [CoxeterSystem.subgroup_closure_range_simple]; trivial) _).2
  rw [diag_simple]
  exact (simple_pos Q _).1

private theorem diag_apos (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) {a}
    (ha : a ∈ aPos Q.cs) : dlin Q δ a ∈ aPos Q.cs := by
  apply (F16.mem_aPos Q.cs _).2
  rcases (F16.mem_aPos Q.cs _).1 ha with hr | ⟨i, rfl⟩
  · refine Or.inl ⟨diag_root Q hd hr.1, fun j => ?_⟩
    obtain ⟨j, rfl⟩ := δ.surjective j
    rw [diag_coord]
    exact hr.2 j
  · exact Or.inr ⟨δ i, by rw [map_neg, diag_simple]⟩

private theorem diag_rot (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) :
    Function.Semiconj (dlin Q δ) (Rphi Q.chi) (Rphi Q.chi) := by
  intro x
  have hp : (∃ i, Q.chi.colour i = false ∧ dlin Q δ x = simpleRoot i) ↔
      ∃ i, Q.chi.colour i = false ∧ x = simpleRoot i := by
    constructor
    · rintro ⟨j, hj, he⟩
      obtain ⟨i, rfl⟩ := δ.surjective j
      exact ⟨i, (hd.2 i).symm.trans hj, diag_inj Q δ (he.trans (diag_simple Q δ i).symm)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨δ i, (hd.2 i).trans hi, diag_simple Q δ i⟩
  have hn : (∃ i, Q.chi.colour i = true ∧ dlin Q δ x = -simpleRoot i) ↔
      ∃ i, Q.chi.colour i = true ∧ x = -simpleRoot i := by
    constructor
    · rintro ⟨j, hj, he⟩
      obtain ⟨i, rfl⟩ := δ.surjective j
      exact ⟨i, (hd.2 i).symm.trans hj, diag_inj Q δ (by rw [he, map_neg, diag_simple])⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨δ i, (hd.2 i).trans hi, by rw [map_neg, diag_simple]⟩
  simp only [Rphi, hp, hn]
  split
  · rw [map_neg]
  · split
    · rw [map_neg]
    · simp only [F16.Glue.geometricRepresentation_mul_apply]
      change dlin Q δ (colMap Q true (colMap Q false x)) = colMap Q true (colMap Q false (dlin Q δ x))
      rw [diag_colour Q hd, diag_colour Q hd]

private theorem diag_compat (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) {a b}
    (h : Compat Q.chi a b) : Compat Q.chi (dlin Q δ a) (dlin Q δ b) := by
  obtain ⟨k, i, hi, hz⟩ := h
  have he := (diag_rot Q hd).iterate_right k
  refine ⟨k, δ i, ?_, ?_⟩
  · rw [← he a, hi, map_neg, diag_simple]
  · rw [← he b, diag_coord, hz]

private theorem diag_vi (Q : CoxFactor) {δ : Equiv.Perm Q.B} {I : Finset Q.B}
    (hi : ∀ i, i ∈ I ↔ δ i ∈ I) {x} (hx : x ∈ HXAP.VI Q I) : dlin Q δ x ∈ HXAP.VI Q I := by
  apply (mem_VI Q I _).2
  intro j hj
  obtain ⟨j, rfl⟩ := δ.surjective j
  exact (diag_coord Q δ x j).trans ((mem_VI Q I x).1 hx j (fun h => hj ((hi j).1 h)))

private theorem diag_coords (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) {I : Finset Q.B}
    (hi : ∀ i, i ∈ I ↔ δ i ∈ I) (x) : rootCoords Q I (dlin Q δ x) = dlin Q δ (rootCoords Q I x) := by
  ext j
  obtain ⟨j, rfl⟩ := δ.surjective j
  simp only [diag_coord, rootCoords_apply, ← hi, hd.2, bf_comm Q _ (simpleRoot (δ j)), diag_pair Q hd,
    bf_comm Q x (simpleRoot j)]

theorem fan_diagram (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ)
    (h2 : ∀ i, δ (δ i) = i) {I : Finset Q.B} (hi : ∀ i, i ∈ I ↔ δ i ∈ I)
    {K} (hK : K ∈ (parabolicFan Q I).cones) :
    K.map ((dlin Q δ).restrictScalars ℝ≥0) ∈ (parabolicFan Q I).cones := by
  classical
  obtain ⟨_, ⟨T, hT, rfl⟩, rfl⟩ := hK
  let D := dlin Q δ
  have invol (x) : D (D x) = x := by
    ext i
    calc
      D (D x) i = D (D x) (δ (δ i)) := by rw [h2]
      _ = x i := (diag_coord Q δ _ _).trans (diag_coord Q δ x i)
  have hT' : T.image D ∈ supportedFaces Q I := by
    refine ⟨?_, ?_⟩
    · simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · rintro _ ha
        obtain ⟨a, hat, rfl⟩ := Finset.mem_image.mp ha
        exact diag_apos Q hd (face_apos Q hT.1 hat)
      · rintro _ ha _ hb hn
        obtain ⟨a, hat, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hbt, rfl⟩ := Finset.mem_image.mp hb
        exact diag_compat Q hd (face_compat Q hT.1 hat hbt (fun e => hn (congrArg D e)))
    · rintro _ ha
      obtain ⟨a, hat, rfl⟩ := Finset.mem_image.mp ha
      have hv := diag_vi Q hi (rootCone_vi Q hT (Submodule.subset_span hat))
      intro j hj
      by_contra hn
      exact Finsupp.mem_support_iff.mp hj ((mem_VI Q I _).1 hv j hn)
  have hc : (rootCone Q T).map (D.restrictScalars ℝ≥0) = rootCone Q (T.image D) := by
    simp only [rootCone, Submodule.map_span, Finset.coe_image, LinearMap.coe_restrictScalars]
  refine ⟨_, ⟨_, hT', rfl⟩, ?_⟩
  ext x
  change (x ∈ HXAP.VI Q I ∧ rootCoords Q I x ∈ rootCone Q (T.image D)) ↔ _
  rw [← hc]
  constructor
  · rintro ⟨hx, r, hr, he⟩
    change D r = rootCoords Q I x at he
    refine ⟨D x, ⟨diag_vi Q hi hx, ?_⟩, invol x⟩
    change rootCoords Q I (D x) ∈ rootCone Q T
    rw [diag_coords Q hd hi, ← he, invol]
    exact hr
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    exact ⟨diag_vi Q hi hy, _, hr, (diag_coords Q hd hi y).symm⟩

private theorem patch_diagram (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ)
    (h2 : ∀ i, δ (δ i) = i) {I : Finset Q.B} (hi : ∀ i, i ∈ I ↔ δ i ∈ I)
    {m n} (P : HXAPC.ChamberPatch Q I (parabolicFan Q I) 1 m n) :
    Nonempty (HXAPC.ChamberPatch Q I (parabolicFan Q I) δ m n) := by
  refine ⟨{ P with images := fun S => ?_ }⟩
  have h := fan_diagram Q hd h2 hi (P.faces S)
  simpa only [Submodule.map_span, LinearMap.coe_restrictScalars, Set.image_image, Function.comp_def] using h

/-- Off-diagonal entries of the negated Gram matrix in the simple-root basis. -/
noncomputable def coupling (Q : CoxFactor) (i j : Q.B) : ℝ :=
  if i = j then 0 else -bf Q (simpleRoot i) (simpleRoot j)

private theorem coupling_symm (Q : CoxFactor) (i j : Q.B) : coupling Q i j = coupling Q j i := by
  by_cases e : i = j
  · subst j; rfl
  · simp [coupling, e, Ne.symm e, bf_comm Q (simpleRoot i) (simpleRoot j)]

private theorem coupling_nonneg (Q : CoxFactor) (i j : Q.B) : 0 ≤ coupling Q i j := by
  unfold coupling
  split
  · exact le_rfl
  next h =>
    simp only [bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_neg]
    by_cases hz : Q.M.M i j = 0
    · simp [hz]
    have hne := Q.M.off_diagonal i j h
    have ht : (2 : ℝ) ≤ Q.M.M i j := by exact_mod_cast (show 2 ≤ Q.M.M i j by omega)
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨le_trans (show -(Real.pi / 2) ≤ 0 by linarith [Real.pi_pos]) (by positivity),
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ht⟩

private theorem coupling_diag (Q : CoxFactor) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ) (i j) :
    coupling Q (δ i) (δ j) = coupling Q i j := by
  simp [coupling, bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, hd.1]

private theorem coupling_orth (Q : CoxFactor) {A B} (h : OrthNodes Q A B)
    {i j} (hi : i ∈ A) (hj : j ∈ B) : coupling Q i j = 0 := by
  simp [coupling, h i hi j hj]

private theorem strict_cut_left {α : Type} [DecidableEq α] {A B : Finset α} (hd : Disjoint A B) (hn : B.Nonempty) :
    A ⊂ A ∪ B := by
  obtain ⟨i, hi⟩ := hn
  exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).2
    ⟨i, Finset.mem_union_right _ hi, Finset.disjoint_right.mp hd hi⟩

/-- The positive weights solve the Perron equations on every component; the
eigenvalue is constant on each edge, and the weights respect the diagram action. -/
def ComponentWeights (Q : CoxFactor) (I : Finset Q.B) (δ : Equiv.Perm Q.B) (w l : Q.B → ℝ) : Prop :=
  (∀ i ∈ I, 0 < w i ∧ w (δ i) = w i) ∧
  (∀ i ∈ I, ∑ j ∈ I, coupling Q i j * w j = l i * w i) ∧
  ∀ i ∈ I, ∀ j ∈ I, coupling Q i j ≠ 0 → l i = l j

theorem exists_component_weights (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hd : IsColDiag Q δ)
    (h2 : ∀ i, δ (δ i) = i) (I : Finset Q.B) (hi : ∀ i, i ∈ I ↔ δ i ∈ I) :
    ∃ w l, ComponentWeights Q I δ w l := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0, 0, by simp [ComponentWeights]⟩
    have : Nonempty (↥I) := by obtain ⟨i, hi⟩ := hn; exact ⟨⟨i, hi⟩⟩
    obtain ⟨u, lmax, hunit, hu, heig⟩ := nonnegative_eigenvector
      (fun i j : ↥I => coupling Q i j) (fun i j => coupling_nonneg Q i j) (fun i j => coupling_symm Q i j)
    let d : ↥I ≃ ↥I :=
      { toFun := fun i => ⟨δ i, (hi _).1 i.property⟩
        invFun := fun i => ⟨δ i, (hi _).1 i.property⟩
        left_inv := fun i => Subtype.ext (h2 _)
        right_inv := fun i => Subtype.ext (h2 _) }
    let v (i : Q.B) := if e : i ∈ I then u ⟨i,e⟩ + u (d ⟨i,e⟩) else 0
    have val (i : ↥I) : v i = u i + u (d i) := by simp [v, i.property]
    have vpos (i : Q.B) : 0 ≤ v i := by
      by_cases e : i ∈ I
      · exact (val ⟨i,e⟩).symm ▸ add_nonneg (hu _) (hu _)
      · simp [v, e]
    have vinv (i : Q.B) (e : i ∈ I) : v (δ i) = v i := by
      have eq : d (d ⟨i,e⟩) = ⟨i,e⟩ := Subtype.ext (h2 _)
      change v (d ⟨i,e⟩).val = v (⟨i,e⟩ : ↥I).val
      rw [val, val, eq, add_comm]
    have veig (i : ↥I) : ∑ j ∈ I, coupling Q i j * v j = lmax * v i := by
      rw [← Finset.sum_coe_sort]
      simp only [val, mul_add, Finset.sum_add_distrib, heig]
      congr 1
      calc
        _ = ∑ j : ↥I, coupling Q (d i) (d j) * u (d j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show coupling Q (d i) (d j) = coupling Q i j from coupling_diag Q hd i j]
        _ = _ := (d.sum_comp (fun j : ↥I => coupling Q (d i) j * u j)).trans (heig (d i))
    let A := I.filter (fun i => 0 < v i)
    let B := I.filter (fun i => v i = 0)
    have union : A ∪ B = I := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        (vpos i).eq_or_lt.elim (fun e => Or.inr ⟨h,e.symm⟩) (fun hp => Or.inl ⟨h,hp⟩)⟩
    have orth : OrthNodes Q B A := by
      intro i hBi j hAj
      obtain ⟨hiI, hz⟩ := Finset.mem_filter.mp hBi
      obtain ⟨hjI, hp⟩ := Finset.mem_filter.mp hAj
      have hsum := veig ⟨i, hiI⟩
      change ∑ j ∈ I, coupling Q i j * v j = lmax * v i at hsum
      rw [hz, mul_zero] at hsum
      have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (coupling_nonneg Q i j) (vpos j))).1 hsum j hjI
      have hij : i ≠ j := fun e => hp.ne' (e ▸ hz)
      simpa [coupling, hij] using (mul_eq_zero.mp e).resolve_right hp.ne'
    have hA : A.Nonempty := by
      by_contra hnone
      have hz (i : ↥I) : u i = 0 := by
        have hv : ¬0 < v i := fun hp => hnone ⟨i, Finset.mem_filter.mpr ⟨i.property,hp⟩⟩
        rw [val] at hv
        linarith [hu i, hu (d i)]
      simp [squareSum, hz] at hunit
    have hB : B ⊂ I := by
      rw [← union]
      simpa only [Finset.union_comm B A] using strict_cut_left (orthNodes_disjoint Q orth) hA
    have stable (i) : i ∈ B ↔ δ i ∈ B := by
      simp only [B, Finset.mem_filter]
      exact ⟨fun h => ⟨(hi i).1 h.1, (vinv i h.1).trans h.2⟩,
        fun h => ⟨(hi i).2 h.1, (vinv i ((hi i).2 h.1)).symm.trans h.2⟩⟩
    obtain ⟨w, l, hw, hel, hc⟩ := ih B hB stable
    let W (i) := if i ∈ B then w i else v i
    let L (i) := if i ∈ B then l i else lmax
    have dis := orthNodes_disjoint Q orth
    refine ⟨W, L, ?_, ?_, ?_⟩
    · intro i hiI
      by_cases e : i ∈ B
      · simpa [W, e, (stable i).1 e] using hw i e
      · have ha : i ∈ A := (Finset.mem_union.mp (union.symm ▸ hiI)).resolve_right e
        exact ⟨by simpa [W, e] using (Finset.mem_filter.mp ha).2,
          by simpa [W, e, mt (stable i).2 e] using vinv i hiI⟩
    · intro i hiI
      by_cases e : i ∈ B
      · rw [← union, Finset.sum_union dis.symm]
        have ha : ∑ j ∈ A, coupling Q i j * W j = 0 := Finset.sum_eq_zero
          (fun j hj => by rw [coupling_orth Q orth e hj, zero_mul])
        rw [ha, zero_add]
        rw [Finset.sum_congr rfl (fun j (hj : j ∈ B) =>
          show coupling Q i j * W j = coupling Q i j * w j by simp [W,hj])]
        simpa [W, L, e] using hel i e
      · have ha : i ∈ A := (Finset.mem_union.mp (union.symm ▸ hiI)).resolve_right e
        calc
          _ = ∑ j ∈ I, coupling Q i j * v j := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ B
            · rw [coupling_orth Q (orthNodes_symm Q orth) ha hj, zero_mul, zero_mul]
            · simp [W,hj]
          _ = _ := by simpa only [W,L,ite_eq_right e] using veig ⟨i,hiI⟩
    · intro i hiI j hjI hn
      by_cases ei : i ∈ B <;> by_cases ej : j ∈ B
      · simpa [L,ei,ej] using hc i ei j ej hn
      · exact (hn (coupling_orth Q orth ei ((Finset.mem_union.mp (union.symm ▸ hjI)).resolve_right ej))).elim
      · exact (hn (coupling_orth Q (orthNodes_symm Q orth) ((Finset.mem_union.mp (union.symm ▸ hiI)).resolve_right ei) ej)).elim
      · simp [L,ei,ej]

/-- A component has no decomposition into two nonempty orthogonal node sets. -/
def ConnectedNodes (Q : CoxFactor) (I : Finset Q.B) : Prop :=
  I.Nonempty ∧ ¬ ∃ A B : Finset Q.B, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = I ∧ OrthNodes Q A B

private def ClosedPart (Q : CoxFactor) (I D : Finset Q.B) : Prop := D ⊆ I ∧ OrthNodes Q D (I \ D)

open Classical in
noncomputable def componentPoint (Q : CoxFactor) (F : Refl) (D : Finset Q.B) (w : Q.B → ℝ) : Q.B →₀ ℝ :=
  ∑ i ∈ D, (if InJ Q F i then epsJ F * w i else 0) • simpleRoot i

private theorem point_mem (Q : CoxFactor) (F : Refl) (D : Finset Q.B) (w : Q.B → ℝ) :
    componentPoint Q F D w ∈ HXAP.VI Q D :=
  Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (simple_in_VI Q hi))

private theorem full_point (Q : CoxFactor) (F : Refl) (I : Finset Q.B) (w : Q.B → ℝ)
    (hJ : ∀ i, InJ Q F i → i ∈ I) : componentPoint Q F I w = signedJsum Q F w := by
  classical
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [show ¬InJ Q F i from fun h => hi (hJ i h)]

private theorem closedPart_left (Q : CoxFactor) {A B I} (h : OrthNodes Q A B) (hc : ClosedPart Q I (A ∪ B)) :
    ClosedPart Q I A := by
  refine ⟨Finset.subset_union_left.trans hc.1, ?_⟩
  intro i hi j hj
  obtain ⟨hjI, hjA⟩ := Finset.mem_sdiff.mp hj
  by_cases hjB : j ∈ B
  · exact h i hi j hjB
  · exact hc.2 i (Finset.mem_union_left _ hi) j (Finset.mem_sdiff.mpr ⟨hjI, by simp [hjA, hjB]⟩)

/-- To build all incident patches it suffices to build them on each connected
component at the restriction of the same weight function. The diagram may
permute the components. -/
theorem incident_of_components (Q : CoxFactor) (F : Refl) {δ : Equiv.Perm Q.B} (hd : IsColDiag Q δ)
    (h2 : ∀ i, δ (δ i) = i) (I : Finset Q.B) (hi : ∀ i, i ∈ I ↔ δ i ∈ I) (w : Q.B → ℝ)
    (localPatch : ∀ D, ClosedPart Q I D → ConnectedNodes Q D → ∀ y ∈ HXAP.VI Q D,
      HXAPC.InChamberFace Q D y (componentPoint Q F D w) →
      ∃ n, Nonempty (HXAPC.ChamberPatch Q D (parabolicFan Q D) 1 y n))
    (y : Q.B →₀ ℝ) (hy : y ∈ HXAP.VI Q I) (hp : HXAPC.InChamberFace Q I y (componentPoint Q F I w)) :
    ∃ n, Nonempty (HXAPC.ChamberPatch Q I (parabolicFan Q I) δ y n) := by
  classical
  have aux (D : Finset Q.B) : ClosedPart Q I D → ∀ x ∈ HXAP.VI Q D,
      HXAPC.InChamberFace Q D x (componentPoint Q F D w) →
      ∃ n, Nonempty (HXAPC.ChamberPatch Q D (parabolicFan Q D) 1 x n) := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      intro hc x hx hface
      rcases D.eq_empty_or_nonempty with rfl | hD
      · exact monochromatic_patch Q F 1 (by simp) (by simp) hx (by simp)
      by_cases hcon : ConnectedNodes Q D
      · exact localPatch D hc hcon x hx hface
      obtain ⟨A,B,ha,hb,eu,ho⟩ := not_not.mp (fun h => hcon ⟨hD,h⟩)
      subst D
      have dis := orthNodes_disjoint Q ho
      let a := x.filter (· ∈ A)
      let b := x.filter (· ∈ B)
      have ex : a+b = x := split_filter Q dis hx
      have ep : componentPoint Q F A w + componentPoint Q F B w = componentPoint Q F (A ∪ B) w :=
        (Finset.sum_union dis).symm
      have face' := (chamber_orth_product Q ho (vi_filter Q A x) (point_mem Q F A w)
        (vi_filter Q B x) (point_mem Q F B w)).1 (by rwa [ex, ep])
      obtain ⟨n, ⟨P⟩⟩ := ih A (strict_cut_left dis hb) (closedPart_left Q ho hc) a (vi_filter Q A x) face'.1
      have cr : ClosedPart Q I B := closedPart_left Q (orthNodes_symm Q ho) (Finset.union_comm A B ▸ hc)
      obtain ⟨k, ⟨R⟩⟩ := ih B (by simpa only [Finset.union_comm B A] using strict_cut_left dis.symm ha)
        cr b (vi_filter Q B x) face'.2
      exact ⟨n+k, ex ▸ chamberPatch_orth_product Q ho (vi_filter Q A x) (vi_filter Q B x) P R⟩
  obtain ⟨n, ⟨P⟩⟩ := aux I ⟨Finset.Subset.rfl, by simp [OrthNodes]⟩ y hy hp
  exact ⟨n, patch_diagram Q hd h2 hi P⟩

private theorem component_eigen (Q : CoxFactor) {I D δ w l} (hw : ComponentWeights Q I δ w l)
    (hc : ClosedPart Q I D) (hn : ConnectedNodes Q D) :
    ∃ s : ℝ, ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hn.1
  have same (i) (hi : i ∈ D) : l i = l i₀ := by
    by_contra he
    let A := D.filter (fun j => l j = l i₀)
    let B := D.filter (fun j => l j ≠ l i₀)
    apply hn.2
    refine ⟨A,B,⟨i₀,Finset.mem_filter.mpr ⟨hi₀,rfl⟩⟩,⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩, ?_, ?_⟩
    · ext j
      by_cases e : l j = l i₀ <;> simp [A,B,e]
    · intro j hj k hk
      obtain ⟨hjD, hjl⟩ := Finset.mem_filter.mp hj
      obtain ⟨hkD, hkl⟩ := Finset.mem_filter.mp hk
      have hjk : j ≠ k := fun e => hkl (e ▸ hjl)
      by_contra hh
      exact hkl ((hw.2.2 j (hc.1 hjD) k (hc.1 hkD) (by simp [coupling,hjk,hh])).symm.trans hjl)
  refine ⟨l i₀, fun i hi => ?_⟩
  rw [← same i hi, ← hw.2.1 i (hc.1 hi)]
  apply Finset.sum_subset hc.1
  intro j hj hnot
  rw [coupling_orth Q hc.2 hi (Finset.mem_sdiff.mpr ⟨hj,hnot⟩), zero_mul]

private theorem point_coord (Q : CoxFactor) (F : Refl) (D : Finset Q.B) (w : Q.B → ℝ) {i}
    (hi : i ∈ D) (hj : InJ Q F i) : componentPoint Q F D w i = epsJ F * w i := by
  classical
  unfold componentPoint
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [hj, simpleRoot]
  · intro k _ hk
    by_cases he : InJ Q F k <;> simp [simpleRoot, he, Finsupp.single_apply, hk]
  · exact fun h => (h hi).elim

private theorem mono_incident (Q : CoxFactor) (F : Refl) {D w} (hc : ∀ i ∈ D, InJ Q F i)
    (hw : ∀ i ∈ D, 0 < w i) {y} (hy : y ∈ HXAP.VI Q D)
    (hface : HXAPC.InChamberFace Q D y (componentPoint Q F D w)) :
    ∃ n, Nonempty (HXAPC.ChamberPatch Q D (parabolicFan Q D) 1 y n) := by
  apply monochromatic_patch Q F 1 hc (fun _ hi => hi) hy
  intro i hi
  obtain ⟨hp,hn⟩ := hface.2 (simpleRoot i) (simple_pos Q i) (simple_in_VI Q hi)
  rw [mono_pair Q F hc hy hi, mono_pair Q F hc (point_mem Q F D w) hi, point_coord Q F D w hi (hc i hi)] at hp hn
  have := hw i hi
  cases F <;> simp [epsJ] at hp hn ⊢ <;> contrapose! this
  · linarith [hp this]
  · exact hn this

private noncomputable def subsystemCoords (Q : CoxFactor) (D : Finset Q.B) :
    HXAP.VI Q D →ₗ[ℝ] HXAP.VI Q D :=
  ((rootCoords Q D).comp (HXAP.VI Q D).subtype).codRestrict _ (fun x => coords_vi Q D x)

private theorem subsystemCoords_inj (Q : CoxFactor) (D : Finset Q.B) :
    Function.Injective (subsystemCoords Q D) := by
  intro x y h
  have hz : rootCoords Q D (x - y) = 0 := by
    change rootCoords Q D ((x : Q.B →₀ ℝ) - y) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  have hmem : ((x : Q.B →₀ ℝ) - y) ∈ coneInVI Q D ⊥ := ⟨(HXAP.VI Q D).sub_mem x.2 y.2, hz⟩
  rw [coneInVI_bot] at hmem
  exact Subtype.ext (sub_eq_zero.mp hmem)

private theorem exists_dual (Q : CoxFactor) {D : Finset Q.B} {i} (hi : i ∈ D) :
    ∃ z ∈ HXAP.VI Q D, ∀ j ∈ D, 2 * bf Q (simpleRoot j) z = if j = i then 1 else 0 := by
  classical
  let s : ℝ := if Q.chi.colour i then 1 else -1
  have surj : Function.Surjective (subsystemCoords Q D) :=
    @LinearMap.surjective_of_injective ℝ (HXAP.VI Q D) _ _ _ _ (subsystemCoords Q D) (subsystemCoords_inj Q D)
  obtain ⟨z, hz⟩ := surj ⟨s • simpleRoot i, (HXAP.VI Q D).smul_mem s (simple_in_VI Q hi)⟩
  refine ⟨z, z.property, fun j hj => ?_⟩
  have e := DFunLike.congr_fun (congrArg Subtype.val hz) j
  change rootCoords Q D z j = (s • simpleRoot i) j at e
  rw [rootCoords_apply, ite_eq_left hj, bf_comm] at e
  by_cases h : j = i
  · subst j
    cases hcol : Q.chi.colour i <;> simp [hcol,s,simpleRoot] at e ⊢ <;> linarith
  · cases hcol : Q.chi.colour j <;> simp [h,simpleRoot,hcol,Ne.symm h] at e ⊢ <;> linarith

private theorem dual_expansion (Q : CoxFactor) {D : Finset Q.B} {u : ↥D → Q.B →₀ ℝ}
    (hu : ∀ i, u i ∈ HXAP.VI Q D) (hp : ∀ i j : ↥D, 2 * bf Q (simpleRoot (j : Q.B)) (u i) = if j = i then 1 else 0)
    {x} (hx : x ∈ HXAP.VI Q D) :
    x = ∑ i : ↥D, (2 * bf Q (simpleRoot (i : Q.B)) x) • u i := by
  classical
  let z := ∑ i : ↥D, (2 * bf Q (simpleRoot (i : Q.B)) x) • u i
  have hz : z ∈ HXAP.VI Q D := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
  have same (j : ↥D) : bf Q (simpleRoot (j : Q.B)) z = bf Q (simpleRoot (j : Q.B)) x := by
    have he : 2 * bf Q (simpleRoot (j : Q.B)) z = 2 * bf Q (simpleRoot (j : Q.B)) x := by
      calc
        _ = ∑ i : ↥D, (2 * bf Q (simpleRoot (i : Q.B)) x) * (2 * bf Q (simpleRoot (j : Q.B)) (u i)) := by
          simp only [z, bf, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by simp [hp, mul_ite]
    linarith
  have eq : rootCoords Q D z = rootCoords Q D x := by
    ext j
    by_cases hj : j ∈ D
    · simp only [rootCoords_apply, ite_eq_left hj, bf_comm Q z (simpleRoot j), bf_comm Q x (simpleRoot j), same ⟨j,hj⟩]
    · simp [rootCoords_apply,hj]
  exact (congrArg Subtype.val (subsystemCoords_inj Q D (a₁ := ⟨z,hz⟩) (a₂ := ⟨x,hx⟩) (Subtype.ext eq))).symm

private theorem same_colour_pair (Q : CoxFactor) {i j : Q.B} (hc : Q.chi.colour i = Q.chi.colour j) :
    bf Q (simpleRoot i) (simpleRoot j) = if i = j then 1 else 0 := by
  classical
  let D : Finset Q.B := {i,j}
  have hcol (k) (hk : k ∈ D) : Q.chi.colour k = Q.chi.colour i := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact hc.symm
  have he : bf Q (simpleRoot i) (simpleRoot j) = simpleRoot j i := by
    have hi : i ∈ D := by simp [D]
    have hj : j ∈ D := by simp [D]
    cases e : Q.chi.colour i
    · exact mono_pair Q .S (fun k hk => (hcol k hk).trans e) (simple_in_VI Q hj) hi
    · exact mono_pair Q .SR (fun k hk => (hcol k hk).trans e) (simple_in_VI Q hj) hi
  rw [he]
  by_cases e : i = j <;> simp [simpleRoot, e, Ne.symm]

private theorem adj_nonorth (Q : CoxFactor) {i j} (h : (coxeterGraph Q.M).Adj i j) :
    bf Q (simpleRoot i) (simpleRoot j) ≠ 0 := by
  have hne : i ≠ j := h.ne
  have hm : Q.M.M i j ≠ 2 := by
    change i ≠ j ∧ (Q.M.M i j ≠ 2 ∨ Q.M.M j i ≠ 2) at h
    simpa only [Q.M.symmetric j i, or_self] using h.2
  simp only [bf, F16.Glue.geometricForm_simpleRoot_simpleRoot, neg_ne_zero]
  by_cases hz : Q.M.M i j = 0
  · simp [hz]
  have hM := Q.M.off_diagonal i j hne
  have ht : (2 : ℝ) < Q.M.M i j := by exact_mod_cast (show 2 < Q.M.M i j by omega)
  apply ne_of_gt
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨lt_of_lt_of_le (show -(Real.pi/2) < 0 by linarith [Real.pi_pos]) (by positivity),
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) ht⟩

theorem component_contains_J (Q : CoxFactor) (F : Refl) (hcard : 1 < Fintype.card Q.B)
    {I D} (hJ : ∀ i, InJ Q F i → i ∈ I) (hc : ClosedPart Q I D) (hn : D.Nonempty) :
    ∃ i ∈ D, InJ Q F i := by
  classical
  letI : Nontrivial Q.B := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨i, hi⟩ := hn
  by_cases hJi : InJ Q F i
  · exact ⟨i,hi,hJi⟩
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨p⟩ := Q.irr.2.preconnected i j
  have neighbor {j : Q.B} (p : (coxeterGraph Q.M).Walk i j) (hne : j ≠ i) : ∃ k, (coxeterGraph Q.M).Adj i k := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons e _ => exact ⟨_, e⟩
  obtain ⟨k,hk⟩ := neighbor p hji
  have neq := adj_nonorth Q hk
  have hJk : InJ Q F k := by
    by_contra hnot
    have hcol : Q.chi.colour i = Q.chi.colour k := by
      cases F <;> simp [InJ] at hnot hJi <;> exact hJi.trans hnot.symm
    exact neq (by simpa [hk.ne] using same_colour_pair Q hcol)
  refine ⟨k, ?_, hJk⟩
  by_contra hkD
  exact neq (hc.2 i hi k (Finset.mem_sdiff.mpr ⟨hJ k hJk,hkD⟩))

/-- The signed colour sum restricted to D, without the sign. -/
private noncomputable def colourSum (Q : CoxFactor) (D : Finset Q.B) (c : Bool) (w : Q.B → ℝ) : Q.B →₀ ℝ :=
  ∑ i ∈ D, (if Q.chi.colour i = c then w i else 0) • simpleRoot i

private theorem colourSum_pair (Q : CoxFactor) {D w s} (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s*w i)
    (c : Bool) {i : Q.B} (hi : i ∈ D) :
    bf Q (simpleRoot i) (colourSum Q D c w) = if Q.chi.colour i = c then w i else -(s*w i) := by
  classical
  simp only [colourSum, bf, map_sum, map_smul, smul_eq_mul]
  by_cases h : Q.chi.colour i = c
  · rw [ite_eq_left h, Finset.sum_eq_single i]
    · simp [h, show (CoxeterMatrix.geometricForm Q.M) (simpleRoot i) (simpleRoot i) = 1 by
        simpa [bf] using same_colour_pair Q (i := i) rfl]
    · intro j _ hn
      by_cases hj : Q.chi.colour j = c
      · have hh := same_colour_pair Q (h.trans hj.symm)
        simp only [ite_eq_right hn.symm] at hh
        simp [bf] at hh
        simp [hh]
      · simp [hj]
    · exact fun hn => (hn hi).elim
  · rw [ite_eq_right h, ← he i hi, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Q.chi.colour j = c
    · have hij : i ≠ j := fun e => h (e ▸ hj)
      simp [hj, coupling, hij, bf, mul_comm]
    · have hcol : Q.chi.colour i = Q.chi.colour j := by
        cases c <;> simp_all
      by_cases hij : i = j
      · simp [hij,hj,coupling]
      · have hh := same_colour_pair Q hcol
        simp [hij] at hh
        simp [coupling,hij,hj,hh]

/-- Simultaneous reflection in any chosen subset of a colour. -/
private theorem colour_reflection (Q : CoxFactor) (c : Bool) (A : Finset Q.B)
    (hc : ∀ i ∈ A, Q.chi.colour i = c) : ∃ g ∈ F16.parabolic Q.cs (A : Set Q.B), ∀ x,
    grp Q g x = x - ∑ i ∈ A, (2 * bf Q (simpleRoot i) x) • simpleRoot i := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp [grp]⟩
  | @insert i A hi ih =>
    obtain ⟨g,hg,eg⟩ := ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))
    have hsub : (A : Set Q.B) ⊆ (↑(insert i A) : Set Q.B) := by simp
    have hg' := Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) hsub) hg
    have hsi : Q.cs.simple i ∈ F16.parabolic Q.cs (↑(insert i A) : Set Q.B) :=
      Subgroup.subset_closure ⟨i, Finset.mem_insert_self .., rfl⟩
    refine ⟨Q.cs.simple i * g, Subgroup.mul_mem _ hsi hg', fun x => ?_⟩
    have eq : bf Q (simpleRoot i) (grp Q g x) = bf Q (simpleRoot i) x := by
      rw [eg]
      simp only [bf, map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_self]
      apply Finset.sum_eq_zero
      intro j hj
      have e := same_colour_pair Q ((hc i (Finset.mem_insert_self ..)).trans
        (hc j (Finset.mem_insert_of_mem hj)).symm)
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      change _ * bf Q (simpleRoot i) (simpleRoot j) = 0
      simp [e, hij]
    rw [show grp Q (Q.cs.simple i * g) x = grp Q (Q.cs.simple i) (grp Q g x) from
      F16.Glue.geometricRepresentation_mul_apply ..]
    change _ = _
    rw [show grp Q (Q.cs.simple i) (grp Q g x) = grp Q g x -
      (2 * bf Q (simpleRoot i) (grp Q g x)) • simpleRoot i from F16.Glue.geometricRepresentation_simple_apply ..,
      eq, eg, Finset.sum_insert hi]
    abel

private def colourNodes (Q : CoxFactor) (D : Finset Q.B) (c : Bool) := D.filter (fun i => Q.chi.colour i = c)

private theorem sum_colour (Q : CoxFactor) (D : Finset Q.B) (c : Bool) (w : Q.B → ℝ) :
    ∑ i ∈ colourNodes Q D c, w i • simpleRoot i = colourSum Q D c w := by
  classical
  simp only [colourNodes, Finset.sum_filter, colourSum, ite_smul, zero_smul]

/-- On the Perron plane, the action of all reflections of one colour is a single reflection. -/
private theorem block_on_plane (Q : CoxFactor) {D w s}
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i)
    (c d : Bool) {g : Q.G} (hg : ∀ x, grp Q g x = x -
      ∑ i ∈ colourNodes Q D c, (2 * bf Q (simpleRoot i) x) • simpleRoot i) :
    grp Q g (colourSum Q D d w) = colourSum Q D d w -
      (if c = d then 2 else -(2*s)) • colourSum Q D c w := by
  classical
  rw [hg, ← sum_colour Q D c w, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hiC⟩ := Finset.mem_filter.mp hi
  rw [colourSum_pair Q he d hi, hiC, smul_smul]
  by_cases e : c = d <;> simp [e] <;> ring_nf

private def IsColourBlock (Q : CoxFactor) (D : Finset Q.B) (c : Bool) (g : Q.G) : Prop :=
  g ∈ F16.parabolic Q.cs (D : Set Q.B) ∧
    ∀ x, grp Q g x = x - ∑ i ∈ colourNodes Q D c, (2 * bf Q (simpleRoot i) x) • simpleRoot i

private theorem block_exists (Q : CoxFactor) (D : Finset Q.B) (c : Bool) : ∃ g, IsColourBlock Q D c g := by
  obtain ⟨g,hg,e⟩ := colour_reflection Q c (colourNodes Q D c) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have h : ((colourNodes Q D c : Finset Q.B) : Set Q.B) ⊆ D := fun _ hi => (Finset.mem_filter.mp hi).1
  exact ⟨g, Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) h) hg, e⟩

private def colourWords (Q : CoxFactor) (D : Finset Q.B) : Submonoid Q.G :=
  Submonoid.closure {g | ∃ c, IsColourBlock Q D c g}

private noncomputable def PerronPlane (Q : CoxFactor) (D : Finset Q.B) (w : Q.B → ℝ) :=
  Submodule.span ℝ (Set.range (fun c => colourSum Q D c w))

private theorem point_in_plane (Q : CoxFactor) (F : Refl) (D : Finset Q.B) (w : Q.B → ℝ) :
    componentPoint Q F D w ∈ PerronPlane Q D w := by
  classical
  let c := match F with | .S => false | .SR => true
  have e : componentPoint Q F D w = epsJ F • colourSum Q D c w := by
    simp only [componentPoint, colourSum, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : InJ Q F i
    · simp [show Q.chi.colour i = c from h, h]
    · simp [show Q.chi.colour i ≠ c from h, h]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c,rfl⟩)

private theorem word_plane (Q : CoxFactor) {D w s}
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i)
    {g} (hg : g ∈ colourWords Q D) {x} (hx : x ∈ PerronPlane Q D w) :
    grp Q g x ∈ PerronPlane Q D w := by
  induction hg using Submonoid.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨c,hc⟩ := hg
    apply (show PerronPlane Q D w ≤ (PerronPlane Q D w).comap (grp Q g) from ?_) hx
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    change grp Q g (colourSum Q D d w) ∈ PerronPlane Q D w
    rw [block_on_plane Q he c d hc.2]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨d,rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨c,rfl⟩))
  | one => simpa [grp] using hx
  | mul g k _ _ hg hk =>
    rw [show grp Q (g*k) x = grp Q g (grp Q k x) from F16.Glue.geometricRepresentation_mul_apply ..]
    exact hg (hk hx)

private theorem plane_pair (Q : CoxFactor) {D w s}
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i)
    {x} (hx : x ∈ PerronPlane Q D w) {i j} (hi : i ∈ D) (hj : j ∈ D)
    (h : Q.chi.colour i = Q.chi.colour j) :
    w j * bf Q (simpleRoot i) x = w i * bf Q (simpleRoot j) x := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c,rfl⟩ := hz
    rw [colourSum_pair Q he c hi, colourSum_pair Q he c hj, h]
    split <;> ring
  | zero => simp [bf]
  | add x y _ _ hx hy =>
    simp only [bf, map_add, mul_add] at *
    linarith
  | smul a x _ hx =>
    simp only [bf, map_smul, smul_eq_mul] at *
    linear_combination a * hx

private theorem word_dominant (Q : CoxFactor) {D w s}
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i) (hw : ∀ i ∈ D, 0 < w i)
    {p} (hp : p ∈ PerronPlane Q D w) :
    ∃ g ∈ colourWords Q D, ∀ i ∈ D, 0 ≤ bf Q (simpleRoot i) (grp Q g p) := by
  classical
  let v := (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm (fun i => if Q.chi.colour i then (1 : ℝ) else -1)
  let ρ := lam Q v
  have hρ (i : Q.B) : 2 * bf Q (simpleRoot i) ρ = 1 := by
    rw [show ρ = lam Q v from rfl, signed_coord]
    cases hc : Q.chi.colour i <;> simp [v,hc]
  let := Fintype.ofFinite (colourWords Q D)
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image (Finset.univ : Finset (colourWords Q D))
    (fun g => bf Q (grp Q g.val p) ρ) Finset.univ_nonempty
  let x := grp Q g.val p
  have hx := word_plane Q he g.property hp
  refine ⟨g.val,g.property, fun i hi => ?_⟩
  by_contra! hn
  obtain ⟨k,hk⟩ := block_exists Q D (Q.chi.colour i)
  let k' : colourWords Q D := ⟨k,Submonoid.subset_closure ⟨_,hk⟩⟩
  have hm := hg (k'*g) (Finset.mem_univ _)
  change bf Q (grp Q (k*g.val) p) ρ ≤ bf Q x ρ at hm
  rw [show grp Q (k*g.val) p = grp Q k x from F16.Glue.geometricRepresentation_mul_apply ..,hk.2] at hm
  simp only [bf, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, sub_le_self_iff] at hm
  have negsum : ∑ j ∈ colourNodes Q D (Q.chi.colour i), (2 * bf Q (simpleRoot j) x) * bf Q (simpleRoot j) ρ < 0 := by
    apply Finset.sum_neg
    · intro j hj
      obtain ⟨hj,hc⟩ := Finset.mem_filter.mp hj
      have e := plane_pair Q he hx hi hj hc.symm
      have hn' : bf Q (simpleRoot i) x < 0 := hn
      have hjn : bf Q (simpleRoot j) x < 0 := by
        by_contra! hnot
        exact (mul_neg_of_pos_of_neg (hw j hj) hn').not_ge (e.symm ▸ (mul_nonneg (hw i hi).le hnot))
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith [hρ j])
    · exact ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  exact negsum.not_ge hm

private theorem par_vi (Q : CoxFactor) {D : Finset Q.B} {g : Q.G}
    (hg : g ∈ F16.parabolic Q.cs (D : Set Q.B)) {x} (hx : x ∈ HXAP.VI Q D) :
    grp Q g x ∈ HXAP.VI Q D := by
  apply (mem_VI Q D _).2
  intro i hi
  have hsub : (D : Set Q.B) ⊆ {j | j ≠ i} := fun j hj e => hi (e ▸ hj)
  rw [parabolic_coordinate Q i (Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) hsub) hg)]
  exact (mem_VI Q D x).1 hx i hi

private theorem word_par (Q : CoxFactor) {D g} (hg : g ∈ colourWords Q D) :
    g ∈ F16.parabolic Q.cs (D : Set Q.B) := by
  induction hg using Submonoid.closure_induction with
  | mem g h => obtain ⟨_,h⟩ := h; exact h.1
  | one => exact Subgroup.one_mem _
  | mul _ _ _ _ h k => exact Subgroup.mul_mem _ h k

private theorem root_image (Q : CoxFactor) (g : Q.G) {r} (hr : r ∈ roots Q.cs) :
    grp Q g r ∈ roots Q.cs := by
  obtain ⟨v,i,rfl⟩ := hr
  exact ⟨g*v,i,F16.Glue.geometricRepresentation_mul_apply ..⟩

private theorem root_minus (Q : CoxFactor) {r} (hr : r ∈ roots Q.cs) : -r ∈ roots Q.cs := by
  obtain ⟨v,i,rfl⟩ := hr
  refine ⟨v * Q.cs.simple i, i, ?_⟩
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot,map_neg]

private theorem pair_pull (Q : CoxFactor) (g : Q.G) (r x : Q.B →₀ ℝ) :
    bf Q r (grp Q g x) = bf Q (grp Q g⁻¹ r) x := by
  conv_lhs => arg 2; rw [← grp_inv_apply Q g r]
  exact F16.Glue.geometricForm_geometricRepresentation ..

private theorem incident_signed (Q : CoxFactor) {D x p} (h : HXAPC.InChamberFace Q D x p)
    {r} (hr : r ∈ roots Q.cs) (hD : r ∈ HXAP.VI Q D) :
    (0 ≤ bf Q r x → 0 ≤ bf Q r p) ∧ (bf Q r x ≤ 0 → bf Q r p ≤ 0) := by
  rcases root_signs Q hr with hp | hn
  · exact h.2 r ⟨hr,hp⟩ hD
  · have e := h.2 (-r) ⟨root_minus Q hr,hn⟩ ((HXAP.VI Q D).neg_mem hD)
    simpa only [bf,map_neg,LinearMap.neg_apply,neg_nonneg,neg_nonpos,and_comm] using e

private theorem incident_image (Q : CoxFactor) {D x p} (h : HXAPC.InChamberFace Q D x p)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs (D : Set Q.B)) :
    HXAPC.InChamberFace Q D (grp Q g x) (grp Q g p) := by
  refine ⟨par_vi Q hg h.1,fun r hr hD => ?_⟩
  simp only [pair_pull Q g]
  exact incident_signed Q h (root_image Q g⁻¹ hr.1) (par_vi Q ((F16.parabolic Q.cs _).inv_mem hg) hD)

private theorem exists_nonzero_pair (Q : CoxFactor) {D x} (hx : x ∈ HXAP.VI Q D) (hn : x ≠ 0) :
    ∃ i ∈ D, bf Q (simpleRoot i) x ≠ 0 := by
  by_contra! h
  have hz : rootCoords Q D x = 0 := by
    ext i
    by_cases hi : i ∈ D <;> simp [rootCoords_apply,hi,bf_comm Q x,h]
  have hm : x ∈ coneInVI Q D ⊥ := ⟨hx,hz⟩
  exact hn (by simpa only [coneInVI_bot, Submodule.mem_bot] using hm)

private theorem part_pair (Q : CoxFactor) {A : Finset Q.B} {c : Bool} (hc : ∀ i ∈ A, Q.chi.colour i = c)
    {g : Q.G} (hg : ∀ x, grp Q g x = x - ∑ i ∈ A, (2 * bf Q (simpleRoot i) x) • simpleRoot i)
    (x : Q.B →₀ ℝ) {j} (hj : Q.chi.colour j = c) :
    bf Q (simpleRoot j) (grp Q g x) =
      if j ∈ A then -bf Q (simpleRoot j) x else bf Q (simpleRoot j) x := by
  classical
  rw [hg]
  have each (i) (hi : i ∈ A) := same_colour_pair Q (hj.trans (hc i hi).symm)
  simp only [bf] at each ⊢
  simp only [map_sub,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_congr rfl fun i hi => congrArg (_ * ·) (each i hi)]
  by_cases he : j ∈ A <;> simp [mul_ite,he] <;> ring

/-- Every incident face is in a chamber reached by full colour blocks and a subset
of one more colour. The last subset fixes the transported Perron point. -/
private theorem incident_word (Q : CoxFactor) (F : Refl) {D w s}
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i) (hw : ∀ i ∈ D, 0 < w i)
    (hJ : ∃ j ∈ D, InJ Q F j) {y} (hp : HXAPC.InChamberFace Q D y (componentPoint Q F D w)) :
    ∃ g ∈ colourWords Q D, ∃ c : Bool, ∃ A ⊆ colourNodes Q D c, ∃ k ∈ F16.parabolic Q.cs (A : Set Q.B),
      (∀ x, grp Q k x = x - ∑ i ∈ A, (2 * bf Q (simpleRoot i) x) • simpleRoot i) ∧
      grp Q k (grp Q g (componentPoint Q F D w)) = grp Q g (componentPoint Q F D w) ∧
      (∀ i ∈ D, 0 ≤ bf Q (simpleRoot i) (grp Q (k*g) y)) := by
  classical
  let p := componentPoint Q F D w
  obtain ⟨g,hg,hd⟩ := word_dominant Q he hw (point_in_plane Q F D w)
  have hplane := word_plane Q he hg (point_in_plane Q F D w)
  obtain ⟨j,hj,hJ⟩ := hJ
  have hn : grp Q g p ≠ 0 := by
    intro eq
    have hz := congrArg (grp Q g⁻¹) eq
    rw [show grp Q g⁻¹ (grp Q g p) = p by simpa using grp_inv_apply Q g⁻¹ p, map_zero] at hz
    have coord := DFunLike.congr_fun hz j
    change componentPoint Q F D w j = 0 at coord
    rw [point_coord Q F D w hj hJ] at coord
    cases F <;> simp [epsJ] at coord <;> exact (hw j hj).ne' coord
  obtain ⟨i,hi,hnz⟩ := exists_nonzero_pair Q (par_vi Q (word_par Q hg) hp.1) hn
  have pivot := lt_of_le_of_ne (hd i hi) hnz.symm
  let c := !(Q.chi.colour i)
  let A := (colourNodes Q D c).filter fun k => bf Q (simpleRoot k) (grp Q g y) < 0
  have sub : A ⊆ colourNodes Q D c := Finset.filter_subset ..
  have col (k) (hk : k ∈ A) : Q.chi.colour k = c := (Finset.mem_filter.mp (sub hk)).2
  obtain ⟨k,hk,ek⟩ := colour_reflection Q c A col
  have gy := incident_image Q hp (word_par Q hg)
  have vanish (j) (hj : j ∈ A) : bf Q (simpleRoot j) (grp Q g p) = 0 := by
    have hneg := (Finset.mem_filter.mp hj).2
    have hD := (Finset.mem_filter.mp (sub hj)).1
    exact le_antisymm ((gy.2 _ (simple_pos Q j) (simple_in_VI Q hD)).2 hneg.le) (hd j hD)
  have fix : grp Q k (grp Q g p) = grp Q g p := by
    rw [ek, sub_eq_self]
    exact Finset.sum_eq_zero fun j hj => by simp [vanish j hj]
  have hsub : (A : Set Q.B) ⊆ D := fun j hj => (Finset.mem_filter.mp (sub hj)).1
  have hkD := Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) hsub) hk
  have ky := incident_image Q gy hkD
  refine ⟨g,hg,c,A,sub,k,hk,ek,fix,fun j hj => ?_⟩
  rw [show grp Q (k*g) y = grp Q k (grp Q g y) from F16.Glue.geometricRepresentation_mul_apply ..]
  by_cases hcol : Q.chi.colour j = c
  · rw [part_pair Q col ek _ hcol]
    by_cases hneg : bf Q (simpleRoot j) (grp Q g y) < 0 <;> simp [A,colourNodes,hcol,hj,hneg] <;> linarith
  · have same : Q.chi.colour i = Q.chi.colour j := by
      cases e : Q.chi.colour i <;> cases f : Q.chi.colour j <;> simp_all [c]
    have ep := plane_pair Q he hplane hi hj same
    have pos : 0 < bf Q (simpleRoot j) (grp Q g p) :=
      pos_of_mul_pos_right (ep ▸ mul_pos (hw j hj) pivot) (hw i hi).le
    have h := (ky.2 _ (simple_pos Q j) (simple_in_VI Q hj)).2
    change bf Q (simpleRoot j) (grp Q k (grp Q g y)) ≤ 0 → bf Q (simpleRoot j) (grp Q k (grp Q g p)) ≤ 0 at h
    rw [fix] at h
    exact le_of_not_gt fun neg => pos.not_ge (h neg.le)

private theorem positive_component_eigenvalue (Q : CoxFactor) (F : Refl) {D} {w : Q.B → ℝ} {s : ℝ}
    (hc : ConnectedNodes Q D) (hw : ∀ i ∈ D, 0 < w i)
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i)
    (hin : ∃ i ∈ D, InJ Q F i) (hout : ¬∀ i ∈ D, InJ Q F i) : 0 < s := by
  classical
  by_contra! h
  apply hc.2
  let A := D.filter (InJ Q F)
  let B := D.filter fun i => ¬InJ Q F i
  obtain ⟨a,ha,haJ⟩ := hin
  push_neg at hout
  obtain ⟨b,hb,hbJ⟩ := hout
  refine ⟨A,B,⟨a,Finset.mem_filter.mpr ⟨ha,haJ⟩⟩,⟨b,Finset.mem_filter.mpr ⟨hb,hbJ⟩⟩,?_,?_⟩
  · ext i
    by_cases e : InJ Q F i <;> simp [A,B,e]
  · intro i hi j hj
    obtain ⟨hi,hiJ⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hjJ⟩ := Finset.mem_filter.mp hj
    have hij : i ≠ j := fun e => hjJ (e ▸ hiJ)
    have le := Finset.single_le_sum (f := fun k => coupling Q i k * w k)
      (fun k hk => mul_nonneg (coupling_nonneg Q i k) (hw k hk).le) hj
    have z : coupling Q i j * w j ≤ 0 := le.trans ((he i hi) ▸ (mul_nonpos_of_nonpos_of_nonneg h (hw i hi).le))
    have hz : coupling Q i j ≤ 0 := le_of_not_gt fun hp => (mul_pos hp (hw j hj)).not_ge z
    have eq := le_antisymm hz (coupling_nonneg Q i j)
    simpa [coupling,hij] using eq

private theorem strict_root_coords (Q : CoxFactor) (F : Refl) {D w s}
    (hs : 0 < s) (hw : ∀ i ∈ D, 0 < w i)
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i) {i} (hi : i ∈ D) :
    0 < rootCoords Q D (componentPoint Q F D w) i := by
  let c := match F with | .S => false | .SR => true
  have eq : componentPoint Q F D w = epsJ F • colourSum Q D c w := by
    classical
    simp only [componentPoint, colourSum, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : InJ Q F j
    · simp [show Q.chi.colour j = c from h,h]
    · simp [show Q.chi.colour j ≠ c from h,h]
  rw [rootCoords_apply,ite_eq_left hi,bf_comm,eq]
  rw [show bf Q (simpleRoot i) (epsJ F • colourSum Q D c w) = epsJ F * bf Q (simpleRoot i) (colourSum Q D c w) from map_smul ..]
  rw [colourSum_pair Q he c hi]
  cases F <;> cases ei : Q.chi.colour i <;> simp [c,epsJ,ei] <;> nlinarith [mul_pos hs (hw i hi),hw i hi]

private theorem block_coord (Q : CoxFactor) {D c g} (h : IsColourBlock Q D c g) (x : Q.B →₀ ℝ) (i) :
    grp Q g x i = x i - if i ∈ colourNodes Q D c then 2 * bf Q (simpleRoot i) x else 0 := by
  classical
  rw [h.2,Finsupp.sub_apply,Finsupp.finsetSum_apply]
  simp [simpleRoot, Finsupp.single_apply]

private theorem block_square (Q : CoxFactor) {D c g} (h : IsColourBlock Q D c g) (x : Q.B →₀ ℝ) :
    grp Q g (grp Q g x) = x := by
  classical
  ext i
  rw [block_coord Q h,block_coord Q h]
  by_cases hi : i ∈ colourNodes Q D c
  · have hp := part_pair Q (fun j hj => (Finset.mem_filter.mp hj).2) h.2 x (Finset.mem_filter.mp hi).2
    rw [if_pos (show i ∈ {j ∈ D | Q.chi.colour j = c} from hi)] at hp
    simp only [hp, if_pos hi]
    ring
  · simp [hi]

private theorem coord_difference (Q : CoxFactor) {D b v} (hb : IsColourBlock Q D true b)
    (hv : IsColourBlock Q D false v) (x : Q.B →₀ ℝ) : rootCoords Q D x = grp Q v x - grp Q b x := by
  classical
  ext i
  simp only [rootCoords_apply,Finsupp.sub_apply,block_coord Q hb,block_coord Q hv,bf_comm Q x (simpleRoot i)]
  by_cases hi : i ∈ D <;> cases hc : Q.chi.colour i <;> simp [colourNodes,hi,hc] <;> ring

private theorem word_transports_labels (Q : CoxFactor) {D g} (hg : g ∈ colourWords Q D) {x}
    (hx : rootCoords Q D x ∈ roots Q.cs) : rootCoords Q D (grp Q g⁻¹ x) ∈ roots Q.cs := by
  induction hg using Submonoid.closure_induction generalizing x with
  | one => simpa [grp] using hx
  | mul a b _ _ ha hb =>
    rw [mul_inv_rev,show grp Q (b⁻¹*a⁻¹) x = grp Q b⁻¹ (grp Q a⁻¹ x) from F16.Glue.geometricRepresentation_mul_apply ..]
    exact hb (ha hx)
  | mem g hh =>
    obtain ⟨c,hc⟩ := hh
    have invEq : grp Q g⁻¹ x = grp Q g x := by
      simpa only [grp_inv_apply] using (block_square Q hc (grp Q g⁻¹ x)).symm
    rw [invEq]
    cases c
    · obtain ⟨b,hb⟩ := block_exists Q D true
      have eq : rootCoords Q D (grp Q g x) = -grp Q b (rootCoords Q D x) := by
        rw [coord_difference Q hb hc,coord_difference Q hb hc,map_sub,block_square Q hb,block_square Q hc, neg_sub]
      rw [eq]
      exact root_minus Q (root_image Q b hx)
    · obtain ⟨v,hv⟩ := block_exists Q D false
      have eq : rootCoords Q D (grp Q g x) = -grp Q v (rootCoords Q D x) := by
        rw [coord_difference Q hc hv,coord_difference Q hc hv,map_sub,block_square Q hc,block_square Q hv,neg_sub]
      rw [eq]
      exact root_minus Q (root_image Q v hx)

private noncomputable def dual (Q : CoxFactor) (D : Finset Q.B) (i : ↥D) : Q.B →₀ ℝ :=
  Classical.choose (exists_dual Q i.property)

private theorem dual_mem (Q : CoxFactor) {D : Finset Q.B} (i : ↥D) : dual Q D i ∈ HXAP.VI Q D :=
  (Classical.choose_spec (exists_dual Q i.property)).1

private theorem dual_pair (Q : CoxFactor) {D : Finset Q.B} (i : ↥D) {j} (hj : j ∈ D) :
    2 * bf Q (simpleRoot j) (dual Q D i) = if j = i.val then 1 else 0 :=
  (Classical.choose_spec (exists_dual Q i.property)).2 j hj

private theorem dual_root (Q : CoxFactor) {D : Finset Q.B} (i : ↥D) : rootCoords Q D (dual Q D i) ∈ roots Q.cs := by
  have eq : rootCoords Q D (dual Q D i) = (if Q.chi.colour i.val then (simpleRoot i.val) else -simpleRoot i.val) := by
    classical
    ext j
    by_cases hj : j ∈ D
    · have e := dual_pair Q i hj
      rw [rootCoords_apply,ite_eq_left hj,bf_comm]
      by_cases h : j = i.val
      · subst j
        cases hc : Q.chi.colour i.val <;> simp [simpleRoot,hc] at e ⊢ <;> linarith
      · cases hc : Q.chi.colour i.val <;> cases hd : Q.chi.colour j <;> simp [simpleRoot,h,Ne.symm h,hc,hd] at e ⊢ <;> linarith
    · have hn : i.val ≠ j := fun e => hj (e ▸ i.property)
      cases hc : Q.chi.colour i.val <;> simp [simpleRoot,rootCoords_apply,hj,hn,hc]
  rw [eq]
  split <;> first | exact (simple_pos Q _).1 | exact root_minus Q (simple_pos Q _).1

set_option maxHeartbeats 600000 in
private theorem partial_dual_label (Q : CoxFactor) {D g} (hg : g ∈ colourWords Q D)
    {c A} (hA : A ⊆ colourNodes Q D c) {k : Q.G}
    (ek : ∀ x, grp Q k x = x - ∑ i ∈ A, (2 * bf Q (simpleRoot i) x) • simpleRoot i)
    (i : ↥D) : rootCoords Q D (grp Q (k*g)⁻¹ (dual Q D i)) ∈ roots Q.cs := by
  classical
  let d := dual Q D i
  obtain ⟨v,hv⟩ := block_exists Q D c
  have col (j) (hj : j ∈ A) := (Finset.mem_filter.mp (hA hj)).2
  have sq (x : Q.B →₀ ℝ) : grp Q k (grp Q k x) = x := by
    have e : ∑ j ∈ A, (2 * bf Q (simpleRoot j) (grp Q k x)) • simpleRoot j =
        -(∑ j ∈ A, (2 * bf Q (simpleRoot j) x) • simpleRoot j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [part_pair Q col ek x (col j hj), ite_eq_left hj,mul_neg,neg_smul]
    rw [ek (grp Q k x),e,ek x]; abel
  have invEq : grp Q k⁻¹ d = grp Q k d := by simpa only [grp_inv_apply] using (sq (grp Q k⁻¹ d)).symm
  rw [mul_inv_rev,show grp Q (g⁻¹*k⁻¹) (dual Q D i) = grp Q g⁻¹ (grp Q k⁻¹ d) from F16.Glue.geometricRepresentation_mul_apply ..,invEq]
  apply word_transports_labels Q hg
  have formula (U : Finset Q.B) (sub : U ⊆ D) :
      ∑ j ∈ U, (2 * bf Q (simpleRoot j) d) • simpleRoot j = if i.val ∈ U then simpleRoot i.val else 0 := by
    rw [Finset.sum_congr rfl fun j hj => congrArg (· • simpleRoot j) (dual_pair Q i (sub hj))]
    simp [ite_smul]
  have sA : A ⊆ D := fun j hj => (Finset.mem_filter.mp (hA hj)).1
  by_cases hi : i.val ∈ A
  · have eq : grp Q k d = grp Q v d := by
      rw [ek,hv.2,formula A sA,formula (colourNodes Q D c) (Finset.filter_subset ..),ite_eq_left hi,ite_eq_left (hA hi)]
    have invV : grp Q v⁻¹ d = grp Q v d := by simpa only [grp_inv_apply] using (block_square Q hv (grp Q v⁻¹ d)).symm
    rw [eq, ← invV]
    exact word_transports_labels Q (Submonoid.subset_closure ⟨c,hv⟩) (dual_root Q i)
  · rw [ek,formula A sA,ite_eq_right hi,sub_zero]
    exact dual_root Q i

private def DominantOn (Q : CoxFactor) (D : Finset Q.B) (x : Q.B →₀ ℝ) : Prop :=
  ∀ i ∈ D, 0 ≤ bf Q (simpleRoot i) x

private theorem nonnegative_pair (Q : CoxFactor) {D x r} (hx : DominantOn Q D x)
    (hr : r ∈ HXAP.VI Q D) (h : IsNonneg r) : 0 ≤ bf Q r x := by
  rw [root_expansion Q r]
  simp only [bf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : i ∈ D
  · exact mul_nonneg (h i) (hx i hi)
  · simp [(mem_VI Q D r).mp hr i hi]

private theorem parabolic_dominance (Q : CoxFactor) {D x z} (hx : DominantOn Q D x) (hz : DominantOn Q D z)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs (D : Set Q.B)) : bf Q x (grp Q g z) ≤ bf Q x z := by
  classical
  induction n : Q.cs.length g using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases h1 : g = 1
    · simp [h1,grp]
    obtain ⟨i,hi,hdesc⟩ : ∃ i ∈ D, Q.cs.length (Q.cs.simple i * g) < Q.cs.length g := by
      by_contra! h
      have le := parabolic_length Q (D : Set Q.B) g true (fun j hj => by
        simpa using (left_signs Q g j).1.mp (lt_of_le_of_ne (h j hj) (Q.cs.length_simple_mul_ne g j).symm))
        ((F16.parabolic Q.cs _).inv_mem hg)
      simp only [inv_mul_cancel,Q.cs.length_one,Q.cs.length_inv,ite_true,one_mul] at le
      exact h1 (Q.cs.length_eq_zero_iff.mp (by omega))
    let k := Q.cs.simple i * g
    have hk : k ∈ F16.parabolic Q.cs (D : Set Q.B) :=
      Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i,hi,rfl⟩) hg
    have ek : Q.cs.simple i * k = g := by simp only [k,← mul_assoc,Q.cs.simple_mul_simple_self,one_mul]
    have up : Q.cs.length k < Q.cs.length (Q.cs.simple i * k) := ek ▸ hdesc
    have hpos := nonnegative_pair Q hz (par_vi Q ((F16.parabolic Q.cs _).inv_mem hk) (simple_in_VI Q hi))
      ((left_signs Q k i).1.mp up)
    rw [← pair_pull Q k] at hpos
    have step : bf Q x (grp Q g z) ≤ bf Q x (grp Q k z) := by
      rw [← ek,show grp Q (Q.cs.simple i*k) z = grp Q (Q.cs.simple i) (grp Q k z) from
        F16.Glue.geometricRepresentation_mul_apply ..]
      simp only [grp, F16.Glue.geometricRepresentation_simple_apply,bf,map_sub,map_smul,smul_eq_mul]
      apply sub_le_self
      exact mul_nonneg (by linarith : 0 ≤ 2*bf Q (simpleRoot i) (grp Q k z))
        (show 0 ≤ bf Q x (simpleRoot i) by rw [bf_comm]; exact hx i hi)
    exact step.trans (ih (Q.cs.length k) (n ▸ hdesc) hk rfl)

private theorem rootCoords_eps_pair (Q : CoxFactor) {D x r} (hr : r ∈ HXAP.VI Q D) :
    F26.epsForm Q.chi.colour (rootCoords Q D x) r = 2 * bf Q r x := by
  classical
  conv_rhs => arg 2; arg 2; rw [root_expansion Q r]
  simp only [F26.epsForm,bf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · rw [rootCoords_apply,ite_eq_left hi,bf_comm Q x (simpleRoot i)]
    cases c : Q.chi.colour i <;> simp [c,bf] <;> ring
  · simp [(mem_VI Q D r).mp hr i hi]

private theorem eps_black_pair (Q : CoxFactor) {D : Finset Q.B} {h x z}
    (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    (hx : DominantOn Q D (grp Q h x)) (hz : DominantOn Q D (grp Q h z))
    (hzpos : IsPosRoot Q (rootCoords Q D z)) :
    F26.epsForm Q.chi.colour (rootCoords Q D x) (F26.tauC (colouring26 Q) true (rootCoords Q D z)) ≤ 0 := by
  classical
  obtain ⟨b,hb⟩ := block_exists Q D true
  obtain ⟨v,hv⟩ := block_exists Q D false
  let a := rootCoords Q D z
  have ht : F26.tauC (colouring26 Q) true a = grp Q (Q.chi.prod true) a := by
    unfold F26.tauC
    split
    next he =>
      obtain ⟨i,_,e⟩ := he
      have hn := hzpos.2 i
      change 0 ≤ a i at hn
      simp [e,F26.simpleRoot] at hn
      linarith
    · rfl
  have eq : F26.epsForm Q.chi.colour (rootCoords Q D x) (F26.tauC (colouring26 Q) true a) =
      F26.epsForm Q.chi.colour (rootCoords Q D x) (grp Q b a) := by
    rw [ht]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ D
    · simp [prod_coord,block_coord Q hb,colourNodes,hi]
    · simp [rootCoords_apply,hi]
  change F26.epsForm Q.chi.colour (rootCoords Q D x) (F26.tauC (colouring26 Q) true a) ≤ 0
  rw [eq,rootCoords_eps_pair Q (par_vi Q hb.1 (coords_vi Q D z))]
  let hpar := F16.parabolic Q.cs (D : Set Q.B)
  have mem : h * (b*v) * h⁻¹ ∈ hpar := hpar.mul_mem (hpar.mul_mem hh (hpar.mul_mem hb.1 hv.1)) (hpar.inv_mem hh)
  have le := parabolic_dominance Q hx hz mem
  have ee : grp Q (h*(b*v)*h⁻¹) (grp Q h z) = grp Q h (grp Q b (grp Q v z)) := by
    have cancel : grp Q h⁻¹ (grp Q h z) = z := by simpa only [inv_inv] using grp_inv_apply Q h⁻¹ z
    rw [show grp Q (h*(b*v)*h⁻¹) (grp Q h z) = grp Q (h*(b*v)) (grp Q h⁻¹ (grp Q h z)) from
      F16.Glue.geometricRepresentation_mul_apply .., cancel]
    simp only [grp, F16.Glue.geometricRepresentation_mul_apply]
  rw [ee] at le
  change bf Q (grp Q h x) (grp Q h (grp Q b (grp Q v z))) ≤ bf Q (grp Q h x) (grp Q h z) at le
  simp only [grp,bf,F16.Glue.geometricForm_geometricRepresentation] at le
  have form : grp Q b a = grp Q b (grp Q v z) - z := by
    simp only [a, coord_difference Q hb hv, map_sub, block_square Q hb]
  rw [form, bf_comm Q _ x]
  simp only [bf,grp,map_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr le)

private noncomputable def chamberRay (Q : CoxFactor) (D : Finset Q.B) (h : Q.G) (i : ↥D) : Q.B →₀ ℝ :=
  grp Q h⁻¹ (dual Q D i)

private theorem chamberRay_mem (Q : CoxFactor) {D : Finset Q.B} {h} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B)) (i : ↥D) :
    chamberRay Q D h i ∈ HXAP.VI Q D := par_vi Q ((F16.parabolic Q.cs _).inv_mem hh) (dual_mem Q i)

private theorem chamberRay_dom (Q : CoxFactor) {D : Finset Q.B} {h : Q.G} (i : ↥D) :
    DominantOn Q D (grp Q h (chamberRay Q D h i)) := by
  intro j hj
  rw [chamberRay,grp_inv_apply]
  have e := dual_pair Q i hj
  split at e <;> linarith

private theorem common_sign (Q : CoxFactor) {D : Finset Q.B} {h p x} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    (hp : DominantOn Q D (grp Q h p)) (hx : DominantOn Q D (grp Q h x)) {j} (hj : j ∈ D) :
    (0 ≤ bf Q (simpleRoot j) p ∧ 0 ≤ bf Q (simpleRoot j) x) ∨
    (bf Q (simpleRoot j) p ≤ 0 ∧ bf Q (simpleRoot j) x ≤ 0) := by
  let r := grp Q h (simpleRoot j)
  have hr := root_image Q h (simple_pos Q j).1
  have hm := par_vi Q hh (simple_in_VI Q hj)
  have eq (z : Q.B →₀ ℝ) : bf Q r (grp Q h z) = bf Q (simpleRoot j) z :=
    F16.Glue.geometricForm_geometricRepresentation ..
  rcases root_signs Q hr with pos | neg
  · exact Or.inl ⟨eq p ▸ nonnegative_pair Q hp hm pos,eq x ▸ nonnegative_pair Q hx hm pos⟩
  · have negpair (z) (hz : DominantOn Q D (grp Q h z)) : bf Q (simpleRoot j) z ≤ 0 := by
      rw [← eq]
      have le := nonnegative_pair Q hz ((HXAP.VI Q D).neg_mem hm) neg
      simpa only [bf,map_neg,LinearMap.neg_apply,neg_nonneg] using le
    exact Or.inr ⟨negpair p hp,negpair x hx⟩

private theorem positive_chamber_ray (Q : CoxFactor) {D : Finset Q.B} {h p}
    (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B)) (hp : DominantOn Q D (grp Q h p))
    (hs : ∀ j ∈ D, 0 < rootCoords Q D p j) (i : ↥D)
    (hr : rootCoords Q D (chamberRay Q D h i) ∈ roots Q.cs) :
    IsPosRoot Q (rootCoords Q D (chamberRay Q D h i)) := by
  refine ⟨hr, fun j => ?_⟩
  by_cases hj : j ∈ D
  · have sig := common_sign Q hh hp (chamberRay_dom Q i) hj
    have pos := hs j hj
    simp only [rootCoords_apply,ite_eq_left hj,bf_comm Q p (simpleRoot j), bf_comm Q (chamberRay Q D h i) (simpleRoot j)] at pos ⊢
    rcases sig with sig | sig <;> cases col : Q.chi.colour j <;> simp [col] at pos ⊢ <;> linarith [sig.1,sig.2]
  · simp [rootCoords_apply,hj]

private theorem compatible_chamber_rays (Q : CoxFactor) {D : Finset Q.B} {h} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    (hp : ∀ i : ↥D, IsPosRoot Q (rootCoords Q D (chamberRay Q D h i))) (S : Finset ↥D) :
    S.image (fun i => rootCoords Q D (chamberRay Q D h i)) ∈ supportedFaces Q D := by
  classical
  let a (i : ↥D) := rootCoords Q D (chamberRay Q D h i)
  have ha (i : ↥D) : a i ∈ aPos Q.cs := by
    exact (F16.mem_aPos Q.cs _).2 (Or.inl (hp i))
  refine ⟨?_, ?_⟩
  · simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro _ he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact ha i
    · intro α hα β hβ hab
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hβ
      apply (F49.C1Api.compat_iff_fzDC Q.cs Q.chi (colouring26 Q) rfl _ (ha i) _ (ha j)).2
      refine ⟨?_,hab⟩
      have e₁ := eps_black_pair Q hh (chamberRay_dom Q i) (chamberRay_dom Q j) (hp j)
      have e₂ := eps_black_pair Q hh (chamberRay_dom Q j) (chamberRay_dom Q i) (hp i)
      have eq (u v : Q.B →₀ ℝ) : F26.epsForm Q.chi.colour u v = F26.epsForm Q.chi.colour v u := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      change F26.fzDC (colouring26 Q) (a i) (a j) = 0
      simp only [F26.fzDC]
      rw [eq (F26.tauC (colouring26 Q) true (a i)) (a j)]
      exact le_antisymm (by simp_all [a]) (by simp)
  · intro α he i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (by simp [rootCoords_apply,hn])

private noncomputable def wall (Q : CoxFactor) (h : Q.G) (i : Q.B) : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ) • ((CoxeterMatrix.geometricForm Q.M) (simpleRoot i)).comp (grp Q h)

private theorem wall_apply (Q : CoxFactor) (h : Q.G) (i) (x) :
    wall Q h i x = 2 * bf Q (simpleRoot i) (grp Q h x) := rfl

private theorem wall_ray (Q : CoxFactor) {D : Finset Q.B} (h : Q.G) (i j : ↥D) :
    wall Q h j.val (chamberRay Q D h i) = if j = i then 1 else 0 := by
  rw [wall_apply,chamberRay,grp_inv_apply,dual_pair Q i j.property]
  simp

private theorem chamber_expansion (Q : CoxFactor) {D : Finset Q.B} {h} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    {z} (hz : z ∈ HXAP.VI Q D) :
    z = ∑ i : ↥D, (wall Q h i.val z) • chamberRay Q D h i := by
  have e := dual_expansion Q (fun i : ↥D => dual_mem Q i)
    (fun i j : ↥D => by simpa using dual_pair Q i j.property) (par_vi Q hh hz)
  have e' := congrArg (grp Q h⁻¹) e
  simpa only [show grp Q h⁻¹ (grp Q h z) = z by simpa using grp_inv_apply Q h⁻¹ z,
    map_sum,map_smul,wall_apply,chamberRay] using e'

private theorem rays_flat (Q : CoxFactor) {D : Finset Q.B} {h} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    (S : Set ↥D) : HXAPC.RootFlat Q D (Submodule.span ℝ (chamberRay Q D h '' S)) := by
  classical
  let r (i : ↥D) := grp Q h⁻¹ (simpleRoot i.val)
  let z (i : ↥D) := if IsNonneg (r i) then r i else -r i
  have hr (i : ↥D) : r i ∈ roots Q.cs := root_image Q h⁻¹ (simple_pos Q i.val).1
  have hz (i : ↥D) : IsPosRoot Q (z i) ∧ z i ∈ HXAP.VI Q D := by
    have hv := par_vi Q ((F16.parabolic Q.cs _).inv_mem hh) (simple_in_VI Q i.property)
    by_cases hp : IsNonneg (r i)
    · simp only [z,if_pos hp]
      exact ⟨⟨hr i,hp⟩,hv⟩
    · simp only [z,if_neg hp]
      exact ⟨⟨root_minus Q (hr i),(root_signs Q (hr i)).resolve_left hp⟩,Submodule.neg_mem _ hv⟩
  have eq (i : ↥D) (x) : bf Q (z i) x = 0 ↔ wall Q h i.val x = 0 := by
    rw [wall_apply,pair_pull Q h]
    by_cases hp : IsNonneg (r i) <;> simp [z,hp,r,bf] at *
  refine ⟨z '' Sᶜ,fun a ha => ?_,fun x => ?_⟩
  · obtain ⟨i,_,rfl⟩ := ha
    exact hz i
  · constructor
    · intro hx
      refine ⟨(show Submodule.span ℝ (chamberRay Q D h '' S) ≤ HXAP.VI Q D from
        Submodule.span_le.mpr (by rintro _ ⟨j,_,rfl⟩; exact chamberRay_mem Q hh j)) hx,?_⟩
      rintro _ ⟨i,hi,rfl⟩
      apply (eq i x).2
      apply (show Submodule.span ℝ (chamberRay Q D h '' S) ≤ LinearMap.ker (wall Q h i.val) from ?_) hx
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,wall_ray]
      simp [show i ≠ j from fun e => hi (e ▸ hj)]
    · rintro ⟨hx,hn⟩
      rw [chamber_expansion Q hh hx]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
      · simp [(eq i x).1 (hn (z i) ⟨i,hi,rfl⟩)]

private theorem rays_in_fan (Q : CoxFactor) {D : Finset Q.B} {h} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    (hp : ∀ i : ↥D, IsPosRoot Q (rootCoords Q D (chamberRay Q D h i))) (S : Set ↥D) :
    Submodule.span ℝ≥0 (chamberRay Q D h '' S) ∈ (parabolicFan Q D).cones := by
  classical
  let f := (rootCoords Q D).restrictScalars ℝ≥0
  let U := Submodule.span ℝ≥0 (chamberRay Q D h '' S)
  let T := S.toFinset.image (fun i => rootCoords Q D (chamberRay Q D h i))
  have hm : U.map f = rootCone Q T := by
    simp only [U,Submodule.map_span,Set.image_image,rootCone,T,Finset.coe_image,Set.coe_toFinset]
    rfl
  refine ⟨_,⟨T,compatible_chamber_rays Q hh hp _,rfl⟩,?_⟩
  have hu : U ≤ (HXAP.VI Q D).restrictScalars ℝ≥0 :=
    Submodule.span_le.mpr (by rintro _ ⟨i,_,rfl⟩; exact chamberRay_mem Q hh i)
  ext x
  change (x ∈ HXAP.VI Q D ∧ f x ∈ rootCone Q T) ↔ x ∈ U
  rw [← hm]
  constructor
  · rintro ⟨hx,y,hy,he⟩
    have eq := subsystemCoords_inj Q D (a₁ := ⟨y,hu hy⟩) (a₂ := ⟨x,hx⟩) (Subtype.ext he)
    have heq : y = x := congrArg Subtype.val eq
    exact heq ▸ hy
  · exact fun hx => ⟨hu hx,x,hx,rfl⟩

private theorem consistent_ray_sign (Q : CoxFactor) {D : Finset Q.B} {h} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    {r} (hr : IsPosRoot Q r) (hD : r ∈ HXAP.VI Q D) :
    (∀ i : ↥D, 0 ≤ bf Q r (chamberRay Q D h i)) ∨ (∀ i : ↥D, bf Q r (chamberRay Q D h i) ≤ 0) := by
  have e (i : ↥D) : bf Q (grp Q h r) (grp Q h (chamberRay Q D h i)) = bf Q r (chamberRay Q D h i) :=
    F16.Glue.geometricForm_geometricRepresentation ..
  rcases root_signs Q (root_image Q h hr.1) with hp | hn
  · exact Or.inl fun i => e i ▸ nonnegative_pair Q (chamberRay_dom Q i) (par_vi Q hh hD) hp
  · refine Or.inr fun i => ?_
    rw [← e]
    have neg := nonnegative_pair Q (chamberRay_dom Q (h := h) i) ((HXAP.VI Q D).neg_mem (par_vi Q hh hD)) hn
    simpa only [bf,map_neg,LinearMap.neg_apply,neg_nonneg] using neg

private theorem active_ray_incident (Q : CoxFactor) {D : Finset Q.B} {h y} (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B))
    (hy : y ∈ HXAP.VI Q D) (hd : DominantOn Q D (grp Q h y)) (i : ↥D) (hi : 0 < wall Q h i.val y) :
    HXAPC.InChamberFace Q D y (chamberRay Q D h i) := by
  refine ⟨chamberRay_mem Q hh i,fun r hr hD => ?_⟩
  have eq : bf Q r y = ∑ j : ↥D, wall Q h j.val y * bf Q r (chamberRay Q D h j) := by
    conv_lhs => arg 3; rw [chamber_expansion Q hh hy]
    simp only [bf,map_sum,map_smul,smul_eq_mul]
  have nonneg (j : ↥D) : 0 ≤ wall Q h j.val y := mul_nonneg (by norm_num) (hd j j.property)
  rcases consistent_ray_sign Q hh hr hD with pos | neg
  · refine ⟨fun _ => pos i,fun hp => le_of_not_gt fun H => ?_⟩
    have le := Finset.single_le_sum (f := fun j : ↥D => wall Q h j.val y * bf Q r (chamberRay Q D h j))
      (fun j _ => mul_nonneg (nonneg j) (pos j)) (Finset.mem_univ i)
    exact (mul_pos hi H).not_ge (le.trans (eq ▸ hp))
  · refine ⟨fun hp => le_of_not_gt fun H => ?_,fun _ => neg i⟩
    have le := Finset.single_le_sum (f := fun j : ↥D => -(wall Q h j.val y * bf Q r (chamberRay Q D h j)))
      (fun j _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (nonneg j) (neg j))) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib,← eq] at le
    linarith [mul_neg_of_pos_of_neg hi H]

private theorem scaled_span {R V ι : Type} [Semiring R] [AddCommMonoid V] [Module R V]
    (u : ι → V) (s t : ι → R) (h : ∀ i, t i * s i = 1) (S : Set ι) :
    Submodule.span R ((fun i => s i • u i) '' S) = Submodule.span R (u '' S) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,hi,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  · rintro _ ⟨i,hi,rfl⟩
    have hm : s i • u i ∈ Submodule.span R ((fun j => s j • u j) '' S) := Submodule.subset_span ⟨i,hi,rfl⟩
    change u i ∈ Submodule.span R ((fun j => s j • u j) '' S)
    simpa only [smul_smul,h,one_smul] using Submodule.smul_mem _ (t i) hm

private theorem singleton_chamber_patch (Q : CoxFactor) {D : Finset Q.B} {h : Q.G} {y : Q.B →₀ ℝ}
    (hh : h ∈ F16.parabolic Q.cs (D : Set Q.B)) (hy : y ∈ HXAP.VI Q D)
    (hd : DominantOn Q D (grp Q h y)) (hp : ∀ i : ↥D, IsPosRoot Q (rootCoords Q D (chamberRay Q D h i))) :
    ∃ n, Nonempty (HXAPC.ChamberPatch Q D (parabolicFan Q D) 1 y n) := by
  classical
  let A := Finset.univ.filter fun i : ↥D => 0 < wall Q h i.val y
  let n := Fintype.card ↥A
  let e : Fin n ≃ ↥A := (Fintype.equivFin ↥A).symm
  let idx (k : Fin n) : ↥D := (e k).val
  have inj : Function.Injective idx := Subtype.val_injective.comp e.injective
  let u (k : Fin n) := chamberRay Q D h (idx k)
  let l (k : Fin n) := Real.sqrt (bf Q (u k) (u k))
  let ray (k : Fin n) := (l k)⁻¹ • u k
  have hlp (k : Fin n) : 0 < bf Q (u k) (u k) := by
    apply F16.Glue.geometricForm_pos Q.cs
    intro hz
    have one := wall_ray Q h (idx k) (idx k)
    change wall Q h (idx k).val (u k) = _ at one
    simp [hz] at one
  have hl (k) : 0 < l k := Real.sqrt_pos.mpr (hlp k)
  have active (k) : 0 < wall Q h (idx k).val y := (Finset.mem_filter.mp (e k).property).2
  have term (k : Fin n) (z : Q.B →₀ ℝ) :
      (wall Q h (idx k).val z * l k) • ray k = wall Q h (idx k).val z • u k := by
    simp [ray,smul_smul,mul_assoc,(hl k).ne']
  have reconstruct (z) (hz : HXAPC.InChamberFace Q D y z) :
      z = ∑ k, (wall Q h (idx k).val z * l k) • ray k := by
    simp only [term]
    have zero (i : ↥D) (hi : i ∉ A) : wall Q h i.val z = 0 := by
      have nonpos : bf Q (simpleRoot i.val) (grp Q h y) ≤ 0 := by
        simpa [A,wall_apply] using hi
      have H := (incident_image Q hz hh).2 _ (simple_pos Q i.val) (simple_in_VI Q i.property)
      rw [wall_apply,le_antisymm (H.2 nonpos) (H.1 (hd i i.property)),mul_zero]
    let f (i : ↥D) := wall Q h i.val z • chamberRay Q D h i
    have sums : ∑ k : Fin n, f (idx k) = ∑ i : ↥D, f i := by
      change ∑ k : Fin n, (fun i : ↥A => f i.val) (e k) = _
      rw [Equiv.sum_comp e (fun i : ↥A => f i.val),Finset.sum_coe_sort]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [f,zero i hi]
    exact (chamber_expansion Q hh hz.1).trans sums.symm
  have faces (S : Set (Fin n)) : Submodule.span ℝ≥0 (ray '' S) ∈ (parabolicFan Q D).cones := by
    let s (i : Fin n) : ℝ≥0 := ⟨(l i)⁻¹,(inv_pos.mpr (hl i)).le⟩
    let t (i : Fin n) : ℝ≥0 := ⟨l i,(hl i).le⟩
    change Submodule.span ℝ≥0 ((fun i => s i • u i) '' S) ∈ _
    rw [scaled_span u s t (fun i => NNReal.eq (mul_inv_cancel₀ (hl i).ne'))]
    have he : u '' S = chamberRay Q D h '' (idx '' S) := by rw [Set.image_image]
    rw [he]
    exact rays_in_fan Q hh hp _
  refine ⟨n, ⟨{ ray := ray, independent := ?_, unitLength := ?_, interior := ?_,
                chamber := ?_, faces := faces, images := ?_, flats := ?_ }⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha k
    have eq := congrArg (wall Q h (idx k).val) ha
    simp only [map_zero,map_sum,map_smul,smul_eq_mul,ray,u,wall_ray,inj.eq_iff,mul_ite,mul_zero,mul_one] at eq
    simpa [(hl k).ne'] using eq
  · intro k
    have he := Real.sq_sqrt (hlp k).le
    change (l k)^2 = bf Q (u k) (u k) at he
    simp only [ray,bf,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change (l k)⁻¹ * ((l k)⁻¹ * bf Q (u k) (u k)) = 1
    rw [← he]
    field_simp [(hl k).ne'] <;> ring
  · exact ⟨_,fun k => mul_pos (active k) (hl k),reconstruct y ⟨hy,fun _ _ _ => ⟨id,id⟩⟩⟩
  · intro z
    constructor
    · intro hz
      refine ⟨_,fun k => ?_,reconstruct z hz⟩
      exact mul_nonneg (mul_nonneg (by norm_num) (((incident_image Q hz hh).2 _ (simple_pos Q (idx k).val)
        (simple_in_VI Q (idx k).property)).1 (hd _ (idx k).property))) (hl k).le
    · rintro ⟨a,ha,rfl⟩
      refine ⟨Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (chamberRay_mem Q hh (idx k)))),?_⟩
      intro r hr hD
      have hray (k : Fin n) := (active_ray_incident Q hh hy hd (idx k) (active k)).2 r hr hD
      simp only [ray,bf,map_sum,map_smul,smul_eq_mul]
      constructor
      · intro hnon
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (mul_nonneg (inv_pos.mpr (hl k)).le ((hray k).1 hnon))
      · intro hnon
        exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (ha k)
          (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hl k)).le ((hray k).2 hnon))
  · intro S
    have eq (x : Q.B →₀ ℝ) : dlin Q 1 x = x := by ext i; simp [dlin]
    simpa only [eq] using faces S
  · intro S
    change HXAPC.RootFlat Q D (Submodule.span ℝ ((fun k => (l k)⁻¹ • u k) '' S))
    rw [scaled_span u (fun k => (l k)⁻¹) l (fun k => mul_inv_cancel₀ (hl k).ne')]
    have he : u '' S = chamberRay Q D h '' (idx '' S) := by rw [Set.image_image]
    rw [he]
    exact rays_flat Q hh _

theorem mixed_component_patch (Q : CoxFactor) (F : Refl) {D w s} (hc : ConnectedNodes Q D)
    (he : ∀ i ∈ D, ∑ j ∈ D, coupling Q i j * w j = s * w i) (hw : ∀ i ∈ D, 0 < w i)
    (hin : ∃ j ∈ D, InJ Q F j) (hout : ¬∀ i ∈ D, InJ Q F i)
    {y} (hy : y ∈ HXAP.VI Q D) (hp : HXAPC.InChamberFace Q D y (componentPoint Q F D w)) :
    ∃ n, Nonempty (HXAPC.ChamberPatch Q D (parabolicFan Q D) 1 y n) := by
  obtain ⟨g,hg,c,A,hA,k,hk,ek,_,hd⟩ := incident_word Q F he hw hin hp
  have sub : (A : Set Q.B) ⊆ D := fun i hi => (Finset.mem_filter.mp (hA hi)).1
  have hpar : k*g ∈ F16.parabolic Q.cs (D : Set Q.B) := Subgroup.mul_mem _
    (Subgroup.closure_mono (Set.image_mono (f := Q.cs.simple) sub) hk) (word_par Q hg)
  have hs := positive_component_eigenvalue Q F hc hw he hin hout
  apply singleton_chamber_patch Q hpar hy hd
  intro i
  apply positive_chamber_ray Q hpar (p := componentPoint Q F D w) _ (fun j hj => strict_root_coords Q F hs hw he hj) i
  · exact partial_dual_label Q hg hA ek i
  · intro j hj
    exact ((incident_image Q hp hpar).2 _ (simple_pos Q j) (simple_in_VI Q hj)).1 (hd j hj)

/-- Incident chamber patches for the sum of the component Perron points. -/
theorem perron_incident (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (I : Finset Q.B)
    (hd : IsColDiag Q δ) (h2 : ∀ i, δ (δ i) = i) (hcard : 1 < Fintype.card Q.B)
    (hδ : ∀ i, i ∈ I ↔ δ i ∈ I) (hJ : ∀ j, InJ Q F j → j ∈ I) :
    ∃ w : Q.B → ℝ, (∀ j, InJ Q F j → 0 < w j ∧ w (δ j) = w j) ∧
      ∀ y ∈ HXAP.VI Q I, HXAPC.InChamberFace Q I y (signedJsum Q F w) →
        ∃ n, Nonempty (HXAPC.ChamberPatch Q I (parabolicFan Q I) δ y n) := by
  classical
  obtain ⟨w,l,hw⟩ := exists_component_weights Q δ hd h2 I hδ
  refine ⟨w, fun j hj => hw.1 j (hJ j hj), fun y hy hp => ?_⟩
  apply incident_of_components Q F hd h2 I hδ w _ y hy
  · rwa [full_point Q F I w hJ]
  · intro D hc hn x hx hf
    have hw' (i) (hi : i ∈ D) := (hw.1 i (hc.1 hi)).1
    by_cases mono : ∀ i ∈ D, InJ Q F i
    · exact mono_incident Q F mono hw' hx hf
    obtain ⟨s,he⟩ := component_eigen Q hw hc hn
    exact mixed_component_patch Q F hn he hw' (component_contains_J Q F hcard hJ hc hn.1) mono hx hf

theorem perronFaces_parabolic (Q : CoxFactor) (F : Refl) (δ : Equiv.Perm Q.B) (I : Finset Q.B)
    (hd : IsColDiag Q δ) (h2 : ∀ i, δ (δ i) = i) (hcard : 1 < Fintype.card Q.B)
    (hδ : ∀ i, i ∈ I ↔ δ i ∈ I) (hJ : ∀ j, InJ Q F j → j ∈ I)
    (hM : ∀ x, HXAP.InM Q F δ x → x ∈ HXAP.VI Q I) :
    HXAPC.PerronFaces Q F δ I (parabolicFan Q I) := by
  obtain ⟨w,hw,hloc⟩ := perron_incident Q F δ I hd h2 hcard hδ hJ
  apply perronFaces_of_Jsum_patches Q F δ I _ w hd.2 hw
  have hp := Jsum_inM Q F δ w hd.2 (fun j hj => (hw j hj).2)
  have e := patch_germ_iff_incident Q I (parabolicFan Q I) δ (HXAPC.Msub Q F δ)
    (fun x hx => hM x ((mem_msub Q F δ x).1 hx)) ((mem_msub Q F δ _).2 hp)
  simpa only [mem_msub] using e.mpr (fun y hy => hloc y (hM y ((mem_msub Q F δ y).1 hy)))

private noncomputable abbrev E (Q : CoxFactor) := F26.epsForm Q.chi.colour

private theorem E_symm (Q : CoxFactor) (a b : Q.B →₀ ℝ) : E Q a b = E Q b a := by
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem E_simple (Q : CoxFactor) (i : Q.B) (b : Q.B →₀ ℝ) :
    E Q (simpleRoot i) b = (if Q.chi.colour i then 1 else -1) * b i := by
  classical
  simp [E,F26.epsForm,simpleRoot,Finsupp.single_apply,mul_ite,ite_mul]

private theorem E_minus (Q : CoxFactor) (a b : Q.B →₀ ℝ) : E Q (-a) b = -E Q a b := by
  simp only [E,F26.epsForm,Finsupp.neg_apply,mul_neg,neg_mul,Finset.sum_neg_distrib]

private theorem E_erase (Q : CoxFactor) {r : Q.B →₀ ℝ} {j} (hr : r j = 0) (a : Q.B →₀ ℝ) :
    E Q r (a.erase j) = E Q r a := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i; simp [hr]
  · rw [Finsupp.erase_ne h]

private theorem block_adjoint (Q : CoxFactor) {D c b v}
    (hb : IsColourBlock Q D c b) (hv : IsColourBlock Q D (!c) v)
    {a r : Q.B →₀ ℝ} (ha : a ∈ HXAP.VI Q D) (hr : r ∈ HXAP.VI Q D) :
    E Q (grp Q b a) r = - E Q a (grp Q v r) := by
  obtain ⟨x,hx⟩ := (@LinearMap.surjective_of_injective ℝ (HXAP.VI Q D) _ _ _ _
    (subsystemCoords Q D) (subsystemCoords_inj Q D)) ⟨a,ha⟩
  have ee : rootCoords Q D x = a := congrArg Subtype.val hx
  have conj : grp Q b (rootCoords Q D x) = -rootCoords Q D (grp Q v x) := by
    cases c
    · rw [coord_difference Q hv hb,coord_difference Q hv hb,map_sub,block_square Q hb,block_square Q hv,neg_sub]
    · rw [coord_difference Q hb hv,coord_difference Q hb hv,map_sub,block_square Q hb,block_square Q hv,neg_sub]
  have pair : bf Q r (grp Q v x) = bf Q (grp Q v r) x := by
    have vv := block_square Q hv (grp Q v⁻¹ r)
    rw [grp_inv_apply] at vv
    rw [pair_pull,vv.symm]
  rw [← ee,conj,E_minus]
  unfold E
  rw [rootCoords_eps_pair Q hr,rootCoords_eps_pair Q (par_vi Q hv.1 hr),pair]

private theorem coloured_simple_image (Q : CoxFactor) {D c g i} (hg : IsColourBlock Q D c g)
    (hi : i ∈ D) (hcol : Q.chi.colour i = c) : grp Q g (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [block_coord Q hg]
  by_cases hj : j ∈ colourNodes Q D c
  · have hC := (Finset.mem_filter.mp hj).2
    rw [if_pos hj,same_colour_pair Q (hC.trans hcol.symm)]
    by_cases e : j = i <;> simp [e,simpleRoot,Ne.symm] <;> norm_num
  · have ne : i ≠ j := fun e => hj (e ▸ Finset.mem_filter.mpr ⟨hi,hcol⟩)
    simp [hj,simpleRoot,ne]

private theorem block_apos (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hD : a ∈ HXAP.VI Q D)
    (hop : ∀ i, Q.chi.colour i ≠ c → 0 ≤ a i) : grp Q g a ∈ aPos Q.cs := by
  classical
  rcases (F16.mem_aPos Q.cs a).mp ha with pos | ⟨i,rfl⟩
  · have hr := root_image Q g pos.1
    rcases root_signs Q hr with hp | hn
    · exact (F16.mem_aPos Q.cs _).2 (Or.inl ⟨hr,hp⟩)
    have outside (i) (h : Q.chi.colour i ≠ c) : a i = 0 := by
      have e := hn i
      simp [Finsupp.neg_apply,block_coord Q hg,colourNodes,h] at e
      exact le_antisymm e (pos.2 i)
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hz
      exact root_ne_zero' Q pos.1 (by ext i; exact hz i)
    have hiD : i ∈ D := by by_contra h; exact hi ((mem_VI Q D a).1 hD i h)
    have hiC : Q.chi.colour i = c := by by_contra h; exact hi (outside i h)
    have pair : bf Q (simpleRoot i) a = a i := by
      have ha' : a ∈ HXAP.VI Q (colourNodes Q D c) := (mem_VI Q _ _).2 fun j hj => by
        by_cases h : j ∈ D
        · exact outside j (fun e => hj (Finset.mem_filter.mpr ⟨h,e⟩))
        · exact (mem_VI Q D a).1 hD j h
      have ii : i ∈ colourNodes Q D c := Finset.mem_filter.mpr ⟨hiD,hiC⟩
      cases c
      · exact mono_pair Q .S (I := colourNodes Q D false) (fun _ hj => (Finset.mem_filter.mp hj).2) ha' ii
      · exact mono_pair Q .SR (I := colourNodes Q D true) (fun _ hj => (Finset.mem_filter.mp hj).2) ha' ii
    have sign := root_signs Q (root_image Q (Q.cs.simple i) pos.1)
    have form : grp Q (Q.cs.simple i) a = a - (2*a i) • simpleRoot i := by
      rw [← pair]; exact F16.Glue.geometricRepresentation_simple_apply ..
    rw [form] at sign
    have support (j) (hj : i ≠ j) : a j = 0 := by
      rcases sign with p | n
      · have le := p i
        simp [simpleRoot] at le
        linarith [lt_of_le_of_ne (pos.2 i) hi.symm]
      · have le := n j
        simp [simpleRoot,hj] at le
        exact le_antisymm le (pos.2 j)
    have single : a = a i • simpleRoot i := by
      ext j
      by_cases e : i = j <;> simp [simpleRoot,e,support j]
    have norm : bf Q a a = 1 := by
      obtain ⟨w,k,ek⟩ := pos.1
      rw [← ek]
      exact (F16.Glue.geometricForm_geometricRepresentation ..).trans (by simpa [bf] using same_colour_pair Q (i:=k) rfl)
    conv_lhs at norm => arg 2; rw [single]
    rw [show bf Q (a i • simpleRoot i) a = a i * bf Q (simpleRoot i) a by simp [bf],pair] at norm
    have e : a i = 1 := by nlinarith [pos.2 i]
    rw [e,one_smul] at single
    rw [single,coloured_simple_image Q hg hiD hiC]
    exact neg_mem Q i
  · have ci : Q.chi.colour i = c := by by_contra h; have := hop i h; norm_num [simpleRoot] at this
    have hi : i ∈ D := by
      by_contra h
      have hz := (mem_VI Q D _).1 hD i h
      simp [simpleRoot] at hz
    rw [map_neg,coloured_simple_image Q hg hi ci,neg_neg]
    exact pos_mem Q i

private def BlackException (Q : CoxFactor) (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i

private theorem tau_effect (Q : CoxFactor) {D b} (hb : IsColourBlock Q D true b)
    {a z} (hz : z ∈ HXAP.VI Q D) (h : ¬BlackException Q a) :
    E Q z (F26.tauC (colouring26 Q) true a) = E Q z (grp Q b a) := by
  unfold F26.tauC
  split
  next yes =>
    obtain ⟨i,hi,ha⟩ := yes
    exact (h ⟨i,by simpa [colouring26] using hi,ha⟩).elim
  · apply Finset.sum_congr rfl
    intro i _
    change _ * z i * (grp Q (Q.chi.prod true) a i) = _
    by_cases hi : i ∈ D
    · simp [block_coord Q hb,prod_coord,colourNodes,hi]
    · simp [(mem_VI Q D z).1 hz i hi]

private theorem tau_white (Q : CoxFactor) {i : Q.B} (hi : Q.chi.colour i = false) :
    F26.tauC (colouring26 Q) true (-simpleRoot i) = -simpleRoot i := by
  unfold F26.tauC
  rw [if_pos (show ∃ j, (colouring26 Q).colour j ≠ true ∧ -simpleRoot i = -F26.simpleRoot j from
    ⟨i,by simp [colouring26,hi],rfl⟩)]

private theorem white_linear_le (Q : CoxFactor) {D b} (hb : IsColourBlock Q D true b)
    {i} (hi : Q.chi.colour i = false) {z : Q.B →₀ ℝ} (hz : ∀ j, Q.chi.colour j = true → 0 ≤ z j) :
    E Q z (grp Q b (-simpleRoot i)) ≤ E Q z (-simpleRoot i) := by
  apply Finset.sum_le_sum
  intro j _
  rw [block_coord Q hb]
  by_cases hj : j ∈ colourNodes Q D true
  · have hc := (Finset.mem_filter.mp hj).2
    have hn : j ≠ i := fun e => by simp [e,hi] at hc
    have hpos := coupling_nonneg Q j i
    simp only [coupling,if_neg hn] at hpos
    simp only [hc,if_true,ite_true,if_pos hj,Finsupp.neg_apply,one_mul]
    have form : bf Q (simpleRoot j) (-simpleRoot i) = -bf Q (simpleRoot j) (simpleRoot i) := by simp [bf]
    rw [form]
    nlinarith [mul_nonneg (hz j hc) hpos]
  · rw [if_neg hj,sub_zero]

private def OtherNonneg (Q : CoxFactor) (c : Bool) (a : Q.B →₀ ℝ) : Prop := ∀ i, Q.chi.colour i ≠ c → 0 ≤ a i

private theorem unchanged_other (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {a} (ha : OtherNonneg Q c a) : OtherNonneg Q c (grp Q g a) := by
  intro i hi
  simpa [block_coord Q hg,colourNodes,hi] using ha i hi

private theorem block_pair_test (Q : CoxFactor) {D c b} (hb : IsColourBlock Q D true b)
    {a z : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hz : z ∈ aPos Q.cs) (aD : a ∈ HXAP.VI Q D) (zD : z ∈ HXAP.VI Q D)
    (aN : OtherNonneg Q c a) (zN : OtherNonneg Q c z) :
    Compat Q.chi a z ↔ a ≠ z ∧ E Q a (grp Q b z) ≤ 0 ∧ E Q z (grp Q b a) ≤ 0 := by
  rw [F49.C1Api.compat_iff_fzDC Q.cs Q.chi (colouring26 Q) rfl a ha z hz]
  simp only [F26.fzDC, max_eq_right_iff, max_le_iff]
  change ((E Q a (F26.tauC (colouring26 Q) true z) ≤ 0 ∧ E Q (F26.tauC (colouring26 Q) true a) z ≤ 0) ∧ a ≠ z) ↔ _
  rw [E_symm Q (F26.tauC (colouring26 Q) true a) z]
  have rule {x y} (xD : x ∈ HXAP.VI Q D) (xN : OtherNonneg Q c x) (yN : OtherNonneg Q c y) :
      E Q x (grp Q b y) ≤ E Q x (F26.tauC (colouring26 Q) true y) ∧
      (E Q x (F26.tauC (colouring26 Q) true y) = E Q x (grp Q b y) ∨
       E Q x (F26.tauC (colouring26 Q) true y) = E Q y (grp Q b x)) := by
    by_cases he : BlackException Q y
    · obtain ⟨i,hi,rfl⟩ := he
      have hc : c = false := by
        cases c
        · rfl
        · have := yN i (by simp [hi]); norm_num [simpleRoot] at this
      rw [tau_white Q hi]
      refine ⟨white_linear_le Q hb hi (fun j hj => xN j (by simp [hc,hj])), Or.inr ?_⟩
      rw [E_symm Q x,E_minus,E_simple,E_minus,E_simple,block_coord Q hb]
      simp [colourNodes,hi]
    · rw [tau_effect Q hb xD he]
      exact ⟨le_rfl, Or.inl rfl⟩
  obtain ⟨l,e⟩ := rule aD aN zN
  obtain ⟨l',e'⟩ := rule zD zN aN
  change ((_ ≤ 0 ∧ _ ≤ 0) ∧ a ≠ z) ↔ _
  constructor
  · rintro ⟨⟨h,h'⟩,hn⟩; exact ⟨hn,l.trans h,l'.trans h'⟩
  · rintro ⟨hn,h,h'⟩
    exact ⟨⟨e.elim (fun eq => eq.symm ▸ h) (fun eq => eq.symm ▸ h'),
      e'.elim (fun eq => eq.symm ▸ h') (fun eq => eq.symm ▸ h)⟩,hn⟩

private theorem compat_block (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {a z : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hz : z ∈ aPos Q.cs) (aD : a ∈ HXAP.VI Q D) (zD : z ∈ HXAP.VI Q D)
    (aN : OtherNonneg Q c a) (zN : OtherNonneg Q c z) (h : Compat Q.chi a z) :
    Compat Q.chi (grp Q g a) (grp Q g z) := by
  obtain ⟨b,hb⟩ := block_exists Q D true
  have form {x y} (xD : x ∈ HXAP.VI Q D) (yD : y ∈ HXAP.VI Q D) :
      E Q (grp Q g x) (grp Q b (grp Q g y)) = E Q y (grp Q b x) := by
    cases c
    · rw [block_adjoint Q hg hb xD (par_vi Q hb.1 (par_vi Q hg.1 yD)),block_square Q hb,
        E_symm Q x,block_adjoint Q hg hb yD xD,neg_neg]
    · have eq (t : Q.B →₀ ℝ) : grp Q b t = grp Q g t := (hb.2 t).trans (hg.2 t).symm
      rw [eq,block_square Q hg,eq,E_symm]
  obtain ⟨hn,le,le'⟩ := (block_pair_test Q hb ha hz aD zD aN zN).1 h
  apply (block_pair_test Q hb (block_apos Q hg ha aD aN) (block_apos Q hg hz zD zN)
    (par_vi Q hg.1 aD) (par_vi Q hg.1 zD) (unchanged_other Q hg aN) (unchanged_other Q hg zN)).2
  refine ⟨fun he => hn (by simpa only [block_square Q hg] using congrArg (grp Q g) he), ?_, ?_⟩
  · rwa [form aD zD]
  · rwa [form zD aD]

private theorem sv_vi (Q : CoxFactor) {D T} (hT : T ∈ supportedFaces Q D) {a} (ha : a ∈ T) :
    a ∈ HXAP.VI Q D := rootCone_vi Q hT (Submodule.subset_span ha)

private theorem sv_support (Q : CoxFactor) {D a} (ha : a ∈ HXAP.VI Q D) : a.support ⊆ D :=
  fun j hj => by by_contra hn; exact Finsupp.mem_support_iff.mp hj ((mem_VI Q D a).1 ha j hn)

private theorem subset_supported (Q : CoxFactor) {D T U} (hT : T ∈ supportedFaces Q D) (sub : U ⊆ T) :
    U ∈ supportedFaces Q D := by
  classical
  refine ⟨?_, fun a ha => hT.2 a (sub ha)⟩
  simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨fun _ ha => face_apos Q hT.1 (sub ha),fun _ ha _ hb => face_compat Q hT.1 (sub ha) (sub hb)⟩

private theorem rotated_face (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g)
    {T} (hT : T ∈ supportedFaces Q D) (hn : ∀ a ∈ T, OtherNonneg Q c a) :
    T.image (grp Q g) ∈ supportedFaces Q D := by
  classical
  refine ⟨?_, ?_⟩
  · simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      exact block_apos Q hg (face_apos Q hT.1 hz) (sv_vi Q hT hz) (hn _ hz)
    · intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      exact compat_block Q hg (face_apos Q hT.1 hx) (face_apos Q hT.1 hy) (sv_vi Q hT hx) (sv_vi Q hT hy)
        (hn _ hx) (hn _ hy) (face_compat Q hT.1 hx hy (fun he => ne (congrArg (grp Q g) he)))
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact sv_support Q (par_vi Q hg.1 (sv_vi Q hT hz))

open Classical in
private theorem prune_other (Q : CoxFactor) {D T c} (hT : T ∈ supportedFaces Q D) {x} (hx : x ∈ rootCone Q T)
    (hn : OtherNonneg Q c x) : x ∈ rootCone Q (T.filter (OtherNonneg Q c)) := by
  classical
  obtain ⟨f,_,ef⟩ := Submodule.mem_span_finset.mp hx
  rw [← ef]
  apply Submodule.sum_mem
  intro a ha
  by_cases h : OtherNonneg Q c a
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_filter.mpr ⟨ha,h⟩))
  · obtain ⟨j,hj,hneg⟩ : ∃ j, Q.chi.colour j ≠ c ∧ a j < 0 := by
      unfold OtherNonneg at h
      push Not at h
      exact h
    have sign := (orbit_sign Q hT.1 0 j).resolve_left fun H => hneg.not_ge (H _ ha)
    have sum := DFunLike.congr_fun ef j
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,NNReal.smul_def,smul_eq_mul] at sum
    have z := Finset.sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (sign b hb)
    have eq := (Finset.sum_eq_zero_iff_of_nonpos (fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (sign b hb))).1
      (le_antisymm z (sum ▸ hn j hj)) a ha
    have f0 : f a = 0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right hneg.ne
    simp [f0]

private theorem cone_image (Q : CoxFactor) (g : Q.G) {T x} (hx : x ∈ rootCone Q T) :
    grp Q g x ∈ rootCone Q (T.image (grp Q g)) := by
  classical
  obtain ⟨f,_,ef⟩ := Submodule.mem_span_finset.mp hx
  rw [← ef,map_sum]
  apply Submodule.sum_mem
  intro a ha
  change grp Q g ((f a : ℝ) • a) ∈ _
  rw [map_smul]
  exact Submodule.smul_mem _ (f a) (Submodule.subset_span (Finset.mem_image_of_mem _ ha))

private def InOneCone (Q : CoxFactor) (D : Finset Q.B) (X : Set (Q.B →₀ ℝ)) : Prop :=
  ∃ T ∈ supportedFaces Q D, ∀ x ∈ X, x ∈ rootCone Q T

private def RootSignsAgree (Q : CoxFactor) (D : Finset Q.B) (X : Set (Q.B →₀ ℝ)) : Prop :=
  (∀ x ∈ X, x ∈ HXAP.VI Q D) ∧ ∀ r ∈ roots Q.cs, r ∈ HXAP.VI Q D →
    (∀ x ∈ X, 0 ≤ E Q r x) ∨ (∀ x ∈ X, E Q r x ≤ 0)

private theorem signs_image (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g) {X}
    (hX : RootSignsAgree Q D X) : RootSignsAgree Q D (grp Q g '' X) := by
  obtain ⟨v,hv⟩ := block_exists Q D (!c)
  refine ⟨?_,fun r hr hD => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact par_vi Q hg.1 (hX.1 _ hx)
  have e {x} (hx : x ∈ X) : E Q r (grp Q g x) = -E Q (grp Q v r) x := by
    rw [E_symm,block_adjoint Q hg hv (hX.1 _ hx) hD,E_symm Q x]
  rcases hX.2 _ (root_image Q v hr) (par_vi Q hv.1 hD) with p | n
  · exact Or.inr (by rintro _ ⟨x,hx,rfl⟩; rw [e hx]; exact neg_nonpos.mpr (p _ hx))
  · exact Or.inl (by rintro _ ⟨x,hx,rfl⟩; rw [e hx]; exact neg_nonneg.mpr (n _ hx))

private theorem cone_undo (Q : CoxFactor) {D c g} (hg : IsColourBlock Q D c g) {X : Set (Q.B →₀ ℝ)}
    (hn : ∀ x ∈ X, OtherNonneg Q c x) (hold : InOneCone Q D (grp Q g '' X)) : InOneCone Q D X := by
  classical
  obtain ⟨T,hT,ht⟩ := hold
  let U := T.filter (OtherNonneg Q c)
  have hU := subset_supported Q hT (show U ⊆ T from Finset.filter_subset ..)
  refine ⟨_,rotated_face Q hg hU (fun _ hu => (Finset.mem_filter.mp hu).2),fun x hx => ?_⟩
  have h := cone_image Q g (prune_other Q hT (ht _ ⟨x,hx,rfl⟩) (unchanged_other Q hg (hn _ hx)))
  rwa [block_square Q hg] at h

private theorem negative_simple_extension (Q : CoxFactor) {D : Finset Q.B} {j} (hj : j ∈ D) {T}
    (hT : T ∈ supportedFaces Q (D.erase j)) : insert (-simpleRoot j) T ∈ supportedFaces Q D := by
  classical
  have comp {a} (ha : a ∈ T) : Compat Q.chi (-simpleRoot j) a :=
    (F49.C1Api.compat_neg_simple Q.cs Q.chi j _ (face_apos Q hT.1 ha)).2
      ((mem_VI Q _ a).1 (sv_vi Q hT ha) j (by simp))
  refine ⟨?_,?_⟩
  · simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact neg_mem Q j
      · exact face_apos Q hT.1 ha
    · intro a ha b hb hn
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hn rfl).elim
      · exact comp hb
      · exact ((F49.C1Api.compat_c1 Q.cs Q.chi).1 _ (face_apos Q hT.1 ha) _ (neg_mem Q j)).2 (comp ha)
      · exact face_compat Q hT.1 ha hb hn
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact sv_support Q ((HXAP.VI Q D).neg_mem (simple_in_VI Q hj))
    · exact (hT.2 _ ha).trans (Finset.erase_subset ..)

private theorem pop_negative (Q : CoxFactor) {D : Finset Q.B} {X} (hs : RootSignsAgree Q D X) {j : Q.B}
    (hj : j ∈ D) (neg : ∃ x ∈ X, x j < 0)
    (ih : ∀ Y, RootSignsAgree Q (D.erase j) Y → InOneCone Q (D.erase j) Y) : InOneCone Q D X := by
  classical
  have signs := hs.2 _ (simple_pos Q j).1 (simple_in_VI Q hj)
  obtain ⟨x,hx,hneg⟩ := neg
  have le (z) (hz : z ∈ X) : z j ≤ 0 := by
    rcases signs with p | n
    · have ex := p _ hx; have ez := p _ hz
      rw [E_simple] at ex ez
      cases hc : Q.chi.colour j <;> simp [hc] at ex ez <;> linarith
    · have ex := n _ hx; have ez := n _ hz
      rw [E_simple] at ex ez
      cases hc : Q.chi.colour j <;> simp [hc] at ex ez <;> linarith
  let Y := (fun a : Q.B →₀ ℝ => a.erase j) '' X
  have hY : RootSignsAgree Q (D.erase j) Y := by
    refine ⟨?_,fun r hr hD => ?_⟩
    · rintro _ ⟨a,ha,rfl⟩
      apply (mem_VI Q _ _).2
      intro k hk
      by_cases e : k = j
      · subst k; simp
      · rw [Finsupp.erase_ne e]
        exact (mem_VI Q D a).1 (hs.1 a ha) k (fun h => hk (Finset.mem_erase.mpr ⟨e,h⟩))
    have ze := (mem_VI Q _ _).1 hD j (by simp)
    rcases hs.2 r hr (vi_mono Q (Finset.erase_subset ..) hD) with p | n
    · exact Or.inl (by rintro _ ⟨a,ha,rfl⟩; rw [E_erase Q ze]; exact p _ ha)
    · exact Or.inr (by rintro _ ⟨a,ha,rfl⟩; rw [E_erase Q ze]; exact n _ ha)
  obtain ⟨T,hT,ht⟩ := ih Y hY
  refine ⟨_,negative_simple_extension Q hj hT,fun z hz => ?_⟩
  let K := rootCone Q (insert (-simpleRoot j) T)
  have e : z = z.erase j + (-z j) • (-simpleRoot j) := by
    ext i
    by_cases h : i = j <;> simp [h,Ne.symm,simpleRoot]
  rw [e]
  apply K.add_mem
  · have sub : rootCone Q T ≤ K := by
      apply Submodule.span_mono
      intro t ht
      exact Finset.mem_insert_of_mem ht
    exact sub (ht _ ⟨z,hz,rfl⟩)
  · exact K.smul_mem (⟨-z j,neg_nonneg.mpr (le _ hz)⟩ : ℝ≥0) (Submodule.subset_span (Finset.mem_insert_self ..))

private noncomputable def height (Q : CoxFactor) (D : Finset Q.B) (ρ x : Q.B →₀ ℝ) :=
  ∑ i ∈ D, ρ i * x i

private theorem lowering_block (Q : CoxFactor) (D : Finset Q.B) :
    ∃ ρ : Q.B →₀ ℝ, ∀ x ∈ HXAP.VI Q D, IsNonneg x → x ≠ 0 →
      ∃ c g, IsColourBlock Q D c g ∧ height Q D ρ (grp Q g x) < height Q D ρ x := by
  classical
  let ρ := ∑ i : ↥D, dual Q D i
  have hρ : ρ ∈ HXAP.VI Q D := Submodule.sum_mem _ (fun i _ => dual_mem Q i)
  have pair (i) (hi : i ∈ D) : 2 * bf Q (simpleRoot i) ρ = 1 := by
    simp only [ρ,bf,map_sum,Finset.mul_sum]
    have eq (j : ↥D) : 2 * ((CoxeterMatrix.geometricForm Q.M) (simpleRoot i)) (dual Q D j) = if (⟨i,hi⟩ : ↥D) = j then 1 else 0 := by
      by_cases h : i = j.val
      · simpa [bf,h,show (⟨i,hi⟩ : ↥D) = j from Subtype.ext h] using dual_pair Q j hi
      · simpa [bf,h,show (⟨i,hi⟩ : ↥D) ≠ j from fun e => h (congrArg Subtype.val e)] using dual_pair Q j hi
    simp [eq]
  refine ⟨ρ,fun x hx hn hnz => ?_⟩
  have dot : 0 < 2 * bf Q ρ x := by
    rw [bf_comm,root_expansion Q x]
    simp only [bf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    have e (i) : 2 * (x i * ((CoxeterMatrix.geometricForm Q.M) (simpleRoot i)) ρ) = x i := by
      by_cases hi : i ∈ D
      · have h := pair i hi; unfold bf at h; linear_combination x i * h
      · simp [(mem_VI Q D x).1 hx i hi]
    simp only [e]
    apply Finset.sum_pos' (fun i _ => hn i)
    by_contra! hz
    exact hnz (by ext i; exact le_antisymm (hz i (Finset.mem_univ _)) (hn i))
  have expansion : ∑ i ∈ D, ρ i * (2 * bf Q (simpleRoot i) x) = 2 * bf Q ρ x := by
    conv_rhs => arg 2; arg 2; rw [root_expansion Q ρ]
    simp only [bf,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => by rw [(mem_VI Q D ρ).1 hρ i hi]; ring)]
    apply Finset.sum_congr rfl; intro i _; ring
  obtain ⟨b,hb⟩ := block_exists Q D true
  obtain ⟨v,hv⟩ := block_exists Q D false
  have tot : (height Q D ρ x - height Q D ρ (grp Q b x)) + (height Q D ρ x - height Q D ρ (grp Q v x)) = 2 * bf Q ρ x := by
    rw [← expansion]
    unfold height
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [block_coord Q hb,block_coord Q hv]
    cases h : Q.chi.colour i <;> simp [colourNodes,hi,h] <;> ring
  by_cases h : height Q D ρ (grp Q b x) < height Q D ρ x
  · exact ⟨true,b,hb,h⟩
  · exact ⟨false,v,hv,by linarith⟩

theorem chamber_refinement_on (Q : CoxFactor) (D : Finset Q.B) (X : Set (Q.B →₀ ℝ))
    (hX : RootSignsAgree Q D X) : InOneCone Q D X := by
  classical
  induction D using Finset.strongInductionOn generalizing X with
  | _ D ih =>
    by_contra bad
    obtain ⟨x,hx,hn⟩ : ∃ x ∈ X, x ≠ 0 := by
      by_contra! h
      exact bad ⟨∅,by simp [supportedFaces,gammaC],fun z hz => h z hz ▸ Submodule.zero_mem _⟩
    obtain ⟨ρ,lower⟩ := lowering_block Q D
    let H := F16.parabolic Q.cs (D : Set Q.B)
    let := Fintype.ofFinite H
    let C := (Finset.univ : Finset H).filter fun g =>
      RootSignsAgree Q D (grp Q g.val '' X) ∧ ¬InOneCone Q D (grp Q g.val '' X)
    have one : (1 : H) ∈ C := by
      have eq : grp Q 1 '' X = X := by simpa [grp] using Set.image_id (s := X)
      simpa [C,eq] using And.intro hX bad
    obtain ⟨g,hg,minimal⟩ := Finset.exists_min_image C (fun g => height Q D ρ (grp Q g.val x)) ⟨1,one⟩
    obtain ⟨agree,fail⟩ := (Finset.mem_filter.mp hg).2
    have pos (z) (hz : z ∈ grp Q g.val '' X) : IsNonneg z := by
      intro j
      by_contra! hn
      have hj : j ∈ D := by by_contra h; have := (mem_VI Q D _).1 (agree.1 z hz) j h; linarith
      exact fail (pop_negative Q agree hj ⟨z,hz,hn⟩ (fun Y hy => ih _ (Finset.erase_ssubset hj) Y hy))
    have gx : grp Q g.val x ∈ grp Q g.val '' X := ⟨x,hx,rfl⟩
    have nz : grp Q g.val x ≠ 0 := by
      intro eq
      apply hn
      simpa only [map_zero,show grp Q g.val⁻¹ (grp Q g.val x) = x by simpa using grp_inv_apply Q g.val⁻¹ x] using congrArg (grp Q g.val⁻¹) eq
    obtain ⟨c,k,hk,less⟩ := lower _ (agree.1 _ gx) (pos _ gx) nz
    let kg : H := ⟨k*g.val,H.mul_mem hk.1 g.property⟩
    have eq : grp Q kg.val '' X = grp Q k '' (grp Q g.val '' X) := by
      rw [Set.image_image]
      exact congrArg (fun f : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) => f '' X) (funext fun a => F16.Glue.geometricRepresentation_mul_apply Q.cs k g.val a)
    have member : kg ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [eq]
      exact ⟨signs_image Q hk agree,fun h => fail (cone_undo Q hk (fun z hz i _ => pos z hz i) h)⟩
    exact less.not_ge (by simpa only [kg,grp,F16.Glue.geometricRepresentation_mul_apply] using minimal kg member)

private theorem chamber_signs_agree (Q : CoxFactor) (g : Q.G) :
    RootSignsAgree Q Finset.univ {a | InWeightChamber Q g a} := by
  refine ⟨fun a _ => (mem_VI Q _ _).2 (by simp),fun r hr hD => ?_⟩
  have eq (a) : E Q r a = 2 * bf Q (grp Q g (grp Q g⁻¹ r)) (lam Q a) := by
    rw [grp_inv_apply,E_symm]
    have he : rootCoords Q Finset.univ (lam Q a) = a := by
      ext i
      have hs := signed_coord Q a i
      rw [rootCoords_apply,ite_eq_left (Finset.mem_univ _),bf_comm]
      cases hi : Q.chi.colour i <;> simp [hi] at hs ⊢ <;> linarith
    exact (congrArg (fun z => E Q z r) he).symm.trans (rootCoords_eps_pair Q hD)
  rcases root_signs Q (root_image Q g⁻¹ hr) with p | n
  · exact Or.inl (fun a ha => eq a ▸ mul_nonneg (by norm_num) (chamber_pair_nonneg Q ha _ p))
  · refine Or.inr fun a ha => ?_
    have hp := chamber_pair_nonneg Q ha _ n
    rw [map_neg] at hp
    rw [eq]
    simp only [bf,map_neg,LinearMap.neg_apply,neg_nonneg] at hp
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp

theorem chamber_class_exists (Q : CoxFactor) :
    ∃ cls : Q.G → Finset (Q.B →₀ ℝ), (∀ w, cls w ∈ gammaC Q.chi) ∧
      ∀ w a, InWeightChamber Q w a → a ∈ rootCone Q (cls w) := by
  classical
  have H (w : Q.G) := chamber_refinement_on Q _ _ (chamber_signs_agree Q w)
  choose cls mem hold using H
  exact ⟨cls,fun w => (mem w).1,hold⟩

private theorem global_eigen (Q : CoxFactor) : ∃ w : Q.B → ℝ, ∃ s : ℝ,
    (∀ i, 0 < w i) ∧ ∀ i, ∑ j, coupling Q i j * w j = s * w i := by
  classical
  have diag : IsColDiag Q (1 : Equiv.Perm Q.B) := ⟨fun _ _ => rfl,fun _ => rfl⟩
  obtain ⟨w,l,hw⟩ := exists_component_weights Q 1 diag (fun _ => rfl) Finset.univ (by simp)
  obtain ⟨i₀⟩ := Q.irr.2.nonempty
  have same {i j} (e : (coxeterGraph Q.M).Adj i j) : l i = l j :=
    hw.2.2 i (Finset.mem_univ _) j (Finset.mem_univ _) (by simpa [coupling,e.ne] using adj_nonorth Q e)
  have eq {i j} (p : (coxeterGraph Q.M).Walk i j) : l i = l j := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact (same e).trans ih
  refine ⟨w,l i₀,fun i => (hw.1 i (Finset.mem_univ _)).1,fun i => ?_⟩
  obtain ⟨path⟩ := Q.irr.2.preconnected i i₀
  simpa only [eq path] using hw.2.1 i (Finset.mem_univ _)

private theorem global_block (Q : CoxFactor) (c : Bool) :
    IsColourBlock Q Finset.univ c (Q.chi.prod c) := by
  obtain ⟨g,hg⟩ := block_exists Q Finset.univ c
  refine ⟨by rw [Finset.coe_univ,parabolic_univ]; trivial,fun x => ?_⟩
  rw [← hg.2]
  ext j
  simp [prod_coord,block_coord Q hg,colourNodes]

private theorem planesign (Q : CoxFactor) {w : Q.B → ℝ} {s : ℝ} (hw : ∀ i, 0 < w i)
    (he : ∀ i, ∑ j, coupling Q i j * w j = s * w i) {a} (ha : a ∈ aPos Q.cs) :
    ∃ z ∈ PerronPlane Q Finset.univ w, ∀ r ∈ roots Q.cs,
      (0 < E Q r a → 0 < E Q r z) ∧ (E Q r a < 0 → E Q r z < 0) := by
  classical
  let P (a : Q.B →₀ ℝ) := ∃ z ∈ PerronPlane Q Finset.univ w, ∀ r ∈ roots Q.cs,
      (0 < E Q r a → 0 < E Q r z) ∧ (E Q r a < 0 → E Q r z < 0)
  have minus {v} (h : P v) : P (-v) := by
    obtain ⟨z,hz,hr⟩ := h
    refine ⟨-z,Submodule.neg_mem _ hz,fun r h => ?_⟩
    have en (x : Q.B →₀ ℝ) : E Q r (-x) = -E Q r x := by rw [E_symm,E_minus,E_symm Q x]
    simpa only [en,Left.neg_pos_iff,Left.neg_neg_iff,and_comm] using hr r h
  have simple (i : Q.B) : P (simpleRoot i) := by
    let c := Q.chi.colour i
    let z := colourSum Q Finset.univ c w
    have coord (j) : z j = if Q.chi.colour j = c then w j else 0 := by
      simp only [z,colourSum,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
      simp [simpleRoot,Finsupp.single_apply,mul_ite]
    have nz {r : Q.B →₀ ℝ} (hn : IsNonneg r) (hi : 0 < r i) :
        0 < ∑ j ∈ colourNodes Q Finset.univ c, r j * w j :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hn j) (hw j).le)
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,mul_pos hi (hw i)⟩
    have formula (r : Q.B →₀ ℝ) : E Q r z =
        (if c then (1 : ℝ) else -1) * ∑ j ∈ colourNodes Q Finset.univ c, r j * w j := by
      rw [Finset.mul_sum]
      simp only [E,F26.epsForm,colourNodes,Finset.sum_filter,coord]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : Q.chi.colour j = c <;> simp [h] <;> ring
    refine ⟨z,Submodule.subset_span ⟨c,rfl⟩,fun r hr => ?_⟩
    rw [E_symm Q r (simpleRoot i),E_simple,formula]
    change (0 < (if c then 1 else -1)*r i → 0 < (if c then 1 else -1)*_) ∧
      ((if c then 1 else -1)*r i < 0 → (if c then 1 else -1)*_ < 0)
    rcases root_signs Q hr with pos | neg
    · have ge : 0 ≤ r i := pos i
      cases e : c <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,neg_pos,neg_lt_zero]
      all_goals constructor <;> intro h <;> first | simpa only [e] using nz pos h | exact (ge.not_gt h).elim
    · have ge : r i ≤ 0 := neg_nonneg.mp (neg i)
      have hlt (h : r i < 0) : ∑ j ∈ colourNodes Q Finset.univ c, r j * w j < 0 := by
        have hn := nz neg (neg_pos.mpr h)
        simpa only [Finsupp.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_pos] using hn
      cases e : c <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,neg_pos,neg_lt_zero]
      all_goals constructor <;> intro h <;> first | simpa only [e] using hlt h | exact (ge.not_gt h).elim
  have mem (x : Q.B →₀ ℝ) : x ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
  have block {a} (c : Bool) (h : P a) : P (colMap Q c a) := by
    obtain ⟨z,hz,sign⟩ := h
    refine ⟨colMap Q c z,word_plane Q (fun j _ => he j) (Submonoid.subset_closure ⟨c,global_block Q c⟩) hz,fun r hr => ?_⟩
    have e (x : Q.B →₀ ℝ) : E Q r (colMap Q c x) = -E Q (colMap Q (!c) r) x := by
      rw [E_symm,block_adjoint Q (global_block Q c) (global_block Q (!c)) (mem x) (mem r),E_symm Q x]
    simp only [e,neg_pos,neg_lt_zero]
    exact ⟨(sign _ (root_image Q _ hr)).2,(sign _ (root_image Q _ hr)).1⟩
  obtain ⟨k,i,eq⟩ := F49.C1Api.iterate_neg Q.cs Q.chi a ha
  have walk {a : Q.B →₀ ℝ} {k : ℕ} (h : P ((Rphi Q.chi)^[k] a)) : P a := by
    induction k generalizing a with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      have next := ih h
      rcases rot_cases Q a with ⟨j,_,e,_⟩ | ⟨j,_,e,_⟩ | e
      · exact e ▸ simple j
      · exact e ▸ minus (simple j)
      · rw [e] at next
        have back := block false (block true next)
        simpa only [colMap,block_square Q (global_block Q true),block_square Q (global_block Q false)] using back
  exact walk (k := k) (eq ▸ minus (simple i))

private theorem plane_coordinates (Q : CoxFactor) {z w} (hz : z ∈ PerronPlane Q Finset.univ w) :
    ∃ b v : ℝ, ∀ i, z i = (if Q.chi.colour i then b else v) * w i := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,rfl⟩ := hx
    refine ⟨if c then 1 else 0,if c then 0 else 1,fun i => ?_⟩
    simp only [colourSum,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    simp [simpleRoot,Finsupp.single_apply,mul_ite]
    cases c <;> cases Q.chi.colour i <;> simp
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,v,eb⟩ := hx; obtain ⟨d,u,eu⟩ := hy
    exact ⟨b+d,v+u,fun i => by simp only [Finsupp.add_apply,eb,eu]; cases Q.chi.colour i <;> simp [add_mul]⟩
  | smul t _ _ hx =>
    obtain ⟨b,v,eb⟩ := hx
    exact ⟨t*b,t*v,fun i => by simp only [Finsupp.smul_apply,smul_eq_mul,eb]; cases Q.chi.colour i <;> simp [mul_assoc]⟩

private def mass (Q : CoxFactor) (w : Q.B → ℝ) (c : Bool) (r : Q.B →₀ ℝ) :=
  ∑ i ∈ colourNodes Q Finset.univ c, r i * w i

/-- All label rays have an order, common to every positive root, in which
positive evaluations precede negative evaluations (zeros may occur anywhere). -/
private theorem label_order_weights (Q : CoxFactor) :
    ∃ w : Q.B → ℝ, (∀ i, 0 < w i) ∧ ∃ t : (Q.B →₀ ℝ) → ℝ, ∀ r, IsPosRoot Q r →
      0 < mass Q w true r + mass Q w false r ∧ ∀ a ∈ aPos Q.cs,
      let k := mass Q w true r / (mass Q w true r + mass Q w false r)
      (0 < E Q r a → t a < k) ∧ (E Q r a < 0 → k < t a) := by
  classical
  obtain ⟨w,s,hw,he⟩ := global_eigen Q
  have tot {r} (hr : IsPosRoot Q r) : 0 < mass Q w true r + mass Q w false r := by
    have eq : mass Q w true r + mass Q w false r = ∑ i, r i*w i := by
      simp only [mass,colourNodes,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; cases Q.chi.colour i <;> simp
    rw [eq]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hr.2 i) (hw i).le)
    by_contra! hn
    exact root_ne_zero' Q hr.1 (by ext i; have h := hn i (Finset.mem_univ _); exact le_antisymm (le_of_not_gt fun pos => (mul_pos pos (hw i)).not_ge h) (hr.2 i))
  let cut (r : Q.B →₀ ℝ) := mass Q w true r / (mass Q w true r + mass Q w false r)
  have bounds {r} (hr : IsPosRoot Q r) : 0 ≤ cut r ∧ cut r ≤ 1 := by
    have nn (c) : 0 ≤ mass Q w c r := Finset.sum_nonneg fun i _ => mul_nonneg (hr.2 i) (hw i).le
    exact ⟨div_nonneg (nn _) (tot hr).le,(div_le_one (tot hr)).2 (by linarith [nn false])⟩
  have each (a : Q.B →₀ ℝ) : ∃ t : ℝ, ∀ r, IsPosRoot Q r → a ∈ aPos Q.cs →
      (0 < E Q r a → t < cut r) ∧ (E Q r a < 0 → cut r < t) := by
    by_cases ha : a ∈ aPos Q.cs
    swap
    · exact ⟨0,fun _ _ h => (ha h).elim⟩
    by_cases hp : ∀ r, IsPosRoot Q r → 0 ≤ E Q r a
    · exact ⟨-1,fun r hr _ => ⟨fun _ => by linarith [(bounds hr).1],fun hn => ((hp r hr).not_gt hn).elim⟩⟩
    by_cases hn : ∀ r, IsPosRoot Q r → E Q r a ≤ 0
    · exact ⟨2,fun r hr _ => ⟨fun h => ((hn r hr).not_gt h).elim,fun _ => by linarith [(bounds hr).2]⟩⟩
    obtain ⟨z,hz,sign⟩ := planesign Q hw he ha
    obtain ⟨b,v,ec⟩ := plane_coordinates Q hz
    have f (r) : E Q r z = b * mass Q w true r - v * mass Q w false r := by
      simp only [E,F26.epsForm,mass,colourNodes,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [ec]
      cases Q.chi.colour i <;> simp <;> ring
    have has (c : Bool) : ∃ i, Q.chi.colour i = c ∧ 0 < a i := by
      by_contra! h
      rcases (F16.mem_aPos Q.cs _).1 ha with pos | ⟨i,ea⟩
      · have e (j) (hj : Q.chi.colour j = c) := le_antisymm (h j hj) (pos.2 j)
        have le (r) (hr : IsPosRoot Q r) : 0 ≤ ∑ j, r j*a j := Finset.sum_nonneg fun j _ => mul_nonneg (hr.2 j) (pos.2 j)
        have eq (r) : E Q r a = (if c then (-1 : ℝ) else 1) * ∑ j, r j*a j := by
          simp only [E,F26.epsForm,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hcol : Q.chi.colour j = c <;> cases ec : c <;> cases ej : Q.chi.colour j <;> simp_all
        cases ec : c
        · exact hp fun r hr => by simpa [eq r,ec] using le r hr
        · exact hn fun r hr => by rw [eq]; simpa [ec] using le r hr
      · subst a
        cases ec : Q.chi.colour i
        · exact hp fun r hr => by rw [E_symm,E_minus,E_simple]; simpa [ec] using hr.2 i
        · exact hn fun r hr => by rw [E_symm,E_minus,E_simple]; simpa [ec] using hr.2 i
    have coef (c : Bool) : 0 < (if c then b else v) := by
      obtain ⟨i,hi,hpos⟩ := has c
      have h := sign (simpleRoot i) (simple_pos Q i).1
      rw [E_simple,E_simple,ec i,hi] at h
      cases c <;> simp at h ⊢
      · exact pos_of_mul_pos_left (h.2 hpos) (hw i).le
      · exact pos_of_mul_pos_left (h.1 hpos) (hw i).le
    have bv : 0 < b+v := add_pos (by simpa using coef true) (by simpa using coef false)
    refine ⟨v/(b+v),fun r hr _ => ?_⟩
    have h := sign r hr.1
    rw [f] at h
    constructor
    · intro p
      apply (div_lt_div_iff₀ bv (tot hr)).2
      nlinarith only [h.1 p]
    · intro n
      apply (div_lt_div_iff₀ (tot hr) bv).2
      nlinarith only [h.2 n]
  choose t ht using each
  exact ⟨w,hw,t,fun r hr => ⟨tot hr,fun a ha => ht a r hr ha⟩⟩

theorem label_order (Q : CoxFactor) :
    ∃ t : (Q.B →₀ ℝ) → ℝ, ∀ r, IsPosRoot Q r → ∃ k : ℝ, ∀ a ∈ aPos Q.cs,
      (0 < E Q r a → t a < k) ∧ (E Q r a < 0 → k < t a) := by
  obtain ⟨w,_,t,ht⟩ := label_order_weights Q
  exact ⟨t,fun r hr => ⟨_,(ht r hr).2⟩⟩

noncomputable def chamberClass (Q : CoxFactor) : Q.G → Finset (Q.B →₀ ℝ) :=
  Classical.choose (chamber_class_exists Q)

private theorem class_mem (Q : CoxFactor) (g : Q.G) : chamberClass Q g ∈ gammaC Q.chi :=
  (Classical.choose_spec (chamber_class_exists Q)).1 g

private theorem class_holds (Q : CoxFactor) {g a} (ha : InWeightChamber Q g a) :
    a ∈ rootCone Q (chamberClass Q g) := (Classical.choose_spec (chamber_class_exists Q)).2 _ _ ha

private def Inverted (Q : CoxFactor) (g : Q.G) (r : Q.B →₀ ℝ) := IsNonneg (-grp Q g⁻¹ r)

private theorem sign_exclusive (Q : CoxFactor) {r} (hr : r ∈ roots Q.cs) :
    ¬ (IsNonneg r ∧ IsNonneg (-r)) := fun ⟨p,n⟩ =>
  root_ne_zero' Q hr (by ext i; exact le_antisymm (neg_nonneg.mp (n i)) (p i))

private theorem pos_simple_reflect (Q : CoxFactor) {r i} (hr : IsPosRoot Q r) (h : r ≠ simpleRoot i) :
    IsPosRoot Q (grp Q (Q.cs.simple i) r) := by
  have mem := root_image Q (Q.cs.simple i) hr.1
  refine ⟨mem,(root_signs Q mem).resolve_right ?_⟩
  intro n
  have all0 (j) (hji : i ≠ j) : r j = 0 := by
    have hle := n j
    rw [show grp Q (Q.cs.simple i) r = r - (2 * bf Q (simpleRoot i) r) • simpleRoot i from
      F16.Glue.geometricRepresentation_simple_apply ..] at hle
    exact le_antisymm (by simpa [simpleRoot,hji] using hle) (hr.2 j)
  have single : r = r i • simpleRoot i := by
    ext j
    by_cases e : i = j <;> simp [simpleRoot,e,all0 j]
  have norm : bf Q r r = 1 := by
    obtain ⟨w,k,ek⟩ := hr.1
    rw [← ek]
    exact (F16.Glue.geometricForm_geometricRepresentation ..).trans (by simpa [bf] using same_colour_pair Q (i:=k) rfl)
  conv_lhs at norm => rw [single]
  simp only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul] at norm
  have u := same_colour_pair Q (i:=i) rfl
  simp [bf] at u
  rw [u] at norm
  have eq : r i = 1 := by nlinarith [hr.2 i]
  exact h (by simpa only [eq,one_smul] using single)

private theorem desc_exists (Q : CoxFactor) {g : Q.G} (h1 : g ≠ 1) :
    ∃ i, Q.cs.length (Q.cs.simple i*g) < Q.cs.length g := by
  by_contra! h
  have le := parabolic_length Q Set.univ g true (fun j _ => by
    simpa using (left_signs Q g j).1.mp (lt_of_le_of_ne (h j) (Q.cs.length_simple_mul_ne g j).symm))
    (show g⁻¹ ∈ F16.parabolic Q.cs Set.univ by rw [parabolic_univ]; trivial)
  simp only [inv_mul_cancel,Q.cs.length_one,Q.cs.length_inv,ite_true,one_mul] at le
  exact h1 (Q.cs.length_eq_zero_iff.mp (by omega))

private theorem inv_incl_step (Q : CoxFactor) (u v : Q.G) (i : Q.B)
    (du : Inverted Q u (simpleRoot i)) (dv : Inverted Q v (simpleRoot i)) :
    (∀ r, IsPosRoot Q r → Inverted Q u r → Inverted Q v r) ↔
    ∀ r, IsPosRoot Q r → Inverted Q (Q.cs.simple i*u) r → Inverted Q (Q.cs.simple i*v) r := by
  have eq (g : Q.G) (r) : Inverted Q (Q.cs.simple i*g) r ↔ Inverted Q g (grp Q (Q.cs.simple i) r) := by
    simp only [Inverted,mul_inv_rev,Q.cs.inv_simple,grp,F16.Glue.geometricRepresentation_mul_apply]
  have sq (r) : grp Q (Q.cs.simple i) (grp Q (Q.cs.simple i) r) = r := by
    unfold grp
    rw [← F16.Glue.geometricRepresentation_mul_apply,Q.cs.simple_mul_simple_self]
    simp
  constructor
  · intro f r hr h
    rw [eq] at h ⊢
    by_cases e : r = simpleRoot i
    · subst r
      simp only [grp,F16.Glue.geometricRepresentation_simple_simpleRoot] at h
      exact (sign_exclusive Q (root_image Q u⁻¹ (simple_pos Q i).1)
        ⟨by simpa [Inverted] using h,du⟩).elim
    · exact f _ (pos_simple_reflect Q hr e) h
  · intro f r hr h
    by_cases e : r = simpleRoot i
    · exact e ▸ dv
    · have h' := f _ (pos_simple_reflect Q hr e)
      exact (by simpa only [eq,sq] using h' : Inverted Q u r → Inverted Q v r) h

theorem weakPrefix_iff_inversions (Q : CoxFactor) (u v : Q.G) :
    WeakPrefix Q u v ↔ ∀ r, IsPosRoot Q r → Inverted Q u r → Inverted Q v r := by
  classical
  induction n : Q.cs.length u using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases e : u = 1
    · subst u
      simp only [WeakPrefix,Q.cs.length_one,inv_one,one_mul,zero_add,true_iff]
      intro r hr hn
      exact (sign_exclusive Q hr.1 ⟨hr.2,by simpa [Inverted,grp] using hn⟩).elim
    obtain ⟨i,du⟩ := desc_exists Q e
    let s := Q.cs.simple i
    have ui := (left_signs Q u i).2.mp du
    by_cases dv : Q.cs.length (s*v) < Q.cs.length v
    · have vi := (left_signs Q v i).2.mp dv
      rw [inv_incl_step Q u v i ui vi,← ih _ (n ▸ du) (s*u) (s*v) rfl]
      have equ : (s*u)⁻¹*(s*v) = u⁻¹*v := by group
      have hu := Q.cs.length_simple_mul u i
      have hv := Q.cs.length_simple_mul v i
      simp only [WeakPrefix,equ]
      dsimp only [s] at *
      omega
    · constructor
      · intro pref
        have le := Q.cs.length_mul_le (s*u) (u⁻¹*v)
        rw [mul_assoc,mul_inv_cancel_left] at le
        dsimp [WeakPrefix] at pref
        dsimp only [s] at *
        omega
      · intro inc
        exact (dv ((left_signs Q v i).2.mpr (inc _ (simple_pos Q i) ui))).elim

private theorem E_affine (Q : CoxFactor) (r x d : Q.B →₀ ℝ) (t : ℝ) :
    E Q r (x+t•d) = E Q r x + t*E Q r d := by
  simp only [E,F26.epsForm,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem E_weight (Q : CoxFactor) (r a : Q.B →₀ ℝ) :
    E Q r a = 2*bf Q r (lam Q a) := by
  have h : rootCoords Q Finset.univ (lam Q a) = a := by
    ext i
    have hs := signed_coord Q a i
    rw [rootCoords_apply,ite_eq_left (Finset.mem_univ _),bf_comm]
    cases hc : Q.chi.colour i <;> simp [hc] at hs ⊢ <;> linarith
  rw [E_symm]
  exact (congrArg (fun z => E Q z r) h).symm.trans (rootCoords_eps_pair Q ((mem_VI Q _ _).2 (by simp)))

private theorem E_coords (Q : CoxFactor) (r x : Q.B →₀ ℝ) :
    E Q r (rootCoords Q Finset.univ x) = 2*bf Q r x :=
  (E_symm ..).trans (rootCoords_eps_pair Q ((mem_VI Q _ _).2 (by simp)))

private theorem testPoint (Q : CoxFactor) (g : Q.G) : ∃ x : Q.B →₀ ℝ,
    ∀ i, 0 < E Q (grp Q g (simpleRoot i)) x := by
  let ρ := ∑ i : ↥(Finset.univ : Finset Q.B), dual Q Finset.univ i
  refine ⟨rootCoords Q Finset.univ (grp Q g ρ),fun i => ?_⟩
  rw [E_coords,show bf Q (grp Q g (simpleRoot i)) (grp Q g ρ) = bf Q (simpleRoot i) ρ from
    F16.Glue.geometricForm_geometricRepresentation ..]
  have eq : 2 * bf Q (simpleRoot i) ρ = 1 := by
    simp only [ρ,bf,map_sum]
    change 2 * (∑ j : ↥(Finset.univ : Finset Q.B), bf Q (simpleRoot i) (dual Q Finset.univ j)) = 1
    rw [Finset.mul_sum]
    simp only [dual_pair Q _ (Finset.mem_univ i)]
    rw [Finset.sum_eq_single (⟨i,Finset.mem_univ _⟩ : ↥(Finset.univ : Finset Q.B))]
    · simp
    · intro b _ hn
      exact if_neg (fun e => hn (Subtype.ext e.symm))
    · simp
  rw [eq]; norm_num

private theorem strict_chamber_mem (Q : CoxFactor) {g x}
    (h : ∀ i, 0 < E Q (grp Q g (simpleRoot i)) x) : InWeightChamber Q g x := fun i => by
  have t := h i
  rw [E_weight] at t
  linarith

private theorem strict_root_at (Q : CoxFactor) {g x}
    (h : ∀ i, 0 < E Q (grp Q g (simpleRoot i)) x) {r} (hr : IsPosRoot Q r) :
    0 < E Q (grp Q g r) x := by
  rw [E_weight,root_expansion Q r]
  simp only [bf,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply mul_pos (by norm_num)
  have test (i) : 0 < bf Q (grp Q g (simpleRoot i)) (lam Q x) := by
    have p := h i; rw [E_weight] at p; linarith
  apply Finset.sum_pos' (fun i _ => mul_nonneg (hr.2 i) (test i).le)
  by_contra! hh
  apply root_ne_zero' Q hr.1
  ext i
  exact le_antisymm (le_of_not_gt fun p => (mul_pos p (test i)).not_ge (hh i (Finset.mem_univ i))) (hr.2 i)

private theorem strict_inversions (Q : CoxFactor) {g x}
    (h : ∀ i, 0 < E Q (grp Q g (simpleRoot i)) x) {r} (hr : IsPosRoot Q r) :
    (Inverted Q g r ↔ E Q r x < 0) ∧ (¬ Inverted Q g r ↔ 0 < E Q r x) := by
  let v := grp Q g⁻¹ r
  have hv : v ∈ roots Q.cs := root_image Q g⁻¹ hr.1
  have e : grp Q g v = r := grp_inv_apply ..
  rcases root_signs Q hv with p | n
  · have pos := strict_root_at Q h (show IsPosRoot Q v from ⟨hv,p⟩)
    rw [e] at pos
    have no : ¬Inverted Q g r := fun n => sign_exclusive Q hv ⟨p,n⟩
    simp [no,pos,pos.not_gt]
  · have neg := strict_root_at Q h (show IsPosRoot Q (-v) from ⟨root_minus Q hv,n⟩)
    rw [map_neg,e,E_minus,neg_pos] at neg
    have yes : Inverted Q g r := n
    simp [yes,neg,neg.not_gt]

private theorem class_nonzero (Q : CoxFactor) (g : Q.G) {r} (hr : IsPosRoot Q r) :
    ∃ a ∈ chamberClass Q g, E Q r a ≠ 0 := by
  classical
  by_contra! allzero
  obtain ⟨x,hx⟩ := testPoint Q g
  have hz : E Q r x = 0 := by
    obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp (class_holds Q (strict_chamber_mem Q hx))
    rw [← eq]
    simp only [E,F26.epsForm,Finsupp.finsetSum_apply,Finsupp.smul_apply,NNReal.smul_def,smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a ha
    have := allzero a ha
    simp only [E,F26.epsForm] at this
    rw [show ∑ i, (if Q.chi.colour i then (1 : ℝ) else -1) * r i * (↑(f a) * a i) =
      ↑(f a) * ∑ i, (if Q.chi.colour i then (1 : ℝ) else -1) * r i * a i from by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro; intro; ring,this,mul_zero]
  rcases em (Inverted Q g r) with hi | hi
  · exact ((strict_inversions Q hx hr).1.mp hi).ne hz
  · exact ((strict_inversions Q hx hr).2.mp hi).ne' hz

open Filter Topology in
private theorem small_step {ι : Type*} [Finite ι] (f d : ι → ℝ) :
    ∃ t > (0 : ℝ), ∀ i, (0 < f i → 0 < f i+t*d i) ∧ (f i < 0 → f i+t*d i < 0) := by
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (0 < f i → 0 < f i+t*d i) ∧ (f i < 0 → f i+t*d i < 0) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ => f i+t*d i) := by fun_prop
    rcases lt_trichotomy (0 : ℝ) (f i) with p | z | n
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (x := (0:ℝ)) (by simpa using p)]
        with t ht using ⟨fun _ => ht,fun h => (p.not_gt h).elim⟩
    · exact Eventually.of_forall fun _ => ⟨fun h => (h.ne z).elim,fun h => (h.ne' z).elim⟩
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (x := (0:ℝ)) (by simpa using n)]
        with t ht using ⟨fun h => (n.not_gt h).elim,fun _ => ht⟩
  obtain ⟨e,he,h⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨e/2,half_pos he,h (show dist (e/2) 0 < e by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos he)]; exact half_lt_self he)⟩

private theorem E_sum (Q : CoxFactor) (r) (T : Finset (Q.B →₀ ℝ)) (f : (Q.B →₀ ℝ) → ℝ≥0) :
    E Q r (∑ a ∈ T, f a • a) = ∑ a ∈ T, (f a:ℝ) * E Q r a := by
  simp only [E,F26.epsForm,Finsupp.finsetSum_apply,NNReal.smul_def,Finsupp.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 1200000 in
private theorem class_maximal (Q : CoxFactor) {g T} (hT : T ∈ gammaC Q.chi)
    (sub : chamberClass Q g ⊆ T) : T = chamberClass Q g := by
  classical
  apply Finset.Subset.antisymm _ sub
  intro a ha
  by_contra no
  obtain ⟨x,hx⟩ := testPoint Q g
  obtain ⟨t,ht,valid⟩ := small_step (fun i => E Q (grp Q g (simpleRoot i)) x)
    (fun i => E Q (grp Q g (simpleRoot i)) a)
  let c : ℝ≥0 := ⟨t,ht.le⟩
  have hh := class_holds Q (strict_chamber_mem Q (g:=g) (x:=x+t•a)
    (fun i => by rw [E_affine]; exact (valid i).1 (hx i)))
  have inc : rootCone Q (chamberClass Q g) ≤ rootCone Q T := Submodule.span_mono sub
  have ax := inc (class_holds Q (strict_chamber_mem Q hx))
  have ac : c • a ∈ rootCone Q T := Submodule.smul_mem _ _ (Submodule.subset_span ha)
  have am := rootCone_face Q hT (class_mem Q g) ac ax (by rw [add_comm]; exact hh)
  obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp am
  have hz := coeff_zero_off_face Q hT (class_mem Q g) (fun j => if j=a then c else 0) f
    (by simpa [ha,ite_smul] using eq.symm) ha no
  exact (show 0 < c from ht).ne' (by simpa using hz)

/-- A point using every ray of a chamber class can only belong to chambers in that class. -/
private theorem class_of_sum (Q : CoxFactor) {g h} {f : (Q.B →₀ ℝ) → ℝ≥0}
    (pos : ∀ a ∈ chamberClass Q g, 0 < f a)
    (hc : InWeightChamber Q h (∑ a ∈ chamberClass Q g, f a • a)) :
    chamberClass Q h = chamberClass Q g := by
  obtain ⟨z,_,eq⟩ := Submodule.mem_span_finset.mp (class_holds Q hc)
  apply class_maximal Q (class_mem Q h)
  intro a ha
  by_contra no
  exact (pos a ha).ne' (coeff_zero_off_face Q (class_mem Q g) (class_mem Q h) f z eq.symm ha no)

/-- A lexicographic positive combination. For every row in a finite sign table the
sign is that of the earliest nonzero column. -/
private theorem lex_combination {α ι : Type*} [Finite ι] (T : Finset α) (phase : α → ℝ)
    (A : ι → α → ℝ) (sorted : ∀ i, ∀ a ∈ T, ∀ b ∈ T, 0 < A i a → A i b < 0 → phase a < phase b) :
    ∃ f : α → ℝ≥0, (∀ a ∈ T, 0 < f a) ∧ ∀ i,
      ((∃ a ∈ T, 0 < A i a) → 0 < ∑ a ∈ T, (f a:ℝ) * A i a) ∧
      ((∀ a ∈ T, A i a ≤ 0) → (∃ a ∈ T, A i a < 0) → ∑ a ∈ T, (f a:ℝ) * A i a < 0) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => 1,by simp⟩
    obtain ⟨a,ha,least⟩ := Finset.exists_min_image T phase hn
    let U := T.erase a
    obtain ⟨f,hf,sg⟩ := ih U (Finset.erase_ssubset ha) (fun i x hx y hy => sorted i x
      (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    let d (i : ι) := ∑ b ∈ U, (f b:ℝ)*A i b
    obtain ⟨t,ht,step⟩ := small_step (fun i => A i a) d
    let k : ℝ≥0 := ⟨t,ht.le⟩
    let g (b) : ℝ≥0 := if b=a then 1 else k*f b
    have splitSum (i) : ∑ b ∈ T, (g b:ℝ)*A i b = A i a+t*d i := by
      rw [← Finset.insert_erase ha,Finset.sum_insert (Finset.notMem_erase a T)]
      simp only [g,if_pos rfl,NNReal.coe_one,one_mul,d,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b hb
      rw [if_neg (Finset.ne_of_mem_erase hb)]
      change (t * (f b : ℝ)) * A i b = t * ((f b : ℝ) * A i b)
      ring
    refine ⟨g,fun b hb => ?_,fun i => ?_⟩
    · by_cases e : b=a
      · simp [g,e]
      · simpa [g,e] using mul_pos (show 0 < k from ht) (hf b (Finset.mem_erase.mpr ⟨e,hb⟩))
    rw [splitSum]
    constructor
    · rintro ⟨b,hb,bpos⟩
      rcases lt_trichotomy (0:ℝ) (A i a) with pos | zero | neg
      · exact (step i).1 pos
      · have ne : b≠a := fun e => bpos.ne (e ▸ zero)
        rw [← zero,zero_add]
        exact mul_pos ht ((sg i).1 ⟨b,Finset.mem_erase.mpr ⟨ne,hb⟩,bpos⟩)
      · exact ((least b hb).not_gt (sorted i b hb a ha bpos neg)).elim
    · intro nn ex
      rcases lt_or_eq_of_le (nn a ha) with neg | zero
      · exact (step i).2 neg
      · rw [zero,zero_add]
        obtain ⟨b,hb,bn⟩ := ex
        have ne : b≠a := fun e => bn.ne (e ▸ zero)
        exact mul_neg_of_pos_of_neg ht ((sg i).2 (fun j hj => nn j (Finset.mem_of_mem_erase hj))
          ⟨b,Finset.mem_erase.mpr ⟨ne,hb⟩,bn⟩)

private noncomputable def sideE (Q : CoxFactor) (rev : Bool) (r x : Q.B →₀ ℝ) : ℝ :=
  if rev then -E Q r x else E Q r x

private def onSide (Q : CoxFactor) (rev : Bool) (g : Q.G) (r : Q.B →₀ ℝ) : Prop :=
  if rev then Inverted Q g r else ¬Inverted Q g r

private theorem side_strict (Q : CoxFactor) (rev : Bool) {g x}
    (h : ∀ i, 0 < E Q (grp Q g (simpleRoot i)) x) {r} (hr : IsPosRoot Q r) :
    onSide Q rev g r ↔ 0 < sideE Q rev r x := by
  cases rev
  · exact (strict_inversions Q h hr).2
  · simpa [onSide,sideE] using (strict_inversions Q h hr).1

private theorem side_sum (Q : CoxFactor) (rev : Bool) (r) (T : Finset (Q.B →₀ ℝ)) (f : (Q.B →₀ ℝ) → ℝ≥0) :
    sideE Q rev r (∑ a ∈ T, f a • a) = ∑ a ∈ T, (f a:ℝ) * sideE Q rev r a := by
  cases rev <;> simp [sideE,E_sum,Finset.sum_neg_distrib]

private theorem all_regular (Q : CoxFactor) {w x} (hw : InWeightChamber Q w x)
    (regular : ∀ r, IsPosRoot Q r → E Q r x ≠ 0) : ∀ i, 0 < E Q (grp Q w (simpleRoot i)) x := by
  intro i
  let r := grp Q w (simpleRoot i)
  have hr : r ∈ roots Q.cs := ⟨w,i,rfl⟩
  have h : 0 ≤ E Q r x := by rw [E_weight]; exact mul_nonneg (by norm_num) (hw i)
  apply lt_of_le_of_ne h
  rcases root_signs Q hr with p | n
  · exact (regular r ⟨hr,p⟩).symm
  · have hn := regular (-r) ⟨root_minus Q hr,n⟩
    exact (by simpa only [E_minus,neg_ne_zero] using hn : E Q r x ≠ 0).symm

theorem class_endpoint (Q : CoxFactor) (rev : Bool) (g : Q.G) :
    ∃ m : Q.G, chamberClass Q m = chamberClass Q g ∧ ∀ r, IsPosRoot Q r →
      (onSide Q rev m r ↔ ∃ a ∈ chamberClass Q g, 0 < sideE Q rev r a) := by
  classical
  obtain ⟨phase,order⟩ := label_order Q
  let R := ↥(positiveRoots Q.cs)
  letI : Finite R := Finite.of_injective (fun r : R => (⟨r.val,(F16.mem_aPos Q.cs _).2 (Or.inl r.property)⟩ : ↥(aPos Q.cs)))
    (fun _ _ e => Subtype.ext (congrArg (fun a : ↥(aPos Q.cs) => a.val) e))
  let A (i : R) (a) := sideE Q rev i.val a
  let key (a) := if rev then -phase a else phase a
  have ord (i : R) (a) (ha : a ∈ chamberClass Q g) (b) (hb : b ∈ chamberClass Q g)
      (p : 0 < A i a) (n : A i b < 0) : key a < key b := by
    obtain ⟨k,h⟩ := order i.val i.property
    have aa := h a (face_apos Q (class_mem Q g) ha)
    have bb := h b (face_apos Q (class_mem Q g) hb)
    cases rev <;> simp [key,A,sideE] at p n ⊢
    · exact (aa.1 p).trans (bb.2 n)
    · exact (bb.1 n).trans (aa.2 p)
  obtain ⟨f,pos,sg⟩ := lex_combination (chamberClass Q g) key A ord
  let x := ∑ a ∈ chamberClass Q g, f a • a
  have eq (r) : sideE Q rev r x = ∑ a ∈ chamberClass Q g, (f a:ℝ)*sideE Q rev r a := side_sum ..
  have signs (r) (hr : IsPosRoot Q r) :
      (0 < sideE Q rev r x ↔ ∃ a ∈ chamberClass Q g, 0 < sideE Q rev r a) ∧ sideE Q rev r x ≠ 0 := by
    let i : R := ⟨r,hr⟩
    have both := sg i
    change ((_ → 0 < ∑ a ∈ chamberClass Q g, (f a:ℝ)*sideE Q rev r a) ∧ (_ → _ → _)) at both
    rw [eq]
    by_cases yes : ∃ a ∈ chamberClass Q g, 0 < sideE Q rev r a
    · exact ⟨iff_of_true (both.1 yes) yes,(both.1 yes).ne'⟩
    push_neg at yes
    obtain ⟨a,ha,hne⟩ := class_nonzero Q g hr
    have ne : sideE Q rev r a ≠ 0 := by cases rev <;> simpa [sideE] using hne
    have sn := both.2 yes ⟨a,ha,lt_of_le_of_ne (yes a ha) ne⟩
    exact ⟨iff_of_false sn.not_gt (fun ⟨b,hb,h⟩ => (yes b hb).not_gt h),sn.ne⟩
  obtain ⟨m,hm⟩ := weightChamber_exists Q x
  have regular := all_regular Q hm (fun r hr => by
    have h := (signs r hr).2
    cases rev <;> simpa [sideE] using h)
  exact ⟨m,class_of_sum Q pos hm,fun r hr => (side_strict Q rev regular hr).trans (signs r hr).1⟩

private theorem wall_annihilator (Q : CoxFactor) {r p} (hr : IsPosRoot Q r)
    (hz : ∀ a, IsPosRoot Q a → E Q r a = 0 → E Q p a = 0) : ∃ k : ℝ, p = k • r := by
  classical
  let P (r : Q.B →₀ ℝ) := ∀ p : Q.B →₀ ℝ,
    (∀ z ∈ roots Q.cs, E Q r z = 0 → E Q p z = 0) → ∃ k : ℝ, p = k • r
  have sgn {x} (hx : P x) : P (-x) := by
    intro p h
    obtain ⟨k,e⟩ := hx p (fun z hz eq => h z hz (by rw [E_minus,eq,neg_zero]))
    exact ⟨-k,by simpa using e⟩
  have simple (i : Q.B) : P (simpleRoot i) := by
    intro p h
    refine ⟨p i,?_⟩
    ext j
    by_cases e : i=j
    · simp [simpleRoot,e]
    · have hz := h (simpleRoot j) (simple_pos Q j).1 (by rw [E_simple]; simp [simpleRoot,e,Ne.symm e])
      rw [E_symm,E_simple] at hz
      cases c : Q.chi.colour j <;> simpa [simpleRoot,e,c] using hz
  have act (c : Bool) {r} (h : P r) : P (colMap Q c r) := by
    intro p orth
    have mem (x : Q.B →₀ ℝ) : x ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
    have adj (x z) := block_adjoint Q (global_block Q c) (global_block Q (!c)) (mem x) (mem z)
    obtain ⟨k,hk⟩ := h (colMap Q c p) (fun z hz zero => by
      rw [adj]
      have z0 : E Q (colMap Q c r) (colMap Q (!c) z) = 0 := by
        rw [adj,block_square Q (global_block Q (!c)),zero,neg_zero]
      rw [orth _ (root_image Q _ hz) z0,neg_zero])
    refine ⟨k,?_⟩
    simpa only [colMap,block_square Q (global_block Q c),map_smul] using congrArg (colMap Q c) hk
  have walk {a : Q.B →₀ ℝ} {k : ℕ} (h : P ((Rphi Q.chi)^[k] a)) : P a := by
    induction k generalizing a with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      have next := ih h
      rcases rot_cases Q a with ⟨j,_,e,_⟩ | ⟨j,_,e,_⟩ | e
      · exact e ▸ simple j
      · exact e ▸ sgn (simple j)
      · rw [e] at next
        simpa only [colMap,block_square Q (global_block Q true),block_square Q (global_block Q false)]
          using act false (act true next)
  obtain ⟨k,i,eq⟩ := F49.C1Api.iterate_neg Q.cs Q.chi r ((F16.mem_aPos Q.cs _).2 (Or.inl hr))
  have h := walk (k:=k) (a:=r) (eq ▸ sgn (simple i))
  exact h p (fun z mem zero => by
    rcases root_signs Q mem with pos | neg
    · exact hz z ⟨mem,pos⟩ zero
    · have en (x : Q.B →₀ ℝ) : E Q x (-z) = -E Q x z := by rw [E_symm,E_minus,E_symm Q z]
      have hh := hz (-z) ⟨root_minus Q mem,neg⟩ (by rw [en,zero,neg_zero])
      simpa only [en,neg_eq_zero] using hh)

private theorem wall_labels_separate (Q : CoxFactor) {r p} (hr : IsPosRoot Q r) (hp : IsPosRoot Q p)
    (ne : p ≠ r) : ∃ a ∈ aPos Q.cs, E Q r a = 0 ∧ E Q p a ≠ 0 := by
  by_contra! hz
  obtain ⟨k,eq⟩ := wall_annihilator Q hr fun a ha za => hz a ((F16.mem_aPos Q.cs _).2 (Or.inl ha)) za
  have norm {z} (hz : IsPosRoot Q z) : bf Q z z = 1 := by
    obtain ⟨g,j,ej⟩ := hz.1
    rw [← ej]
    exact (F16.Glue.geometricForm_geometricRepresentation ..).trans (by simpa [bf] using same_colour_pair Q (i:=j) rfl)
  have e := norm hp
  rw [eq] at e
  simp only [bf,map_smul,LinearMap.smul_apply,smul_eq_mul] at e
  change k*(k*bf Q r r) = 1 at e
  rw [norm hr] at e
  have kn : 0 ≤ k := by
    by_contra! lt
    apply root_ne_zero' Q hr.1
    ext i
    have le := hp.2 i
    rw [eq] at le
    exact le_antisymm (le_of_not_gt (fun hi => (mul_neg_of_neg_of_pos lt hi).not_ge le)) (hr.2 i)
  exact ne (by simpa only [show k=1 by nlinarith,one_smul] using eq)

private theorem coords_lam (Q : CoxFactor) (a : Q.B →₀ ℝ) : rootCoords Q Finset.univ (lam Q a) = a := by
  ext i
  have hs := signed_coord Q a i
  rw [rootCoords_apply,ite_eq_left (Finset.mem_univ _),bf_comm]
  cases hc : Q.chi.colour i <;> simp [hc] at hs ⊢ <;> linarith

private theorem sigma_in_rootCoords (Q : CoxFactor) {r x}
    (mem : ⇑(lam Q x) ∈ HXU06.SigmaT Q r) :
    ∃ T ∈ gammaC Q.chi, (∀ a ∈ T, E Q r a = 0) ∧ x ∈ rootCone Q T := by
  obtain ⟨T,hT,orth,f,hf,eq⟩ := mem
  refine ⟨T,hT,fun a ha => by rw [E_weight,show bf Q r (lam Q a) = 0 from orth a ha,mul_zero],?_⟩
  have e := congrArg (rootCoords Q Finset.univ) (DFunLike.ext' eq)
  rw [coords_lam,map_sum] at e
  rw [e]
  apply Submodule.sum_mem
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  rw [map_smul,coords_lam]
  exact Submodule.smul_mem _ (⟨f _,hf _⟩ : ℝ≥0) (Submodule.subset_span ha)

private theorem class_point_side (Q : CoxFactor) (rev : Bool) (u : Q.G) {r}
    (hr : IsPosRoot Q r) : (onSide Q rev u r → ∃ a ∈ chamberClass Q u, 0 < sideE Q rev r a) ∧
    (¬onSide Q rev u r → ∃ a ∈ chamberClass Q u, sideE Q rev r a < 0) := by
  obtain ⟨x,hx⟩ := testPoint Q u
  obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp (class_holds Q (strict_chamber_mem Q hx))
  have h := side_strict Q rev hx hr
  have nz : sideE Q rev r x ≠ 0 := by
    rcases em (Inverted Q u r) with p | p
    · have t := (strict_inversions Q hx hr).1.mp p
      cases rev <;> simpa [sideE] using t.ne
    · have t := (strict_inversions Q hx hr).2.mp p
      cases rev <;> simpa [sideE] using t.ne'
  constructor
  · intro hs
    have pos := h.mp hs
    rw [← eq,side_sum] at pos
    by_contra! hn
    exact pos.not_ge (Finset.sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (f a).coe_nonneg (hn a ha))
  · intro hs
    have neg := lt_of_le_of_ne (le_of_not_gt fun p => hs (h.mpr p)) nz
    rw [← eq,side_sum] at neg
    by_contra! hn
    exact neg.not_ge (Finset.sum_nonneg fun a ha => mul_nonneg (f a).coe_nonneg (hn a ha))

private theorem balanced_sum {α : Type*} (T : Finset α) (l : α → ℝ)
    (p : ∃ a ∈ T, 0 < l a) (n : ∃ b ∈ T, l b < 0) :
    ∃ f : α → ℝ≥0, (∀ a, 0 < f a) ∧ ∑ a ∈ T, (f a:ℝ)*l a = 0 := by
  classical
  let s := ∑ a ∈ T, l a
  have choose : ∃ a ∈ T, ∃ t : ℝ, 0 ≤ t ∧ s+t*l a = 0 := by
    by_cases h : 0 ≤ s
    · obtain ⟨b,hb,bn⟩ := n
      exact ⟨b,hb,-s/l b,by rw [neg_div,← div_neg]; exact div_nonneg h (neg_nonneg.mpr bn.le),by rw [div_mul_cancel₀ _ bn.ne]; ring⟩
    · obtain ⟨a,ha,ap⟩ := p
      exact ⟨a,ha,-s/l a,div_nonneg (neg_nonneg.mpr (le_of_not_ge h)) ap.le,by rw [div_mul_cancel₀ _ ap.ne']; ring⟩
  obtain ⟨a,ha,t,ht,h0⟩ := choose
  let f (b : α) : ℝ≥0 := ⟨1+(if b=a then t else 0),by split <;> linarith⟩
  refine ⟨f,fun b => show 0 < (1+(if b=a then t else 0) : ℝ) by split <;> linarith,?_⟩
  change ∑ b ∈ T, (1+(if b=a then t else 0))*l b = 0
  simpa [add_mul,ite_mul,Finset.sum_add_distrib,ha,s] using h0

private theorem eval_mix (Q : CoxFactor) {r p q : Q.B →₀ ℝ} {k l : ℝ} (e : r = k•p+l•q) (x) :
    E Q r x = k*E Q p x+l*E Q q x := by
  rw [e]
  simp only [E,F26.epsForm,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mass_mix (Q : CoxFactor) (w : Q.B → ℝ) (c : Bool)
    {r p q : Q.B →₀ ℝ} {k l : ℝ} (e : r = k•p+l•q) :
    mass Q w c r = k*mass Q w c p+l*mass Q w c q := by
  rw [e]
  simp only [mass,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem weighted_between {n a b d u v k l : ℝ}
    (en : n=k*a+l*b) (ed : d=k*u+l*v) (hk : 0<k) (hl : 0<l)
    (hu : 0<u) (hv : 0<v) (hd : 0<d) (hlt : a/u < b/v) : a/u < n/d ∧ n/d < b/v := by
  have h := (div_lt_div_iff₀ hu hv).1 hlt
  subst n d
  constructor
  · apply (div_lt_div_iff₀ hu hd).2
    nlinarith only [mul_lt_mul_of_pos_left h hl]
  · apply (div_lt_div_iff₀ hd hv).2
    nlinarith only [mul_lt_mul_of_pos_left h hk]

private theorem rootForm_coe (Q : CoxFactor) (r z : Q.B →₀ ℝ) :
    HXU06.rootForm Q r (⇑z) = bf Q r z := by
  change bf Q r ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B) z)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem oriented_cut (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    (rx : E Q r x = 0) (bad : ⇑(lam Q x) ∉ HXU06.rankTwoCutRegion Q r) :
    ∃ p q, IsPosRoot Q p ∧ IsPosRoot Q q ∧ (∃ k l : ℝ, 0<k ∧ 0<l ∧ r=k•p+l•q) ∧
      0 < E Q p x ∧ E Q q x < 0 ∧ ∃ a ∈ aPos Q.cs, E Q p a < 0 ∧ 0 < E Q q a := by
  classical
  have r0 : HXU06.rootForm Q r (⇑(lam Q x)) = 0 := by rw [rootForm_coe]; linarith [E_weight Q r x]
  obtain ⟨⟨p,c⟩,⟨hp,ne,⟨q,hq,k,l,hk,hl,eq⟩,all⟩,lt⟩ :
      ∃ cut, HXU06.SupportsShard Q r cut ∧ HXU06.signedForm Q cut (⇑(lam Q x)) < 0 := by
    by_contra! h
    exact bad ⟨r0,h⟩
  obtain ⟨a,ha,zero,nz⟩ := wall_labels_separate Q hr hp ne
  have h := all a ha (show HXU06.gf Q r (lam Q a) = 0 from by change bf Q r (lam Q a) = 0; linarith [E_weight Q r a])
  have mix := eval_mix Q eq x
  have mix' := eval_mix Q eq a
  have f (z) := E_weight Q p z
  cases c <;> simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,ite_true,LinearMap.neg_apply,rootForm_coe] at lt h
  · have pos : 0 < E Q p x := by linarith [f x]
    have neg : E Q p a < 0 := lt_of_le_of_ne (by linarith [f a]) nz
    exact ⟨p,q,hp,hq,⟨k,l,hk,hl,eq⟩,pos,by nlinarith [mul_pos hk pos],a,ha,neg,by nlinarith [mul_neg_of_pos_of_neg hk neg]⟩
  · have neg : E Q p x < 0 := by linarith [f x]
    have pos : 0 < E Q p a := lt_of_le_of_ne (by linarith [f a]) nz.symm
    exact ⟨q,p,hq,hp,⟨l,k,hl,hk,by rwa [add_comm]⟩,by nlinarith [mul_neg_of_pos_of_neg hk neg],neg,
      a,ha,by nlinarith [mul_pos hk pos],pos⟩

private theorem side_ray_mono (Q : CoxFactor)
    (cover : ∀ r, IsPosRoot Q r → HXU06.rankTwoCutRegion Q r ⊆ HXU06.SigmaT Q r)
    (rev : Bool) {u v : Q.G}
    (moves : ∀ r, IsPosRoot Q r → onSide Q rev v r → onSide Q rev u r) :
    ∀ r, IsPosRoot Q r → (∃ a ∈ chamberClass Q v, 0 < sideE Q rev r a) →
      ∃ a ∈ chamberClass Q u, 0 < sideE Q rev r a := by
  classical
  obtain ⟨w,_,phase,order⟩ := label_order_weights Q
  let total (r : Q.B →₀ ℝ) := mass Q w true r + mass Q w false r
  let cut (r : Q.B →₀ ℝ) := mass Q w true r / total r
  let val (r : Q.B →₀ ℝ) := if rev then -cut r else cut r
  let bad (r : Q.B →₀ ℝ) := IsPosRoot Q r ∧ (∃ a ∈ chamberClass Q v, 0 < sideE Q rev r a) ∧
    ∀ a ∈ chamberClass Q u, sideE Q rev r a ≤ 0
  let B := (aPos Q.cs).filter bad
  by_contra! fail
  obtain ⟨r0,h0,h1,h2⟩ := fail
  have mem {r} (h : bad r) : r ∈ B := Finset.mem_filter.mpr ⟨(F16.mem_aPos Q.cs _).2 (Or.inl h.1),h⟩
  obtain ⟨r,hr,minimal⟩ := Finset.exists_min_image B val ⟨r0,mem ⟨h0,h1,h2⟩⟩
  obtain ⟨rr,pos,neg⟩ := (Finset.mem_filter.mp hr).2
  have off : ¬onSide Q rev v r := by
    intro on
    obtain ⟨a,ha,p⟩ := (class_point_side Q rev u rr).1 (moves r rr on)
    exact (neg a ha).not_gt p
  obtain ⟨f,hf,zero⟩ := balanced_sum _ (sideE Q rev r) pos ((class_point_side Q rev v rr).2 off)
  let x := ∑ a ∈ chamberClass Q v, f a • a
  have ez : E Q r x = 0 := by
    have eq : sideE Q rev r x = 0 := (side_sum ..).trans zero
    cases rev <;> simpa [sideE] using eq
  have outside : ⇑(lam Q x) ∉ HXU06.rankTwoCutRegion Q r := by
    intro inside
    obtain ⟨T,hT,orth,holds⟩ := sigma_in_rootCoords Q (cover r rr inside)
    obtain ⟨g,_,eq⟩ := Submodule.mem_span_finset.mp holds
    obtain ⟨a,ha,p⟩ := pos
    have inT : a ∈ T := by
      by_contra no
      exact (hf a).ne' (coeff_zero_off_face Q (class_mem Q v) hT f g eq.symm ha no)
    have z := orth a inT
    cases rev <;> simp [sideE,z] at p
  obtain ⟨p,q,hp,hq,⟨k,l,hk,hl,e⟩,px,qx,b,hb,pb,qb⟩ := oriented_cut Q rr ez outside
  have po := order p hp
  have qo := order q hq
  have lt : cut p < cut q := ((po.2 b hb).2 pb).trans ((qo.2 b hb).1 qb)
  have pair := weighted_between (mass_mix Q w true e) (show total r = k*total p+l*total q by
    simp only [total,mass_mix Q w true e,mass_mix Q w false e]; ring) hk hl po.1 qo.1 (order r rr).1 lt
  have increase {a} (ha : a ∈ aPos Q.cs) :
      (0 < E Q p a → 0 < E Q r a) ∧ (E Q q a < 0 → E Q r a < 0) := by
    have incompatible (ep : 0 < E Q p a) (eq : E Q q a < 0) : False :=
      lt.asymm (((qo.2 a ha).2 eq).trans ((po.2 a ha).1 ep))
    rw [eval_mix Q e a]
    exact ⟨fun ep => add_pos_of_pos_of_nonneg (mul_pos hk ep)
      (mul_nonneg hl.le (le_of_not_gt (incompatible ep))),
      fun eq => add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_gt (fun ep => incompatible ep eq))) (mul_neg_of_pos_of_neg hl eq)⟩
  have descend {s} (hs : IsPosRoot Q s) (h : val s < val r) (sx : 0 < sideE Q rev s x)
      (imp : ∀ a ∈ aPos Q.cs, 0 < sideE Q rev s a → 0 < sideE Q rev r a) : False := by
    apply h.not_ge (minimal s (mem ⟨hs,?_,?_⟩))
    · by_contra! hn
      rw [show sideE Q rev s x = _ from side_sum Q rev s _ f] at sx
      exact sx.not_ge (Finset.sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (f a).coe_nonneg (hn a ha))
    · intro a ha
      exact le_of_not_gt (fun ap => (neg a ha).not_gt (imp a (face_apos Q (class_mem Q u) ha) ap))
  cases ev : rev
  · exact descend hp (by simpa [val,ev,cut] using pair.1) (by simpa [sideE,ev] using px)
      (fun a ha => by simpa [sideE,ev] using (increase ha).1)
  · exact descend hq (by simpa [val,ev,cut] using pair.2) (by simpa [sideE,ev] using qx)
      (fun a ha => by simpa [sideE,ev] using (increase ha).2)

private theorem prefix_trans (Q : CoxFactor) {a b c} (h : WeakPrefix Q a b) (l : WeakPrefix Q b c) : WeakPrefix Q a c :=
  (weakPrefix_iff_inversions Q a c).2 (fun r hr => (weakPrefix_iff_inversions Q b c).1 l r hr ∘ (weakPrefix_iff_inversions Q a b).1 h r hr)

private theorem prefix_antisymm (Q : CoxFactor) {a b} (h : WeakPrefix Q a b) (l : WeakPrefix Q b a) : a=b := by
  unfold WeakPrefix at h l
  have e : a⁻¹*b = 1 := Q.cs.length_eq_zero_iff.mp (by omega)
  simpa using (congrArg (a*·) e).symm

theorem bipartite_of_cut_coverage (Q : CoxFactor)
    (cover : ∀ r, IsPosRoot Q r → HXU06.rankTwoCutRegion Q r ⊆ HXU06.SigmaT Q r) : BipartiteCambrian Q := by
  classical
  choose lo elo hlo using class_endpoint Q false
  choose hi ehi hhi using class_endpoint Q true
  have lmin (u) : WeakPrefix Q (lo u) u := (weakPrefix_iff_inversions ..).2 (fun r hr h => by
    by_contra no
    exact ((hlo u r hr).2 ((class_point_side Q false u hr).1 no)) h)
  have hmax (u) : WeakPrefix Q u (hi u) := (weakPrefix_iff_inversions ..).2 fun r hr h =>
    (hhi u r hr).2 ((class_point_side Q true u hr).1 h)
  have lmono {u v} (h : WeakPrefix Q u v) : WeakPrefix Q (lo u) (lo v) := by
    apply (weakPrefix_iff_inversions ..).2
    intro r hr inv
    by_contra no
    exact ((hlo u r hr).2 (side_ray_mono Q cover false (u:=u) (v:=v)
      (fun t ht hn it => hn ((weakPrefix_iff_inversions ..).1 h t ht it)) r hr ((hlo v r hr).1 no))) inv
  have hmono {u v} (h : WeakPrefix Q u v) : WeakPrefix Q (hi u) (hi v) := by
    apply (weakPrefix_iff_inversions ..).2
    intro r hr inv
    exact (hhi v r hr).2 (side_ray_mono Q cover true (u:=v) (v:=u) ((weakPrefix_iff_inversions ..).1 h) r hr ((hhi u r hr).1 inv))
  have sameL {u v} (eq : chamberClass Q u = chamberClass Q v) : WeakPrefix Q (lo u) (lo v) :=
    (weakPrefix_iff_inversions ..).2 (fun r hr h => by
      by_contra no
      exact ((hlo u r hr).2 (eq ▸ (hlo v r hr).1 no)) h)
  have sameH {u v} (eq : chamberClass Q u = chamberClass Q v) : WeakPrefix Q (hi u) (hi v) :=
    (weakPrefix_iff_inversions ..).2 (fun r hr h => (hhi v r hr).2 (eq ▸ (hhi u r hr).1 h))
  refine ⟨chamberClass Q,class_mem Q,fun _ _ => class_holds Q,?_,?_⟩
  · have below {u v m p q} (eq : chamberClass Q u = chamberClass Q v)
        (hp : IsWeakMeet Q u m p) (hq : IsWeakMeet Q v m q) : WeakPrefix Q (lo p) (lo q) := by
      have le := hq.2.2 (lo p) (prefix_trans Q (lmono hp.1) (prefix_trans Q (sameL eq) (lmin v)))
        (prefix_trans Q (lmin p) hp.2.1)
      exact prefix_trans Q (sameL (elo p).symm) (lmono le)
    intro u v m p q eq hp hq
    exact (elo p).symm.trans ((congrArg (chamberClass Q) (prefix_antisymm Q (below eq hp hq) (below eq.symm hq hp))).trans (elo q))
  · have above {u v m p q} (eq : chamberClass Q u = chamberClass Q v)
        (hp : IsWeakJoin Q u m p) (hq : IsWeakJoin Q v m q) : WeakPrefix Q (hi p) (hi q) := by
      have le := hp.2.2 (hi q) (prefix_trans Q (hmax u) (prefix_trans Q (sameH eq) (hmono hq.1)))
        (prefix_trans Q hq.2.1 (hmax q))
      exact prefix_trans Q (hmono le) (sameH (ehi q))
    intro u v m p q eq hp hq
    exact (ehi p).symm.trans ((congrArg (chamberClass Q) (prefix_antisymm Q (above eq hp hq) (above eq.symm hq hp))).trans (ehi q))

private theorem global_adjoint (Q : CoxFactor) (c : Bool) (r x : Q.B →₀ ℝ) :
    E Q (colMap Q (!c) r) (colMap Q c x) = -E Q r x := by
  have e := block_adjoint Q (global_block Q (!c)) (by simpa using global_block Q c)
    (show r ∈ HXAP.VI Q Finset.univ from (mem_VI ..).2 (by simp))
    (show colMap Q c x ∈ HXAP.VI Q Finset.univ from (mem_VI ..).2 (by simp))
  simpa only [colMap,block_square Q (global_block Q c)] using e

private theorem cut_from_split (Q : CoxFactor) {r p q z : Q.B →₀ ℝ}
    (hr : IsPosRoot Q r) (hp : IsPosRoot Q p) (hq : IsPosRoot Q q) {k l : ℝ}
    (hk : 0<k) (hl : 0<l) (eq : r = k•p+l•q) {b} (hb : b ∈ aPos Q.cs)
    (pz : 0 < E Q p z) (pb : E Q p b < 0) (qb : 0 < E Q q b) (rz : E Q r z = 0) :
    ⇑(lam Q z) ∉ HXU06.rankTwoCutRegion Q r := by
  obtain ⟨phase,order⟩ := label_order Q
  obtain ⟨i,ip⟩ := order p hp
  obtain ⟨j,jq⟩ := order q hq
  have ij := ((ip b hb).2 pb).trans ((jq b hb).1 qb)
  have ne : p ≠ r := by rintro rfl; exact pz.ne' rz
  have cut : HXU06.SupportsShard Q r (p,false) := by
    refine ⟨hp,ne,⟨q,hq,k,l,hk,hl,eq⟩,fun a ha zero => ?_⟩
    have z0 : E Q r a = 0 := by rw [E_weight,show bf Q r (lam Q a) = 0 from zero,mul_zero]
    have h : E Q p a ≤ 0 := by
      by_contra! pos
      have neg : E Q q a < 0 := by
        by_contra! nn
        rw [eval_mix Q eq] at z0
        exact (add_pos_of_pos_of_nonneg (mul_pos hk pos) (mul_nonneg hl.le nn)).ne' z0
      exact ij.asymm (((jq a ha).2 neg).trans ((ip a ha).1 pos))
    simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,LinearMap.neg_apply,rootForm_coe,neg_nonneg]
    linarith [E_weight Q p a]
  intro hz
  have hy := hz.2 _ cut
  simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,LinearMap.neg_apply,rootForm_coe,neg_nonneg] at hy
  linarith [E_weight Q p z]

private theorem oppositely_signed_label (Q : CoxFactor) {p q b}
    (hp : IsPosRoot Q p) (hq : IsPosRoot Q q) (hb : b ∈ aPos Q.cs)
    (h : E Q p b < 0) (h' : 0 < E Q q b) : IsNonneg b := by
  rcases (F16.mem_aPos Q.cs b).1 hb with pos | ⟨i,rfl⟩
  · exact pos.2
  · rw [E_symm,E_minus,E_simple] at h h'
    have pp := hp.2 i
    have qq := hq.2 i
    cases hc : Q.chi.colour i <;> simp [hc] at h h' <;> linarith

private theorem pos_after_block (Q : CoxFactor) (c : Bool) {r} (hr : IsPosRoot Q r)
    (ns : ∀ i, Q.chi.colour i = c → r ≠ simpleRoot i) : IsPosRoot Q (colMap Q c r) := by
  have h := block_apos Q (global_block Q c) ((F16.mem_aPos Q.cs _).2 (Or.inl hr))
    ((mem_VI Q _ _).2 (by simp)) (fun i _ => hr.2 i)
  rcases (F16.mem_aPos Q.cs _).1 h with p | ⟨i,e⟩
  · exact p
  have hc : Q.chi.colour i = c := by
    by_contra ne
    have hh := DFunLike.congr_fun e i
    simp [prod_coord,ne,simpleRoot,colMap] at hh
    linarith [hr.2 i]
  apply False.elim (ns i hc ?_)
  have hh := congrArg (colMap Q c) e
  simpa only [colMap,block_square Q (global_block Q c),map_neg,
    coloured_simple_image Q (global_block Q c) (Finset.mem_univ _) hc,neg_neg] using hh

/-- Linear belt transport of the supporting cuts on the sector where the opposite
colour coordinates are nonnegative. -/
private theorem cuts_block (Q : CoxFactor) (c : Bool) {r x} (hr : IsPosRoot Q r)
    (hr' : IsPosRoot Q (colMap Q (!c) r)) (nn : OtherNonneg Q c x)
    (inside : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) :
    ⇑(lam Q (colMap Q c x)) ∈ HXU06.rankTwoCutRegion Q (colMap Q (!c) r) := by
  classical
  let r' := colMap Q (!c) r
  let y := colMap Q c x
  have rx : E Q r x = 0 := by
    have eq := inside.1
    rw [rootForm_coe] at eq
    rw [E_weight,eq,mul_zero]
  have ry : E Q r' y = 0 := by rw [show E Q r' y = _ from global_adjoint Q c r x,rx,neg_zero]
  by_contra no
  obtain ⟨p,q,hp,hq,⟨k,l,hk,hl,eq⟩,py,qy,b,hb,pb,qb⟩ := oriented_cut Q hr' ry no
  have nb := oppositely_signed_label Q hp hq hb pb qb
  have ny := unchanged_other Q (global_block Q c) nn
  have split_ne (i) (hi : Q.chi.colour i = !c) : p ≠ simpleRoot i ∧ q ≠ simpleRoot i := by
    have nyi := ny i (by simp [hi])
    have nbi := nb i
    constructor
    · rintro rfl
      rw [E_simple] at py pb
      cases hc : Q.chi.colour i <;> simp [hc] at py pb <;> linarith
    · rintro rfl
      rw [E_simple] at qy qb
      cases hc : Q.chi.colour i <;> simp [hc] at qy qb <;> linarith
  have bp := pos_after_block Q (!c) hp (fun i hi => (split_ne i hi).1)
  have bq := pos_after_block Q (!c) hq (fun i hi => (split_ne i hi).2)
  have eq' := congrArg (colMap Q (!c)) eq
  change colMap Q (!c) (colMap Q (!c) r) = _ at eq'
  simp only [colMap,block_square Q (global_block Q (!c)),map_add,map_smul] at eq'
  have bz := block_apos Q (global_block Q c) hb ((mem_VI Q _ _).2 (by simp)) (fun i _ => nb i)
  have rev (s) : E Q (colMap Q (!c) s) x = -E Q s y := by
    simpa only [y,colMap,block_square Q (global_block Q c)] using global_adjoint Q c s y
  exact cut_from_split Q hr bq bp hl hk (eq'.trans (add_comm ..)) bz
    (by rw [rev]; exact neg_pos.mpr qy)
    (by rw [global_adjoint]; exact neg_lt_zero.mpr qb)
    (by rw [global_adjoint]; exact neg_pos.mpr pb) rx inside

private theorem no_cut_of_same_signs (Q : CoxFactor) {r x y : Q.B →₀ ℝ}
    (same : ∀ p : Q.B →₀ ℝ, (∀ i, r i = 0 → p i = 0) → E Q p x = E Q p y)
    (inside : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) :
    ⇑(lam Q y) ∈ HXU06.rankTwoCutRegion Q r := by
  have ev (p : Q.B →₀ ℝ) (hp : ∀ i, r i = 0 → p i = 0) : bf Q p (lam Q x) = bf Q p (lam Q y) := by
    linarith [same p hp,E_weight Q p x,E_weight Q p y]
  obtain ⟨z,all⟩ := inside
  refine ⟨?_,?_⟩
  · rw [rootForm_coe,← ev r (fun i h => h),← rootForm_coe]
    exact z
  · rintro ⟨p,c⟩ cut
    have ok := all _ cut
    obtain ⟨hp,_,⟨q,hq,k,l,hk,hl,eq⟩,_⟩ := cut
    have hs (i) (h : r i = 0) : p i = 0 := by
      have e := DFunLike.congr_fun eq i
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,h] at e
      by_contra! ne
      have pos := lt_of_le_of_ne (hp.2 i) ne.symm
      linarith [mul_pos hk pos,mul_nonneg hl.le (hq.2 i)]
    cases c <;> simpa only [HXU06.signedForm,Bool.false_eq_true,ite_false,ite_true,LinearMap.neg_apply,rootForm_coe,← ev p hs] using ok

private theorem cut_labels (Q : CoxFactor) {r x : Q.B →₀ ℝ}
    {T} (hT : T ∈ gammaC Q.chi) (f : (Q.B →₀ ℝ) → ℝ≥0)
    (eq : x = ∑ a ∈ T, f a • a) (orth : ∀ a ∈ T, E Q r a = 0) :
    ⇑(lam Q x) ∈ HXU06.SigmaT Q r := by
  classical
  have inj : Function.Injective (lam Q) := fun a b e => by
    simpa only [coords_lam] using congrArg (rootCoords Q Finset.univ) e
  have ea : lam Q x = ∑ a ∈ T, (f a:ℝ) • lam Q a := by
    have mem (v : Q.B →₀ ℝ) : v ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
    let a : ↥(HXAP.VI Q Finset.univ) := ⟨lam Q x,mem _⟩
    let b : ↥(HXAP.VI Q Finset.univ) := ⟨∑ z ∈ T, (f z:ℝ) • lam Q z,mem _⟩
    apply congrArg Subtype.val (show a = b from ?_)
    apply subsystemCoords_inj Q Finset.univ
    apply Subtype.ext
    change rootCoords Q Finset.univ (lam Q x) = rootCoords Q Finset.univ (∑ z ∈ T, (f z:ℝ) • lam Q z)
    simpa only [coords_lam,map_sum,map_smul,NNReal.smul_def] using eq
  refine ⟨T,hT,fun a ha => ?_,?_⟩
  · change bf Q r (lam Q a) = 0
    linarith [E_weight Q r a,orth a ha]
  let val (y : Q.B →₀ ℝ) : ℝ := if e : ∃ a, lam Q a = y then (f e.choose:ℝ) else 0
  refine ⟨val,fun y => by unfold val; split <;> positivity,?_⟩
  apply congrArg DFunLike.coe
  rw [Finset.sum_image (fun a _ b _ ex => inj ex),ea]
  apply Finset.sum_congr rfl
  intro a _
  have ex : ∃ b, lam Q b = lam Q a := ⟨a,rfl⟩
  simp only [val,dif_pos ex,inj ex.choose_spec]

private theorem rootCoords_full_inj (Q : CoxFactor) : Function.Injective (rootCoords Q Finset.univ) := by
  intro x y eq
  have mem (v : Q.B →₀ ℝ) : v ∈ HXAP.VI Q Finset.univ := (mem_VI Q _ _).2 (by simp)
  let a : ↥(HXAP.VI Q Finset.univ) := ⟨x,mem _⟩
  let b : ↥(HXAP.VI Q Finset.univ) := ⟨y,mem _⟩
  exact congrArg Subtype.val (subsystemCoords_inj Q Finset.univ
    (show subsystemCoords Q Finset.univ a = subsystemCoords Q Finset.univ b from Subtype.ext eq))

private theorem root_in_simple_wall (Q : CoxFactor) {T} (hT : T ∈ gammaC Q.chi)
    {r : Q.B →₀ ℝ} {i} (eq : r = simpleRoot i) (f : (Q.B →₀ ℝ) → ℝ≥0)
    (pos : ∀ a ∈ T, 0 < f a) (zero : E Q r (∑ a ∈ T, f a • a) = 0) : ∀ a ∈ T, E Q r a = 0 := by
  subst r
  rw [E_simple] at zero
  have z : ∑ a ∈ T, (f a:ℝ)*a i = 0 := by
    cases hc : Q.chi.colour i <;> simpa [hc,Finsupp.finsetSum_apply,NNReal.smul_def] using zero
  intro a ha
  have fi : (f a:ℝ) ≠ 0 := (show (0:ℝ) < f a from pos a ha).ne'
  rcases orbit_sign Q hT 0 i with pp | nn
  · have term := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => mul_nonneg (f b).coe_nonneg (pp b hb))).1 z a ha
    rw [E_simple,show a i = 0 from (mul_eq_zero.mp term).resolve_left fi,mul_zero]
  · have term := (Finset.sum_eq_zero_iff_of_nonpos (fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (nn b hb))).1 z a ha
    rw [E_simple,show a i = 0 from (mul_eq_zero.mp term).resolve_left fi,mul_zero]

private theorem carrier_step (Q : CoxFactor) {r} (hr : IsPosRoot Q r) (c : Bool)
    (next : ∀ T ∈ gammaC Q.chi, ∀ f : (Q.B →₀ ℝ) → ℝ≥0, (∀ a ∈ T, 0 < f a) →
      ⇑(lam Q (∑ a ∈ T, f a • a)) ∈ HXU06.rankTwoCutRegion Q (colMap Q (!c) r) →
      ∀ a ∈ T, E Q (colMap Q (!c) r) a = 0)
    (rr : IsPosRoot Q (colMap Q (!c) r))
    {T} (hT : T ∈ gammaC Q.chi) (f : (Q.B →₀ ℝ) → ℝ≥0) (pos : ∀ a ∈ T, 0 < f a)
    (inside : ⇑(lam Q (∑ a ∈ T, f a • a)) ∈ HXU06.rankTwoCutRegion Q r) :
    (∀ i, 0 < r i → 0 ≤ (∑ a ∈ T, f a • a) i) →
    ∀ a ∈ T, E Q r a = 0 := by
  classical
  intro hs
  let U := T.filter (OtherNonneg Q c)
  let x := ∑ a ∈ T, f a • a
  let y := ∑ a ∈ U, f a • a
  have dropped {a} (ha : a ∈ T) (no : a ∉ U) : ∃ j, a = -simpleRoot j ∧ r j = 0 := by
    obtain ⟨i,hi,n⟩ : ∃ i, Q.chi.colour i ≠ c ∧ a i < 0 := by
      by_contra! all
      exact no (Finset.mem_filter.mpr ⟨ha,all⟩)
    have nn := (orbit_sign Q hT 0 i).resolve_left (fun h => n.not_ge (h a ha))
    have neg : x i < 0 := by
      simp only [x,Finsupp.finsetSum_apply,NNReal.smul_def,Finsupp.smul_apply,smul_eq_mul]
      exact Finset.sum_neg' (fun b hb => mul_nonpos_of_nonneg_of_nonpos (f b).coe_nonneg (nn b hb))
        ⟨a,ha,mul_neg_of_pos_of_neg (pos a ha) n⟩
    exact ⟨i,neg_coord_root Q (face_apos Q hT ha) n,le_antisymm (le_of_not_gt fun p => neg.not_ge (hs i p)) (hr.2 i)⟩
  have omitted {p : Q.B →₀ ℝ} (hp : ∀ i, r i = 0 → p i = 0) {a} (ha : a ∈ T) (no : a ∉ U) :
      E Q p a = 0 := by
    obtain ⟨i,e,ri⟩ := dropped ha no
    rw [e,E_symm,E_minus,E_simple,hp i ri,mul_zero,neg_zero]
  have uy : ⇑(lam Q y) ∈ HXU06.rankTwoCutRegion Q r := no_cut_of_same_signs Q (x:=x) (fun p hp => by
    simp only [x,y,E_sum]
    exact (Finset.sum_subset (Finset.filter_subset _ T) (fun a ha no => by rw [omitted hp ha no,mul_zero])).symm) inside
  have posU (a) (ha : a ∈ U) := (Finset.mem_filter.mp ha).2
  have nn : OtherNonneg Q c y := fun i hi => by
    simp only [y,Finsupp.finsetSum_apply,NNReal.smul_def,Finsupp.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (fun a ha => mul_nonneg (f a).coe_nonneg (posU a ha i hi))
  let g := colMap Q c
  let V := U.image g
  have uface : U ∈ supportedFaces Q Finset.univ :=
    subset_supported Q (show T ∈ supportedFaces Q Finset.univ from ⟨hT,by simp⟩) (Finset.filter_subset _ _)
  have face := rotated_face Q (global_block Q c) uface posU
  have inj : Function.Injective g := fun a b e => by
    simpa only [g,colMap,block_square Q (global_block Q c)] using congrArg g e
  let h := fun b => f (g b)
  have sq (a) : g (g a) = a := block_square Q (global_block Q c) a
  have eq : ∑ b ∈ V, h b • b = g y := by
    rw [Finset.sum_image (fun a _ b _ e => inj e)]
    simp only [h,sq,y,NNReal.smul_def,map_sum,map_smul]
  have positive (b) (hb : b ∈ V) : 0 < h b := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    simpa only [h,sq] using pos a (Finset.mem_filter.mp ha).1
  have vv := next V face.1 h positive (eq ▸ cuts_block Q c hr rr nn uy)
  intro a ha
  by_cases inU : a ∈ U
  · have val := vv (g a) (Finset.mem_image_of_mem g inU)
    simpa only [g,global_adjoint,neg_eq_zero] using val
  · exact omitted (fun i h => h) ha inU

theorem support_at_simple_split (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (i : Q.B)
    (splitRoot : r = simpleRoot i ∨ ∃ q, IsPosRoot Q q ∧ ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • simpleRoot i + l • q)
    (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : 0 ≤ x i := by
  have ez : E Q r x = 0 := by
    have e := ct.1
    rw [rootForm_coe] at e
    rw [E_weight,e,mul_zero]
  by_cases simple : r = simpleRoot i
  · rw [simple,E_simple] at ez
    cases hc : Q.chi.colour i <;> simp [hc] at ez <;> linarith
  obtain ⟨q,pos,k,l,hk,hl,e⟩ := splitRoot.resolve_left simple
  let p := simpleRoot i
  by_contra! neg
  have qp := eval_mix Q e x
  have witness := wall_labels_separate Q hr (simple_pos Q i) (Ne.symm simple)
  obtain ⟨b,hb,rz,pn⟩ := witness
  have zero (T : Q.B →₀ ℝ) (h : T ∈ aPos Q.cs) (z : E Q r T=0) : 0 ≤ T i := by
    by_contra! n
    rw [neg_coord_root Q h n,E_symm,E_minus,E_simple] at z
    have hi : r i ≠ 0 := by
      intro h
      have non := pos.2 i
      have eq := DFunLike.congr_fun e i
      change r i = k * p i + l*q i at eq
      simp [p,simpleRoot,h] at eq
      linarith [mul_nonneg hl.le non]
    cases c : Q.chi.colour i <;> simp [c,hi] at z
  have bh : 0 < b i := by
    apply lt_of_le_of_ne (zero b hb rz)
    intro h
    exact pn (by rw [E_simple,← h,mul_zero])
  have bmix := eval_mix Q e b
  change E Q p b ≠ 0 at pn
  have sm (a) : E Q p a = (if Q.chi.colour i then 1 else -1)*a i := E_simple Q i a
  cases hc : Q.chi.colour i
  · have pp : E Q p x > 0 := by simpa [sm,hc] using neg
    have bp : E Q p b < 0 := by simpa [sm,hc] using bh
    have bq : E Q q b > 0 := by by_contra! no; linarith [mul_neg_of_pos_of_neg hk bp,mul_nonpos_of_nonneg_of_nonpos hl.le no]
    exact cut_from_split Q hr (simple_pos Q i) pos hk hl e hb pp bp bq ez ct
  · have pp : E Q p x < 0 := by simpa [sm,hc] using neg
    have bp : E Q p b > 0 := by simpa [sm,hc] using bh
    have qx : E Q q x > 0 := by by_contra! no; linarith [mul_neg_of_pos_of_neg hk pp,mul_nonpos_of_nonneg_of_nonpos hl.le no]
    have bq : E Q q b < 0 := by by_contra! no; linarith [mul_pos hk bp,mul_nonneg hl.le no]
    exact cut_from_split Q hr pos (simple_pos Q i) hl hk (e.trans (add_comm ..)) hb qx bq bp ez ct

theorem support_at_descent (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (i : Q.B)
    (desc : 0 < bf Q (simpleRoot i) r) (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : 0 ≤ x i := by
  apply support_at_simple_split Q hr i _ ct
  by_cases e : r = simpleRoot i
  · exact Or.inl e
  exact Or.inr ⟨_,pos_simple_reflect Q hr e,_,1,mul_pos (by norm_num : (0:ℝ)<2) desc,one_pos,by
    rw [one_smul,show grp Q (Q.cs.simple i) r = r -
      (2 * bf Q (simpleRoot i) r) • simpleRoot i from F16.Glue.geometricRepresentation_simple_apply Q.cs i r]
    abel⟩

theorem support_on_two_nodes (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    {i : Q.B} (hi : 0 < r i) (sz : r.support.card ≤ 2)
    (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : 0 ≤ x i := by
  classical
  have mem : i ∈ r.support := Finsupp.mem_support_iff.mpr hi.ne'
  have small : (r.support.erase i).card ≤ 1 := by
    rw [Finset.card_erase_of_mem mem]
    omega
  by_cases nonempty : (r.support.erase i).Nonempty
  · obtain ⟨j,hj⟩ := nonempty
    have hjr := (Finset.mem_erase.mp hj).2
    have hpj : 0 < r j := lt_of_le_of_ne (hr.2 j) (Finsupp.mem_support_iff.mp hjr).symm
    apply support_at_simple_split Q hr i _ ct
    refine Or.inr ⟨simpleRoot j,simple_pos Q j,r i,r j,hi,hpj,?_⟩
    ext k
    by_cases ik : i = k
    · subst k
      simp [simpleRoot,(Finset.mem_erase.mp hj).1]
    by_cases jk : j = k
    · subst k
      simp [simpleRoot,ik]
    have h : r k = 0 := by
      by_contra hn
      exact jk (Finset.card_le_one.mp small j hj k (Finset.mem_erase.mpr ⟨Ne.symm ik,Finsupp.mem_support_iff.mpr hn⟩))
    simp [simpleRoot,ik,jk,h]
  · have single : r = r i • simpleRoot i := by
      ext k
      by_cases ik : i = k
      · subst k; simp [simpleRoot]
      · have h : r k = 0 := by
          by_contra hn
          exact nonempty ⟨k,Finset.mem_erase.mpr ⟨Ne.symm ik,Finsupp.mem_support_iff.mpr hn⟩⟩
        simp [simpleRoot,ik,h]
    apply support_at_descent Q hr i _ ct
    conv_rhs => rw [single]
    change 0 < (CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (r i • simpleRoot i)
    rw [map_smul,smul_eq_mul,show (CoxeterMatrix.geometricForm Q.M (simpleRoot i)) (simpleRoot i) = 1
      from by simpa [bf] using same_colour_pair Q (i:=i) rfl,mul_one]
    exact hi

private theorem zero_on_wall_cone (Q : CoxFactor) {r T}
    (hz : ∀ a ∈ T, E Q r a = 0) {x} (hx : x ∈ rootCone Q T) : E Q r x = 0 := by
  obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp hx
  rw [← eq,E_sum]
  exact Finset.sum_eq_zero fun a ha => by rw [hz a ha,mul_zero]

/-- A wall point that is regular in the deletion and has a transverse supported direction
cannot have a cluster carrier contained in the wall. -/
theorem deletion_wall_irregular (Q : CoxFactor) {y r : Q.B →₀ ℝ} {i k : Q.B}
    (yi : y i = 0) (ki : k ≠ i) (rk : 0 < r k)
    (wall : ⇑(lam Q y) ∈ HXU06.SigmaT Q r) :
    ∃ q, IsPosRoot Q q ∧ q i = 0 ∧ E Q q y = 0 := by
  classical
  obtain ⟨T,hT,zero,hy⟩ := sigma_in_rootCoords Q wall
  have zy := zero_on_wall_cone Q zero hy
  by_contra! regular
  let D := Finset.univ.erase i
  let d := simpleRoot k
  let A := ↥(aPos Q.cs) × Bool
  let s (a : A) := if a.2 then E Q a.1.val d else -E Q a.1.val d
  obtain ⟨t,ht,sg⟩ := small_step (fun a : A => E Q a.1.val y) s
  let X : Set (Q.B →₀ ℝ) := {y + t • d, y + t • (-d)}
  have same : RootSignsAgree Q D X := by
    constructor
    · intro x hx
      apply (mem_VI Q D _).2
      intro j hj
      have e : j = i := by simpa [D] using hj
      subst j
      rcases hx with e | e <;> subst x <;> simp [yi,d,simpleRoot,ki]
    · intro q hq hD
      have qi := (mem_VI Q D _).1 hD i (by simp [D])
      have sign (p : Q.B →₀ ℝ) (hp : IsPosRoot Q p) (pi : p i=0) :
          (∀ x ∈ X, 0 ≤ E Q p x) ∨ (∀ x ∈ X, E Q p x ≤ 0) := by
        let a : ↥(aPos Q.cs) := ⟨p,(F16.mem_aPos Q.cs _).2 (Or.inl hp)⟩
        have e : E Q p (-d) = -E Q p d := by rw [E_symm,E_minus,E_symm Q d]
        have sp := sg (a,true)
        have sn := sg (a,false)
        simp only [a,s,ite_true,Bool.false_eq_true,ite_false] at sp sn
        rcases lt_or_gt_of_ne (regular p hp pi) with n | v
        · right; intro x hx; rcases hx with h | h <;> subst x
          · rw [E_affine]; exact (sp.2 n).le
          · rw [E_affine,e]; exact (sn.2 n).le
        · left; intro x hx; rcases hx with h | h <;> subst x
          · rw [E_affine]; exact (sp.1 v).le
          · rw [E_affine,e]; exact (sn.1 v).le
      rcases root_signs Q hq with pos | neg
      · exact sign q ⟨hq,pos⟩ qi
      · rcases sign (-q) ⟨root_minus Q hq,neg⟩ (by simp [qi]) with p | n
        · right; intro z hz; simpa [E_minus] using p z hz
        · left; intro z hz; simpa [E_minus] using n z hz
  obtain ⟨U,hU,hold⟩ := chamber_refinement_on Q D X same
  have xp := hold _ (show y + t • d ∈ X from Set.mem_insert ..)
  have xn := hold _ (show y + t • (-d) ∈ X from Set.mem_insert_of_mem _ rfl)
  have eq : (y+t•d)+(y+t•(-d)) = y+y := by rw [smul_neg]; abel
  have zz := zero_on_wall_cone Q zero (rootCone_face Q hU.1 hT xp xn (eq ▸ (rootCone Q T).add_mem hy hy))
  rw [E_affine,zy,zero_add,E_symm Q r d,E_simple] at zz
  cases hc : Q.chi.colour k <;> simp [hc,ht.ne',rk.ne'] at zz

private theorem cut_affine (Q : CoxFactor) {r x z} (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r)
    (cz : ⇑(lam Q z) ∈ HXU06.rankTwoCutRegion Q r) {t : ℝ} (ht : 0 ≤ t) :
    ⇑(lam Q (x+t•z)) ∈ HXU06.rankTwoCutRegion Q r := by
  have lin (p) : HXU06.rootForm Q p (⇑(lam Q (x+t•z))) =
      HXU06.rootForm Q p (⇑(lam Q x)) + t * HXU06.rootForm Q p (⇑(lam Q z)) := by
    simp only [rootForm_coe]
    linarith [E_weight Q p (x+t•z),E_affine Q p x z t,E_weight Q p x,
      congrArg (t * ·) (E_weight Q p z)]
  refine ⟨by rw [lin,ct.1,cz.1,mul_zero,add_zero],?_⟩
  rintro ⟨p,c⟩ support
  have a := ct.2 _ support
  have b := cz.2 _ support
  cases c <;> simp only [HXU06.signedForm,Bool.false_eq_true,ite_false,ite_true,LinearMap.neg_apply,neg_nonneg] at a b ⊢
  · exact (lin p).trans_le (add_nonpos a (mul_nonpos_of_nonneg_of_nonpos ht b))
  · exact (lin p).ge.trans' (add_nonneg a (mul_nonneg ht b))

private theorem generic_wall_sum (Q : CoxFactor) {r} (hr : IsPosRoot Q r)
    (N : Finset (Q.B →₀ ℝ)) (nh : ∀ p ∈ N, ¬∃ k : ℝ, p = k • r) :
    ∃ b, IsNonneg b ∧ ⇑(lam Q b) ∈ HXU06.rankTwoCutRegion Q r ∧ ∀ p ∈ N, E Q p b ≠ 0 := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => le_rfl,⟨?_,?_⟩,by simp⟩
    · rw [rootForm_coe]; have h := E_weight Q r 0; simp [E,F26.epsForm] at h; linarith
    · rintro ⟨p,c⟩ _
      have h := E_weight Q p 0
      simp [E,F26.epsForm] at h
      cases c <;> simp [HXU06.signedForm,rootForm_coe] <;> linarith
  | @insert p N absent ih =>
    obtain ⟨b,bn,ct,bg⟩ := ih fun a ha => nh a (Finset.mem_insert_of_mem ha)
    obtain ⟨a,ha,za,pa⟩ : ∃ a, IsPosRoot Q a ∧ E Q r a = 0 ∧ E Q p a ≠ 0 := by
      by_contra! n
      exact nh p (Finset.mem_insert_self ..) (wall_annihilator Q hr n)
    have cut : ⇑(lam Q a) ∈ HXU06.rankTwoCutRegion Q r := by
      have e : bf Q r (lam Q a) = 0 := by linarith [E_weight Q r a]
      exact ⟨by rwa [rootForm_coe],fun s hs => hs.2.2.2 a ((F16.mem_aPos Q.cs _).2 (Or.inl ha)) e⟩
    by_cases done : E Q p b ≠ 0
    · exact ⟨b,bn,ct,by simpa using And.intro done bg⟩
    push_neg at done
    obtain ⟨t,ht,st⟩ := small_step (fun q : ↥N => E Q q.val b) (fun q => E Q q.val a)
    refine ⟨b+t•a,fun i => add_nonneg (bn i) (mul_nonneg ht.le (ha.2 i)),cut_affine Q ct cut ht.le,?_⟩
    intro q hq
    rw [E_affine]
    rcases Finset.mem_insert.mp hq with e | mem
    · subst q; simpa [done] using mul_ne_zero ht.ne' pa
    · rcases lt_or_gt_of_ne (bg q mem) with neg | pos
      · exact ((st ⟨q,mem⟩).2 neg).ne
      · exact ((st ⟨q,mem⟩).1 pos).ne'

private noncomputable def crossRow (Q : CoxFactor) (x q : Q.B →₀ ℝ) (i : Q.B) :=
  x i • q - ((if Q.chi.colour i then (1:ℝ) else -1)*E Q q x) • simpleRoot i

private theorem eval_crossRow (Q : CoxFactor) (x q b : Q.B →₀ ℝ) (i : Q.B) :
    E Q (crossRow Q x q i) b = x i * E Q q b - E Q q x * b i := by
  have lin (u v : Q.B →₀ ℝ) (k l : ℝ) :
      E Q (k • u + l • v) b = k * E Q u b + l * E Q v b := by
    simpa [E_symm Q b,E,F26.epsForm,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib] using (show
        (∑ j, (if Q.chi.colour j then (1:ℝ) else -1) * (k*u j+l*v j) * b j) =
        ∑ j, (k*((if Q.chi.colour j then (1:ℝ) else -1)*u j*b j)+l*((if Q.chi.colour j then (1:ℝ) else -1)*v j*b j)) from
        Finset.sum_congr rfl fun j _ => by ring)
  unfold crossRow
  rw [sub_eq_add_neg,← neg_smul,lin,E_simple]
  split <;> ring

private theorem transverse_row (Q : CoxFactor) {r x q : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hq : IsPosRoot Q q)
    {i : Q.B} (hi : x i < 0) (ri : 0 < r i) (qi : q i = 0)
    (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r) : ¬∃ k : ℝ, crossRow Q x q i = k • r := by
  rintro ⟨k,ek⟩
  have coef (j) (ne : i ≠ j) : x i * q j = k * r j := by
    have h := DFunLike.congr_fun ek j
    change x i * q j - _ * (simpleRoot i : Q.B →₀ ℝ) j = k * r j at h
    simpa [simpleRoot,ne,Ne.symm ne] using h
  obtain ⟨j,hj⟩ : ∃ j, 0 < q j := by
    by_contra! n
    exact root_ne_zero' Q hq.1 (by ext j; exact le_antisymm (n j) (hq.2 j))
  have ij : i ≠ j := by rintro rfl; linarith
  have kn : k < 0 := by
    by_contra! nn
    exact (mul_neg_of_neg_of_pos hi hj).not_ge ((coef j ij).symm ▸ mul_nonneg nn (hr.2 j))
  apply hi.not_ge
  apply support_at_simple_split Q hr i _ ct
  refine Or.inr ⟨q,hq,r i,x i/k,ri,div_pos_of_neg_of_neg hi kn,?_⟩
  ext j
  by_cases ne : i=j
  · subst j; simp [simpleRoot,qi]
  · simp [simpleRoot,ne]
    field_simp [kn.ne]
    linarith [coef j ne]

/-- A bad coordinate gives a nonnegative wall point regular in the deletion of a zero coordinate. -/
private theorem exit_point (Q : CoxFactor) {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r)
    (sz : 2 < r.support.card) (ct : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r)
    (bad : ∃ i, 0 < r i ∧ x i < 0) :
    ∃ (y : Q.B →₀ ℝ) (i k : Q.B), IsNonneg y ∧ y i = 0 ∧ k ≠ i ∧ 0 < r k ∧
      ⇑(lam Q y) ∈ HXU06.rankTwoCutRegion Q r ∧ ∀ q, IsPosRoot Q q → q i=0 → E Q q y ≠ 0 := by
  classical
  let z := x.filter (fun j => 0 < r j)
  have zct : ⇑(lam Q z) ∈ HXU06.rankTwoCutRegion Q r := by
    apply no_cut_of_same_signs Q (x:=x) _ ct
    intro p h
    unfold E F26.epsForm
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : 0 < r j
    · simp [z,Finsupp.filter_apply,e]
    · have h0 := h j (le_antisymm (le_of_not_gt e) (hr.2 j))
      simp [h0]
  have zr (i) (h : z i < 0) : 0 < r i := by
    by_contra v
    simp [z,Finsupp.filter_apply,v] at h
  let A := (Finset.univ : Finset (Q.B × ↥(aPos Q.cs))).filter fun w =>
    z w.1 < 0 ∧ IsPosRoot Q w.2.val ∧ w.2.val w.1 = 0
  let N := Finset.univ.image (fun j : Q.B => simpleRoot j) ∪ A.image (fun w => crossRow Q z w.2.val w.1)
  obtain ⟨b,bn,bc,ng⟩ := generic_wall_sum Q hr N (by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      rintro ⟨a,eq⟩
      have nz : a ≠ 0 := by
        rintro rfl
        have e := DFunLike.congr_fun eq i
        simp [simpleRoot] at e
      have sub : r.support ⊆ {i} := by
        intro j hj
        by_contra ne
        have ij : i ≠ j := fun e => ne (by simp [e])
        have e := DFunLike.congr_fun eq j
        simp [simpleRoot,ij,nz,Finsupp.mem_support_iff.mp hj] at e
      have := Finset.card_le_card sub
      simp at this; omega
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hn,hp,qi⟩ := (Finset.mem_filter.mp hw).2
      exact transverse_row Q hr hp hn (zr _ hn) qi zct)
  have bp (j) : 0 < b j := by
    have e := ng (simpleRoot j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [E_simple] at e
    exact lt_of_le_of_ne (bn j) fun eq => e (by rw [← eq,mul_zero])
  obtain ⟨i₀,ri₀,xi₀⟩ := bad
  have zi₀ : z i₀ < 0 := by simpa [z,Finsupp.filter_apply,ri₀] using xi₀
  obtain ⟨i,_,largest⟩ := Finset.exists_max_image (Finset.univ : Finset Q.B) (fun j => -(z j)/b j) ⟨i₀,Finset.mem_univ _⟩
  let t := -(z i)/b i
  have ht : 0 < t := (div_pos (neg_pos.mpr zi₀) (bp i₀)).trans_le (largest i₀ (Finset.mem_univ _))
  have zi : z i < 0 := neg_pos.mp ((div_pos_iff_of_pos_right (bp i)).mp ht)
  obtain ⟨k,ki,rk⟩ : ∃ k ≠ i, 0 < r k := by
    by_contra! all
    have sub : r.support ⊆ {i} := by
      intro j hj
      by_contra ne
      exact Finsupp.mem_support_iff.mp hj (le_antisymm (all j fun e => ne (by simp [e])) (hr.2 j))
    have := Finset.card_le_card sub
    simp at this; omega
  refine ⟨z+t•b,i,k,fun j => ?_,?_,ki,rk,cut_affine Q zct bc ht.le,?_⟩
  · have h := (div_le_iff₀ (bp j)).mp (largest j (Finset.mem_univ _))
    change 0 ≤ z j + t*b j
    linarith
  · change z i+t*b i=0
    rw [show t*b i = -(z i) from div_mul_cancel₀ _ (bp i).ne']; ring
  · intro q hq qi zero
    let a : ↥(aPos Q.cs) := ⟨q,(F16.mem_aPos Q.cs _).2 (Or.inl hq)⟩
    have mem : (i,a) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zi,hq,qi⟩
    have ev := ng _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem))
    apply ev
    change E Q (crossRow Q z q i) b = 0
    rw [eval_crossRow]
    rw [E_affine] at zero
    have tt : t*b i = -z i := div_mul_cancel₀ _ (bp i).ne'
    linear_combination -(b i)*zero + E Q q b*tt

private theorem positive_carrier (Q : CoxFactor) (x : Q.B →₀ ℝ) :
    ∃ T ∈ gammaC Q.chi, ∃ f : (Q.B →₀ ℝ) → ℝ≥0, (∀ a ∈ T, 0 < f a) ∧ ∑ a ∈ T, f a • a = x := by
  classical
  obtain ⟨w,hw⟩ := weightChamber_exists Q x
  obtain ⟨f,_,eq⟩ := Submodule.mem_span_finset.mp (class_holds Q hw)
  let T := (chamberClass Q w).filter (fun a => 0 < f a)
  have hT := subset_supported Q (show chamberClass Q w ∈ supportedFaces Q Finset.univ from ⟨class_mem Q w,by simp⟩)
    (Finset.filter_subset (fun a => 0 < f a) _)
  have eqT : ∑ a ∈ T, f a • a = x := by
    rw [← eq]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha no
    have le : f a ≤ 0 := le_of_not_gt fun p => no (Finset.mem_filter.mpr ⟨ha,p⟩)
    simp [nonpos_iff_eq_zero.mp le]
  exact ⟨T,hT.1,f,fun _ ha => (Finset.mem_filter.mp ha).2,eqT⟩

theorem cut_coverage_direct (Q : CoxFactor) :
    ∀ r, IsPosRoot Q r → HXU06.rankTwoCutRegion Q r ⊆ HXU06.SigmaT Q r := by
  classical
  let P (r : Q.B →₀ ℝ) := ∀ T ∈ gammaC Q.chi, ∀ f : (Q.B →₀ ℝ) → ℝ≥0,
    (∀ a ∈ T, 0 < f a) → ⇑(lam Q (∑ a ∈ T, f a • a)) ∈ HXU06.rankTwoCutRegion Q r → ∀ a ∈ T, E Q r a = 0
  have base (i : Q.B) : P (simpleRoot i) := by
    intro T hT f pos cut
    apply root_in_simple_wall Q hT rfl f pos
    have z := cut.1
    rw [rootForm_coe] at z
    rw [E_weight,z,mul_zero]
  have back (c : Bool) {r} (hr : IsPosRoot Q r) (h : P (colMap Q (!c) r)) : P r := by
    by_cases simple : ∃ j, r = simpleRoot j
    · obtain ⟨i,rfl⟩ := simple; exact base i
    intro T hT f pos ct
    have rr := pos_after_block Q (!c) hr (fun i _ e => simple ⟨i,e⟩)
    apply carrier_step Q hr c h rr hT f pos ct
    intro j rj
    by_contra! neg
    by_cases sz : r.support.card ≤ 2
    · exact neg.not_ge (support_on_two_nodes Q hr rj sz ct)
    obtain ⟨y,i,k,nn,yi,ki,rk,yct,reg⟩ := exit_point Q hr (lt_of_not_ge sz) ct ⟨j,rj,neg⟩
    obtain ⟨U,hU,g,gp,eq⟩ := positive_carrier Q y
    have vv := carrier_step Q hr c h rr hU g gp (eq ▸ yct) (fun i _ => eq ▸ nn i)
    have wall := cut_labels Q hU g eq.symm vv
    obtain ⟨q,hq,qi,e⟩ := deletion_wall_irregular Q yi ki rk wall
    exact reg q hq qi e
  have walk {a : Q.B →₀ ℝ} {k : ℕ} (hr : IsPosRoot Q a) (neg : ∃ i, (Rphi Q.chi)^[k] a = -simpleRoot i) : P a := by
    induction k generalizing a with
    | zero =>
      obtain ⟨i,e⟩ := neg
      change a = -simpleRoot i at e
      have n := hr.2 i
      norm_num [e,simpleRoot] at n
    | succ k ih =>
      rw [Function.iterate_succ_apply] at neg
      by_cases simpA : ∃ i, a = simpleRoot i
      · obtain ⟨i,rfl⟩ := simpA; exact base i
      obtain ⟨_,_,e,_⟩ | ⟨i,_,e,_⟩ | e := rot_cases Q a
      · exact (simpA ⟨_,e⟩).elim
      · have n := hr.2 i; norm_num [e,simpleRoot] at n
      have h1 := pos_after_block Q false hr (fun i _ e => simpA ⟨i,e⟩)
      apply back true hr
      by_cases sing : ∃ i, colMap Q false a = simpleRoot i
      · obtain ⟨i,eq⟩ := sing; rw [show (!true) = false from rfl,eq]; exact base i
      apply back false h1
      have h2 := pos_after_block Q true h1 (fun i _ e => sing ⟨i,e⟩)
      rw [e] at neg
      exact ih h2 neg
  intro r hr z hz
  let u := (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm z
  let x := rootCoords Q Finset.univ u
  have e : lam Q x = u := rootCoords_full_inj Q (coords_lam Q x)
  have ez : ⇑(lam Q x) = z := by rw [e]; exact (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).apply_symm_apply z
  obtain ⟨T,hT,f,hp,eqT⟩ := positive_carrier Q x
  obtain ⟨k,i,ex⟩ := F49.C1Api.iterate_neg Q.cs Q.chi r ((F16.mem_aPos Q.cs _).2 (Or.inl hr))
  have inx : ⇑(lam Q x) ∈ HXU06.rankTwoCutRegion Q r := ez ▸ hz
  rw [← ez]
  exact cut_labels Q hT f eqT.symm (walk hr ⟨i,ex⟩ T hT f hp (eqT ▸ inx))

theorem bipartiteCambrian_direct (Q : CoxFactor) : BipartiteCambrian Q :=
  bipartite_of_cut_coverage Q (cut_coverage_direct Q)

end HXRF.PERRONLOCAux

namespace HXCF91Aux

end HXCF91Aux

theorem unitProof_CF91 : HXU06.CF91 := by

  intro Q _ r hr z hz
  exact HXRF.PERRONLOCAux.cut_coverage_direct Q r hr hz
