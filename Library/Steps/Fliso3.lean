/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Library.Steps.Brchart
public import Library.Steps.Clinjframe1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter
open scoped Manifold ContDiff

/-! ## Definitions and statements -/

/-! ## Definitions, part A -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open FANCHAR (Lists lft time mem_ap)

section DefA
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The defining property of the numbers `K_ab` of formula (10.9): for each label `b` and each lift of `b` at a time `t`, `d_b = ∑_a K_ab d_a`, where `a` runs over the lifts of the labels of the cluster `C` (the list `c`) in the window `[t - 1, t + h]`. -/
def IsK (χ : Bicolouring cs) (c : B → B →₀ ℝ) (K : B → Lbl cs → ℝ) : Prop :=
  ∀ (b : Lbl cs) (m : ℤ) (n : B → ℤ), (∀ i, time χ b.1 m - 1 ≤ time χ (c i) (n i) ∧ time χ (c i) (n i) ≤ time χ b.1 m + χ.order) →
    lft χ m b.1 = ∑ i, K i b • lft χ (n i) (c i)

/-- formula (10.10): `q̄_C(ψ)_a = ∑_b K_ab ψ(b)` -/
noncomputable def qbar (K : B → Lbl cs → ℝ) (ψ : Lbl cs → ℝ) : B → ℝ := fun i => ∑ b, K i b * ψ b

/-- formula (10.12): `w_C(φ, ψ) = q_C(φ) + i q̄_C(ψ)` -/
noncomputable def wC (χ : Bicolouring cs) (c : B → B →₀ ℝ) (K : B → Lbl cs → ℝ) (z : TT χ × TT χ) : B → ℂ :=
  fun i => (q χ c z.1.1 i : ℂ) + (qbar K z.2.1 i : ℂ) * Complex.I

/-- formula (10.11): `U(C, A)`, the subset `A` of `C` is given by the set `β` of its indices -/
noncomputable def UA (χ : Bicolouring cs) {c : B → B →₀ ℝ} (hc : Lists χ c) (β : Finset B) : Set (TT χ × TT χ) :=
  {z | (∀ i ∈ β, 0 < z.2.1 (lab hc i)) ∧ ∀ i, i ∉ β → 0 < q χ c z.1.1 i}

/-- the exchange matrix `B^C` in the names of the list: `exB c x e = B^C_xe` -/
noncomputable def exB (χ : Bicolouring cs) (c : B → B →₀ ℝ) (x e : B) : ℝ := L73W.clExch cs χ c e x

/-- the scalar product of the print: `⟨α, α⟩ = 2` for each root, `⟨α_i, α_j⟩ = -2 cos(π / m_ij)` -/
noncomputable def ip (M : CoxeterMatrix B) (u v : B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm M u v

/-- the scalar product with a point of `V_ℂ` in the coordinates of the simple roots -/
noncomputable def ipC (M : CoxeterMatrix B) (u : B →₀ ℝ) (z : B → ℂ) : ℂ := ∑ i, (ip M u (simpleRoot i) : ℂ) * z i

/-- `f` is holomorphic near `x` and solves the system formula (10.14) near `x`, for all real `ξ, η`: `∂_ξ ∂_η f = 1/2 ∑_{β > 0} ⟨β,ξ⟩⟨β,η⟩/⟨β,x⟩ ∂_β f`, `∂_x f = (h+2)/2 f`. The positive roots are the labels with nonnegative coordinates. -/
def IsSolP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : (B → ℂ) → ℂ) (x : B → ℂ) : Prop :=
  AnalyticAt ℂ f x ∧ ∀ᶠ z in 𝓝 x,
    (∀ ξ η : B →₀ ℝ, fderiv ℂ (fun w => fderiv ℂ f w (cv η)) z (cv ξ) =
      1 / 2 * ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (ip M u.1 ξ : ℂ) * (ip M u.1 η : ℂ) / ipC M u.1 z * fderiv ℂ f z (cv u.1) else 0) ∧
    fderiv ℂ f z z = ((χ.order : ℂ) + 2) / 2 * f z

/-- the space of the germs at `x` of the holomorphic solutions of formula (10.14) -/
def SolGerms (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : B → ℂ) : Set (Germ (𝓝 x) ℂ) := {g | ∃ f, IsSolP cs χ f x ∧ g = (f : Germ (𝓝 x) ℂ)}

end DefA

section DefBR
open CLCHART (TropAtlas)
variable (A : TropAtlas)

/-- `𝒳_{s,J}`: the points of `𝒳_s` with `φ(s)(u)_i = 0` for all `i ∉ J` -/
def XF (s : A.V) (J : Set (A.I s)) : Set A.X := {x | x ∈ BRCHART.sig A s ∧ ∀ i, i ∉ J → x.1 s i = 0}

/-- the relative interior of the face `𝒳_{s,J}` -/
def XI (s : A.V) (J : Set (A.I s)) : Set A.X := {x | (∀ i ∈ J, 0 < x.1 s i) ∧ ∀ i, i ∉ J → x.1 s i = 0}

/-- the open star of a set `τ` (a face): the union of the relative interiors of all faces of maximal tropical cones that contain `τ` -/
def ostar (τ : Set A.X) : Set A.X := {x | ∃ (s : A.V) (J : Set (A.I s)), τ ⊆ XF A s J ∧ x ∈ XI A s J}

def UJ (s : A.V) (J : Set (A.I s)) : Set (A.X × A.X) := {p | (∀ i, i ∉ J → 0 < p.1.1 s i) ∧ p.2 ∈ ostar A (XF A s J)}

/-- formula (10.15): `w(u, u') = μ(a, s)(φ(a)(u) + i φ(a)(u'))` for each vertex `a` with `𝒳_{s,J} ⊆ 𝒳_a` and `u' ∈ 𝒳_a`, and for the linear map `μ(a, s)` that is equal to `φ(a, s)` on the cone `φ(a)(𝒳_s)` -/
def IsWJ (s : A.V) (J : Set (A.I s)) (w : A.X × A.X → A.I s → ℂ) : Prop :=
  ∀ a : A.V, XF A s J ⊆ BRCHART.sig A a → ∀ μ, BRCHART.IsMu A (BRCHART.sig A s) a s μ → ∀ p ∈ UJ A s J, p.2 ∈ BRCHART.sig A a → w p = BRCHART.muC μ (BRCHART.phS A a p)

/-- `e` is a chart `w_{s,J}` on the subset `U(s, J)` of `𝒮`; the bijection `o` numbers the coordinates -/
def IsChartJ {B : Type} (e : OpenPartialHomeomorph A.S (B → ℂ)) : Prop :=
  ∃ (s : A.V) (J : Set (A.I s)) (o : B ≃ A.I s) (w : A.X × A.X → A.I s → ℂ), IsWJ A s J w ∧ e.source = {p | p.1 ∈ UJ A s J} ∧ ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i)

end DefBR
end FLISO3

namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open CLORTH (IsEdgeBasis)
open FANCHAR (Lists)
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH
open REDUCE (HP TFrame HP_open)
open CLCROSS (FlatOn Base ptT ptT_eq ptT_cont)
open ONECLUSTER (Tube wq tube_Ut wm_cone tube_CS)

section DefFr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {S : Type} [TopologicalSpace S]

/-- `f` is a frame at the point `e` over `G(s)`, and the coordinates `c` are `f ∘ G` near `s`, where `G` is lifted near `s` to the regular points near `e` -/
def Fr (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : S → B → ℂ) (G : S → Orb cs) (s : S) (e : Reg cs) (f : (B → ℂ) → B → ℂ) : Prop :=
  G s = oc cs e ∧ IsFrame cs χ f e ∧ ∀ᶠ p : S × Reg cs in 𝓝 (s, e), G p.1 = oc cs p.2 → c p.1 = f (vc cs p.2.1)

/-- a complex matrix acts on the coordinates and on the frame -/
noncomputable def mv (L : Matrix B B ℂ) (g : S → B → ℂ) : S → B → ℂ := fun s => L.mulVec (g s)
end DefFr

section DefFlat
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the print's coordinates `z_C(φ, ψ) = q̄_C(ψ) + i q_C(φ)` of the chart `α = (C, A)`, on the cluster stability space -/
noncomputable def zS (χ : Bicolouring cs) (α : Idx χ) (s : CS χ) : B → ℂ := fun i => (q (QGFan.op χ) α.1.1 s.1.2.1 i : ℂ) + (q χ α.1.1 s.1.1.1 i : ℂ) * Complex.I

/-- a real matrix as a complex matrix -/
noncomputable def cM (N : Matrix B B ℝ) : Matrix B B ℂ := N.map ((↑) : ℝ → ℂ)

/-- **a flat map with real frames on the open set `P` of the cluster stability space**, for the real form `R`: it is continuous, and near each point `s` of `P`, for each chart `U(C, A) ∋ s`, the coordinates `z_C` are `f ∘ G` with a real frame `f` at a point `e` over `G(s)`, where `G` is lifted near `s` to the regular points near `e` -/
def FlatZ (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) (P : Set (CS χ)) (G : CS χ → Orb cs) : Prop :=
  IsOpen P ∧ ContinuousOn G P ∧ ∀ s ∈ P, ∀ α : Idx χ, s.1 ∈ Ut χ α → ∃ e f, Fr cs χ (zS χ α) G s e f ∧ ∀ i, (fun z => f z i) ∈ R e

/-- `z r`, `0 ≤ r ≤ 1`, is a continuation of germs of coordinates along the path `m`: near each `r`, for each chart `U(C, A) ∋ m(r)`, the germ `z r'` at `m(r')` is `L z_C` with one invertible real matrix `L` that does not depend on `r'` -/
def ContZ (χ : Bicolouring cs) (m : unitInterval → CS χ) (z : unitInterval → CS χ → B → ℂ) : Prop :=
  ∀ r, ∀ α : Idx χ, (m r).1 ∈ Ut χ α → ∃ L : Matrix B B ℝ, IsUnit L ∧ ∀ᶠ r' in 𝓝 r, z r' =ᶠ[𝓝 (m r')] mv (cM L) (zS χ α)

/-- `F r`, `0 ≤ r ≤ 1`, is an analytic continuation along the path `X` of regular points -/
def ContF (cs : CoxeterSystem M W) (X : unitInterval → Reg cs) (F : unitInterval → (B → ℂ) → B → ℂ) : Prop :=
  ∀ r, AnalyticAt ℂ (F r) (vc cs (X r).1) ∧ ∀ᶠ r' in 𝓝 r, F r' =ᶠ[𝓝 (vc cs (X r').1)] F r

/-- the data of Lemma VI.38 (3): the lift `X` of the path `G ∘ m` that starts at `x₀`, the continuation `z` of the germ of `z_C` along `m`, and the continuation `F` of the frame `f₀` along `X` -/
structure Cont3 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (G : CS χ → Orb cs) (m : unitInterval → CS χ) (α : Idx χ) (x₀ : Reg cs) (f₀ : (B → ℂ) → B → ℂ)
    (X : unitInterval → Reg cs) (z : unitInterval → CS χ → B → ℂ) (F : unitInterval → (B → ℂ) → B → ℂ) : Prop where
  lift_cont : Continuous X
  lift_start : X 0 = x₀
  lift_over : ∀ r, G (m r) = oc cs (X r)
  germ : ContZ χ m z
  germ_start : z 0 =ᶠ[𝓝 (m 0)] zS χ α
  frame : ContF cs X F
  frame_start : F 0 =ᶠ[𝓝 (vc cs x₀.1)] f₀

/-- the product of the right half planes, `ℂ^C_→` -/
def RT (B : Type) : Set (B → ℂ) := {z | ∀ i, 0 < (z i).re}

/-- **the maps `G_C` of the print** on the tubes `ℂ^C_→`, one for each cluster list `c`: `V c z` is the place of the framed point `G_C(z)` -/
structure Tubes (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) (V : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) : Prop where
  /-- `G_C` is continuous, -/
  cont : ∀ c, Lists χ c → ContinuousOn (V c) (RT B)
  /-- it is flat and real: near each point the coordinates are a real frame, composed with a local lift; -/
  flat : ∀ c, Lists χ c → ∀ z ∈ RT B, ∃ e f, Fr cs χ id (V c) z e f ∧ ∀ i, (fun y => f y i) ∈ R e
  /-- the walls: `c'` is the flip of `c` at `x`; at a point `z` with `Re z_x = 0`, `Im z_x > 0` and `Re z_e > 0` for `e ≠ x`, the maps `V c` at `z` and `V c'` at `G^{c'c} z` have the same limit; -/
  wall : ∀ c c' x, IsFlipAt χ c c' x → ∀ z : B → ℂ, (z x).re = 0 → 0 < (z x).im → (∀ e, e ≠ x → 0 < (z e).re) →
    ∃ o, Tendsto (V c) (𝓝[RT B] z) (𝓝 o) ∧ Tendsto (V c') (𝓝[RT B] ((cM (Gm cs χ c' c)).mulVec z)) (𝓝 o)
  /-- the map belongs to the cluster, not to the order of its list -/
  perm : ∀ c, Lists χ c → ∀ e : Equiv.Perm B, ∀ z ∈ RT B, V (c ∘ e) (z ∘ e) = V c z

/-- `G` has the values of the maps `G_C` on the sets `U(C, C)` -/
def Vals (χ : Bicolouring cs) (V : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) (G : CS χ → Orb cs) : Prop :=
  ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (s : CS χ), s.1 ∈ Ut χ (⟨c, hc⟩, Finset.univ) → G s = V c (zS χ (⟨c, hc⟩, Finset.univ) s)

/-- the functions `p^O_j` of the print, for `p_j = s_j p j`: `p^O_i = p_i` for `i ∈ I_0` (colour `false`) and `p^O_k = i p_k` for `k ∈ I_1` (colour `true`) -/
noncomputable def pO (χ : Bicolouring cs) (s : B → ℝ) (p : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j => (if χ.colour j then Complex.I else 1) * ((s j : ℂ) * p j z)

/-- **the start value of the print**: `G_O(p^O(e^{-iε} x)) = [e^{-iε} x, p^O]` for `x` in the open chamber `V_+` and `0 < ε < π/(h+2)` -/
def Start (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (s : B → ℝ) (V₀ : (B → ℂ) → Orb cs) : Prop :=
  ∀ x ∈ oCh M, ∀ ε ∈ Set.Ioo 0 (Real.pi / ((χ.order : ℝ) + 2)), ∀ e : Reg cs, vc cs e.1 = Complex.exp (-((ε : ℂ) * Complex.I)) • re2c x → Fr cs χ id V₀ (pO χ s p (vc cs e.1)) e (pO χ s p)

/-- the real form of the print: `M_R(x)` is the real span of the `p^O_j` on the tube `V_+ + iV`, and it is continued to all regular points -/
def MR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) : Reg cs → Set ((B → ℂ) → ℂ) := CLHREAL.RF cs (QGFan.op χ) p

/-- the printed normalisation of the `p_j` (Proposition VI.13): with `p_j = s_j p j` the half turn at the wall `j` adds `i Γ_jk p_j` to `p_k`, `Γ_jk = 2 cos(π/m_jk)` -/
def Norm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (s : B → ℝ) : Prop :=
  (∀ j, 0 < s j) ∧ ∃ d : B → B → ℝ, CLBELT.HalfNum cs χ p d ∧ ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j
end DefFlat

section DefGen
open CLSHEET (ro io)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the set of Proposition VI.14: `Re b(y) > 0` for the positive roots `b ≠ α_k`, and `α_k(y) ∉ -i [0, ∞)` -/
def Qk (cs : CoxeterSystem M W) (k : B) : Set (VC cs) :=
  {y | (∀ b ∈ positiveRoots cs, b ≠ simpleRoot k → 0 < ro cs b y) ∧ ∀ r : ℝ, 0 ≤ r → (ro cs (simpleRoot k) y : ℂ) + (io cs (simpleRoot k) y : ℂ) * Complex.I ≠ -(Complex.I * r)}

theorem oc_simple (g : W) (e : Reg cs) : oc cs e = oc cs (g • e) := ((oc_eq cs).2 ⟨g, rfl⟩).symm

/-- the class in the fundamental group of the orbit space of a path from `e` to `g e` -/
noncomputable def hc (cs : CoxeterSystem M W) (e : Reg cs) (g : W) (γ : Path e (g • e)) : FundamentalGroup (Orb cs) (oc cs e) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.map (oc_cont cs)).cast rfl (oc_simple g e)))
end DefGen

/-! ### The statements. One proposition for each printed label. -/
section Statements
open CLCHART (TropAtlas)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- (a) `z_C = q̄_C(ψ) + i q_C(φ) = i conj w_C`; (b) `Gm c' c` is the matrix `G^{C'C}`; (c) the numbers `exB c x e = B^C_xe` are those of formula (10.3); (d) a frame is a family of germs of solutions of formula (10.14) that is a basis of the space of these germs; (e) `q̄_C` is the map `q_C` of the other colouring, and the numbers `K` are the numbers `G` of the other colouring. -/
def S_dict (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) (K : B → Lbl cs → ℝ), IsK χ c K → ∀ (s : CS χ) (i : B),
    zS χ (⟨c, hc⟩, β) s i = (qbar K s.1.2.1 i : ℂ) + (q χ c s.1.1.1 i : ℂ) * Complex.I ∧ zS χ (⟨c, hc⟩, β) s i = Complex.I * starRingEnd ℂ (wC χ c K s.1 i)) ∧
  (∀ (c c' : B → B →₀ ℝ) (hc : Lists χ c), Lists χ c' → ∀ G, IsG χ c' G → ∀ i j, Gm cs χ c' c i j = G i (lab hc j)) ∧
  (∀ (c c' : B → B →₀ ℝ) (x : B), IsFlipAt χ c c' x → ∀ φ : TT χ, q χ c' φ.1 x = -q χ c φ.1 x ∧ ∀ e, e ≠ x →
    (0 ≤ q χ c φ.1 x → q χ c' φ.1 e = q χ c φ.1 e + max (exB χ c x e) 0 * q χ c φ.1 x) ∧
    (q χ c φ.1 x ≤ 0 → q χ c' φ.1 e = q χ c φ.1 e + max (-exB χ c x e) 0 * q χ c φ.1 x)) ∧
  (∀ (e : Reg cs) (f : (B → ℂ) → B → ℂ), IsFrame cs χ f e ↔
    (∀ i, IsSolP cs χ (fun z => f z i) (vc cs e.1)) ∧ LinearIndependent ℂ (fun i => ((fun z => f z i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs e.1)) ℂ)) ∧
      (Submodule.span ℂ (Set.range fun i => ((fun z => f z i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs e.1)) ℂ)) : Set (Germ (𝓝 (vc cs e.1)) ℂ)) = SolGerms cs χ (vc cs e.1)) ∧
  ∀ (c : B → B →₀ ℝ), Lists χ c → ∀ K : B → Lbl cs → ℝ, (IsK χ c K ↔ IsG (QGFan.op χ) c K) ∧ (IsK χ c K → ∀ (ψ : Lbl cs → ℝ) (i : B), qbar K ψ i = q (QGFan.op χ) c ψ i)

/-- Lemma 10.8. First line: the numbers `K_ab` are well defined. Then (1), (3), (4), the remark `q̄_C(ψ) = q_C(ψ) = ψ|_C` for `supp ψ ⊆ C`; last line: (2). -/
def S_charts (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ((∀ c, Lists χ c → ∃! K, IsK χ c K) ∧
    ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (K : B → Lbl cs → ℝ), IsK χ c K →
      (IsHomeomorph (fun ψ : TT χ => qbar K ψ.1) ∧ IsHomeomorph (wC χ c K) ∧ ∀ β, IsOpen (UA χ hc β)) ∧
      (∀ β, ∀ z ∈ UA χ hc β, ∀ (d : B → B →₀ ℝ) (hd : Lists χ d), (∀ b : Lbl cs, z.2.1 b ≠ 0 → ∃ j, d j = b.1) → ∀ G, IsG χ d G →
        (∀ j, (q χ d z.1.1 j : ℂ) + (q χ d z.2.1 j : ℂ) * Complex.I = ∑ i, (G j (lab hc i) : ℂ) * wC χ c K z i) ∧ (∀ j, q χ d z.2.1 j = z.2.1 (lab hd j)) ∧
        IsUnit (Matrix.of fun j i => G j (lab hc i))) ∧
      (∀ β, ∀ (c' : B → B →₀ ℝ) (hc' : Lists χ c') (β' : Finset B) (K' : B → Lbl cs → ℝ), IsK χ c' K' → ∀ z ∈ UA χ hc β ∩ UA χ hc' β',
        ∃ N : Matrix B B ℝ, IsUnit N ∧ ∀ᶠ z' in 𝓝 z, wC χ c' K' z' = (N.map ((↑) : ℝ → ℂ)).mulVec (wC χ c K z')) ∧
      ∀ ψ : TT χ, (∀ b : Lbl cs, ψ.1 b ≠ 0 → ∃ i, c i = b.1) → ∀ i, qbar K ψ.1 i = ψ.1 (lab hc i) ∧ q χ c ψ.1 i = ψ.1 (lab hc i)) ∧
  ∀ z : TT χ × TT χ, z ∈ CS χ ↔ ∃ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), z ∈ UA χ hc β

/-- Proposition 10.10, for each exchange graph `A` that belongs to `W`. Last line: -/
def S_BR (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : Prop :=
  ∀ (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) →
    (∃ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o₀ T ∧ (∀ T', JOIN68.IsTheta cs χ A s₀ o₀ T' → T' = T) ∧
      (∀ s : A.V, ∃ (c : B → B →₀ ℝ) (o : B ≃ A.I s), Lists χ c ∧ ∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) ∧
      (∀ c, Lists χ c → ∃ (s : A.V) (o : B ≃ A.I s), ∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) ∧
      (∀ (s : A.V) (c : B → B →₀ ℝ) (hc : Lists χ c) (o : B ≃ A.I s), (∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) → ∀ β : Finset B,
        (fun z : TT χ × TT χ => (T z.1, T z.2)) '' UA χ hc β = UJ A s (o '' (β : Set B)) ∧
        (∃ w, IsWJ A s (o '' (β : Set B)) w) ∧
        ∀ w, IsWJ A s (o '' (β : Set B)) w → (∀ w', IsWJ A s (o '' (β : Set B)) w' → Set.EqOn w w' (UJ A s (o '' (β : Set B)))) ∧ ContinuousOn w (UJ A s (o '' (β : Set B))) ∧
          ∀ K, IsK χ c K → ∀ z ∈ UA χ hc β, ∀ i, w (T z.1, T z.2) (o i) = wC χ c K z i) ∧
      (∀ (s : A.V) (J : Set (A.I s)) (o : B ≃ A.I s), ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChartJ A e ∧ (Subtype.val '' e.source : Set (A.X × A.X)) = UJ A s J ∧ ∀ w, IsWJ A s J w → ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i)) ∧
      (∃ c : ChartedSpace (B → ℂ) A.S, c.atlas = {e | IsChartJ A e}) ∧
      ∀ c : ChartedSpace (B → ℂ) A.S, c.atlas = {e | IsChartJ A e} →
        letI := c
        letI := CLMFD.sCharted χ hM
        IsManifold 𝓘(ℂ, B → ℂ) ω A.S ∧ ∃ Θ : CS χ ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S, ∀ z, (Θ z).1 = (T z.1.1, T z.1.2)) ∧
    ∀ e : OpenPartialHomeomorph A.S (B → ℂ), IsChartJ A e ↔ BRCHART.IsChart A e

/-- Theorem 10.9. First conjunct: (1), and the charts of the complex structure are the `w_C` on the `U(C, A)`. Then one map `Ψ` with (2), (3), (4). -/
def S_hol (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : Prop :=
  letI := CLMFD.sCharted χ hM
  (IsManifold 𝓘(ℂ, B → ℂ) ω (CS χ) ∧ T2Space (CS χ) ∧ SecondCountableTopology (CS χ) ∧ Module.finrank ℂ (B → ℂ) = Fintype.card B ∧
    (∀ e : OpenPartialHomeomorph (CS χ) (B → ℂ), e ∈ atlas (B → ℂ) (CS χ) → ∃ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), e.source = {s | s.1 ∈ UA χ hc β} ∧ ∀ K, IsK χ c K → ∀ s, e s = wC χ c K s.1) ∧
    ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), ∃ e ∈ atlas (B → ℂ) (CS χ), e.source = {s | s.1 ∈ UA χ hc β} ∧ ∀ K, IsK χ c K → ∀ s, e s = wC χ c K s.1) ∧
  ∃ Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CS χ,
    (IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (fun e : Reg cs => Ψ (oc cs e)) ∧ (∀ (e : Reg cs) (g : W), g • e = e → g = 1) ∧ IsQuotientCoveringMap (fun e : Reg cs => Ψ (oc cs e)) W ∧
      ∀ y : Orb cs, Function.Bijective (FundamentalGroup.map (⟨Ψ, Ψ.continuous⟩ : C(Orb cs, CS χ)) y)) ∧
    (∀ (x : Reg cs) (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) (K : B → Lbl cs → ℝ), IsK χ c K → (Ψ (oc cs x)).1 ∈ UA χ hc β →
      ∃ p : B → (B → ℂ) → ℂ, (∀ᶠ x' : Reg cs in 𝓝 x, ∀ i, wC χ c K (Ψ (oc cs x')).1 i = p i (vc cs x'.1)) ∧
        LinearIndependent ℂ (fun i => ((p i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs x.1)) ℂ)) ∧
        (Submodule.span ℂ (Set.range fun i => ((p i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs x.1)) ℂ)) : Set (Germ (𝓝 (vc cs x.1)) ℂ)) = SolGerms cs χ (vc cs x.1)) ∧
    ∀ (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) → ∀ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o₀ T →
      ∀ c : ChartedSpace (B → ℂ) A.S, c.atlas = {e | IsChartJ A e} → letI := c
        ∃ Ω : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S, ∀ x, (Ω x).1 = (T (Ψ x).1.1, T (Ψ x).1.2)

/-- Proposition VI.14. `x₀ = e` is a point of the open chamber `V_+`. A path from `x₀` to `s_k x₀` in the set `Qk k` exists; all such paths have one class `s_k`; the classes `s_k` generate the fundamental group. -/
def S_gen (cs : CoxeterSystem M W) : Prop :=
  ∀ (x : B →₀ ℝ), CLSHEET.IsCh M x → ∀ e : Reg cs, e.1 = toVC cs (x, 0) →
    (∀ k : B, (∃ γ : Path e (cs.simple k • e), ∀ t, (γ t).1 ∈ Qk cs k) ∧
      ∀ γ γ' : Path e (cs.simple k • e), (∀ t, (γ t).1 ∈ Qk cs k) → (∀ t, (γ' t).1 ∈ Qk cs k) → hc cs e (cs.simple k) γ = hc cs e (cs.simple k) γ') ∧
    ∀ γ : ∀ k : B, Path e (cs.simple k • e), (∀ k t, (γ k t).1 ∈ Qk cs k) → Subgroup.closure (Set.range fun k => hc cs e (cs.simple k) (γ k)) = ⊤

/-- Lemma VI.40; the entry `B^C_xx` is `0` in the print, so `e ≠ x` -/
def S_rows (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  2 ≤ Fintype.card B → ∀ c : B → B →₀ ℝ, Lists χ c → ∀ x : B, ∃ e, e ≠ x ∧ exB χ c x e ≠ 0

/-- Lemma VI.38, parts (1), (2), (3), (4), for each real form `R` -/
def S_flat (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R →
    (∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (N : Set (B → ℂ)), IsOpen N → ∀ Γ : (B → ℂ) → Orb cs, ContinuousOn Γ N → (∀ w ∈ N, ∃ e f, Fr cs χ id Γ w e f ∧ ∀ i, (fun z => f z i) ∈ R e) →
      FlatZ cs χ R {s | (∃ β, s.1 ∈ Ut χ (⟨c, hc⟩, β)) ∧ zS χ (⟨c, hc⟩, ∅) s ∈ N} fun s => Γ (zS χ (⟨c, hc⟩, ∅) s)) ∧
    ∀ (P : Set (CS χ)) (G : CS χ → Orb cs), FlatZ cs χ R P G →
      (∀ G' : CS χ → Orb cs, FlatZ cs χ R P G' → IsPreconnected P → ∀ V : Set (CS χ), IsOpen V → V ⊆ P → V.Nonempty → Set.EqOn G G' V → Set.EqOn G G' P) ∧
      ∀ m : unitInterval → CS χ, Continuous m → (∀ r, m r ∈ P) →
        (∀ α : Idx χ, (m 0).1 ∈ Ut χ α → ∀ (x₀ : Reg cs) (f₀ : (B → ℂ) → B → ℂ), Fr cs χ (zS χ α) G (m 0) x₀ f₀ →
          (∃ X z F, Cont3 cs χ G m α x₀ f₀ X z F) ∧ ∀ X z F, Cont3 cs χ G m α x₀ f₀ X z F →
            ∀ r, Fr cs χ (z r) G (m r) (X r) (F r) ∧ (∀ i, (fun y => F r y i) ∈ R (X r)) ∧ F r (vc cs (X r).1) = z r (m r)) ∧
        ∀ z : unitInterval → CS χ → B → ℂ, ContZ χ m z → ∀ U : Set (Orb cs), IsOpen U → ∀ q : Orb cs → B → ℂ, Set.InjOn q U →
          (∀ u ∈ U, ∃ e g, oc cs e = u ∧ IsFrame cs χ g e ∧ ∀ᶠ e' in 𝓝 e, q (oc cs e') = g (vc cs e'.1)) →
          ∀ Λ : Matrix B B ℂ, IsUnit Λ → G (m 0) ∈ U → (fun s => q (G s)) =ᶠ[𝓝 (m 0)] mv Λ (z 0) → (∀ r, Λ.mulVec (z r (m r)) ∈ q '' U) →
            ∀ r, G (m r) ∈ U ∧ (fun s => q (G s)) =ᶠ[𝓝 (m r)] mv Λ (z r)

/-- Proposition VI.39, for the maps `G_C` (the family `V`) -/
def S_glue (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R → ∀ V : (B → B →₀ ℝ) → (B → ℂ) → Orb cs, Tubes cs χ R V → ∃! G : CS χ → Orb cs, FlatZ cs χ R Set.univ G ∧ Vals χ V G

/-- Lemma VI.41: the path, the continued germ on it (it exists, and each continued germ has the printed values and the printed end), and the second part for `n ≥ 2` -/
def S_loop (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (c c' : B → B →₀ ℝ) (x : B) (hf : IsFlipAt χ c c' x) (s₀ : CS χ), s₀.1 ∈ Ut χ (⟨c, hf.1⟩, Finset.univ) → ∀ r ς : ℝ, 0 < r → ς ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
    zS χ (⟨c, hf.1⟩, Finset.univ) s₀ x = r * Complex.exp (ς * Complex.I) → (∀ e, e ≠ x → r * (1 + |exB χ c x e|) < (zS χ (⟨c, hf.1⟩, Finset.univ) s₀ e).re) →
    ∃ ℓ : unitInterval → CS χ, Continuous ℓ ∧ ℓ 0 = s₀ ∧ ℓ 1 = s₀ ∧
      (∀ t, (ℓ t).1 ∈ Ut χ (⟨c, hf.1⟩, Finset.univ) ∨ (ℓ t).1 ∈ Ut χ (⟨c', hf.2.1⟩, Finset.univ) ∨ ∀ b : Lbl cs, (ℓ t).1.2.1 b ≠ 0 ↔ ∃ e, e ≠ x ∧ c e = b.1) ∧
      (∃ z, ContZ χ ℓ z ∧ z 0 =ᶠ[𝓝 s₀] zS χ (⟨c, hf.1⟩, Finset.univ)) ∧
      (∀ z, ContZ χ ℓ z → z 0 =ᶠ[𝓝 s₀] zS χ (⟨c, hf.1⟩, Finset.univ) →
        (∃ r₁ ∈ Set.Ioo (0 : ℝ) 1,
          (∀ t : unitInterval, (t : ℝ) ≤ r₁ → z t (ℓ t) x = r * Complex.exp (((ς + 2 * Real.pi * (t / r₁) : ℝ) : ℂ) * Complex.I) ∧ ∀ e, e ≠ x → z t (ℓ t) e = zS χ (⟨c, hf.1⟩, Finset.univ) s₀ e) ∧
          ∀ t : unitInterval, r₁ ≤ t → z t (ℓ t) x = r * Complex.exp (ς * Complex.I) ∧ ∀ e, e ≠ x → ‖z t (ℓ t) e - zS χ (⟨c, hf.1⟩, Finset.univ) s₀ e‖ ≤ |exB χ c x e| * r) ∧
        ∀ᶠ s in 𝓝 s₀, z 1 s x = zS χ (⟨c, hf.1⟩, Finset.univ) s x ∧ ∀ e, e ≠ x → z 1 s e = zS χ (⟨c, hf.1⟩, Finset.univ) s e - (exB χ c x e : ℂ) * zS χ (⟨c, hf.1⟩, Finset.univ) s x) ∧
      (2 ≤ Fintype.card B → ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (P : Set (CS χ)) (G : CS χ → Orb cs), FlatZ cs χ R P G → (∀ t, ℓ t ∈ P) →
        ¬ ∃ (U : Set (Orb cs)) (q : Orb cs → B → ℂ), IsOpen U ∧ Set.InjOn q U ∧ (∀ u ∈ U, ∃ e g, oc cs e = u ∧ IsFrame cs χ g e ∧ ∀ᶠ e' in 𝓝 e, q (oc cs e') = g (vc cs e'.1)) ∧ ∀ t, G (ℓ t) ∈ U)

/-- Theorem VI.43, with the data of the print: `p` = the edge functions `p_j` before the choice of the positive factors `s_j`, `Norm` = the printed choice of the factors, `MR` = the printed real form, `V` = the maps `G_C`. First lines: these data exist, and the maps `G_C` are determined by the start value. Last line: the flat map `G` of Proposition VI.39 is a homeomorphism; here `R` is any real form. -/
def S_sheet (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  2 ≤ Fintype.card B → (∃ ϖ : B → B →₀ ℝ, IsFundamentalWeights M ϖ) ∧ ∀ ϖ : B → B →₀ ℝ, IsFundamentalWeights M ϖ →
    (∃ p, IsEdgeBasis cs χ ϖ p) ∧ ∀ p : B → (B → ℂ) → ℂ, IsEdgeBasis cs χ ϖ p →
      (IsRealForm cs χ (MR cs χ p) ∧
        ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ f, f ∈ MR cs χ p e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * ((if χ.colour i then Complex.I else 1) * p i z)) ∧
      (∃ s, Norm cs χ p s) ∧ (∀ s, Norm cs χ p s → ∃ V, Tubes cs χ (MR cs χ p) V ∧ Start cs χ p s (V O)) ∧
      (∀ (s : B → ℝ), (∀ j, 0 < s j) → ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R → ∀ V V', Tubes cs χ R V → Tubes cs χ R V' → Start cs χ p s (V O) → Start cs χ p s (V' O) →
        ∀ c, Lists χ c → ∀ z ∈ RT B, V c z = V' c z) ∧
      ∀ (s : B → ℝ), (∀ j, 0 < s j) → ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R → ∀ V, Tubes cs χ R V → Start cs χ p s (V O) →
        ∀ G : CS χ → Orb cs, FlatZ cs χ R Set.univ G → Vals χ V G → IsHomeomorph G

/-- the step of Remark 10.12: let `z = p''` be a point of `U(C, A)`, let the cluster `D` contain `supp ψ'` for `z' = p'`, and let `q_D(φ') + i ψ'|_D = G^{DC} w_C(p'')`; then `p' = p''` -/
def S_BRstep (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (K : B → Lbl cs → ℝ), IsK χ c K → ∀ (β : Finset B), ∀ z ∈ UA χ hc β, ∀ (z' : TT χ × TT χ) (d : B → B →₀ ℝ) (hd : Lists χ d),
    (∀ b : Lbl cs, z'.2.1 b ≠ 0 → ∃ j, d j = b.1) → ∀ G, IsG χ d G →
    (∀ j, (q χ d z'.1.1 j : ℂ) + (z'.2.1 (lab hd j) : ℂ) * Complex.I = ∑ i, (G j (lab hc i) : ℂ) * wC χ c K z i) → z' = z

/-- the sentence of the text before Lemma 10.8 on `V_ℂ^reg / W`: the structure is a complex manifold, the quotient map is locally biholomorphic, and each other structure (carried by a homeomorphism `σ`) with this property is the same one -/
def S_orbit (cs : CoxeterSystem M W) : Prop :=
  IsManifold 𝓘(ℂ, B → ℂ) ω (Orb cs) ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (oc cs) ∧
  ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (B → ℂ) N] (σ : Orb cs ≃ₜ N), IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (fun e : Reg cs => σ (oc cs e)) →
    ∃ D : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ N, ∀ x, D x = σ x

end Statements

/-- (0) dictionary, (1) Lemma 10.8, (2) Proposition 10.10, (3) Theorem 10.9, (4) Proposition VI.14, (5) Lemma VI.40, (6) Lemma VI.38, (7) Proposition VI.39, (8) Lemma VI.41, (9) Theorem VI.43, (10) the step of Remark 10.12, (11) the complex structure of `V_ℂ^reg / W`.

Source: the geometry paper "Convex polytopes and cluster stability spaces from doubled cluster fans", Lemma 7.1, Lemma
7.5, Main Theorem D and Theorem 7.6, Remark 7.8 and Lemma B.3, with the steps of their proofs. Some parts (the
half-turn classes, the continuation of frames, the gluing) are steps for the isomorphism with the orbit space.

Hand proof: The parts are numbered as in the text above.

Charts. The numbers of the second map of a cluster are the numbers of the first map for the opposite colouring,
because a change of the colouring replaces the time t by h+1-t. So both maps q_C and qbar_C are homeomorphisms, and so
is w_C = q_C(phi) + i qbar_C(psi). If the support of psi is in C, then q_C(psi) = qbar_C(psi) is the restriction of
psi to C. A change of charts is near each point an invertible real matrix. So the charts define a complex structure.

The exchange graph. A homeomorphism of the two tropical spaces that respects the changes of charts is fixed by its
value at one vertex. It carries the charts w_C to the charts of the exchange graph, and the domains correspond. So the
two atlases correspond, and the map is biholomorphic.

The orbit space. The library gives a biholomorphic map from the orbit space of the regular vectors onto the stability
space, whose chart coordinates are bases of solutions of the linear system of differential equations. The composite
with the quotient map is the covering of a free action, so it induces the isomorphism of the fundamental groups. The
complex structure of the orbit space is the only one for which the quotient map is locally biholomorphic.

Generation. Each half turn at a node gives a well-defined class. Let H be the subgroup that these classes generate,
and take the covering that belongs to H. In it the half turns close up, so the covering map is injective, and H is the
whole group.

Frames. A flat map is fixed on a connected set by its values near one point, by the uniqueness of analytic
continuation. It extends along paths. On the tubes the maps agree across the common walls, so they can be glued.

The loop. For rank at least 2 each row of the exchange matrix has an entry B_xe that is not 0. An explicit loop of
four arcs, in the coordinates of two neighbouring clusters, brings the coordinate z_x back to itself and brings z_e to
z_e - B_xe z_x. So no injective map that extends the chart exists on an open set that contains the loop.

One sheet. After z -> i conj(z) the glued map is a covering of the orbit space. Over the base points it has one sheet,
so it is a homeomorphism.

The comparison of two points (S_BRstep). Let C and D be two clusters, let p'' = (phi'', psi'') be a point of U(C,
A), let D contain supp psi', and let q_D(phi') + i psi'|_D = G^(DC) w_C(p''). The imaginary parts give psi' =
psi'', because the second map of a cluster is injective; so D contains supp psi'', and then the real parts give
q_D(phi') = q_D(phi'') and phi' = phi''. So p' = p''.

Fidelity: W is any finite irreducible group, with either colouring. "Isomorphic as complex manifolds" is formalized as
a homeomorphism that is analytic over C in both directions. The parts on the charts, on the exchange graph and on the
orbit space use the printed coordinates w_C. The step parts S_flat, S_glue, S_loop and S_sheet use z_C = i conj(w_C).
The loop, its continuation and its end germ are stated for every rank; only the last claim on it, that no injective
map extends the chart, needs rank at least 2. The exchange graph enters through its tropical charts, not through a
triangulated category. The parts that are not in the list of printed statements above are steps, some of them from an
earlier version of the paper. -/
def UNIT_FLISO3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs),
    S_dict cs χ ∧ S_charts cs χ ∧ S_BR cs hM χ ∧ S_hol cs hM χ ∧ S_gen cs ∧ S_rows cs χ ∧ S_flat cs χ ∧ S_glue cs χ ∧ S_loop cs χ ∧ S_sheet cs χ ∧ S_BRstep cs χ ∧ S_orbit cs
end FLISO3

/-! ## Proofs, part A -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open FANCHAR (Lists lft time mem_ap)
open HXT41 (levIdx)

section PA
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the time for the opposite colouring is the reversed time -/
theorem time_op (hM : IsIrreducible M) {v : B →₀ ℝ} (hv : v ∈ aPos cs) (m : ℤ) : time (QGFan.op χ) v m = χ.order + 1 - time χ v (-m) := by
  obtain ⟨h1, h2⟩ := lev_opp cs χ hM hv
  unfold FANCHAR.time
  rw [QGFan.op_order, h2, Nat.cast_sub h1]; push_cast; ring

/-- **the numbers `K` are the numbers `G` of the opposite colouring** -/
theorem isK_iff (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) (K : B → Lbl cs → ℝ) : IsK χ c K ↔ IsG (QGFan.op χ) c K := by
  constructor
  · intro h b m n hn
    have h1 := h b (-m) (fun i => -n i) fun i => by
      have := hn i
      rw [time_op hM b.2, time_op hM (mem_ap cs χ hc i), QGFan.op_order] at this
      constructor <;> linarith [this.1, this.2]
    rw [lft_op, h1]
    exact Finset.sum_congr rfl fun i _ => by rw [lft_op]
  · intro h b m n hn
    have h1 := h b (-m) (fun i => -n i) fun i => by
      have := hn i
      rw [time_op hM b.2, time_op hM (mem_ap cs χ hc i), QGFan.op_order, neg_neg, neg_neg]
      constructor <;> linarith [this.1, this.2]
    rw [lft_op, neg_neg] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [lft_op, neg_neg]

theorem isK_GG (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) (K : B → Lbl cs → ℝ) : IsK χ c K ↔ K = GG cs (QGFan.op χ) c := by
  rw [isK_iff hM hc, isG_GG cs (QGFan.op χ) hM ((lists_op cs χ).2 hc)]

theorem wC_wm {c : B → B →₀ ℝ} (hc : Lists χ c) (β : Finset B) (z : TT χ × TT χ) : wC χ c (GG cs (QGFan.op χ) c) z = wm χ (⟨c, hc⟩, β) z := rfl

theorem UA_Ut {c : B → B →₀ ℝ} (hc : Lists χ c) (β : Finset B) : UA χ hc β = Ut χ (⟨c, hc⟩, β) := rfl

theorem stab_charts (hM : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ c, Lists χ c → ∃! K, IsK χ c K) ∧
    ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (K : B → Lbl cs → ℝ), IsK χ c K →
      (IsHomeomorph (fun ψ : TT χ => qbar K ψ.1) ∧ IsHomeomorph (wC χ c K) ∧ ∀ β, IsOpen (UA χ hc β)) ∧
      (∀ β, ∀ z ∈ UA χ hc β, ∀ (d : B → B →₀ ℝ) (hd : Lists χ d), (∀ b : Lbl cs, z.2.1 b ≠ 0 → ∃ j, d j = b.1) → ∀ G, IsG χ d G →
        (∀ j, (q χ d z.1.1 j : ℂ) + (q χ d z.2.1 j : ℂ) * Complex.I = ∑ i, (G j (lab hc i) : ℂ) * wC χ c K z i) ∧ (∀ j, q χ d z.2.1 j = z.2.1 (lab hd j)) ∧
        IsUnit (Matrix.of fun j i => G j (lab hc i))) ∧
      (∀ β, ∀ (c' : B → B →₀ ℝ) (hc' : Lists χ c') (β' : Finset B) (K' : B → Lbl cs → ℝ), IsK χ c' K' → ∀ z ∈ UA χ hc β ∩ UA χ hc' β',
        ∃ N : Matrix B B ℝ, IsUnit N ∧ ∀ᶠ z' in 𝓝 z, wC χ c' K' z' = (N.map ((↑) : ℝ → ℂ)).mulVec (wC χ c K z')) ∧
      ∀ ψ : TT χ, (∀ b : Lbl cs, ψ.1 b ≠ 0 → ∃ i, c i = b.1) → ∀ i, qbar K ψ.1 i = ψ.1 (lab hc i) ∧ q χ c ψ.1 i = ψ.1 (lab hc i) := by
  refine ⟨fun c hc => ⟨_, (isK_GG hM hc _).2 rfl, fun K hK => (isK_GG hM hc K).1 hK⟩, fun c hc K hK => ?_⟩
  obtain rfl := (isK_GG hM hc K).1 hK
  refine ⟨⟨(hqb cs χ hM hc).isHomeomorph, (wH cs χ hM (⟨c, hc⟩, ∅)).isHomeomorph, fun β => Ut_open cs χ (⟨c, hc⟩, β)⟩, fun β z hz d hd hy G hG => ?_, fun β c' hc' β' K' hK' z hz => ?_, fun ψ hψ i => ?_⟩
  · obtain rfl := (isG_GG cs χ hM hd).1 hG
    have hy' : z.2.1 ∈ TTD χ d := ⟨z.2.2, hy⟩
    refine ⟨fun j => congrFun (chart_eq cs χ hM (α := (⟨c, hc⟩, β)) hz hd hy') j, fun j => congrFun (q_own cs χ hM hd hy') j, ?_⟩
    exact IsUnit.of_mul_eq_one _ (Gm_op cs χ hM hd hc)
  · obtain rfl := (isK_GG hM hc' K').1 hK'
    obtain ⟨N, N', h1, -, h3⟩ := trans_real cs χ hM (⟨c', hc'⟩, β') (⟨c, hc⟩, β) z hz.2 hz.1
    exact ⟨N, IsUnit.of_mul_eq_one _ h1, h3⟩
  · have h1 : ψ.1 ∈ TTD χ c := ⟨ψ.2, hψ⟩
    have h2 := q_own cs χ hM hc h1
    refine ⟨?_, congrFun h2 i⟩
    have h3 := chart_im cs χ hM hc hc h1
    rw [Gm_self cs χ hM hc, Matrix.one_mulVec] at h3
    rw [← congrFun h2 i, h3]; rfl

theorem S_union (hM : IsIrreducible M) (χ : Bicolouring cs) (z : TT χ × TT χ) : z ∈ CS χ ↔ ∃ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), z ∈ UA χ hc β :=
  (CS_iff cs χ hM z).trans ⟨fun ⟨α, h⟩ => ⟨α.1.1, α.1.2, α.2, h⟩, fun ⟨c, hc, β, h⟩ => ⟨(⟨c, hc⟩, β), h⟩⟩

/-! ### the matrix `B^C` -/

theorem trop_mut (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {x : B} (hf : IsFlipAt χ c c' x) (φ : TT χ) :
    q χ c' φ.1 x = -q χ c φ.1 x ∧ ∀ e, e ≠ x →
      (0 ≤ q χ c φ.1 x → q χ c' φ.1 e = q χ c φ.1 e + max (exB χ c x e) 0 * q χ c φ.1 x) ∧
      (q χ c φ.1 x ≤ 0 → q χ c' φ.1 e = q χ c φ.1 e + max (-exB χ c x e) 0 * q χ c φ.1 x) := by
  have h := CLMAXI.q_mut cs χ hM hf φ
  refine ⟨by rw [h]; unfold mutT; rw [ite_eq_left rfl], fun e he => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · rw [h]; unfold mutT exB
    rw [ite_eq_right he]
    split_ifs with h1
    · rw [max_eq_left h1, max_eq_right h0]
    · rw [max_eq_right (le_of_not_ge h1), max_eq_left (by linarith)]; ring
  · rw [h]; unfold mutT exB
    rw [ite_eq_right he]
    split_ifs with h1
    · rw [max_eq_right (by linarith : -_ ≤ (0 : ℝ)), max_eq_left h0]; ring
    · rw [max_eq_left (by linarith [le_of_not_ge h1] : (0 : ℝ) ≤ -_), max_eq_right (by linarith)]; ring

theorem rows (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {c : B → B →₀ ℝ} (hc : Lists χ c) (x : B) : ∃ e, exB χ c x e ≠ 0 := by
  obtain ⟨i, -, hi⟩ := CLMAXI.row_v cs χ hM h2 hc x
  exact ⟨i, hi⟩

/-! ### the system in the normalisation of the print -/

theorem ipC_pr (u : B →₀ ℝ) (z : B → ℂ) : ipC M u z = 2 * pr M u z := by
  unfold ipC ip pr
  rw [_root_.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp; ring

theorem cv_simple (i : B) : cv (simpleRoot i : B →₀ ℝ) = Pi.single i (1 : ℂ) := by
  funext j; unfold cv simpleRoot
  rw [Finsupp.single_apply, Pi.single_apply]; by_cases h : i = j <;> simp [h, eq_comm]

theorem term_eq (f : (B → ℂ) → ℂ) (z : B → ℂ) (ξ η : B →₀ ℝ) :
    (1 / 2 * ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (ip M u.1 ξ : ℂ) * (ip M u.1 η : ℂ) / ipC M u.1 z * fderiv ℂ f z (cv u.1) else 0) =
      ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 (cv ξ) * pr M u.1 (cv η) / pr M u.1 z * fderiv ℂ f z (cv u.1) else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · rw [ipC_pr, CLSOL.pr_cv, CLSOL.pr_cv]
    show 1 / 2 * (((2 * F16.CoxeterMatrix.geometricForm M u.1 ξ : ℝ) : ℂ) * ((2 * F16.CoxeterMatrix.geometricForm M u.1 η : ℝ) : ℂ) / _ * _) = _
    push_cast
    by_cases h0 : pr M u.1 z = 0
    · rw [h0]; simp
    · field_simp
  · ring

theorem solP_iff (f : (B → ℂ) → ℂ) (x : B → ℂ) : IsSolP cs χ f x ↔ IsSol cs χ f x := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    filter_upwards [h, ha.eventually_analyticAt] with z ⟨h1, h2⟩ hz
    refine ⟨?_, h2⟩
    have hd : DifferentiableAt ℂ (fderiv ℂ f) z := hz.fderiv.differentiableAt
    have hL : ∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = fderiv ℂ (fderiv ℂ f) z ξ η := fun ξ η => by
      have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const η z)).fderiv
      rw [this]; simp
    classical
    let R : (B → ℂ) →ₗ[ℂ] (B → ℂ) →ₗ[ℂ] ℂ := ∑ u : Lbl cs, if IsNonneg u.1 then (fderiv ℂ f z (cv u.1) / pr M u.1 z) • (pr M u.1).toLinearMap.smulRight (pr M u.1).toLinearMap else 0
    let L : (B → ℂ) →ₗ[ℂ] (B → ℂ) →ₗ[ℂ] ℂ := (ContinuousLinearMap.coeLM ℂ) ∘ₗ (fderiv ℂ (fderiv ℂ f) z).toLinearMap
    have hR : ∀ ξ η, R ξ η = ∑ u : Lbl cs, if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1) else 0 := fun ξ η => by
      show (∑ u : Lbl cs, _ : (B → ℂ) →ₗ[ℂ] (B → ℂ) →ₗ[ℂ] ℂ) ξ η = _
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with h
      · show fderiv ℂ f z (cv u.1) / pr M u.1 z * (pr M u.1 ξ * pr M u.1 η) = _
        ring
      · rfl
    have hLR : L = R := by
      refine (Pi.basisFun ℂ B).ext fun i => (Pi.basisFun ℂ B).ext fun j => ?_
      rw [Pi.basisFun_apply, Pi.basisFun_apply, hR, ← cv_simple, ← cv_simple]
      show fderiv ℂ (fderiv ℂ f) z (cv _) (cv _) = _
      rw [← hL, h1, term_eq]
    intro ξ η
    rw [hL]
    have := congrArg (fun T => T ξ η) hLR
    exact this.trans (by rw [hR])
  · rintro ⟨ha, h⟩
    refine ⟨ha, h.mono fun z hz => ⟨fun ξ η => ?_, hz.2⟩⟩
    rw [hz.1, term_eq]

/-! ### the germs are a basis -/

theorem germ_sum {ι : Type} [Fintype ι] {X : Type} {l : Filter X} (c : ι → ℂ) (f : ι → X → ℂ) :
    ∑ i, c i • ((f i : X → ℂ) : Germ l ℂ) = ((fun x => ∑ i, c i * f i x : X → ℂ) : Germ l ℂ) := by
  classical
  have h : ∀ s : Finset ι, ∑ i ∈ s, c i • ((f i : X → ℂ) : Germ l ℂ) = ((fun x => ∑ i ∈ s, c i * f i x : X → ℂ) : Germ l ℂ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [ih]; rfl
  exact h Finset.univ

theorem germs_basis {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : CLMAXI.IsFrame cs χ g e) :
    LinearIndependent ℂ (fun i => ((fun z => g z i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs e.1)) ℂ)) ∧
      (Submodule.span ℂ (Set.range fun i => ((fun z => g z i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs e.1)) ℂ)) : Set (Germ (𝓝 (vc cs e.1)) ℂ)) = SolGerms cs χ (vc cs e.1) := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [germ_sum] at hc
    have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, c i * g z i = 0 := Germ.coe_eq.1 hc
    exact congrFun (CLMAXI.frame_uniq h (c := c) (d := 0) (h1.mono fun z hz => by rw [hz]; simp)) i
  · ext γ
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      rw [germ_sum]
      have h0 : IsSol cs χ (fun _ => (0 : ℂ)) (vc cs e.1) := ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => by simp, by simp⟩⟩
      have h1 := (sol_comb cs χ h0 h.1 (fun i => -c i)).1
      refine ⟨_, (solP_iff _ _).2 h1, ?_⟩
      refine congrArg _ (funext fun z => ?_)
      rw [zero_sub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨c, hc⟩ := sol_span cs χ (CLMAXI.reg_ne e) ((solP_iff _ _).1 hf) h.1 h.2
      refine ⟨c, ?_⟩
      rw [germ_sum]
      exact Germ.coe_eq.2 (hc.mono fun z hz => hz.symm)

end PA
end FLISO3

namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open FANCHAR (Lists lft time mem_ap)
open BRCHART (Good Vx sig IsMu muC phS Fc)

section PB
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {A : TropAtlas} {T : TT χ ≃ₜ A.X}

theorem has_image (c : B → B →₀ ℝ) (β : Finset B) : Has c (β.image c) := fun y hy => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hy; exact ⟨i, hi⟩

theorem filter_image {c : B → B →₀ ℝ} (hc : Function.Injective c) (β : Finset B) : (Finset.univ.filter fun i => c i ∈ β.image c) = β := by
  ext i; rw [Finset.mem_filter]
  exact ⟨fun hi => by obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hi.2; rwa [← hc e], fun hi => ⟨Finset.mem_univ i, Finset.mem_image_of_mem _ hi⟩⟩

open Classical in
theorem J_image {s : A.V} (o : B ≃ A.I s) (J : Set (A.I s)) : J = o '' ((Finset.univ.filter fun i => o i ∈ J : Finset B) : Set B) := by
  ext j; obtain ⟨i, rfl⟩ := o.surjective j
  rw [o.injective.mem_set_image]; simp

/-- the face `𝒳_{s,J}` is the set of the points with support in `A` -/
theorem XF_eq (hM : IsIrreducible M) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) (β : Finset B) : XF A s (o '' (β : Set B)) = Fc cs χ T (β.image c) := by
  ext x; obtain ⟨φ, rfl⟩ := T.surjective x
  rw [BRCHART.mem_Fc]
  show (T φ ∈ sig A s ∧ _) ↔ _
  rw [BRCHART.mem_sig cs χ hM h]
  constructor
  · rintro ⟨h1, h2⟩ b hb
    obtain ⟨i, hi⟩ := h1.2 b hb
    rw [← hi]
    refine Finset.mem_image_of_mem _ ?_
    by_contra hn
    have h3 := h2 (o i) (by rw [o.injective.mem_set_image]; exact hn)
    rw [h.2, q_own cs χ hM h.1 h1] at h3
    exact hb (by rw [show b = lab h.1 i from Subtype.ext hi.symm]; exact h3)
  · intro h1
    have h2 : φ.1 ∈ TTD χ c := ⟨φ.2, fun b hb => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h1 b hb); exact ⟨i, hi⟩⟩
    refine ⟨h2, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := o.surjective j
    rw [o.injective.mem_set_image] at hj
    rw [h.2, q_own cs χ hM h.1 h2]
    by_contra h3
    obtain ⟨i', hi', e⟩ := Finset.mem_image.1 (h1 (lab h.1 i) h3)
    exact hj (by rw [← h.1.1 e]; exact hi')

/-- the open star of `𝒳_{s,J}` is the set of the points with support containing `A` -/
theorem ostar_iff (hM : IsIrreducible M) (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) (β : Finset B) (ψ : TT χ) :
    T ψ ∈ ostar A (XF A s (o '' (β : Set B))) ↔ ∀ i ∈ β, 0 < ψ.1 (lab h.1 i) := by
  classical
  constructor
  · rintro ⟨s', J', h1, h2, h3⟩ i hi
    obtain ⟨o'⟩ := hG.num s'
    obtain ⟨c', h'⟩ := hG.list s' o'
    rw [J_image o' J', XF_eq hM h, XF_eq hM h'] at h1
    have h4 := BRCHART.Fc_sub cs χ (BRCHART.has_pos cs χ h.1 (has_image c β)) h1 (Finset.mem_image_of_mem c hi)
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h4
    have hj' : o' j ∈ J' := (Finset.mem_filter.1 hj).2
    have h5 : ψ.1 ∈ TTD χ c' := (BRCHART.mem_sig cs χ hM h').1 fun k => by
      by_cases hk : k ∈ J'
      · exact (h2 k hk).le
      · exact (h3 k hk).ge
    have h6 := h2 _ hj'
    rw [h'.2, q_own cs χ hM h'.1 h5] at h6
    rwa [show lab h.1 i = lab h'.1 j from Subtype.ext e.symm]
  · intro h1
    obtain ⟨d, hd, h2⟩ := TT_list cs χ ψ.2
    obtain ⟨a, oa, ha⟩ := hG.vert d hd
    let β' : Finset B := Finset.univ.filter fun j => 0 < ψ.1 (lab hd j)
    refine ⟨a, oa '' (β' : Set B), ?_, ?_, ?_⟩
    · rw [XF_eq hM h, XF_eq hM ha]
      refine BRCHART.Fc_mono cs χ fun y hy => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj⟩ := h2.2 (lab h.1 i) (h1 i hi).ne'
      refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩, hj⟩
      rw [show lab hd j = lab h.1 i from Subtype.ext hj]; exact h1 i hi
    · intro k hk
      obtain ⟨j, rfl⟩ := oa.surjective k
      rw [oa.injective.mem_set_image] at hk
      rw [ha.2, q_own cs χ hM hd h2]
      exact (Finset.mem_filter.1 hk).2
    · intro k hk
      obtain ⟨j, rfl⟩ := oa.surjective k
      rw [oa.injective.mem_set_image] at hk
      rw [ha.2, q_own cs χ hM hd h2]
      by_contra h3
      exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_of_le_of_ne (ψ.2.1 _) (Ne.symm h3)⟩)

theorem UJ_iff (hM : IsIrreducible M) (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) (β : Finset B) (z : TT χ × TT χ) :
    (T z.1, T z.2) ∈ UJ A s (o '' (β : Set B)) ↔ z ∈ Ut χ (⟨c, h.1⟩, β) := by
  show ((∀ i, i ∉ _ → 0 < (T z.1).1 s i) ∧ T z.2 ∈ ostar A _) ↔ _ ∧ _
  rw [ostar_iff hM hG h, and_comm]
  refine and_congr Iff.rfl ⟨fun h1 i hi => ?_, fun h1 j hj => ?_⟩
  · rw [← h.2]; exact h1 _ (by rw [o.injective.mem_set_image]; exact hi)
  · obtain ⟨i, rfl⟩ := o.surjective j
    rw [o.injective.mem_set_image] at hj
    rw [h.2]; exact h1 i hj

theorem WJ_iff (hM : IsIrreducible M) (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) (β : Finset B) (w : A.X × A.X → A.I s → ℂ) :
    IsWJ A s (o '' (β : Set B)) w ↔ ∀ z ∈ Ut χ (⟨c, h.1⟩, β), ∀ i, w (T z.1, T z.2) (o i) = wm χ (⟨c, h.1⟩, β) z i := by
  have hp := BRCHART.has_pos cs χ h.1 (has_image c β)
  constructor
  · intro h2 z hz i
    obtain ⟨d, hd, hy⟩ := TT_list cs χ z.2.2
    obtain ⟨a, oa, ha⟩ := hG.vert d hd
    have hFd : Has d (β.image c) := fun y hy' => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy'
      exact hy.2 (lab h.1 j) (hz.1 j hj).ne'
    rw [h2 a (by rw [XF_eq hM h]; exact (BRCHART.Fc_sig cs χ hM ha hp).2 hFd) _ ((BRCHART.mu_iff cs χ hM ha h _).2 rfl) _ ((UJ_iff hM hG h β z).2 hz) ((BRCHART.mem_sig cs χ hM ha).2 hy)]
    exact BRCHART.f41 cs χ hM ha h hz hy i
  · intro h1 a _ μ hμ p hp' hy
    obtain ⟨x, y⟩ := p
    obtain ⟨φ, rfl⟩ := T.surjective x
    obtain ⟨ψ, rfl⟩ := T.surjective y
    obtain ⟨oa⟩ := hG.num a
    obtain ⟨d, ha⟩ := hG.list a oa
    have hz := (UJ_iff hM hG h β (φ, ψ)).1 hp'
    obtain rfl := (BRCHART.mu_iff cs χ hM ha h μ).1 hμ
    funext j; obtain ⟨i, rfl⟩ := o.surjective j
    rw [h1 (φ, ψ) hz i]
    exact (BRCHART.f41 cs χ hM ha h hz ((BRCHART.mem_sig cs χ hM ha).1 hy) i).symm

/-- the map `w_{s,J}` -/
noncomputable def wJ (T : TT χ ≃ₜ A.X) {s : A.V} (o : B ≃ A.I s) (α : CLHALF.Idx χ) : A.X × A.X → A.I s → ℂ := fun p j => wm χ α (T.symm p.1, T.symm p.2) (o.symm j)

theorem wJ_apply {s : A.V} (o : B ≃ A.I s) (α : CLHALF.Idx χ) (z : TT χ × TT χ) (i : B) : wJ T o α (T z.1, T z.2) (o i) = wm χ α z i := by
  unfold wJ; rw [T.symm_apply_apply, T.symm_apply_apply, o.symm_apply_apply]

theorem wJ_cont {s : A.V} (o : B ≃ A.I s) (α : CLHALF.Idx χ) : Continuous (wJ T o α) :=
  continuous_pi fun j => (continuous_apply (o.symm j)).comp ((BRCHART.wm_cont cs χ α).comp ((T.symm.continuous.comp continuous_fst).prodMk (T.symm.continuous.comp continuous_snd)))

theorem UJ_image (hM : IsIrreducible M) (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) (β : Finset B) :
    (fun z : TT χ × TT χ => (T z.1, T z.2)) '' UA χ h.1 β = UJ A s (o '' (β : Set B)) := by
  ext p; obtain ⟨x, y⟩ := p
  obtain ⟨φ, rfl⟩ := T.surjective x
  obtain ⟨ψ, rfl⟩ := T.surjective y
  rw [UJ_iff hM hG h β (φ, ψ)]
  constructor
  · rintro ⟨z, hz, e⟩
    have h1 : z = (φ, ψ) := Prod.ext (T.injective (congrArg Prod.fst e)) (T.injective (congrArg Prod.snd e))
    rw [← h1]; exact hz
  · intro hz; exact ⟨(φ, ψ), hz, rfl⟩

theorem chartJ_iff (hM : IsIrreducible M) (hG : Good cs χ T) (hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S) (e : OpenPartialHomeomorph A.S (B → ℂ)) : IsChartJ A e ↔ BRCHART.IsChart A e := by
  classical
  rw [BRCHART.chart_iff cs χ hM hG hS]
  constructor
  · rintro ⟨s, J, o, w, hw, h1, h2⟩
    obtain ⟨c, hc⟩ := hG.list s o
    rw [J_image o J] at hw h1
    have h3 : ∀ m : CS χ, BRCHART.Th cs χ hS m ∈ e.source ↔ m ∈ (CLMFD.sCh χ hM (⟨c, hc.1⟩, Finset.univ.filter fun i => o i ∈ J)).source := fun m => by
      rw [h1, CLMFD.sCh_source]; exact UJ_iff hM hG hc _ m.1
    refine ⟨(⟨c, hc.1⟩, Finset.univ.filter fun i => o i ∈ J), h3, fun m hm => funext fun i => ?_⟩
    rw [h2 _ ((h3 m).2 hm) i, CLMFD.sCh_apply]
    rw [CLMFD.sCh_source] at hm
    exact (WJ_iff hM hG hc _ w).1 hw m.1 hm i
  · rintro ⟨⟨⟨c, hc⟩, β⟩, h1, h2⟩
    obtain ⟨s, o, h⟩ := hG.vert c hc
    refine ⟨s, o '' (β : Set B), o, wJ T o (⟨c, hc⟩, β), (WJ_iff hM hG h β _).2 fun z _ i => wJ_apply o _ z i, ?_, fun p hp i => ?_⟩
    · ext p; obtain ⟨m, rfl⟩ := (BRCHART.Th cs χ hS).surjective p
      rw [h1, CLMFD.sCh_source]; exact (UJ_iff hM hG h β m.1).symm
    · obtain ⟨m, rfl⟩ := (BRCHART.Th cs χ hS).surjective p
      rw [h2 m ((h1 m).1 hp), CLMFD.sCh_apply]
      exact (wJ_apply o _ m.1 i).symm

/-- the clauses of Proposition 10.10 -/
theorem stab_BR (hM : IsIrreducible M) (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) :
    ∃ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o₀ T ∧ (∀ T', JOIN68.IsTheta cs χ A s₀ o₀ T' → T' = T) ∧
      (∀ s : A.V, ∃ (c : B → B →₀ ℝ) (o : B ≃ A.I s), Lists χ c ∧ ∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) ∧
      (∀ c, Lists χ c → ∃ (s : A.V) (o : B ≃ A.I s), ∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) ∧
      (∀ (s : A.V) (c : B → B →₀ ℝ) (hc : Lists χ c) (o : B ≃ A.I s), (∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) → ∀ β : Finset B,
        (fun z : TT χ × TT χ => (T z.1, T z.2)) '' UA χ hc β = UJ A s (o '' (β : Set B)) ∧
        (∃ w, IsWJ A s (o '' (β : Set B)) w) ∧
        ∀ w, IsWJ A s (o '' (β : Set B)) w → (∀ w', IsWJ A s (o '' (β : Set B)) w' → Set.EqOn w w' (UJ A s (o '' (β : Set B)))) ∧ ContinuousOn w (UJ A s (o '' (β : Set B))) ∧
          ∀ K, IsK χ c K → ∀ z ∈ UA χ hc β, ∀ i, w (T z.1, T z.2) (o i) = wC χ c K z i) ∧
      (∀ (s : A.V) (J : Set (A.I s)) (o : B ≃ A.I s), ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChartJ A e ∧ (Subtype.val '' e.source : Set (A.X × A.X)) = UJ A s J ∧ ∀ w, IsWJ A s J w → ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i)) ∧
      (∃ c : ChartedSpace (B → ℂ) A.S, c.atlas = {e | IsChartJ A e}) ∧
      ∀ c : ChartedSpace (B → ℂ) A.S, c.atlas = {e | IsChartJ A e} →
        letI := c
        letI := CLMFD.sCharted χ hM
        IsManifold 𝓘(ℂ, B → ℂ) ω A.S ∧ ∃ Θ : CS χ ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S, ∀ z, (Θ z).1 = (T z.1.1, T z.1.2) := by
  classical
  obtain ⟨-, ⟨Ψ, -, -, -, h5⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  obtain ⟨T, hT, -⟩ := h5 A s₀ o₀ he
  have hG := BRCHART.good_of cs χ T hM he hT
  have hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := HOLALL.theta_S hM he hT
  have hU := BRCHART.unitProof_BRCHART B W M cs hM χ A s₀ o₀ he
  have hset : {e : OpenPartialHomeomorph A.S (B → ℂ) | IsChartJ A e} = {e | BRCHART.IsChart A e} := Set.ext fun e => chartJ_iff hM hG hS e
  refine ⟨T, hT, fun T' hT' => ?_, fun s => ?_, fun c hc => ?_, fun s c hc o h => ?_, fun s J o => ?_, ?_, fun c hc => ?_⟩
  · refine Homeomorph.ext fun φ => BRCHART.X_ext s₀ (funext fun j => ?_)
    obtain ⟨i, rfl⟩ := o₀.surjective j
    have h1 := (isG_GG cs χ hM (lists_O cs χ)).2 rfl
    rw [hT' _ h1, hT _ h1]
  · obtain ⟨o⟩ := hG.num s
    obtain ⟨c, h⟩ := hG.list s o
    exact ⟨c, o, h.1, h.2⟩
  · obtain ⟨s, o, h⟩ := hG.vert c hc
    exact ⟨s, o, h.2⟩
  · intro β
    have hv : Vx cs χ T s o c := ⟨hc, h⟩
    refine ⟨UJ_image hM hG hv β, ⟨wJ T o (⟨c, hc⟩, β), (WJ_iff hM hG hv β _).2 fun z _ i => wJ_apply o _ z i⟩, fun w hw => ?_⟩
    have h1 := (WJ_iff hM hG hv β w).1 hw
    have huq : ∀ w', IsWJ A s (o '' (β : Set B)) w' → Set.EqOn w w' (UJ A s (o '' (β : Set B))) := fun w' hw' p hp => by
      obtain ⟨x, y⟩ := p
      obtain ⟨φ, rfl⟩ := T.surjective x
      obtain ⟨ψ, rfl⟩ := T.surjective y
      have hz := (UJ_iff hM hG hv β (φ, ψ)).1 hp
      funext j; obtain ⟨i, rfl⟩ := o.surjective j
      exact (h1 (φ, ψ) hz i).trans ((WJ_iff hM hG hv β w').1 hw' (φ, ψ) hz i).symm
    refine ⟨huq, ?_, fun K hK z hz i => ?_⟩
    · exact (wJ_cont (T := T) o (⟨c, hc⟩, β)).continuousOn.congr (huq _ ((WJ_iff hM hG hv β _).2 fun z _ i => wJ_apply o _ z i))
    · obtain rfl := (isK_GG hM hc K).1 hK
      exact h1 z hz i
  · obtain ⟨c, h⟩ := hG.list s o
    obtain ⟨e, h1, h2⟩ := BRCHART.moved_ex (BRCHART.Th cs χ hS) (CLMFD.sCh χ hM (⟨c, h.1⟩, Finset.univ.filter fun i => o i ∈ J))
    have h3 : e.source = {p | p.1 ∈ UJ A s J} := by
      ext p; obtain ⟨m, rfl⟩ := (BRCHART.Th cs χ hS).surjective p
      rw [h1, CLMFD.sCh_source]
      have h7 := UJ_iff hM hG h (Finset.univ.filter fun i => o i ∈ J) m.1
      rw [← J_image o J] at h7
      exact h7.symm
    refine ⟨e, (chartJ_iff hM hG hS e).2 ((BRCHART.chart_iff cs χ hM hG hS e).2 ⟨_, h1, h2⟩), ?_, fun w hw p hp i => ?_⟩
    · rw [h3]; ext p
      constructor
      · rintro ⟨p', hp', rfl⟩; exact hp'
      · intro hp
        refine ⟨⟨p, ?_⟩, hp, rfl⟩
        obtain ⟨x, y⟩ := p
        obtain ⟨φ, rfl⟩ := T.surjective x
        obtain ⟨ψ, rfl⟩ := T.surjective y
        have h7 := UJ_iff hM hG h (Finset.univ.filter fun i => o i ∈ J) (φ, ψ)
        rw [← J_image o J] at h7
        exact (hS (φ, ψ)).1 ((CS_iff cs χ hM _).2 ⟨_, h7.1 hp⟩)
    · obtain ⟨m, rfl⟩ := (BRCHART.Th cs χ hS).surjective p
      have hm := (h1 m).1 hp
      rw [h2 m hm, CLMFD.sCh_apply]
      rw [CLMFD.sCh_source] at hm
      have h7 := WJ_iff hM hG h (Finset.univ.filter fun i => o i ∈ J) w
      rw [← J_image o J] at h7
      exact (h7.1 hw m.1 hm i).symm
  · rw [hset]; exact hU.2.2.2.1
  · have h1 := hU.2.2.2.2 c (hc.trans hset)
    exact ⟨h1.1, (h1.2.1 T hT).1⟩

/-- the clauses of Theorem 10.9, all for one map -/
theorem stab_hol (hM : IsIrreducible M) (χ : Bicolouring cs) :
    letI := CLMFD.sCharted χ hM
    (IsManifold 𝓘(ℂ, B → ℂ) ω (CS χ) ∧ T2Space (CS χ) ∧ SecondCountableTopology (CS χ) ∧ Module.finrank ℂ (B → ℂ) = Fintype.card B ∧
      (∀ e : OpenPartialHomeomorph (CS χ) (B → ℂ), e ∈ atlas (B → ℂ) (CS χ) → ∃ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), e.source = {s | s.1 ∈ UA χ hc β} ∧ ∀ K, IsK χ c K → ∀ s, e s = wC χ c K s.1) ∧
      ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), ∃ e ∈ atlas (B → ℂ) (CS χ), e.source = {s | s.1 ∈ UA χ hc β} ∧ ∀ K, IsK χ c K → ∀ s, e s = wC χ c K s.1) ∧
    ∃ Ψ : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CS χ,
      (IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (fun e : Reg cs => Ψ (oc cs e)) ∧ (∀ (e : Reg cs) (g : W), g • e = e → g = 1) ∧ IsQuotientCoveringMap (fun e : Reg cs => Ψ (oc cs e)) W ∧
        ∀ y : Orb cs, Function.Bijective (FundamentalGroup.map (⟨Ψ, Ψ.continuous⟩ : C(Orb cs, CS χ)) y)) ∧
      (∀ (x : Reg cs) (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B) (K : B → Lbl cs → ℝ), IsK χ c K → (Ψ (oc cs x)).1 ∈ UA χ hc β →
        ∃ p : B → (B → ℂ) → ℂ, (∀ᶠ x' : Reg cs in 𝓝 x, ∀ i, wC χ c K (Ψ (oc cs x')).1 i = p i (vc cs x'.1)) ∧
          LinearIndependent ℂ (fun i => ((p i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs x.1)) ℂ)) ∧
          (Submodule.span ℂ (Set.range fun i => ((p i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs x.1)) ℂ)) : Set (Germ (𝓝 (vc cs x.1)) ℂ)) = SolGerms cs χ (vc cs x.1)) ∧
      ∀ (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) → ∀ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ o₀ T →
        ∀ c : ChartedSpace (B → ℂ) A.S, c.atlas = {e | IsChartJ A e} → letI := c
          ∃ Ω : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ A.S, ∀ x, (Ω x).1 = (T (Ψ x).1.1, T (Ψ x).1.2) := by
  let _ := CLMFD.sCharted χ hM
  obtain ⟨m1, m2, m3, m4, m5⟩ := ((CLMFD.unitProof_CLMFD B W M cs).2.2.2.1 χ hM).1
  have hfree := (CLMFD.unitProof_CLMFD B W M cs).1
  have key : ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (β : Finset B), (CLMFD.sCh χ hM (⟨c, hc⟩, β)).source = {s | s.1 ∈ UA χ hc β} ∧ ∀ K, IsK χ c K → ∀ s, CLMFD.sCh χ hM (⟨c, hc⟩, β) s = wC χ c K s.1 := fun c hc β =>
    ⟨(m5 _).1, fun K hK s => by obtain rfl := (isK_GG hM hc K).1 hK; exact (m5 _).2 s⟩
  refine ⟨⟨m1, m2, m3, by simp, fun e he => ?_, fun c hc β => ⟨_, (m4 _).2 ⟨_, rfl⟩, key c hc β⟩⟩, ?_⟩
  · obtain ⟨α, rfl⟩ := (m4 e).1 he
    exact ⟨α.1.1, α.1.2, α.2, key _ _ _⟩
  obtain ⟨-, ⟨Ψ, h1, ⟨h2, h3⟩, h4, h5⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  have hPer := CLMFD.per_of_hol hM (Φ := Ψ.toHomeomorph) Ψ.symm.contMDiff h1
  refine ⟨Ψ, ⟨h2, hfree, h3, h4⟩, fun x c hc β K hK hx => ?_, fun A s₀ o₀ he T hT c hc => ?_⟩
  · obtain rfl := (isK_GG hM hc K).1 hK
    obtain ⟨G, g1, g2, g3, -⟩ := hPer x (⟨c, hc⟩, β) hx
    exact ⟨fun i z => G z i, g1.mono fun x' h i => congrFun h i, germs_basis (e := x) (g := G) ⟨g2, g3⟩⟩
  · let _ := c
    have hG := BRCHART.good_of cs χ T hM he hT
    have hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := HOLALL.theta_S hM he hT
    have hset : {e : OpenPartialHomeomorph A.S (B → ℂ) | IsChartJ A e} = {e | BRCHART.IsChart A e} := Set.ext fun e => chartJ_iff hM hG hS e
    obtain ⟨Θ, hΘ⟩ := (((BRCHART.unitProof_BRCHART B W M cs hM χ A s₀ o₀ he).2.2.2.2 c (hc.trans hset)).2.1 T hT).1
    exact ⟨Ψ.trans Θ, fun x => hΘ (Ψ x)⟩

end PB
end FLISO3

/-! ## Part C: complex conjugation on `V_ℂ`, on the orbits and on the solutions -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open FANCHAR (Lists lft time mem_ap)

section Cj
variable {B : Type} [Fintype B]

/-- complex conjugation in the coordinates -/
def bar (z : B → ℂ) : B → ℂ := fun i => starRingEnd ℂ (z i)

theorem bar_bar (z : B → ℂ) : bar (bar z) = z := funext fun i => Complex.conj_conj _
theorem bar_add (z w : B → ℂ) : bar (z + w) = bar z + bar w := funext fun i => map_add _ _ _
theorem bar_smul (c : ℂ) (z : B → ℂ) : bar (c • z) = starRingEnd ℂ c • bar z := funext fun i => map_mul _ _ _
theorem bar_zero : bar (0 : B → ℂ) = 0 := funext fun i => map_zero _
theorem bar_sub (z w : B → ℂ) : bar (z - w) = bar z - bar w := funext fun i => map_sub _ _ _
theorem bar_cont : Continuous (bar : (B → ℂ) → B → ℂ) := continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
theorem bar_norm (z : B → ℂ) : ‖bar z‖ = ‖z‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [show ‖bar z i‖ = ‖z i‖ from Complex.norm_conj _]; exact norm_le_pi_norm z i
  · rw [show ‖z i‖ = ‖bar z i‖ from (Complex.norm_conj _).symm]; exact norm_le_pi_norm (bar z) i

/-- `f̄(z) = conj f(conj z)` -/
noncomputable def cf (f : (B → ℂ) → ℂ) (z : B → ℂ) : ℂ := starRingEnd ℂ (f (bar z))

noncomputable def cL (L : (B → ℂ) →L[ℂ] ℂ) : (B → ℂ) →L[ℂ] ℂ where
  toFun v := starRingEnd ℂ (L (bar v))
  map_add' v w := by rw [bar_add, map_add, map_add]
  map_smul' c v := by rw [bar_smul, map_smul, smul_eq_mul, map_mul, Complex.conj_conj]; rfl
  cont := Complex.continuous_conj.comp (L.continuous.comp bar_cont)

theorem cf_deriv {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : DifferentiableAt ℂ f (bar z)) : HasFDerivAt (cf f) (cL (fderiv ℂ f (bar z))) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 := hasFDerivAt_iff_isLittleO_nhds_zero.1 h.hasFDerivAt
  have h2 : Tendsto (bar : (B → ℂ) → B → ℂ) (𝓝 0) (𝓝 0) := by have := (bar_cont (B := B)).tendsto 0; rwa [bar_zero] at this
  have h3 := h1.comp_tendsto h2
  refine Asymptotics.IsLittleO.of_norm_norm ((h3.norm_norm).congr (fun v => ?_) fun v => bar_norm v)
  show ‖f (bar z + bar v) - f (bar z) - fderiv ℂ f (bar z) (bar v)‖ = ‖starRingEnd ℂ (f (bar (z + v))) - starRingEnd ℂ (f (bar z)) - starRingEnd ℂ (fderiv ℂ f (bar z) (bar v))‖
  rw [bar_add, ← map_sub, ← map_sub, Complex.norm_conj]

theorem cf_fderiv {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : DifferentiableAt ℂ f (bar z)) (v : B → ℂ) : fderiv ℂ (cf f) z v = starRingEnd ℂ (fderiv ℂ f (bar z) (bar v)) := by
  rw [(cf_deriv h).fderiv]; rfl

/-- the conjugate power series -/
noncomputable def cP (p : FormalMultilinearSeries ℂ (B → ℂ) ℂ) : FormalMultilinearSeries ℂ (B → ℂ) ℂ := fun n =>
  { toFun := fun v => starRingEnd ℂ (p n fun i => bar (v i))
    map_update_add' := fun v i x y => by
      have h : ∀ x, (fun j => bar (Function.update v i x j)) = Function.update (fun j => bar (v j)) i (bar x) := fun x => by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [h, h, h, bar_add, (p n).map_update_add, map_add]
    map_update_smul' := fun v i c x => by
      have h : ∀ x, (fun j => bar (Function.update v i x j)) = Function.update (fun j => bar (v j)) i (bar x) := fun x => by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [h, h, bar_smul, (p n).map_update_smul, smul_eq_mul, map_mul, Complex.conj_conj]; rfl
    cont := Complex.continuous_conj.comp ((p n).cont.comp (continuous_pi fun i => bar_cont.comp (continuous_apply i))) }

theorem cP_apply (p : FormalMultilinearSeries ℂ (B → ℂ) ℂ) (n : ℕ) (v : Fin n → B → ℂ) : cP p n v = starRingEnd ℂ (p n fun i => bar (v i)) := rfl

theorem cP_norm (p : FormalMultilinearSeries ℂ (B → ℂ) ℂ) (n : ℕ) : ‖cP p n‖ ≤ ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [cP_apply, Complex.norm_conj]
  refine ((p n).le_opNorm _).trans (le_of_eq ?_)
  simp only [bar_norm]

theorem cf_an {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : AnalyticAt ℂ f (bar z)) : AnalyticAt ℂ (cf f) z := by
  obtain ⟨p, r, hp⟩ := h
  refine ⟨cP p, r, ⟨hp.r_le.trans ?_, hp.r_pos, fun {y} hy => ?_⟩⟩
  · exact FormalMultilinearSeries.radius_le_of_le fun n => cP_norm p n
  · have hy' : bar y ∈ Metric.eball (0 : B → ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, bar_norm, ofReal_norm, ← edist_zero_right]; exact hy
    have h1 := (hp.hasSum hy').map (starRingEnd ℂ) Complex.continuous_conj
    have h2 : cf f (z + y) = starRingEnd ℂ (f (bar z + bar y)) := by unfold cf; rw [bar_add]
    rw [h2]
    exact h1
end Cj

section Cs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem bar_cv (u : B →₀ ℝ) : bar (cv u) = cv u := funext fun i => Complex.conj_ofReal _

theorem pr_bar (u : B →₀ ℝ) (z : B → ℂ) : pr M u (bar z) = starRingEnd ℂ (pr M u z) := by
  unfold pr; rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [bar]

/-- **the conjugate of a solution is a solution** -/
theorem sol_bar {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSol cs χ f (bar z)) : IsSol cs χ (cf f) z := by
  refine ⟨cf_an h.1, ?_⟩
  have hb : Tendsto (bar : (B → ℂ) → B → ℂ) (𝓝 z) (𝓝 (bar z)) := bar_cont.tendsto z
  filter_upwards [hb.eventually h.2, hb.eventually h.1.eventually_analyticAt, (hb.eventually h.1.eventually_analyticAt).eventually_nhds] with y ⟨h1, h2⟩ h3 h4
  constructor
  · intro ξ η
    have e1 : (fun w => fderiv ℂ (cf f) w η) =ᶠ[𝓝 y] cf (fun w => fderiv ℂ f w (bar η)) := h4.mono fun w hw => cf_fderiv hw.differentiableAt η
    have hd : DifferentiableAt ℂ (fun w => fderiv ℂ f w (bar η)) (bar y) := h3.fderiv.differentiableAt.clm_apply (differentiableAt_const _)
    rw [e1.fderiv_eq, cf_fderiv hd, h1, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [map_mul, map_div₀, map_mul, pr_bar, pr_bar, pr_bar, Complex.conj_conj, Complex.conj_conj, Complex.conj_conj, cf_fderiv h3.differentiableAt, bar_cv]
    · exact map_zero _
  · rw [cf_fderiv h3.differentiableAt, h2, map_mul]
    congr 1
    have h9 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
    simp [h9]

/-- conjugation on `V_ℂ` -/
def cjV (e : VC cs) : VC cs := ((e.1, -e.2) : (B → ℝ) × (B → ℝ))

theorem vc_cj (e : VC cs) : vc cs (cjV e) = bar (vc cs e) := funext fun i => by
  show ((e.1 i : ℂ) + ((-e.2 i : ℝ) : ℂ) * Complex.I) = starRingEnd ℂ ((e.1 i : ℂ) + (e.2 i : ℂ) * Complex.I)
  simp

theorem cj_cj (e : VC cs) : cjV (cjV e) = e := Prod.ext rfl (neg_neg _)

theorem cj_smul (g : W) (e : VC cs) : cjV (g • e) = g • cjV e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  have h : ∀ v : (B →₀ ℝ) × (B →₀ ℝ), cjV (toVC cs v) = toVC cs (v.1, -v.2) := fun v => Prod.ext rfl (funext fun i => rfl)
  rw [smul_toVC, h, h, smul_toVC]
  show toVC cs (F16.CoxeterSystem.geometricRepresentation cs g v.1, -(F16.CoxeterSystem.geometricRepresentation cs g v.2)) = toVC cs (F16.CoxeterSystem.geometricRepresentation cs g v.1, F16.CoxeterSystem.geometricRepresentation cs g (-v.2))
  rw [map_neg]

theorem cj_cont : Continuous (cjV : VC cs → VC cs) := (continuous_fst (X := B → ℝ) (Y := B → ℝ)).prodMk (continuous_snd (X := B → ℝ) (Y := B → ℝ)).neg

theorem cj_reg {e : VC cs} (h : e ∈ Reg cs) : cjV e ∈ Reg cs := fun t ht h1 => h t ht (by
  rw [← cj_smul] at h1
  have := congrArg cjV h1
  rwa [cj_cj, cj_cj] at this)

/-- conjugation on the regular points -/
def cjR (e : Reg cs) : Reg cs := ⟨cjV e.1, cj_reg e.2⟩
theorem cjR_cjR (e : Reg cs) : cjR (cjR e) = e := Subtype.ext (cj_cj _)
theorem cjR_cont : Continuous (cjR : Reg cs → Reg cs) := (cj_cont.comp continuous_subtype_val).subtype_mk _
theorem vc_cjR (e : Reg cs) : vc cs (cjR e).1 = bar (vc cs e.1) := vc_cj _

/-- conjugation on the orbits -/
noncomputable def cjO : Orb cs → Orb cs := Quotient.lift (fun e => oc cs (cjR e)) fun a b h => by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
  exact (oc_eq cs).2 ⟨g, by rw [← hg]; exact (cj_smul g b.1).symm⟩

theorem cjO_oc (e : Reg cs) : cjO (oc cs e) = oc cs (cjR e) := rfl
theorem cjO_cjO (u : Orb cs) : cjO (cjO u) = u := by obtain ⟨e, rfl⟩ := oc_surj cs u; rw [cjO_oc, cjO_oc, cjR_cjR]
theorem cjO_cont : Continuous (cjO : Orb cs → Orb cs) := (oc_quot cs).isQuotientMap.continuous_iff.2 ((oc_cont cs).comp cjR_cont)

/-- conjugation on the orbits as a homeomorphism -/
noncomputable def cjH : Orb cs ≃ₜ Orb cs where
  toFun := cjO
  invFun := cjO
  left_inv := cjO_cjO
  right_inv := cjO_cjO
  continuous_toFun := cjO_cont
  continuous_invFun := cjO_cont

/-- `z ↦ i conj z` in the coordinates; it exchanges `z_C` and `w_C` -/
noncomputable def ib (z : B → ℂ) : B → ℂ := Complex.I • bar z
theorem ib_ib (z : B → ℂ) : ib (ib z) = z := by
  unfold ib; rw [bar_smul, bar_bar, smul_smul, Complex.conj_I]; simp
theorem ib_cont : Continuous (ib : (B → ℂ) → B → ℂ) := bar_cont.const_smul Complex.I
theorem ib_apply (z : B → ℂ) (i : B) : ib z i = Complex.I * starRingEnd ℂ (z i) := rfl

/-- the frame `i conj f(conj z)` -/
noncomputable def cg (f : (B → ℂ) → B → ℂ) (z : B → ℂ) : B → ℂ := ib (f (bar z))

theorem cg_cg (f : (B → ℂ) → B → ℂ) : cg (cg f) = f := funext fun z => by unfold cg; rw [bar_bar, ib_ib]

theorem frame_bar {f : (B → ℂ) → B → ℂ} {e : Reg cs} (h : CLMAXI.IsFrame cs χ f (cjR e)) : CLMAXI.IsFrame cs χ (cg f) e := by
  have h0 := h.1
  rw [vc_cjR] at h0
  have h1 : ∀ i, IsSol cs χ (cf fun z => f z i) (vc cs e.1) := fun i => sol_bar (h0 i)
  have h2 : ∀ i, (fun z => cg f z i) = fun z => Complex.I * cf (fun z => f z i) z := fun i => rfl
  have h3 : ∀ i, IsSol cs χ (fun z => cg f z i) (vc cs e.1) := fun i => by
    have h5 : IsSol cs χ (fun _ => (0 : ℂ)) (vc cs e.1) := ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => by simp, by simp⟩⟩
    classical
    have h4 := (sol_comb cs χ h5 (G := fun z j => cf (fun z => f z j) z) h1 (fun j => if j = i then -Complex.I else 0)).1
    rw [h2]
    convert h4 using 2 with z
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]; ring
  refine ⟨h3, ?_⟩
  obtain ⟨E, hE⟩ := h.2
  rw [vc_cjR] at hE
  have hd : ∀ i, DifferentiableAt ℂ (fun z => f z i) (bar (vc cs e.1)) := fun i => (h0 i).1.differentiableAt
  have h6 : ∀ v i, fderiv ℂ (cg f) (vc cs e.1) v i = Complex.I * starRingEnd ℂ (E (bar v) i) := fun v i => by
    have h7 : HasFDerivAt (cg f) (ContinuousLinearMap.pi fun i => Complex.I • cL (fderiv ℂ (fun z => f z i) (bar (vc cs e.1)))) (vc cs e.1) :=
      hasFDerivAt_pi.2 fun i => (cf_deriv (hd i)).const_mul Complex.I
    rw [h7.fderiv]
    show Complex.I * starRingEnd ℂ (fderiv ℂ (fun z => f z i) (bar (vc cs e.1)) (bar v)) = _
    rw [show (E (bar v)) = fderiv ℂ f (bar (vc cs e.1)) (bar v) from by rw [← hE]; rfl]
    have h10 : HasFDerivAt f (ContinuousLinearMap.pi fun i => fderiv ℂ (fun z => f z i) (bar (vc cs e.1))) (bar (vc cs e.1)) := hasFDerivAt_pi.2 fun i => (hd i).hasFDerivAt
    rw [h10.fderiv]; rfl
  have hinj : Function.Injective (fderiv ℂ (cg f) (vc cs e.1)) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h8 : E (bar v) = 0 := funext fun i => by
      have := h6 v i
      rw [hv] at this
      have h9 : starRingEnd ℂ (E (bar v) i) = 0 := by
        rcases mul_eq_zero.1 this.symm with h | h
        · exact absurd h Complex.I_ne_zero
        · exact h
      exact (map_eq_zero _).1 h9
    have h9 : bar v = 0 := E.injective (by rw [h8, map_zero])
    rw [← bar_bar v, h9, bar_zero]
  have hbij : Function.Bijective (fderiv ℂ (cg f) (vc cs e.1)).toLinearMap := ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℂ (cg f) (vc cs e.1)).toLinearMap)).1 hinj⟩
  exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, by ext v; rfl⟩

end Cs
end FLISO3

/-! ## Part D: frames of a map to the orbits, for one coordinate map; Lemma VI.38 (2), (3), (4) for general coordinates -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq)
open FANCHAR (Lists)

section Fr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {S : Type} [TopologicalSpace S]

variable {c c' : S → B → ℂ} {G G' : S → Orb cs} {s : S} {e e' : Reg cs} {f f' : (B → ℂ) → B → ℂ}

theorem Fr.val (h : Fr cs χ c G s e f) : c s = f (rv cs e) := h.2.2.self_of_nhds h.1

theorem Fr.congr (h : Fr cs χ c G s e f) (hc : c' =ᶠ[𝓝 s] c) (hG : G' =ᶠ[𝓝 s] G) (hf : f' =ᶠ[𝓝 (rv cs e)] f) : Fr cs χ c' G' s e f' := by
  refine ⟨hG.self_of_nhds.trans h.1, ⟨fun i => ?_, ?_⟩, ?_⟩
  · have h1 := h.2.1.1 i
    have h2 : (fun z => f' z i) =ᶠ[𝓝 (vc cs e.1)] fun z => f z i := hf.mono fun z hz => congrFun hz i
    refine ⟨h1.1.congr h2.symm, ?_⟩
    filter_upwards [h1.2, h2.eventuallyEq_nhds] with z ⟨a1, a2⟩ h3
    refine ⟨fun ξ η => ?_, ?_⟩
    · have h4 : (fun w => fderiv ℂ (fun z => f' z i) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ (fun z => f z i) w η := (h3.fderiv (𝕜 := ℂ)).mono fun w hw => congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L η) hw
      rw [h4.fderiv_eq, a1, h3.fderiv_eq]
    · rw [h3.fderiv_eq, a2]; exact congrArg _ h3.self_of_nhds.symm
  · rw [show vc cs e.1 = rv cs e from rfl, hf.fderiv_eq]; exact h.2.1.2
  · have h1 : ∀ᶠ p : S × Reg cs in 𝓝 (s, e), c' p.1 = c p.1 ∧ G' p.1 = G p.1 := (continuous_fst.tendsto (s, e)).eventually (hc.and hG)
    have h2 : ∀ᶠ p : S × Reg cs in 𝓝 (s, e), f' (rv cs p.2) = f (rv cs p.2) := (continuous_snd.tendsto (s, e)).eventually ((rv_emb.continuous.tendsto e).eventually hf)
    filter_upwards [h.2.2, h1, h2] with p a1 a2 a3 a4
    rw [a2.1, a1 (a2.2.symm.trans a4)]; exact a3.symm

/-- the same frame at the points near `s`, with the lift near `e` -/
theorem Fr.near_mem (h : Fr cs χ c G s e f) : ∀ᶠ p : S × Reg cs in 𝓝 (s, e), G p.1 = oc cs p.2 → Fr cs χ c G p.1 p.2 f := by
  filter_upwards [h.2.2.eventually_nhds, (continuous_snd.tendsto (s, e)).eventually (frame_ev h.2.1)] with p a1 a2 a3 using ⟨a3, a2, a1⟩

/-- lifts exist near `s` -/
theorem lift_near (hG : ContinuousAt G s) (h : G s = oc cs e) {P : Reg cs → Prop} (hP : ∀ᶠ e' in 𝓝 e, P e') : ∀ᶠ s' in 𝓝 s, ∃ e', P e' ∧ G s' = oc cs e' := by
  have h1 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', P e' ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds hP
  rw [← h] at h1
  exact (hG.eventually h1).mono fun s' ⟨e', a, b⟩ => ⟨e', a, b.symm⟩

theorem Fr.near (h : Fr cs χ c G s e f) (hG : ContinuousAt G s) {P : Reg cs → Prop} (hP : ∀ᶠ e' in 𝓝 e, P e') : ∀ᶠ s' in 𝓝 s, ∃ e', P e' ∧ Fr cs χ c G s' e' f := by
  have h1 := h.near_mem
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h1
  filter_upwards [hp1, lift_near hG h.1 (hP.and hp2)] with s' a1 ⟨e', ⟨a2, a3⟩, a4⟩ using ⟨e', a2, hp a1 a3 a4⟩

/-- the points over `G(s)` are equivalent -/
theorem Fr.move (h : Fr cs χ c G s e f) (he : oc cs e = oc cs e') : ∃ a : W, a • e' = e ∧ Fr cs χ c G s e' fun z => f (LINEZ.gC cs a z) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  obtain ⟨a, ha⟩ := (oc_eq cs).1 he
  have hv : LINEZ.gC cs a (vc cs e'.1) = vc cs e.1 := by rw [LINEZ.gC_vc, ha]
  have h7 : a • e' = e := Subtype.ext ha
  refine ⟨a, h7, h1.trans he, ⟨fun i => ?_, ?_⟩, ?_⟩
  · exact CLORTH.sol_gC cs a (f := fun z => f z i) (by rw [hv]; exact h2 i)
  · obtain ⟨E, hE⟩ := h3
    refine ⟨(CLORTH.gE cs a).trans E, ?_⟩
    have h5 : HasFDerivAt f (E : (B → ℂ) →L[ℂ] (B → ℂ)) (LINEZ.gC cs a (vc cs e'.1)) := by
      rw [hv, hE]; exact (differentiableAt_pi.2 fun i => (h2 i).1.differentiableAt).hasFDerivAt
    exact (h5.comp (vc cs e'.1) (LINEZ.gC cs a).hasFDerivAt).fderiv.symm
  · have h6 : Continuous fun p : S × Reg cs => (p.1, a • p.2) := continuous_fst.prodMk ((continuous_const_smul a).comp continuous_snd)
    have h8 := h6.tendsto (s, e')
    simp only [h7] at h8
    filter_upwards [h8.eventually h4] with p h9 h10
    have h11 : oc cs (a • p.2) = oc cs p.2 := (oc_eq cs).2 ⟨a, rfl⟩
    have h12 := h9 (h10.trans h11.symm)
    show c p.1 = f (LINEZ.gC cs a (vc cs p.2.1))
    rw [LINEZ.gC_vc]; exact h12

/-- the coordinates are open near each point -/
def OpC (c : S → B → ℂ) : Prop := IsOpenEmbedding c

/-- **a map with a frame is open**: all points near `e` are over values of `G` near `s` -/
theorem Fr.open (hc : IsOpenEmbedding c) (h : Fr cs χ c G s e f) (hG : ContinuousAt G s) {P : S → Prop} (hP : ∀ᶠ s' in 𝓝 s, P s') : ∀ᶠ e' in 𝓝 e, ∃ s', P s' ∧ G s' = oc cs e' ∧ c s' = f (rv cs e') := by
  obtain ⟨H, hH1, hH2⟩ := frame_inv h.2.1
  have hS : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ H.source := ev_iff.2 (H.open_source.mem_nhds hH1)
  -- the points near `s` have a lift in the domain of the local inverse, with the value `c`
  have h1 : ∀ᶠ s' in 𝓝 s, P s' ∧ ∃ e'', rv cs e'' ∈ H.source ∧ Fr cs χ c G s' e'' f := hP.and (h.near hG hS)
  have h2 : ∀ᶠ w in 𝓝 (c s), ∃ s', (P s' ∧ ∃ e'', rv cs e'' ∈ H.source ∧ Fr cs χ c G s' e'' f) ∧ c s' = w := by
    exact hc.isOpenMap.image_mem_nhds h1
  have h3 : ContinuousAt (fun e' => f (rv cs e')) e := ContinuousAt.comp (g := f) (f := rv cs) (frame_an h.2.1).continuousAt rv_emb.continuous.continuousAt
  have h4 : Tendsto (fun e' => f (rv cs e')) (𝓝 e) (𝓝 (c s)) := by rw [h.val]; exact h3
  filter_upwards [h4.eventually h2, hS] with e' ⟨s', ⟨a1, e'', a2, a3⟩, a4⟩ a5
  have h5 : rv cs e'' = rv cs e' := H.injOn a2 a5 (by rw [hH2, hH2, ← a4, ← a3.val])
  have h6 : e'' = e' := rv_emb.injective h5
  exact ⟨s', a1, h6 ▸ a3.1, a4⟩

/-- the analytic continuation of an equality of two frames in a ball -/
theorem an_eq {x : B → ℂ} (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) : ∀ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] f' → f =ᶠ[𝓝 x] f' := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually_analyticAt.and h'.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy hyy
  have h1 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) (convex_ball x r).isPreconnected hy hyy
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz using h1 hz

/-- two maps with one lift, one frame and the same coordinates are equal near the point -/
theorem Fr.same (h : Fr cs χ c G s e f) (h' : Fr cs χ c G' s e f) (hG : ContinuousAt G s) (hG' : ContinuousAt G' s) : G =ᶠ[𝓝 s] G' := by
  obtain ⟨H, hH1, hH2⟩ := frame_inv h.2.1
  have hS : ∀ᶠ e' in 𝓝 e, rv cs e' ∈ H.source := ev_iff.2 (H.open_source.mem_nhds hH1)
  filter_upwards [h.near hG hS, h'.near hG' hS] with s' ⟨e1, a1, a2⟩ ⟨e2, b1, b2⟩
  have h5 : rv cs e1 = rv cs e2 := H.injOn a1 b1 (by rw [hH2, hH2, ← a2.val, ← b2.val])
  rw [a2.1, b2.1, rv_emb.injective h5]

/-- the frame at a point is determined by the map and the coordinates -/
theorem Fr.det (hc : IsOpenEmbedding c) (h : Fr cs χ c G s e f) (h' : Fr cs χ c' G' s e f') (hG : ContinuousAt G s) (hGG : G =ᶠ[𝓝 s] G') (hcc : c =ᶠ[𝓝 s] c') : f =ᶠ[𝓝 (rv cs e)] f' := by
  have h1 := h'.2.2
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h1
  refine ev_iff.1 ?_
  filter_upwards [h.open hc hG (hp1.and (hGG.and hcc)), hp2] with e' ⟨s', ⟨a1, a2, a3⟩, a4, a5⟩ a6
  rw [← a5, a3]
  exact hp a1 a6 (a2 ▸ a4)

/-- if two maps with the same coordinates and one lift agree near one point near `s`, they agree near `s`, with one frame -/
theorem Fr.uniq (hM : IsIrreducible M) (hc : IsOpenEmbedding c) (h : Fr cs χ c G s e f) (h' : Fr cs χ c G' s e f') (hG : ∀ᶠ s' in 𝓝 s, ContinuousAt G s') (hG' : ∀ᶠ s' in 𝓝 s, ContinuousAt G' s') :
    ∀ᶠ s' in 𝓝 s, G =ᶠ[𝓝 s'] G' → f =ᶠ[𝓝 (rv cs e)] f' ∧ G =ᶠ[𝓝 s] G' := by
  obtain ⟨U, hU, hi⟩ := CLCOVER.oc_inj hM χ e
  have h1 : ∀ᶠ e' in 𝓝 e, e' ∈ U ∧ (f =ᶠ[𝓝 (rv cs e')] f' → f =ᶠ[𝓝 (rv cs e)] f') := (show ∀ᶠ e' in 𝓝 e, e' ∈ U from hU).and (ev_iff.2 (an_eq (frame_an h.2.1) (frame_an h'.2.1)))
  filter_upwards [h.near hG.self_of_nhds h1, h'.near hG'.self_of_nhds h1, hG] with s' ⟨e1, ⟨a1, a2⟩, a3⟩ ⟨e2, ⟨b1, b2⟩, b3⟩ hs hs'
  have h2 : e1 = e2 := hi a1 b1 (by rw [← a3.1, ← b3.1, hs'.self_of_nhds])
  subst h2
  have h3 := a2 (a3.det hc b3 hs hs' Filter.EventuallyEq.rfl)
  exact ⟨h3, h.same (h'.congr .rfl .rfl h3) hG.self_of_nhds hG'.self_of_nhds⟩

theorem mv_mv (L N : Matrix B B ℂ) (g : S → B → ℂ) : mv L (mv N g) = mv (L * N) g := funext fun s => Matrix.mulVec_mulVec _ _ _
theorem mv_one (g : S → B → ℂ) : mv 1 g = g := funext fun s => Matrix.one_mulVec _

theorem frame_mv {L : Matrix B B ℂ} (hL : IsUnit L) (h : IsFrame cs χ f e) : IsFrame cs χ (mv L f) e := by
  have h5 : IsSol cs χ (fun _ => (0 : ℂ)) (vc cs e.1) := ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => by simp, by simp⟩⟩
  refine ⟨fun i => ?_, ?_⟩
  · have h6 := (sol_comb cs χ h5 (G := fun z j => f z j) h.1 fun j => -L i j).1
    convert h6 using 2 with z
    rw [zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨E, hE⟩ := h.2
  have : Invertible L := hL.invertible
  let N : (B → ℂ) ≃L[ℂ] (B → ℂ) := (Matrix.toLinearEquiv' L this).toContinuousLinearEquiv
  refine ⟨E.trans N, ?_⟩
  have h1 : HasFDerivAt f (E : (B → ℂ) →L[ℂ] (B → ℂ)) (vc cs e.1) := by
    rw [hE]; exact (frame_an h).differentiableAt.hasFDerivAt
  exact ((N : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp (vc cs e.1) h1).fderiv.symm

theorem Fr.mv {L : Matrix B B ℂ} (hL : IsUnit L) (h : Fr cs χ c G s e f) : Fr cs χ (mv L c) G s e (mv L f) :=
  ⟨h.1, frame_mv hL h.2.1, h.2.2.mono fun p hp h1 => congrArg L.mulVec (hp h1)⟩

/-- the coordinates `L c` are open too -/
theorem mv_open {L : Matrix B B ℂ} (hL : IsUnit L) (hc : IsOpenEmbedding c) : IsOpenEmbedding (FLISO3.mv L c) := by
  have : Invertible L := hL.invertible
  exact ((Matrix.toLinearEquiv' L this).toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding).comp hc
end Fr
end FLISO3

/-! ## Part E: flat maps on the cluster stability space in the print's coordinates `z_C`; Lemma VI.38 -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)

section Z
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem cM_mul (N K : Matrix B B ℝ) : cM (N * K) = cM N * cM K := by
  unfold cM; exact Matrix.map_mul (f := Complex.ofRealHom)
theorem cM_one : cM (1 : Matrix B B ℝ) = 1 := by unfold cM; exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
theorem cM_unit {N : Matrix B B ℝ} (h : IsUnit N) : IsUnit (cM N) := by
  obtain ⟨u, rfl⟩ := h
  exact IsUnit.of_mul_eq_one (cM (u⁻¹ : (Matrix B B ℝ)ˣ).1) (by rw [← cM_mul, u.mul_inv, cM_one])

theorem ib_cM (N : Matrix B B ℝ) (w : B → ℂ) : ib ((cM N).mulVec w) = (cM N).mulVec (ib w) := funext fun i => by
  rw [ib_apply]
  simp only [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul, ib_apply, show starRingEnd ℂ (cM N i j) = cM N i j from Complex.conj_ofReal _]; ring

theorem zS_wm (α : Idx χ) (s : CS χ) : zS χ α s = ib (wm χ α s.1) := funext fun i => by
  rw [ib_apply]
  show _ = Complex.I * starRingEnd ℂ ((q χ α.1.1 s.1.1.1 i : ℂ) + (q (QGFan.op χ) α.1.1 s.1.2.1 i : ℂ) * Complex.I)
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  unfold zS; linear_combination (q (QGFan.op χ) α.1.1 s.1.2.1 i : ℂ) * Complex.I_mul_I

/-- `z ↦ i conj z` as a homeomorphism -/
noncomputable def ibH : (B → ℂ) ≃ₜ (B → ℂ) := ⟨⟨ib, ib, ib_ib, ib_ib⟩, ib_cont, ib_cont⟩

theorem zS_open (hM : IsIrreducible M) (α : Idx χ) : IsOpenEmbedding (zS χ α) := by
  have h : zS χ α = ibH ∘ (wH cs χ hM α) ∘ (Subtype.val : CS χ → TT χ × TT χ) := funext fun s => zS_wm α s
  rw [h]
  exact ibH.isOpenEmbedding.comp ((wH cs χ hM α).isOpenEmbedding.comp (CLMAXI.CS_open cs χ hM).isOpenEmbedding_subtypeVal)

theorem zS_trans (hM : IsIrreducible M) {α α' : Idx χ} {s : CS χ} (h : s.1 ∈ Ut χ α) (h' : s.1 ∈ Ut χ α') : ∃ N : Matrix B B ℝ, IsUnit N ∧ zS χ α =ᶠ[𝓝 s] mv (cM N) (zS χ α') := by
  obtain ⟨N, K, h1, -, h3⟩ := trans_real cs χ hM α α' s.1 h h'
  refine ⟨N, IsUnit.of_mul_eq_one _ h1, ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto s).eventually h3] with s' hs'
  rw [zS_wm, hs']
  show ib ((cM N).mulVec _) = (cM N).mulVec (zS χ α' s')
  rw [ib_cM, zS_wm]

/-- a point of the print's set `U(C, A)` -/
theorem Ut_near (α : Idx χ) {s : CS χ} (h : s.1 ∈ Ut χ α) : ∀ᶠ s' : CS χ in 𝓝 s, s'.1 ∈ Ut χ α := (continuous_subtype_val.tendsto s).eventually ((Ut_open cs χ α).mem_nhds h)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {P : Set (CS χ)} {G G' : CS χ → Orb cs}

theorem FlatZ.cont (h : FlatZ cs χ R P G) {s : CS χ} (hs : s ∈ P) : ContinuousAt G s := h.2.1.continuousAt (h.1.mem_nhds hs)
theorem FlatZ.cont' (h : FlatZ cs χ R P G) {s : CS χ} (hs : s ∈ P) : ∀ᶠ s' in 𝓝 s, ContinuousAt G s' := by
  filter_upwards [h.1.mem_nhds hs] with s' h' using h.cont h'

/-- a real matrix keeps the real functions -/
theorem real_mv (hR : IsRealForm cs χ R) {e : Reg cs} {f : (B → ℂ) → B → ℂ} (h : ∀ i, (fun z => f z i) ∈ R e) (N : Matrix B B ℝ) (i : B) : (fun z => mv (cM N) f z i) ∈ R e := by
  obtain ⟨q, -, hq⟩ := hR.1 e
  have h1 := hq.self_of_nhds
  choose a ha using fun i => (h1 _).1 (h i)
  refine (h1 _).2 ⟨fun k => ∑ j, N i j * a j k, (eventually_all.2 ha).mono fun z hz => ?_⟩
  show ∑ j, (N i j : ℂ) * f z j = _
  have h2 : ∀ j, f z j = ∑ k, (a j k : ℂ) * q z k := hz
  simp only [h2, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- the real frame at a given point over `G(s)` -/
theorem FlatZ.at (hR : IsRealForm cs χ R) (h : FlatZ cs χ R P G) {s : CS χ} (hs : s ∈ P) {α : Idx χ} (hα : s.1 ∈ Ut χ α) {e : Reg cs} (he : G s = oc cs e) :
    ∃ f, Fr cs χ (zS χ α) G s e f ∧ ∀ i, (fun z => f z i) ∈ R e := by
  obtain ⟨e', f, h1, h2⟩ := h.2.2 s hs α hα
  obtain ⟨a, ha, h3⟩ := h1.move (h1.1.symm.trans he)
  refine ⟨_, h3, fun i => hR.2 a e (fun z => f z i) _ (by rw [ha]; exact h2 i) (Eventually.of_forall fun e'' => ?_)⟩
  show f (LINEZ.gC cs a (vc cs e'')) i = f (vc cs (a • e'')) i
  rw [LINEZ.gC_vc]

/-! ### Lemma VI.38 (1) -/

theorem Fr.comp {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {c : S → B → ℂ} {G : S → Orb cs} {g : S' → S} {s : S'} {e : Reg cs} {f : (B → ℂ) → B → ℂ} (hg : ContinuousAt g s) (h : Fr cs χ c G (g s) e f) :
    Fr cs χ (c ∘ g) (G ∘ g) s e f := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : Tendsto (fun p : S' × Reg cs => (g p.1, p.2)) (𝓝 (s, e)) (𝓝 (g s, e)) := by
    rw [nhds_prod_eq, nhds_prod_eq]; exact (hg.tendsto).prodMap tendsto_id
  exact h1.eventually h.2.2

/-- **Lemma VI.38 (1)** -/
theorem flat1 (hM : IsIrreducible M) (hR : IsRealForm cs χ R) {c : B → B →₀ ℝ} (hc : Lists χ c) {N : Set (B → ℂ)} (hN : IsOpen N) {Γ : (B → ℂ) → Orb cs} (hΓ : ContinuousOn Γ N)
    (hf : ∀ w ∈ N, ∃ e f, Fr cs χ id Γ w e f ∧ ∀ i, (fun z => f z i) ∈ R e) :
    FlatZ cs χ R {s | (∃ β, s.1 ∈ Ut χ (⟨c, hc⟩, β)) ∧ zS χ (⟨c, hc⟩, ∅) s ∈ N} fun s => Γ (zS χ (⟨c, hc⟩, ∅) s) := by
  have hz := (zS_open hM (⟨c, hc⟩, ∅)).continuous
  refine ⟨?_, hΓ.comp hz.continuousOn fun s hs => hs.2, fun s hs α hα => ?_⟩
  · show IsOpen ({s : CS χ | ∃ β, s.1 ∈ Ut χ (⟨c, hc⟩, β)} ∩ (zS χ (⟨c, hc⟩, ∅)) ⁻¹' N)
    refine IsOpen.inter ?_ (hN.preimage hz)
    have : {s : CS χ | ∃ β, s.1 ∈ Ut χ (⟨c, hc⟩, β)} = ⋃ β, Subtype.val ⁻¹' Ut χ (⟨c, hc⟩, β) := by ext s; simp
    rw [this]
    exact isOpen_iUnion fun β => (Ut_open cs χ _).preimage continuous_subtype_val
  · obtain ⟨⟨β, hβ⟩, hs⟩ := hs
    obtain ⟨e, f, h1, h2⟩ := hf _ hs
    obtain ⟨L, hL, h3⟩ := zS_trans hM hα hβ
    exact ⟨e, _, ((h1.comp hz.continuousAt).mv (cM_unit hL)).congr h3 .rfl .rfl, real_mv hR h2 L⟩

/-! ### Lemma VI.38 (2) -/

/-- **Lemma VI.38 (2)** -/
theorem flat2 (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (h : FlatZ cs χ R P G) (h' : FlatZ cs χ R P G') (hP : IsPreconnected P) {V : Set (CS χ)} (hV : IsOpen V) (hVP : V ⊆ P) (hne : V.Nonempty) (hE : Set.EqOn G G' V) : Set.EqOn G G' P := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  let P' : Set (CS χ) := {s | G =ᶠ[𝓝 s] G'}
  have hP' : IsOpen P' := isOpen_iff_mem_nhds.2 fun s hs => Filter.EventuallyEq.eventuallyEq_nhds hs
  have key : ∀ s ∈ P, ∀ᶠ s' in 𝓝 s, s' ∈ P' → s ∈ P' := fun s hs => by
    by_cases h0 : G s = G' s
    · obtain ⟨α, hα⟩ := (CS_iff cs χ hM s.1).1 s.2
      obtain ⟨e, he⟩ := oc_surj cs (G s)
      obtain ⟨f, h1, -⟩ := h.at hR hs hα he.symm
      obtain ⟨f', h2, -⟩ := h'.at hR hs hα (h0.symm.trans he.symm)
      exact (h1.uniq hM (zS_open hM α) h2 (h.cont' hs) (h'.cont' hs)).mono fun s' h3 h4 => (h3 h4).2
    · filter_upwards [((h.cont hs).prodMk (h'.cont hs)).eventually ((isClosed_diagonal.isOpen_compl).mem_nhds (show (G s, G' s) ∈ (Set.diagonal (Orb cs))ᶜ from h0))] with s' h1 h2
      exact absurd (h2.self_of_nhds) h1
  have hQ : IsOpen {s | s ∈ P ∧ s ∉ P'} := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [h.1.mem_nhds hs.1, key s hs.1] with s' h1 h2 using ⟨h1, fun h3 => hs.2 (h2 h3)⟩
  have h1 := hP.subset_left_of_subset_union hP' hQ (Set.disjoint_left.2 fun s a b => b.2 a) (fun s hs => by by_cases h2 : s ∈ P'; exacts [Or.inl h2, Or.inr ⟨hs, h2⟩])
    (by obtain ⟨v, hv⟩ := hne; exact ⟨v, hVP hv, by show G =ᶠ[𝓝 v] G'; filter_upwards [hV.mem_nhds hv] with s hs using hE hs⟩)
  exact fun s hs => (h1 hs).self_of_nhds

/-! ### germs of coordinates along a path; Lemma VI.38 (3), (4) -/

theorem conn {T : Set unitInterval} (h : ∀ r, ∀ᶠ r' in 𝓝 r, (r' ∈ T ↔ r ∈ T)) (h0 : 0 ∈ T) (r : unitInterval) : r ∈ T := by
  have h1 : IsClopen T := by
    constructor
    · refine ⟨isOpen_iff_mem_nhds.2 fun r hr => ?_⟩
      filter_upwards [h r] with r' h1 h2 using hr (h1.1 h2)
    · refine isOpen_iff_mem_nhds.2 fun r hr => ?_
      filter_upwards [h r] with r' h1 using h1.2 hr
  rw [h1.eq_univ ⟨0, h0⟩]; trivial

theorem real_congr (hR : IsRealForm cs χ R) {e : Reg cs} {f f' : (B → ℂ) → ℂ} (h : f ∈ R e) (hf : f' =ᶠ[𝓝 (vc cs e.1)] f) : f' ∈ R e := by
  obtain ⟨q, -, hq⟩ := hR.1 e
  obtain ⟨a, ha⟩ := (hq.self_of_nhds _).1 h
  exact (hq.self_of_nhds _).2 ⟨a, by filter_upwards [hf, ha] with z h1 h2; rw [h1, h2]⟩

/-- **Lemma VI.38 (3)** -/
theorem flat3 (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (h : FlatZ cs χ R P G) {m : unitInterval → CS χ} (hmc : Continuous m) (hm : ∀ r, m r ∈ P) {z : unitInterval → CS χ → B → ℂ} (hz : ContZ χ m z)
    {X : unitInterval → Reg cs} (hXc : Continuous X) (hX : ∀ r, G (m r) = oc cs (X r)) {F : unitInterval → (B → ℂ) → B → ℂ} (hF : ContF cs X F) (h0 : Fr cs χ (z 0) G (m 0) (X 0) (F 0)) (r : unitInterval) :
    Fr cs χ (z r) G (m r) (X r) (F r) ∧ ∀ i, (fun y => F r y i) ∈ R (X r) := by
  have key : ∀ r, ∃ L : Matrix B B ℝ, ∃ f, (∀ i, (fun y => f y i) ∈ R (X r)) ∧ ∀ᶠ r' in 𝓝 r, (Fr cs χ (z r') G (m r') (X r') (F r') ↔ F r =ᶠ[𝓝 (rv cs (X r))] mv (cM L) f) := fun r => by
    obtain ⟨α, hα⟩ := (CS_iff cs χ hM (m r).1).1 (m r).2
    obtain ⟨f, h1, h2⟩ := h.at hR (hm r) hα (hX r)
    obtain ⟨L, hL, h3⟩ := hz r α hα
    have h4 := h1.mv (cM_unit hL)
    refine ⟨L, f, h2, ?_⟩
    have h5 : Tendsto (fun r' => (m r', X r')) (𝓝 r) (𝓝 (m r, X r)) := (hmc.prodMk hXc).tendsto r
    have h6 : Tendsto (fun r' => rv cs (X r')) (𝓝 r) (𝓝 (rv cs (X r))) := (rv_emb.continuous.comp hXc).tendsto r
    filter_upwards [h3, (hF r).2, h5.eventually h4.near_mem, h6.eventually (an_eq (hF r).1 (frame_an h4.2.1)),
      (show ∀ᶠ r' in 𝓝 r, F r =ᶠ[𝓝 (rv cs (X r))] mv (cM L) f → F r =ᶠ[𝓝 (rv cs (X r'))] mv (cM L) f from by
        by_cases hc : F r =ᶠ[𝓝 (rv cs (X r))] mv (cM L) f
        · exact (h6.eventually hc.eventuallyEq_nhds).mono fun r' h _ => h
        · exact Eventually.of_forall fun r' h => absurd h hc)] with r' a1 a2 a3 a4 a5
    have b := a3 (hX r')
    constructor
    · intro b1
      have b2 := b.det (mv_open (cM_unit hL) (zS_open hM α)) b1 (h.cont (hm r')) .rfl a1.symm
      exact a4 (a2.symm.trans b2.symm)
    · intro b1
      exact b.congr a1 .rfl (a2.trans (a5 b1))
  have all : ∀ r, Fr cs χ (z r) G (m r) (X r) (F r) := conn (T := {r | Fr cs χ (z r) G (m r) (X r) (F r)}) (fun r => by
    obtain ⟨L, f, -, h1⟩ := key r
    exact h1.mono fun r' h2 => h2.trans h1.self_of_nhds.symm) h0
  refine ⟨all r, fun i => ?_⟩
  obtain ⟨L, f, h2, h1⟩ := key r
  exact real_congr hR (real_mv hR h2 L i) ((h1.self_of_nhds.1 (all r)).mono fun y hy => congrFun hy i)

theorem Fr.coord {S : Type} [TopologicalSpace S] {c c' : S → B → ℂ} {G : S → Orb cs} {s : S} {e : Reg cs} {f f' : (B → ℂ) → B → ℂ} (h : Fr cs χ c G s e f) (h' : Fr cs χ c' G s e f') (hG : ContinuousAt G s) (hf : f =ᶠ[𝓝 (rv cs e)] f') : c =ᶠ[𝓝 s] c' := by
  have h1 := h.near_mem.and h'.near_mem
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h1
  filter_upwards [hp1, lift_near hG h.1 (hp2.and (ev_iff.2 hf))] with s' a1 ⟨e', ⟨a2, a3⟩, a4⟩
  rw [((hp a1 a2).1 a4).val, ((hp a1 a2).2 a4).val]; exact a3

/-- **Lemma VI.38 (4)** -/
theorem flat4 (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (h : FlatZ cs χ R P G) {m : unitInterval → CS χ} (hmc : Continuous m) (hm : ∀ r, m r ∈ P) {z : unitInterval → CS χ → B → ℂ} (hz : ContZ χ m z)
    {U : Set (Orb cs)} (hU : IsOpen U) {q : Orb cs → B → ℂ} (hi : Set.InjOn q U) (hq : ∀ u ∈ U, ∃ e g, oc cs e = u ∧ IsFrame cs χ g e ∧ ∀ᶠ e' in 𝓝 e, q (oc cs e') = g (vc cs e'.1))
    {Λ : Matrix B B ℂ} (hΛ : IsUnit Λ) (h0 : G (m 0) ∈ U) (h1 : (fun s => q (G s)) =ᶠ[𝓝 (m 0)] mv Λ (z 0)) (h2 : ∀ r, Λ.mulVec (z r (m r)) ∈ q '' U) (r : unitInterval) :
    G (m r) ∈ U ∧ (fun s => q (G s)) =ᶠ[𝓝 (m r)] mv Λ (z r) := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  refine conn (T := {r | G (m r) ∈ U ∧ (fun s => q (G s)) =ᶠ[𝓝 (m r)] mv Λ (z r)}) (fun r => ?_) ⟨h0, h1⟩ r
  obtain ⟨α, hα⟩ := (CS_iff cs χ hM (m r).1).1 (m r).2
  obtain ⟨L, hL, h3⟩ := hz r α hα
  have hLL : IsUnit (Λ * cM L) := hΛ.mul (cM_unit hL)
  have hGm : Tendsto (fun r' => G (m r')) (𝓝 r) (𝓝 (G (m r))) := (h.cont (hm r)).tendsto.comp (hmc.tendsto r)
  have h4 : ∀ᶠ r' in 𝓝 r, mv Λ (z r') =ᶠ[𝓝 (m r')] mv (Λ * cM L) (zS χ α) := h3.mono fun r' h => h.mono fun s hs => by
    show Λ.mulVec (z r' s) = _
    rw [hs, ← mv_mv]; rfl
  by_cases hr : G (m r) ∈ U ∧ (fun s => q (G s)) =ᶠ[𝓝 (m r)] mv Λ (z r)
  · filter_upwards [hGm.eventually (hU.mem_nhds hr.1), h4, (hmc.tendsto r).eventually (hr.2.trans h4.self_of_nhds).eventuallyEq_nhds] with r' a1 a2 a3
    exact ⟨fun _ => hr, fun _ => ⟨a1, a3.trans a2.symm⟩⟩
  suffices ∀ᶠ r' in 𝓝 r, ¬ (G (m r') ∈ U ∧ (fun s => q (G s)) =ᶠ[𝓝 (m r')] mv Λ (z r')) from this.mono fun r' h => ⟨fun a => absurd a h, fun a => absurd a hr⟩
  obtain ⟨y, hy, hqy⟩ := h2 r
  obtain ⟨e, g, rfl, hg, hge⟩ := hq y hy
  have hzr : Λ.mulVec (z r (m r)) = mv (Λ * cM L) (zS χ α) (m r) := h4.self_of_nhds.self_of_nhds
  by_cases hGe : G (m r) = oc cs e
  · -- the point is in `U`; compare the frames
    obtain ⟨f, a1, -⟩ := h.at hR (hm r) hα hGe
    have a2 := a1.mv hLL
    have a3 : Fr cs χ (fun s => q (G s)) G (m r) e g := ⟨hGe, hg, by
      have : ∀ᶠ p : CS χ × Reg cs in 𝓝 (m r, e), q (oc cs p.2) = g (vc cs p.2.1) := (continuous_snd.tendsto (m r, e)).eventually hge
      exact this.mono fun p hp h => by show q (G p.1) = _; rw [h]; exact hp⟩
    have a4 := a2.near_mem.and a3.near_mem
    rw [nhds_prod_eq, eventually_prod_iff] at a4
    obtain ⟨p1, hp1, p2, hp2, hp⟩ := a4
    have a5 := lift_near (h.cont (hm r)) hGe (hp2.and (ev_iff.2 (an_eq (frame_an a2.2.1) (frame_an hg))))
    filter_upwards [(hmc.tendsto r).eventually hp1, (hmc.tendsto r).eventually a5, h4] with r' b1 ⟨e', ⟨b2, b3⟩, b4⟩ b5 ⟨_, b6⟩
    have b7 := hp b1 b2
    have b8 := (b7.1 b4).det (mv_open hLL (zS_open hM α)) (b7.2 b4) (h.cont (hm r')) .rfl (b6.trans b5).symm
    refine hr ⟨hGe ▸ hy, ?_⟩
    exact ((a2.coord a3 (h.cont (hm r)) (b3 b8)).symm).trans h4.self_of_nhds.symm
  · -- the values determine the point of `U`
    obtain ⟨V, V', hV, hV', hyV, hGV, hd⟩ := t2_separation (Ne.symm hGe)
    -- the image of a neighbourhood of `y` under `q` is a neighbourhood
    have c1 : ∀ᶠ w in 𝓝 (q (oc cs e)), w ∈ q '' (V ∩ U) := by
      have c2 : ∀ᶠ e' in 𝓝 e, q (oc cs e') = g (rv cs e') ∧ oc cs e' ∈ V ∩ U := hge.and (((oc_cont cs).tendsto e).eventually ((hV.inter hU).mem_nhds ⟨hyV, hy⟩))
      obtain ⟨H, hH1, hH2⟩ := frame_inv hg
      have c4 : Filter.map (fun e' => g (rv cs e')) (𝓝 e) = 𝓝 (g (rv cs e)) := by
        have c5 : Filter.map (rv cs) (𝓝 e) = 𝓝 (vc cs e.1) := rv_emb.map_nhds_eq e
        have c6 := H.map_nhds_eq hH1
        have c7 : (H : (B → ℂ) → B → ℂ) = g := funext hH2
        rw [c7] at c6
        rw [show (fun e' => g (rv cs e')) = g ∘ rv cs from rfl, ← Filter.map_map, c5, c6]; rfl
      rw [show q (oc cs e) = g (rv cs e) from hge.self_of_nhds, ← c4, Filter.eventually_map]
      exact c2.mono fun e' h => ⟨oc cs e', h.2, h.1⟩
    have c8 : Tendsto (fun r' => mv (Λ * cM L) (zS χ α) (m r')) (𝓝 r) (𝓝 (q (oc cs e))) := by
      rw [hqy, hzr]
      exact ((mv_open hLL (zS_open hM α)).continuous.comp hmc).tendsto r
    filter_upwards [hGm.eventually (hV'.mem_nhds hGV), c8.eventually c1, h4] with r' b1 ⟨u, b2, b3⟩ b5 ⟨b6, b7⟩
    have b8 : q (G (m r')) = q u := by
      rw [b3]; exact (b7.trans b5).self_of_nhds
    exact Set.disjoint_left.1 hd b2.1 (hi b6 b2.2 b8 ▸ b1)
end Z
end FLISO3

/-! ## Part F: Proposition VI.39 and Theorem VI.43 -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm IsFlat RealAt FrameAt)
open FANCHAR (Lists)
open REDUCE (HP TFrame HP_open)
open CLCROSS (FlatOn)
open ONECLUSTER (Tube wq tube_Ut wm_cone tube_CS)

section Conj
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the conjugate real form -/
def cR (R : Reg cs → Set ((B → ℂ) → ℂ)) (e : Reg cs) : Set ((B → ℂ) → ℂ) := {f | (fun z => Complex.I * starRingEnd ℂ (f (bar z))) ∈ R (cjR e)}

theorem cR_cR (R : Reg cs → Set ((B → ℂ) → ℂ)) : cR (cR R) = R := funext fun e => Set.ext fun f => by
  show (fun z => Complex.I * starRingEnd ℂ (Complex.I * starRingEnd ℂ (f (bar (bar z))))) ∈ R (cjR (cjR e)) ↔ _
  rw [cjR_cjR]
  have : (fun z => Complex.I * starRingEnd ℂ (Complex.I * starRingEnd ℂ (f (bar (bar z))))) = f := funext fun z => by
    rw [bar_bar, map_mul, Complex.conj_conj, Complex.conj_I]; linear_combination -(f z) * Complex.I_mul_I
  rw [this]

theorem cR_cg {R : Reg cs → Set ((B → ℂ) → ℂ)} {f : (B → ℂ) → B → ℂ} {e : Reg cs} (h : ∀ i, (fun z => f z i) ∈ R e) (i : B) : (fun z => cg f z i) ∈ cR R (cjR e) := by
  rw [← cR_cR R] at h
  have := h i
  have h2 : (fun z => cg f z i) = fun z => Complex.I * starRingEnd ℂ (f (bar z) i) := rfl
  rw [h2]; exact this

theorem bar_ev {e : Reg cs} {p : (B → ℂ) → Prop} (h : ∀ᶠ z in 𝓝 (vc cs (cjR e).1), p z) : ∀ᶠ z in 𝓝 (vc cs e.1), p (bar z) :=
  (bar_cont.tendsto (vc cs e.1)).eventually (by rwa [← vc_cjR])

theorem cR_form {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) : IsRealForm cs χ (cR R) := by
  refine ⟨fun e => ?_, fun w e f f' hf hff' => ?_⟩
  · obtain ⟨q, h1, h2⟩ := hR.1 (cjR e)
    refine ⟨cg q, frame_bar h1, ?_⟩
    filter_upwards [(cjR_cont.tendsto e).eventually h2] with e' h3 f
    show _ ∈ R (cjR e') ↔ _
    rw [h3]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, (bar_ev hc).mono fun z hz => ?_⟩
      rw [bar_bar] at hz
      have h4 := congrArg (fun x => Complex.I * starRingEnd ℂ x) hz
      simp only [map_mul, map_sum, Complex.conj_conj, Complex.conj_I, Complex.conj_ofReal] at h4
      rw [show f z = Complex.I * (-Complex.I * f z) by linear_combination (f z) * Complex.I_mul_I, h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by show _ = (c i : ℂ) * (Complex.I * starRingEnd ℂ (q (bar z) i)); ring
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← cjR_cjR e'] at hc
      refine (bar_ev hc).mono fun z hz => ?_
      rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show Complex.I * starRingEnd ℂ ((c i : ℂ) * (Complex.I * starRingEnd ℂ (q (bar (bar z)) i))) = _
      rw [bar_bar, map_mul, map_mul, Complex.conj_conj, Complex.conj_I, Complex.conj_ofReal]; linear_combination -((c i : ℂ) * q z i) * Complex.I_mul_I
  · have h1 : cjR (w • e) = w • cjR e := Subtype.ext (cj_smul w e.1)
    have h2 : (fun z => Complex.I * starRingEnd ℂ (f (bar z))) ∈ R (w • cjR e) := by rw [← h1]; exact hf
    refine hR.2 w (cjR e) _ _ h2 ?_
    have h3 : Tendsto (cjV : VC cs → VC cs) (𝓝 (cjR e).1) (𝓝 e.1) := by
      have := (cj_cont (cs := cs)).tendsto (cjR e).1
      rwa [show cjV (cjR e).1 = e.1 from cj_cj _] at this
    refine (h3.eventually hff').mono fun v hv => ?_
    show Complex.I * starRingEnd ℂ (f' (bar (vc cs v))) = Complex.I * starRingEnd ℂ (f (bar (vc cs (w • v))))
    rw [← vc_cj, hv, ← cj_smul, vc_cj]

/-- conjugation of a frame of a map -/
theorem Fr.conj {S : Type} [TopologicalSpace S] {c : S → B → ℂ} {G : S → Orb cs} {s : S} {e : Reg cs} {f : (B → ℂ) → B → ℂ} (h : Fr cs χ c G s e f) : Fr cs χ (fun s => ib (c s)) (fun s => cjO (G s)) s (cjR e) (cg f) := by
  refine ⟨by show cjO (G s) = _; rw [h.1]; rfl, frame_bar (by rw [cjR_cjR]; exact h.2.1), ?_⟩
  have h1 : Tendsto (fun p : S × Reg cs => (p.1, cjR p.2)) (𝓝 (s, cjR e)) (𝓝 (s, e)) := by
    have := ((continuous_fst (X := S) (Y := Reg cs)).prodMk (cjR_cont.comp continuous_snd)).tendsto (s, cjR e)
    simpa only [Function.comp, cjR_cjR] using this
  filter_upwards [h1.eventually h.2.2] with p h2 h3
  have h4 : G p.1 = oc cs (cjR p.2) := by rw [← cjO_cjO (G p.1), h3]; rfl
  show ib (c p.1) = ib (f (bar (vc cs p.2.1)))
  rw [h2 h4, vc_cjR]

theorem Fr_TFrame {Γ : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} : Fr cs χ id Γ w e g ↔ TFrame cs χ Γ w e g :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.mono fun p hp h => (hp h).symm⟩, fun h => ⟨h.1, h.2.1, h.2.2.mono fun p hp h => (hp h).symm⟩⟩

theorem Fr_FrameAt {G : CS χ → Orb cs} {s : CS χ} {α : Idx χ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (hα : s.1 ∈ Ut χ α) : Fr cs χ (fun s : CS χ => wm χ α s.1) G s e g ↔ FrameAt cs χ G s α e g :=
  ⟨fun h => ⟨hα, h.1, h.2.1, h.2.2⟩, fun h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩⟩

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- the dictionary: `G` is flat for the coordinates `z_C` and the real form `R` if and only if its conjugate is flat for the coordinates `w_C` and the conjugate real form -/
theorem flatZ_iff (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (G : CS χ → Orb cs) : FlatZ cs χ R Set.univ G ↔ IsFlat cs χ (fun s => cjO (G s)) ∧ RealAt cs χ (cR R) fun s => cjO (G s) := by
  constructor
  · intro h
    have key : ∀ (s : CS χ) (α : Idx χ), s.1 ∈ Ut χ α → ∀ e, cjO (G s) = oc cs e → ∃ g, FrameAt cs χ (fun s => cjO (G s)) s α e g ∧ ∀ i, (fun z => g z i) ∈ cR R e := fun s α hα e he => by
      have h1 : G s = oc cs (cjR e) := by rw [← cjO_cjO (G s), he]; rfl
      obtain ⟨f, h2, h3⟩ := h.at hR trivial hα h1
      have h4 := h2.conj
      rw [cjR_cjR] at h4
      refine ⟨cg f, (Fr_FrameAt hα).1 (h4.congr (Eventually.of_forall fun s' => ?_) .rfl .rfl), fun i => ?_⟩
      · show wm χ α s'.1 = ib (zS χ α s'); rw [zS_wm, ib_ib]
      · have := cR_cg h3 i; rwa [cjR_cjR] at this
    refine ⟨⟨cjO_cont.comp (continuousOn_univ.1 h.2.1), fun s α e hα he => ?_⟩, ?_⟩
    · obtain ⟨g, hg, -⟩ := key s α hα e he; exact ⟨g, hg⟩
    · obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
      obtain ⟨α, hα⟩ := (CS_iff cs χ hM z).1 hz
      obtain ⟨e, he⟩ := oc_surj cs (cjO (G ⟨z, hz⟩))
      obtain ⟨g, hg, h1⟩ := key ⟨z, hz⟩ α hα e he.symm
      exact ⟨_, α, e, g, hg, h1⟩
  · rintro ⟨h1, h2⟩
    have hc : Continuous G := by
      have := cjO_cont.comp h1.1
      simpa only [Function.comp_def, cjO_cjO] using this
    refine ⟨isOpen_univ, hc.continuousOn, fun s _ α hα => ?_⟩
    obtain ⟨e, he⟩ := oc_surj cs (cjO (G s))
    obtain ⟨g, hg⟩ := h1.2 s α e hα he.symm
    have h3 := CLMAXI.all_real hM (cR_form hR) h1 h2 hg
    have h4 := ((Fr_FrameAt hα).2 hg).conj
    refine ⟨cjR e, cg g, h4.congr (Eventually.of_forall fun s' => zS_wm α s') (Eventually.of_forall fun s' => (cjO_cjO _).symm) .rfl, fun i => ?_⟩
    have := cR_cg h3 i
    rwa [cR_cR] at this
end Conj

section Glue
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem ib_RT {w : B → ℂ} : ib w ∈ RT B ↔ w ∈ HP B := by
  have : ∀ i, (ib w i).re = (w i).im := fun i => by rw [ib_apply]; simp
  exact forall_congr' fun i => by rw [this]
theorem ib_HP {z : B → ℂ} : ib z ∈ HP B ↔ z ∈ RT B := by rw [← ib_RT, ib_ib]

theorem ib_nhds (w : B → ℂ) : Tendsto ib (𝓝[HP B] w) (𝓝[RT B] (ib w)) :=
  tendsto_nhdsWithin_iff.2 ⟨(ib_cont.tendsto w).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with v hv using ib_RT.2 hv⟩
theorem ib_nhds' (w : B → ℂ) : Tendsto ib (𝓝[RT B] w) (𝓝[HP B] (ib w)) :=
  tendsto_nhdsWithin_iff.2 ⟨(ib_cont.tendsto w).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with v hv using ib_HP.2 hv⟩

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {V : (B → B →₀ ℝ) → (B → ℂ) → Orb cs}

/-- the conjugate maps on the upper half planes -/
noncomputable def cV (V : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) (c : B → B →₀ ℝ) (w : B → ℂ) : Orb cs := cjO (V c (ib w))

theorem cV_frame {c : B → B →₀ ℝ} {w : B → ℂ} {e : Reg cs} {f : (B → ℂ) → B → ℂ} (h : Fr cs χ id (V c) (ib w) e f) : TFrame cs χ (cV V c) w (cjR e) (cg f) := by
  have h1 := (Fr.comp (g := ib) (s := w) ib_cont.continuousAt h).conj
  exact Fr_TFrame.1 (h1.congr (Eventually.of_forall fun v => (ib_ib v).symm) .rfl .rfl)

theorem cV_flat (hT : Tubes cs χ R V) {c : B → B →₀ ℝ} (hc : Lists χ c) : FlatOn cs χ (cV V c) (HP B) := by
  refine ⟨cjO_cont.comp_continuousOn ((hT.cont c hc).comp ib_cont.continuousOn fun w hw => ib_RT.2 hw), fun w hw e he => ?_⟩
  obtain ⟨e', f, h1, -⟩ := hT.flat c hc (ib w) (ib_RT.2 hw)
  have h2 := cV_frame h1
  exact CLORTH.frame_lift cs h2 (h2.1.symm.trans he)

/-- the matrix of a flip on the coordinates -/
theorem flipv (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {x : B} (hf : IsFlipAt χ c c' x) (z : B → ℂ) (i : B) :
    (cM (Gm cs χ c c')).mulVec z i = if i = x then -z x else z i + (Gm cs χ c c' i x : ℂ) * z x := REDUCE.Gm_vec cs χ hM hf z i

theorem flip2 (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {x : B} (hf : IsFlipAt χ c c' x) (z : B → ℂ) : (cM (Gm cs χ c c')).mulVec ((cM (Gm cs χ c c')).mulVec z) = z := funext fun i => by
  rw [flipv hM hf]
  by_cases hi : i = x
  · subst hi; rw [ite_eq_left rfl, flipv hM hf, ite_eq_left rfl, neg_neg]
  · rw [ite_eq_right hi, flipv hM hf, flipv hM hf, ite_eq_right hi, ite_eq_left rfl]; ring

theorem tube0 (hM : IsIrreducible M) (hT : Tubes cs χ R V) : COVERTUBE.IsTube0 cs χ (cR R) (cV V) where
  real := by
    have hO := lists_O cs χ
    have h1 : (fun _ : B => Complex.I) ∈ HP B := fun i => by simp
    obtain ⟨e, f, h2, h3⟩ := hT.flat O hO _ (ib_RT.2 h1)
    exact ⟨O, _, cjR e, cg f, hO, h1, cV_frame h2, cR_cg h3⟩
  cont c hc := (cV_flat hT hc).1
  flat c hc := (cV_flat hT hc).2
  wall c c' k hf w h1 h2 h3 := by
    have hf' := CLJUMP.flip_symm cs χ hf
    have e1 : ∀ i, (ib w i).re = (w i).im := fun i => by rw [ib_apply]; simp
    have e2 : ∀ i, (ib w i).im = (w i).re := fun i => by rw [ib_apply]; simp
    let z' := (cM (Gm cs χ c c')).mulVec (ib w)
    have z1 : ∀ i, z' i = if i = k then -ib w k else ib w i + (Gm cs χ c c' i k : ℂ) * ib w k := flipv hM hf _
    obtain ⟨o, h4, h5⟩ := hT.wall c' c k hf' z' (by rw [z1, ite_eq_left rfl, Complex.neg_re, e1, h1, neg_zero]) (by rw [z1, ite_eq_left rfl, Complex.neg_im, e2]; linarith) fun i hi => by
      rw [z1, ite_eq_right hi, Complex.add_re, Complex.re_ofReal_mul, e1, e1, h1, mul_zero, add_zero]; exact h3 i hi
    rw [show (cM (Gm cs χ c c')).mulVec z' = ib w from flip2 hM hf _] at h5
    refine ⟨cjO o, (cjO_cont.tendsto o).comp (h5.comp (ib_nhds w)), (cjO_cont.tendsto o).comp (h4.comp ?_)⟩
    have h6 := ib_nhds ((cM (Gm cs χ c c')).mulVec w)
    rwa [ib_cM] at h6
  perm c hc e w hw := by
    show cjO (V (c ∘ e) (ib (w ∘ e))) = cjO (V c (ib w))
    rw [show ib (w ∘ e) = ib w ∘ e from rfl, hT.perm c hc e _ (ib_RT.2 hw)]

theorem zS_wq (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {s : CS χ} (h : s.1 ∈ Ut χ (⟨c, hc⟩, Finset.univ)) : s.1 ∈ Tube χ c ∧ zS χ (⟨c, hc⟩, Finset.univ) s = ib (wq χ c s.1) := by
  have h1 : s.1 ∈ Tube χ c := (Set.ext_iff.1 (tube_Ut cs χ hM hc) s.1).2 h
  refine ⟨h1, ?_⟩
  exact (zS_wm _ s).trans (congrArg ib (wm_cone cs χ hM hc _ (cone_of_nonneg cs χ hM hc fun i => ((ONECLUSTER.mem_Tube cs χ).1 h1 i).le)))

theorem glue_ex (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (hT : Tubes cs χ R V) : ∃ G, FlatZ cs χ R Set.univ G ∧ Vals χ V G := by
  obtain ⟨G, h1, h2, h3⟩ := COVERTUBE.glued hM (tube0 hM hT)
  refine ⟨fun s => cjO (G s), (flatZ_iff hM hR _).2 ?_, fun c hc s hs => ?_⟩
  · have : (fun s => cjO (cjO (G s))) = G := funext fun s => cjO_cjO _
    rw [this]; exact ⟨h1, h2⟩
  · obtain ⟨h4, h5⟩ := zS_wq hM hc hs
    show cjO (G s) = _
    rw [h3 c hc s h4, h5]
    exact cjO_cjO _

theorem glue_uniq (hM : IsIrreducible M) (hR : IsRealForm cs χ R) {G G' : CS χ → Orb cs} (h : FlatZ cs χ R Set.univ G) (h' : FlatZ cs χ R Set.univ G') (hv : Vals χ V G) (hv' : Vals χ V G') : G = G' := by
  have : PreconnectedSpace (CS χ) := (CLMAXI.orb_top hM χ).2.1
  have hO := lists_O cs χ
  have h1 : (fun _ : B => Complex.I) ∈ HP B := fun i => by simp
  have h2 : (COVERTUBE.pt hM hO h1).1 ∈ Tube χ O := by
    show ∀ i, 0 < (wq χ O _ i).im
    rw [COVERTUBE.pt_wq]; exact h1
  exact funext fun s => flat2 hM hR h h' isPreconnected_univ ((Ut_open cs χ (⟨O, hO⟩, Finset.univ)).preimage continuous_subtype_val) (Set.subset_univ _) ⟨COVERTUBE.pt hM hO h1, by
    rw [tube_Ut cs χ hM hO] at h2; exact h2⟩ (fun s hs => (hv O hO s hs).trans (hv' O hO s hs).symm) (Set.mem_univ s)

/-- **Proposition VI.39** -/
theorem glue (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (hT : Tubes cs χ R V) : ∃! G, FlatZ cs χ R Set.univ G ∧ Vals χ V G := by
  obtain ⟨G, h1, h2⟩ := glue_ex hM hR hT
  exact ⟨G, ⟨h1, h2⟩, fun G' h => glue_uniq hM hR h.1 h1 h.2 h2⟩

end Glue
end FLISO3

/-! ## Part G: the start value, the real form of the print, Theorem VI.43, and the existence of the maps `G_C` -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm IsFlat RealAt FrameAt)
open FANCHAR (Lists)
open REDUCE (HP TFrame HP_open)
open CLCROSS (FlatOn Base)
open ONECLUSTER (Tube wq tube_Ut wm_cone tube_CS)

section Sheet
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {ϖ : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {s : B → ℝ}

theorem edge_conj (hM : IsIrreducible M) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) (j : B) {z : B → ℂ} (hz : z ∈ tube M) : p j (bar z) = starRingEnd ℂ (p j z) := by
  obtain ⟨p', h1, h2, h3, -, h5, -⟩ := (CLBOUND.unitProof_CLBOUND B W M cs hM χ).2.2.2.2.2 ϖ hω
  have h6 : ∀ z ∈ closure (tube M), p j z = p' j z := fun z hz => by
    rw [h3 _ (hp.1 j) z hz, Finset.sum_eq_single j (fun i _ hi => by rw [hp.2, ite_eq_right hi, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), hp.2, ite_eq_left rfl, one_mul]
  have hz' : bar z ∈ tube M := fun i => by rw [pr_bar, Complex.conj_re]; exact hz i
  rw [h6 _ (subset_closure hz'), h6 _ (subset_closure hz)]
  exact h5 j z (subset_closure hz)

theorem tube_bar {z : B → ℂ} (hz : z ∈ tube M) : bar z ∈ tube M := fun i => by rw [pr_bar, Complex.conj_re]; exact hz i

theorem cg_pO (hM : IsIrreducible M) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) {z : B → ℂ} (hz : z ∈ tube M) : cg (pO χ s p) z = QQ χ s p z := funext fun j => by
  show Complex.I * starRingEnd ℂ ((if χ.colour j then Complex.I else 1) * ((s j : ℂ) * p j (bar z))) = kc χ j * ((s j : ℂ) * p j z)
  rw [edge_conj hM hω hp j hz, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  unfold kc
  split_ifs
  · rw [Complex.conj_I]; linear_combination -((s j : ℂ) * p j z) * Complex.I_mul_I
  · rw [map_one]; ring

theorem cg_QQ (hM : IsIrreducible M) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) {z : B → ℂ} (hz : z ∈ tube M) : cg (QQ χ s p) z = pO χ s p z := by
  have h := cg_pO (s := s) hM hω hp (tube_bar hz)
  show ib (QQ χ s p (bar z)) = _
  rw [← h]; show ib (ib (pO χ s p (bar (bar z)))) = _
  rw [ib_ib, bar_bar]

theorem bar_tp {x : B → ℝ} (t : ℝ) : bar (tp cs χ t x) = Complex.exp (-(((2 / ((χ.order : ℝ) + 2) * t : ℝ) : ℂ) * Complex.I)) • re2c x := by
  unfold tp
  rw [bar_smul, show bar (re2c x) = re2c x from funext fun i => Complex.conj_ofReal _, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_mul, map_div₀, map_add, Complex.conj_I, Complex.conj_ofReal, show starRingEnd ℂ (χ.order : ℂ) = χ.order from Complex.conj_natCast _, show starRingEnd ℂ (2 : ℂ) = 2 from map_ofNat _ 2]
  push_cast; ring

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {V : (B → B →₀ ℝ) → (B → ℂ) → Orb cs}

/-- **Theorem VI.43** -/
theorem sheet (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) (hs : ∀ j, 0 < s j) (hR : IsRealForm cs χ R) (hT : Tubes cs χ R V)
    (hV : Start cs χ p s (V O)) {G : CS χ → Orb cs} (hG : FlatZ cs χ R Set.univ G) (hv : Vals χ V G) : IsHomeomorph G := by
  have hO := lists_O cs χ
  have pi0 := Real.pi_pos
  obtain ⟨h1, h3⟩ := (flatZ_iff hM hR G).1 hG
  have hcov := CLCOVER.cover hM h2 (cR_form hR) h1 h3
  obtain ⟨q, E⟩ := CLCROSS.eb_of hM hω hp
  choose dd d1 d2 d3 using CLHREAL.numbers cs hM h2 hω E
  have D : CLHREAL.TD cs χ p dd := ⟨fun s hs j k => d3 j s hs k, d1, (CLHREAL.half_bc cs hM h2 hω E d1 (fun j k => d2 j k) fun s hs j k => d3 j s hs k).1⟩
  have hG' : ∀ c, Lists χ c → ∀ a : CS χ, a.1 ∈ Tube χ c → cjO (G a) = cV V c (wq χ c a.1) := fun c hc a ha => by
    have h4 : a.1 ∈ Ut χ (⟨c, hc⟩, Finset.univ) := (Set.ext_iff.1 (tube_Ut cs χ hM hc) a.1).1 ha
    rw [hv c hc a h4, (zS_wq hM hc h4).2]; rfl
  have T0 := tube0 hM hT
  -- the start value in the coordinates `w`
  have hB : Base cs χ p s (cV V O) := by
    obtain ⟨Γ, -, t, ht, x, hx, e, he, -⟩ := CLBASE.baseEx hM h2 χ hω hp
    have he' : vc cs e.1 = tp cs χ t x := he
    have hh : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
    have h5 : vc cs (cjR e).1 = Complex.exp (-(((2 / ((χ.order : ℝ) + 2) * t : ℝ) : ℂ) * Complex.I)) • re2c x := by rw [vc_cjR, he', bar_tp]
    have h6 := hV x hx (2 / ((χ.order : ℝ) + 2) * t) ⟨mul_pos (div_pos two_pos hh) ht.1, by
      rw [div_mul_eq_mul_div]; exact div_lt_div_of_pos_right (by linarith [ht.2]) hh⟩ (cjR e) h5
    have htu : vc cs e.1 ∈ tube M := by rw [he']; exact tp_tube cs hM ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx
    have h7 : pO χ s p (vc cs (cjR e).1) = ib (QQ χ s p (vc cs e.1)) := by
      rw [← cg_pO hM hω hp htu, vc_cjR]; exact (ib_ib _).symm
    rw [h7] at h6
    have h8 := cV_frame h6
    rw [cjR_cjR] at h8
    refine ⟨cV_flat hT hO, t, ht, x, hx, e, he, ?_⟩
    refine Fr_TFrame.1 ((Fr_TFrame.2 h8).congr .rfl .rfl ?_)
    filter_upwards [isOpen_tube.mem_nhds htu] with z hz using (cg_pO hM hω hp hz).symm
  have hi : Function.Injective fun a => cjO (G a) := by
    obtain ⟨d₀, -⟩ : ∃ d₀ : Orb cs, True := ⟨cjO (G ⟨_, (CS_nonempty cs χ hM).choose_spec⟩), trivial⟩
    exact CLCROSS.one_sheet hM h2 hω hp E D hs hcov hG' (fun c hc => cV_flat hT hc) (fun c c' k hf w hw => T0.wall c c' k hf w hw.1 (by have := hw.2.1; linarith) hw.2.2) (d₀ := d₀)
      fun x hx => CLCROSS.base_real hM hω hp hs hB hx
  have h9 : IsHomeomorph fun a => cjO (G a) :=
    ⟨h1.1, hcov.isOpenMap, hi, CLCOVER.cover_surj hM χ hcov⟩
  have h10 : G = cjH ∘ fun a => cjO (G a) := funext fun a => (cjO_cjO _).symm
  rw [h10]
  exact cjH.isHomeomorph.comp h9
end Sheet
end FLISO3

/-! ## Part H: the real form of the print and the existence of the maps `G_C` -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm IsFlat RealAt FrameAt)
open FANCHAR (Lists)
open REDUCE (HP TFrame HP_open)
open CLCROSS (FlatOn Base ptT ptT_eq ptT_cont)
open ONECLUSTER (Tube wq tube_Ut wm_cone tube_CS)

section RealForm
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {ϖ : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {s : B → ℝ}

theorem wC_bar (g : W) (z : B → ℂ) : CLHREAL.wC cs g (bar z) = bar (CLHREAL.wC cs g z) := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  show CLHREAL.wC cs g (bar (vc cs e)) = bar (CLHREAL.wC cs g (vc cs e))
  rw [← vc_cj, CLHREAL.wC_vc, CLHREAL.wC_vc, ← cj_smul, vc_cj]

theorem sol_cg {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSol cs χ f (bar z)) : IsSol cs χ (fun z => Complex.I * starRingEnd ℂ (f (bar z))) z := by
  have h1 := sol_bar h
  have h5 : IsSol cs χ (fun _ => (0 : ℂ)) z := ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => by simp, by simp⟩⟩
  by_cases hB : Nonempty B
  · obtain ⟨i⟩ := hB
    have h6 := (sol_comb cs χ h5 (G := fun z _ => cf f z) (fun _ => h1) fun j => if j = i then -Complex.I else 0).1
    convert h6 using 2 with z
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]
    show Complex.I * starRingEnd ℂ (f (bar z)) = 0 - -Complex.I * starRingEnd ℂ (f (bar z)); ring
  · have h7 := h1.2.self_of_nhds.2
    have h8 : ∀ y : B → ℂ, y = z := fun y => funext fun i => absurd ⟨i⟩ hB
    have h9 : ∀ y : B → ℂ, y = 0 := fun y => funext fun i => absurd ⟨i⟩ hB
    rw [h9 z, map_zero] at h7
    have h10 : cf f 0 = 0 := by
      have : ((χ.order : ℂ) + 2) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast (show χ.order + 2 ≠ 0 by omega)) two_ne_zero
      exact (mul_eq_zero.1 h7.symm).resolve_left this
    have h11 : (fun z => Complex.I * starRingEnd ℂ (f (bar z))) = fun _ => 0 := funext fun y => by
      show Complex.I * cf f y = 0
      rw [h9 y, h10, mul_zero]
    rw [h11]; exact h5

theorem rc_bar (hM : IsIrreducible M) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) (c : B → ℝ) {y : B → ℂ} (hy : y ∈ tube M) :
    Complex.I * starRingEnd ℂ (CLHREAL.rc χ p c (bar y)) = CLHREAL.rc (QGFan.op χ) p c y := by
  unfold CLHREAL.rc CLHREAL.qq
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edge_conj hM hω hp i hy, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have : (QGFan.op χ).colour i = !χ.colour i := rfl
  rw [this]
  cases χ.colour i
  · simp; ring_nf; simp
  · simp; ring

theorem RF_bar (hM : IsIrreducible M) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) {f : (B → ℂ) → ℂ} {e : Reg cs} (h : f ∈ CLHREAL.RF cs χ p e) :
    (fun z => Complex.I * starRingEnd ℂ (f (bar z))) ∈ CLHREAL.RF cs (QGFan.op χ) p (cjR e) := by
  obtain ⟨h1, g, h2, c, h3⟩ := h
  have hb : Tendsto (bar : (B → ℂ) → B → ℂ) (𝓝 (vc cs (cjR e).1)) (𝓝 (vc cs e.1)) := by
    have := (bar_cont (B := B)).tendsto (vc cs (cjR e).1)
    rw [vc_cjR, bar_bar] at this
    rwa [vc_cjR]
  have hb' : Tendsto (bar : (B → ℂ) → B → ℂ) (𝓝 (vc cs e.1)) (𝓝 (vc cs (cjR e).1)) := by
    have := (bar_cont (B := B)).tendsto (vc cs e.1)
    rwa [← vc_cjR] at this
  refine ⟨(HOLALL.sol_op χ _ _).2 (sol_cg (by rw [vc_cjR, bar_bar]; exact h1)), g, ?_, c, ?_⟩
  · refine hb'.frequently (h2.mono fun z hz => ?_)
    rw [wC_bar]; exact tube_bar hz
  · filter_upwards [hb.eventually h3] with z hz h4
    have h5 : CLHREAL.wC cs g (bar z) ∈ tube M := by rw [wC_bar]; exact tube_bar h4
    rw [hz h5, wC_bar, rc_bar hM hω hp c h4]

theorem cR_RF (hM : IsIrreducible M) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) : cR (CLHREAL.RF cs χ p) = MR cs χ p := funext fun e => Set.ext fun f => by
  constructor
  · intro h
    have h1 := RF_bar hM hω hp h
    rw [cjR_cjR] at h1
    have : (fun z => Complex.I * starRingEnd ℂ (Complex.I * starRingEnd ℂ (f (bar (bar z))))) = f := funext fun z => by
      rw [bar_bar, map_mul, Complex.conj_conj, Complex.conj_I]; linear_combination -(f z) * Complex.I_mul_I
    rwa [this] at h1
  · intro h
    have h1 := RF_bar (χ := QGFan.op χ) hM hω (HOLALL.edge_op χ hp) h
    rw [QGFan.op_op] at h1
    exact h1

theorem MR_form (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) : IsRealForm cs χ (MR cs χ p) ∧
    ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ f, f ∈ MR cs χ p e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * ((if χ.colour i then Complex.I else 1) * p i z) := by
  obtain ⟨q, E⟩ := CLCROSS.eb_of hM hω hp
  choose dd d1 d2 d3 using CLHREAL.numbers cs hM h2 hω E
  have D : CLHREAL.TD cs χ p dd := ⟨fun s hs j k => d3 j s hs k, d1, (CLHREAL.half_bc cs hM h2 hω E d1 (fun j k => d2 j k) fun s hs j k => d3 j s hs k).1⟩
  have h1 := CLHREAL.real_form cs hM hω E D
  refine ⟨by rw [← cR_RF hM hω hp]; exact cR_form h1.1, fun e he f => ?_⟩
  obtain ⟨q', E'⟩ := CLCROSS.eb_of (χ := QGFan.op χ) hM hω (HOLALL.edge_op χ hp)
  choose dd' d1' d2' d3' using CLHREAL.numbers cs hM h2 hω E'
  have D' : CLHREAL.TD cs (QGFan.op χ) p dd' := ⟨fun s hs j k => d3' j s hs k, d1', (CLHREAL.half_bc cs hM h2 hω E' d1' (fun j k => d2' j k) fun s hs j k => d3' j s hs k).1⟩
  have h3 := (CLHREAL.real_form cs hM hω E' D').2 e he f
  have h4 : ∀ i z, CLHREAL.qq (QGFan.op χ) p i z = (if χ.colour i then Complex.I else 1) * p i z := fun i z => by
    unfold CLHREAL.qq
    rw [show (QGFan.op χ).colour i = !χ.colour i from rfl]
    cases χ.colour i <;> simp
  simp only [h4] at h3
  exact h3

/-- **the maps `G_C` exist** (Theorem VI.28, Theorem VI.34, Theorem VI.35 together) -/
theorem tubes_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) (hs : Norm cs χ p s) :
    ∃ V, Tubes cs χ (MR cs χ p) V ∧ Start cs χ p s (V O) := by
  obtain ⟨hs, d, hd, hsd⟩ := hs
  have pi0 := Real.pi_pos
  have hO := lists_O cs χ
  have T2 : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  obtain ⟨Γ₁, h3⟩ := CLBASE.baseEx hM h2 χ hω hp
  obtain ⟨Γ₂, h4⟩ := CLBASE.baseEx_op hM h2 χ hω hp
  obtain ⟨Γ₁', h5⟩ := CLBELT.base_scale h3 hs
  obtain ⟨Γ₂', h6⟩ := CLBELT.base_scale h4 hs
  have hBr := CLBELT.bridge_of CLBELT.part_chain CLBELT.part_full hM h2 hω hp hs (Γ := fun c => if c then Γ₁' else Γ₂') (fun c => by cases c; exacts [h6, h5])
    ((CLENDS.unitProof_CLENDS B W M cs hM h2 χ ϖ hω p hp).2.2.2 d hd).1 hsd (CLFLOW.flow1 cs χ hM h2) (CLDISC.disc_all hM χ)
  have hBr' : CLCROSS.Bridge χ Γ₁' := hBr
  obtain ⟨q, E⟩ := CLCROSS.eb_of hM hω hp
  choose dd d1 d2 d3 using CLHREAL.numbers cs hM h2 hω E
  have D : CLHREAL.TD cs χ p dd := ⟨fun s hs j k => d3 j s hs k, d1, (CLHREAL.half_bc cs hM h2 hω E d1 (fun j k => d2 j k) fun s hs j k => d3 j s hs k).1⟩
  obtain ⟨hR, hRe⟩ := CLHREAL.real_form cs hM hω E D
  obtain ⟨hF, t₁, ht₁, x₁, hx₁, e₁, he₁, hTF⟩ := h5
  have he' : vc cs e₁.1 = tp cs χ t₁ x₁ := he₁
  have hw : QQ χ s p (vc cs e₁.1) ∈ HP B := by rw [he']; exact CLCROSS.QQ_ray hM hω hp hs hx₁ ht₁
  have het : vc cs e₁.1 ∈ tube M := by rw [he']; exact tp_tube cs hM ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩ hx₁
  have hreal : ∀ i, (fun z => QQ χ s p z i) ∈ CLHREAL.RF cs χ p e₁ := fun i => (hRe e₁ het _).2 ⟨Pi.single i (s i), Eventually.of_forall fun z => by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    show kc χ i * ((s i : ℂ) * p i z) = (s i : ℂ) * ((if χ.colour i then 1 else Complex.I) * p i z)
    unfold kc; ring⟩
  obtain ⟨Γ, hT, hΓ⟩ := CLCROSS.tube_of_bridge hM hF ⟨_, hw, e₁, _, hTF, hreal⟩ hBr'
  obtain ⟨G₀, a1, a2, a3⟩ := COVERTUBE.glued hM hT
  -- the flat map in the coordinates `z`
  have hG : FlatZ cs χ (MR cs χ p) Set.univ fun a => cjO (G₀ a) := by
    refine (flatZ_iff hM (MR_form hM h2 hω hp).1 _).2 ?_
    have : (fun a => cjO (cjO (G₀ a))) = G₀ := funext fun a => cjO_cjO _
    rw [this, ← cR_RF hM hω hp, cR_cR]
    exact ⟨a1, a2⟩
  refine ⟨cV Γ, ⟨fun c hc => cjO_cont.comp_continuousOn ((hT.cont c hc).comp ib_cont.continuousOn fun z hz => ib_HP.2 hz), fun c hc z hz => ?_, fun c c' x hf z h7 h8 h9 => ?_, fun c hc e z hz => ?_⟩, ?_⟩
  · -- the frame comes from the global map
    obtain ⟨s₁⟩ : Nonempty (CS χ) := ⟨⟨_, (CS_nonempty cs χ hM).choose_spec⟩⟩
    have hz' := ib_HP.2 hz
    let g : (B → ℂ) → CS χ := fun z => ptT hM hc s₁ (ib z)
    have b1 : ∀ v ∈ RT B, wq χ c (g v).1 = ib v := fun v hv => by
      show wq χ c (ptT hM hc s₁ (ib v)).1 = _
      rw [ptT_eq hM hc s₁ (ib_HP.2 hv), COVERTUBE.pt_wq]
    have b2 : ∀ v ∈ RT B, (g v).1 ∈ Tube χ c := fun v hv i => by rw [b1 v hv]; exact ib_HP.2 hv i
    have b3 : ∀ v ∈ RT B, (g v).1 ∈ Ut χ (⟨c, hc⟩, Finset.univ) := fun v hv => (Set.ext_iff.1 (tube_Ut cs χ hM hc) _).1 (b2 v hv)
    have hRT : IsOpen (RT B) := by
      have : RT B = ib ⁻¹' HP B := Set.ext fun v => ib_HP.symm
      rw [this]; exact HP_open.preimage ib_cont
    have b4 : ContinuousAt g z := ((ptT_cont hM hc s₁).continuousAt (HP_open.mem_nhds hz')).comp ib_cont.continuousAt
    obtain ⟨e, f, h1, h2⟩ := hG.2.2 (g z) trivial _ (b3 z hz)
    refine ⟨e, f, (Fr.comp b4 h1).congr ?_ ?_ .rfl, h2⟩
    · filter_upwards [hRT.mem_nhds hz] with v hv
      show v = zS χ _ (g v)
      rw [(zS_wq hM hc (b3 v hv)).2, b1 v hv, ib_ib]
    · filter_upwards [hRT.mem_nhds hz] with v hv
      show cjO (Γ c (ib v)) = cjO (G₀ (g v))
      rw [a3 c hc _ (b2 v hv), b1 v hv]
  · have hf' := CLJUMP.flip_symm cs χ hf
    have e1 : ∀ i, (ib z i).re = (z i).im := fun i => by rw [ib_apply]; simp
    have e2 : ∀ i, (ib z i).im = (z i).re := fun i => by rw [ib_apply]; simp
    let w' := (cM (Gm cs χ c' c)).mulVec (ib z)
    have z1 : ∀ i, w' i = if i = x then -ib z x else ib z i + (Gm cs χ c' c i x : ℂ) * ib z x := flipv hM hf' _
    obtain ⟨o, k4, k5⟩ := hT.wall c' c x hf' w' (by rw [z1, ite_eq_left rfl, Complex.neg_im, e2, h7, neg_zero]) (by rw [z1, ite_eq_left rfl, Complex.neg_re, e1]; linarith) fun i hi => by
      rw [z1, ite_eq_right hi, Complex.add_im, Complex.im_ofReal_mul, e2, e2, h7, mul_zero, add_zero]; exact h9 i hi
    have k6 : ((Gm cs χ c' c).map ((↑) : ℝ → ℂ)).mulVec w' = ib z := flip2 hM hf' _
    rw [k6] at k5
    refine ⟨cjO o, (cjO_cont.tendsto o).comp (k5.comp (ib_nhds' z)), (cjO_cont.tendsto o).comp (k4.comp ?_)⟩
    have k7 := ib_nhds' ((cM (Gm cs χ c' c)).mulVec z)
    rwa [ib_cM] at k7
  · show cjO (Γ (c ∘ e) (ib (z ∘ e))) = cjO (Γ c (ib z))
    rw [show ib (z ∘ e) = ib z ∘ e from rfl, hT.perm c hc e _ (ib_HP.2 hz)]
  · -- the start value
    intro x hx ε hε e he
    have hh : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
    have hFO : FlatOn cs χ (Γ O) (HP B) := ⟨hT.cont O hO, hT.flat O hO⟩
    let t : ℝ := ε * ((χ.order : ℝ) + 2) / 2
    have ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by have := hε.1; positivity, by
      have := (lt_div_iff₀ hh).1 hε.2
      show ε * ((χ.order : ℝ) + 2) / 2 < _; linarith⟩
    have c1 : vc cs (cjR e).1 = tp cs χ t x := by
      rw [vc_cjR, he, ← bar_bar (tp cs χ t x), bar_tp]
      congr 5
      show ((ε : ℂ)) = ((2 / ((χ.order : ℝ) + 2) * (ε * ((χ.order : ℝ) + 2) / 2) : ℝ) : ℂ)
      congr 1; field_simp
    have hreg : ∀ x ∈ oCh M, ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), tp cs χ t x ∈ tube M := fun x hx t ht => tp_tube cs hM ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx
    have c2 : ∀ᶠ z in 𝓝 (tp cs χ t₁ x₁), Γ O (QQ χ s p z) = CLCROSS.oz cs (oc cs e) z := by
      have h1 := (near_right hTF (hF.at HP_open hw)).2
      have h2 : ∀ᶠ z in 𝓝 (rv cs e₁), Γ₁' (QQ χ s p z) = CLCROSS.oz cs (oc cs e) z := ev_iff.1 (h1.mono fun e' he' => by rw [CLCROSS.oz_rv]; exact he')
      rw [show rv cs e₁ = tp cs χ t₁ x₁ from he'] at h2
      have h3 := (CLCROSS.QQ_an hM hω hp hs (hreg _ hx₁ t₁ ht₁)).continuousAt.eventually (HP_open.mem_nhds (CLCROSS.QQ_ray hM hω hp hs hx₁ ht₁))
      filter_upwards [h2, h3] with z h4 h5
      rw [hΓ h5, h4]
    have c3 := CLCROSS.cont_z hM HP_open hFO (f := QQ χ s p) (d := oc cs e) (K := (fun y : ℝ × (B → ℝ) => tp cs χ y.1 y.2) '' (Set.Ioo 0 (Real.pi / 2) ×ˢ oCh M))
      (((convex_Ioo _ _).prod CLCROSS.oCh_convex).isPreconnected.image _ CLCROSS.tp_cont.continuousOn) (by rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact CLCROSS.QQ_an hM hω hp hs (hreg _ hy t ht))
      (by rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact CLCROSS.QQ_ray hM hω hp hs hy ht) (by rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact CLCROSS.regZ_of (tube_reg cs hM χ (hreg _ hy t ht)))
      ⟨(t₁, x₁), ⟨ht₁, hx₁⟩, rfl⟩ c2 _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    have c3' : ∀ᶠ e' in 𝓝 (cjR e), Γ O (QQ χ s p (rv cs e')) = oc cs e' := by
      have : ∀ᶠ z in 𝓝 (vc cs (cjR e).1), Γ O (QQ χ s p z) = CLCROSS.oz cs (oc cs e) z := by rw [c1]; exact c3
      exact (ev_iff.2 this).mono fun e' h => by rw [h, CLCROSS.oz_rv]
    have c4 : vc cs (cjR e).1 ∈ tube M := by rw [c1]; exact hreg x hx t ht
    have c5 : QQ χ s p (vc cs (cjR e).1) ∈ HP B := by rw [c1]; exact CLCROSS.QQ_ray hM hω hp hs hx ht
    obtain ⟨g, hg⟩ := hFO.2 _ c5 (cjR e) c3'.self_of_nhds
    have hQc : Tendsto (fun e' => (QQ χ s p (rv cs e'), e')) (𝓝 (cjR e)) (𝓝 (QQ χ s p (vc cs (cjR e).1), cjR e)) :=
      Tendsto.prodMk_nhds (ContinuousAt.comp (g := QQ χ s p) (f := rv cs) (CLCROSS.QQ_an hM hω hp hs c4).continuousAt rv_emb.continuous.continuousAt) tendsto_id
    have c6 : QQ χ s p =ᶠ[𝓝 (rv cs (cjR e))] g := ev_iff.1 (by filter_upwards [hQc.eventually hg.2.2, c3'] with e' h1 h2 using (h1 h2).symm)
    have c7 : Fr cs χ id (Γ O) (QQ χ s p (vc cs (cjR e).1)) (cjR e) (QQ χ s p) := (Fr_TFrame.2 hg).congr .rfl .rfl c6
    have c8 : ib (pO χ s p (vc cs e.1)) = QQ χ s p (vc cs (cjR e).1) := by
      rw [← cg_pO hM hω hp c4, vc_cjR]; show _ = ib (pO χ s p (bar (bar (vc cs e.1)))); rw [bar_bar]
    rw [← c8] at c7
    have c9 := cV_frame c7
    rw [cjR_cjR] at c9
    refine (Fr_TFrame.2 c9).congr .rfl .rfl ?_
    have c10 : vc cs e.1 ∈ tube M := by have := tube_bar c4; rwa [vc_cjR, bar_bar] at this
    filter_upwards [isOpen_tube.mem_nhds (show rv cs e ∈ tube M from c10)] with z hz using (cg_QQ hM hω hp hz).symm

/-- numbers `s_j` with the printed normalisation exist -/
theorem norm_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) : ∃ s, Norm cs χ p s := by
  obtain ⟨d, hd⟩ := CLBELT.halfNum_ex hM h2 χ hω hp
  obtain ⟨s, hs, h⟩ := CLNUM.num_all hM h2 hω hp hd
  exact ⟨s, hs, d, hd, h⟩
end RealForm
end FLISO3

/-! ## Part I: Lemma VI.41 -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)

section Loop
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- `z_C` on the whole space `T × T` -/
noncomputable def zT (χ : Bicolouring cs) (c : B → B →₀ ℝ) (z : TT χ × TT χ) : B → ℂ := fun i => (q (QGFan.op χ) c z.2.1 i : ℂ) + (q χ c z.1.1 i : ℂ) * Complex.I

theorem zT_re (c : B → B →₀ ℝ) (z : TT χ × TT χ) (i : B) : (zT χ c z i).re = q (QGFan.op χ) c z.2.1 i := by simp [zT]
theorem zT_im (c : B → B →₀ ℝ) (z : TT χ × TT χ) (i : B) : (zT χ c z i).im = q χ c z.1.1 i := by simp [zT]

/-- `z_C` is a homeomorphism of `T × T` onto `ℂ^C` -/
noncomputable def ZH (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) : (TT χ × TT χ) ≃ₜ (B → ℂ) := (wH cs χ hM (⟨c, hc⟩, ∅)).trans ibH

theorem ZH_apply (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) (z : TT χ × TT χ) : ZH hM hc z = zT χ c z := funext fun i => by
  show ib (wm χ (⟨c, hc⟩, ∅) z) i = _
  rw [ib_apply]
  show Complex.I * starRingEnd ℂ ((q χ c z.1.1 i : ℂ) + (q (QGFan.op χ) c z.2.1 i : ℂ) * Complex.I) = _
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  unfold zT; linear_combination -(q (QGFan.op χ) c z.2.1 i : ℂ) * Complex.I_mul_I

theorem zT_symm (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) (v : B → ℂ) : zT χ c ((ZH hM hc).symm v) = v := by rw [← ZH_apply hM hc, Homeomorph.apply_symm_apply]
theorem zT_cont (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) : Continuous (zT χ c) := by
  rw [show zT χ c = ZH hM hc from funext fun z => (ZH_apply hM hc z).symm]; exact (ZH hM hc).continuous

theorem coneT (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} (h : ∀ i, 0 ≤ (zT χ c z i).re) : z.2.1 ∈ TTD χ c := by
  have h1 : z.2.1 ∈ TT (QGFan.op χ) := by rw [TT_op]; exact z.2.2
  have h2 := cone_of_nonneg cs (QGFan.op χ) hM ((lists_op cs χ).2 hc) (φ := ⟨z.2.1, h1⟩) fun i => by have := h i; rwa [zT_re] at this
  exact ⟨z.2.2, h2.2⟩

theorem psi_eq (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} (h : ∀ i, 0 ≤ (zT χ c z i).re) (i : B) : z.2.1 (lab hc i) = (zT χ c z i).re := by
  rw [zT_re, ONECLUSTER.qb_own cs χ hM hc (coneT hM hc h)]

theorem mem_all (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} (h : ∀ i, 0 < (zT χ c z i).re) : z ∈ Ut χ (⟨c, hc⟩, Finset.univ) :=
  ⟨fun i _ => by rw [psi_eq hM hc fun i => (h i).le]; exact h i, fun i hi => absurd (Finset.mem_univ i) hi⟩

theorem mem_E (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} {x : B} (h0 : (zT χ c z x).re = 0) (h1 : 0 < (zT χ c z x).im) (h : ∀ e, e ≠ x → 0 < (zT χ c z e).re) : z ∈ Ut χ (⟨c, hc⟩, Finset.univ.erase x) := by
  have h2 : ∀ i, 0 ≤ (zT χ c z i).re := fun i => by by_cases hi : i = x; exacts [by rw [hi, h0], (h i hi).le]
  refine ⟨fun i hi => by rw [psi_eq hM hc h2]; exact h i (Finset.ne_of_mem_erase hi), fun i hi => ?_⟩
  have : i = x := by by_contra h3; exact hi (Finset.mem_erase.2 ⟨h3, Finset.mem_univ i⟩)
  rw [this]; rw [zT_im] at h1; exact h1

/-- the support of `ψ` at a point on the wall -/
theorem supp_E (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} {x : B} (h0 : (zT χ c z x).re = 0) (h : ∀ e, e ≠ x → 0 < (zT χ c z e).re) (b : Lbl cs) : z.2.1 b ≠ 0 ↔ ∃ e, e ≠ x ∧ c e = b.1 := by
  have h2 : ∀ i, 0 ≤ (zT χ c z i).re := fun i => by by_cases hi : i = x; exacts [by rw [hi, h0], (h i hi).le]
  constructor
  · intro hb
    obtain ⟨j, hj⟩ := (coneT hM hc h2).2 b hb
    refine ⟨j, fun hjx => hb ?_, hj⟩
    have : b = lab hc j := Subtype.ext hj.symm
    rw [this, psi_eq hM hc h2, hjx, h0]
  · rintro ⟨e, he, heb⟩
    have : b = lab hc e := Subtype.ext heb.symm
    rw [this, psi_eq hM hc h2]; exact (h e he).ne'

variable {c c' : B → B →₀ ℝ} {x : B}

theorem flipr (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) (u : B → ℝ) (i : B) : (Gm cs χ c c').mulVec u i = if i = x then -u x else u i + Gm cs χ c c' i x * u x := by
  have h := congrArg Complex.re (flipv hM hf (fun i => (u i : ℂ)) i)
  have h1 : (cM (Gm cs χ c c')).mulVec (fun i => (u i : ℂ)) i = (((Gm cs χ c c').mulVec u i : ℝ) : ℂ) := by
    simp [cM, Matrix.mulVec, dotProduct]
  rw [h1, Complex.ofReal_re] at h
  rw [h]; split_ifs <;> simp

/-- a point with given coordinates `q_C` -/
theorem q_sur (hM : IsIrreducible M) (hc : Lists χ c) (u : B → ℝ) : ∃ φ : TT χ, q χ c φ.1 = u := ⟨(hq cs χ hM hc).symm u, (hq cs χ hM hc).apply_symm_apply u⟩

theorem Gm_neg (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) {e : B} (he : e ≠ x) : Gm cs χ c c' e x = max (-exB χ c x e) 0 := by
  obtain ⟨φ, h⟩ := q_sur hM hf.1 (Pi.single x (-1))
  have h1 := ONECLUSTER.flip_neg cs χ hM hf φ.2 (by rw [h, Pi.single_eq_same]; norm_num)
  have h2 := ((trop_mut hM hf φ).2 e he).2 (by rw [h, Pi.single_eq_same]; norm_num)
  rw [h1, h, flipr hM hf, ite_eq_right he, Pi.single_eq_same, Pi.single_eq_of_ne he] at h2
  linarith

theorem Gm_pos (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) {e : B} (he : e ≠ x) : Gm cs χ c' c e x = max (exB χ c x e) 0 := by
  have hf' := CLJUMP.flip_symm cs χ hf
  obtain ⟨φ, h⟩ := q_sur hM hf.1 (Pi.single x 1)
  have t := trop_mut hM hf φ
  have h1 : q χ c φ.1 = (Gm cs χ c' c).mulVec (q χ c' φ.1) := ONECLUSTER.flip_neg cs χ hM hf' φ.2 (by rw [t.1, h, Pi.single_eq_same]; norm_num)
  have h2 := (t.2 e he).1 (by rw [h, Pi.single_eq_same]; norm_num)
  have h3 := congrFun h1 e
  rw [flipr hM hf', ite_eq_right he, t.1, h2, h, Pi.single_eq_same, Pi.single_eq_of_ne he] at h3
  linarith

/-- the change of the coordinates on the points with `ψ ∈ T_C'` and `q_C(φ)_x ≥ 0` -/
theorem K1 (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) {z : TT χ × TT χ} (h : z.2.1 ∈ TTD χ c') (h0 : 0 ≤ (zT χ c z x).im) : zT χ c' z = (cM (Gm cs χ c' c)).mulVec (zT χ c z) := by
  have hf' := CLJUMP.flip_symm cs χ hf
  have t := trop_mut hM hf z.1
  rw [zT_im] at h0
  have h1 : q (QGFan.op χ) c' z.2.1 = (Gm cs χ c' c).mulVec (q (QGFan.op χ) c z.2.1) := by
    rw [← chart_im cs χ hM hf.1 hf.2.1 h, ONECLUSTER.qb_own cs χ hM hf.2.1 h, q_own cs χ hM hf.2.1 h]
  funext i
  rw [flipv hM hf']
  apply Complex.ext
  · rw [zT_re, h1, flipr hM hf']
    split_ifs with hi
    · rw [Complex.neg_re, zT_re]
    · rw [Complex.add_re, Complex.re_ofReal_mul, zT_re, zT_re]
  · rw [zT_im]
    split_ifs with hi
    · rw [Complex.neg_im, zT_im, hi, t.1]
    · rw [Complex.add_im, Complex.im_ofReal_mul, zT_im, zT_im, (t.2 i hi).1 h0, Gm_pos hM hf hi]

/-- the change of the coordinates on the points with `ψ ∈ T_C` and `q_C(φ)_x ≤ 0` -/
theorem K2 (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) {z : TT χ × TT χ} (h : z.2.1 ∈ TTD χ c) (h0 : (zT χ c z x).im ≤ 0) : zT χ c' z = (cM (Gm cs χ c c')).mulVec (zT χ c z) := by
  have hf' := CLJUMP.flip_symm cs χ hf
  have h1 := K1 hM hf' h (by rw [zT_im, (trop_mut hM hf z.1).1]; rw [zT_im] at h0; linarith)
  rw [h1, flip2 hM hf]

end Loop
end FLISO3

/-! ## Part J: the path of Lemma VI.41 -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)

section Path
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {c c' : B → B →₀ ℝ} {x : B}

/-- `r e^{iτ}` -/
noncomputable def E1 (r τ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((τ : ℂ) * Complex.I)
theorem E1_re (r τ : ℝ) : (E1 r τ).re = r * Real.cos τ := by unfold E1; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
theorem E1_im (r τ : ℝ) : (E1 r τ).im = r * Real.sin τ := by unfold E1; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
theorem E1_cont (r : ℝ) : Continuous (E1 r) := by unfold E1; fun_prop
theorem E1_norm {r : ℝ} (hr : 0 < r) (τ : ℝ) : ‖E1 r τ‖ = r := by unfold E1; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
theorem E1_per (r τ : ℝ) : E1 r (τ + 2 * Real.pi) = E1 r τ := by
  apply Complex.ext
  · rw [E1_re, E1_re, Real.cos_add_two_pi]
  · rw [E1_im, E1_im, Real.sin_add_two_pi]

/-- the four arcs in coordinates: `m = m'_e`, `b = B_xe`, `s0 = ς₀` -/
noncomputable def a1 (x : B) (w : B → ℂ) (r τ : ℝ) : B → ℂ := fun i => if i = x then E1 r τ else w i
noncomputable def a2 (x : B) (w : B → ℂ) (m : B → ℝ) (r τ : ℝ) : B → ℂ := fun i => if i = x then -E1 r τ else w i + (m i : ℂ) * E1 r τ
/-- the angle on the arcs 3 and 4 -/
noncomputable def ka (s0 τ : ℝ) : ℝ := min τ (s0 + 2 * Real.pi)
/-- the factor of the arc 4 -/
noncomputable def ra (s0 τ : ℝ) : ℝ := max 0 (τ - (s0 + 2 * Real.pi))
noncomputable def a3 (x : B) (w : B → ℂ) (b : B → ℝ) (s0 r τ : ℝ) : B → ℂ := fun i => if i = x then E1 r (ka s0 τ) else w i + (((1 - ra s0 τ) * b i : ℝ) : ℂ) * E1 r (ka s0 τ)

theorem a1_cont (x : B) (w : B → ℂ) (r : ℝ) : Continuous (a1 x w r) := continuous_pi fun i => by
  unfold a1; by_cases h : i = x
  · simp only [h, ite_true]; exact E1_cont r
  · simp only [h, ite_false]; exact continuous_const
theorem a2_cont (x : B) (w : B → ℂ) (m : B → ℝ) (r : ℝ) : Continuous (a2 x w m r) := continuous_pi fun i => by
  unfold a2; by_cases h : i = x
  · simp only [h, ite_true]; exact (E1_cont r).neg
  · simp only [h, ite_false]; exact continuous_const.add (continuous_const.mul (E1_cont r))
theorem a3_cont (x : B) (w : B → ℂ) (b : B → ℝ) (s0 r : ℝ) : Continuous (a3 x w b s0 r) := continuous_pi fun i => by
  have h1 : Continuous fun τ => E1 r (ka s0 τ) := (E1_cont r).comp (by unfold ka; fun_prop)
  unfold a3; by_cases h : i = x
  · simp only [h, ite_true]; exact h1
  · simp only [h, ite_false]; exact continuous_const.add ((Complex.continuous_ofReal.comp (by unfold ra; fun_prop)).mul h1)

/-- the data of the lemma: `w = z_C(m)`, `w_x = r e^{i s0}`, `r (1 + |B_xe|) < Re w_e` -/
structure Dat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c c' : B → B →₀ ℝ) (x : B) (w : B → ℂ) (r s0 : ℝ) : Prop where
  flip : IsFlipAt χ c c' x
  rpos : 0 < r
  ang : s0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  wx : w x = E1 r s0
  we : ∀ e, e ≠ x → r * (1 + |exB χ c x e|) < (w e).re

variable {w : B → ℂ} {r s0 : ℝ}

/-- the numbers `m'_e` and `B_xe`, as entries of the matrices of the two flips -/
noncomputable def mp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c c' : B → B →₀ ℝ) (x : B) (e : B) : ℝ := Gm cs χ c' c e x
noncomputable def bb (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c c' : B → B →₀ ℝ) (x : B) (e : B) : ℝ := Gm cs χ c' c e x - Gm cs χ c c' e x

theorem bb_eq (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) {e : B} (he : e ≠ x) : bb cs χ c c' x e = exB χ c x e := by
  unfold bb; rw [Gm_pos hM hf he, Gm_neg hM hf he]
  rcases le_total 0 (exB χ c x e) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem mp_le (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) {e : B} (he : e ≠ x) : |mp cs χ c c' x e| ≤ |exB χ c x e| := by
  unfold mp; rw [Gm_pos hM hf he, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- the perturbed coordinates stay in the right half plane -/
theorem Dat.pert (h : Dat cs χ c c' x w r s0) {e : B} (he : e ≠ x) {t : ℝ} (ht : |t| ≤ |exB χ c x e|) (τ : ℝ) : 0 < (w e + (t : ℂ) * E1 r τ).re := by
  rw [Complex.add_re, Complex.re_ofReal_mul, E1_re]
  have h1 := h.we e he
  have h2 : |t * (r * Real.cos τ)| ≤ |exB χ c x e| * r := by
    rw [abs_mul, abs_mul, abs_of_pos h.rpos]
    have := Real.abs_cos_le_one τ
    have h3 : r * |Real.cos τ| ≤ r := by nlinarith [h.rpos]
    exact mul_le_mul ht h3 (mul_nonneg h.rpos.le (abs_nonneg _)) (abs_nonneg _)
  have h4 := (abs_le.1 h2).1
  nlinarith [h.rpos]

theorem Dat.w0 (h : Dat cs χ c c' x w r s0) {e : B} (he : e ≠ x) : 0 < (w e).re := by
  have := h.pert he (t := 0) (by rw [abs_zero]; exact abs_nonneg _) 0
  simpa using this

/-- the path in `T × T` -/
noncomputable def PT (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) (τ : ℝ) : TT χ × TT χ :=
  if τ ≤ Real.pi / 2 then (ZH hM h.flip.1).symm (a1 x w r τ)
  else if τ ≤ 3 * Real.pi / 2 then (ZH hM h.flip.2.1).symm (a2 x w (mp cs χ c c' x) r τ)
  else (ZH hM h.flip.1).symm (a3 x w (bb cs χ c c' x) s0 r τ)

theorem ka_eq {τ : ℝ} (h : τ ≤ s0 + 2 * Real.pi) : ka s0 τ = τ := min_eq_left h
theorem ra_eq {τ : ℝ} (h : τ ≤ s0 + 2 * Real.pi) : ra s0 τ = 0 := max_eq_left (by linarith)

theorem joint1 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) : (ZH hM h.flip.1).symm (a1 x w r (Real.pi / 2)) = (ZH hM h.flip.2.1).symm (a2 x w (mp cs χ c c' x) r (Real.pi / 2)) := by
  rw [← Homeomorph.symm_apply_eq, Homeomorph.symm_symm, ZH_apply]
  set z := (ZH hM h.flip.1).symm (a1 x w r (Real.pi / 2))
  have h1 : zT χ c z = a1 x w r (Real.pi / 2) := zT_symm hM h.flip.1 _
  have h2 : (zT χ c z x).re = 0 := by rw [h1]; unfold a1; rw [ite_eq_left rfl, E1_re, Real.cos_pi_div_two, mul_zero]
  have h3 : ∀ i, 0 ≤ (zT χ c z i).re := fun i => by
    by_cases hi : i = x
    · rw [hi, h2]
    · rw [h1]; unfold a1; rw [ite_eq_right hi]; exact (h.w0 hi).le
  have h4 : z.2.1 ∈ TTD χ c' := CLMAXI.flip_TTD cs χ h.flip (coneT hM h.flip.1 h3) (by rw [psi_eq hM h.flip.1 h3, h2])
  rw [K1 hM h.flip h4 (by rw [h1]; unfold a1; rw [ite_eq_left rfl, E1_im, Real.sin_pi_div_two, mul_one]; exact h.rpos.le), h1]
  funext i
  have hx : a1 x w r (Real.pi / 2) x = E1 r (Real.pi / 2) := ite_eq_left rfl
  rw [flipv hM (CLJUMP.flip_symm cs χ h.flip), hx]
  unfold a1 a2 mp
  split_ifs <;> rfl

theorem joint2 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) :
    (ZH hM h.flip.2.1).symm (a2 x w (mp cs χ c c' x) r (3 * Real.pi / 2)) = (ZH hM h.flip.1).symm (a3 x w (bb cs χ c c' x) s0 r (3 * Real.pi / 2)) := by
  symm
  rw [← Homeomorph.symm_apply_eq, Homeomorph.symm_symm, ZH_apply]
  have e0 : 3 * Real.pi / 2 ≤ s0 + 2 * Real.pi := by linarith [h.ang.1]
  have c0 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have c1 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  set z := (ZH hM h.flip.1).symm (a3 x w (bb cs χ c c' x) s0 r (3 * Real.pi / 2))
  have h1 : zT χ c z = a3 x w (bb cs χ c c' x) s0 r (3 * Real.pi / 2) := zT_symm hM h.flip.1 _
  have h0 : ∀ i, a3 x w (bb cs χ c c' x) s0 r (3 * Real.pi / 2) i = if i = x then E1 r (3 * Real.pi / 2) else w i + (bb cs χ c c' x i : ℂ) * E1 r (3 * Real.pi / 2) := fun i => by
    unfold a3; rw [ka_eq e0, ra_eq e0, sub_zero, one_mul]
  have h2 : (zT χ c z x).re = 0 := by rw [h1, h0, ite_eq_left rfl, E1_re, c0, mul_zero]
  have h3 : ∀ i, 0 ≤ (zT χ c z i).re := fun i => by
    by_cases hi : i = x
    · rw [hi, h2]
    · rw [h1, h0, ite_eq_right hi]; exact (h.pert hi (by rw [bb_eq hM h.flip hi]) _).le
  rw [K2 hM h.flip (coneT hM h.flip.1 h3) (by rw [h1, h0, ite_eq_left rfl, E1_im, c1]; linarith [h.rpos]), h1]
  funext i
  rw [flipv hM h.flip, h0, h0, ite_eq_left rfl]
  unfold a2 mp bb
  split_ifs
  · rfl
  · push_cast; ring

theorem PT_cont (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) : Continuous (PT hM h) := by
  unfold PT
  refine Continuous.if_le ((ZH hM h.flip.1).symm.continuous.comp (a1_cont x w r)) ?_ continuous_id continuous_const fun τ hτ => ?_
  · refine Continuous.if_le ((ZH hM h.flip.2.1).symm.continuous.comp (a2_cont x w _ r)) ((ZH hM h.flip.1).symm.continuous.comp (a3_cont x w _ s0 r)) continuous_id continuous_const fun τ hτ => ?_
    have hτ' : τ = 3 * Real.pi / 2 := hτ
    rw [hτ']; exact joint2 hM h
  · have hτ' : τ = Real.pi / 2 := hτ
    rw [hτ', ite_eq_left (by linarith [Real.pi_pos])]; exact joint1 hM h

theorem PT1 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (hτ : τ ≤ Real.pi / 2) : zT χ c (PT hM h τ) = a1 x w r τ := by
  unfold PT; rw [ite_eq_left hτ]; exact zT_symm hM h.flip.1 _
theorem PT2 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (h1 : Real.pi / 2 ≤ τ) (h2 : τ ≤ 3 * Real.pi / 2) : zT χ c' (PT hM h τ) = a2 x w (mp cs χ c c' x) r τ := by
  unfold PT
  by_cases h3 : τ ≤ Real.pi / 2
  · rw [ite_eq_left h3, le_antisymm h3 h1, joint1 hM h]; exact zT_symm hM h.flip.2.1 _
  · rw [ite_eq_right h3, ite_eq_left h2]; exact zT_symm hM h.flip.2.1 _
theorem PT3 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (h1 : 3 * Real.pi / 2 ≤ τ) : zT χ c (PT hM h τ) = a3 x w (bb cs χ c c' x) s0 r τ := by
  have pi0 := Real.pi_pos
  unfold PT
  rw [ite_eq_right (by linarith : ¬ τ ≤ Real.pi / 2)]
  by_cases h3 : τ ≤ 3 * Real.pi / 2
  · rw [ite_eq_left h3, le_antisymm h3 h1, joint2 hM h]; exact zT_symm hM h.flip.1 _
  · rw [ite_eq_right h3]; exact zT_symm hM h.flip.1 _
end Path
end FLISO3

/-! ## Part K: the continued germ on the loop, and the two halves of Lemma VI.41 -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)

section Germ
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- one chart at each point is enough -/
theorem contZ_one (hM : IsIrreducible M) {m : unitInterval → CS χ} (hm : Continuous m) {z : unitInterval → CS χ → B → ℂ}
    (h : ∀ r, ∃ α : Idx χ, (m r).1 ∈ Ut χ α ∧ ∃ L : Matrix B B ℝ, IsUnit L ∧ ∀ᶠ r' in 𝓝 r, z r' =ᶠ[𝓝 (m r')] mv (cM L) (zS χ α)) : ContZ χ m z := fun r β hβ => by
  obtain ⟨α, hα, L, hL, h1⟩ := h r
  obtain ⟨K, hK, h2⟩ := zS_trans hM hα hβ
  refine ⟨L * K, hL.mul hK, ?_⟩
  filter_upwards [h1, (hm.tendsto r).eventually h2.eventuallyEq_nhds] with r' a1 a2
  filter_upwards [a1, a2] with s b1 b2
  rw [b1, cM_mul, ← mv_mv]; exact congrArg (cM L).mulVec b2

/-- the matrix of a germ is determined -/
theorem mat_det (hM : IsIrreducible M) {α : Idx χ} {s : CS χ} {L K : Matrix B B ℂ} (h : mv L (zS χ α) =ᶠ[𝓝 s] mv K (zS χ α)) : L = K := by
  have h1 : ∀ᶠ v in 𝓝 (zS χ α s), L.mulVec v = K.mulVec v := by
    have := (zS_open hM α).isOpenMap.image_mem_nhds h
    filter_upwards [this] with v ⟨s', h2, h3⟩
    rw [← h3]; exact h2
  have h2 : ∀ v, L.mulVec v = K.mulVec v := fun v => by
    have h3 : Tendsto (fun t : ℂ => zS χ α s + t • v) (𝓝[≠] 0) (𝓝 (zS χ α s)) := by
      have : Continuous fun t : ℂ => zS χ α s + t • v := by fun_prop
      have := this.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h4, h5⟩ := ((h3.eventually h1).and self_mem_nhdsWithin).exists
    rw [Matrix.mulVec_add, Matrix.mulVec_add, h1.self_of_nhds, Matrix.mulVec_smul, Matrix.mulVec_smul] at h4
    exact smul_right_injective _ (show t ≠ 0 from h5) (add_left_cancel h4)
  exact Matrix.ext_of_mulVec_single fun i => h2 _

/-- **the continued germ is determined by its start** -/
theorem contZ_uniq (hM : IsIrreducible M) {m : unitInterval → CS χ} (hm : Continuous m) {z z' : unitInterval → CS χ → B → ℂ} (h : ContZ χ m z) (h' : ContZ χ m z') (h0 : z 0 =ᶠ[𝓝 (m 0)] z' 0) (r : unitInterval) : z r =ᶠ[𝓝 (m r)] z' r := by
  refine conn (T := {r | z r =ᶠ[𝓝 (m r)] z' r}) (fun r => ?_) h0 r
  obtain ⟨α, hα⟩ := (CS_iff cs χ hM (m r).1).1 (m r).2
  obtain ⟨L, hL, h1⟩ := h r α hα
  obtain ⟨K, hK, h2⟩ := h' r α hα
  have key : ∀ᶠ r' in 𝓝 r, (z r' =ᶠ[𝓝 (m r')] z' r' ↔ cM L = cM K) := by
    filter_upwards [h1, h2] with r' a1 a2
    exact ⟨fun h3 => mat_det hM (a1.symm.trans (h3.trans a2)), fun h3 => a1.trans (by rw [h3]; exact a2.symm)⟩
  exact key.mono fun r' h3 => h3.trans key.self_of_nhds.symm

variable {c c' : B → B →₀ ℝ} {x : B} {w : B → ℂ} {r s0 : ℝ}

theorem unit_Gm (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) : IsUnit (Gm cs χ c c') := IsUnit.of_mul_eq_one _ (CLCROSS.Gm_r hM hf.1 hf.2.1)

theorem ra_mem (τ : ℝ) (h : τ ≤ s0 + 2 * Real.pi + 1) : 0 ≤ ra s0 τ ∧ ra s0 τ ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

/-- the real parts on the arcs 3 and 4 -/
theorem a3_re (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (h1 : τ ≤ s0 + 2 * Real.pi + 1) {e : B} (he : e ≠ x) : 0 < (a3 x w (bb cs χ c c' x) s0 r τ e).re := by
  unfold a3; rw [ite_eq_right he]
  refine h.pert he ?_ _
  obtain ⟨h2, h3⟩ := ra_mem (s0 := s0) τ h1
  rw [abs_mul, bb_eq hM h.flip he]
  exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem U1 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (h1 : s0 ≤ τ) (h2 : τ < Real.pi / 2) : PT hM h τ ∈ Ut χ (⟨c, h.flip.1⟩, Finset.univ) := by
  refine mem_all hM h.flip.1 fun i => ?_
  rw [PT1 hM h h2.le]; unfold a1
  split_ifs with hi
  · rw [E1_re]; exact mul_pos h.rpos (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.ang.1], h2⟩)
  · exact h.w0 hi
theorem U2 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) : PT hM h (Real.pi / 2) ∈ Ut χ (⟨c, h.flip.1⟩, Finset.univ.erase x) := by
  have h1 := PT1 hM h le_rfl
  have h2 : a1 x w r (Real.pi / 2) x = E1 r (Real.pi / 2) := ite_eq_left rfl
  refine mem_E hM h.flip.1 (by rw [h1, h2, E1_re, Real.cos_pi_div_two, mul_zero]) (by rw [h1, h2, E1_im, Real.sin_pi_div_two, mul_one]; exact h.rpos) fun e he => ?_
  rw [h1]; unfold a1; rw [ite_eq_right he]; exact h.w0 he
theorem U3 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (h1 : Real.pi / 2 < τ) (h2 : τ < 3 * Real.pi / 2) : PT hM h τ ∈ Ut χ (⟨c', h.flip.2.1⟩, Finset.univ) := by
  refine mem_all hM h.flip.2.1 fun i => ?_
  rw [PT2 hM h h1.le h2.le]; unfold a2
  split_ifs with hi
  · rw [Complex.neg_re, E1_re]
    have := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
    nlinarith [h.rpos]
  · exact h.pert hi (mp_le hM h.flip hi) _
theorem cs32 : Real.cos (3 * Real.pi / 2) = 0 ∧ Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, Real.sin_add_pi, Real.sin_pi_div_two]
  exact ⟨rfl, rfl⟩
theorem U4 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) : PT hM h (3 * Real.pi / 2) ∈ Ut χ (⟨c', h.flip.2.1⟩, Finset.univ.erase x) := by
  have h1 := PT2 hM h (by linarith [Real.pi_pos]) le_rfl
  have h2 : a2 x w (mp cs χ c c' x) r (3 * Real.pi / 2) x = -E1 r (3 * Real.pi / 2) := ite_eq_left rfl
  refine mem_E hM h.flip.2.1 (by rw [h1, h2, Complex.neg_re, E1_re, cs32.1, mul_zero, neg_zero]) (by rw [h1, h2, Complex.neg_im, E1_im, cs32.2]; linarith [h.rpos]) fun e he => ?_
  rw [h1]; unfold a2; rw [ite_eq_right he]; exact h.pert he (mp_le hM h.flip he) _
theorem U5 (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (h1 : 3 * Real.pi / 2 < τ) (h2 : τ ≤ s0 + 2 * Real.pi + 1) : PT hM h τ ∈ Ut χ (⟨c, h.flip.1⟩, Finset.univ) := by
  refine mem_all hM h.flip.1 fun i => ?_
  rw [PT3 hM h h1.le]
  by_cases hi : i = x
  · unfold a3; rw [ite_eq_left hi, E1_re]
    refine mul_pos h.rpos ?_
    rw [← Real.cos_sub_two_pi]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 3 * Real.pi / 2 < ka s0 τ := lt_min h1 (by linarith [h.ang.1])
      linarith
    · have : ka s0 τ ≤ s0 + 2 * Real.pi := min_le_right _ _
      linarith [h.ang.2]
  · exact a3_re hM h h2 hi

theorem PT_CS (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) {τ : ℝ} (h1 : s0 ≤ τ) (h2 : τ ≤ s0 + 2 * Real.pi + 1) : PT hM h τ ∈ CS χ := by
  rw [CS_iff cs χ hM]
  rcases lt_trichotomy τ (Real.pi / 2) with a | a | a
  · exact ⟨_, U1 hM h h1 a⟩
  · exact ⟨_, a ▸ U2 hM h⟩
  · rcases lt_trichotomy τ (3 * Real.pi / 2) with b | b | b
    · exact ⟨_, U3 hM h a b⟩
    · exact ⟨_, b ▸ U4 hM h⟩
    · exact ⟨_, U5 hM h b h2⟩

/-- the parameter -/
noncomputable def ta (s0 : ℝ) (r' : unitInterval) : ℝ := s0 + (r' : ℝ) * (2 * Real.pi + 1)
theorem ta_cont (s0 : ℝ) : Continuous (ta s0) := by unfold ta; fun_prop
theorem ta_lo (s0 : ℝ) (r' : unitInterval) : s0 ≤ ta s0 r' := by unfold ta; have := mul_nonneg r'.2.1 (show (0:ℝ) ≤ 2 * Real.pi + 1 by linarith [Real.pi_pos]); linarith
theorem ta_hi (s0 : ℝ) (r' : unitInterval) : ta s0 r' ≤ s0 + 2 * Real.pi + 1 := by unfold ta; have := mul_le_of_le_one_left (show (0:ℝ) ≤ 2 * Real.pi + 1 by linarith [Real.pi_pos]) r'.2.2; linarith

/-- the loop -/
noncomputable def lp (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) (r' : unitInterval) : CS χ := ⟨PT hM h (ta s0 r'), PT_CS hM h (ta_lo s0 r') (ta_hi s0 r')⟩
theorem lp_cont (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) : Continuous (lp hM h) := ((PT_cont hM h).comp (ta_cont s0)).subtype_mk _

/-- the continued germ on the arcs -/
noncomputable def gz (h : Dat cs χ c c' x w r s0) (τ : ℝ) (s : CS χ) : B → ℂ :=
  if τ ≤ Real.pi / 2 then zT χ c s.1 else if τ ≤ 3 * Real.pi / 2 then (cM (Gm cs χ c' c)).mulVec (zT χ c' s.1) else (cM (Gm cs χ c' c)).mulVec ((cM (Gm cs χ c c')).mulVec (zT χ c s.1))

theorem gz_cont (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) : ContZ χ (lp hM h) fun r' => gz h (ta s0 r') := by
  have hf := h.flip
  have hf' := CLJUMP.flip_symm cs χ hf
  have pi0 := Real.pi_pos
  have hP : Continuous fun r' => (lp hM h r').1 := continuous_subtype_val.comp (lp_cont hM h)
  refine contZ_one hM (lp_cont hM h) fun r₁ => ?_
  have hta := (ta_cont s0).tendsto r₁
  have e1 : ∀ (d : B → B →₀ ℝ) (hd : Lists χ d) (β : Finset B) (s : CS χ), mv (cM 1) (zS χ (⟨d, hd⟩, β)) s = zT χ d s.1 := fun d hd β s => by rw [cM_one, mv_one]; rfl
  rcases lt_trichotomy (ta s0 r₁) (Real.pi / 2) with a | a | a
  · refine ⟨_, U1 hM h (ta_lo s0 r₁) a, 1, isUnit_one, ?_⟩
    filter_upwards [hta.eventually (gt_mem_nhds a)] with r' h1
    refine Eventually.of_forall fun s => ?_
    rw [e1]; show gz h _ s = _; unfold gz; rw [ite_eq_left h1.le]
  · refine ⟨(⟨c, hf.1⟩, Finset.univ.erase x), by show PT hM h (ta s0 r₁) ∈ _; rw [a]; exact U2 hM h, 1, isUnit_one, ?_⟩
    have h2 : 0 < (zT χ c (lp hM h r₁).1 x).im := by
      show 0 < (zT χ c (PT hM h (ta s0 r₁)) x).im
      rw [a, PT1 hM h le_rfl, show a1 x w r (Real.pi / 2) x = E1 r (Real.pi / 2) from ite_eq_left rfl, E1_im, Real.sin_pi_div_two, mul_one]; exact h.rpos
    have h3 : Continuous fun s : TT χ × TT χ => (zT χ c s x).im := Complex.continuous_im.comp ((continuous_apply x).comp (zT_cont hM hf.1))
    filter_upwards [hta.eventually (gt_mem_nhds (show ta s0 r₁ < 3 * Real.pi / 2 by linarith)), ((h3.comp hP).tendsto r₁).eventually (lt_mem_nhds h2)] with r' h4 h5
    by_cases h6 : ta s0 r' ≤ Real.pi / 2
    · refine Eventually.of_forall fun s => ?_
      rw [e1]; show gz h _ s = _; unfold gz; rw [ite_eq_left h6]
    · have h7 : (lp hM h r').1 ∈ Ut χ (⟨c', hf.2.1⟩, Finset.univ) := U3 hM h (not_le.1 h6) h4
      filter_upwards [Ut_near _ h7, ((h3.comp continuous_subtype_val).tendsto (lp hM h r')).eventually (lt_mem_nhds h5)] with s h8 h9
      rw [e1]; show gz h _ s = _; unfold gz; rw [ite_eq_right h6, ite_eq_left h4.le]
      have h10 : s.1.2.1 ∈ TTD χ c' := cone_of_nonneg cs χ hM hf.2.1 fun i => ((ONECLUSTER.mem_Tube cs χ).1 ((Set.ext_iff.1 (ONECLUSTER.tube_Ut cs χ hM hf.2.1) s.1).2 h8) i).le
      rw [K1 hM hf h10 (le_of_lt h9), flip2 hM hf']
  · rcases lt_trichotomy (ta s0 r₁) (3 * Real.pi / 2) with b | b | b
    · refine ⟨_, U3 hM h a b, _, unit_Gm hM hf', ?_⟩
      filter_upwards [hta.eventually (lt_mem_nhds a), hta.eventually (gt_mem_nhds b)] with r' h1 h2
      refine Eventually.of_forall fun s => ?_
      show gz h _ s = _; unfold gz; rw [ite_eq_right (not_le.2 h1), ite_eq_left h2.le]; rfl
    · refine ⟨(⟨c', hf.2.1⟩, Finset.univ.erase x), by show PT hM h (ta s0 r₁) ∈ _; rw [b]; exact U4 hM h, _, unit_Gm hM hf', ?_⟩
      have h2 : (zT χ c (lp hM h r₁).1 x).im < 0 := by
        show (zT χ c (PT hM h (ta s0 r₁)) x).im < 0
        rw [b, PT3 hM h le_rfl, show a3 x w (bb cs χ c c' x) s0 r (3 * Real.pi / 2) x = E1 r (ka s0 (3 * Real.pi / 2)) from ite_eq_left rfl, ka_eq (by linarith [h.ang.1]), E1_im, cs32.2]; linarith [h.rpos]
      have h3 : Continuous fun s : TT χ × TT χ => (zT χ c s x).im := Complex.continuous_im.comp ((continuous_apply x).comp (zT_cont hM hf.1))
      filter_upwards [hta.eventually (lt_mem_nhds a), ((h3.comp hP).tendsto r₁).eventually (gt_mem_nhds h2)] with r' h4 h5
      by_cases h6 : ta s0 r' ≤ 3 * Real.pi / 2
      · refine Eventually.of_forall fun s => ?_
        show gz h _ s = _; unfold gz; rw [ite_eq_right (not_le.2 h4), ite_eq_left h6]; rfl
      · have h7 : (lp hM h r').1 ∈ Ut χ (⟨c, hf.1⟩, Finset.univ) := U5 hM h (not_le.1 h6) (ta_hi s0 r')
        filter_upwards [Ut_near _ h7, ((h3.comp continuous_subtype_val).tendsto (lp hM h r')).eventually (gt_mem_nhds h5)] with s h8 h9
        show gz h _ s = (cM (Gm cs χ c' c)).mulVec (zT χ c' s.1); unfold gz; rw [ite_eq_right (not_le.2 h4), ite_eq_right h6]
        have h10 : s.1.2.1 ∈ TTD χ c := cone_of_nonneg cs χ hM hf.1 fun i => ((ONECLUSTER.mem_Tube cs χ).1 ((Set.ext_iff.1 (ONECLUSTER.tube_Ut cs χ hM hf.1) s.1).2 h8) i).le
        rw [K2 hM hf h10 (le_of_lt h9)]
    · refine ⟨_, U5 hM h b (ta_hi s0 r₁), _, (unit_Gm hM hf').mul (unit_Gm hM hf), ?_⟩
      filter_upwards [hta.eventually (lt_mem_nhds a), hta.eventually (lt_mem_nhds b)] with r' h1 h2
      refine Eventually.of_forall fun s => ?_
      show gz h _ s = _; unfold gz; rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), cM_mul, ← mv_mv]; rfl

/-- the germ on the arcs 3 and 4 -/
theorem g3 (hM : IsIrreducible M) (hf : IsFlipAt χ c c' x) (v : B → ℂ) (i : B) :
    (cM (Gm cs χ c' c)).mulVec ((cM (Gm cs χ c c')).mulVec v) i = if i = x then v x else v i - (exB χ c x i : ℂ) * v x := by
  rw [flipv hM (CLJUMP.flip_symm cs χ hf), flipv hM hf, flipv hM hf, ite_eq_left rfl]
  split_ifs with hi
  · ring
  · rw [← bb_eq hM hf hi]; unfold bb; push_cast; ring

/-- the values of the germ on the path -/
theorem gz_val (hM : IsIrreducible M) (h : Dat cs χ c c' x w r s0) (r' : unitInterval) (i : B) :
    gz h (ta s0 r') (lp hM h r') i = if i = x then E1 r (ka s0 (ta s0 r')) else w i - ((ra s0 (ta s0 r') * exB χ c x i : ℝ) : ℂ) * E1 r (ka s0 (ta s0 r')) := by
  have pi0 := Real.pi_pos
  have hf := h.flip
  unfold gz
  split_ifs with h1 h2 h3 h4 h5
  · have e1 : ta s0 r' ≤ s0 + 2 * Real.pi := by linarith [h.ang.1]
    show zT χ c (PT hM h _) i = _
    rw [PT1 hM h h1, ka_eq e1]; exact ite_eq_left h2
  · have e1 : ta s0 r' ≤ s0 + 2 * Real.pi := by linarith [h.ang.1]
    show zT χ c (PT hM h _) i = _
    rw [PT1 hM h h1, ra_eq e1]; unfold a1; rw [ite_eq_right h2]; simp
  · have e1 : ta s0 r' ≤ s0 + 2 * Real.pi := by linarith [h.ang.1]
    show (cM (Gm cs χ c' c)).mulVec (zT χ c' (PT hM h _)) i = _
    rw [PT2 hM h (not_le.1 h1).le h3, flipv hM (CLJUMP.flip_symm cs χ hf), ite_eq_left h4, ka_eq e1]
    unfold a2; rw [ite_eq_left rfl, neg_neg]
  · have e1 : ta s0 r' ≤ s0 + 2 * Real.pi := by linarith [h.ang.1]
    show (cM (Gm cs χ c' c)).mulVec (zT χ c' (PT hM h _)) i = _
    rw [PT2 hM h (not_le.1 h1).le h3, flipv hM (CLJUMP.flip_symm cs χ hf), ite_eq_right h4, ra_eq e1]
    unfold a2 mp; rw [ite_eq_left rfl, ite_eq_right h4]; push_cast; ring
  · show (cM (Gm cs χ c' c)).mulVec ((cM (Gm cs χ c c')).mulVec (zT χ c (PT hM h _))) i = _
    rw [g3 hM hf, PT3 hM h (not_le.1 h3).le, ite_eq_left h5]; exact ite_eq_left rfl
  · show (cM (Gm cs χ c' c)).mulVec ((cM (Gm cs χ c c')).mulVec (zT χ c (PT hM h _))) i = _
    rw [g3 hM hf, PT3 hM h (not_le.1 h3).le, ite_eq_right h5]
    unfold a3; rw [ite_eq_left rfl, ite_eq_right h5, bb_eq hM hf h5]; push_cast; ring

end Germ
end FLISO3

/-! ## Part L: Lemma VI.41 -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)

section Final
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {P : Set (CS χ)} {G : CS χ → Orb cs}

/-- two frames at one point differ by an invertible matrix -/
theorem frame_ratio {f g : (B → ℂ) → B → ℂ} {e : Reg cs} (hf : IsFrame cs χ f e) (hg : IsFrame cs χ g e) : ∃ L : Matrix B B ℂ, IsUnit L ∧ g =ᶠ[𝓝 (rv cs e)] mv L f := by
  have one : ∀ {f g : (B → ℂ) → B → ℂ}, IsFrame cs χ f e → IsFrame cs χ g e → ∃ L : Matrix B B ℂ, g =ᶠ[𝓝 (rv cs e)] mv L f := fun {f g} hf hg => by
    choose L hL using fun i => sol_span cs χ (CLMAXI.reg_ne e) (hg.1 i) hf.1 hf.2
    exact ⟨L, (eventually_all.2 hL).mono fun z hz => funext fun i => hz i⟩
  obtain ⟨L, hL⟩ := one hf hg
  obtain ⟨K, hK⟩ := one hg hf
  refine ⟨L, IsUnit.of_mul_eq_one K ?_, hL⟩
  have h1 : g =ᶠ[𝓝 (rv cs e)] mv (L * K) g := by
    filter_upwards [hL, hK] with z h1 h2
    rw [h1, ← mv_mv]; show L.mulVec (f z) = L.mulVec (mv K g z); rw [h2]
  ext i j
  have h2 := frame_uniq hg (c := fun j => (L * K) i j) (d := fun j => (1 : Matrix B B ℂ) i j) (h1.mono fun z hz => by
    have h3 : g z i = ∑ j, (L * K) i j * g z j := congrFun hz i
    rw [← h3]
    simp [Matrix.one_apply])
  exact congrFun h2 j

/-- **the second half of Lemma VI.41**, for each path on which the continued germ comes back as another germ -/
theorem no_box (hM : IsIrreducible M) {m : unitInterval → CS χ} (hmc : Continuous m) (hG : FlatZ cs χ R P G) (hm : ∀ t, m t ∈ P) {z : unitInterval → CS χ → B → ℂ} (hz : ContZ χ m z)
    {α : Idx χ} (hα : (m 0).1 ∈ Ut χ α) (h0 : z 0 =ᶠ[𝓝 (m 0)] zS χ α) (h1 : m 1 = m 0) {K : Matrix B B ℂ} (hK : z 1 =ᶠ[𝓝 (m 1)] mv K (zS χ α))
    {U : Set (Orb cs)} {q : Orb cs → B → ℂ} (hq : ∀ u ∈ U, ∃ e g, oc cs e = u ∧ IsFrame cs χ g e ∧ ∀ᶠ e' in 𝓝 e, q (oc cs e') = g (vc cs e'.1)) (hU : ∀ t, G (m t) ∈ U) : K = 1 := by
  -- near each point of the path `q ∘ G` is an invertible matrix times each chart
  have key : ∀ t, ∀ β : Idx χ, (m t).1 ∈ Ut χ β → ∃ L : Matrix B B ℂ, IsUnit L ∧ (fun s => q (G s)) =ᶠ[𝓝 (m t)] mv L (zS χ β) := fun t β hβ => by
    obtain ⟨e, f, h2, -⟩ := hG.2.2 (m t) (hm t) β hβ
    obtain ⟨e', g, h3, h4, h5⟩ := hq _ (hU t)
    have h6 : Fr cs χ (fun s => q (G s)) G (m t) e' g := ⟨h3.symm, h4, by
      have : ∀ᶠ p : CS χ × Reg cs in 𝓝 (m t, e'), q (oc cs p.2) = g (vc cs p.2.1) := (continuous_snd.tendsto (m t, e')).eventually h5
      exact this.mono fun p hp h => by show q (G p.1) = _; rw [h]; exact hp⟩
    obtain ⟨a, -, h7⟩ := h6.move (h3.trans h2.1)
    obtain ⟨L, hL, h8⟩ := frame_ratio h2.2.1 h7.2.1
    exact ⟨L, hL, h7.coord (h2.mv hL) (hG.cont (hm t)) h8⟩
  obtain ⟨Λ, hΛ, h2⟩ := key 0 α hα
  have all := conn (T := {t | (fun s => q (G s)) =ᶠ[𝓝 (m t)] mv Λ (z t)}) (fun t => by
    obtain ⟨β, hβ⟩ := (CS_iff cs χ hM (m t).1).1 (m t).2
    obtain ⟨L, hL, h3⟩ := hz t β hβ
    obtain ⟨N, hN, h4⟩ := key t β hβ
    have h5 : ∀ᶠ t' in 𝓝 t, ((fun s => q (G s)) =ᶠ[𝓝 (m t')] mv Λ (z t') ↔ N = Λ * cM L) := by
      filter_upwards [h3, (hmc.tendsto t).eventually h4.eventuallyEq_nhds] with t' a1 a2
      have a3 : mv Λ (z t') =ᶠ[𝓝 (m t')] mv (Λ * cM L) (zS χ β) := a1.mono fun s hs => by
        rw [← mv_mv]; exact congrArg Λ.mulVec hs
      exact ⟨fun h => mat_det hM (a2.symm.trans (h.trans a3)), fun h => a2.trans (by rw [h]; exact a3.symm)⟩
    exact h5.mono fun t' h => h.trans h5.self_of_nhds.symm) (h2.trans (h0.mono fun s hs => congrArg Λ.mulVec hs.symm)) 1
  have h3 : mv Λ (zS χ α) =ᶠ[𝓝 (m 0)] mv (Λ * K) (zS χ α) := by
    have a1 : (fun s => q (G s)) =ᶠ[𝓝 (m 0)] mv Λ (z 1) := by rw [← h1]; exact all
    rw [h1] at hK
    exact h2.symm.trans (a1.trans (hK.mono fun s hs => by rw [← mv_mv]; exact congrArg Λ.mulVec hs))
  have h4 := mat_det hM h3
  exact (hΛ.mul_left_cancel (by rw [mul_one]; exact h4)).symm

/-- **Lemma VI.41** -/
theorem loop (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {x : B} (hf : IsFlipAt χ c c' x) {s₀ : CS χ} (h0 : s₀.1 ∈ Ut χ (⟨c, hf.1⟩, Finset.univ)) {r ς : ℝ} (hr : 0 < r) (hς : ς ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hx : zS χ (⟨c, hf.1⟩, Finset.univ) s₀ x = r * Complex.exp (ς * Complex.I)) (he : ∀ e, e ≠ x → r * (1 + |exB χ c x e|) < (zS χ (⟨c, hf.1⟩, Finset.univ) s₀ e).re) :
    ∃ ℓ : unitInterval → CS χ, Continuous ℓ ∧ ℓ 0 = s₀ ∧ ℓ 1 = s₀ ∧
      (∀ t, (ℓ t).1 ∈ Ut χ (⟨c, hf.1⟩, Finset.univ) ∨ (ℓ t).1 ∈ Ut χ (⟨c', hf.2.1⟩, Finset.univ) ∨ ∀ b : Lbl cs, (ℓ t).1.2.1 b ≠ 0 ↔ ∃ e, e ≠ x ∧ c e = b.1) ∧
      (∃ z, ContZ χ ℓ z ∧ z 0 =ᶠ[𝓝 s₀] zS χ (⟨c, hf.1⟩, Finset.univ)) ∧
      (∀ z, ContZ χ ℓ z → z 0 =ᶠ[𝓝 s₀] zS χ (⟨c, hf.1⟩, Finset.univ) →
        (∃ r₁ ∈ Set.Ioo (0 : ℝ) 1,
          (∀ t : unitInterval, (t : ℝ) ≤ r₁ → z t (ℓ t) x = r * Complex.exp (((ς + 2 * Real.pi * (t / r₁) : ℝ) : ℂ) * Complex.I) ∧ ∀ e, e ≠ x → z t (ℓ t) e = zS χ (⟨c, hf.1⟩, Finset.univ) s₀ e) ∧
          ∀ t : unitInterval, r₁ ≤ t → z t (ℓ t) x = r * Complex.exp (ς * Complex.I) ∧ ∀ e, e ≠ x → ‖z t (ℓ t) e - zS χ (⟨c, hf.1⟩, Finset.univ) s₀ e‖ ≤ |exB χ c x e| * r) ∧
        ∀ᶠ s in 𝓝 s₀, z 1 s x = zS χ (⟨c, hf.1⟩, Finset.univ) s x ∧ ∀ e, e ≠ x → z 1 s e = zS χ (⟨c, hf.1⟩, Finset.univ) s e - (exB χ c x e : ℂ) * zS χ (⟨c, hf.1⟩, Finset.univ) s x) ∧
      (2 ≤ Fintype.card B → ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (P : Set (CS χ)) (G : CS χ → Orb cs), FlatZ cs χ R P G → (∀ t, ℓ t ∈ P) →
        ¬ ∃ (U : Set (Orb cs)) (q : Orb cs → B → ℂ), IsOpen U ∧ Set.InjOn q U ∧ (∀ u ∈ U, ∃ e g, oc cs e = u ∧ IsFrame cs χ g e ∧ ∀ᶠ e' in 𝓝 e, q (oc cs e') = g (vc cs e'.1)) ∧ ∀ t, G (ℓ t) ∈ U) := by
  have pi0 := Real.pi_pos
  set w := zS χ (⟨c, hf.1⟩, Finset.univ) s₀ with hw
  have h : Dat cs χ c c' x w r ς := ⟨hf, hr, hς, hx, he⟩
  have hT : (0 : ℝ) < 2 * Real.pi + 1 := by linarith
  have t0 : ta ς 0 = ς := by unfold ta; simp
  have t1 : ta ς 1 = ς + 2 * Real.pi + 1 := by unfold ta; simp; ring
  have back : ∀ {z : TT χ × TT χ}, zT χ c z = w → z = s₀.1 := fun {z} hz => (ZH hM hf.1).injective (by rw [ZH_apply, ZH_apply, hz]; rfl)
  have l0 : lp hM h 0 = s₀ := Subtype.ext (back (by
    show zT χ c (PT hM h (ta ς 0)) = w
    rw [t0, PT1 hM h hς.2.le]; funext i; unfold a1; split_ifs with hi
    · rw [hi, h.wx]
    · rfl))
  have l1 : lp hM h 1 = s₀ := Subtype.ext (back (by
    show zT χ c (PT hM h (ta ς 1)) = w
    rw [t1, PT3 hM h (by linarith [hς.1])]
    have k1 : ka ς (ς + 2 * Real.pi + 1) = ς + 2 * Real.pi := min_eq_right (by linarith)
    have k2 : ra ς (ς + 2 * Real.pi + 1) = 1 := by unfold ra; rw [show ς + 2 * Real.pi + 1 - (ς + 2 * Real.pi) = 1 by ring]; exact max_eq_right zero_le_one
    funext i; unfold a3; rw [k1, k2, E1_per]; split_ifs with hi
    · rw [hi, h.wx]
    · simp))
  have hgz := gz_cont hM h
  have g0 : gz h (ta ς 0) =ᶠ[𝓝 s₀] zS χ (⟨c, hf.1⟩, Finset.univ) := Eventually.of_forall fun s => by
    rw [t0]; unfold gz; rw [ite_eq_left hς.2.le]; rfl
  have g1 : ∀ s : CS χ, gz h (ta ς 1) s = (cM (Gm cs χ c' c)).mulVec ((cM (Gm cs χ c c')).mulVec (zT χ c s.1)) := fun s => by
    rw [t1]; unfold gz; rw [ite_eq_right (by linarith [hς.1]), ite_eq_right (by linarith [hς.1])]
  have uniq : ∀ z, ContZ χ (lp hM h) z → z 0 =ᶠ[𝓝 s₀] zS χ (⟨c, hf.1⟩, Finset.univ) → ∀ t, z t =ᶠ[𝓝 (lp hM h t)] gz h (ta ς t) := fun z hz hz0 t =>
    contZ_uniq hM (lp_cont hM h) hz hgz (by rw [l0]; exact hz0.trans g0.symm) t
  refine ⟨lp hM h, lp_cont hM h, l0, l1, fun t => ?_, ⟨_, hgz, g0⟩, fun z hz hz0 => ?_, fun h2 R P G hG hP => ?_⟩
  · show PT hM h (ta ς t) ∈ _ ∨ PT hM h (ta ς t) ∈ _ ∨ ∀ b : Lbl cs, (PT hM h (ta ς t)).2.1 b ≠ 0 ↔ _
    rcases lt_trichotomy (ta ς t) (Real.pi / 2) with a | a | a
    · exact Or.inl (U1 hM h (ta_lo ς t) a)
    · refine Or.inr (Or.inr fun b => ?_)
      rw [a]
      have h3 := PT1 hM h le_rfl
      refine supp_E hM hf.1 (x := x) (by rw [h3, show a1 x w r (Real.pi / 2) x = E1 r (Real.pi / 2) from ite_eq_left rfl, E1_re, Real.cos_pi_div_two, mul_zero]) (fun e he' => ?_) b
      rw [h3]; unfold a1; rw [ite_eq_right he']; exact h.w0 he'
    · rcases lt_trichotomy (ta ς t) (3 * Real.pi / 2) with b | b | b
      · exact Or.inr (Or.inl (U3 hM h a b))
      · refine Or.inr (Or.inr fun b' => ?_)
        rw [b]
        have h3 := PT3 hM h le_rfl
        refine supp_E hM hf.1 (x := x) (by rw [h3, show a3 x w (bb cs χ c c' x) ς r (3 * Real.pi / 2) x = E1 r (ka ς (3 * Real.pi / 2)) from ite_eq_left rfl, ka_eq (by linarith [hς.1]), E1_re, cs32.1, mul_zero]) (fun e he' => ?_) b'
        rw [h3]; exact a3_re hM h (by linarith [hς.1]) he'
      · exact Or.inl (U5 hM h b (ta_hi ς t))
  · have hu := uniq z hz hz0
    refine ⟨⟨2 * Real.pi / (2 * Real.pi + 1), ⟨by positivity, by rw [div_lt_one hT]; linarith⟩, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
    · have k1 : ta ς t ≤ ς + 2 * Real.pi := by
        have := (le_div_iff₀ hT).1 ht
        unfold ta; linarith
      rw [(hu t).self_of_nhds]
      constructor
      · rw [gz_val hM h, ite_eq_left rfl, ka_eq k1]
        unfold E1; congr 4
        unfold ta; field_simp
      · intro e he'
        rw [gz_val hM h, ite_eq_right he', ra_eq k1]; simp
    · have k1 : ς + 2 * Real.pi ≤ ta ς t := by
        have := (div_le_iff₀ hT).1 ht
        unfold ta; linarith
      have k2 : ka ς (ta ς t) = ς + 2 * Real.pi := min_eq_right k1
      rw [(hu t).self_of_nhds]
      constructor
      · rw [gz_val hM h, ite_eq_left rfl, k2, E1_per]; rfl
      · intro e he'
        obtain ⟨k3, k4⟩ := ra_mem (s0 := ς) (ta ς t) (ta_hi ς t)
        rw [gz_val hM h, ite_eq_right he', sub_sub_cancel_left, norm_neg, norm_mul, E1_norm hr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg k3]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) k4) hr.le
    · have k := hu 1
      rw [l1] at k
      filter_upwards [k] with s hs
      rw [hs, g1]
      exact ⟨by rw [g3 hM hf, ite_eq_left rfl]; rfl, fun e he' => by rw [g3 hM hf, ite_eq_right he']; rfl⟩
  · rintro ⟨U, q, -, -, hq, hU⟩
    have k := no_box hM (lp_cont hM h) hG hP hgz (α := (⟨c, hf.1⟩, Finset.univ)) (by rw [l0]; exact h0) (by rw [l0]; exact g0) (l1.trans l0.symm) (K := cM (Gm cs χ c' c) * cM (Gm cs χ c c'))
      (Eventually.of_forall fun s => by rw [g1, ← mv_mv]; rfl) hq hU
    obtain ⟨e, hex, he'⟩ := CLMAXI.row_v cs χ hM h2 hf.1 x
    have k2 := g3 hM hf (Pi.single x 1) e
    rw [Matrix.mulVec_mulVec, k, Matrix.one_mulVec, ite_eq_right hex, Pi.single_eq_of_ne hex, Pi.single_eq_same, mul_one, zero_sub, zero_eq_neg] at k2
    exact he' (Complex.ofReal_eq_zero.1 k2)
end Final
end FLISO3

/-! ## Part M: the covering of a subgroup of the fundamental group -/
namespace FLISO3

/-- each point has arbitrarily small path connected open neighbourhoods in which two paths with the same ends are homotopic -/
def Nice (X : Type) [TopologicalSpace X] : Prop :=
  ∀ y : X, ∀ N ∈ 𝓝 y, ∃ U ⊆ N, IsOpen U ∧ y ∈ U ∧ IsPathConnected U ∧ ∀ (a b : X) (p q : Path a b), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → p.Homotopic q

namespace CovH
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (hX : Nice X) {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))

local notation "Q" => Path.Homotopic.Quotient
local infixr:70 " ⬝ " => Path.Homotopic.Quotient.trans
local notation "κ" => Path.Homotopic.Quotient.mk

theorem c1 {a b c : X} (p : Q a b) (q : Q b c) : p.symm ⬝ p ⬝ q = q := by rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
theorem c2 {a b c : X} (p : Q b a) (q : Q b c) : p ⬝ p.symm ⬝ q = q := by rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
theorem c3 {a b c : X} (p : Q a b) (q : Q b c) : (p ⬝ q).symm = q.symm ⬝ p.symm := by
  have h : (p ⬝ q) ⬝ q.symm ⬝ p.symm = Path.Homotopic.Quotient.refl a := by
    rw [Path.Homotopic.Quotient.trans_assoc, c2, Path.Homotopic.Quotient.trans_symm]
  have h2 := congrArg (fun z => (p ⬝ q).symm ⬝ z) h
  simp only [c1, Path.Homotopic.Quotient.trans_refl] at h2
  exact h2.symm

noncomputable def U (i : X) : Set X := (hX i Set.univ univ_mem).choose
theorem U_open (i : X) : IsOpen (U hX i) := (hX i Set.univ univ_mem).choose_spec.2.1
theorem U_mem (i : X) : i ∈ U hX i := (hX i Set.univ univ_mem).choose_spec.2.2.1
theorem U_pc (i : X) : IsPathConnected (U hX i) := (hX i Set.univ univ_mem).choose_spec.2.2.2.1
theorem U_hom (i : X) {a b : X} {p q : Path a b} (hp : ∀ t, p t ∈ U hX i) (hq : ∀ t, q t ∈ U hX i) : (κ (p)) = (κ (q)) :=
  Path.Homotopic.Quotient.eq.2 ((hX i Set.univ univ_mem).choose_spec.2.2.2.2 a b p q hp hq)

open Classical in
/-- the class of a path from `y` to `i` in `U i` -/
noncomputable def cn (i y : X) : Q y i := if h : ∃ p : Path y i, ∀ t, p t ∈ U hX i then (κ (h.choose)) else (κ (PathConnectedSpace.somePath y i))
theorem cn_eq {i y : X} (p : Path y i) (hp : ∀ t, p t ∈ U hX i) : cn hX i y = (κ (p)) := by
  have h : ∃ p : Path y i, ∀ t, p t ∈ U hX i := ⟨p, hp⟩
  unfold cn; rw [dite_eq_left h]; exact U_hom hX i h.choose_spec hp
theorem cn_ex {i y : X} (hy : y ∈ U hX i) : ∃ p : Path y i, (∀ t, p t ∈ U hX i) ∧ cn hX i y = (κ (p)) := by
  obtain ⟨p, hp⟩ := (U_pc hX i).joinedIn y hy i (U_mem hX i)
  exact ⟨p, hp, cn_eq hX p hp⟩
theorem cn_self (i : X) : cn hX i i = Path.Homotopic.Quotient.refl i := cn_eq hX (Path.refl i) fun _ => U_mem hX i
theorem cn_step {i y y' : X} (hy : y ∈ U hX i) (δ : Path y' y) (hδ : ∀ t, δ t ∈ U hX i) : cn hX i y' = (κ (δ)) ⬝ cn hX i y := by
  obtain ⟨p, hp, h1⟩ := cn_ex hX hy
  rw [h1, ← Path.Homotopic.Quotient.mk_trans]
  refine cn_eq hX _ fun t => ?_
  have : (δ.trans p) t ∈ Set.range (δ.trans p) := ⟨t, rfl⟩
  rw [Path.trans_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hδ s
  · rw [← hs]; exact hp s

variable (x₀) in
noncomputable def g (i : X) : Q x₀ i := (κ (PathConnectedSpace.somePath x₀ i))

/-- the transition classes -/
noncomputable def T (x₀ i j y : X) : Q x₀ x₀ := g x₀ i ⬝ (cn hX i y).symm ⬝ cn hX j y ⬝ (g x₀ j).symm

theorem T_loc {i j y : X} (hi : y ∈ U hX i) (hj : y ∈ U hX j) : ∀ᶠ y' in 𝓝 y, T hX x₀ i j y' = T hX x₀ i j y := by
  obtain ⟨V, hV, h1, h2, h3, -⟩ := hX y _ (((U_open hX i).inter (U_open hX j)).mem_nhds ⟨hi, hj⟩)
  filter_upwards [h1.mem_nhds h2] with y' hy'
  obtain ⟨δ, hδ⟩ := h3.joinedIn y' hy' y h2
  unfold T
  rw [cn_step hX hi δ fun t => (hV (hδ t)).1, cn_step hX hj δ fun t => (hV (hδ t)).2, c3]
  simp only [Path.Homotopic.Quotient.trans_assoc, c1]

/-- the classes of loops modulo `H` -/
def st : Setoid (Q x₀ x₀) where
  r a b := FundamentalGroup.fromPath (a ⬝ b.symm) ∈ H
  iseqv := by
    refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩
    · rw [Path.Homotopic.Quotient.trans_symm]; exact H.one_mem
    · have h1 := H.inv_mem h
      have h2 : (FundamentalGroup.fromPath (a ⬝ b.symm))⁻¹ = FundamentalGroup.fromPath (b ⬝ a.symm) := by
        show FundamentalGroup.fromPath (a ⬝ b.symm).symm = _
        congr 1
        have := c3 b a.symm
        rw [show a ⬝ b.symm = (b ⬝ a.symm).symm by rw [this]; congr 1; induction a using Path.Homotopic.Quotient.ind with | mk a => rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]]
        generalize b ⬝ a.symm = z
        induction z using Path.Homotopic.Quotient.ind with | mk a => rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
      rwa [h2] at h1
    · have h1 := H.mul_mem h' h
      have h2 : FundamentalGroup.fromPath (b ⬝ c.symm) * FundamentalGroup.fromPath (a ⬝ b.symm) = FundamentalGroup.fromPath (a ⬝ c.symm) := by
        show FundamentalGroup.fromPath ((a ⬝ b.symm) ⬝ (b ⬝ c.symm)) = _
        rw [Path.Homotopic.Quotient.trans_assoc, c1]
      rwa [h2] at h1

def Fb : Type := Quotient (st H)
instance : TopologicalSpace (Fb H) := ⊥
instance : DiscreteTopology (Fb H) := ⟨rfl⟩
def cl (a : Q x₀ x₀) : Fb H := Quotient.mk (st H) a
noncomputable def act (f : Fb H) (b : Q x₀ x₀) : Fb H := Quotient.map (sa := st H) (sb := st H) (fun a => a ⬝ b) (fun a a' h => by
  show FundamentalGroup.fromPath ((a ⬝ b) ⬝ (a' ⬝ b).symm) ∈ H
  rw [c3, Path.Homotopic.Quotient.trans_assoc, c2]; exact h) f
theorem act_cl (a b : Q x₀ x₀) : act H (cl H a) b = cl H (a ⬝ b) := rfl
theorem cl_ind {P : Fb H → Prop} (h : ∀ a, P (cl H a)) (f : Fb H) : P f := Quotient.inductionOn f h
theorem cl_eq (a b : Q x₀ x₀) : cl H a = cl H b ↔ FundamentalGroup.fromPath (a ⬝ b.symm) ∈ H := ⟨fun h => Quotient.exact (s := st H) h, fun h => Quotient.sound (s := st H) h⟩

/-- the covering as a fibre bundle with a discrete fibre -/
noncomputable def Z : FiberBundleCore X X (Fb H) where
  baseSet := U hX
  isOpen_baseSet := U_open hX
  indexAt := id
  mem_baseSet_at := U_mem hX
  coordChange i j y f := act H f (T hX x₀ i j y)
  coordChange_self i y _ f := by
    induction f using cl_ind with | h a =>
    rw [act_cl]; unfold T; rw [c1, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  continuousOn_coordChange i j := by
    rintro ⟨y, f⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := act H f (T hX x₀ i j y))).congr ?_
    have h1 : ∀ᶠ p : X × Fb H in 𝓝 (y, f), p.1 ∈ {y' | T hX x₀ i j y' = T hX x₀ i j y} ∧ p.2 ∈ ({f} : Set (Fb H)) :=
      prod_mem_nhds (T_loc hX hi hj) ((isOpen_discrete _).mem_nhds rfl)
    exact h1.mono fun p hp => by
      show _ = act H p.2 (T hX x₀ i j p.1)
      rw [hp.1, show p.2 = f from hp.2]
  coordChange_comp i j k y _ f := by
    induction f using cl_ind with | h a =>
    rw [act_cl, act_cl, act_cl]; unfold T
    simp only [Path.Homotopic.Quotient.trans_assoc, c1, c2]

/-- the class of the piece of a path up to the time `t` -/
noncomputable def pc {y : X} (γ : Path x₀ y) (t : unitInterval) : Q x₀ (γ t) := (κ ((γ.subpath 0 t).cast γ.source.symm rfl))
theorem pc_step {y : X} (γ : Path x₀ y) (t t' : unitInterval) : pc γ t' = pc γ t ⬝ (κ (γ.subpath t t')) := by
  have h := Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 t t'
  unfold pc
  rw [← Path.Homotopic.Quotient.mk_trans] at h ⊢
  have h2 := Path.Homotopic.Quotient.eq.1 h
  refine Path.Homotopic.Quotient.eq.2 ?_
  obtain ⟨K⟩ := h2
  exact ⟨(K.cast (by ext s; rfl) (by ext s; rfl) : Path.Homotopy (((γ.subpath 0 t).trans (γ.subpath t t')).cast γ.source.symm rfl) ((γ.subpath 0 t').cast γ.source.symm rfl)).symm⟩

/-- the lift of a path that starts at the base point -/
noncomputable def lf {y : X} (γ : Path x₀ y) (t : unitInterval) : (Z hX H).TotalSpace := ⟨γ t, cl H (pc γ t ⬝ (g x₀ (γ t)).symm)⟩

theorem lf_cont {y : X} (γ : Path x₀ y) : Continuous (lf hX H γ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨γ.continuous.continuousAt, ?_⟩
  have h1 : ∀ᶠ t' in 𝓝 t, ∀ s ∈ Set.uIcc t t', γ s ∈ U hX (γ t) := by
    have h2 : γ ⁻¹' (U hX (γ t)) ∈ 𝓝 t := γ.continuous.continuousAt.preimage_mem_nhds ((U_open hX _).mem_nhds (U_mem hX _))
    obtain ⟨a, b, h3, h4, h5⟩ := exists_Icc_mem_subset_of_mem_nhds h2
    filter_upwards [h4] with t' ht' s hs
    exact h5 (Set.uIcc_subset_Icc h3 ht' hs)
  refine (continuousAt_const (y := cl H (pc γ t ⬝ (g x₀ (γ t)).symm))).congr ?_
  filter_upwards [h1] with t' h2
  show _ = act H (cl H (pc γ t' ⬝ (g x₀ (γ t')).symm)) (T hX x₀ (γ t') (γ t) (γ t'))
  have h3 : ∀ s, (γ.subpath t t') s ∈ U hX (γ t) := fun s => by
    have : (γ.subpath t t') s ∈ Set.range (γ.subpath t t') := ⟨s, rfl⟩
    rw [Path.range_subpath] at this
    obtain ⟨s', h4, h5⟩ := this
    rw [← h5]; exact h2 s' h4
  have h6 : cn hX (γ t) (γ t') = (κ (γ.subpath t' t)) := cn_eq hX _ fun s => by
    have : γ.subpath t' t = (γ.subpath t t').symm := (Path.symm_subpath γ t t').symm
    rw [this]; exact h3 _
  rw [act_cl]; unfold T
  rw [cn_self, h6, pc_step γ t' t]
  have h7 : (Path.Homotopic.Quotient.refl (γ t')).symm = Path.Homotopic.Quotient.refl (γ t') := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc, c1, h7, Path.Homotopic.Quotient.refl_trans]
end CovH

open CovH in
/-- **the covering of a subgroup**: a connected covering in which the loops that close up are those of `H` -/
theorem covH {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (hX : Nice X) {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, X)) (s₀ : E), PreconnectedSpace E ∧ IsCoveringMap p ∧ p s₀ = x₀ ∧
      ∀ γ : Path x₀ x₀, ∃ l : C(unitInterval, E), l 0 = s₀ ∧ (∀ t, p (l t) = γ t) ∧ (l 1 = s₀ ↔ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ H) := by
  have e0 : ∀ {y : X} (γ : Path x₀ y), pc γ 0 = (Path.Homotopic.Quotient.refl x₀).cast rfl γ.source := fun γ => by
    unfold pc
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast]
    congr 1; ext s; simp
  have e1 : ∀ {y : X} (γ : Path x₀ y), pc γ 1 = (Path.Homotopic.Quotient.mk γ).cast rfl γ.target := fun γ => by
    unfold pc
    rw [← Path.Homotopic.Quotient.mk_cast]
    congr 1; ext s; simp
  have gen : ∀ {y y' : X} (h : y' = y) (a : Path.Homotopic.Quotient x₀ y), (⟨y', cl H ((a.cast rfl h).trans (g x₀ y').symm)⟩ : (Z hX H).TotalSpace) = ⟨y, cl H (a.trans (g x₀ y).symm)⟩ := fun h a => by
    subst h; rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  let s₀ : (Z hX H).TotalSpace := ⟨x₀, cl H ((Path.Homotopic.Quotient.refl x₀).trans (g x₀ x₀).symm)⟩
  have l0 : ∀ {y : X} (γ : Path x₀ y), lf hX H γ 0 = s₀ := fun γ => by
    unfold lf; rw [e0]; exact gen γ.source _
  have l1 : ∀ {y : X} (γ : Path x₀ y), lf hX H γ 1 = ⟨y, cl H ((Path.Homotopic.Quotient.mk γ).trans (g x₀ y).symm)⟩ := fun γ => by
    unfold lf; rw [e1]; exact gen γ.target _
  refine ⟨(Z hX H).TotalSpace, inferInstance, ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj (Fb H) (Z hX H).Fiber⟩, s₀, ?_, FiberBundle.isCoveringMap, rfl, fun γ => ⟨⟨lf hX H γ, lf_cont hX H γ⟩, l0 γ, fun t => rfl, ?_⟩⟩
  · have hj : ∀ e : (Z hX H).TotalSpace, Joined s₀ e := by
      rintro ⟨y, f⟩
      induction f using cl_ind with | h a =>
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (a.trans (g x₀ y))
      refine ⟨⟨⟨lf hX H γ, lf_cont hX H γ⟩, l0 γ, ?_⟩⟩
      show lf hX H γ 1 = _
      rw [l1, hγ, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    have : PathConnectedSpace (Z hX H).TotalSpace := ⟨⟨s₀⟩, fun a b => (hj a).symm.trans (hj b)⟩
    infer_instance
  · show lf hX H γ 1 = s₀ ↔ _
    rw [l1]
    constructor
    · intro h
      have h2 : cl H ((Path.Homotopic.Quotient.mk γ).trans (g x₀ x₀).symm) = cl H ((Path.Homotopic.Quotient.refl x₀).trans (g x₀ x₀).symm) := eq_of_heq (Bundle.TotalSpace.mk.inj h).2
      rw [cl_eq, c3, Path.Homotopic.Quotient.trans_assoc, c2] at h2
      have h7 : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
        rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
      rwa [h7, Path.Homotopic.Quotient.trans_refl] at h2
    · intro h
      have h2 : cl H ((Path.Homotopic.Quotient.mk γ).trans (g x₀ x₀).symm) = cl H ((Path.Homotopic.Quotient.refl x₀).trans (g x₀ x₀).symm) := by
        rw [cl_eq, c3, Path.Homotopic.Quotient.trans_assoc, c2]
        have h7 : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
          rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
        rwa [h7, Path.Homotopic.Quotient.trans_refl]
      show (⟨x₀, _⟩ : (Z hX H).TotalSpace) = ⟨x₀, _⟩
      rw [h2]
end FLISO3

/-! ## Part N: Proposition VI.14 -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP CLSHEET
open FANCHAR (Lists)

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a continuous injective map with a continuous local inverse carries convexity to homotopies -/
theorem nice_of {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) (f : C(C, Y)) (g : Y → E) (hg : ContinuousOn g (Set.range f)) (hgf : ∀ c, g (f c) = c.1) :
    IsPathConnected (Set.range f) ∧ ∀ (a b : Y) (p q : Path a b), (∀ t, p t ∈ Set.range f) → (∀ t, q t ∈ Set.range f) → p.Homotopic q := by
  have : ContractibleSpace C := hC.contractibleSpace hne
  refine ⟨isPathConnected_range f.continuous, fun a b p q hp hq => ?_⟩
  obtain ⟨a', ha⟩ : a ∈ Set.range f := by have := hp 0; rwa [p.source] at this
  obtain ⟨b', hb⟩ : b ∈ Set.range f := by have := hp 1; rwa [p.target] at this
  subst ha hb
  have lift : ∀ r : Path (f a') (f b'), (∀ t, r t ∈ Set.range f) → ∃ r' : Path a' b', r = r'.map f.continuous := fun r hr => by
    have h1 : ∀ t, g (r t) ∈ C := fun t => by obtain ⟨c, hc⟩ := hr t; rw [← hc, hgf]; exact c.2
    refine ⟨⟨⟨fun t => ⟨g (r t), h1 t⟩, (hg.comp_continuous r.continuous hr).subtype_mk _⟩, Subtype.ext (by show g (r 0) = _; rw [r.source, hgf]), Subtype.ext (by show g (r 1) = _; rw [r.target, hgf])⟩, ?_⟩
    ext t
    obtain ⟨c, hc⟩ := hr t
    show r t = f ⟨g (r t), h1 t⟩
    rw [show (⟨g (r t), h1 t⟩ : C) = c from Subtype.ext (by show g (r t) = c.1; rw [← hc, hgf]), hc]
  obtain ⟨p', rfl⟩ := lift p hp
  obtain ⟨q', rfl⟩ := lift q hq
  exact (SimplyConnectedSpace.paths_homotopic p' q').map f

theorem orb_nice : Nice (Orb cs) := fun y N hN => by
  obtain ⟨e, rfl⟩ := oc_surj cs y
  have hl : IsLocalHomeomorph (oc cs) := isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨Φ, he, hΦ⟩ := hl e
  have hS : Φ.source ∩ oc cs ⁻¹' N ∈ 𝓝 e := inter_mem (Φ.open_source.mem_nhds he) ((oc_cont cs).continuousAt.preimage_mem_nhds hN)
  have hemb : IsOpenEmbedding (Subtype.val : Reg cs → VC cs) := (isOpen_reg cs).isOpenEmbedding_subtypeVal
  have hS' : Subtype.val '' (Φ.source ∩ oc cs ⁻¹' N) ∈ 𝓝 e.1 := hemb.isOpenMap.image_mem_nhds hS
  have : LocallyConvexSpace ℝ (VC cs) := inferInstanceAs (LocallyConvexSpace ℝ ((B → ℝ) × (B → ℝ)))
  obtain ⟨K, ⟨hK, hKc⟩, hKS⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) e.1).mem_iff.1 hS'
  have mR : ∀ c ∈ interior K, c ∈ Reg cs := fun c hc => by obtain ⟨c', -, h⟩ := hKS (interior_subset hc); rw [← h]; exact c'.2
  have mS : ∀ c (hc : c ∈ interior K), (⟨c, mR c hc⟩ : Reg cs) ∈ Φ.source ∩ oc cs ⁻¹' N := fun c hc => by
    obtain ⟨c', h1, h⟩ := hKS (interior_subset hc)
    have : c' = ⟨c, mR c hc⟩ := Subtype.ext h
    rw [← this]; exact h1
  let f : C(interior K, Orb cs) := ⟨fun c => oc cs ⟨c.1, mR c.1 c.2⟩, (oc_cont cs).comp (continuous_subtype_val.subtype_mk _)⟩
  have hf : ∀ c, f c = Φ ⟨c.1, mR c.1 c.2⟩ := fun c => by rw [← hΦ]; rfl
  have hr : Set.range f ⊆ Φ.target := by rintro _ ⟨c, rfl⟩; rw [hf]; exact Φ.map_source (mS c.1 c.2).1
  obtain ⟨h1, h2⟩ := nice_of (hKc.interior) ⟨e.1, mem_interior_iff_mem_nhds.2 hK⟩ f (fun u => (Φ.symm u).1) (continuous_subtype_val.comp_continuousOn (Φ.continuousOn_symm.mono hr)) (fun c => by rw [hf, Φ.left_inv (mS c.1 c.2).1])
  refine ⟨Set.range f, ?_, ?_, ⟨⟨e.1, mem_interior_iff_mem_nhds.2 hK⟩, rfl⟩, h1, h2⟩
  · rintro _ ⟨c, rfl⟩; exact (mS c.1 c.2).2
  · have : Set.range f = oc cs '' (Subtype.val ⁻¹' interior K) := by
      ext u; constructor
      · rintro ⟨c, rfl⟩; exact ⟨⟨c.1, mR c.1 c.2⟩, c.2, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c.1, hc⟩, rfl⟩
    rw [this]; exact (oc_quot cs).isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)

theorem orb_pc : PathConnectedSpace (Orb cs) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (Reg cs))
  have : PathConnectedSpace (Reg cs) := isPathConnected_iff_pathConnectedSpace.1 (reg_path cs e.2)
  exact Function.Surjective.pathConnectedSpace (oc_surj cs) (oc_cont cs)

theorem Qk_Om (k : B) : Qk cs k = Om cs k := by
  ext y
  refine and_congr_right fun _ => ?_
  have key : ∀ r : ℝ, ((ro cs (simpleRoot k) y : ℂ) + (io cs (simpleRoot k) y : ℂ) * Complex.I = -(Complex.I * r)) ↔ ro cs (simpleRoot k) y = 0 ∧ io cs (simpleRoot k) y = -r := fun r => by
    rw [Complex.ext_iff]; simp
  constructor
  · intro h
    by_contra h1
    push Not at h1
    exact h (-(io cs (simpleRoot k) y)) (by linarith [h1.2]) ((key _).2 ⟨h1.1, by ring⟩)
  · intro h r hr h1
    obtain ⟨h2, h3⟩ := (key r).1 h1
    rcases h with h | h
    · exact h h2
    · linarith

/-- the class `s_k` is well defined -/
theorem hc_wd {x : B →₀ ℝ} (hx : IsCh M x) {e : Reg cs} (k : B) (γ γ' : Path e (cs.simple k • e)) (h : ∀ t, (γ t).1 ∈ Qk cs k) (h' : ∀ t, (γ' t).1 ∈ Qk cs k) : hc cs e (cs.simple k) γ = hc cs e (cs.simple k) γ' := by
  rw [Qk_Om] at h h'
  obtain ⟨c, hc1, hstar⟩ := Om_star cs hx k
  have : ContractibleSpace (Om cs k) := hstar.contractibleSpace ⟨c, hc1⟩
  let j : C(Om cs k, Reg cs) := ⟨fun y => ⟨y.1, Om_reg cs k y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have he : e.1 ∈ Om cs k := by have := h 0; rwa [γ.source] at this
  have he' : (cs.simple k • e).1 ∈ Om cs k := by have := h 1; rwa [γ.target] at this
  let up : ∀ r : Path e (cs.simple k • e), (∀ t, (r t).1 ∈ Om cs k) → Path (⟨e.1, he⟩ : Om cs k) ⟨(cs.simple k • e).1, he'⟩ := fun r hr =>
    ⟨⟨fun t => ⟨(r t).1, hr t⟩, (continuous_subtype_val.comp r.continuous).subtype_mk _⟩, Subtype.ext (by show (r 0).1 = _; rw [r.source]), Subtype.ext (by show (r 1).1 = _; rw [r.target])⟩
  have h1 : γ.Homotopic γ' := (SimplyConnectedSpace.paths_homotopic (up γ h) (up γ' h')).map j
  have h2 := h1.map (⟨oc cs, oc_cont cs⟩ : C(Reg cs, Orb cs))
  unfold hc
  congr 1
  rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
  exact congrArg (fun z => Path.Homotopic.Quotient.cast z rfl (oc_simple (cs.simple k) e)) (Path.Homotopic.Quotient.eq.2 h2)

/-- the half turn is a path in the printed set -/
theorem hc_ex {x : B →₀ ℝ} (hx : IsCh M x) {e : Reg cs} (he : e.1 = toVC cs (x, 0)) (k : B) : ∃ γ : Path e (cs.simple k • e), (∀ t, (γ t).1 = hturn cs x k t) ∧ ∀ t, (γ t).1 ∈ Qk cs k := by
  refine ⟨⟨⟨fun t => ⟨hturn cs x k t, Om_reg cs k (hturn_Om cs hx k t)⟩, ((hturn_cont cs x k).comp continuous_subtype_val).subtype_mk _⟩, Subtype.ext ?_, Subtype.ext ?_⟩, fun t => rfl, fun t => ?_⟩
  · show hturn cs x k ((0 : unitInterval) : ℝ) = _
    rw [he]; exact hturn_0 cs x k
  · show hturn cs x k ((1 : unitInterval) : ℝ) = cs.simple k • e.1
    rw [he]; exact hturn_1 cs x k
  · rw [Qk_Om]; exact hturn_Om cs hx k t

/-- **Proposition VI.14** -/
theorem gen {x : B →₀ ℝ} (hx : IsCh M x) {e : Reg cs} (he : e.1 = toVC cs (x, 0)) (γ : ∀ k : B, Path e (cs.simple k • e)) (hγ : ∀ k t, (γ k t).1 ∈ Qk cs k) :
    Subgroup.closure (Set.range fun k => hc cs e (cs.simple k) (γ k)) = ⊤ := by
  have := orb_pc (cs := cs)
  set H := Subgroup.closure (Set.range fun k => hc cs e (cs.simple k) (γ k)) with hH
  obtain ⟨E, _, p, s₀, hE, hp, hs, hl⟩ := covH orb_nice H
  have hs₀ : ∀ e' : Reg cs, e'.1 = toVC cs (x, 0) → p s₀ = oc cs e' := fun e' he' => by
    rw [hs]; congr 1; exact Subtype.ext (he.trans he'.symm)
  have hcl : HalfClosed cs p x s₀ := fun k => by
    obtain ⟨δ, h1, h2⟩ := hc_ex hx he k
    obtain ⟨l, h3, h4, h5⟩ := hl ((δ.map (oc_cont cs)).cast rfl (oc_simple (cs.simple k) e))
    refine ⟨δ.toContinuousMap, l, h1, h3, h5.2 ?_, ?_⟩
    · show hc cs e (cs.simple k) δ ∈ H
      rw [hc_wd hx k δ (γ k) h2 (hγ k)]
      exact Subgroup.subset_closure ⟨k, rfl⟩
    · have : p.comp l = (⟨oc cs, oc_cont cs⟩ : C(Reg cs, Orb cs)).comp δ.toContinuousMap := ContinuousMap.ext fun t => h4 t
      rw [this]; exact ContinuousMap.HomotopicRel.refl _
  have hinj : Function.Injective p := half_inj hp p.continuous hx hs₀ hcl
  rw [eq_top_iff]
  intro a _
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  obtain ⟨l, h3, h4, h5⟩ := hl δ
  have h6 := h5.1 (hinj (by rw [h4, δ.target, hs]))
  rw [hδ] at h6
  exact h6
end Gen
end FLISO3

/-! ## Part O: the continuations of Lemma VI.38 (3) exist -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)

section Ex
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem cM_inj {N K : Matrix B B ℝ} (h : cM N = cM K) : N = K := by
  ext i j; exact Complex.ofReal_injective (congrFun (congrFun h i) j)

/-- the discrete group of the invertible real matrices -/
def Mt (B : Type) [Fintype B] [DecidableEq B] : Type := (Matrix B B ℝ)ˣ
instance : Group (Mt B) := inferInstanceAs (Group (Matrix B B ℝ)ˣ)
instance : TopologicalSpace (Mt B) := ⊥
instance : DiscreteTopology (Mt B) := ⟨rfl⟩
def Mt.m (L : Mt B) : Matrix B B ℝ := Units.val L
theorem Mt.mul (L K : Mt B) : (L * K).m = L.m * K.m := rfl
theorem Mt.one : (1 : Mt B).m = 1 := rfl
theorem Mt.ext {L K : Mt B} (h : L.m = K.m) : L = K := Units.ext h
theorem Mt.unit (L : Mt B) : IsUnit L.m := ⟨L, rfl⟩

open Classical in
noncomputable def NN (χ : Bicolouring cs) (α β : Idx χ) (s : CS χ) : Mt B := if h : ∃ N : Mt B, zS χ α =ᶠ[𝓝 s] mv (cM N.m) (zS χ β) then h.choose else 1
theorem NN_spec (hM : IsIrreducible M) {α β : Idx χ} {s : CS χ} (h : s.1 ∈ Ut χ α) (h' : s.1 ∈ Ut χ β) : zS χ α =ᶠ[𝓝 s] mv (cM (NN χ α β s).m) (zS χ β) := by
  have h1 : ∃ N : Mt B, zS χ α =ᶠ[𝓝 s] mv (cM N.m) (zS χ β) := by
    obtain ⟨N, ⟨u, rfl⟩, h2⟩ := zS_trans hM h h'
    exact ⟨u, h2⟩
  unfold NN; rw [dite_eq_left h1]; exact h1.choose_spec
theorem NN_uniq (hM : IsIrreducible M) {α β : Idx χ} {s : CS χ} (h : s.1 ∈ Ut χ α) (h' : s.1 ∈ Ut χ β) {N : Mt B} (hN : zS χ α =ᶠ[𝓝 s] mv (cM N.m) (zS χ β)) : NN χ α β s = N :=
  Mt.ext (cM_inj (mat_det hM ((NN_spec hM h h').symm.trans hN)))
theorem mv_step {L : Mt B} {α β : Idx χ} {s : CS χ} {N : Mt B} (hN : zS χ α =ᶠ[𝓝 s] mv (cM N.m) (zS χ β)) : mv (cM L.m) (zS χ α) =ᶠ[𝓝 s] mv (cM (L * N).m) (zS χ β) := by
  rw [Mt.mul, cM_mul, ← mv_mv]; exact hN.mono fun s' h => congrArg (cM L.m).mulVec h

noncomputable def ix (hM : IsIrreducible M) (s : CS χ) : Idx χ := ((CS_iff cs χ hM s.1).1 s.2).choose
theorem ix_mem (hM : IsIrreducible M) (s : CS χ) : s.1 ∈ Ut χ (ix hM s) := ((CS_iff cs χ hM s.1).1 s.2).choose_spec

/-- the bundle of the germs of the coordinates, up to real matrices -/
noncomputable def ZG (hM : IsIrreducible M) (χ : Bicolouring cs) : FiberBundleCore (Idx χ) (CS χ) (Mt B) where
  baseSet α := {s | s.1 ∈ Ut χ α}
  isOpen_baseSet α := (Ut_open cs χ α).preimage continuous_subtype_val
  indexAt := ix hM
  mem_baseSet_at := ix_mem hM
  coordChange α β s L := L * NN χ α β s
  coordChange_self α s hs L := by
    rw [NN_uniq hM hs hs (N := 1) (by rw [Mt.one, cM_one, mv_one]), mul_one]
  continuousOn_coordChange α β := by
    rintro ⟨s, L⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := L * NN χ α β s)).congr ?_
    have h0 : ∀ᶠ s' : CS χ in 𝓝 s, NN χ α β s' = NN χ α β s := by
      filter_upwards [Ut_near α hi, Ut_near β hj, (NN_spec hM hi hj).eventuallyEq_nhds] with s' h1 h2 h3 using NN_uniq hM h1 h2 h3
    have h1 : ∀ᶠ p : CS χ × Mt B in 𝓝 (s, L), p.1 ∈ {s' | NN χ α β s' = NN χ α β s} ∧ p.2 ∈ ({L} : Set (Mt B)) :=
      prod_mem_nhds h0 ((isOpen_discrete _).mem_nhds rfl)
    exact h1.mono fun p hp => by
      show _ = p.2 * NN χ α β p.1
      rw [hp.1, show p.2 = L from hp.2]
  coordChange_comp α β γ s hs L := by
    show L * NN χ α β s * NN χ β γ s = L * NN χ α γ s
    rw [mul_assoc, NN_uniq hM hs.1.1 hs.2 ((NN_spec hM hs.1.1 hs.1.2).trans (mv_step (NN_spec hM hs.1.2 hs.2)))]

/-- **the germ of `z_C` can be continued along each path** -/
theorem contZ_ex (hM : IsIrreducible M) {m : unitInterval → CS χ} (hm : Continuous m) {α : Idx χ} (hα : (m 0).1 ∈ Ut χ α) : ∃ z, ContZ χ m z ∧ z 0 =ᶠ[𝓝 (m 0)] zS χ α := by
  have hcov : IsCoveringMap (Bundle.TotalSpace.proj : (ZG hM χ).TotalSpace → CS χ) := FiberBundle.isCoveringMap
  let s₀ : (ZG hM χ).TotalSpace := ⟨m 0, NN χ α (ix hM (m 0)) (m 0)⟩
  obtain ⟨Γ, h1, h2⟩ := hcov.exists_path_lifts ⟨m, hm⟩ s₀ rfl
  have h1' : ∀ r, (Γ r).proj = m r := fun r => congrFun h1 r
  let z : unitInterval → CS χ → B → ℂ := fun r => mv (cM (show Mt B from (Γ r).2).m) (zS χ (ix hM (Γ r).proj))
  refine ⟨z, contZ_one hM hm fun r => ?_, ?_⟩
  · have h3 := ((FiberBundle.continuousAt_totalSpace (Mt B) (E := (ZG hM χ).Fiber) (f := Γ) (x₀ := r)).1 Γ.continuous.continuousAt).2
    let c : unitInterval → Mt B := fun r' => (show Mt B from (Γ r').2) * NN χ (ix hM (Γ r').proj) (ix hM (Γ r).proj) (Γ r').proj
    have h4 : ContinuousAt c r := h3
    have h5 : ∀ᶠ r' in 𝓝 r, c r' = c r := h4.eventually ((isOpen_discrete {c r}).mem_nhds rfl)
    refine ⟨ix hM (Γ r).proj, by rw [← h1' r]; exact ix_mem hM _, (c r).m, (c r).unit, ?_⟩
    have h6 : ∀ᶠ r' in 𝓝 r, (m r').1 ∈ Ut χ (ix hM (Γ r).proj) := (hm.tendsto r).eventually (Ut_near _ (by rw [← h1' r]; exact ix_mem hM _))
    filter_upwards [h5, h6] with r' h7 h8
    rw [← h1' r'] at h8 ⊢
    rw [← h7]
    exact mv_step (NN_spec hM (ix_mem hM _) h8)
  · have h3 : z 0 = mv (cM (NN χ α (ix hM (m 0)) (m 0)).m) (zS χ (ix hM (m 0))) := by
      show mv (cM (show Mt B from (Γ 0).2).m) (zS χ (ix hM (Γ 0).proj)) = _
      rw [h2]
    rw [h3]; exact (NN_spec hM hα (ix_mem hM _)).symm

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {P : Set (CS χ)} {G : CS χ → Orb cs}

theorem cont3_ex (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (h : FlatZ cs χ R P G) {m : unitInterval → CS χ} (hmc : Continuous m) (hm : ∀ r, m r ∈ P) {α : Idx χ} (hα : (m 0).1 ∈ Ut χ α)
    {x₀ : Reg cs} {f₀ : (B → ℂ) → B → ℂ} (h0 : Fr cs χ (zS χ α) G (m 0) x₀ f₀) : ∃ X z F, Cont3 cs χ G m α x₀ f₀ X z F := by
  have hGm : Continuous fun r => G (m r) := h.2.1.comp_continuous hmc hm
  obtain ⟨X, h1, h2⟩ := (CLDISC.oc_cov hM χ).exists_path_lifts ⟨_, hGm⟩ x₀ h0.1
  have h1' : ∀ r, G (m r) = oc cs (X r) := fun r => (congrFun h1 r).symm
  obtain ⟨z, h3, h4⟩ := contZ_ex hM hmc hα
  choose β hβ using fun r => (CS_iff cs χ hM (m r).1).1 (m r).2
  choose f hf _ using fun r => h.at hR (hm r) (hβ r) (h1' r)
  choose L hL hz using fun r => h3 r (β r) (hβ r)
  have k1 : ∀ r, Fr cs χ (mv (cM (L r)) (zS χ (β r))) G (m r) (X r) (mv (cM (L r)) (f r)) := fun r => (hf r).mv (cM_unit (hL r))
  have k2 : ∀ r, IsOpenEmbedding (mv (cM (L r)) (zS χ (β r))) := fun r => mv_open (cM_unit (hL r)) (zS_open hM _)
  refine ⟨X, z, fun r => mv (cM (L r)) (f r), ⟨X.continuous, h2, h1', h3, h4, fun r => ⟨frame_an (k1 r).2.1, ?_⟩, ?_⟩⟩
  · have h5 : Tendsto (fun r' => (m r', X r')) (𝓝 r) (𝓝 (m r, X r)) := (hmc.prodMk X.continuous).tendsto r
    filter_upwards [hz r, h5.eventually (k1 r).near_mem] with r' a1 a2
    exact (k1 r').det (k2 r') (a2 (h1' r')) (h.cont (hm r')) .rfl ((hz r').self_of_nhds.symm.trans a1)
  · have h6 := k1 0
    rw [h2] at h6
    exact h6.det (k2 0) h0 (h.cont (hm 0)) .rfl ((hz 0).self_of_nhds.symm.trans h4)

/-- **Lemma VI.38 (3)**, in full -/
theorem flat3_full (hM : IsIrreducible M) (hR : IsRealForm cs χ R) (h : FlatZ cs χ R P G) {m : unitInterval → CS χ} (hmc : Continuous m) (hm : ∀ r, m r ∈ P) {α : Idx χ} (hα : (m 0).1 ∈ Ut χ α)
    {x₀ : Reg cs} {f₀ : (B → ℂ) → B → ℂ} (h0 : Fr cs χ (zS χ α) G (m 0) x₀ f₀) :
    (∃ X z F, Cont3 cs χ G m α x₀ f₀ X z F) ∧ ∀ X z F, Cont3 cs χ G m α x₀ f₀ X z F → ∀ r, Fr cs χ (z r) G (m r) (X r) (F r) ∧ (∀ i, (fun y => F r y i) ∈ R (X r)) ∧ F r (vc cs (X r).1) = z r (m r) := by
  refine ⟨cont3_ex hM hR h hmc hm hα h0, fun X z F D r => ?_⟩
  have h1 := flat3 hM hR h hmc hm D.germ D.lift_cont D.lift_over D.frame (by rw [D.lift_start]; exact h0.congr D.germ_start .rfl D.frame_start) r
  exact ⟨h1.1, h1.2, h1.1.val.symm⟩

theorem stab_BR_src (hM : IsIrreducible M) (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀) (he : ∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) (e : OpenPartialHomeomorph A.S (B → ℂ)) :
    IsChartJ A e ↔ BRCHART.IsChart A e := by
  obtain ⟨T, hT, -⟩ := stab_BR hM χ A s₀ o₀ he
  exact chartJ_iff hM (BRCHART.good_of cs χ T hM he hT) (HOLALL.theta_S hM he hT) e
end Ex
end FLISO3

/-! ## Part Q: the maps `G_C` are determined by the start value; the other colouring -/
namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)
open REDUCE (HP TFrame HP_open)
open CLCROSS (FlatOn Base ptT ptT_eq ptT_cont)
open ONECLUSTER (Tube wq tube_Ut wm_cone tube_CS)

section UQ
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {ϖ : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {s : B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {V V' : (B → B →₀ ℝ) → (B → ℂ) → Orb cs}

/-- `z_C` maps `U(C, C)` onto the product of the right half planes -/
theorem pre_RT (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {z : B → ℂ} (hz : z ∈ RT B) : ∃ a : CS χ, a.1 ∈ Ut χ (⟨c, hc⟩, Finset.univ) ∧ zS χ (⟨c, hc⟩, Finset.univ) a = z := by
  obtain ⟨s₁⟩ : Nonempty (CS χ) := ⟨⟨_, (CS_nonempty cs χ hM).choose_spec⟩⟩
  have b1 : wq χ c (ptT hM hc s₁ (ib z)).1 = ib z := by rw [ptT_eq hM hc s₁ (ib_HP.2 hz), COVERTUBE.pt_wq]
  have b2 : (ptT hM hc s₁ (ib z)).1 ∈ Tube χ c := fun i => by rw [b1]; exact ib_HP.2 hz i
  have b3 := (Set.ext_iff.1 (tube_Ut cs χ hM hc) _).1 b2
  exact ⟨_, b3, by rw [(zS_wq hM hc b3).2, b1, ib_ib]⟩

theorem RT_open : IsOpen (RT B) := by
  have : RT B = ib ⁻¹' HP B := Set.ext fun v => ib_HP.symm
  rw [this]; exact HP_open.preimage ib_cont

/-- **the maps `G_C` are determined** by flatness, the walls and the start value -/
theorem tubes_uniq (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ϖ) (hp : IsEdgeBasis cs χ ϖ p) (hs : ∀ j, 0 < s j) (hR : IsRealForm cs χ R)
    (hT : Tubes cs χ R V) (hT' : Tubes cs χ R V') (hV : Start cs χ p s (V O)) (hV' : Start cs χ p s (V' O)) {c : B → B →₀ ℝ} (hc : Lists χ c) {z : B → ℂ} (hz : z ∈ RT B) : V c z = V' c z := by
  have hO := lists_O cs χ
  have pi0 := Real.pi_pos
  obtain ⟨G, ⟨h1, h3⟩, -⟩ := glue hM hR hT
  obtain ⟨G', ⟨h1', h3'⟩, -⟩ := glue hM hR hT'
  obtain ⟨Γ, -, t, ht, x, hx, e, he, -⟩ := CLBASE.baseEx hM h2 χ hω hp
  have he' : vc cs e.1 = tp cs χ t x := he
  have hh : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  have h5 : vc cs (cjR e).1 = Complex.exp (-(((2 / ((χ.order : ℝ) + 2) * t : ℝ) : ℂ) * Complex.I)) • re2c x := by rw [vc_cjR, he', bar_tp]
  have hε : 2 / ((χ.order : ℝ) + 2) * t ∈ Set.Ioo 0 (Real.pi / ((χ.order : ℝ) + 2)) := ⟨mul_pos (div_pos two_pos hh) ht.1, by
    rw [div_mul_eq_mul_div]; exact div_lt_div_of_pos_right (by linarith [ht.2]) hh⟩
  have k1 := hV x hx _ hε (cjR e) h5
  have k2 := hV' x hx _ hε (cjR e) h5
  have htu : vc cs e.1 ∈ tube M := by rw [he']; exact tp_tube cs hM ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx
  have h7 : pO χ s p (vc cs (cjR e).1) = ib (QQ χ s p (vc cs e.1)) := by
    rw [← cg_pO hM hω hp htu, vc_cjR]; exact (ib_ib _).symm
  have hw : pO χ s p (vc cs (cjR e).1) ∈ RT B := by
    rw [h7, ib_RT, he']; exact CLCROSS.QQ_ray hM hω hp hs hx ht
  have k3 : V O =ᶠ[𝓝 (pO χ s p (vc cs (cjR e).1))] V' O := k1.same k2 ((hT.cont O hO).continuousAt (RT_open.mem_nhds hw)) ((hT'.cont O hO).continuousAt (RT_open.mem_nhds hw))
  obtain ⟨a, ha, hza⟩ := pre_RT (χ := χ) hM hO hw
  have k4 : ∀ᶠ a' in 𝓝 a, G a' = G' a' := by
    have := (zS_open hM (⟨O, hO⟩, Finset.univ)).continuous.tendsto a
    rw [hza] at this
    filter_upwards [this.eventually k3, Ut_near _ ha] with a' b1 b2
    rw [h3 O hO a' b2, h3' O hO a' b2]; exact b1
  obtain ⟨N, hN, hNo, haN⟩ := mem_nhds_iff.1 k4
  have : PreconnectedSpace (CS χ) := (CLMAXI.orb_top hM χ).2.1
  have k5 := flat2 hM hR h1 h1' isPreconnected_univ hNo (Set.subset_univ N) ⟨a, haN⟩ fun a' h => hN h
  obtain ⟨b, hb, hzb⟩ := pre_RT (χ := χ) hM hc hz
  rw [← hzb, ← h3 c hc b hb, ← h3' c hc b hb]
  exact k5 (Set.mem_univ b)

/-- `q̄_C` is the map `q_C` of the other colouring -/
theorem qbar_op (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {K : B → Lbl cs → ℝ} (hK : IsK χ c K) (ψ : Lbl cs → ℝ) (i : B) : qbar K ψ i = q (QGFan.op χ) c ψ i := by
  obtain rfl := (isK_GG hM hc K).1 hK
  rfl
/-- the step of Remark 10.12: the point `z'` is determined by its central charges in a cluster `D` that contains `supp ψ'` -/
theorem br_step (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) {K : B → Lbl cs → ℝ} (hK : IsK χ c K) {β : Finset B} {z z' : TT χ × TT χ} (hz : z ∈ UA χ hc β)
    {d : B → B →₀ ℝ} (hd : Lists χ d) (hy : ∀ b : Lbl cs, z'.2.1 b ≠ 0 → ∃ j, d j = b.1) {G : B → Lbl cs → ℝ} (hG : IsG χ d G)
    (h : ∀ j, (q χ d z'.1.1 j : ℂ) + (z'.2.1 (lab hd j) : ℂ) * Complex.I = ∑ i, (G j (lab hc i) : ℂ) * wC χ c K z i) : z' = z := by
  have key := (stab_charts hM χ).2 c hc K hK
  obtain rfl := (isK_GG hM hc K).1 hK
  have hG0 := hG
  obtain rfl := (isG_GG cs χ hM hd).1 hG
  have split : ∀ j, ∑ i, (GG cs χ d j (lab hc i) : ℂ) * wC χ c (GG cs (QGFan.op χ) c) z i = (((Gm cs χ d c).mulVec (q χ c z.1.1) j : ℝ) : ℂ) + (((Gm cs χ d c).mulVec (q (QGFan.op χ) c z.2.1) j : ℝ) : ℂ) * Complex.I := fun j => by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (Gm cs χ d c j i : ℂ) * ((q χ c z.1.1 i : ℂ) + (q (QGFan.op χ) c z.2.1 i : ℂ) * Complex.I) = _
    ring
  have h1 : z'.2.1 ∈ TTD χ d := ⟨z'.2.2, hy⟩
  have a1 : q χ d z'.2.1 = (Gm cs χ d c).mulVec (q (QGFan.op χ) c z'.2.1) := chart_im cs χ hM hc hd h1
  have a2 : ∀ j, q χ d z'.2.1 j = z'.2.1 (lab hd j) := fun j => congrFun (q_own cs χ hM hd h1) j
  have im : (Gm cs χ d c).mulVec (q (QGFan.op χ) c z'.2.1) = (Gm cs χ d c).mulVec (q (QGFan.op χ) c z.2.1) := funext fun j => by
    rw [← a1, a2 j]
    have := congrArg Complex.im ((h j).trans (split j))
    simpa using this
  have inj : Function.Injective (Gm cs χ d c).mulVec := fun u v huv => by
    have := congrArg ((Gm cs χ d c)⁻¹).mulVec huv
    simpa only [Matrix.mulVec_mulVec, CLCROSS.Gm_l hM hd hc, Matrix.one_mulVec] using this
  have e2 : z'.2 = z.2 := key.1.1.injective (inj im)
  have h3 := (key.2.1 β z hz d hd (by rw [← e2]; exact hy) _ hG0).1
  refine (ZH hM hd).injective ?_
  rw [ZH_apply, ZH_apply]
  funext j
  have h4 := congrArg Complex.re ((h j).trans (h3 j).symm)
  have h5 : q χ d z'.1.1 j = q χ d z.1.1 j := by simpa using h4
  show (q (QGFan.op χ) d z'.2.1 j : ℂ) + (q χ d z'.1.1 j : ℂ) * Complex.I = (q (QGFan.op χ) d z.2.1 j : ℂ) + (q χ d z.1.1 j : ℂ) * Complex.I
  rw [h5, e2]
open scoped Manifold ContDiff in
/-- the complex structure of the orbit space is the only one for which the quotient map is locally biholomorphic -/
theorem orb_uniq {N : Type} [TopologicalSpace N] [ChartedSpace (B → ℂ) N] (σ : Orb cs ≃ₜ N) (h : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (fun e : Reg cs => σ (oc cs e))) :
    ∃ D : Orb cs ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ N, ∀ x, D x = σ x := by
  refine ⟨⟨σ.toEquiv, fun x => ?_, fun y => ?_⟩, fun x => rfl⟩
  · obtain ⟨e, rfl⟩ := oc_surj cs x
    exact (CLMFD.oc_univ (cs := cs) (fun x => σ x) e).2 (h e).contMDiffAt
  · obtain ⟨x, rfl⟩ := σ.surjective y
    obtain ⟨e, rfl⟩ := oc_surj cs x
    obtain ⟨Φ, he, hE⟩ := h e
    have hy : σ (oc cs e) ∈ Φ.target := by rw [show σ (oc cs e) = Φ e from hE he]; exact Φ.toPartialEquiv.map_source he
    have h1 : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω Φ.symm (σ (oc cs e)) := Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)
    have h2 : ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (oc cs ∘ Φ.symm) (σ (oc cs e)) := (CLMFD.oc_local cs).contMDiff.contMDiffAt.comp _ h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hy] with y' hy'
    show σ.symm y' = oc cs (Φ.symm y')
    rw [Homeomorph.symm_apply_eq]
    have h3 := hE (Φ.toPartialEquiv.map_target hy')
    exact ((h3.trans (Φ.toPartialEquiv.right_inv hy'))).symm
end UQ
end FLISO3

namespace FLISO3
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP
open CLMAXI (IsFrame rv ev_iff frame_an frame_ev frame_inv rv_emb frame_uniq IsRealForm)
open FANCHAR (Lists)

section PP
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- frames exist at each regular point -/
theorem frame_any (hM : IsIrreducible M) (χ : Bicolouring cs) (e : Reg cs) : ∃ g, IsFrame cs χ g e := by
  let _ := CLMFD.sCharted χ hM
  obtain ⟨-, ⟨Ψ, h1, -, -, -⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  have hPer := CLMFD.per_of_hol hM (Φ := Ψ.toHomeomorph) Ψ.symm.contMDiff h1
  obtain ⟨α, hα⟩ := (CS_iff cs χ hM (Ψ (oc cs e)).1).1 (Ψ (oc cs e)).2
  obtain ⟨G, -, g2, g3, -⟩ := hPer e α hα
  exact ⟨G, g2, g3⟩

theorem frame_iff (hM : IsIrreducible M) (e : Reg cs) (f : (B → ℂ) → B → ℂ) : IsFrame cs χ f e ↔
    (∀ i, IsSolP cs χ (fun z => f z i) (vc cs e.1)) ∧ LinearIndependent ℂ (fun i => ((fun z => f z i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs e.1)) ℂ)) ∧
      (Submodule.span ℂ (Set.range fun i => ((fun z => f z i : (B → ℂ) → ℂ) : Germ (𝓝 (vc cs e.1)) ℂ)) : Set (Germ (𝓝 (vc cs e.1)) ℂ)) = SolGerms cs χ (vc cs e.1) := by
  constructor
  · intro h; exact ⟨fun i => (solP_iff _ _).2 (h.1 i), germs_basis h⟩
  · rintro ⟨h1, h2, -⟩
    obtain ⟨g, hg⟩ := frame_any hM χ e
    choose L hL using fun i => sol_span cs χ (CLMAXI.reg_ne e) ((solP_iff _ _).1 (h1 i)) hg.1 hg.2
    have h3 : f =ᶠ[𝓝 (vc cs e.1)] mv (Matrix.of L) g := (eventually_all.2 hL).mono fun z hz => funext fun i => hz i
    -- the rows of `L` are linearly independent, so `L` is invertible
    have h4 : LinearIndependent ℂ L := by
      rw [Fintype.linearIndependent_iff] at h2 ⊢
      intro a ha
      refine h2 a ?_
      rw [germ_sum]
      refine Germ.coe_eq.2 ((eventually_all.2 hL).mono fun z hz => ?_)
      show ∑ i, a i * f z i = 0
      simp only [hz, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := congrFun ha j
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Finset.sum_congr rfl fun i _ => (mul_assoc (a i) (L i j) (g z j)).symm, ← Finset.sum_mul, this, zero_mul]
    have h5 : IsUnit (Matrix.of L) := Matrix.linearIndependent_row_iff_isUnit.1 h4
    have h6 := frame_mv h5 hg
    refine ⟨fun i => (solP_iff _ _).1 (h1 i), ?_⟩
    have h7 : fderiv ℂ f (vc cs e.1) = fderiv ℂ (mv (Matrix.of L) g) (vc cs e.1) := Filter.EventuallyEq.fderiv_eq h3
    rw [h7]; exact h6.2

theorem dict (hM : IsIrreducible M) (χ : Bicolouring cs) : S_dict cs χ := by
  refine ⟨fun c hc β K hK s i => ?_, fun c c' hc hc' G hG i j => ?_, fun c c' x hf φ => trop_mut hM hf φ, fun e f => frame_iff hM e f, fun c hc K => ⟨isK_iff hM hc K, fun hK ψ i => qbar_op hM hc hK ψ i⟩⟩
  · obtain rfl := (isK_GG hM hc K).1 hK
    refine ⟨rfl, ?_⟩
    rw [zS_wm, ib_apply]; rfl
  · obtain rfl := (isG_GG cs χ hM hc').1 hG
    rfl
/-- Lemma VI.40 with an entry outside the diagonal -/
theorem rows_ne (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {c : B → B →₀ ℝ} (hc : Lists χ c) (x : B) : ∃ e, e ≠ x ∧ exB χ c x e ≠ 0 := by
  obtain ⟨i, h, hi⟩ := CLMAXI.row_v cs χ hM h2 hc x
  exact ⟨i, h, hi⟩
end PP

theorem unitProof_FLISO3 : UNIT_FLISO3 := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨dict hM χ, ⟨stab_charts hM χ, S_union hM χ⟩, fun A s₀ o₀ he => ⟨stab_BR hM χ A s₀ o₀ he, stab_BR_src hM χ A s₀ o₀ he⟩, stab_hol hM χ, ?_, fun h2 c hc x => rows_ne hM h2 hc x, ?_,
    fun R hR V hV => glue hM hR hV, fun c c' x hf s₀ h0 r ς hr hς hx he => loop hM hf h0 hr hς hx he, ?_, fun c hc K hK β z hz z' d hd hy G hG h => br_step hM hc hK hz hd hy hG h, ⟨inferInstance, CLMFD.oc_local cs, fun N _ _ σ h => orb_uniq σ h⟩⟩
  · intro x hx e he
    refine ⟨fun k => ⟨?_, fun γ γ' h h' => hc_wd hx k γ γ' h h'⟩, fun γ hγ => gen hx he γ hγ⟩
    obtain ⟨γ, -, h⟩ := hc_ex hx he k
    exact ⟨γ, h⟩
  · intro R hR
    refine ⟨fun c hc N hN Γ hΓ hf => flat1 hM hR hc hN hΓ hf, fun P G h => ⟨fun G' h' hP V hV hVP hne hE => flat2 hM hR h h' hP hV hVP hne hE, fun m hmc hm => ⟨fun α hα x₀ f₀ h0 => flat3_full hM hR h hmc hm hα h0, ?_⟩⟩⟩
    intro z hz U hU q hi hq Λ hΛ h0 h1 h2 r
    exact flat4 hM hR h hmc hm hz hU hi hq hΛ h0 h1 h2 r
  · intro h2
    refine ⟨F9.Glue.exists_isFundamentalWeights cs, fun ϖ hω => ⟨((CLORTH.unitProof_CLORTH B W M cs hM χ).2 ϖ hω).1, fun p hp => ⟨MR_form hM h2 hω hp, norm_ex hM h2 hω hp, fun s hs => tubes_ex hM h2 hω hp hs, fun s hs R hR V V' hT hT' hV hV' c hc z hz => tubes_uniq hM h2 hω hp hs hR hT hT' hV hV' hc hz, ?_⟩⟩⟩
    intro s hs R hR V hV hSt G hG hv
    exact sheet hM h2 hω hp hs hR hV hSt hG hv
end FLISO3

namespace FLISO3

theorem ip_bridge : @FLISO3.ip = @FANTRUNC.ip := rfl

theorem cM_one_bridge : @FLISO3.cM_one = @CLINJFRAME1.cM_one := rfl
end FLISO3
