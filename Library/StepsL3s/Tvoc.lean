/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RSIDE

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The alternating class product with `k` factors whose first factor is the product of the class of colour `e`. -/
noncomputable def alt (Q : CoxFactor) : Bool → ℕ → Q.G
  | _, 0 => 1
  | e, k + 1 => Q.chi.prod e * alt Q (!e) k

/-- `x_s = c_J' c_J c_J' ...` (`s` factors); `J` is the class of `InJ Q F`, of colour `jcol F`. -/
noncomputable def xw (Q : CoxFactor) (F : F16.Refl) (s : ℕ) : Q.G := alt Q (!(HXU06.jcol F)) s

/-- `u_s = c_J c_J' c_J ...` (`s` factors). -/
noncomputable def uw (Q : CoxFactor) (F : F16.Refl) (s : ℕ) : Q.G := alt Q (HXU06.jcol F) s

/-- `g ∈ Inv(x)`: `g` is a positive root and `x⁻¹ g` is negative. -/
def InInv (Q : CoxFactor) (x : Q.G) (g : Q.B →₀ ℝ) : Prop :=
  IsPosRoot Q g ∧ IsNegRoot Q (grp Q x⁻¹ g)

/-- `b` lies in the slice `A_s` with the index `i` (`h` is the Coxeter number `Q.chi.order`): `A_0 = {-α_i : i ∉ J}`;
`A_s = {u_(s-1) α_i}` for `1 ≤ s ≤ h`, `i ∈ J` for odd `s`, `i ∉ J` for even `s`; `A_(h+1) = {-α_j : j ∈ J}`, where
`-α_j` has the index `j*`, the opposite node of `j`. -/
def InSlice (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ) : Prop :=
  (s = 0 ∧ ¬ InJ Q F i ∧ b = -simpleRoot i) ∨
  (1 ≤ s ∧ s ≤ Q.chi.order ∧ (InJ Q F i ↔ s % 2 = 1) ∧ b = grp Q (uw Q F (s - 1)) (simpleRoot i)) ∨
  (s = Q.chi.order + 1 ∧ ∃ j, InJ Q F j ∧ b = -simpleRoot j ∧ i = F16.opp Q.cs Set.univ j)

end RSIDE

namespace SLC

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- 1.1: the sets `Inv(x_s)` increase up to all positive roots, and every label lies in exactly one slice, with one index;
the slices `1, ..., h` hold exactly the positive roots. -/
def SLC_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ s t g, s ≤ t → t ≤ Q.chi.order → InInv Q (xw Q F s) g → InInv Q (xw Q F t) g) ∧
    (∀ g, IsPosRoot Q g → InInv Q (xw Q F Q.chi.order) g) ∧
    (∀ b, b ∈ aPos Q.cs ↔ ∃ s i, InSlice Q F s i b) ∧
    (∀ b, IsPosRoot Q b ↔ ∃ s i, 1 ≤ s ∧ s ≤ Q.chi.order ∧ InSlice Q F s i b) ∧
    (∀ b s i t k, InSlice Q F s i b → InSlice Q F t k b → s = t ∧ i = k)

/-- 1.2: `λ_b = ε x_s ω_i = ε x_(s-1) ω_i` for `b` in the slice `s ≤ h` with the index `i`, and `λ_b = ε x_h ω_i` in the slice
`h + 1`. The frame's `omegaV i` is `2 ω_i`. -/
def SLC_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ), InSlice Q F s i b →
    (s ≤ Q.chi.order → lam Q b = (epsJ F / 2) • grp Q (xw Q F s) (omegaV Q i)) ∧
    (1 ≤ s → lam Q b = (epsJ F / 2) • grp Q (xw Q F (s - 1)) (omegaV Q i))

/-- 1.3: (a) `u_k w_0 = x_(h-k)`; (b) `F` maps the slice `s` to the slice `h - s`, index `i` to `i*`; (c) `F'` maps the slice `s` to
the slice `h + 2 - s`, index `i` to `i*`. On these slices `F` is `c_J'` and `F'` is `c_J`. -/
def SLC_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ k, k ≤ Q.chi.order → uw Q F k * F16.longest Q.cs Set.univ = xw Q F (Q.chi.order - k)) ∧
    (∀ s i b, s ≤ Q.chi.order → InSlice Q F s i b →
      InSlice Q F (Q.chi.order - s) (F16.opp Q.cs Set.univ i) (cKb Q F b)) ∧
    (∀ s i b, 1 ≤ s → InSlice Q F s i b →
      InSlice Q F (Q.chi.order + 2 - s) (F16.opp Q.cs Set.univ i) (grp Q (Q.chi.prod (HXU06.jcol F)) b))

/-- 1.4 (signs): for `b` in the slice `s ≤ h` and a positive root `g`, `ε (g, λ_b) ≤ 0` if `g ∈ Inv(x_s)`, else `≥ 0`; for
`b = -α_j`, `j ∈ J`, always `≤ 0`. -/
def SLC_D : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b g : Q.B →₀ ℝ), InSlice Q F s i b → IsPosRoot Q g →
    (s ≤ Q.chi.order → (InInv Q (xw Q F s) g → epsJ F * bf Q g (lam Q b) ≤ 0) ∧
      (¬ InInv Q (xw Q F s) g → 0 ≤ epsJ F * bf Q g (lam Q b))) ∧
    (s = Q.chi.order + 1 → epsJ F * bf Q g (lam Q b) ≤ 0)

def UNIT_SLC : Prop := SLC_A ∧ SLC_B ∧ SLC_C ∧ SLC_D

end SLC

namespace RSD

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Both labels of a non-N atom `{b, F b}` are positive roots. -/
def RSD_0 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (b : Q.B →₀ ℝ), b ∈ aPos Q.cs → (∀ j, InJ Q F j → b ≠ -simpleRoot j) →
    ({b, cKb Q F b} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi → IsPosRoot Q b ∧ IsPosRoot Q (cKb Q F b)

def RSD_1 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (b g : Q.B →₀ ℝ), IsPosRoot Q b → IsPosRoot Q (cKb Q F b) → IsPosRoot Q g →
    bf Q g (Pv Q F b) = 0 →
      (InInv Q (xw Q F (Q.chi.order / 2)) g → epsJ F * bf Q g (Mv Q F b) ≤ 0) ∧
      (¬ InInv Q (xw Q F (Q.chi.order / 2)) g → 0 ≤ epsJ F * bf Q g (Mv Q F b))

/-- `Φ_G`: the roots orthogonal to `q`. -/
def PhiG (Q : CoxFactor) (q : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {g | g ∈ roots Q.cs ∧ bf Q g q = 0}

def Dq (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {v | v ∈ Submodule.span ℝ (PhiG Q q) ∧ ∀ g ∈ PhiG Q q, IsPosRoot Q g →
    (InInv Q (xw Q F (Q.chi.order / 2)) g → epsJ F * bf Q g v ≤ 0) ∧
    (¬ InInv Q (xw Q F (Q.chi.order / 2)) g → 0 ≤ epsJ F * bf Q g v)}

/-- for `q` orthogonal to all `α_j`, `j ∈ J`, the set `D_q` is the closed chamber of `Φ_G` in its span that
contains a vector `y` on no hyperplane of `Φ_G`; it contains every `M_e` with `P_e` orthogonal to `Φ_G`; and
`ε (α_j, v) ≥ 0` on it for `j ∈ J`. -/
def RSD_2 : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), (∀ j, InJ Q F j → bf Q (simpleRoot j) q = 0) →
    (∃ y ∈ Submodule.span ℝ (PhiG Q q), (∀ g ∈ PhiG Q q, bf Q g y ≠ 0) ∧
      Dq Q F q = {v | v ∈ Submodule.span ℝ (PhiG Q q) ∧ ∀ g ∈ PhiG Q q, 0 < bf Q g y → 0 ≤ bf Q g v}) ∧
    (∀ b, IsPosRoot Q b → IsPosRoot Q (cKb Q F b) → (∀ g ∈ PhiG Q q, bf Q g (Pv Q F b) = 0) → Mv Q F b ∈ Dq Q F q) ∧
    (∀ v ∈ Dq Q F q, ∀ j, InJ Q F j → 0 ≤ epsJ F * bf Q (simpleRoot j) v)

def UNIT_RSD : Prop := SLC.UNIT_SLC → RSD_0 ∧ RSD_1 ∧ RSD_2

end RSD

namespace WAL

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- every positive root of the plane is a nonnegative combination. -/
def BasicPair (Q : CoxFactor) (p p' : Q.B →₀ ℝ) : Prop :=
  IsPosRoot Q p ∧ IsPosRoot Q p' ∧ p ≠ p' ∧
    ∀ r, IsPosRoot Q r → r ∈ Submodule.span ℝ ({p, p'} : Set (Q.B →₀ ℝ)) → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ r = a • p + b • p'

/-- `g` is non-basic in the plane with the basic roots `p, p'`, and `p` is inverted at an earlier class of the word `x_h` than `p'`. -/
def NonBasic (Q : CoxFactor) (F : F16.Refl) (g p p' : Q.B →₀ ℝ) : Prop :=
  BasicPair Q p p' ∧ (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ g = a • p + b • p') ∧
    ∃ s, s ≤ Q.chi.order ∧ InInv Q (xw Q F s) p ∧ ¬ InInv Q (xw Q F s) p'

/-- `Σ_g` (4.1), in the function space that carries the fan. -/
def Wall (Q : CoxFactor) (F : F16.Refl) (g : Q.B →₀ ℝ) : Set (Q.B → ℝ) :=
  {y | HXU06.rootForm Q g y = 0 ∧ ∀ p p', NonBasic Q F g p p' → epsJ F * HXU06.rootForm Q p y ≤ 0}

/-- The point `Σ t_a λ_a` of the cone of the labels `S`. -/
noncomputable def pt (Q : CoxFactor) (S : Finset (Q.B →₀ ℝ)) (t : (Q.B →₀ ℝ) → ℝ) : Q.B → ℝ :=
  ⇑(∑ a ∈ S, t a • lam Q a)

/-- `g` is orthogonal to the vectors `λ_a`, `a ∈ S` (`g ∈ Φ_S` for a root `g`). -/
def Perp (Q : CoxFactor) (S : Finset (Q.B →₀ ℝ)) (g : Q.B →₀ ℝ) : Prop := ∀ a ∈ S, bf Q g (lam Q a) = 0

/-- 4.2: the union of the cones of the fan inside the hyperplane of `g` is `Σ_g`; and for `x` in the relative interior of the cone of
`λ_S`, `g` is orthogonal to `λ_S` iff `x ∈ Σ_g`. -/
def WAL_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (g : Q.B →₀ ℝ), IsPosRoot Q g →
    HXU06.SigmaT Q g = Wall Q F g ∧
    ∀ S ∈ gammaC Q.chi, ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ S, 0 < t a) → (Perp Q S g ↔ pt Q S t ∈ Wall Q F g)

/-- 4.3 (local form) at a point `x0` of the relative interior of the cone of `λ_S`, for a positive root `g ∈ Φ_S`. -/
def WAL_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (g : Q.B →₀ ℝ), IsPosRoot Q g →
    ∀ S ∈ gammaC Q.chi, ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ S, 0 < t a) → Perp Q S g →
      (∀ p p', NonBasic Q F g p p' → HXU06.rootForm Q p (pt Q S t) = 0 → Perp Q S p ∧ Perp Q S p') ∧
      (∀ᶠ y in nhds (pt Q S t), y ∈ Wall Q F g ↔ HXU06.rootForm Q g y = 0 ∧
        ∀ p p', NonBasic Q F g p p' → Perp Q S p → Perp Q S p' → epsJ F * HXU06.rootForm Q p y ≤ 0) ∧
      ((∀ p p' : Q.B →₀ ℝ, IsPosRoot Q p → IsPosRoot Q p' → Perp Q S p → Perp Q S p' →
          ∀ a b : ℝ, 0 < a → 0 < b → p ≠ p' → g ≠ a • p + b • p') →
        ∀ᶠ y in nhds (pt Q S t), HXU06.rootForm Q g y = 0 → y ∈ Wall Q F g)

def UNIT_WAL : Prop := SLC.UNIT_SLC → HXU06.CF91 → WAL_A ∧ WAL_B

end WAL

namespace FRC

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `C_0 = {ε (Σ_J x_j α_j)/2 : x_j ≥ 0}`. -/
def C0v (Q : CoxFactor) (F : F16.Refl) : Set (Q.B →₀ ℝ) :=
  {v | ∃ x : Q.B → ℝ, (∀ j, 0 ≤ x j) ∧ (∀ j, ¬ InJ Q F j → x j = 0) ∧ v = (epsJ F / 2) • ∑ j, x j • simpleRoot j}

/-- `T` is an `F`-stable face of labels that are positive roots (a face of non-N atoms), and `v` is in the relative interior of the
cone of the `λ_a`, `a ∈ T`. -/
def Cell (Q : CoxFactor) (F : F16.Refl) (T : Finset (Q.B →₀ ℝ)) (v : Q.B →₀ ℝ) : Prop :=
  HXU06.IsOmFace Q F T ∧ ∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) ∧ v = ∑ a ∈ T, t a • lam Q a

/-- The root `g` is orthogonal to the `λ_a`, `a ∈ T`. -/
def PerpT (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (g : Q.B →₀ ℝ) : Prop := ∀ a ∈ T, bf Q g (lam Q a) = 0

/-- `q_J = 0`. -/
def QJ0 (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) : Prop := ∀ j, InJ Q F j → bf Q (simpleRoot j) q = 0

/-- its fixed vectors are exactly the vectors orthogonal to `Φ_G`. -/
def Ell (Q : CoxFactor) (q : Q.B →₀ ℝ) (w : Q.G) : Prop := ∀ x, grp Q w x = x ↔ ∀ g ∈ RSD.PhiG Q q, bf Q g x = 0

/-- `w M_e = -M_e` and `w P_e = P_e` for all its atoms. -/
def RealAt (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (T : Finset (Q.B →₀ ℝ)) : Prop :=
  ∀ a ∈ T, grp Q w (Mv Q F a) = -Mv Q F a ∧ grp Q w (Pv Q F a) = Pv Q F a

/-- The smallest face of `D_q` that contains `v`. -/
def FaceD (Q : CoxFactor) (F : F16.Refl) (q v : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {x | x ∈ RSD.Dq Q F q ∧ ∀ g ∈ RSD.PhiG Q q, bf Q g v = 0 → bf Q g x = 0}

/-- 3.1: every `v ∈ C_0` has exactly one face `S(v)` of non-N atoms with `v` in the relative interior of its cone; it is the smallest
cone of the fan that contains `v`; and `v` is a positive combination of the `M_e`. Conversely the positive combinations of
the `M_e` of a face of non-N atoms lie in `C_0`, with this face. -/
def FRC_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ v ∈ C0v Q F, (∃! T, Cell Q F T v) ∧ ∀ T, Cell Q F T v →
      (∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) ∧ v = ∑ a ∈ T, t a • Mv Q F a) ∧
      ∀ S ∈ gammaC Q.chi, (∃ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ S, 0 ≤ t a) ∧ v = ∑ a ∈ S, t a • lam Q a) → T ⊆ S) ∧
    ∀ T, HXU06.IsOmFace Q F T → ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) →
      ∑ a ∈ T, t a • Mv Q F a ∈ C0v Q F ∧ Cell Q F T (∑ a ∈ T, t a • Mv Q F a)

/-- 2.3: for `v ∈ C_0` with `w v = -v`, `w` elliptic: `S(v)` is realised by `w` iff all `P_e` are orthogonal to `Φ_G`; and then the roots of
`Φ_G` orthogonal to `v` are orthogonal to all `λ_a`, `a ∈ S(v)`. -/
def FRC_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G), QJ0 Q F q → Ell Q q w →
    ∀ v ∈ C0v Q F, grp Q w v = -v → ∀ T, Cell Q F T v →
      (RealAt Q F w T ↔ ∀ a ∈ T, ∀ g ∈ RSD.PhiG Q q, bf Q g (Pv Q F a) = 0) ∧
      (RealAt Q F w T → ∀ g ∈ RSD.PhiG Q q, bf Q g v = 0 → PerpT Q T g)

/-- for a nonempty realised face and `v` in the relative interior of the cone of its `M_e`, the smallest face `A'` of
`D_q` that contains `v` satisfies `w A' = -A'`, and every `x ∈ A'` with `w x = -x` lies in `C_0`. -/
def FRC_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G), QJ0 Q F q → Ell Q q w →
    ∀ T, HXU06.IsOmFace Q F T → T.Nonempty → RealAt Q F w T →
      ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → ∀ v, v = ∑ a ∈ T, t a • Mv Q F a →
        v ∈ RSD.Dq Q F q ∧ (∀ x, x ∈ FaceD Q F q v ↔ -grp Q w x ∈ FaceD Q F q v) ∧
        ∀ x ∈ FaceD Q F q v, grp Q w x = -x → x ∈ C0v Q F

def UNIT_FRC : Prop := RSD.RSD_1 → RSD.RSD_2 → FRC_A ∧ FRC_B ∧ FRC_C

end FRC

namespace REA

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The face `T` is new for `q`: no root of `N(q)` is orthogonal to its `λ_a`. -/
def NewT (Q : CoxFactor) (q : Q.B →₀ ℝ) (T : Finset (Q.B →₀ ℝ)) : Prop := ∀ g ∈ HXU06.Nq Q q, ¬ FRC.PerpT Q T g

/-- The points `v` of `K` whose face `S(v)` is new (points are written as functions, where the topology is). -/
def NewIn (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (K : Set (Q.B → ℝ)) : Set (Q.B → ℝ) :=
  {y | y ∈ K ∧ ∀ (v : Q.B →₀ ℝ) (T : Finset (Q.B →₀ ℝ)), ⇑v = y → FRC.Cell Q F T v → NewT Q q T}

/-- `K` a set of vectors `v` of `D_q` in `C_0` with `w v = -v` (for example the cone `K_A` of a chart cone), `X` a connected
component of its new points. If `S(v)` is realised by `w` for one `v ∈ X`, then for all `v ∈ X`. -/
def REA_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (w : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q w →
    ∀ K : Set (Q.B → ℝ), (∀ v : Q.B →₀ ℝ, ⇑v ∈ K → v ∈ RSD.Dq Q F q ∧ v ∈ FRC.C0v Q F ∧ grp Q w v = -v) →
      ∀ y0 ∈ NewIn Q F q K, ∀ (v0 : Q.B →₀ ℝ) (T0 : Finset (Q.B →₀ ℝ)), ⇑v0 = y0 → FRC.Cell Q F T0 v0 → FRC.RealAt Q F w T0 →
        ∀ y ∈ connectedComponentIn (NewIn Q F q K) y0, ∀ (v : Q.B →₀ ℝ) (T : Finset (Q.B →₀ ℝ)),
          ⇑v = y → FRC.Cell Q F T v → FRC.RealAt Q F w T

/-- 5.2, the cells: `g0` elliptic, `h, h'` in the stabiliser `G` of `q`, `T` realised at `h` (by `h⁻¹ g0 h`) and `T'` at `h'`. If the lifted cells
`h (cone of the M_e)` have a common relative interior point, then `T = T'` and `h M_e = h' M_e` for all atoms. -/
def REA_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 h h' : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q g0 →
    grp Q h q = q → grp Q h' q = q →
      ∀ T T' : Finset (Q.B →₀ ℝ), HXU06.IsOmFace Q F T → HXU06.IsOmFace Q F T' →
        FRC.RealAt Q F (h⁻¹ * g0 * h) T → FRC.RealAt Q F (h'⁻¹ * g0 * h') T' →
          ∀ t t' : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → (∀ a ∈ T', 0 < t' a) →
            grp Q h (∑ a ∈ T, t a • Mv Q F a) = grp Q h' (∑ a ∈ T', t' a • Mv Q F a) →
              T = T' ∧ ∀ a ∈ T, grp Q h (Mv Q F a) = grp Q h' (Mv Q F a)

/-- 5.2, simplicial: the vectors `M_e` of the atoms `e` of a face are different for different atoms and linearly independent. -/
def REA_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (T : Finset (Q.B →₀ ℝ)), HXU06.IsOmFace Q F T →
    (∀ a ∈ T, ∀ b ∈ T, Mv Q F a = Mv Q F b → b = a ∨ b = cKb Q F a) ∧
    LinearIndepOn ℝ id (Mv Q F '' (↑T : Set (Q.B →₀ ℝ)))

def UNIT_REA : Prop :=
  RSD.RSD_1 → RSD.RSD_2 → WAL.WAL_A → WAL.WAL_B → FRC.FRC_A → FRC.FRC_B → FRC.FRC_C → REA_A ∧ REA_B ∧ REA_C

end REA

namespace CVX

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- for every vector `q`, every connected component of the complement of the union `O` of the cones of the
fan that lie in the hyperplane of some root of `N(q)` is open and convex. -/
def CVX_A : Prop :=
  ∀ (Q : CoxFactor) (q : Q.B →₀ ℝ), ∀ y ∉ HXU06.ZN Q (HXU06.Nq Q q),
    IsOpen (connectedComponentIn (HXU06.ZN Q (HXU06.Nq Q q))ᶜ y) ∧
    Convex ℝ (connectedComponentIn (HXU06.ZN Q (HXU06.Nq Q q))ᶜ y)

def UNIT_CVX : Prop := HXU06.CF91 → CVX_A

end CVX

namespace LOW

open F1 F16 F18 HXT486 HXRF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `q_J = 0`. -/
def QJ0 (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) : Prop :=
  ∀ j, InJ Q F j → bf Q (simpleRoot j) q = 0

open Classical in
/-- `v^Z`: the coordinates in `Z` are put to `0`. -/
noncomputable def lower (Q : CoxFactor) (F : F16.Refl) (Z : Set {j : Q.B // InJ Q F j}) (x : HXU06.EJ Q F) : HXU06.EJ Q F :=
  fun j => if j ∈ Z then 0 else x j

/-- The points of the face `x_j = 0`, `j ∉ T`, of `C_0` whose face `S(v)` is new, in the coordinates `x_j`. -/
def NewOn (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (T : Set {j : Q.B // InJ Q F j}) : Set (HXU06.EJ Q F) :=
  {x | x ∈ HXU06.Nplus Q F q ∧ ∀ j, j ∉ T → x j = 0}

/-- 7.1 on every face of `C_0` (the face with all coordinates, `T = univ`, is 7.1 itself): `q_J = 0`, `N(q)` not empty, `X` a connected
component of the new points of the face, `Z` a set of coordinates each of which vanishes at some point of `X`.  Then
`x^Z ∈ X` for every `x ∈ X`. -/
def LOW_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), QJ0 Q F q → (HXU06.Nq Q q).Nonempty →
    ∀ (T : Set {j : Q.B // InJ Q F j}), ∀ a ∈ NewOn Q F q T,
      (∀ Z : Set {j : Q.B // InJ Q F j}, (∀ j ∈ Z, ∃ y ∈ connectedComponentIn (NewOn Q F q T) a, y j = 0) →
        ∀ x ∈ connectedComponentIn (NewOn Q F q T) a, lower Q F Z x ∈ connectedComponentIn (NewOn Q F q T) a) ∧
      (∃ x ∈ connectedComponentIn (NewOn Q F q T) a, ∀ j, (∃ y ∈ connectedComponentIn (NewOn Q F q T) a, y j = 0) → x j = 0) ∧
      ∃ j, ∀ y ∈ connectedComponentIn (NewOn Q F q T) a, y j ≠ 0

def LOW_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), (HXU06.Nq Q q).Nonempty →
    ∀ (T : Set {j : Q.B // InJ Q F j}), ∀ a ∈ NewOn Q F q T, Convex ℝ (connectedComponentIn (NewOn Q F q T) a)

def UNIT_LOW : Prop := HXU06.CF91 → LOW_A ∧ LOW_B

end LOW

namespace CHT

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `E = Fix(-g0)`. -/
def InE (Q : CoxFactor) (g0 : Q.G) (x : Q.B →₀ ℝ) : Prop := grp Q g0 x = -x

/-- `d` is a regular vector of `E`: in `E`, and on no hyperplane of `Φ_G` that does not contain `E`. -/
def RegE (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G) (d : Q.B →₀ ℝ) : Prop :=
  InE Q g0 d ∧ ∀ g ∈ RSD.PhiG Q q, (∃ x, InE Q g0 x ∧ bf Q g x ≠ 0) → bf Q g d ≠ 0

/-- The closed chamber of the arrangement in `E` that contains the regular vector `d`. -/
def ChE (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G) (d : Q.B →₀ ℝ) : Set (Q.B →₀ ℝ) :=
  {x | InE Q g0 x ∧ ∀ g ∈ RSD.PhiG Q q, 0 < bf Q g d → 0 ≤ bf Q g x}

/-- The face of the Coxeter fan of `Φ_G` with `d` in its relative interior lies in `E`: every vector of `span Φ_G` orthogonal to the roots of
`Φ_G` orthogonal to `d` is in `E`. -/
def CHT_A : Prop :=
  ∀ (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.Ell Q q g0 → ∀ d, RegE Q q g0 d →
    ∀ x ∈ Submodule.span ℝ (RSD.PhiG Q q), (∀ g ∈ RSD.PhiG Q q, bf Q g d = 0 → bf Q g x = 0) → InE Q g0 x

/-- The chart map: each chamber of `E` is carried into `D_q` by one element of `G`, and `D_q` meets each orbit of `G` at most once. -/
def CHT_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q g0 →
    (∀ d, RegE Q q g0 d → ∃ h : Q.G, grp Q h q = q ∧ ∀ x ∈ ChE Q q g0 d, grp Q h⁻¹ x ∈ RSD.Dq Q F q) ∧
    ∀ (h : Q.G) (x : Q.B →₀ ℝ), grp Q h q = q → x ∈ RSD.Dq Q F q → grp Q h x ∈ RSD.Dq Q F q → grp Q h x = x

/-- `r` is the family of the rays of the chamber of `d`: linearly independent, and the chamber is its set of nonnegative combinations. -/
def IsRays (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G) (d : Q.B →₀ ℝ) (k : ℕ) (r : Fin k → (Q.B →₀ ℝ)) : Prop :=
  LinearIndependent ℝ r ∧ ChE Q q g0 d = {x | ∃ t : Fin k → ℝ, (∀ i, 0 ≤ t i) ∧ x = ∑ i, t i • r i}

/-- The chambers of `E` are simplicial; and the part of a chamber over `C_0` is the face on its chart rays (the rays whose point in `D_q` is in
`C_0`). -/
def CHT_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q g0 → ∀ d, RegE Q q g0 d →
    (∃ k r, IsRays Q q g0 d k r) ∧
    ∀ k r, IsRays Q q g0 d k r → ∀ h : Q.G, grp Q h q = q → (∀ x ∈ ChE Q q g0 d, grp Q h⁻¹ x ∈ RSD.Dq Q F q) →
      ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) →
        (grp Q h⁻¹ (∑ i, t i • r i) ∈ FRC.C0v Q F ↔ ∀ i, 0 < t i → grp Q h⁻¹ (r i) ∈ FRC.C0v Q F)

/-- `d` gives the chamber nearest to the base chamber of `b0` among those that contain `y`: `y` is in the chamber of `d`, and no hyperplane
through `y` separates `d` from `b0`. -/
def Near (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G) (b0 y d : Q.B →₀ ℝ) : Prop :=
  RegE Q q g0 d ∧ y ∈ ChE Q q g0 d ∧ ∀ g ∈ RSD.PhiG Q q, bf Q g y = 0 → 0 ≤ bf Q g d * bf Q g b0

/-- The number of root hyperplanes that separate `d` from `b0`. -/
noncomputable def sep (Q : CoxFactor) (q b0 d : Q.B →₀ ℝ) : ℕ :=
  {s : Set (Q.B →₀ ℝ) | ∃ g ∈ RSD.PhiG Q q, 0 < bf Q g d ∧ bf Q g b0 < 0 ∧ s = {x | bf Q g x = 0}}.ncard

/-- Every `y ∈ E` has exactly one nearest chamber; every other chamber that contains `y` is strictly farther from the base. -/
def CHT_D : Prop :=
  ∀ (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G) (b0 : Q.B →₀ ℝ), FRC.Ell Q q g0 → RegE Q q g0 b0 → ∀ y, InE Q g0 y →
    (∃ d, Near Q q g0 b0 y d) ∧
    ∀ d, Near Q q g0 b0 y d → ∀ d', RegE Q q g0 d' → y ∈ ChE Q q g0 d' →
      ChE Q q g0 d' = ChE Q q g0 d ∨ sep Q q b0 d < sep Q q b0 d'

/-- Descent walls: the wall of the chamber of `d` opposite to the ray `r i` is a descent wall if it separates `d` from `b0`. `d` is nearest for
`y` iff `y` has a positive coefficient at every ray opposite to a descent wall. -/
def CHT_E : Prop :=
  ∀ (Q : CoxFactor) (q : Q.B →₀ ℝ) (g0 : Q.G) (b0 d : Q.B →₀ ℝ), FRC.Ell Q q g0 → RegE Q q g0 b0 → RegE Q q g0 d →
    ∀ k r, IsRays Q q g0 d k r → ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) →
      (Near Q q g0 b0 (∑ i, t i • r i) d ↔
        ∀ i, (∃ g ∈ RSD.PhiG Q q, 0 < bf Q g (r i) ∧ (∀ j, j ≠ i → bf Q g (r j) = 0) ∧ bf Q g b0 < 0) → 0 < t i)

/-- `h ∈ G`, and `h⁻¹` carries the chamber into `D_q`. -/
def Frame (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G) (d : Q.B →₀ ℝ) (h : Q.G) : Prop :=
  grp Q h q = q ∧ ∀ x ∈ ChE Q q g0 d, grp Q h⁻¹ x ∈ RSD.Dq Q F q

/-- its point in `D_q` is in `C_0`. -/
def ChartRay (Q : CoxFactor) (F : F16.Refl) (h : Q.G) (k : ℕ) (r : Fin k → (Q.B →₀ ℝ)) (i : Fin k) : Prop :=
  grp Q h⁻¹ (r i) ∈ FRC.C0v Q F

/-- it separates the chamber from `b0`. -/
def Desc (Q : CoxFactor) (q b0 : Q.B →₀ ℝ) (k : ℕ) (r : Fin k → (Q.B →₀ ℝ)) (i : Fin k) : Prop :=
  ∃ g ∈ RSD.PhiG Q q, 0 < bf Q g (r i) ∧ (∀ j, j ≠ i → bf Q g (r j) = 0) ∧ bf Q g b0 < 0

/-- so each ray of the chamber goes to an extreme ray of `D_q` (one fundamental weight
of `Φ_G`). -/
def CHT_S : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q g0 → ∀ d, RegE Q q g0 d →
    ∀ h, Frame Q F q g0 d h →
      (∀ x ∈ RSD.Dq Q F q, ∀ y ∈ RSD.Dq Q F q, grp Q h (x + y) ∈ ChE Q q g0 d → grp Q h x ∈ ChE Q q g0 d ∧ grp Q h y ∈ ChE Q q g0 d) ∧
      ∀ k r, IsRays Q q g0 d k r → ∀ i, ∀ x ∈ RSD.Dq Q F q, ∀ y ∈ RSD.Dq Q F q, x + y = grp Q h⁻¹ (r i) →
        ∃ c : ℝ, 0 ≤ c ∧ x = c • grp Q h⁻¹ (r i)

/-- A lifted cell that meets a chamber in a relative interior point lies in the chamber, and it is the same lifted cell in a frame of the
chamber: `T` realised at `h'`, `h` a frame of `d`, then `T` is realised at `h`, `h M_a = h' M_a`, and these vectors are in the chamber. -/
def CHT_F : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q g0 → ∀ d, RegE Q q g0 d →
    ∀ h, Frame Q F q g0 d h → ∀ h' : Q.G, grp Q h' q = q →
      ∀ T, HXU06.IsOmFace Q F T → FRC.RealAt Q F (h'⁻¹ * g0 * h') T →
        ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → grp Q h' (∑ a ∈ T, t a • Mv Q F a) ∈ ChE Q q g0 d →
          FRC.RealAt Q F (h⁻¹ * g0 * h) T ∧
          ∀ a ∈ T, grp Q h (Mv Q F a) = grp Q h' (Mv Q F a) ∧ grp Q h (Mv Q F a) ∈ ChE Q q g0 d

/-- The nearest chamber of a cell does not depend on the point of its relative interior. -/
def CHT_N : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q g0 → ∀ b0, RegE Q q g0 b0 →
    ∀ h' : Q.G, grp Q h' q = q → ∀ T, HXU06.IsOmFace Q F T → FRC.RealAt Q F (h'⁻¹ * g0 * h') T →
      ∀ t t' : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → (∀ a ∈ T, 0 < t' a) → ∀ d,
        Near Q q g0 b0 (grp Q h' (∑ a ∈ T, t a • Mv Q F a)) d → Near Q q g0 b0 (grp Q h' (∑ a ∈ T, t' a • Mv Q F a)) d

/-- Step (3a). `y` a relative interior point of a lifted cell, in the chamber of `d`, with the coefficients `s` at the rays. (1) `y` is in the cone
`C(D)` of the chart rays. (2) If `d` is nearest for `y`, every ray opposite to a descent wall is a chart ray. -/
def CHT_G : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → FRC.Ell Q q g0 →
    ∀ b0 d, RegE Q q g0 b0 → RegE Q q g0 d → ∀ h, Frame Q F q g0 d h → ∀ k r, IsRays Q q g0 d k r →
      ∀ h' : Q.G, grp Q h' q = q → ∀ T, HXU06.IsOmFace Q F T → FRC.RealAt Q F (h'⁻¹ * g0 * h') T →
        ∀ t : (Q.B →₀ ℝ) → ℝ, (∀ a ∈ T, 0 < t a) → ∀ y, y = grp Q h' (∑ a ∈ T, t a • Mv Q F a) →
          ∀ s : Fin k → ℝ, (∀ i, 0 ≤ s i) → y = ∑ i, s i • r i →
            (∀ i, 0 < s i → ChartRay Q F h k r i) ∧
            (Near Q q g0 b0 y d → ∀ i, Desc Q q b0 k r i → ChartRay Q F h k r i) ∧
            ((∀ i, Desc Q q b0 k r i → ChartRay Q F h k r i) →
              (Near Q q g0 b0 y d ↔ ∀ i, ChartRay Q F h k r i → Desc Q q b0 k r i → 0 < s i))

/-- The middle slice (`m = ⌊h/2⌋`): a point `v` of `D_q` whose negative is in its orbit under `G` lies in `C_0` iff it is orthogonal to all roots
of `Φ_G` that are inverted by `x_m` and not by `x_(h-1-m)` (for even `h` the roots of the slice `m` of the word `x`, for odd `h` none). With `v` the
point of a ray this says which rays are chart rays. -/
def CHT_R : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ), FRC.QJ0 Q F q → ∀ v ∈ RSD.Dq Q F q, (∃ g : Q.G, grp Q g q = q ∧ grp Q g v = -v) →
    (v ∈ FRC.C0v Q F ↔ ∀ g ∈ RSD.PhiG Q q, IsPosRoot Q g → InInv Q (xw Q F (Q.chi.order / 2)) g →
      ¬ InInv Q (xw Q F (Q.chi.order - 1 - Q.chi.order / 2)) g → bf Q g v = 0)

end CHT

namespace CHT

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The cone `K = h⁻¹ C(D)` over the chamber of `d` in the frame `h`: the points of `h⁻¹ D` in `C_0` (as functions, where the topology is). -/
def KD (Q : CoxFactor) (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G) (d : Q.B →₀ ℝ) (h : Q.G) : Set (Q.B → ℝ) :=
  {y | ∃ v : Q.B →₀ ℝ, ⇑v = y ∧ grp Q h v ∈ ChE Q q g0 d ∧ v ∈ FRC.C0v Q F}

/-- The point `y` of `h⁻¹ D` lies on the wall opposite to the ray `r i`: its coefficient at `h⁻¹ (r i)` is `0`. -/
def OnWall (Q : CoxFactor) (h : Q.G) (k : ℕ) (r : Fin k → (Q.B →₀ ℝ)) (i : Fin k) (y : Q.B → ℝ) : Prop :=
  ∃ s : Fin k → ℝ, s i = 0 ∧ y = ⇑(grp Q h⁻¹ (∑ j, s j • r j))

/-- `q_J = 0`, `N(q)` not empty, `g0` elliptic, `d` a chamber of `E` with the frame `h` and the rays `r`, `X` a
connected component of the new points of `K = h⁻¹ C(D)` whose faces are realised at `h`. Then `X` has a point on all walls of `C(D)` that `X`
meets (the walls of `C(D)` are opposite to its chart rays). -/
def StarAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → (HXU06.Nq Q q).Nonempty → FRC.Ell Q q g0 →
    ∀ d, RegE Q q g0 d → ∀ h, Frame Q F q g0 d h → ∀ k r, IsRays Q q g0 d k r →
      ∀ (v0 : Q.B →₀ ℝ) (T0 : Finset (Q.B →₀ ℝ)), ⇑v0 ∈ KD Q F q g0 d h → FRC.Cell Q F T0 v0 → REA.NewT Q q T0 →
        FRC.RealAt Q F (h⁻¹ * g0 * h) T0 →
          ∃ p ∈ connectedComponentIn (REA.NewIn Q F q (KD Q F q g0 d h)) ⇑v0, ∀ i, ChartRay Q F h k r i →
            (∃ y ∈ connectedComponentIn (REA.NewIn Q F q (KD Q F q g0 d h)) ⇑v0, OnWall Q h k r i y) → OnWall Q h k r i p

/-- the same at the walls that are not descent walls for the base chamber of `b0`. -/
def StarUseAt (Q : CoxFactor) : Prop :=
  ∀ (F : F16.Refl) (q : Q.B →₀ ℝ) (g0 : Q.G), FRC.QJ0 Q F q → (HXU06.Nq Q q).Nonempty → FRC.Ell Q q g0 →
    ∀ b0 d, RegE Q q g0 b0 → RegE Q q g0 d → ∀ h, Frame Q F q g0 d h → ∀ k r, IsRays Q q g0 d k r →
      ∀ (v0 : Q.B →₀ ℝ) (T0 : Finset (Q.B →₀ ℝ)), ⇑v0 ∈ KD Q F q g0 d h → FRC.Cell Q F T0 v0 → REA.NewT Q q T0 →
        FRC.RealAt Q F (h⁻¹ * g0 * h) T0 →
          ∃ p ∈ connectedComponentIn (REA.NewIn Q F q (KD Q F q g0 d h)) ⇑v0, ∀ i, ChartRay Q F h k r i → ¬ Desc Q q b0 k r i →
            (∃ y ∈ connectedComponentIn (REA.NewIn Q F q (KD Q F q g0 d h)) ⇑v0, OnWall Q h k r i y) → OnWall Q h k r i p

end CHT

namespace CHA

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_CHA : Prop := RSD.RSD_2 → CHT.CHT_A ∧ CHT.CHT_B ∧ CHT.CHT_S

end CHA

namespace CHC

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_CHC : Prop := RSD.RSD_2 → CHT.CHT_A → CHT.CHT_B → CHT.CHT_C

end CHC

namespace CHE

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- the nearest chamber and the descent walls, no premise. -/
def UNIT_CHE : Prop := CHT.CHT_D ∧ CHT.CHT_E

end CHE

namespace CHF

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_CHF : Prop := RSD.RSD_2 → FRC.FRC_A → FRC.FRC_B → FRC.FRC_C → CHT.CHT_B → CHT.CHT_F ∧ CHT.CHT_N

end CHF

namespace CHG

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_CHG : Prop := FRC.FRC_A → CHT.CHT_C → CHT.CHT_E → CHT.CHT_F → CHT.CHT_G

end CHG

namespace CHR

open F1 F16 F18 HXT486 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def UNIT_CHR : Prop := SLC.UNIT_SLC → RSD.RSD_2 → CHT.CHT_B → CHT.CHT_R

end CHR
