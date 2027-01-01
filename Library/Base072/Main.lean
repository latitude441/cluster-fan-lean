/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base072.Basic
public import Library.Base072.Defs
public import Library.Base072.Points
public import Library.Base072.Par
public import Library.Base072.Rot
public import Library.Base072.Wit
public import Library.Base072.Time
public import Library.Base072.PosFace
public import Library.Base072.FullFace
public import Library.Base072.WitFace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F72

open F1 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prodOn_univ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    prodOn cs χ Finset.univ b = χ.prod b := by
  exact F72.Defs.prodOn_univ cs χ b

/-- `ρ_i ∈ lev χ 1` for `i` black and `ρ_i ∈ lev χ 2` for `i` white. -/
theorem rhoLev_mem_lev [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    rhoLev χ i ∈ lev χ (if χ.colour i = true then 1 else 2) := by
  exact F72.Defs.rhoLev_mem_lev cs χ i

end Defs

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for white i, T(-alpha_i)=w omega_i"; for finite `W` and every
bicolouring, (a) `R(-α_i) = ρ_i`; (b) `T ρ_i` is the coroot-dual weight `ω_i`: `B(α_j, T ρ_i) = δ_ij / 2`; (c) `T(-α_i) = -ω_i`
for `i` black and `T(-α_i) = c_w ω_i` for `i` white. -/
theorem point_ids [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    Rphi χ (-simpleRoot i) = rhoLev χ i ∧
      (∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (xv χ (rhoLev χ i)) = if j = i then 1 / 2 else 0) ∧
      xv χ (-simpleRoot i) =
        if χ.colour i = true then -xv χ (rhoLev χ i)
        else F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (rhoLev χ i)) := by
  exact F72.Points.point_ids cs χ i

theorem pair_identity [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (rhoLev χ i) (xv χ x) =
      -(1 / 2 : ℝ) * (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ x) i := by
  exact F72.Points.pair_identity cs χ i x

/-- for finite `W`, every bicolouring and
all vectors `u`, `v`, `B(u, T v) + B(T u, v) = B(u, v)`. -/
theorem form_xv_add [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u (xv χ v) + F16.CoxeterMatrix.geometricForm M (xv χ u) v =
      F16.CoxeterMatrix.geometricForm M u v := by
  exact F72.Points.form_xv_add cs χ u v

/-- for finite `W`, every bicolouring and every vector `r`, `B(r, T r) = (1/2) B(r, r)`. -/
theorem form_self_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M r (xv χ r) = (1 / 2 : ℝ) * F16.CoxeterMatrix.geometricForm M r r := by
  exact F72.Points.form_self_xv cs χ r

/-- for every `J`, `σ(c_J)` fixes `v` iff `v` is
orthogonal to every `α_j`, `j ∈ J` (`Fix(c_J) = V_J^⊥`; no finiteness needed). -/
theorem cox_on_fix (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) v = v ↔
      ∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  exact F72.Par.cox_on_fix cs χ J v

/-- for finite `W`, every `J` and every `r` supported
on `J` there is exactly one `x` supported on `J` with `x - σ(c_J) x = r`. -/
theorem exists_unique_xvOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B)
    (r : B →₀ ℝ) (hr : ∀ i, i ∉ J → r i = 0) :
    ∃! x : B →₀ ℝ, (∀ i, i ∉ J → x i = 0) ∧
      x - F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x = r := by
  exact F72.Par.exists_unique_xvOn cs χ J r hr

/-- for finite `W`, every `J`, and `x` supported on
`J` with `x - σ(c_J) x = r` (so `x = T_J r`), `B(α_i, T r) = B(α_i, x)` for every `i ∈ J`. -/
theorem t_par [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (r x : B →₀ ℝ)
    (hx : ∀ i, i ∉ J → x i = 0)
    (hxJ : x - F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x = r) :
    ∀ i ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ r) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) x := by
  exact F72.Par.t_par cs χ J r x hx hxJ

/--
for finite irreducible `W` and every bicolouring, `R` maps `Φ_{≥-1}` into itself, and on `Φ_{≥-1}` compatibility is
`R`-invariant and symmetric. -/
theorem compat_rot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, Rphi χ a ∈ aPos cs ∧ ∀ b ∈ aPos cs,
      (Compat χ a b ↔ Compat χ (Rphi χ a) (Rphi χ b)) ∧ (Compat χ a b ↔ Compat χ b a) := by
  exact F72.Rot.compat_rot cs hirr χ

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite irreducible `W` and every bicolouring, distinct compatible positive roots `a ∈ Π^(p)`,
`b ∈ Π^(q)` with `1 ≤ p ≤ q ≤ h` have `B(a, T b) = 0`. -/
theorem time_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (a b : B →₀ ℝ) (p q : ℕ) (ha : a ∈ positiveRoots cs) (hb : b ∈ positiveRoots cs) (hne : a ≠ b)
    (hab : Compat χ a b) (hba : Compat χ b a)
    (hpa : a ∈ lev χ p) (hqb : b ∈ lev χ q) (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ χ.order) :
    F16.CoxeterMatrix.geometricForm M a (xv χ b) = 0 := by
  exact F72.Time.time_orth cs hirr χ a b p q ha hb hne hab hba hpa hqb hp hpq hq

/-- for finite irreducible `W` and every bicolouring, the points `T a` of a face of `Γ`
made of positive roots are linearly independent. -/
theorem pos_face_indep [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hpos : ∀ r ∈ f, r ∈ positiveRoots cs) :
    LinearIndependent ℝ (fun a : f => xv χ (a : B →₀ ℝ)) := by
  exact F72.Time.pos_face_indep cs hirr χ f hf hpos

/--
z_J=t_(r_1)...t_(r_k)c_J fixes each T_J r_i ... Hence Fix_{V_J}(z_J)=span{T_J r_i}. On V, z_J fixes E_N pointwise"; for finite irreducible `W`, every bicolouring, every `J` and a list `l`
of distinct positive roots supported on `J`, forming a face of `Γ`, in non-decreasing level order (`1 ≤ p ≤ q ≤ h`), the
element `z_J = t_{l_0} ⋯ t_{l_{k-1}} c_J` has fixed space `V_J^⊥ ⊔ span {T r : r ∈ l}`, of dimension `|B| - |J| + k`. -/
theorem pos_face_fix_on [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (J : Finset B) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hsupp : ∀ r ∈ l, ∀ i, i ∉ J → r i = 0)
    (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1) =
      (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) ⊔
        Submodule.span ℝ (xv χ '' {r | r ∈ l}) ∧
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (prodOn cs χ J true * prodOn cs χ J false)) - 1)) =
      Fintype.card B - J.card + l.length := by
  exact F72.PosFace.pos_face_fix_on cs hirr χ J l hl hpos hsupp hface hord

/-- Carter's reflection length inequality forces fixed-space dimension
exactly k"; the case `J = univ` of pos_face_fix_on: `z = t_{l_0} ⋯ t_{l_{k-1}} c`
fixes every `T r`, `r ∈ l`, and its fixed space has dimension `k`. -/
theorem pos_face_fix [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (l : List (B →₀ ℝ)) (hl : l.Nodup)
    (hpos : ∀ r ∈ l, r ∈ positiveRoots cs) (hface : l.toFinset ∈ gammaC χ)
    (hord : l.Pairwise (fun a b => ∃ p q, 1 ≤ p ∧ p ≤ q ∧ q ≤ χ.order ∧ a ∈ lev χ p ∧ b ∈ lev χ q)) :
    (∀ r ∈ l, F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (χ.prod true * χ.prod false)) (xv χ r) = xv χ r) ∧
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs
        ((l.map (rootRefl cs)).prod * (χ.prod true * χ.prod false)) - 1)) = l.length := by
  exact F72.PosFace.pos_face_fix cs hirr χ l hl hpos hface hord

/-- Then
the points {T r:r in Q} are independent and their span is a parabolic fixed flat ... the original point span is
g^-1 Fix(z_J)=Fix(g^-1 z_J g)"; for finite irreducible `W`, every bicolouring and
every face `f` of `Γ`, the points `T a`, `a ∈ f`, are linearly independent and their span is the fixed space of some `z ∈ W`. -/
theorem full_face_fix [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) :
    LinearIndependent ℝ (fun a : f => xv χ (a : B →₀ ℝ)) ∧
      ∃ z : W, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs z - 1) =
        Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ))) := by
  exact F72.FullFace.full_face_fix cs hirr χ f hf

end CORE2

section Witness

/-- on `A₂` with node `0` black, `prodOn {0} true = s₀` and `prodOn {0} false = 1`. -/
theorem wit_prodOn_A2 :
    ∃ χ : Bicolouring (CoxeterMatrix.A 2).toCoxeterSystem, χ.colour 0 = true ∧
      prodOn (CoxeterMatrix.A 2).toCoxeterSystem χ {0} true = (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 ∧
      prodOn (CoxeterMatrix.A 2).toCoxeterSystem χ {0} false = 1 := by
  exact F72.Wit.wit_prodOn_A2

/-- on `A₂` with node `0` black, `ρ₀ = α₀` and `ρ₁ = s₀ α₁ = α₀ + α₁`. -/
theorem wit_rhoLev_A2 :
    ∃ χ : Bicolouring (CoxeterMatrix.A 2).toCoxeterSystem, χ.colour 0 = true ∧ χ.colour 1 = false ∧
      rhoLev χ 0 = simpleRoot 0 ∧ rhoLev χ 1 = simpleRoot 0 + simpleRoot 1 := by
  exact F72.Wit.wit_rhoLev_A2

/--
on `A₂` with node `0` black, `{α₀, α₀ + α₁}` is a face of `Γ` with `α₀ ∈ Π^(1)`, `α₀ + α₁ ∈ Π^(2)` and `2 ≤ h`. -/
theorem wit_face_A2 [Finite (CoxeterMatrix.A 2).Group] :
    ∃ χ : Bicolouring (CoxeterMatrix.A 2).toCoxeterSystem, χ.colour 0 = true ∧
      ({simpleRoot 0, simpleRoot 0 + simpleRoot 1} : Finset (Fin 2 →₀ ℝ)) ∈ gammaC χ ∧
      simpleRoot 0 ∈ lev χ 1 ∧ simpleRoot 0 + simpleRoot 1 ∈ lev χ 2 ∧ 2 ≤ χ.order := by
  exact F72.WitFace.wit_face_A2

end Witness

end F72
