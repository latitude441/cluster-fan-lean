/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared
public import Library.Base039.SxSign
public import Library.Base016.Main
public import Library.Base016.Opt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace KindEquivSR

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `x_a - σ(c) x_a = a`. -/
theorem xv_spec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (F16.Opt.one_sub_cox_bijective cs χ).2 a

/-- Uniqueness: a solution of `x - σ(c) x = a` is `x_a`. -/
theorem xv_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a x : B →₀ ℝ}
    (hx : x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) :
    x = xv χ a := by
  apply (F16.Opt.one_sub_cox_bijective cs χ).1.1
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  rw [hx, xv_spec cs χ a]

/-- `x_{-a} = -x_a`. -/
theorem xv_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (-a) = -xv χ a := by
  symm
  apply xv_unique cs χ
  have h := xv_spec cs χ a
  calc -xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (-xv χ a)
      = -(xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (xv χ a)) := by rw [map_neg]; abel
    _ = -a := by rw [h]

/-- `x_{c a} = σ(c) x_a`. -/
theorem xv_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  symm
  apply xv_unique cs χ
  rw [← map_sub, xv_spec cs χ a]

/-- `σ(c) x_a = x_a - a`. -/
theorem cox_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = xv χ a - a := by
  have h := xv_spec cs χ a
  rw [sub_eq_iff_eq_add] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h.symm

/-- `x_a ≠ 0` for `a ≠ 0`. -/
theorem xv_ne_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ≠ 0) : xv χ a ≠ 0 := by
  intro h0
  apply ha
  have h := xv_spec cs χ a
  rw [h0, map_zero, sub_zero] at h
  exact h.symm

/-- Every `a ∈ Φ_{≥-1}` is a root (`-α_i = σ(s_i) α_i`). -/
theorem mem_roots_of_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : a ∈ roots cs := by
  rcases (F16.mem_aPos cs a).1 ha with h | ⟨i, rfl⟩
  · exact h.1
  · exact ⟨cs.simple i, i, F16.Glue.geometricRepresentation_simple_simpleRoot cs i⟩

/-- `B(a, a) = 1` on roots. -/
theorem form_self_root (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ roots cs) :
    F16.CoxeterMatrix.geometricForm M a a = 1 := by
  obtain ⟨w, i, rfl⟩ := ha
  exact F16.Glue.geometricForm_root_self cs w i

/-- `B(a, x_a) = 1/2` on roots: with `X = x_a`, `a = X - c X`, `B(a, a) = 2 B(X, X) - 2 B(c X, X) = 2 B(a, X)`
(`B` symmetric and `c`-invariant). -/
theorem form_root_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ roots cs) : F16.CoxeterMatrix.geometricForm M a (xv χ a) = 1 / 2 := by
  have h1 := form_self_root cs ha
  have hX := xv_spec cs χ a
  generalize xv χ a = X at hX ⊢
  subst hX
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod true * χ.prod false) X X
  have hcomm := F16.Glue.geometricForm_comm (M := M) X
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) X)
  simp only [map_sub, LinearMap.sub_apply] at h1 ⊢
  linarith

/-- `t_a` is a root reflection of `a` (`Classical.epsilon_spec`). -/
theorem rootRefl_spec (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ roots cs) :
    IsRootReflection cs a (rootRefl cs a) := by
  obtain ⟨w, i, hwi⟩ := ha
  exact Classical.epsilon_spec ⟨w * cs.simple i * w⁻¹, w, i, hwi, rfl⟩

theorem rootRefl_apply (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ roots cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M a v) • a := by
  obtain ⟨w, i, hwi, ht⟩ := rootRefl_spec cs ha
  rw [ht, F16.Glue.geometricRepresentation_conj_apply, hwi]

/-- `t_a t_a = 1` on roots. -/
theorem rootRefl_mul_self (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ roots cs) :
    rootRefl cs a * rootRefl cs a = 1 := by
  obtain ⟨w, i, -, ht⟩ := rootRefl_spec cs ha
  rw [ht]
  calc w * cs.simple i * w⁻¹ * (w * cs.simple i * w⁻¹) = w * (cs.simple i * cs.simple i) * w⁻¹ := by
        group
    _ = 1 := by rw [cs.simple_mul_simple_self]; group

open Classical in
/-- `N(a)`: the number of levels `lev χ k`, `k < h = χ.order`, that contain `a`. -/
noncomputable def levCount [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  (List.range χ.order).countP (fun k => a ∈ lev χ k)

open Classical in
/-- The product of the first `n` level factors of `{a}` is `t_a ^ #{k < n : a ∈ lev χ k}`. -/
theorem prod_lvlFactor [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) (n : ℕ) :
    ((List.range n).map (lvlFactor χ a)).prod =
      rootRefl cs a ^ (List.range n).countP (fun k => a ∈ lev χ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.countP_append]
    by_cases h : a ∈ lev χ n
    · simp [F16.RkVertex.lvlFactor_of_mem χ a n h, h, pow_succ]
    · simp [F16.RkVertex.lvlFactor_of_not_mem χ a n h, h]

/-- `κ_a = t_a ^ N(a)`. -/
theorem kappa_eq_pow [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    kappa χ a = rootRefl cs a ^ levCount χ a := by
  unfold kappa levCount
  exact prod_lvlFactor χ a χ.order

theorem pow_even_eq_one {G : Type*} [Monoid G] {t : G} (ht : t * t = 1) {n : ℕ} (hn : Even n) :
    t ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul, pow_mul, sq, ht, one_pow]

theorem pow_odd_eq_self {G : Type*} [Monoid G] {t : G} (ht : t * t = 1) {n : ℕ} (hn : Odd n) :
    t ^ n = t := by
  obtain ⟨m, rfl⟩ := hn
  rw [pow_succ, pow_mul, sq, ht, one_pow, one_mul]

theorem neg_simpleRoot_ne_simpleRoot (i k : B) : -simpleRoot i ≠ simpleRoot k := by
  intro h
  have h1 := DFunLike.congr_fun h k
  rw [Finsupp.neg_apply] at h1
  unfold simpleRoot at h1
  rw [Finsupp.single_eq_same] at h1
  by_cases hik : i = k
  · subst hik
    rw [Finsupp.single_eq_same] at h1
    norm_num at h1
  · classical
    rw [Finsupp.single_apply, ite_eq_right hik] at h1
    norm_num at h1

theorem simpleRoot_inj {i k : B} (h : simpleRoot i = simpleRoot k) : i = k :=
  Finsupp.single_left_injective one_ne_zero h

theorem sphi_negWhite [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) : Sphi χ (-simpleRoot i) = -simpleRoot i := by
  unfold Sphi
  rw [ite_eq_left ⟨i, hi, rfl⟩]

theorem rphi_posWhite [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) : Rphi χ (simpleRoot i) = -simpleRoot i := by
  unfold Rphi
  rw [ite_eq_left ⟨i, hi, rfl⟩]

theorem rphi_negBlack [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) : Rphi χ (-simpleRoot j) = simpleRoot j := by
  unfold Rphi
  rw [ite_eq_right (by rintro ⟨k, -, hk⟩; exact neg_simpleRoot_ne_simpleRoot j k hk), ite_eq_left ⟨j, hj, rfl⟩,
    neg_neg]

theorem rphi_negWhite [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    Rphi χ (-simpleRoot i) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (-simpleRoot i) := by
  unfold Rphi
  rw [ite_eq_right (by rintro ⟨k, -, hk⟩; exact neg_simpleRoot_ne_simpleRoot i k hk), ite_eq_right ?_]
  rintro ⟨k, hk, hk'⟩
  rw [neg_inj] at hk'
  rw [simpleRoot_inj hk', hk] at hi
  exact Bool.noConfusion hi

/-- At an `SR`-fixed vector `a`, `R a ∉ -Π_w`, i.e. -/
theorem rphi_not_negWhite [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (hfix : Sphi χ (Rphi χ a) = a) : ¬ ∃ i, χ.colour i = false ∧ Rphi χ a = -simpleRoot i := by
  rintro ⟨i, hi, hRa⟩
  rw [hRa, sphi_negWhite χ hi] at hfix
  subst hfix
  rw [rphi_negWhite χ hi] at hRa
  have h0 := F16.Glue.lemma0_fix cs χ (-simpleRoot i) hRa
  exact neg_ne_zero.2 (F16.Glue.simpleRoot_ne_zero i) h0

/-- An `SR`-fixed vector is not in `Π_w` (`R α_i = -α_i`, `S(-α_i) = -α_i ≠ α_i`). -/
theorem not_posWhite_of_fix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (hfix : Sphi χ (Rphi χ a) = a) : ¬ ∃ i, χ.colour i = false ∧ a = simpleRoot i := by
  rintro ⟨i, hi, rfl⟩
  rw [rphi_posWhite χ hi, sphi_negWhite χ hi] at hfix
  exact neg_simpleRoot_ne_simpleRoot i i hfix

/-- the form `σ(κ_a) x_{R a} = ε_S(R a) ε(a) x_a` with `ε_S(R a) = -1`, which holds at
every `SR`-fixed root by `rphi_not_negWhite`: at every `a ∈ Φ_{≥-1}` with `S(R a) = a`,
`σ(κ_a) x_{R a} = -x_a` if `a ∈ -Π_b` and `σ(κ_a) x_{R a} = x_a` otherwise. -/
def SRKey [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = a →
    ((∃ j, χ.colour j = true ∧ a = -simpleRoot j) →
        F16.CoxeterSystem.geometricRepresentation cs (kappa χ a) (xv χ (Rphi χ a)) = -xv χ a) ∧
      (¬ (∃ j, χ.colour j = true ∧ a = -simpleRoot j) →
        F16.CoxeterSystem.geometricRepresentation cs (kappa χ a) (xv χ (Rphi χ a)) = xv χ a)

/-- equivalent to SR-KEY, `levParity_iff_srKey`: at every
`a ∈ Φ_{≥-1}` with `S(R a) = a`, the number `N(a)` of levels `lev χ k`, `k < h`, containing `a` is even iff
`a ∈ -Π_b`. (With the library's partition of `Φ_{≥-1}` into `Π^(0) .. Π^(h+1)` and `Π^(h) = Π_w`,
`Π^(h+1) = -Π_b`: `N = 0` on `-Π_b`, `N = 1` on the other `SR`-fixed roots.) -/
def LevParity [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = a →
    (Even (levCount χ a) ↔ ∃ j, χ.colour j = true ∧ a = -simpleRoot j)

/-- `R a = α_j`, `x_{α_j} = -x_a`, `κ_a = 1` (`N` even).
Otherwise: `a ∉ Π_w` (`not_posWhite_of_fix`), so `R a = c a`, `x_{c a} = σ(c) x_a = x_a - a`, `κ_a = t_a`
(`N` odd) and `t_a (x_a - a) = x_a - a - 2 (1/2 - 1) a = x_a`. -/
theorem srKey_of_levParity [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hpar : LevParity cs χ) : SRKey cs χ := by
  intro a ha hfix
  have hroot := mem_roots_of_mem_aPos cs ha
  have htt := rootRefl_mul_self cs hroot
  rw [kappa_eq_pow]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hev := (hpar _ ha hfix).2 ⟨j, hj, rfl⟩
    have hx := xv_neg cs χ (-simpleRoot j)
    rw [neg_neg] at hx
    rw [pow_even_eq_one htt hev, rphi_negBlack χ hj, hx]
    exact F16.Glue.geometricRepresentation_one_apply cs _
  · intro hnot
    have hodd : Odd (levCount χ a) :=
      Nat.not_even_iff_odd.1 (fun h => hnot ((hpar a ha hfix).1 h))
    rw [pow_odd_eq_self htt hodd]
    have hR : Rphi χ a =
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
      unfold Rphi
      rw [ite_eq_right (not_posWhite_of_fix χ hfix), ite_eq_right hnot]
    rw [hR, xv_cox, cox_xv, rootRefl_apply cs hroot, map_sub, form_root_xv cs χ hroot,
      form_self_root cs hroot]
    have h2 : (2 * ((1 : ℝ) / 2 - 1)) = -1 := by norm_num
    rw [h2, neg_one_smul, sub_neg_eq_add, sub_add_cancel]

/-- On `-Π_b`: `x_{R a} = -x_a`, so SR-KEY says `σ(κ_a) x_a = x_a`, and `N` odd would give
`t_a x_a = x_a - a ≠ x_a`. Otherwise `R a = c a` and `x_{c a} = x_a - a`, and `N` even would give
`x_a - a = x_a`. -/
theorem levParity_of_srKey [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hkey : SRKey cs χ) : LevParity cs χ := by
  intro a ha hfix
  have hroot := mem_roots_of_mem_aPos cs ha
  have htt := rootRefl_mul_self cs hroot
  have ha0 : a ≠ 0 := F16.Glue.root_ne_zero cs hroot
  obtain ⟨hA, hB⟩ := hkey a ha hfix
  rw [kappa_eq_pow] at hA hB
  constructor
  · intro hev
    by_contra hnot
    have h := hB hnot
    have hR : Rphi χ a =
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
      unfold Rphi
      rw [ite_eq_right (not_posWhite_of_fix χ hfix), ite_eq_right hnot]
    rw [pow_even_eq_one htt hev, F16.Glue.geometricRepresentation_one_apply, hR, xv_cox, cox_xv,
      sub_eq_self] at h
    exact ha0 h
  · rintro ⟨j, hj, rfl⟩
    by_contra hev
    have hodd : Odd (levCount χ (-simpleRoot j)) := Nat.not_even_iff_odd.1 hev
    have h := hA ⟨j, hj, rfl⟩
    have hx := xv_neg cs χ (-simpleRoot j)
    rw [neg_neg] at hx
    rw [pow_odd_eq_self htt hodd, rphi_negBlack χ hj, hx, map_neg, neg_inj, rootRefl_apply cs hroot,
      form_root_xv cs χ hroot] at h
    have h2 : (2 * ((1 : ℝ) / 2)) = 1 := by norm_num
    rw [h2, one_smul, sub_eq_self] at h
    exact ha0 h

theorem levParity_iff_srKey [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    LevParity cs χ ↔ SRKey cs χ :=
  ⟨srKey_of_levParity cs χ, levParity_of_srKey cs χ⟩

theorem eq_zero_of_eq_neg {x : B →₀ ℝ} (h : x = -x) : x = 0 := by
  ext i
  have h1 := DFunLike.congr_fun h i
  rw [Finsupp.neg_apply] at h1
  rw [Finsupp.zero_apply]
  linarith

def SxNeg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a : B →₀ ℝ) (u : W), (¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) →
    Sx χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ =
      ⟨Sphi χ a, -F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩

/-- **The reduction, with the sign of `S` as a hypothesis**: `kind_equiv` at `F = SR` from `SxNeg` and SR-KEY.
`v = (a, y)`, `y = σ(u) x_a`; `T v = S(R(a, σ(w) y)) = S(R a, σ(u₁ κ_a) x_{R a})`, `σ(u₁) x_a = σ(w) y`;
`R a ∉ -Π_w` (`rphi_not_negWhite`), so `T v = (S(R a), -σ(u₁)(σ(κ_a) x_{R a}))`; with SR-KEY, `σ(w) y = y` on
`-Π_b` and `σ(w) y = -y` otherwise; `y ≠ 0` gives both converses. -/
theorem kind_equiv_SR_of_key' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) (hfix : Tmap χ Refl.SR w v = v) (hneg : SxNeg cs χ)
    (hkey : SRKey cs χ) :
    (LabA χ Refl.SR v ↔ eigW cs w v 1) ∧ (LabB χ Refl.SR v ↔ eigW cs w v (-1)) := by
  have hv1 : ({v} : Finset (CPFVtx B)) ∈ cpf cs χ := F39.Shared.mem_verts_iff.1 hv
  obtain ⟨ha, u, hu⟩ := (F16.singleton_mem_cpf cs χ v).1 hv1
  obtain ⟨a, y⟩ := v
  simp only at ha hu
  have hroot : Sphi χ (Rphi χ a) = a := congrArg CPFVtx.root hfix
  have hu1 : F16.CoxeterSystem.geometricRepresentation cs
      (chooseU χ a (F16.CoxeterSystem.geometricRepresentation cs w y)) (xv χ a) =
        F16.CoxeterSystem.geometricRepresentation cs w y := by
    apply Classical.epsilon_spec (p := fun u' : W =>
      F16.CoxeterSystem.geometricRepresentation cs u' (xv χ a) =
        F16.CoxeterSystem.geometricRepresentation cs w y)
    exact ⟨w * u, by rw [F16.Glue.geometricRepresentation_mul_apply, ← hu]⟩
  have hT : Tmap χ Refl.SR w ⟨a, y⟩ =
      ⟨Sphi χ (Rphi χ a), -F16.CoxeterSystem.geometricRepresentation cs
        (chooseU χ a (F16.CoxeterSystem.geometricRepresentation cs w y) * kappa χ a)
        (xv χ (Rphi χ a))⟩ := by
    show Sx χ (Rx χ ⟨a, F16.CoxeterSystem.geometricRepresentation cs w y⟩) = _
    rw [F16.RkVertex.Rx_mk]
    exact hneg (Rphi χ a) _ (rphi_not_negWhite cs χ hroot)
  rw [hT] at hfix
  have hpt := congrArg CPFVtx.pt hfix
  simp only at hpt
  rw [F16.Glue.geometricRepresentation_mul_apply] at hpt
  have hroots := mem_roots_of_mem_aPos cs ha
  have hy0 : y ≠ 0 := by
    intro h0
    rw [hu] at h0
    apply xv_ne_zero cs χ (F16.Glue.root_ne_zero cs hroots)
    exact F16.Glue.geometricRepresentation_apply_injective cs u (h0.trans (map_zero _).symm)
  have hlabA : LabA χ Refl.SR ⟨a, y⟩ ↔ ∃ j, χ.colour j = true ∧ a = -simpleRoot j := by
    simp [LabA, reflColour]
  have hlabB : LabB χ Refl.SR ⟨a, y⟩ ↔ Sphi χ (Rphi χ a) = a ∧ ¬ LabA χ Refl.SR ⟨a, y⟩ := Iff.rfl
  have heig : ∀ ε : ℝ, eigW cs w ⟨a, y⟩ ε ↔ F16.CoxeterSystem.geometricRepresentation cs w y = ε • y :=
    fun ε => Iff.rfl
  obtain ⟨hA, hB⟩ := hkey a ha hroot
  rw [heig, heig, one_smul, neg_one_smul, hlabB, hlabA]
  by_cases hLA : ∃ j, χ.colour j = true ∧ a = -simpleRoot j
  · have hzy : F16.CoxeterSystem.geometricRepresentation cs w y = y := by
      have h := hpt
      rw [hA hLA, map_neg, neg_neg, hu1] at h
      exact h
    refine ⟨⟨fun _ => hzy, fun _ => hLA⟩, ⟨fun h => absurd hLA h.2, fun h => ?_⟩⟩
    exact absurd (eq_zero_of_eq_neg (hzy.symm.trans h)) hy0
  · have hzy : F16.CoxeterSystem.geometricRepresentation cs w y = -y := by
      have h := hpt
      rw [hB hLA, hu1] at h
      exact neg_eq_iff_eq_neg.1 h
    refine ⟨⟨fun h => absurd h hLA, fun h => ?_⟩, ⟨fun _ => hzy, fun _ => ⟨hroot, hLA⟩⟩⟩
    exact absurd (eq_zero_of_eq_neg (h.symm.trans hzy)) hy0

theorem kind_equiv_SR_of_key [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) (hfix : Tmap χ Refl.SR w v = v) (hkey : SRKey cs χ) :
    (LabA χ Refl.SR v ↔ eigW cs w v 1) ∧ (LabB χ Refl.SR v ↔ eigW cs w v (-1)) :=
  kind_equiv_SR_of_key' cs χ w v hv hfix (fun a u ha => F39.SxSign.sx_neg cs χ a u ha) hkey

theorem mem_lev_add_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) (a : B →₀ ℝ) :
    a ∈ lev χ (k + 2) ↔ ∃ b ∈ lev χ k, Rphi χ b = a := by
  have h1 : (k + 2) % 2 = k % 2 := by omega
  have h2 : (k + 2) / 2 = k / 2 + 1 := by omega
  unfold lev
  rw [h1, h2]
  split_ifs with hk
  · constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(Rphi χ)^[k / 2] c, ⟨c, hc, rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩
    · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, Function.iterate_succ_apply' _ _ _⟩
  · constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(Rphi χ)^[k / 2] c, ⟨c, hc, rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩
    · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, Function.iterate_succ_apply' _ _ _⟩

theorem rphi_mem_lev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {k : ℕ} {a : B →₀ ℝ}
    (h : a ∈ lev χ k) : Rphi χ a ∈ lev χ (k + 2) :=
  (mem_lev_add_two χ k _).2 ⟨a, h, rfl⟩

theorem isNonneg_simpleRoot (j : B) : IsNonneg (simpleRoot j : B →₀ ℝ) := by
  classical
  intro i
  unfold simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

theorem simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (j : B) :
    simpleRoot j ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inl ⟨⟨1, j, F16.Glue.geometricRepresentation_one_apply cs _⟩,
    isNonneg_simpleRoot j⟩)

theorem neg_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (j : B) :
    -simpleRoot j ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩)

/-- `R = τ_b τ_w` with `τ_±` involutions of `Φ_{≥-1}`. -/
def RMaps [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, Rphi χ a ∈ aPos cs

/-- `R` is injective on `Φ_{≥-1}`. -/
def RInj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Rphi χ a = Rphi χ b → a = b

/-- NOT in proj): the
levels `Π^(0) .. Π^(h+1)` partition `Φ_{≥-1}`: every `a ∈ Φ_{≥-1}` lies in exactly one `lev χ k` with
`k < h + 2`. -/
def LevPartition [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∃! k, k < χ.order + 2 ∧ a ∈ lev χ k

theorem lev_subset_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hmaps : RMaps cs χ) (k : ℕ) : ∀ a ∈ lev χ k, a ∈ aPos cs := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    match k, ih, ha with
    | 0, _, ha =>
      obtain ⟨j, -, rfl⟩ := (F16.RkVertex.mem_lev_zero χ a).1 ha
      exact neg_simpleRoot_mem_aPos cs j
    | 1, _, ha =>
      obtain ⟨j, -, rfl⟩ := (F16.RkVertex.mem_lev_one χ a).1 ha
      exact simpleRoot_mem_aPos cs j
    | k + 2, ih, ha =>
      obtain ⟨b, hb, rfl⟩ := (mem_lev_add_two χ k a).1 ha
      exact hmaps b (ih k (by omega) b hb)

theorem countP_range_eq_one (p : ℕ → Bool) (n k₀ : ℕ) (hk₀ : k₀ < n)
    (hp : ∀ k < n, p k = true ↔ k = k₀) : (List.range n).countP p = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    by_cases h : k₀ < n
    · rw [ih h (fun k hk => hp k (by omega))]
      have hpn : p n = false := by
        cases hq : p n
        · rfl
        · exfalso
          have := (hp n (by omega)).1 hq
          omega
      simp [hpn]
    · have hk : k₀ = n := by omega
      have h0 : (List.range n).countP p = 0 := by
        rw [List.countP_eq_zero]
        intro k hk'
        rw [List.mem_range] at hk'
        intro hpk
        have := (hp k (by omega)).1 hpk
        omega
      rw [h0]
      have hpn : p n = true := (hp n (by omega)).2 hk.symm
      simp [hpn]

theorem sphi_posBlack [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) : Sphi χ (simpleRoot j) = -simpleRoot j := by
  unfold Sphi
  rw [ite_eq_right (by rintro ⟨k, -, hk⟩; exact neg_simpleRoot_ne_simpleRoot k j hk.symm),
    ite_eq_left ⟨j, hj, Or.inl rfl⟩]

open Classical in
/-- `a = -α_j ∈ lev k`,
`k < h`, would put `R a = α_j` in `lev (k + 2)` and in `lev 1`. Off `-Π_b`: the level `k₀ < h + 2` of `a` is `< h`,
since `k₀ ≥ h` puts `R a` in a level `m < h + 2` with `m ∉ {0, 1}` (`R a ∉ -Π_w`; `R a = α_j` would give
`a = S α_j = -α_j`) and then `a ∈ lev (m - 2)` (`R` injective). -/
theorem levParity_of_partition [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hpart : LevPartition cs χ) (hmaps : RMaps cs χ) (hinj : RInj cs χ) : LevParity cs χ := by
  intro a ha hfix
  constructor
  · intro hev
    by_contra hnot
    obtain ⟨k₀, ⟨hk₀, hak₀⟩, huniq⟩ := hpart a ha
    have hlt : k₀ < χ.order := by
      by_contra hge
      obtain ⟨m, ⟨hm, hRam⟩, -⟩ := hpart (Rphi χ a) (hmaps a ha)
      match m, hm, hRam with
      | 0, _, hRam =>
        exact rphi_not_negWhite cs χ hfix ((F16.RkVertex.mem_lev_zero χ _).1 hRam)
      | 1, _, hRam =>
        obtain ⟨j, hj, hRj⟩ := (F16.RkVertex.mem_lev_one χ _).1 hRam
        rw [hRj, sphi_posBlack χ hj] at hfix
        exact hnot ⟨j, hj, hfix.symm⟩
      | m + 2, hm, hRam =>
        obtain ⟨b, hb, hRb⟩ := (mem_lev_add_two χ m _).1 hRam
        have hba : b = a := hinj b (lev_subset_aPos cs χ hmaps m b hb) a ha hRb
        rw [hba] at hb
        have := huniq m ⟨by omega, hb⟩
        omega
    have hcount : levCount χ a = 1 := by
      unfold levCount
      apply countP_range_eq_one _ _ k₀ hlt
      intro k hk
      rw [decide_eq_true_iff]
      exact ⟨fun h => huniq k ⟨by omega, h⟩, fun h => h ▸ hak₀⟩
    rw [hcount] at hev
    exact Nat.not_even_one hev
  · rintro ⟨j, hj, rfl⟩
    have hcount : levCount χ (-simpleRoot j) = 0 := by
      unfold levCount
      rw [List.countP_eq_zero]
      intro k hk
      rw [List.mem_range] at hk
      rw [decide_eq_true_iff]
      intro hmem
      have h1 := rphi_mem_lev χ hmem
      rw [rphi_negBlack χ hj] at h1
      have h2 : simpleRoot j ∈ lev χ 1 := (F16.RkVertex.mem_lev_one χ _).2 ⟨j, hj, rfl⟩
      have := (hpart _ (simpleRoot_mem_aPos cs j)).unique ⟨by omega, h1⟩ ⟨by omega, h2⟩
      omega
    rw [hcount]
    exact ⟨0, rfl⟩

theorem root_sign (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    IsNonneg β ∨ IsNonneg (-β) := by
  obtain ⟨w, i, rfl⟩ := hβ
  rcases cs.length_mul_simple w i with h | h
  · left
    exact F16.Glue.nonneg_of_length_lt cs w i (by omega)
  · right
    have h2 := F16.Glue.nonneg_of_length_lt cs (w * cs.simple i) i
      (by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; omega)
    rwa [F16.Glue.geometricRepresentation_mul_simple_simpleRoot] at h2

theorem simpleRoot_apply_ne {i k : B} (h : k ≠ i) : (simpleRoot i : B →₀ ℝ) k = 0 := by
  classical
  unfold simpleRoot
  rw [Finsupp.single_apply, ite_eq_right (Ne.symm h)]

theorem simpleRoot_apply_same (i : B) : (simpleRoot i : B →₀ ℝ) i = 1 := by
  unfold simpleRoot
  exact Finsupp.single_eq_same

/-- A nonnegative vector is not a negative simple root. -/
theorem nonneg_ne_neg_simpleRoot {v : B →₀ ℝ} (hv : IsNonneg v) (k : B) : v ≠ -simpleRoot k := by
  intro h
  have h1 := hv k
  rw [h, Finsupp.neg_apply, simpleRoot_apply_same] at h1
  norm_num at h1

/-- `s_i` maps a positive root `a ≠ α_i` to a positive root `≠ α_i` (it has a positive coordinate `k ≠ i`, which
`s_i` keeps). -/
theorem simple_pos (cs : CoxeterSystem M W) {i : B} {a : B →₀ ℝ} (ha : a ∈ roots cs) (hpos : IsNonneg a)
    (hne : a ≠ simpleRoot i) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) a ∈ roots cs ∧
      IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) a) ∧
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) a ≠ simpleRoot i := by
  have hroot' := F16.Glue.geometricRepresentation_mem_roots cs (cs.simple i) ha
  have hk : ∃ k, k ≠ i ∧ 0 < a k := by
    by_contra hcon
    push Not at hcon
    have h1 := form_self_root cs ha
    have hai0 := hpos i
    generalize ht : a i = t at hcon hai0
    have heq : a = t • simpleRoot i := by
      ext k
      by_cases hki : k = i
      · subst hki
        rw [Finsupp.smul_apply, simpleRoot_apply_same, smul_eq_mul, mul_one, ht]
      · rw [Finsupp.smul_apply, simpleRoot_apply_ne hki, smul_zero]
        exact le_antisymm (hcon k hki) (hpos k)
    rw [heq] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self,
      mul_one] at h1
    have htt : t = 1 := by nlinarith
    exact hne (by rw [heq, htt, one_smul])
  obtain ⟨k, hki, hak⟩ := hk
  have hcoord : (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) a) k = a k := by
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      simpleRoot_apply_ne hki, smul_zero, sub_zero]
  refine ⟨hroot', ?_, ?_⟩
  · rcases root_sign cs hroot' with h | h
    · exact h
    · exfalso
      have h2 := h k
      rw [Finsupp.neg_apply, hcoord] at h2
      linarith
  · intro h
    rw [h, simpleRoot_apply_ne hki] at hcoord
    linarith

/-- A property kept by every `s_j` of colour `b` is kept by `c_b = χ.prod b`. -/
theorem prod_preserves [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool)
    (P : (B →₀ ℝ) → Prop)
    (hP : ∀ j, χ.colour j = b → ∀ a, P a → P (F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) a)) :
    ∀ a, P a → P (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a) := by
  unfold Bicolouring.prod
  apply Finset.noncommProd_induction _ _ _
    (fun g => ∀ a, P a → P (F16.CoxeterSystem.geometricRepresentation cs g a))
  · intro g h hg hh a ha
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact hg _ (hh a ha)
  · intro a ha
    rw [F16.Glue.geometricRepresentation_one_apply]
    exact ha
  · intro j hj a ha
    exact hP j (Finset.mem_filter.1 hj).2 a ha

/-- `c_b` maps the positive roots outside `Π_b` into themselves. -/
theorem prod_pos [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) {a : B →₀ ℝ}
    (ha : a ∈ roots cs) (hpos : IsNonneg a) (hnb : ¬ ∃ j, χ.colour j = b ∧ a = simpleRoot j) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a ∈ roots cs ∧
      IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a) ∧
      ¬ ∃ j, χ.colour j = b ∧ F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a = simpleRoot j := by
  refine prod_preserves χ b (fun a => a ∈ roots cs ∧ IsNonneg a ∧ ¬ ∃ j, χ.colour j = b ∧ a = simpleRoot j)
    ?_ a ⟨ha, hpos, hnb⟩
  rintro j hj a ⟨ha, hpos, hnb⟩
  have hne : a ≠ simpleRoot j := fun h => hnb ⟨j, hj, h⟩
  obtain ⟨h1, h2, h3⟩ := simple_pos cs ha hpos hne
  refine ⟨h1, h2, ?_⟩
  rintro ⟨k, hk, hks⟩
  by_cases hkj : k = j
  · subst hkj
    exact h3 hks
  · apply hnb
    refine ⟨k, hk, ?_⟩
    have hback : a = F16.CoxeterSystem.geometricRepresentation cs (cs.simple j)
        (F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) a) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
        F16.Glue.geometricRepresentation_one_apply]
    rw [hback, hks, F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hkj) (hj.trans hk.symm), mul_zero,
      zero_smul, sub_zero]

/-- `c_b c_b = 1`. -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  have key : ∀ (S : Finset B) (hS : (↑S : Set B).Pairwise (Function.onFun Commute cs.simple)),
      (∀ x ∈ S, χ.colour x = b) → S.noncommProd cs.simple hS * S.noncommProd cs.simple hS = 1 := by
    intro S hS hSb
    rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple hS hS
      (fun x hx y hy _ => χ.comm x y ((hSb x (Finset.mem_coe.1 hx)).trans (hSb y (Finset.mem_coe.1 hy)).symm))]
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun x _ => by rw [Pi.mul_apply, cs.simple_mul_simple_self]),
      one_pow]
  exact key _ _ (fun x hx => (Finset.mem_filter.1 hx).2)

theorem prod_apply_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

/-- `c_b α_j = -α_j` for `j` of colour `b` (the other reflections of colour `b` fix `α_j`). -/
theorem prod_simpleRoot [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {b : Bool} {j : B}
    (hj : χ.colour j = b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (simpleRoot j) = -simpleRoot j := by
  classical
  have hfix : ∀ (S : Finset B) (hS : (↑S : Set B).Pairwise (Function.onFun Commute cs.simple)),
      (∀ k ∈ S, k ≠ j ∧ χ.colour k = b) →
      F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hS) (simpleRoot j) =
        simpleRoot j := by
    intro S hS hSk
    apply Finset.noncommProd_induction _ _ _
      (fun g => F16.CoxeterSystem.geometricRepresentation cs g (simpleRoot j) = simpleRoot j)
    · intro g h hg hh
      rw [F16.Glue.geometricRepresentation_mul_apply, hh, hg]
    · exact F16.Glue.geometricRepresentation_one_apply cs _
    · intro k hk
      obtain ⟨hkj, hkb⟩ := hSk k hk
      rw [F16.Glue.geometricRepresentation_simple_apply,
        F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkj (hkb.trans hj.symm), mul_zero, zero_smul,
        sub_zero]
  have key : ∀ (S : Finset B) (hS : (↑S : Set B).Pairwise (Function.onFun Commute cs.simple)),
      j ∈ S → (∀ x ∈ S, χ.colour x = b) →
      F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hS) (simpleRoot j) =
        -simpleRoot j := by
    intro S hS hjS hSb
    rw [← Finset.mul_noncommProd_erase S hjS cs.simple hS, F16.Glue.geometricRepresentation_mul_apply]
    have h2 := hfix (S.erase j)
      (fun x hx y hy hxy => hS (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hx)))
        (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hy))) hxy)
      (fun k hk => ⟨(Finset.mem_erase.1 hk).1, hSb k (Finset.mem_erase.1 hk).2⟩)
    exact (congrArg (F16.CoxeterSystem.geometricRepresentation cs (cs.simple j)) h2).trans
      (F16.Glue.geometricRepresentation_simple_simpleRoot cs j)
  exact key _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) (fun x hx => (Finset.mem_filter.1 hx).2)

theorem colour_eq_not {c b : Bool} (h : c ≠ b) : c = !b := by
  cases c <;> cases b <;> simp_all

theorem not_ne_self' (b : Bool) : (!b) ≠ b := by
  cases b <;> simp

theorem pos_of_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hn : ¬ ∃ k, a = -simpleRoot k) : a ∈ roots cs ∧ IsNonneg a := by
  rcases (F16.mem_aPos cs a).1 ha with h | h
  · exact h
  · exact absurd h hn

theorem posRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ} (hr : a ∈ roots cs)
    (hp : IsNonneg a) : a ∈ aPos cs :=
  (F16.mem_aPos cs a).2 (Or.inl ⟨hr, hp⟩)

open Classical in
/-- fixes `-Π` of the other colour, negates `±Π_b`, and is `c_b` elsewhere.
`τ_true` is `S` (`sphi_eq_tau`), `R = S ∘ τ_false` on `Φ_{≥-1}` (`rphi_eq_sphi_tau`). -/
noncomputable def tau [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, χ.colour i = !b ∧ a = -simpleRoot i then a
  else if ∃ i, χ.colour i = b ∧ (a = simpleRoot i ∨ a = -simpleRoot i) then -a
  else F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a

theorem sphi_eq_tau [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = tau χ true a := rfl

/-- On the generic part (`a` a positive root outside `Π_b`), `τ_b a = c_b a`. -/
theorem tau_generic [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) {a : B →₀ ℝ}
    (hp : IsNonneg a) (hnb : ¬ ∃ j, χ.colour j = b ∧ a = simpleRoot j) :
    tau χ b a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) a := by
  unfold tau
  rw [ite_eq_right (by rintro ⟨i, -, hi⟩; exact nonneg_ne_neg_simpleRoot hp i hi),
    ite_eq_right (by
      rintro ⟨i, hi, hi' | hi'⟩
      · exact hnb ⟨i, hi, hi'⟩
      · exact nonneg_ne_neg_simpleRoot hp i hi')]

/-- `τ_b` maps `Φ_{≥-1}` into itself and is an involution there. -/
theorem tau_mem_and_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : tau χ b a ∈ aPos cs ∧ tau χ b (tau χ b a) = a := by
  by_cases h1 : ∃ i, χ.colour i = !b ∧ a = -simpleRoot i
  · have ht : tau χ b a = a := by
      unfold tau
      rw [ite_eq_left h1]
    rw [ht, ht]
    exact ⟨ha, rfl⟩
  · by_cases h2 : ∃ i, χ.colour i = b ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · have ht : tau χ b a = -a := by
        unfold tau
        rw [ite_eq_right h1, ite_eq_left h2]
      obtain ⟨i, hi, hai⟩ := h2
      have h1' : ¬ ∃ k, χ.colour k = !b ∧ -a = -simpleRoot k := by
        rintro ⟨k, hk, hka⟩
        rcases hai with rfl | rfl
        · rw [neg_inj] at hka
          rw [simpleRoot_inj hka, hk] at hi
          exact not_ne_self' b hi
        · rw [neg_neg] at hka
          exact neg_simpleRoot_ne_simpleRoot k i hka.symm
      have h2' : ∃ k, χ.colour k = b ∧ (-a = simpleRoot k ∨ -a = -simpleRoot k) := by
        rcases hai with rfl | rfl
        · exact ⟨i, hi, Or.inr rfl⟩
        · exact ⟨i, hi, Or.inl (neg_neg _)⟩
      have ht' : tau χ b (-a) = a := by
        unfold tau
        rw [ite_eq_right h1', ite_eq_left h2', neg_neg]
      rw [ht, ht']
      refine ⟨?_, rfl⟩
      rcases hai with rfl | rfl
      · exact neg_simpleRoot_mem_aPos cs i
      · rw [neg_neg]
        exact simpleRoot_mem_aPos cs i
    · have hn : ¬ ∃ k, a = -simpleRoot k := by
        rintro ⟨k, rfl⟩
        by_cases hk : χ.colour k = b
        · exact h2 ⟨k, hk, Or.inr rfl⟩
        · exact h1 ⟨k, colour_eq_not hk, rfl⟩
      obtain ⟨hr, hp⟩ := pos_of_aPos cs ha hn
      have hnb : ¬ ∃ j, χ.colour j = b ∧ a = simpleRoot j := fun ⟨j, hj, h⟩ => h2 ⟨j, hj, Or.inl h⟩
      obtain ⟨h3, h4, h5⟩ := prod_pos χ b hr hp hnb
      rw [tau_generic χ b hp hnb, tau_generic χ b h4 h5, prod_apply_prod]
      exact ⟨posRoot_mem_aPos cs h3 h4, rfl⟩

theorem sphi_negBlack [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) : Sphi χ (-simpleRoot j) = simpleRoot j := by
  unfold Sphi
  rw [ite_eq_right ?_, ite_eq_left ⟨j, hj, Or.inr rfl⟩, neg_neg]
  rintro ⟨k, hk, hkj⟩
  rw [neg_inj] at hkj
  rw [← simpleRoot_inj hkj, hj] at hk
  exact Bool.noConfusion hk

theorem sphi_posWhite [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = false) :
    Sphi χ (simpleRoot i) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i) := by
  unfold Sphi
  rw [ite_eq_right (by rintro ⟨k, -, hk⟩; exact neg_simpleRoot_ne_simpleRoot k i hk.symm), ite_eq_right ?_]
  rintro ⟨k, hk, hik | hik⟩
  · rw [simpleRoot_inj hik, hk] at hi
    exact Bool.noConfusion hi
  · exact neg_simpleRoot_ne_simpleRoot k i hik.symm

/-- `R = τ_+ τ_-`. -/
theorem rphi_eq_sphi_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Rphi χ a = Sphi χ (tau χ false a) := by
  by_cases hPW : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := hPW
    have ht : tau χ false (simpleRoot i) = -simpleRoot i := by
      unfold tau
      rw [ite_eq_right (by rintro ⟨k, -, hk⟩; exact neg_simpleRoot_ne_simpleRoot k i hk.symm),
        ite_eq_left ⟨i, hi, Or.inl rfl⟩]
    rw [rphi_posWhite χ hi, ht, sphi_negWhite χ hi]
  · by_cases hNB : ∃ j, χ.colour j = true ∧ a = -simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hNB
      have ht : tau χ false (-simpleRoot j) = -simpleRoot j := by
        unfold tau
        rw [ite_eq_left ⟨j, hj, rfl⟩]
      rw [rphi_negBlack χ hj, ht, sphi_negBlack χ hj]
    · have hR : Rphi χ a =
          F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)
            (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) := by
        unfold Rphi
        rw [ite_eq_right hPW, ite_eq_right hNB, F16.Glue.geometricRepresentation_mul_apply]
      by_cases hNW : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
      · obtain ⟨i, hi, rfl⟩ := hNW
        have ht : tau χ false (-simpleRoot i) = simpleRoot i := by
          unfold tau
          rw [ite_eq_right ?_, ite_eq_left ⟨i, hi, Or.inr rfl⟩, neg_neg]
          rintro ⟨k, hk, hki⟩
          rw [neg_inj] at hki
          rw [← simpleRoot_inj hki, hi] at hk
          simp at hk
        rw [hR, ht, sphi_posWhite χ hi, map_neg, prod_simpleRoot χ hi, neg_neg]
      · have hn : ¬ ∃ k, a = -simpleRoot k := by
          rintro ⟨k, rfl⟩
          cases hk : χ.colour k
          · exact hNW ⟨k, hk, rfl⟩
          · exact hNB ⟨k, hk, rfl⟩
        obtain ⟨hr, hp⟩ := pos_of_aPos cs ha hn
        have hnw : ¬ ∃ j, χ.colour j = false ∧ a = simpleRoot j := hPW
        obtain ⟨h3, h4, h5⟩ := prod_pos χ false hr hp hnw
        rw [tau_generic χ false hp hnw, hR]
        by_cases hb : ∃ j, χ.colour j = true ∧
            F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a = simpleRoot j
        · obtain ⟨j, hj, hja⟩ := hb
          rw [hja, prod_simpleRoot χ hj]
          unfold Sphi
          rw [ite_eq_right (by rintro ⟨k, -, hk⟩; exact neg_simpleRoot_ne_simpleRoot k j hk.symm),
            ite_eq_left ⟨j, hj, Or.inl rfl⟩]
        · rw [sphi_eq_tau, tau_generic χ true h4 hb]

/-- `R` maps `Φ_{≥-1}` into itself. -/
theorem rMaps [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : RMaps cs χ := by
  intro a ha
  rw [rphi_eq_sphi_tau cs χ ha, sphi_eq_tau]
  exact (tau_mem_and_tau cs χ true (tau_mem_and_tau cs χ false ha).1).1

/-- `R` is injective on `Φ_{≥-1}`. -/
theorem rInj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : RInj cs χ := by
  intro a ha b hb h
  rw [rphi_eq_sphi_tau cs χ ha, rphi_eq_sphi_tau cs χ hb, sphi_eq_tau, sphi_eq_tau] at h
  have h2 := congrArg (tau χ true) h
  rw [(tau_mem_and_tau cs χ true (tau_mem_and_tau cs χ false ha).1).2,
    (tau_mem_and_tau cs χ true (tau_mem_and_tau cs χ false hb).1).2] at h2
  have h3 := congrArg (tau χ false) h2
  rwa [(tau_mem_and_tau cs χ false ha).2, (tau_mem_and_tau cs χ false hb).2] at h3

/-- `rMaps`, `rInj`. -/
theorem levParity_of_levPartition [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hpart : LevPartition cs χ) : LevParity cs χ :=
  levParity_of_partition cs χ hpart (rMaps cs χ) (rInj cs χ)

/-- `S ∘ R = τ_w` on `Φ_{≥-1}`: `-Π_b` and the positive roots `a ∉ Π_w` with `σ(c_w) a = a`. -/
theorem sphi_rphi_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : Sphi χ (Rphi χ a) = tau χ false a := by
  rw [rphi_eq_sphi_tau cs χ ha, sphi_eq_tau, sphi_eq_tau]
  exact (tau_mem_and_tau cs χ true (tau_mem_and_tau cs χ false ha).1).2

/-- Every level lies in `Φ_{≥-1}`. -/
theorem mem_aPos_of_mem_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k : ℕ}
    {a : B →₀ ℝ} (h : a ∈ lev χ k) : a ∈ aPos cs :=
  lev_subset_aPos cs χ (rMaps cs χ) k a h

/-- `R` is a bijection of `Φ_{≥-1}` onto itself. -/
theorem rphi_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  have hmaps : Set.MapsTo (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) :=
    fun a ha => rMaps cs χ a ha
  exact ((aPos cs).finite_toSet.injOn_iff_bijOn_of_mapsTo hmaps).1
    (fun a ha b hb h => rInj cs χ a ha b hb h)

theorem kind_equiv_SR_of_levPartition [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (w : W) (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) (hfix : Tmap χ Refl.SR w v = v) (hneg : SxNeg cs χ)
    (hpart : LevPartition cs χ) :
    (LabA χ Refl.SR v ↔ eigW cs w v 1) ∧ (LabB χ Refl.SR v ↔ eigW cs w v (-1)) :=
  kind_equiv_SR_of_key' cs χ w v hv hfix hneg
    (srKey_of_levParity cs χ (levParity_of_levPartition cs χ hpart))

section LevP

/-- The colour of position `m` (from `0`) of the alternating word that starts with colour `c`. -/
def lpCol (c : Bool) (m : ℕ) : Bool := if Even m then c else !c

/-- The alternating word of `m` factors starting with `c_c = χ.prod c`. -/
noncomputable def lpWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (m : ℕ) : W :=
  altProd (χ.prod c) (χ.prod (!c)) m

theorem lpCol_zero (c : Bool) : lpCol c 0 = c := by
  unfold lpCol
  rw [ite_eq_left Even.zero]

theorem lpCol_succ (c : Bool) (m : ℕ) : lpCol c (m + 1) = !lpCol c m := by
  unfold lpCol
  by_cases hm : Even m
  · rw [ite_eq_right (fun h => (Nat.even_add_one.mp h) hm), ite_eq_left hm]
  · rw [ite_eq_left (Nat.even_add_one.mpr hm), ite_eq_right hm, Bool.not_not]

theorem lpCol_succ' (c : Bool) (m : ℕ) : lpCol c (m + 1) = lpCol (!c) m := by
  rw [lpCol_succ]
  unfold lpCol
  by_cases hm : Even m
  · rw [ite_eq_left hm, ite_eq_left hm]
  · rw [ite_eq_right hm, ite_eq_right hm]

theorem lpCol_add (c : Bool) (k n : ℕ) : lpCol (lpCol c k) n = lpCol c (k + n) := by
  induction n with
  | zero => rw [lpCol_zero, Nat.add_zero]
  | succ n ih => rw [lpCol_succ, ih, ← Nat.add_assoc, lpCol_succ]

theorem lpCol_two (c : Bool) (m : ℕ) : lpCol c (m + 2) = lpCol c m := by
  rw [lpCol_succ, lpCol_succ, Bool.not_not]

theorem lpWord_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) :
    lpWord χ c 0 = 1 := rfl

theorem lpWord_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (m : ℕ) :
    lpWord χ c (m + 1) = χ.prod c * lpWord χ (!c) m := by
  show χ.prod c * altProd (χ.prod (!c)) (χ.prod c) m = χ.prod c * altProd (χ.prod (!c)) (χ.prod (!!c)) m
  rw [Bool.not_not]

theorem lpWord_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    ∀ (c : Bool) (k : ℕ), lpWord χ c (m + k) = lpWord χ c m * lpWord χ (lpCol c m) k := by
  induction m with
  | zero =>
    intro c k
    rw [Nat.zero_add, lpWord_zero, one_mul, lpCol_zero]
  | succ m ih =>
    intro c k
    rw [show m + 1 + k = (m + k) + 1 by omega, lpWord_succ, ih, lpWord_succ, mul_assoc, lpCol_succ']

theorem lpWord_succ_right [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (m : ℕ) :
    lpWord χ c (m + 1) = lpWord χ c m * χ.prod (lpCol c m) := by
  rw [lpWord_add, lpWord_succ, lpWord_zero, mul_one]

theorem lpWord_two_add [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (m : ℕ) :
    lpWord χ c (m + 2) = χ.prod c * χ.prod (!c) * lpWord χ c m := by
  rw [lpWord_succ, lpWord_succ, Bool.not_not, mul_assoc]

theorem lpProd_inv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (χ.prod b)⁻¹ = χ.prod b :=
  inv_eq_of_mul_eq_one_right (prod_mul_self χ b)

/-- both words of `h` factors are `w₀`. -/
theorem lpWord_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (c : Bool) : lpWord χ c χ.order = longest cs Set.univ := by
  have hAW : χ.AWWord := (F16.Glue.awWord_iff_F9 χ).mpr
    (F9.lemmaAW_word cs ((F16.Glue.isIrreducible_iff_F9 M).mp hirr) (F16.Glue.toF9 χ))
  cases c
  · exact hAW.2
  · exact hAW.1

theorem lp_form_eq_sum (v x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

/-- A root pairing positively with a point `y` with `B(α_k, y) > 0` for all `k` is positive. -/
theorem lp_nonneg_of_form_pos (cs : CoxeterSystem M W) {β y : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hy : ∀ k, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot k) y)
    (hpos : 0 < F16.CoxeterMatrix.geometricForm M β y) : IsNonneg β := by
  rcases root_sign cs hβ with h | h
  · exact h
  · exfalso
    have h1 : 0 ≤ F16.CoxeterMatrix.geometricForm M (-β) y := by
      rw [lp_form_eq_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (h k) (hy k).le
    rw [map_neg, LinearMap.neg_apply] at h1
    linarith

/-- The plane `span {a, b}`. -/
def lpInP (a b v : B →₀ ℝ) : Prop := ∃ s t : ℝ, v = s • a + t • b

theorem lpInP_prod [Fintype B] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (F16.Glue.toF9 χ) a b μ) (c : Bool) {v : B →₀ ℝ} (hv : lpInP a b v) :
    lpInP a b (F16.CoxeterSystem.geometricRepresentation cs (χ.prod c) v) := by
  obtain ⟨s, t, rfl⟩ := hv
  have hba : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a = -a := hP.black_a
  have hbb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b + (2 * μ) • a := hP.black_b
  have hwb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) b = -b := hP.white_b
  have hwa : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a = a + (2 * μ) • b := hP.white_a
  cases c
  · refine ⟨s, 2 * μ * s - t, ?_⟩
    rw [map_add, map_smul, map_smul, hwa, hwb]
    module
  · refine ⟨2 * μ * t - s, t, ?_⟩
    rw [map_add, map_smul, map_smul, hba, hbb]
    module

theorem lpInP_inv [Fintype B] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (F16.Glue.toF9 χ) a b μ) (m : ℕ) :
    ∀ (c : Bool) (v : B →₀ ℝ), lpInP a b v → lpInP a b (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m)⁻¹ v) := by
  induction m with
  | zero =>
    intro c v hv
    rw [lpWord_zero, inv_one, F16.Glue.geometricRepresentation_one_apply]
    exact hv
  | succ m ih =>
    intro c v hv
    rw [lpWord_succ, mul_inv_rev, lpProd_inv, F16.Glue.geometricRepresentation_mul_apply]
    exact ih (!c) _ (lpInP_prod hP c hv)

/-- On the plane, `B(α_i, -)` is `B(α_i, a) B(a, -)` for `i` black. -/
theorem lp_form_black [Fintype B] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (F16.Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = true) {v : B →₀ ℝ}
    (hv : lpInP a b v) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) v =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) a * F16.CoxeterMatrix.geometricForm M a v := by
  obtain ⟨s, t, rfl⟩ := hv
  have hbb : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b + (2 * μ) • a := hP.black_b
  have haa : F16.CoxeterMatrix.geometricForm M a a = 1 := hP.form_aa
  have hab : F16.CoxeterMatrix.geometricForm M a b = -μ := hP.form_ab
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod true) (simpleRoot i) b
  rw [prod_simpleRoot χ hi, hbb] at hinv
  simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, smul_eq_mul] at hinv
  simp only [map_add, map_smul, smul_eq_mul, haa, hab]
  have hkey : F16.CoxeterMatrix.geometricForm M (simpleRoot i) b =
      -μ * F16.CoxeterMatrix.geometricForm M (simpleRoot i) a := by linarith
  rw [hkey]
  ring

/-- On the plane, `B(α_i, -)` is `B(α_i, b) B(b, -)` for `i` white. -/
theorem lp_form_white [Fintype B] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (F16.Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = false) {v : B →₀ ℝ}
    (hv : lpInP a b v) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) v =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) b * F16.CoxeterMatrix.geometricForm M b v := by
  obtain ⟨s, t, rfl⟩ := hv
  have hwa : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a = a + (2 * μ) • b := hP.white_a
  have hbb : F16.CoxeterMatrix.geometricForm M b b = 1 := hP.form_bb
  have hab : F16.CoxeterMatrix.geometricForm M a b = -μ := hP.form_ab
  have hba : F16.CoxeterMatrix.geometricForm M b a = -μ := by
    rw [F16.Glue.geometricForm_comm]
    exact hab
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) (simpleRoot i) a
  rw [prod_simpleRoot χ hi, hwa] at hinv
  simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, smul_eq_mul] at hinv
  simp only [map_add, map_smul, smul_eq_mul, hbb, hba]
  have hkey : F16.CoxeterMatrix.geometricForm M (simpleRoot i) a =
      -μ * F16.CoxeterMatrix.geometricForm M (simpleRoot i) b := by linarith
  rw [hkey]
  ring

/-- `B(σ(g) u, y) = B(u, σ(g⁻¹) y)`. -/
theorem lp_form_move (cs : CoxeterSystem M W) (g : W) (u y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g u) y =
      F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs g⁻¹ y) := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation cs g u) y
  rw [F16.Glue.geometricRepresentation_inv_apply_apply] at h
  exact h.symm

/-- `B(s a + t b, a + b) = (s + t)(1 - μ)`. -/
theorem lp_form_ab [Fintype B] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (F16.Glue.toF9 χ) a b μ) (s t : ℝ) :
    F16.CoxeterMatrix.geometricForm M (s • a + t • b) (a + b) = (s + t) * (1 - μ) := by
  have haa : F16.CoxeterMatrix.geometricForm M a a = 1 := hP.form_aa
  have hbb : F16.CoxeterMatrix.geometricForm M b b = 1 := hP.form_bb
  have hab : F16.CoxeterMatrix.geometricForm M a b = -μ := hP.form_ab
  have hba : F16.CoxeterMatrix.geometricForm M b a = -μ := by
    rw [F16.Glue.geometricForm_comm]
    exact hab
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa, hbb, hab, hba]
  ring

/-- `u_m + u_{m+1} > 0` for `m < p` at `μ = cos (π / p)`. -/
theorem lp_planeSeq_pos {p m : ℕ} (hp : 2 ≤ p) (hm : m < p) :
    0 < F9.planeSeq (Real.cos (Real.pi / p)) m + F9.planeSeq (Real.cos (Real.pi / p)) (m + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hθ0 : 0 < Real.pi / p := div_pos Real.pi_pos hp0
  have hθ1 : Real.pi / p < Real.pi := by
    rw [div_lt_iff₀ hp0]
    have : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi / p) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have e1 := F9.PlaneAlg.planeSeq_mul_sin' (Real.pi / p) m
  have e2 := F9.PlaneAlg.planeSeq_mul_sin' (Real.pi / p) (m + 1)
  have hmle : (m : ℝ) * (Real.pi / p) < Real.pi := by
    have : (m : ℝ) < p := by exact_mod_cast hm
    rw [mul_div_assoc', div_lt_iff₀ hp0]
    nlinarith [Real.pi_pos]
  have hm1le : ((m + 1 : ℕ) : ℝ) * (Real.pi / p) ≤ Real.pi := by
    have : ((m + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hm
    rw [mul_div_assoc', div_le_iff₀ hp0]
    nlinarith [Real.pi_pos]
  have hs1 : 0 ≤ Real.sin ((m : ℝ) * (Real.pi / p)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hmle.le
  have hs2 : 0 ≤ Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi / p)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hm1le
  have hsum : 0 < Real.sin ((m : ℝ) * (Real.pi / p)) + Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi / p)) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have : Real.sin (((0 + 1 : ℕ) : ℝ) * (Real.pi / p)) = Real.sin (Real.pi / p) := by
        rw [Nat.zero_add, Nat.cast_one, one_mul]
      rw [this]
      linarith
    · have : 0 < Real.sin ((m : ℝ) * (Real.pi / p)) := by
        apply Real.sin_pos_of_pos_of_lt_pi _ hmle
        have : (0 : ℝ) < m := by exact_mod_cast h0
        positivity
      linarith
  rw [← e1, ← e2] at hsum
  by_contra hneg
  have hle : F9.planeSeq (Real.cos (Real.pi / p)) m + F9.planeSeq (Real.cos (Real.pi / p)) (m + 1) ≤ 0 :=
    not_lt.mp hneg
  nlinarith

/-- The block roots of the plane case: `σ(g_c(m)) α_i` is positive for `m < h`, `i` of colour `col_c(m)`. -/
theorem lp_pos_plane [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {a b : B →₀ ℝ}
    {p : ℕ} (hP : F9.IsPlane cs (F16.Glue.toF9 χ) a b (Real.cos (Real.pi / p))) (hp : 2 ≤ p)
    (c : Bool) {m : ℕ} (hm : m < p) {i : B} (hi : χ.colour i = lpCol c m) :
    IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) (simpleRoot i)) := by
  have hC : ∀ k, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot k) (a + b) :=
    F9.Word.add_mem_openChamber cs (F16.Glue.toF9 χ) hP
  have hμ1 : Real.cos (Real.pi / p) < 1 := hP.mu_lt_one
  have hseq := lp_planeSeq_pos hp hm
  have hroot : F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) (simpleRoot i) ∈ roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs _ (F16.Glue.simpleRoot_mem_roots cs i)
  have hab1 : lpInP a b (a + b) := ⟨1, 1, by rw [one_smul, one_smul]⟩
  have hinvP := lpInP_inv hP m c (a + b) hab1
  apply lp_nonneg_of_form_pos cs hroot hC
  rw [lp_form_move]
  -- the black and the white case
  have hblack : χ.colour i = true →
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m)⁻¹ (a + b)) =
        F16.CoxeterMatrix.geometricForm M (simpleRoot i) a *
          F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) a) (a + b) := by
    intro hb
    rw [lp_form_black hP hb hinvP, lp_form_move]
  have hwhite : χ.colour i = false →
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m)⁻¹ (a + b)) =
        F16.CoxeterMatrix.geometricForm M (simpleRoot i) b *
          F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) b) (a + b) := by
    intro hw
    rw [lp_form_white hP hw hinvP, lp_form_move]
  have hposa : χ.colour i = true → 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) a := by
    intro hb
    have h1 := hC i
    rw [lp_form_black hP hb hab1] at h1
    have h2 : F16.CoxeterMatrix.geometricForm M a (a + b) = 1 - Real.cos (Real.pi / p) := by
      have haa : F16.CoxeterMatrix.geometricForm M a a = 1 := hP.form_aa
      have hab : F16.CoxeterMatrix.geometricForm M a b = -Real.cos (Real.pi / p) := hP.form_ab
      rw [map_add, haa, hab]
      ring
    rw [h2] at h1
    exact pos_of_mul_pos_left h1 (by linarith)
  have hposb : χ.colour i = false → 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) b := by
    intro hw
    have h1 := hC i
    rw [lp_form_white hP hw hab1] at h1
    have h2 : F16.CoxeterMatrix.geometricForm M b (a + b) = 1 - Real.cos (Real.pi / p) := by
      have hbb : F16.CoxeterMatrix.geometricForm M b b = 1 := hP.form_bb
      have hab : F16.CoxeterMatrix.geometricForm M a b = -Real.cos (Real.pi / p) := hP.form_ab
      have hba : F16.CoxeterMatrix.geometricForm M b a = -Real.cos (Real.pi / p) := by
        rw [F16.Glue.geometricForm_comm]
        exact hab
      rw [map_add, hba, hbb]
      ring
    rw [h2] at h1
    exact pos_of_mul_pos_left h1 (by linarith)
  have hfac : 0 < (F9.planeSeq (Real.cos (Real.pi / p)) m + F9.planeSeq (Real.cos (Real.pi / p)) (m + 1)) *
      (1 - Real.cos (Real.pi / p)) := mul_pos hseq (by linarith)
  have hA := F9.PlaneAlg.altProd_apply_black' cs (F16.Glue.toF9 χ) hP m
  have hW := F9.PlaneAlg.altProd_apply_white' cs (F16.Glue.toF9 χ) hP m
  rw [← F16.Glue.altProd_eq_F9] at hA hW
  have hA' : F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true m) (if Even m then a else b) =
      F9.planeSeq (Real.cos (Real.pi / p)) (m + 1) • a + F9.planeSeq (Real.cos (Real.pi / p)) m • b := hA
  have hW' : F16.CoxeterSystem.geometricRepresentation cs (lpWord χ false m) (if Even m then b else a) =
      F9.planeSeq (Real.cos (Real.pi / p)) m • a + F9.planeSeq (Real.cos (Real.pi / p)) (m + 1) • b := hW
  unfold lpCol at hi
  cases c <;> by_cases hev : Even m
  · -- word starts white, m even: i white
    rw [ite_eq_left hev] at hi hW'
    rw [hwhite hi, hW', lp_form_ab hP]
    have := hposb hi
    have : (F9.planeSeq (Real.cos (Real.pi / p)) m + F9.planeSeq (Real.cos (Real.pi / p)) (m + 1)) =
        (F9.planeSeq (Real.cos (Real.pi / p)) m + F9.planeSeq (Real.cos (Real.pi / p)) (m + 1)) := rfl
    positivity
  · -- word starts white, m odd: i black
    rw [ite_eq_right hev] at hi hW'
    rw [hblack hi, hW', lp_form_ab hP]
    have := hposa hi
    positivity
  · -- word starts black, m even: i black
    rw [ite_eq_left hev] at hi hA'
    rw [hblack hi, hA', lp_form_ab hP, add_comm (F9.planeSeq _ (m + 1))]
    have := hposa hi
    positivity
  · -- word starts black, m odd: i white
    rw [ite_eq_right hev] at hi hA'
    rw [hwhite hi, hA', lp_form_ab hP, add_comm (F9.planeSeq _ (m + 1))]
    have := hposb hi
    positivity

theorem lp_order_pos [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : 0 < χ.order :=
  orderOf_pos _

theorem lp_longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot (F16.opp cs Set.univ i) :=
  F9.longest_simpleRoot cs i

theorem lp_opp_involutive [Finite W] (cs : CoxeterSystem M W) : Function.Involutive (F16.opp cs Set.univ) :=
  (F9.opp_univ_involutive cs).1

theorem lp_longest_inv [Finite W] (cs : CoxeterSystem M W) : (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  F9.Glue.longest_inv cs

/-- `w₀` sends a positive root to a root that is not positive. -/
theorem lp_longest_neg [Finite W] (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) (hpos : IsNonneg β) :
    ¬ IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) := by
  have h1 := (F9.Glue.longest_roots_univ cs).1
  have h2 := (Set.ext_iff.mp h1 (F16.CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β)).mp ⟨β, ⟨hβ, hpos⟩, rfl⟩
  intro hnn
  exact (F9.Glue.root_nonneg_or_nonpos cs _ h2.1).2 ⟨hnn, h2.2⟩

/-- `ι` keeps the colours iff `h` is even, and swaps them iff `h` is odd. -/
theorem lp_CC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (Even χ.order → ∀ i, χ.colour (F16.opp cs Set.univ i) = χ.colour i) ∧
      (¬ Even χ.order → ∀ i, χ.colour (F16.opp cs Set.univ i) ≠ χ.colour i) := by
  have h := F9.lemmaCC cs ((F16.Glue.isIrreducible_iff_F9 M).mp hirr) (F16.Glue.toF9 χ)
  exact ⟨fun he => h.1.mp he, fun hne => h.2.1.mp (Nat.not_even_iff_odd.mp hne)⟩

theorem lpCol_one (c : Bool) : lpCol c 1 = !c := by
  have h := lpCol_succ c 0
  rw [lpCol_zero] at h
  exact h

theorem lpWord_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) :
    lpWord χ c 1 = χ.prod c := by
  have h := lpWord_succ χ c 0
  rw [lpWord_zero, mul_one] at h
  exact h

/-- POS: the block roots `σ(g_c(m)) α_i` (`m < h`, `i` of colour `col_c(m)`) are positive. -/
theorem lp_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (c : Bool) {m : ℕ} (hm : m < χ.order) {i : B} (hi : χ.colour i = lpCol c m) :
    IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) (simpleRoot i)) := by
  classical

  rcases F9.Plane.exists_plane' cs ((F16.Glue.isIrreducible_iff_F9 M).mp hirr) (F16.Glue.toF9 χ) with
    h1 | ⟨a, b, μ, hP, -⟩
  · have hord : χ.order = 2 := (F9.Word.awWord_rank_one' cs (F16.Glue.toF9 χ) h1).2
    rw [hord] at hm
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [lpWord_zero, F16.Glue.geometricRepresentation_one_apply]
      exact isNonneg_simpleRoot i
    · rw [lpWord_one]
      have hc : χ.colour i = !c := by rw [hi, lpCol_one]
      refine (prod_pos χ c (F16.Glue.simpleRoot_mem_roots cs i) (isNonneg_simpleRoot i) ?_).2.1
      rintro ⟨j, hj, hji⟩
      have hij := simpleRoot_inj hji
      subst hij
      rw [hc] at hj
      cases c <;> cases hj
  · obtain ⟨p, hp, rfl⟩ := F9.Angle.angle' cs (F16.Glue.toF9 χ) hP
    have hord : χ.order = p := (F9.Word.awWord_of_plane' cs (F16.Glue.toF9 χ) hP).2
    rw [hord] at hm
    exact lp_pos_plane hP hp c hm hi

theorem lp_disj_lt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (c : Bool) {m m' : ℕ} (hlt : m < m') (hm' : m' < χ.order) {i i' : B}
    (hi : χ.colour i = lpCol c m) (hi' : χ.colour i' = lpCol c m')
    (heq : F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) (simpleRoot i) =
      F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m') (simpleRoot i')) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, m' = m + (n + 1) := ⟨m' - m - 1, by omega⟩
  rw [lpWord_add, F16.Glue.geometricRepresentation_mul_apply] at heq
  have h1 := F16.Glue.geometricRepresentation_apply_injective cs _ heq
  rw [lpWord_succ, F16.Glue.geometricRepresentation_mul_apply] at h1
  have h2 : F16.CoxeterSystem.geometricRepresentation cs (lpWord χ (!lpCol c m) n) (simpleRoot i') = -simpleRoot i := by
    have h3 := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (lpCol c m))) h1
    rw [prod_apply_prod, prod_simpleRoot χ hi] at h3
    exact h3.symm
  have hpos := lp_pos cs hirr χ (!lpCol c m) (m := n) (by omega) (i := i')
    (by rw [hi', ← lpCol_add, lpCol_succ'])
  rw [h2] at hpos
  exact nonneg_ne_neg_simpleRoot hpos i rfl

/-- the block roots of positions `< h` are pairwise distinct. -/
theorem lp_disj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (c : Bool) {m m' : ℕ} (hm : m < χ.order) (hm' : m' < χ.order) {i i' : B}
    (hi : χ.colour i = lpCol c m) (hi' : χ.colour i' = lpCol c m')
    (heq : F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) (simpleRoot i) =
      F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m') (simpleRoot i')) : m = m' ∧ i = i' := by
  rcases lt_trichotomy m m' with h | rfl | h
  · exact (lp_disj_lt cs hirr χ c h hm' hi hi' heq).elim
  · exact ⟨rfl, simpleRoot_inj (F16.Glue.geometricRepresentation_apply_injective cs _ heq)⟩
  · exact (lp_disj_lt cs hirr χ c h hm hi' hi heq.symm).elim

/-- every positive root is a block root of a position `< h` (the AW word is `w₀`). -/
theorem lp_cover [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (c : Bool) {β : B →₀ ℝ} (hβ : β ∈ roots cs) (hpos : IsNonneg β) :
    ∃ m, m < χ.order ∧ ∃ i, χ.colour i = lpCol c m ∧
      β = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c m) (simpleRoot i) := by
  classical
  have hroot : ∀ k, F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c k)⁻¹ β ∈ roots cs := fun k =>
    F16.Glue.geometricRepresentation_mem_roots cs _ hβ
  have hh := lp_order_pos χ
  have htop : ¬ IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c (χ.order - 1 + 1))⁻¹ β) := by
    rw [Nat.sub_add_cancel hh, lpWord_order cs hirr χ c, lp_longest_inv cs]
    exact lp_longest_neg cs hβ hpos
  have hex : ∃ k, ¬ IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c (k + 1))⁻¹ β) := ⟨χ.order - 1, htop⟩
  have hkspec := Nat.find_spec hex
  have hkmin : ∀ j < Nat.find hex, ¬¬ IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c (j + 1))⁻¹ β) :=
    fun j hj => Nat.find_min hex hj
  have hkle := Nat.find_min' hex htop
  generalize Nat.find hex = k at hkspec hkmin hkle
  have hknn : IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c k)⁻¹ β) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, lpWord_zero, inv_one, F16.Glue.geometricRepresentation_one_apply]
      exact hpos
    · have h1 := hkmin (k - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h1
      exact not_not.mp h1
  rw [lpWord_succ_right, mul_inv_rev, lpProd_inv, F16.Glue.geometricRepresentation_mul_apply] at hkspec
  by_cases hmem : ∃ j, χ.colour j = lpCol c k ∧ F16.CoxeterSystem.geometricRepresentation cs (lpWord χ c k)⁻¹ β = simpleRoot j
  · obtain ⟨j, hj, hjeq⟩ := hmem
    refine ⟨k, by omega, j, hj, ?_⟩
    rw [← hjeq, F16.Glue.geometricRepresentation_apply_inv_apply]
  · exact absurd (prod_pos χ (lpCol c k) (hroot k) hknn hmem).2.1 hkspec

/-- every white simple root is the block root of position `h - 1` of the black word. -/
theorem lp_top_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {j : B} (hj : χ.colour j = false) :
    ∃ j', χ.colour j' = lpCol true (χ.order - 1) ∧
      simpleRoot j = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true (χ.order - 1)) (simpleRoot j') := by
  have hh := lp_order_pos χ
  have hCC := lp_CC cs hirr χ
  have hinv := lp_opp_involutive cs
  have hcol : χ.colour (F16.opp cs Set.univ j) = lpCol true (χ.order - 1) := by
    unfold lpCol
    by_cases hev : Even χ.order
    · have h1 : ¬ Even (χ.order - 1) := by
        have h2 : Even (χ.order - 1 + 1) := by rwa [Nat.sub_add_cancel hh]
        exact Nat.even_add_one.mp h2
      rw [ite_eq_right h1]
      exact (hCC.1 hev j).trans hj
    · have h1 : Even (χ.order - 1) := by
        by_contra h2
        apply hev
        rw [← Nat.sub_add_cancel hh]
        exact Nat.even_add_one.mpr h2
      rw [ite_eq_left h1]
      have h3 := hCC.2 hev j
      rw [hj] at h3
      cases h : χ.colour (F16.opp cs Set.univ j)
      · exact absurd h h3
      · rfl
  refine ⟨F16.opp cs Set.univ j, hcol, ?_⟩
  have hw : lpWord χ true (χ.order - 1) = longest cs Set.univ * χ.prod (lpCol true (χ.order - 1)) := by
    have h1 := lpWord_succ_right χ true (χ.order - 1)
    rw [Nat.sub_add_cancel hh, lpWord_order cs hirr χ true] at h1
    rw [h1, mul_assoc, prod_mul_self, mul_one]
  rw [hw, F16.Glue.geometricRepresentation_mul_apply, prod_simpleRoot χ hcol, map_neg, lp_longest_simpleRoot cs,
    hinv j, neg_neg]

/-- `ι i` is black iff `i` has the colour of position `h` of the black word. -/
theorem lp_top_colour [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (i : B) :
    χ.colour (F16.opp cs Set.univ i) = true ↔ χ.colour i = lpCol true χ.order := by
  have hCC := lp_CC cs hirr χ
  unfold lpCol
  by_cases hev : Even χ.order
  · rw [ite_eq_left hev, hCC.1 hev i]
  · rw [ite_eq_right hev]
    have h3 := hCC.2 hev i
    constructor
    · intro h2
      rw [h2] at h3
      cases h1 : χ.colour i
      · rfl
      · exact absurd h1.symm h3
    · intro h1
      cases h2 : χ.colour (F16.opp cs Set.univ i)
      · exact absurd (h2.trans h1.symm) h3
      · rfl

theorem lp_rphi_negWhite' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = false) :
    Rphi χ (-simpleRoot j) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot j) := by
  rw [rphi_negWhite χ hj, F16.Glue.geometricRepresentation_mul_apply, map_neg, prod_simpleRoot χ hj, neg_neg]

/-- `R = c` on the block roots of positions `k ≤ h - 2`. -/
theorem lp_rphi_block [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {k : ℕ} (hk : k + 2 ≤ χ.order) {i : B} (hi : χ.colour i = lpCol true k) :
    Rphi χ (F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true k) (simpleRoot i)) =
      F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true (k + 2)) (simpleRoot i) := by
  have hpos := lp_pos cs hirr χ true (by omega : k < χ.order) hi
  have h1 : ¬ ∃ j, χ.colour j = false ∧
      F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true k) (simpleRoot i) = simpleRoot j := by
    rintro ⟨j, hj, hjeq⟩
    obtain ⟨j', hj', hj'eq⟩ := lp_top_white cs hirr χ hj
    rw [hj'eq] at hjeq
    have := (lp_disj cs hirr χ true (by omega) (by omega) hi hj' hjeq).1
    omega
  have h2 : ¬ ∃ j, χ.colour j = true ∧
      F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true k) (simpleRoot i) = -simpleRoot j := by
    rintro ⟨j, -, hj⟩
    exact nonneg_ne_neg_simpleRoot hpos j hj
  unfold Rphi
  rw [ite_eq_right h1, ite_eq_right h2, lpWord_two_add, Bool.not_true]
  simp only [F16.Glue.geometricRepresentation_mul_apply]

theorem lp_lev0 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ (0 + 1) ↔
      ∃ i, χ.colour i = lpCol true 0 ∧ a = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true 0) (simpleRoot i) := by
  rw [lpCol_zero, lpWord_zero]
  simp only [F16.Glue.geometricRepresentation_one_apply]
  exact F16.RkVertex.mem_lev_one χ a

theorem lp_lev1 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ (1 + 1) ↔
      ∃ i, χ.colour i = lpCol true 1 ∧ a = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true 1) (simpleRoot i) := by
  rw [lpCol_one, lpWord_one, Bool.not_true]
  refine (mem_lev_add_two χ 0 a).trans ?_
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (F16.RkVertex.mem_lev_zero χ b).1 hb
    exact ⟨j, hj, lp_rphi_negWhite' χ hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨-simpleRoot j, (F16.RkVertex.mem_lev_zero χ _).2 ⟨j, hj, rfl⟩, lp_rphi_negWhite' χ hj⟩

theorem lp_lev_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {k : ℕ} (hk : k + 2 ≤ χ.order)
    (ih : ∀ a : B →₀ ℝ,
      a ∈ lev χ (k + 1) ↔
        ∃ i, χ.colour i = lpCol true k ∧ a = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true k) (simpleRoot i))
    (a : B →₀ ℝ) :
    a ∈ lev χ (k + 2 + 1) ↔
      ∃ i, χ.colour i = lpCol true (k + 2) ∧
        a = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true (k + 2)) (simpleRoot i) := by
  rw [show k + 2 + 1 = (k + 1) + 2 by omega, mem_lev_add_two, lpCol_two]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (ih b).1 hb
    exact ⟨i, hi, lp_rphi_block cs hirr χ hk hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, (ih _).2 ⟨i, hi, rfl⟩, lp_rphi_block cs hirr χ hk hi⟩

/-- LEV: for `m ≤ h`, `lev (m + 1)` is the block of position `m` of the black word. -/
theorem lp_lev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) : m ≤ χ.order → ∀ a : B →₀ ℝ,
      (a ∈ lev χ (m + 1) ↔
        ∃ i, χ.colour i = lpCol true m ∧ a = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true m) (simpleRoot i)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | _ | k
    · exact lp_lev0 χ
    · exact lp_lev1 χ
    · exact lp_lev_step cs hirr χ hm (ih k (by omega) (by omega))

/-- `lev (h + 1) = -Π_b`. -/
theorem lp_levtop [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ (χ.order + 1) ↔ ∃ j, χ.colour j = true ∧ a = -simpleRoot j := by
  rw [lp_lev cs hirr χ χ.order le_rfl a, lpWord_order cs hirr χ true]
  have hinv := lp_opp_involutive cs
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨F16.opp cs Set.univ i, (lp_top_colour cs hirr χ i).2 hi, lp_longest_simpleRoot cs i⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨F16.opp cs Set.univ j, (lp_top_colour cs hirr χ (F16.opp cs Set.univ j)).1 (by rw [hinv j]; exact hj), ?_⟩
    rw [lp_longest_simpleRoot cs, hinv j]

theorem lp_lev_trichotomy [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {k : ℕ} (hk : k < χ.order + 2) {a : B →₀ ℝ} (ha : a ∈ lev χ k) :
    (k = 0 ∧ ∃ j, χ.colour j = false ∧ a = -simpleRoot j) ∨
      (∃ m, k = m + 1 ∧ m < χ.order ∧
        ∃ i, χ.colour i = lpCol true m ∧ a = F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true m) (simpleRoot i)) ∨
      (k = χ.order + 1 ∧ ∃ j, χ.colour j = true ∧ a = -simpleRoot j) := by
  rcases k with _ | m
  · exact Or.inl ⟨rfl, (F16.RkVertex.mem_lev_zero χ a).1 ha⟩
  · by_cases hm : m < χ.order
    · exact Or.inr (Or.inl ⟨m, rfl, hm, (lp_lev cs hirr χ m hm.le a).1 ha⟩)
    · have hm' : m = χ.order := by omega
      subst hm'
      exact Or.inr (Or.inr ⟨rfl, (lp_levtop cs hirr χ a).1 ha⟩)

theorem lp_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {k k' : ℕ} (hk : k < χ.order + 2) (hk' : k' < χ.order + 2) {a : B →₀ ℝ}
    (ha : a ∈ lev χ k) (ha' : a ∈ lev χ k') : k = k' := by
  have hnegpos : ∀ {m : ℕ} {i j : B}, m < χ.order → χ.colour i = lpCol true m →
      F16.CoxeterSystem.geometricRepresentation cs (lpWord χ true m) (simpleRoot i) ≠ -simpleRoot j := fun hm hi =>
    nonneg_ne_neg_simpleRoot (lp_pos cs hirr χ true hm hi) _
  have hnegneg : ∀ {j j' : B}, χ.colour j = false → χ.colour j' = true → -simpleRoot j ≠ -simpleRoot j' := by
    intro j j' hj hj' h
    have hjj := simpleRoot_inj (neg_inj.mp h)
    subst hjj
    rw [hj] at hj'
    cases hj'
  rcases lp_lev_trichotomy cs hirr χ hk ha with ⟨rfl, j, hj, rfl⟩ | ⟨m, rfl, hm, i, hi, rfl⟩ | ⟨rfl, j, hj, rfl⟩
  · rcases lp_lev_trichotomy cs hirr χ hk' ha' with ⟨rfl, -⟩ | ⟨m', rfl, hm', i', hi', h⟩ | ⟨rfl, j', hj', h⟩
    · rfl
    · exact absurd h.symm (hnegpos hm' hi')
    · exact absurd h (hnegneg hj hj')
  · rcases lp_lev_trichotomy cs hirr χ hk' ha' with ⟨rfl, j', hj', h⟩ | ⟨m', rfl, hm', i', hi', h⟩ | ⟨rfl, j', hj', h⟩
    · exact absurd h (hnegpos hm hi)
    · rw [(lp_disj cs hirr χ true hm hm' hi hi' h).1]
    · exact absurd h (hnegpos hm hi)
  · rcases lp_lev_trichotomy cs hirr χ hk' ha' with ⟨rfl, j', hj', h⟩ | ⟨m', rfl, hm', i', hi', h⟩ | ⟨rfl, -⟩
    · exact absurd h.symm (hnegneg hj' hj)
    · exact absurd h.symm (hnegpos hm' hi')
    · rfl

theorem lp_exists [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ k, k < χ.order + 2 ∧ a ∈ lev χ k := by
  rcases (F16.mem_aPos cs a).1 ha with ⟨hr, hp⟩ | ⟨j, rfl⟩
  · obtain ⟨m, hm, i, hi, rfl⟩ := lp_cover cs hirr χ true hr hp
    exact ⟨m + 1, by omega, (lp_lev cs hirr χ m hm.le _).2 ⟨i, hi, rfl⟩⟩
  · cases hj : χ.colour j
    · exact ⟨0, by omega, (F16.RkVertex.mem_lev_zero χ _).2 ⟨j, hj, rfl⟩⟩
    · exact ⟨χ.order + 1, by omega, (lp_levtop cs hirr χ _).2 ⟨j, hj, rfl⟩⟩

/-- The level partition (Steinberg; JV): the `h + 2` levels partition `Φ_{≥-1}`. -/
theorem lp_levPartition [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : LevPartition cs χ := by
  intro a ha
  obtain ⟨k, hk, hak⟩ := lp_exists cs hirr χ ha
  exact ⟨k, ⟨hk, hak⟩, fun k' hk' => lp_unique cs hirr χ hk'.1 hk hk'.2 hak⟩

end LevP

/--
"That the `h + 2` levels partition `Φ_{≥-1}` is a published fact (Steinberg / JV), not part of the definition",
stated as `LevPartition`. `levParity_of_levPartition` (with `rMaps` / `rInj`: `R = S ∘ τ_w` with `τ_b`, `τ_w`
involutions of `Φ_{≥-1}`), `srKey_of_levParity` (an equivalence, `levParity_iff_srKey`), `kind_equiv_SR_of_key`.
`IsIrreducible M` is needed: -/
theorem levPartition_open [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : LevPartition cs χ := by
  exact lp_levPartition cs hirr χ

end Internal

section Exports

theorem kind_equiv_SR {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (w : W)
    (v : CPFVtx B) (hv : v ∈ verts (cpf cs χ)) (hfix : Tmap χ Refl.SR w v = v) :
    (LabA χ Refl.SR v ↔ eigW cs w v 1) ∧ (LabB χ Refl.SR v ↔ eigW cs w v (-1)) := by
  exact kind_equiv_SR_of_key cs χ w v hv hfix
    (srKey_of_levParity cs χ (levParity_of_levPartition cs χ (levPartition_open cs hirr χ)))

end Exports

end KindEquivSR

end F39
