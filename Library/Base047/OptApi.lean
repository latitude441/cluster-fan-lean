/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base047.Basic
public import Library.Base047.Shared
public import Library.Base047.DiagApi
public import Library.Base047.CpfDiagApi
public import Library.Base047.HalfApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F47

namespace OptApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ### (i) Vertices of `CPF(W)` and the chosen `u` -/

/-- A vertex of `CPF(W)` is a singleton face. -/
theorem singleton_mem_of_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : {v} ∈ cpf cs χ := by
  unfold F16.verts at hv
  exact (Finset.mem_filter.mp hv).2

/-- A singleton face is a vertex. -/
theorem mem_verts_of_singleton_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {v : CPFVtx B} (hv : {v} ∈ cpf cs χ) : v ∈ verts (cpf cs χ) := by
  unfold F16.verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨{v}, hv, Finset.mem_singleton_self v⟩, hv⟩

theorem mem_verts_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    v ∈ verts (cpf cs χ) ↔ v.root ∈ aPos cs ∧
      ∃ u : W, v.pt = F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root) := by
  constructor
  · intro hv
    exact (F16.singleton_mem_cpf cs χ v).mp (singleton_mem_of_mem_verts cs χ hv)
  · intro h
    exact mem_verts_of_singleton_mem cs χ ((F16.singleton_mem_cpf cs χ v).mpr h)

/-- The chosen `u` of a point of `W x_a` (Classical.epsilon_spec). -/
theorem chooseU_spec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a y : B →₀ ℝ}
    (h : ∃ u : W, y = F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)) :
    F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y) (xv χ a) = y := by
  obtain ⟨u, hu⟩ := h
  unfold F16.chooseU
  exact Classical.epsilon_spec (p := fun u : W =>
    F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = y) ⟨u, hu.symm⟩

theorem cpfVtx_ext {v w : CPFVtx B} (h1 : v.root = w.root) (h2 : v.pt = w.pt) : v = w := by
  cases v
  cases w
  simp only at h1 h2
  rw [h1, h2]

/-- `x_a - c x_a = a`. -/
theorem xv_sub' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (F16.one_sub_cox_bijective cs χ).2 a

/-- `x_a = y` iff `y - c y = a`. -/
theorem xv_eq_iff' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a := by
  constructor
  · rintro rfl
    exact xv_sub' cs χ a
  · intro h
    apply (F16.one_sub_cox_bijective cs χ).1.1
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [xv_sub' cs χ a, h]

theorem prod_mul_self' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F20.Glue.prod_mul_self cs (F20.Glue.ofF16 χ) b

/-- `σ(c_e) (σ(c_e) v) = v`. -/
theorem prod_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, prod_mul_self',
    F16.Glue.geometricRepresentation_one_apply]

theorem prod_apply' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F20.Glue.prod_apply cs (F20.Glue.ofF16 χ) b v

/-- `c x_a = x_a - a`. -/
theorem cox_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = xv χ a - a :=
  eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp (xv_sub' cs χ a)).symm

/-- `x_{-a} = -x_a`. -/
theorem xv_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (-a) = -xv χ a := by
  rw [xv_eq_iff', map_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, xv_sub']

/-- `x_{c a} = c x_a`. -/
theorem xv_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  rw [xv_eq_iff', ← map_sub, xv_sub']

/-- `x_{c_b a} = -c_w x_a`. -/
theorem xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) := by
  rw [xv_eq_iff']
  conv_rhs => rw [← xv_sub' cs χ a]
  rw [map_neg, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    prod_prod_apply, map_sub, prod_prod_apply]
  abel

/-! ### (iii) Root reflections -/

/-- An almost positive root is a root `σ(w) α_i`. -/
theorem root_of_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) :
    ∃ (w : W) (i : B), F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = a := by
  rcases (F16.mem_aPos cs a).mp ha with h | ⟨i, rfl⟩
  · exact h.1
  · exact ⟨cs.simple i, i, F16.Glue.geometricRepresentation_simple_simpleRoot cs i⟩

/-- For a root `a`, `t_a = rootRefl a` acts by `v ↦ v - 2 B(a, v) a`, and `B(a, a) = 1`. -/
theorem rootRefl_spec (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : ∃ (w : W) (i : B), F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = a) :
    (∀ v, F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a) v =
        v - (2 * F16.CoxeterMatrix.geometricForm M a v) • a) ∧
      F16.CoxeterMatrix.geometricForm M a a = 1 := by
  obtain ⟨w, i, hwi⟩ := ha
  have hex : ∃ t, IsRootReflection cs a t := ⟨w * cs.simple i * w⁻¹, w, i, hwi, rfl⟩
  have hs : IsRootReflection cs a (rootRefl cs a) := Classical.epsilon_spec hex
  obtain ⟨w', i', hw', ht⟩ := hs
  refine ⟨fun v => ?_, ?_⟩
  · rw [ht, F16.Glue.geometricRepresentation_conj_apply, hw']
  · rw [← hw']
    exact F16.Glue.geometricForm_root_self cs w' i'

/-- `t_{-α_j} = s_j`. -/
theorem rootRefl_negSimple (cs : CoxeterSystem M W) (j : B) :
    rootRefl cs (-simpleRoot j) = cs.simple j := by
  have hj := F16.Glue.geometricRepresentation_simple_simpleRoot cs j
  have hex : ∃ t, IsRootReflection cs (-simpleRoot j) t :=
    ⟨cs.simple j * cs.simple j * (cs.simple j)⁻¹, cs.simple j, j, hj, rfl⟩
  have hs : IsRootReflection cs (-simpleRoot j) (rootRefl cs (-simpleRoot j)) :=
    Classical.epsilon_spec hex
  obtain ⟨w, i, hw, ht⟩ := hs
  rw [ht, F16.Glue.conj_eq_of_root_eq cs (hw.trans hj.symm), mul_inv_cancel_right]

/-- `B(a, x) = 1/2` when `x - σ(g) x = a` and `B(a, a) = 1` (invariance and symmetry of `B`). -/
theorem form_half (cs : CoxeterSystem M W) (g : W) {a x : B →₀ ℝ}
    (hx : x - F16.CoxeterSystem.geometricRepresentation cs g x = a)
    (haa : F16.CoxeterMatrix.geometricForm M a a = 1) :
    F16.CoxeterMatrix.geometricForm M a x = 1 / 2 := by
  subst hx
  have hinv := F16.Glue.geometricForm_geometricRepresentation cs g x x
  have hcomm := F16.Glue.geometricForm_comm (M := M) (F16.CoxeterSystem.geometricRepresentation cs g x) x
  simp only [map_sub, LinearMap.sub_apply] at haa ⊢
  linarith

/-! ### (iv) Coordinates of sums over simple roots; `c_w x_{-α_j} = s_j x_{-α_j}` for `j` white -/

theorem sum_smul_simpleRoot_apply_mem (s : Finset B) (f : B → ℝ) {k : B} (hk : k ∈ s) :
    (∑ i ∈ s, f i • simpleRoot i) k = f k := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp [F16.simpleRoot, Finsupp.single_apply, hk]

theorem sum_smul_simpleRoot_apply_not_mem (s : Finset B) (f : B → ℝ) {k : B} (hk : k ∉ s) :
    (∑ i ∈ s, f i • simpleRoot i) k = 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp [F16.simpleRoot, Finsupp.single_apply, hk]

/-- For `j` white: `2 B(α_k, x_{-α_j}) = 0` for every white `k ≠ j`, hence `c_w x_{-α_j} = s_j x_{-α_j}`. -/
theorem cw_xv_negWhite [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = false) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot j)) =
      F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (xv χ (-simpleRoot j)) := by
  set x := xv χ (-simpleRoot j) with hxdef
  set y := F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) x with hydef
  set Sw := Finset.univ.filter (fun i => χ.colour i = false) with hSw
  set Sb := Finset.univ.filter (fun i => χ.colour i = true) with hSb
  set fw : B → ℝ := fun i => 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x with hfw
  set fb : B → ℝ := fun i => 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) y with hfb
  have h1 : y = x - ∑ i ∈ Sw, fw i • simpleRoot i := prod_apply' cs χ false x
  have h2 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) y =
      y - ∑ i ∈ Sb, fb i • simpleRoot i := prod_apply' cs χ true y
  have hx : x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) y = -simpleRoot j := by
    have := xv_sub' cs χ (-simpleRoot j)
    rwa [F16.Glue.geometricRepresentation_mul_apply] at this
  have hsum : (∑ i ∈ Sw, fw i • simpleRoot i) + (∑ i ∈ Sb, fb i • simpleRoot i) = -simpleRoot j := by
    rw [← hx, h2, h1]
    abel
  have hjw : j ∈ Sw := by
    rw [hSw, Finset.mem_filter]
    exact ⟨Finset.mem_univ j, hj⟩
  have hzero : ∀ k ∈ Sw, k ≠ j → fw k = 0 := by
    intro k hk hkj
    have hkb : k ∉ Sb := by
      rw [hSb, Finset.mem_filter]
      rintro ⟨_, hkt⟩
      rw [hSw, Finset.mem_filter] at hk
      rw [hk.2] at hkt
      exact Bool.false_ne_true hkt
    have hc : ((∑ i ∈ Sw, fw i • simpleRoot i) + (∑ i ∈ Sb, fb i • simpleRoot i)) k =
        (-simpleRoot j) k := by
      rw [hsum]
    rw [Finsupp.add_apply, sum_smul_simpleRoot_apply_mem Sw fw hk,
      sum_smul_simpleRoot_apply_not_mem Sb fb hkb, add_zero] at hc
    rw [hc]
    simp [F16.simpleRoot, Ne.symm hkj]
  have hsingle : (∑ i ∈ Sw, fw i • simpleRoot i) = fw j • simpleRoot j := by
    refine Finset.sum_eq_single_of_mem j hjw ?_
    intro k hk hkj
    rw [hzero k hk hkj, zero_smul]
  rw [h1, hsingle, F16.Glue.geometricRepresentation_simple_apply]

/-! ### (v) Products over `List.range` with one nontrivial factor -/

theorem list_prod_range_ite {G : Type*} [Monoid G] (f : ℕ → G) (l : ℕ) :
    ∀ n, (∀ i, i < n → i ≠ l → f i = 1) →
      ((List.range n).map f).prod = if l < n then f l else 1 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append, List.prod_append, ih (fun i hi hil => h i (by omega) hil)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    by_cases hln : l < n
    · rw [ite_eq_left hln, ite_eq_left (show l < n + 1 by omega), h n (by omega) (by omega), mul_one]
    · rw [ite_eq_right hln, one_mul]
      by_cases hle : l = n
      · subst hle
        rw [ite_eq_left (show l < l + 1 by omega)]
      · rw [ite_eq_right (show ¬ l < n + 1 by omega), h n (by omega) (Ne.symm hle)]

/-! ### (vi) `R` keeps the vertex set -/

/-- `R a ∈ Φ_{≥-1}` and the point is in `W x_{R a}` by definition. -/
theorem rx_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : Rx χ v ∈ verts (cpf cs χ) := by
  rw [mem_verts_iff] at hv ⊢
  refine ⟨Shared.rphi_mem_aPos cs χ hv.1, chooseU χ v.root v.pt * kappa χ v.root, rfl⟩

/-- The root of `R^[k] v` is `R^[k]` of the root. -/
theorem iterate_rx_root [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) :
    ∀ k, ((Rx χ)^[k] v).root = (Rphi χ)^[k] v.root := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- on a vertex `(a, y)` of `CPF(W)`, `S(a, y) = (S a, y)` if `a ∈ Π^(0) = -Π_w` and
`(S a, -y)` otherwise. -/
theorem sx_lift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ v ∈ verts (cpf cs χ),
      (v.root ∈ lev χ 0 → Sx χ v = ⟨Sphi χ v.root, v.pt⟩) ∧
        (v.root ∉ lev χ 0 → Sx χ v = ⟨Sphi χ v.root, -v.pt⟩) := by
  intro v hv
  obtain ⟨_, hy⟩ := (mem_verts_iff cs χ v).mp hv
  have hU := chooseU_spec χ hy
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · -- `a = -α_j`, `j` white: `S a = a`, `λ_a = s_j c_w`, `σ(s_j c_w) x_a = x_a`
    have h0' := h0
    rw [Shared.lev_zero] at h0'
    obtain ⟨j, hj, haj⟩ := h0'
    have hS : Sphi χ v.root = v.root := by
      unfold F16.Sphi
      rw [ite_eq_left ⟨j, hj, haj⟩]
    have hlam : lam χ v.root = cs.simple j * χ.prod false := by
      unfold F16.lam F16.lvlFactor
      rw [ite_eq_left h0, haj, rootRefl_negSimple]
    have key : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt * lam χ v.root)
        (xv χ (Sphi χ v.root)) = v.pt := by
      rw [hS, hlam, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
        haj, cw_xv_negWhite cs χ hj, ← F16.Glue.geometricRepresentation_mul_apply cs (cs.simple j),
        cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply, ← haj, hU]
    show (⟨Sphi χ v.root, F16.CoxeterSystem.geometricRepresentation cs
        (chooseU χ v.root v.pt * lam χ v.root) (xv χ (Sphi χ v.root))⟩ : CPFVtx B) = ⟨Sphi χ v.root, v.pt⟩
    rw [key]
  · -- `a ∉ Π^(0)`: `λ_a = c_w`, `S a = c_b a`, `x_{c_b a} = -c_w x_a`
    have hlam : lam χ v.root = χ.prod false := by
      unfold F16.lam F16.lvlFactor
      rw [ite_eq_right h0, one_mul]
    have key : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt * lam χ v.root)
        (xv χ (Sphi χ v.root)) = -v.pt := by
      rw [Shared.sphi_of_not_mem_lev_zero χ h0, hlam, xv_cb, F16.Glue.geometricRepresentation_mul_apply,
        map_neg, map_neg, prod_prod_apply, hU]
    show (⟨Sphi χ v.root, F16.CoxeterSystem.geometricRepresentation cs
        (chooseU χ v.root v.pt * lam χ v.root) (xv χ (Sphi χ v.root))⟩ : CPFVtx B) = ⟨Sphi χ v.root, -v.pt⟩
    rw [key]

/-- on a vertex `(a, y)` of `CPF(W)`, `R(a, y) = (R a, -y)` if `a` lies on a top
level `Π^(h) ∪ Π^(h+1)` and `(R a, y)` otherwise. -/
theorem rx_lift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    ∀ v ∈ verts (cpf cs χ),
      (v.root ∈ lev χ χ.order ∪ lev χ (χ.order + 1) → Rx χ v = ⟨Rphi χ v.root, -v.pt⟩) ∧
        (v.root ∉ lev χ χ.order ∪ lev χ (χ.order + 1) → Rx χ v = ⟨Rphi χ v.root, v.pt⟩) := by
  intro v hv
  obtain ⟨ha, hy⟩ := (mem_verts_iff cs χ v).mp hv
  have hU := chooseU_spec χ hy
  obtain ⟨l, ⟨hl, hal⟩, _⟩ := hL.2.1 v.root ha
  refine ⟨fun htop => ?_, fun htop => ?_⟩
  · -- top level: `κ_a = 1`, `R a = -a`, `x_{-a} = -x_a`
    have hR : Rphi χ v.root = -v.root := Shared.rphi_top cs χ hL htop
    have hk : kappa χ v.root = 1 := by
      unfold F16.kappa
      apply List.prod_eq_one
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' : i < χ.order := List.mem_range.mp hi
      unfold F16.lvlFactor
      rw [ite_eq_right]
      intro hai
      rcases htop with ht | ht
      · have := Shared.lev_unique cs χ hL (by omega) (by omega) hai ht
        omega
      · have := Shared.lev_unique cs χ hL (by omega) le_rfl hai ht
        omega
    have key : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt * kappa χ v.root)
        (xv χ (Rphi χ v.root)) = -v.pt := by
      rw [hk, mul_one, hR, xv_neg, map_neg, hU]
    show (⟨Rphi χ v.root, F16.CoxeterSystem.geometricRepresentation cs
        (chooseU χ v.root v.pt * kappa χ v.root) (xv χ (Rphi χ v.root))⟩ : CPFVtx B) = ⟨Rphi χ v.root, -v.pt⟩
    rw [key]
  · -- level `l < h`: `κ_a = t_a`, `R a = c a`, `x_{c a} = c x_a`, `σ(t_a c) x_a = x_a`
    have hlh : l < χ.order := by
      by_contra hcon
      apply htop
      rcases (show l = χ.order ∨ l = χ.order + 1 by omega) with rfl | rfl
      · exact Or.inl hal
      · exact Or.inr hal
    have hR : Rphi χ v.root =
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v.root :=
      Shared.rphi_low cs χ hL hlh hal
    have hk : kappa χ v.root = rootRefl cs v.root := by
      unfold F16.kappa
      rw [list_prod_range_ite (lvlFactor χ v.root) l χ.order ?_, ite_eq_left hlh]
      · unfold F16.lvlFactor
        rw [ite_eq_left hal]
      · intro i hi hil
        unfold F16.lvlFactor
        rw [ite_eq_right]
        intro hai
        exact hil (Shared.lev_unique cs χ hL (by omega) hl hai hal)
    obtain ⟨htv, haa⟩ := rootRefl_spec cs (root_of_mem_aPos cs ha)
    have hx := xv_sub' cs χ v.root
    have hBx := form_half cs (χ.prod true * χ.prod false) hx haa
    have hcx : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v.root) =
        xv χ v.root - v.root := cox_xv cs χ v.root
    have hrefl : F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs v.root)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v.root)) =
          xv χ v.root := by
      rw [hcx, htv, map_sub, hBx, haa]
      module
    have key : F16.CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt * kappa χ v.root)
        (xv χ (Rphi χ v.root)) = v.pt := by
      rw [hk, hR, xv_cox, F16.Glue.geometricRepresentation_mul_apply, hrefl, hU]
    show (⟨Rphi χ v.root, F16.CoxeterSystem.geometricRepresentation cs
        (chooseU χ v.root v.pt * kappa χ v.root) (xv χ (Rphi χ v.root))⟩ : CPFVtx B) = ⟨Rphi χ v.root, v.pt⟩
    rw [key]

theorem half_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) (heven : Even χ.order) :
    ∀ v ∈ verts (cpf cs χ), (Rx χ)^[(χ.order + 2) / 2] v =
      ⟨-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) v.root), -v.pt⟩ := by
  intro v hv
  have ha : v.root ∈ aPos cs := ((mem_verts_iff cs χ v).mp hv).1
  obtain ⟨k0, ⟨hk0L, hk0top⟩, hk0uniq⟩ := HalfApi.top_once cs χ hL heven v.root ha

  have key : ∀ k, k ≤ (χ.order + 2) / 2 → (Rx χ)^[k] v ∈ verts (cpf cs χ) ∧
      ((Rx χ)^[k] v).pt = if k0 < k then -v.pt else v.pt := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hv, ?_⟩
      rw [ite_eq_right (Nat.not_lt_zero k0)]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨hvk, hpk⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨rx_mem_verts cs χ hvk, ?_⟩
      have hl := rx_lift cs χ hL _ hvk
      have hroot := iterate_rx_root χ v k
      by_cases hkk : k = k0
      · subst hkk
        have htop : ((Rx χ)^[k] v).root ∈ lev χ χ.order ∪ lev χ (χ.order + 1) := by
          rw [hroot]
          exact hk0top
        rw [hl.1 htop, hpk, ite_eq_right (lt_irrefl k), ite_eq_left (Nat.lt_succ_self k)]
      · have hntop : ((Rx χ)^[k] v).root ∉ lev χ χ.order ∪ lev χ (χ.order + 1) := by
          rw [hroot]
          intro h
          exact hkk (hk0uniq k ⟨by omega, h⟩)
        rw [hl.2 hntop]
        show ((Rx χ)^[k] v).pt = if k0 < k + 1 then -v.pt else v.pt
        rw [hpk]
        by_cases hlt : k0 < k
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  have hfin := (key ((χ.order + 2) / 2) le_rfl).2
  apply cpfVtx_ext
  · rw [iterate_rx_root]
    exact HalfApi.rhalf cs hirr χ hL heven v.root ha
  · rw [hfin, ite_eq_left hk0L]

theorem diag_rx_sx [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ v ∈ verts (cpf cs χ), dact δ (Sx χ v) = Sx χ (dact δ v)) ∧
      (LevelsL1 χ → ∀ v ∈ verts (cpf cs χ), dact δ (Rx χ v) = Rx χ (dact δ v)) := by
  have hbij := (CpfDiagApi.diag_cpf cs χ δ hδM hδc).2.1.1
  have hinj : Function.Injective (Finsupp.mapDomain δ : (B →₀ ℝ) → (B →₀ ℝ)) :=
    Finsupp.mapDomain_injective δ.injective
  -- `δ a ∈ Π^(i) ↔ a ∈ Π^(i)` (DiagApi.diag_lev and injectivity of `δ` on `V`)
  have hlev : ∀ (i : ℕ) (a : B →₀ ℝ), Finsupp.mapDomain δ a ∈ lev χ i ↔ a ∈ lev χ i := by
    intro i a
    constructor
    · intro h
      rw [← DiagApi.diag_lev cs χ δ hδM hδc i] at h
      exact hinj.mem_set_image.mp h
    · intro h
      rw [← DiagApi.diag_lev cs χ δ hδM hδc i]
      exact Set.mem_image_of_mem _ h
  have hverts : ∀ v ∈ verts (cpf cs χ), dact δ v ∈ verts (cpf cs χ) := fun v hv =>
    Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hv))
  refine ⟨fun v hv => ?_, fun hL v hv => ?_⟩
  · have hv' := hverts v hv
    have hroot : (dact δ v).root = Finsupp.mapDomain δ v.root := rfl
    by_cases h0 : v.root ∈ lev χ 0
    · have h0' : (dact δ v).root ∈ lev χ 0 := by
        rw [hroot]
        exact (hlev 0 v.root).mpr h0
      rw [(sx_lift cs χ v hv).1 h0, (sx_lift cs χ _ hv').1 h0']
      show (⟨Finsupp.mapDomain δ (Sphi χ v.root), Finsupp.mapDomain δ v.pt⟩ : CPFVtx B) =
        ⟨Sphi χ (Finsupp.mapDomain δ v.root), Finsupp.mapDomain δ v.pt⟩
      rw [Shared.l0_sphi cs χ δ hδM hδc]
    · have h0' : (dact δ v).root ∉ lev χ 0 := by
        rw [hroot]
        exact fun h => h0 ((hlev 0 v.root).mp h)
      rw [(sx_lift cs χ v hv).2 h0, (sx_lift cs χ _ hv').2 h0']
      show (⟨Finsupp.mapDomain δ (Sphi χ v.root), Finsupp.mapDomain δ (-v.pt)⟩ : CPFVtx B) =
        ⟨Sphi χ (Finsupp.mapDomain δ v.root), -Finsupp.mapDomain δ v.pt⟩
      rw [Shared.l0_sphi cs χ δ hδM hδc, Shared.mapDomain_neg]
  · have hv' := hverts v hv
    have hroot : (dact δ v).root = Finsupp.mapDomain δ v.root := rfl
    have htop_iff : (dact δ v).root ∈ lev χ χ.order ∪ lev χ (χ.order + 1) ↔
        v.root ∈ lev χ χ.order ∪ lev χ (χ.order + 1) := by
      rw [hroot, Set.mem_union, Set.mem_union, hlev, hlev]
    by_cases ht : v.root ∈ lev χ χ.order ∪ lev χ (χ.order + 1)
    · rw [(rx_lift cs χ hL v hv).1 ht, (rx_lift cs χ hL _ hv').1 (htop_iff.mpr ht)]
      show (⟨Finsupp.mapDomain δ (Rphi χ v.root), Finsupp.mapDomain δ (-v.pt)⟩ : CPFVtx B) =
        ⟨Rphi χ (Finsupp.mapDomain δ v.root), -Finsupp.mapDomain δ v.pt⟩
      rw [Shared.l0_rphi cs χ δ hδM hδc, Shared.mapDomain_neg]
    · rw [(rx_lift cs χ hL v hv).2 ht, (rx_lift cs χ hL _ hv').2 (fun h => ht (htop_iff.mp h))]
      show (⟨Finsupp.mapDomain δ (Rphi χ v.root), Finsupp.mapDomain δ v.pt⟩ : CPFVtx B) =
        ⟨Rphi χ (Finsupp.mapDomain δ v.root), Finsupp.mapDomain δ v.pt⟩
      rw [Shared.l0_rphi cs χ δ hδM hδc]

end Exports

end OptApi

end F47
