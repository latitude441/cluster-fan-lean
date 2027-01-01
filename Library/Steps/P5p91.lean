/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base016.Main
public import Library.Base044.Bridge
public import Library.Base044.Vert
public import Library.Base044.RLift
public import Library.Base044.OptApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P91

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

open Classical in
/-- **Proposition 9.1 of the earlier paper on fixed complexes and folded associahedra** (every `m ≥ 3`): every face of `K(F, u)` has at most one vertex (atom), and the
number of vertices is `m` for `u = 1` and, when `m` is even, for `u = -1 = (s_0 s_1)^(m/2)`; `3` for a reflection when
`m` is odd and `2` when `m` is even; `0` for every other rotation. -/
def PROP91 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (W : Type) [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (F : Refl) (u : W),
    (∀ s ∈ Kfw cs χ F u, s.card ≤ 1) ∧
      (verts (Kfw cs χ F u)).card =
        (if u = 1 then m
         else if Even m ∧ u = (cs.simple 0 * cs.simple 1) ^ (m / 2) then m
         else if cs.IsReflection u then (if Even m then 2 else 3) else 0)

/-- Proposition 9.1 of the earlier paper on fixed complexes and folded associahedra for every `m ≥ 3`. -/
def UNIT_P5P91 : Prop := PROP91

end P5P91

namespace HXP5P91Aux

open F1 F16

local notation:max "rotation(" cs ")" => (CoxeterSystem.simple cs 0 * CoxeterSystem.simple cs 1)
local notation:max "rowDet(" x ", " y ")" => Matrix.det !![x 0, x 1; y 0, y 1]
local notation:max "fixedOrbit(" cs ", " x ", " v ")" =>
  Set.Finite.toFinset (Set.Finite.inter_of_left
    (Set.finite_range (fun g => F16.CoxeterSystem.geometricRepresentation cs g x))
    (Function.fixedPoints (F16.CoxeterSystem.geometricRepresentation cs v)))

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## 1. The dihedral Coxeter matrix and its colourings -/

theorem I_apply_01 (k : ℕ) : (CoxeterMatrix.I k) 0 1 = k + 2 := by
  first
  | rfl
  | simp [CoxeterMatrix.I]

section Dih

variable {m : ℕ} {W : Type} [Group W]

/-- The two nodes of `I_2(m)`, `m ≥ 3`, have different colours (the simple reflections do not commute). -/
theorem colour_ne (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) :
    χ.colour 0 ≠ χ.colour 1 := by
  intro h
  have hc := χ.comm 0 1 h
  have h2 : (cs.simple 0 * cs.simple 1) ^ 2 = 1 := by
    calc (cs.simple 0 * cs.simple 1) ^ 2 = cs.simple 0 * (cs.simple 1 * cs.simple 0) * cs.simple 1 := by
          rw [pow_two]; simp only [mul_assoc]
      _ = cs.simple 0 * (cs.simple 0 * cs.simple 1) * cs.simple 1 := by rw [← hc.eq]
      _ = 1 := by simp [mul_assoc]
  have hd := orderOf_dvd_of_pow_eq_one h2
  rw [F16.Glue.orderOf_simple_mul_simple cs 0 1, I_apply_01] at hd
  have := Nat.le_of_dvd (by norm_num) hd
  omega

theorem colour_inj (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    {i j : Fin 2} (h : χ.colour i = χ.colour j) : i = j := by
  have h01 := colour_ne hm cs χ
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h h01
  · exact absurd h.symm h01
  · rfl

theorem fin2_cases {i j : Fin 2} (hij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [ne_eq, Fin.mk.injEq] at hij ⊢
  omega

theorem exists_colour (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (e : Bool) : ∃ j, χ.colour j = e := by
  have h01 := colour_ne hm cs χ
  by_cases h : χ.colour 0 = e
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    revert h01 h
    generalize χ.colour 0 = x
    generalize χ.colour 1 = y
    intro h01 h
    cases x <;> cases y <;> cases e <;> simp_all

/-- `I_2(m)`, `m ≥ 3`, is irreducible. -/
theorem irred (hm : 3 ≤ m) : IsIrreducible (CoxeterMatrix.I (m - 2)) := by
  refine ⟨⟨0⟩, ?_⟩
  have hadj : (coxeterGraph (CoxeterMatrix.I (m - 2))).Adj 0 1 := by
    unfold coxeterGraph
    rw [SimpleGraph.fromRel_adj]
    refine ⟨by decide, Or.inl ?_⟩
    rw [I_apply_01]
    omega
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j => ?_⟩
  fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable

end Dih

/-! ## 2. Coordinates on the plane `Fin 2 →₀ ℝ` -/

section Plane

variable {k : ℕ}

local notation "Bf" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I k)

theorem coords {i j : Fin 2} (hij : i ≠ j) (v : Fin 2 →₀ ℝ) :
    v = v j • simpleRoot j + v i • simpleRoot i := by
  ext l
  rcases fin2_cases hij l with rfl | rfl
  · simp [simpleRoot, Finsupp.single_apply, hij]
  · simp [simpleRoot, Finsupp.single_apply, hij.symm]

theorem form_simple_left {i j : Fin 2} (hij : i ≠ j) (v : Fin 2 →₀ ℝ) :
    Bf (simpleRoot j) v = v j + v i * Bf (simpleRoot j) (simpleRoot i) := by
  conv_lhs => rw [coords hij v]
  simp only [map_add, map_smul, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self]
  ring

theorem form_self {i j : Fin 2} (hij : i ≠ j) (v : Fin 2 →₀ ℝ) :
    Bf v v = v j ^ 2 + v i ^ 2 + 2 * (v j * v i) * Bf (simpleRoot j) (simpleRoot i) := by
  conv_lhs => rw [coords hij v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    F16.Glue.geometricForm_simpleRoot_self]
  rw [F16.Glue.geometricForm_comm (simpleRoot i) (simpleRoot j)]
  ring

end Plane

/-! ## 3. The fixed roots of `S` and `S R` -/

section Fixed

variable {m : ℕ} {W : Type} [Group W]

/-- The colour class of `F`: `S` acts through `c_b` (black, `true`), `S R` through `c_w` (white, `false`). -/
private def labelReflection : F16.Refl → F32.Refl
  | .S => .S
  | .SR => .SR

theorem perp_of_fix {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ)
    (h : F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) a = a) :
    ∀ j, χ.colour j = e → F16.CoxeterMatrix.geometricForm M (simpleRoot j) a = 0 := by
  intro j hj
  rw [F44.Bridge.prod_apply] at h
  have h2 := sub_eq_self.mp h
  have h3 := congrArg (fun x : B →₀ ℝ => x j) h2
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply] at h3
  rw [Finset.sum_eq_single j] at h3
  · simp only [F16.Glue.simpleRoot_apply_self, mul_one] at h3
    linarith
  · intro i _ hij
    simp [simpleRoot, Finsupp.single_apply, hij]
  · intro hj'
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj'

theorem eq_zero_of_neg_eq {B : Type} {a : B →₀ ℝ} (h : -a = a) : a = 0 := by
  ext k
  have hk := congrArg (fun x : B →₀ ℝ => x k) h
  simp only [Finsupp.neg_apply] at hk
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  linarith

theorem form_neg_self {B : Type} {M : CoxeterMatrix B} (j : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot j) (-simpleRoot j) = -1 := by
  rw [map_neg, F16.Glue.geometricForm_simpleRoot_self]

/-- **Fixed roots.** If `T = F ∘ u` fixes a vertex whose root `a` is almost positive, then either `a = -α_i` with
`i` of the colour other than `F`'s class, or `a` is a positive root orthogonal to the simple root(s) of `F`'s class. -/
theorem fixed_class [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (F : Refl) (u : W) (v : CPFVtx (Fin 2)) (hv : v.root ∈ aPos cs) (hT : Tmap χ F u v = v) :
    (∃ i, χ.colour i ≠ (labelReflection F).colour ∧ v.root = -simpleRoot i) ∨
      (v.root ∈ positiveRoots cs ∧
        ∀ j, χ.colour j = (labelReflection F).colour →
          F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) v.root = 0) := by
  have hr : (Tmap χ F u v).root = v.root := congrArg CPFVtx.root hT
  have hne : v.root ≠ 0 := F16.Glue.root_ne_zero cs (F44.Vert.mem_roots_of_mem_aPos cs hv)
  cases F with
  | S =>
    change Sphi χ v.root = v.root at hr
    by_cases h1 : ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i
    · left
      obtain ⟨i, hi, ha⟩ := h1
      exact ⟨i, by simp [labelReflection, F32.Refl.colour, hi], ha⟩
    · by_cases h2 : ∃ i, χ.colour i = true ∧ (v.root = simpleRoot i ∨ v.root = -simpleRoot i)
      · exfalso
        have : Sphi χ v.root = -v.root := by
          unfold Sphi
          rw [if_neg h1, if_pos h2]
        rw [this] at hr
        exact hne (eq_zero_of_neg_eq hr)
      · right
        rw [F44.Vert.sphi_other χ h1 h2] at hr
        have hp := perp_of_fix cs χ true v.root hr
        refine ⟨?_, hp⟩
        rcases (F44.Bridge.mem_aPos cs v.root).1 hv with hpos | ⟨k, hk⟩
        · exact hpos
        · exfalso
          cases hck : χ.colour k
          · exact h1 ⟨k, hck, hk⟩
          · have := hp k hck
            rw [hk, form_neg_self] at this
            norm_num at this
  | SR =>
    change Sphi χ (Rphi χ v.root) = v.root at hr
    by_cases h1 : ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i
    · left
      obtain ⟨i, hi, ha⟩ := h1
      exact ⟨i, by simp [labelReflection, F32.Refl.colour, hi], ha⟩
    · right
      rw [F44.Vert.srphi_other cs χ hv h1] at hr
      have hp := perp_of_fix cs χ false v.root hr
      refine ⟨?_, hp⟩
      rcases (F44.Bridge.mem_aPos cs v.root).1 hv with hpos | ⟨k, hk⟩
      · exact hpos
      · exfalso
        cases hck : χ.colour k
        · have := hp k hck
          rw [hk, form_neg_self] at this
          norm_num at this
        · exact h1 ⟨k, hck, hk⟩

/-- A root has `B(a, a) = 1`. -/
theorem form_root_self {B : Type} {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ roots cs) : F16.CoxeterMatrix.geometricForm M a a = 1 := by
  obtain ⟨w, k, rfl⟩ := ha
  exact F16.Glue.geometricForm_root_self cs w k

/-- **No compatible pair of fixed roots.** -/
theorem no_fixed_pair (hm : 3 ≤ m) [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs) (e : Bool) {a b : Fin 2 →₀ ℝ} (hab : a ≠ b)
    (cab : Compat χ a b) (cba : Compat χ b a)
    (ca : (∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i) ∨
      (a ∈ positiveRoots cs ∧
        ∀ j, χ.colour j = e → F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) a = 0))
    (cb : (∃ i, χ.colour i ≠ e ∧ b = -simpleRoot i) ∨
      (b ∈ positiveRoots cs ∧
        ∀ j, χ.colour j = e → F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) b = 0)) :
    False := by
  have hirr := irred hm
  obtain ⟨j, hj⟩ := exists_colour hm cs χ e
  -- negative simple root against a positive root orthogonal to `α_j`
  have key : ∀ (i : Fin 2) (c : Fin 2 →₀ ℝ), χ.colour i ≠ e → c ∈ positiveRoots cs →
      (∀ j, χ.colour j = e → F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) c = 0) →
      Compat χ (-simpleRoot i) c → False := by
    intro i c hi hc hperp hcomp
    have hci : c i = 0 := (F44.Bridge.compat_neg_simpleRoot cs hirr χ i hc).1 hcomp
    have hij : i ≠ j := by
      rintro rfl
      exact hi hj
    have h0 := hperp j hj
    rw [form_simple_left hij c, hci, zero_mul, add_zero] at h0
    have hc0 : c = 0 := by
      rw [coords hij c, h0, hci, zero_smul, zero_smul, add_zero]
    exact F16.Glue.root_ne_zero cs hc.1 hc0
  rcases ca with ⟨i, hi, rfl⟩ | ⟨hapos, hap⟩ <;> rcases cb with ⟨i', hi', rfl⟩ | ⟨hbpos, hbp⟩
  · apply hab
    have : χ.colour i = χ.colour i' := by
      revert hi hi'
      cases χ.colour i <;> cases χ.colour i' <;> cases e <;> simp
    rw [colour_inj hm cs χ this]
  · exact key i b hi hbpos hbp cab
  · exact key i' a hi' hapos hap cba
  · obtain ⟨i, hi⟩ := exists_colour hm cs χ (!e)
    have hij : i ≠ j := by
      rintro rfl
      rw [hj] at hi
      cases e <;> simp at hi
    have ha0 := hap j hj
    have hb0 := hbp j hj
    rw [form_simple_left hij] at ha0 hb0
    set κ := F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) (simpleRoot i)
    have haj : a j = -(a i * κ) := by linarith
    have hbj : b j = -(b i * κ) := by linarith
    have hna := form_root_self cs hapos.1
    have hnb := form_root_self cs hbpos.1
    rw [form_self hij, haj] at hna
    rw [form_self hij, hbj] at hnb
    have hqa : a i ^ 2 * (1 - κ ^ 2) = 1 := by linear_combination hna
    have hqb : b i ^ 2 * (1 - κ ^ 2) = 1 := by linear_combination hnb
    have hq : (1 - κ ^ 2) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hqa
      norm_num at hqa
    have hsq : a i ^ 2 = b i ^ 2 := by
      have : (a i ^ 2 - b i ^ 2) * (1 - κ ^ 2) = 0 := by linear_combination hqa - hqb
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hq
    have hai : 0 ≤ a i := hapos.2 i
    have hbi : 0 ≤ b i := hbpos.2 i
    have heq : a i = b i := by
      first
      | exact (pow_left_inj₀ hai hbi two_ne_zero).1 hsq
      | nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i + b i)]
    apply hab
    rw [coords hij a, coords hij b, haj, hbj, heq]

/-- any colouring,
`F ∈ {S, SR}`, `u ∈ W`. -/
theorem goal3 (hm : 3 ≤ m) [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (F : Refl) (u : W) :
    ∀ v w : CPFVtx (Fin 2), v ≠ w → Tmap χ F u v = v → Tmap χ F u w = w →
      ({v, w} : Finset (CPFVtx (Fin 2))) ∉ cpf cs χ := by
  intro v w hvw hv hw hface
  obtain ⟨f, hf, g, hmem⟩ := (F44.Bridge.mem_cpf_iff cs χ _).1 hface
  obtain ⟨a, haf, rfl⟩ := (hmem v).1 (Finset.mem_insert_self v {w})
  obtain ⟨b, hbf, rfl⟩ := (hmem w).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  rw [F44.Bridge.mem_gammaC_iff] at hf
  have hab : a ≠ b := by
    rintro rfl
    exact hvw rfl
  have ca := fixed_class cs χ F u _ (hf.1 haf) hv
  have cb := fixed_class cs χ F u _ (hf.1 hbf) hw
  exact no_fixed_pair hm cs χ ((labelReflection F).colour) hab (hf.2 a haf b hbf hab) (hf.2 b hbf a haf hab.symm) ca cb

end Fixed

section Orbits

variable {m : ℕ} {W : Type} [Group W]

theorem I_apply_ne (k : ℕ) {i j : Fin 2} (h : i ≠ j) : (CoxeterMatrix.I k) i j = k + 2 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · first | rfl | simp [CoxeterMatrix.I]
  · first | rfl | simp [CoxeterMatrix.I]
  · exact absurd rfl h

/-- In `I_2(m)` the class product of colour `e` is the simple reflection of the node of colour `e`. -/
theorem prod_eq (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    {e : Bool} {j : Fin 2} (hj : χ.colour j = e) : χ.prod e = cs.simple j := by
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro v
  rw [F44.Bridge.prod_apply, F16.Glue.geometricRepresentation_simple_apply]
  have hf : (Finset.univ.filter fun i => χ.colour i = e) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      exact colour_inj hm cs χ (hi.trans hj.symm)
    · rintro rfl
      exact hj
  rw [hf, Finset.sum_singleton]

/-- The Coxeter number of `I_2(m)`: `h = m`. -/
theorem order_eq (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) :
    χ.order = m := by
  obtain ⟨b, hb⟩ := exists_colour hm cs χ true
  obtain ⟨w, hw⟩ := exists_colour hm cs χ false
  have hbw : b ≠ w := by
    rintro rfl
    rw [hb] at hw
    exact Bool.noConfusion hw
  unfold Bicolouring.order
  rw [prod_eq hm cs χ hb, prod_eq hm cs χ hw, F16.Glue.orderOf_simple_mul_simple, I_apply_ne _ hbw]
  omega

/-- For even `m` the opposition involution of `I_2(m)` is trivial. -/
theorem opp_eq [Finite W] (hm : 3 ≤ m) (heven : Even m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs) (t : Fin 2) : F32.opp cs Set.univ t = t := by
  have hirr9 : F9.IsIrreducible (CoxeterMatrix.I (m - 2)) := (F16.Glue.isIrreducible_iff_F9 _).1 (irred hm)
  have hev : Even (F16.Glue.toF9 χ).order := by
    rw [← F16.Glue.order_eq_F9, order_eq hm cs χ]
    exact heven
  have hcc := (F9.lemmaCC cs hirr9 (F16.Glue.toF9 χ)).1.1 hev t
  exact colour_inj hm cs χ hcc

variable [Finite W]

theorem rphi_eq_tau (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    {a : Fin 2 →₀ ℝ} (ha : a ∈ aPos cs) :
    Rphi χ a = F32.tauC (F44.Bridge.to32 χ) true (F32.tauC (F44.Bridge.to32 χ) false a) := by
  have hR : Rphi χ a ∈ aPos cs := by
    have := (F44.Bridge.rphi_bijOn cs χ).mapsTo (Finset.mem_coe.2 ha)
    exact Finset.mem_coe.1 this
  rw [← F44.Bridge.srphi_eq_tau cs χ ha, ← F44.Bridge.sphi_eq_tau cs χ, F44.Bridge.sphi_sphi cs χ hR]

theorem tau_aPos16 (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (e : Bool)
    {a : Fin 2 →₀ ℝ} (ha : a ∈ aPos cs) : F32.tauC (F44.Bridge.to32 χ) e a ∈ aPos cs := by
  cases e
  · rw [← F44.Bridge.srphi_eq_tau cs χ ha]
    exact F44.Bridge.srphi_mem_aPos cs χ ha
  · rw [← F44.Bridge.sphi_eq_tau cs χ a]
    exact F44.Bridge.sphi_mem_aPos cs χ ha

theorem tau_tau (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (e : Bool)
    {a : Fin 2 →₀ ℝ} (ha : a ∈ aPos cs) :
    F32.tauC (F44.Bridge.to32 χ) e (F32.tauC (F44.Bridge.to32 χ) e a) = a := by
  cases e
  · rw [← F44.Bridge.srphi_eq_tau cs χ ha, ← F44.Bridge.srphi_eq_tau cs χ (F44.Bridge.srphi_mem_aPos cs χ ha)]
    exact F44.Bridge.srphi_srphi cs χ ha
  · rw [← F44.Bridge.sphi_eq_tau cs χ a, ← F44.Bridge.sphi_eq_tau cs χ (Sphi χ a)]
    exact F44.Bridge.sphi_sphi cs χ ha

theorem orb_self {B' : Type} [Fintype B'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W}
    (χ' : F32.Bicolouring cs') (a : B' →₀ ℝ) : a ∈ F32.tauOrbit χ' a := ⟨[], rfl⟩

theorem orb_tau {B' : Type} [Fintype B'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W}
    (χ' : F32.Bicolouring cs') (e : Bool) {a b : B' →₀ ℝ} (hb : b ∈ F32.tauOrbit χ' a) :
    F32.tauC χ' e b ∈ F32.tauOrbit χ' a := by
  obtain ⟨l, hl⟩ := hb
  exact ⟨e :: l, by rw [List.foldr_cons, hl]⟩

theorem orb_trans {B' : Type} [Fintype B'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W}
    (χ' : F32.Bicolouring cs') {a b c : B' →₀ ℝ} (hb : b ∈ F32.tauOrbit χ' a)
    (hc : c ∈ F32.tauOrbit χ' b) : c ∈ F32.tauOrbit χ' a := by
  obtain ⟨l, hl⟩ := hb
  obtain ⟨l', hl'⟩ := hc
  exact ⟨l' ++ l, by rw [List.foldr_append, hl, hl']⟩

theorem foldr_aPos (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (l : List Bool)
    {a : Fin 2 →₀ ℝ} (ha : a ∈ aPos cs) : l.foldr (F32.tauC (F44.Bridge.to32 χ)) a ∈ aPos cs := by
  induction l with
  | nil => exact ha
  | cons e l ih => exact tau_aPos16 cs χ e ih

theorem orb_symm (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    {a b : Fin 2 →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ F32.tauOrbit (F44.Bridge.to32 χ) a) :
    a ∈ F32.tauOrbit (F44.Bridge.to32 χ) b := by
  obtain ⟨l, rfl⟩ := hb
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons e l ih =>
    have hy := foldr_aPos cs χ l ha
    have h1 : l.foldr (F32.tauC (F44.Bridge.to32 χ)) a ∈ F32.tauOrbit (F44.Bridge.to32 χ)
        (F32.tauC (F44.Bridge.to32 χ) e (l.foldr (F32.tauC (F44.Bridge.to32 χ)) a)) := by
      refine ⟨[e], ?_⟩
      rw [List.foldr_cons, List.foldr_nil]
      exact tau_tau cs χ e hy
    exact orb_trans _ h1 ih

theorem orb_Rk (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (k : ℕ)
    {a b : Fin 2 →₀ ℝ} (hbo : b ∈ F32.tauOrbit (F44.Bridge.to32 χ) a) (hb : b ∈ aPos cs) :
    (Rphi χ)^[k] b ∈ F32.tauOrbit (F44.Bridge.to32 χ) a ∧ (Rphi χ)^[k] b ∈ aPos cs := by
  induction k with
  | zero => exact ⟨hbo, hb⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · rw [rphi_eq_tau cs χ ih.2]
      exact orb_tau _ true (orb_tau _ false ih.1)
    · rw [rphi_eq_tau cs χ ih.2]
      exact tau_aPos16 cs χ true (tau_aPos16 cs χ false ih.2)

/-- **The orbit of `-α_t`** (`m` even): -/
theorem orb_neg (hm : 3 ≤ m) (heven : Even m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs) (t : Fin 2) {b : Fin 2 →₀ ℝ}
    (hb : b ∈ F32.tauOrbit (F44.Bridge.to32 χ) (-simpleRoot t)) :
    b = -simpleRoot t ∨ b ∈ positiveRoots cs := by
  have hirr := irred hm
  obtain ⟨-, horb, -, -⟩ := (F32.path_O cs hirr (F44.Bridge.to32 χ) t).2 (opp_eq hm heven cs χ t)
  have hb' : b ∈ F32.tauOrbit (F44.Bridge.to32 χ) (-F32.simpleRoot t) := hb
  rw [horb] at hb'
  obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hb'
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2
  · left
    rfl
  · right
    exact (F32.path_P cs hirr (F44.Bridge.to32 χ) t).1 j h2 (by omega)

theorem tau_simple (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (j : Fin 2) : F32.tauC (F44.Bridge.to32 χ) (χ.colour j) (simpleRoot j) = -simpleRoot j := by
  unfold F32.tauC
  have hn : ¬∃ i, (F44.Bridge.to32 χ).colour i ≠ χ.colour j ∧ simpleRoot j = -F32.simpleRoot i := by
    rintro ⟨i, -, h⟩
    exact F44.Vert.simpleRoot_ne_neg j i h
  rw [if_neg hn]
  show F16.CoxeterSystem.geometricRepresentation cs (χ.prod (χ.colour j)) (simpleRoot j) = -simpleRoot j
  rw [prod_eq hm cs χ rfl, F16.Glue.geometricRepresentation_simple_simpleRoot]

/-- **Compatible roots lie in different `⟨τ_b, τ_w⟩`-orbits** (`I_2(m)`, `m` even). -/
theorem compat_not_orb (hm : 3 ≤ m) (heven : Even m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs) {a b : Fin 2 →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hc : Compat χ a b)
    (hbo : b ∈ F32.tauOrbit (F44.Bridge.to32 χ) a) : False := by
  obtain ⟨k, i, hka, hkb⟩ := hc
  have hRb := orb_Rk cs χ k hbo hb
  have hRa := (orb_Rk cs χ k (orb_self _ a) ha).1
  rw [hka] at hRa
  have h1 := orb_symm cs χ ha hRa
  have h2 := orb_trans _ h1 hRb.1
  rcases orb_neg hm heven cs χ i h2 with hc1 | hcpos
  · rw [hc1] at hkb
    simp [simpleRoot] at hkb
  · obtain ⟨i', hii⟩ : ∃ i' : Fin 2, i ≠ i' := ⟨i + 1, by fin_cases i <;> decide⟩
    have hn := form_root_self cs hcpos.1
    rw [form_self hii, hkb] at hn
    have hsq : ((Rphi χ)^[k] b) i' ^ 2 = 1 := by simpa using hn
    have h0 := hcpos.2 i'
    have hci : ((Rphi χ)^[k] b) i' = 1 := by
      first
      | exact (pow_left_inj₀ h0 zero_le_one two_ne_zero).1 (by rw [hsq, one_pow])
      | nlinarith [sq_nonneg (((Rphi χ)^[k] b) i' - 1)]
    have hcα : (Rphi χ)^[k] b = simpleRoot i' := by
      rw [coords hii ((Rphi χ)^[k] b), hci, hkb]
      simp
    have h3 : -simpleRoot i' ∈ F32.tauOrbit (F44.Bridge.to32 χ) (-simpleRoot i) := by
      rw [← tau_simple hm cs χ i', ← hcα]
      exact orb_tau _ _ h2
    rcases orb_neg hm heven cs χ i h3 with h4 | h4
    · exact hii (F44.Vert.simpleRoot_injective (neg_injective h4)).symm
    · have := h4.2 i'
      simp only [simpleRoot, Finsupp.neg_apply, Finsupp.single_eq_same] at this
      linarith

theorem goal1 (hm : 3 ≤ m) (heven : Even m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs) (F : Refl) (u : W) :
    ∀ s ∈ atoms (cpf cs χ) (Tmap χ F u), s.card = 1 := by
  intro s hs
  unfold atoms at hs
  rw [Finset.mem_filter] at hs
  obtain ⟨hsY, ⟨v, hv⟩, hinv, hmin⟩ := hs
  obtain ⟨f, hf, g, hmem⟩ := (F44.Bridge.mem_cpf_iff cs χ s).1 hsY
  rw [F44.Bridge.mem_gammaC_iff] at hf
  obtain ⟨a, haf, rfl⟩ := (hmem v).1 hv
  have haA := hf.1 haf
  have hTv : Tmap χ F u ⟨a, F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ ∈ s := by
    rw [← hinv]
    exact Finset.mem_image_of_mem _ hv
  obtain ⟨a', ha'f, hT⟩ := (hmem _).1 hTv
  have hroot : a' = F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) a := by
    have h1 : a' = (Tmap χ F u ⟨a, F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩).root :=
      congrArg CPFVtx.root hT
    rw [h1]
    cases F
    · exact F44.Bridge.sphi_eq_tau cs χ a
    · exact F44.Bridge.srphi_eq_tau cs χ haA
  by_cases hfix : a' = a
  · have hTvv : Tmap χ F u ⟨a, F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ =
        ⟨a, F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ := by
      rw [← hT, hfix]
    have hsing : ({⟨a, F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩} :
        Finset (CPFVtx (Fin 2))) ∈ cpf cs χ :=
      (F44.Bridge.singleton_mem_cpf cs χ _).2 ⟨haA, g, rfl⟩
    have := hmin _ hsing (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _)
      (by rw [Finset.image_singleton, hTvv])
    rw [← this, Finset.card_singleton]
  · exfalso
    have hc := hf.2 a haf a' ha'f (Ne.symm hfix)
    exact compat_not_orb hm heven cs χ haA (hf.1 ha'f) hc (by rw [hroot]; exact orb_tau _ _ (orb_self _ a))

end Orbits

section FixedVerts

variable {m : ℕ} {W : Type} [Group W] [Finite W]

theorem pos_ne_neg {cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W} {a : Fin 2 →₀ ℝ}
    (ha : a ∈ positiveRoots cs) (i : Fin 2) : a ≠ -simpleRoot i := by
  intro h
  have := ha.2 i
  rw [h] at this
  simp only [simpleRoot, Finsupp.neg_apply, Finsupp.single_eq_same] at this
  linarith

theorem prod_fix_of_perp (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (e : Bool)
    {a : Fin 2 →₀ ℝ}
    (hp : ∀ j, χ.colour j = e → F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) a = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) a = a := by
  rw [F44.Bridge.prod_apply]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j hj
  rw [hp j (Finset.mem_filter.1 hj).2, mul_zero, zero_smul]

/-- `τ_e` fixes the positive roots orthogonal to the simple roots of colour `e`. -/
theorem tau_fix_of_perp (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (e : Bool)
    {a : Fin 2 →₀ ℝ} (ha : a ∈ positiveRoots cs)
    (hp : ∀ j, χ.colour j = e → F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) a = 0) :
    F32.tauC (F44.Bridge.to32 χ) e a = a := by
  unfold F32.tauC
  have hn : ¬∃ i, (F44.Bridge.to32 χ).colour i ≠ e ∧ a = -F32.simpleRoot i := by
    rintro ⟨i, -, h⟩
    exact pos_ne_neg ha i h
  rw [if_neg hn]
  exact prod_fix_of_perp cs χ e hp

/-- `T(a, y) = (τ_e a, ±σ(u) y)`,
with `+` exactly when `a = -α_i` for a node `i` of the other colour. -/
theorem tmap_components (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (F : Refl) (u : W) (v : CPFVtx (Fin 2)) (hv : v ∈ verts (cpf cs χ)) :
    (Tmap χ F u v).root = F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) v.root ∧
      ((∃ i, χ.colour i ≠ (labelReflection F).colour ∧ v.root = -simpleRoot i) →
        (Tmap χ F u v).pt = F16.CoxeterSystem.geometricRepresentation cs u v.pt) ∧
      ((¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ v.root = -simpleRoot i) →
        (Tmap χ F u v).pt = -F16.CoxeterSystem.geometricRepresentation cs u v.pt) := by
  have ha : v.root ∈ aPos cs := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have hav := F44.Vert.act_mem_verts cs χ u hv
  obtain ⟨a, y⟩ := v
  have hroot : (Tmap χ F u ⟨a, y⟩).root = F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) a := by
    cases F
    · exact F44.Bridge.sphi_eq_tau cs χ a
    · exact F44.Bridge.srphi_eq_tau cs χ ha
  have hpt : ((∃ i, χ.colour i ≠ (labelReflection F).colour ∧ a = -simpleRoot i) →
        (Tmap χ F u ⟨a, y⟩).pt = F16.CoxeterSystem.geometricRepresentation cs u y) ∧
      ((¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ a = -simpleRoot i) →
        (Tmap χ F u ⟨a, y⟩).pt = -F16.CoxeterSystem.geometricRepresentation cs u y) := by
    cases F
    · have h := F44.SLift.slift cs χ _ hav
      have h' : (Tmap χ Refl.S u ⟨a, y⟩).pt = _ := congrArg CPFVtx.pt h
      simp only [act] at h'
      rw [h']
      refine ⟨fun hex => ?_, fun hn => ?_⟩
      · split_ifs with hc1
        · exact if_pos hc1
        · exfalso
          apply hc1
          obtain ⟨i, hi, hai⟩ := hex
          exact ⟨i, by simpa [labelReflection, F32.Refl.colour] using hi, hai⟩
      · split_ifs with hc1
        · exfalso
          obtain ⟨i, hi, hai⟩ := hc1
          exact hn ⟨i, by simp [labelReflection, F32.Refl.colour, hi], hai⟩
        · exact if_neg hc1
    · have h := (F44.RLift.rlift cs χ (F44.OptApi.levelsL1_at cs (irred hm) χ) _ hav).2
      have h' : (Tmap χ Refl.SR u ⟨a, y⟩).pt = _ := congrArg CPFVtx.pt h
      simp only [act] at h'
      rw [h']
      refine ⟨fun hex => ?_, fun hn => ?_⟩
      · split_ifs with hc1
        · exact if_pos hc1
        · exfalso
          apply hc1
          obtain ⟨i, hi, hai⟩ := hex
          exact ⟨i, by simpa [labelReflection, F32.Refl.colour] using hi, hai⟩
      · split_ifs with hc1
        · exfalso
          obtain ⟨i, hi, hai⟩ := hc1
          exact hn ⟨i, by simp [labelReflection, F32.Refl.colour, hi], hai⟩
        · exact if_neg hc1
  exact ⟨hroot, hpt⟩

theorem tmap_fixed_iff (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (F : Refl) (u : W) (v : CPFVtx (Fin 2)) (hv : v ∈ verts (cpf cs χ)) :
    Tmap χ F u v = v ↔
      (∃ i, χ.colour i ≠ (labelReflection F).colour ∧ v.root = -simpleRoot i ∧
          F16.CoxeterSystem.geometricRepresentation cs u v.pt = v.pt) ∨
        (v.root ∈ positiveRoots cs ∧
          (∀ j, χ.colour j = (labelReflection F).colour →
            F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) v.root = 0) ∧
          F16.CoxeterSystem.geometricRepresentation cs u v.pt = -v.pt) := by
  have ha : v.root ∈ aPos cs := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  obtain ⟨hroot,hpt⟩ := tmap_components hm cs χ F u v hv
  obtain ⟨a, y⟩ := v
  have hext : ∀ p q : CPFVtx (Fin 2), p = q ↔ p.root = q.root ∧ p.pt = q.pt := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    simp
  rw [hext, hroot]
  dsimp only
  constructor
  · rintro ⟨hr, hp⟩
    have hcl := fixed_class cs χ F u ⟨a, y⟩ ha (by
      rw [hext, hroot]
      exact ⟨hr, hp⟩)
    rcases hcl with ⟨i, hi, hai⟩ | ⟨hpos, hperp⟩
    · left
      refine ⟨i, hi, hai, ?_⟩
      rw [hpt.1 ⟨i, hi, hai⟩] at hp
      exact hp
    · right
      refine ⟨hpos, hperp, ?_⟩
      have hnc : ¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ a = -simpleRoot i := by
        rintro ⟨i, -, hai⟩
        exact pos_ne_neg hpos i hai
      rw [hpt.2 hnc] at hp
      have hp' : -F16.CoxeterSystem.geometricRepresentation cs u y = y := hp
      show F16.CoxeterSystem.geometricRepresentation cs u y = -y
      exact neg_eq_iff_eq_neg.mp hp'
  · rintro (⟨i, hi, hai, hp⟩ | ⟨hpos, hperp, hp⟩)
    · refine ⟨?_, ?_⟩
      · have hai' : a = -simpleRoot i := hai
        rw [hai']
        unfold F32.tauC
        rw [if_pos ⟨i, hi, rfl⟩]
      · rw [hpt.1 ⟨i, hi, hai⟩]
        exact hp
    · refine ⟨tau_fix_of_perp cs χ ((labelReflection F).colour) hpos hperp, ?_⟩
      have hnc : ¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ a = -simpleRoot i := by
        rintro ⟨i, -, hai⟩
        exact pos_ne_neg hpos i hai
      rw [hpt.2 hnc]
      have hp' : F16.CoxeterSystem.geometricRepresentation cs u y = -y := hp
      show -F16.CoxeterSystem.geometricRepresentation cs u y = y
      rw [hp', neg_neg]

open Classical in

theorem goal2_split (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (F : Refl) (u : W) :
    ((verts (cpf cs χ)).filter fun v => Tmap χ F u v = v).card =
      ((verts (cpf cs χ)).filter fun v => ∃ i, χ.colour i ≠ (labelReflection F).colour ∧ v.root = -simpleRoot i ∧
          F16.CoxeterSystem.geometricRepresentation cs u v.pt = v.pt).card +
      ((verts (cpf cs χ)).filter fun v => v.root ∈ positiveRoots cs ∧
          (∀ j, χ.colour j = (labelReflection F).colour →
            F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) v.root = 0) ∧
          F16.CoxeterSystem.geometricRepresentation cs u v.pt = -v.pt).card := by
  rw [Finset.filter_congr (fun v hv => tmap_fixed_iff hm cs χ F u v hv), Finset.filter_or]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_filter]
  rintro v - ⟨i, -, hi, -⟩ ⟨hpos, -, -⟩
  exact pos_ne_neg hpos i hi

end FixedVerts

/-! ## 5b. The group `W` of `I_2(m)`: rotations and reflections -/

section Group

variable {m : ℕ} {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)

theorem orderOf_rr (hm : 3 ≤ m) : orderOf (rotation(cs)) = m := by
  rw [F16.Glue.orderOf_simple_mul_simple, I_apply_01]
  omega

theorem s0_rr_s0 : cs.simple 0 * rotation(cs) * cs.simple 0 = (rotation(cs))⁻¹ := by
  simp only [mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc,
    CoxeterSystem.simple_mul_simple_cancel_left]

theorem s0_zpow (k : ℤ) : cs.simple 0 * rotation(cs) ^ k = rotation(cs) ^ (-k) * cs.simple 0 := by
  have h : cs.simple 0 * rotation(cs) ^ k * cs.simple 0 = rotation(cs) ^ (-k) := by
    have := conj_zpow (a := cs.simple 0) (b := rotation(cs)) (i := k)
    rw [CoxeterSystem.inv_simple] at this
    rw [← this, s0_rr_s0, inv_zpow']
  calc cs.simple 0 * rotation(cs) ^ k = cs.simple 0 * rotation(cs) ^ k * cs.simple 0 * cs.simple 0 := by
        rw [mul_assoc _ (cs.simple 0), CoxeterSystem.simple_mul_simple_self, mul_one]
    _ = rotation(cs) ^ (-k) * cs.simple 0 := by rw [h]

theorem s1_eq : cs.simple 1 = rotation(cs) ^ (-1 : ℤ) * cs.simple 0 := by
  have h1 : cs.simple 1 = cs.simple 0 * rotation(cs) := by
    rw [← mul_assoc, CoxeterSystem.simple_mul_simple_self, one_mul]
  exact h1.trans (by simpa only [zpow_one] using s0_zpow cs (1 : ℤ))

theorem nf1 (a b : ℤ) : rotation(cs) ^ a * rotation(cs) ^ b = rotation(cs) ^ (a + b) := (zpow_add _ a b).symm

theorem nf2 (a b : ℤ) : rotation(cs) ^ a * cs.simple 0 * rotation(cs) ^ b = rotation(cs) ^ (a - b) * cs.simple 0 := by
  rw [mul_assoc, s0_zpow, ← mul_assoc, nf1, sub_eq_add_neg]

theorem nf3 (a : ℤ) : rotation(cs) ^ a * cs.simple 0 * cs.simple 0 = rotation(cs) ^ a := by
  rw [mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one]

theorem nf4 (a b : ℤ) : rotation(cs) ^ a * (rotation(cs) ^ b * cs.simple 0) = rotation(cs) ^ (a + b) * cs.simple 0 := by
  rw [← mul_assoc, nf1]

theorem nf5 (a b : ℤ) : rotation(cs) ^ a * cs.simple 0 * (rotation(cs) ^ b * cs.simple 0) = rotation(cs) ^ (a - b) := by
  rw [← mul_assoc, nf2, nf3]

theorem inv_ref (a : ℤ) : (rotation(cs) ^ a * cs.simple 0)⁻¹ = rotation(cs) ^ a * cs.simple 0 := by
  rw [mul_inv_rev, CoxeterSystem.inv_simple, ← zpow_neg, s0_zpow, neg_neg]

theorem inv_rot (a : ℤ) : (rotation(cs) ^ a)⁻¹ = rotation(cs) ^ (-a) := (zpow_neg _ a).symm

/-- Every element of `W` is a rotation `r^k` or a reflection `r^k s_0`. -/
theorem rot_or_ref (g : W) : ∃ k : ℤ, g = rotation(cs) ^ k ∨ g = rotation(cs) ^ k * cs.simple 0 := by
  refine cs.simple_induction_left (p := fun g => ∃ k : ℤ, g = rotation(cs) ^ k ∨ g = rotation(cs) ^ k * cs.simple 0) g
    ⟨0, Or.inl (by simp)⟩ ?_
  rintro w i ⟨k, h | h⟩ <;> subst h
  · fin_cases i
    · exact ⟨-k, Or.inr (s0_zpow cs k)⟩
    · refine ⟨-1 + -k, Or.inr ?_⟩
      show cs.simple 1 * rotation(cs) ^ k = _
      nth_rw 1 [s1_eq cs]
      rw [mul_assoc, s0_zpow, ← mul_assoc, nf1]
  · fin_cases i
    · refine ⟨-k, Or.inl ?_⟩
      show cs.simple 0 * (rotation(cs) ^ k * cs.simple 0) = _
      rw [← mul_assoc, s0_zpow, nf3]
    · refine ⟨-1 - k, Or.inl ?_⟩
      show cs.simple 1 * (rotation(cs) ^ k * cs.simple 0) = _
      nth_rw 1 [s1_eq cs]
      rw [nf5]

theorem par_rot (k : ℤ) : cs.lengthParity (rotation(cs) ^ k) = 1 := by
  have h11 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [map_zpow, map_mul, CoxeterSystem.lengthParity_simple, CoxeterSystem.lengthParity_simple, h11, one_zpow]

theorem par_ref (k : ℤ) : cs.lengthParity (rotation(cs) ^ k * cs.simple 0) = Multiplicative.ofAdd 1 := by
  rw [map_mul, par_rot, one_mul, CoxeterSystem.lengthParity_simple]

theorem rot_ne_ref (k l : ℤ) : rotation(cs) ^ k ≠ rotation(cs) ^ l * cs.simple 0 := by
  intro h
  have := congrArg cs.lengthParity h
  rw [par_rot, par_ref] at this
  exact absurd this (by decide)

/-- The reflections of `I_2(m)` are exactly the elements `r^k s_0`. -/
theorem isRefl_iff (u : W) : cs.IsReflection u ↔ ∃ k : ℤ, u = rotation(cs) ^ k * cs.simple 0 := by
  constructor
  · intro hu
    obtain ⟨k, h | h⟩ := rot_or_ref cs u
    · exfalso
      obtain ⟨w, i, hw⟩ := hu
      have h1 := congrArg cs.lengthParity hw
      rw [map_mul, map_mul, map_inv, CoxeterSystem.lengthParity_simple, mul_inv_cancel_comm, h,
        par_rot] at h1
      exact absurd h1 (by decide)
    · exact ⟨k, h⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
    · refine ⟨rotation(cs) ^ j, 0, ?_⟩
      rw [inv_rot, nf2]
      congr 2
      ring
    · refine ⟨rotation(cs) ^ (j + 1), 1, ?_⟩
      calc
        _ = rotation(cs) ^ (j+1) * (rotation(cs) ^ (-1:ℤ) * cs.simple 0) * (rotation(cs) ^ (j+1))⁻¹ := by
          rw [inv_rot, nf4, nf2]
          congr 2
          ring
        _ = _ := by rw [← s1_eq cs]

/-- Conjugate reflections: `r^k s_0` and `r^l s_0` are conjugate iff `k ≡ l (mod 2)` (`m` even). -/
theorem refl_conj_iff (hm : 3 ≤ m) (he : Even m) (k l : ℤ) :
    (∃ g : W, g * (rotation(cs) ^ k * cs.simple 0) * g⁻¹ = rotation(cs) ^ l * cs.simple 0) ↔ k % 2 = l % 2 := by
  have hdvd : (2 : ℤ) ∣ (orderOf (rotation(cs)) : ℤ) := by
    rw [orderOf_rr cs hm]
    exact_mod_cast even_iff_two_dvd.mp he
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨j, rfl | rfl⟩ := rot_or_ref cs g
    · rw [inv_rot, nf4, nf2] at hg
      have h2 := mul_right_cancel hg
      have h3 := (zpow_eq_zpow_iff_modEq.mp h2).of_dvd hdvd
      unfold Int.ModEq at h3
      omega
    · rw [inv_ref, nf5, nf4] at hg
      have h2 := mul_right_cancel hg
      have h3 := (zpow_eq_zpow_iff_modEq.mp h2).of_dvd hdvd
      unfold Int.ModEq at h3
      omega
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, l = k + 2 * j := ⟨(l - k) / 2, by omega⟩
    refine ⟨rotation(cs) ^ j, ?_⟩
    rw [inv_rot, nf4, nf2, hj]
    congr 2
    ring

end Group

/-! ## 5c. Plane geometry of `I_2(m)`: stabilizers, mirrors and the half turn -/

section Plane2

variable {m : ℕ} {W : Type} [Group W]

theorem span2 {y y' : Fin 2 →₀ ℝ} (hd : rowDet(y, y') ≠ 0) (w : Fin 2 →₀ ℝ) :
    w = ((w 0 * y' 1 - w 1 * y' 0) / rowDet(y, y')) • y + ((y 0 * w 1 - y 1 * w 0) / rowDet(y, y')) • y' := by
  ext k
  rcases fin2_cases (show (1 : Fin 2) ≠ 0 by decide) k with rfl | rfl
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp
    rw [Matrix.det_fin_two_of]
    ring
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp
    rw [Matrix.det_fin_two_of]
    ring

theorem lin_eq_of_det {f g : (Fin 2 →₀ ℝ) →ₗ[ℝ] (Fin 2 →₀ ℝ)} {y y' : Fin 2 →₀ ℝ} (hd : rowDet(y, y') ≠ 0)
    (h1 : f y = g y) (h2 : f y' = g y') : f = g := by
  apply LinearMap.ext
  intro w
  rw [span2 hd w]
  simp only [map_add, map_smul, h1, h2]

theorem dep_of_det0 {y y' : Fin 2 →₀ ℝ} (hy : y ≠ 0) (hd : rowDet(y, y') = 0) : ∃ c : ℝ, y' = c • y := by
  rw [Matrix.det_fin_two_of] at hd
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := by
      intro h1
      apply hy
      ext k
      fin_cases k <;> simp [h0, h1]
    have h2 : y' 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.1 hd).resolve_left h1
    refine ⟨y' 1 / y 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, h2]
    · simp
      field_simp
  · refine ⟨y' 0 / y 0, ?_⟩
    ext k
    fin_cases k
    · simp
      field_simp
    · simp
      field_simp
      first
      | linarith
      | nlinarith [hd]

@[simp] theorem sr00 : (simpleRoot (0 : Fin 2) : Fin 2 →₀ ℝ) 0 = 1 := by simp [simpleRoot]
@[simp] theorem sr01 : (simpleRoot (0 : Fin 2) : Fin 2 →₀ ℝ) 1 = 0 := by simp [simpleRoot]
@[simp] theorem sr10 : (simpleRoot (1 : Fin 2) : Fin 2 →₀ ℝ) 0 = 0 := by simp [simpleRoot]
@[simp] theorem sr11 : (simpleRoot (1 : Fin 2) : Fin 2 →₀ ℝ) 1 = 1 := by simp [simpleRoot]

theorem form_right (M : CoxeterMatrix (Fin 2)) (x w : Fin 2 →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M x w =
      w 0 * F16.CoxeterMatrix.geometricForm M x (simpleRoot 0) +
        w 1 * F16.CoxeterMatrix.geometricForm M x (simpleRoot 1) := by
  conv_lhs => rw [coords (show (1 : Fin 2) ≠ 0 by decide) w]
  simp only [map_add, map_smul, smul_eq_mul]

variable [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)

local notation "form" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2))

include cs in
/-- A nonzero vector extends to a basis by a vector spanning its orthogonal line. -/
theorem perpendicular_basis {x : Fin 2 →₀ ℝ} (hx : x ≠ 0) :
    ∃ z : Fin 2 →₀ ℝ, rowDet(x,z) ≠ 0 ∧ form x z = 0 ∧
      ∀ w, form x w = 0 → rowDet(z,w) = 0 := by
  let z : Fin 2 →₀ ℝ := form x (simpleRoot 1) • simpleRoot 0 - form x (simpleRoot 0) • simpleRoot 1
  refine ⟨z, ?_, ?_, ?_⟩
  · have hd : rowDet(x,z) = -form x x := by
      rw [form_right _ x x, Matrix.det_fin_two_of]
      simp only [z, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sr00, sr01, sr10, sr11,
        mul_one, mul_zero, sub_zero, zero_sub]
      ring
    rw [hd]
    exact neg_ne_zero.mpr (F16.Glue.geometricForm_pos cs x hx).ne'
  · simp only [z, map_sub, map_smul, smul_eq_mul]
    ring
  · intro w hw
    rw [form_right _ x w] at hw
    rw [Matrix.det_fin_two_of]
    simp only [z, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sr00, sr01, sr10, sr11,
      mul_one, mul_zero, sub_zero, zero_sub]
    linarith

theorem fix_z {x z : Fin 2 →₀ ℝ} (hd : rowDet(x,z) ≠ 0) (hp : form x z = 0)
    (hline : ∀ w, form x w = 0 → rowDet(z,w) = 0) {g : W}
    (hg : F16.CoxeterSystem.geometricRepresentation cs g x = x) :
    F16.CoxeterSystem.geometricRepresentation cs g z = z ∨
      F16.CoxeterSystem.geometricRepresentation cs g z = -z := by
  have hz : z ≠ 0 := by
    intro h
    rw [h, Matrix.det_fin_two_of] at hd
    simp at hd
  have hw : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) x
      (F16.CoxeterSystem.geometricRepresentation cs g z) = 0 := by
    have := F16.Glue.geometricForm_geometricRepresentation cs g x z
    rw [hg] at this
    rw [this, hp]
  obtain ⟨c, hc⟩ := dep_of_det0 hz (hline _ hw)
  have hn := F16.Glue.geometricForm_geometricRepresentation cs g z z
  rw [hc] at hn
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hn
  have hzz := F16.Glue.geometricForm_pos cs z hz
  have hcc : c * c = 1 := by
    have : (c * c - 1) * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) z z = 0 := by
      linear_combination hn
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  rcases mul_self_eq_one_iff.1 hcc with h | h
  · left
    rw [hc, h, one_smul]
  · right
    rw [hc, h, neg_one_smul]

theorem sigma_eq_one {g : W} (h : F16.CoxeterSystem.geometricRepresentation cs g = 1) : g = 1 := by
  apply F16.Glue.geometricRepresentation_injective cs
  rw [h, map_one]

/-- **Stabilizers.** If `t ≠ 1` fixes `x ≠ 0`, every element fixing `x` is `1` or `t`. -/
theorem stab2 {x : Fin 2 →₀ ℝ} (hx : x ≠ 0) {t : W}
    (ht : F16.CoxeterSystem.geometricRepresentation cs t x = x) (ht1 : t ≠ 1) {g : W}
    (hg : F16.CoxeterSystem.geometricRepresentation cs g x = x) : g = 1 ∨ g = t := by
  obtain ⟨z,hd,hp,hline⟩ := perpendicular_basis cs hx
  rcases fix_z cs hd hp hline hg with h | h
  · left
    apply sigma_eq_one cs
    exact lin_eq_of_det hd (by rw [hg]; rfl) (by rw [h]; rfl)
  · right
    rcases fix_z cs hd hp hline ht with h' | h'
    · exfalso
      apply ht1
      apply sigma_eq_one cs
      exact lin_eq_of_det hd (by rw [ht]; rfl) (by rw [h']; rfl)
    · apply F16.Glue.geometricRepresentation_injective cs
      exact lin_eq_of_det hd (hg.trans ht.symm) (h.trans h'.symm)

/-- **Mirrors.** Two vectors of the same norm fixed by an element `v ≠ 1` are equal or opposite. -/
theorem mirror2 {v : W} (hv1 : v ≠ 1) {y y' : Fin 2 →₀ ℝ} (hy : y ≠ 0)
    (h1 : F16.CoxeterSystem.geometricRepresentation cs v y = y)
    (h2 : F16.CoxeterSystem.geometricRepresentation cs v y' = y')
    (hn : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) y' y' =
      F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) y y) : y' = y ∨ y' = -y := by
  by_cases hd : rowDet(y, y') = 0
  · obtain ⟨c, hc⟩ := dep_of_det0 hy hd
    rw [hc] at hn
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hn
    have hyy := F16.Glue.geometricForm_pos cs y hy
    have hcc : c * c = 1 := by
      have : (c * c - 1) * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) y y = 0 := by
        linear_combination hn
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    rcases mul_self_eq_one_iff.1 hcc with h | h
    · left
      rw [hc, h, one_smul]
    · right
      rw [hc, h, neg_one_smul]
  · exfalso
    apply hv1
    apply sigma_eq_one cs
    exact lin_eq_of_det hd (by rw [h1]; rfl) (by rw [h2]; rfl)

theorem kappa_props (hm : 3 ≤ m) :
    F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot 0) (simpleRoot 1) ≠ 0 ∧
      F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot 0) (simpleRoot 1) ^ 2 ≠ 1 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, I_apply_01]
  have hm2 : m - 2 + 2 = m := by omega
  rw [hm2]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx0 : 0 < Real.pi / m := div_pos Real.pi_pos hmpos
  have hx1 : Real.pi / m < Real.pi / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    exact_mod_cast (show 2 < m by omega)
  have hc : 0 < Real.cos (Real.pi / m) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hs : 0 < Real.sin (Real.pi / m) := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / m)
  refine ⟨by linarith, ?_⟩
  intro h
  nlinarith

/-- **The half turn acts as `-1`** (`m` even). -/
theorem half_turn (hm : 3 ≤ m) (he : Even m) (v : Fin 2 →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (rotation(cs) ^ (m / 2)) v = -v := by
  set w0 := rotation(cs) ^ (m / 2) with hw0
  have hord := orderOf_rr cs hm
  have hww : w0 * w0 = 1 := by
    rw [hw0, ← pow_add, show m / 2 + m / 2 = m by obtain ⟨k, hk⟩ := he; omega]
    have := pow_orderOf_eq_one (rotation(cs))
    rw [hord] at this
    exact this
  have hw1 : w0 ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; omega)
  have hcomm0 : cs.simple 0 * w0 = w0 * cs.simple 0 := by
    have hz : rotation(cs) ^ (-((m / 2 : ℕ) : ℤ)) = rotation(cs) ^ ((m / 2 : ℕ) : ℤ) := by
      rw [zpow_neg, zpow_natCast]
      exact inv_eq_of_mul_eq_one_right hww
    have := s0_zpow cs ((m / 2 : ℕ) : ℤ)
    rw [hz, zpow_natCast] at this
    exact this
  have hcomm1 : cs.simple 1 * w0 = w0 * cs.simple 1 := by
    rw [s1_eq, mul_assoc, hcomm0, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [hw0, ← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
  have hcomm : ∀ i : Fin 2, cs.simple i * w0 = w0 * cs.simple i := by
    intro i
    fin_cases i
    · exact hcomm0
    · exact hcomm1
  have hfix0 : ∀ y, F16.CoxeterSystem.geometricRepresentation cs w0 y = y → y = 0 := by
    intro y hy
    by_contra hy0
    have key : ∀ i : Fin 2, ∃ c : ℝ,
        F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) y = c • y := by
      intro i
      by_cases hd : rowDet(y, (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) y)) = 0
      · exact dep_of_det0 hy0 hd
      · exfalso
        apply hw1
        apply sigma_eq_one cs
        refine lin_eq_of_det hd (by rw [hy]; rfl) ?_
        rw [← F16.Glue.geometricRepresentation_mul_apply, ← hcomm i,
          F16.Glue.geometricRepresentation_mul_apply, hy]
        rfl
    obtain ⟨c, hc⟩ := key 0
    obtain ⟨d, hd⟩ := key 1
    rw [F16.Glue.geometricRepresentation_simple_apply] at hc hd
    have hc0 := congrArg (fun z : Fin 2 →₀ ℝ => z 0) hc
    have hc1 := congrArg (fun z : Fin 2 →₀ ℝ => z 1) hc
    have hd0 := congrArg (fun z : Fin 2 →₀ ℝ => z 0) hd
    have hd1 := congrArg (fun z : Fin 2 →₀ ℝ => z 1) hd
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sr00, sr01, sr10, sr11, mul_one, mul_zero, sub_zero, zero_sub ] at hc0 hc1 hd0 hd1
    rw [form_simple_left (show (1 : Fin 2) ≠ 0 by decide)] at hc0
    rw [form_simple_left (show (0 : Fin 2) ≠ 1 by decide), F16.Glue.geometricForm_comm (simpleRoot 1)] at hd1
    obtain ⟨hk0, hk1⟩ := kappa_props (m := m) hm
    set κ := F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot 0) (simpleRoot 1)
    by_cases h1 : y 1 = 0
    · have h0 : y 0 ≠ 0 := by
        intro h0
        apply hy0
        ext k
        fin_cases k <;> simp [h0, h1]
      have hd' : d = 1 := by
        have : (d - 1) * y 0 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h h0
      rw [hd', h1] at hd1
      have : κ * y 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hk0 h
      · exact h0 h
    · have hc' : c = 1 := by
        have : (c - 1) * y 1 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h h1
      rw [hc'] at hc0
      by_cases h0 : y 0 = 0
      · rw [h0] at hc0
        have : κ * y 1 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact hk0 h
        · exact h1 h
      · have hd' : d = 1 := by
          have : (d - 1) * y 0 = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · linarith
          · exact absurd h h0
        rw [hd'] at hd1
        have e1 : y 0 = -(y 1 * κ) := by linarith
        have e2 : y 1 = -(y 0 * κ) := by linarith
        apply hk1
        have : (1 - κ ^ 2) * y 1 = 0 := by
          rw [e1] at e2
          linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h h1
  have h := hfix0 (v + F16.CoxeterSystem.geometricRepresentation cs w0 v) (by
    rw [map_add, ← F16.Glue.geometricRepresentation_mul_apply, hww,
      F16.Glue.geometricRepresentation_one_apply, add_comm])
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

end Plane2

/-! ## 5d. Counting the points of an orbit fixed by an element -/

section Count

variable {m : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem mem_fixPts {x y : Fin 2 →₀ ℝ} {v : W} :
    y ∈ fixedOrbit(cs, x, v) ↔ (∃ g, σ g x = y) ∧ σ v y = y := by
  rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_fixedPoints_iff]
  rfl

theorem pt_ne_zero {x : Fin 2 →₀ ℝ} (hx : x ≠ 0) (g : W) : σ g x ≠ 0 := by
  intro h
  apply hx
  rw [← F16.Glue.geometricRepresentation_inv_apply_apply cs g x, h, map_zero]

theorem par_pow (k : ℕ) : cs.lengthParity (rotation(cs) ^ k) = 1 := by
  rw [← zpow_natCast]
  exact par_rot cs k

theorem conj_fix {x : Fin 2 →₀ ℝ} {g v : W} (h : σ v (σ g x) = σ g x) : σ (g⁻¹ * v * g) x = x := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h,
    F16.Glue.geometricRepresentation_inv_apply_apply]

theorem rot_pt (hm : 3 ≤ m) {x : Fin 2 →₀ ℝ} (j : ℤ) :
    ∃ k ∈ Finset.range m, σ (rotation(cs) ^ k) x = σ (rotation(cs) ^ j) x := by
  have hord := orderOf_rr cs hm
  have hmpos : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(j % (m : ℤ)).toNat, ?_, ?_⟩
  · rw [Finset.mem_range]
    have := Int.emod_lt_of_pos j hmpos
    have h0 := Int.emod_nonneg j hmpos.ne'
    omega
  · have h0 := Int.emod_nonneg j hmpos.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    congr 2
    have := zpow_mod_orderOf (rotation(cs)) j
    rw [hord] at this
    exact this

variable {x : Fin 2 →₀ ℝ} {t : W}

/-- **The whole orbit**: `W x` has `m` points when its stabilizer is `{1, t}`, `t` a reflection. -/
theorem card_fixPts_one (hm : 3 ≤ m) (hx : x ≠ 0) (ht : σ t x = x) {c : ℤ}
    (htc : t = rotation(cs) ^ c * cs.simple 0) : (fixedOrbit(cs, x, 1)).card = m := by
  have hord := orderOf_rr cs hm
  have ht1 : t ≠ 1 := by
    rw [htc]
    intro h
    exact rot_ne_ref cs 0 c (by rw [zpow_zero, h])
  have hpt : cs.lengthParity t = Multiplicative.ofAdd 1 := by rw [htc]; exact par_ref cs c
  have heq : fixedOrbit(cs, x, 1) = (Finset.range m).image fun k : ℕ => σ (rotation(cs) ^ k) x := by
    ext y
    rw [mem_fixPts, Finset.mem_image]
    constructor
    · rintro ⟨⟨g, rfl⟩, -⟩
      obtain ⟨k, hk | hk⟩ := rot_or_ref cs g
      · obtain ⟨k', hk', e⟩ := rot_pt cs hm (x := x) k
        exact ⟨k', hk', by rw [e, hk]⟩
      · obtain ⟨k', hk', e⟩ := rot_pt cs hm (x := x) (k - c)
        refine ⟨k', hk', ?_⟩
        rw [e, hk, show rotation(cs) ^ k * cs.simple 0 = rotation(cs) ^ (k - c) * t by rw [htc, nf4]; congr 2; ring,
          F16.Glue.geometricRepresentation_mul_apply, ht]
    · rintro ⟨k, -, rfl⟩
      exact ⟨⟨rotation(cs) ^ k, rfl⟩, by rw [map_one]; rfl⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro k hk l hl hkl
  have hkl' : σ ((rotation(cs) ^ l)⁻¹ * rotation(cs) ^ k) x = x := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    simp only at hkl
    rw [hkl, F16.Glue.geometricRepresentation_inv_apply_apply]
  rcases stab2 cs hx ht ht1 hkl' with h | h
  · have := (inv_mul_eq_one.mp h).symm
    have hk' : k < orderOf (rotation(cs)) := by rw [hord]; exact Finset.mem_range.mp hk
    have hl' : l < orderOf (rotation(cs)) := by rw [hord]; exact Finset.mem_range.mp hl
    exact pow_injOn_Iio_orderOf hk' hl' this
  · exfalso
    have := congrArg cs.lengthParity h
    rw [map_mul, map_inv, par_pow, par_pow, hpt, inv_one, one_mul] at this
    exact absurd this (by decide)

/-- An element of even length other than `1` fixes no point of the orbit. -/
theorem fixPts_rot (hx : x ≠ 0) (ht : σ t x = x) {c : ℤ} (htc : t = rotation(cs) ^ c * cs.simple 0) {v : W}
    (hv1 : v ≠ 1) (hvp : cs.lengthParity v = 1) : fixedOrbit(cs, x, v) = ∅ := by
  have ht1 : t ≠ 1 := by
    rw [htc]
    intro h
    exact rot_ne_ref cs 0 c (by rw [zpow_zero, h])
  have hpt : cs.lengthParity t = Multiplicative.ofAdd 1 := by rw [htc]; exact par_ref cs c
  ext y
  constructor
  swap
  · intro hy
    simp at hy
  intro hy
  exfalso
  rw [mem_fixPts] at hy
  obtain ⟨⟨g, rfl⟩, hfix⟩ := hy
  rcases stab2 cs hx ht ht1 (conj_fix cs hfix) with h | h
  · apply hv1
    have : v = g * (g⁻¹ * v * g) * g⁻¹ := by group
    rw [this, h]
    group
  · have := congrArg cs.lengthParity h
    rw [map_mul, map_mul, map_inv, hvp, hpt, mul_one, inv_mul_cancel] at this
    exact absurd this (by decide)

open Classical in
/-- A reflection fixes two points of the orbit if it is conjugate to `t`, none otherwise. -/
theorem card_fixPts_refl (hm : 3 ≤ m) (he : Even m) (hx : x ≠ 0) (ht : σ t x = x) {c : ℤ}
    (htc : t = rotation(cs) ^ c * cs.simple 0) (k : ℤ) :
    (fixedOrbit(cs, x, (rotation(cs) ^ k * cs.simple 0))).card =
      if ∃ h : W, h * (rotation(cs) ^ k * cs.simple 0) * h⁻¹ = t then 2 else 0 := by
  set v := rotation(cs) ^ k * cs.simple 0 with hvdef
  have ht1 : t ≠ 1 := by
    rw [htc]
    intro h
    exact rot_ne_ref cs 0 c (by rw [zpow_zero, h])
  have hv1 : v ≠ 1 := by
    intro h
    exact rot_ne_ref cs 0 k (by rw [zpow_zero, ← h])
  split_ifs with hc
  · obtain ⟨h, hh⟩ := hc
    set y0 := σ h⁻¹ x with hy0
    have hy0ne : y0 ≠ 0 := pt_ne_zero cs hx h⁻¹
    have hfix0 : σ v y0 = y0 := by
      have hv : v = h⁻¹ * t * h := by rw [← hh]; group
      rw [hy0, ← F16.Glue.geometricRepresentation_mul_apply, hv,
        show h⁻¹ * t * h * h⁻¹ = h⁻¹ * t by group, F16.Glue.geometricRepresentation_mul_apply, ht]
    have hset : fixedOrbit(cs, x, v) = {y0, -y0} := by
      ext y
      rw [mem_fixPts, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨g, rfl⟩, hfix⟩
        refine mirror2 cs hv1 hy0ne hfix0 hfix ?_
        rw [hy0, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]
      · rintro (rfl | rfl)
        · exact ⟨⟨h⁻¹, rfl⟩, hfix0⟩
        · refine ⟨⟨rotation(cs) ^ (m / 2) * h⁻¹, ?_⟩, ?_⟩
          · rw [F16.Glue.geometricRepresentation_mul_apply, half_turn cs hm he]
          · rw [map_neg, hfix0]
    rw [hset, Finset.card_pair]
    intro h0
    exact hy0ne (eq_zero_of_neg_eq h0.symm)
  · rw [Finset.card_eq_zero]
    ext y
    constructor
    swap
    · intro hy
      simp at hy
    intro hy
    exfalso
    rw [mem_fixPts] at hy
    obtain ⟨⟨g, rfl⟩, hfix⟩ := hy
    rcases stab2 cs hx ht ht1 (conj_fix cs hfix) with h | h
    · apply hv1
      have : v = g * (g⁻¹ * v * g) * g⁻¹ := by group
      rw [this, h]
      group
    · exact hc ⟨g⁻¹, by rw [inv_inv]; exact h⟩

end Count

/-! ## 5e. The two points `x_{-α_i}` and `x_β` and the reflections fixing them -/

section Points

variable {m : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
  (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2))

theorem sr_apply (i k : Fin 2) : (simpleRoot i : Fin 2 →₀ ℝ) k = if i = k then 1 else 0 :=
  Finsupp.single_apply

/-- The exponent of a node: `s_i = r^(-(i.val : ℤ)) s_0`. -/
theorem simple_eq (i : Fin 2) : cs.simple i = rotation(cs) ^ (-(i.val : ℤ)) * cs.simple 0 := by
  fin_cases i
  · simp
  · simpa using s1_eq cs

theorem ex_add {i j : Fin 2} (h : i ≠ j) : ((-(i.val : ℤ)) + (-(j.val : ℤ))) % 2 = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num at *

theorem xv_ne_zero {a : Fin 2 →₀ ℝ} (ha : a ≠ 0) : xv χ a ≠ 0 := by
  intro h
  have := F44.Bridge.xv_sub cs χ a
  rw [h, map_zero, sub_zero] at this
  exact ha this.symm

theorem perp_unique {j i : Fin 2} (hij : i ≠ j) {a b : Fin 2 →₀ ℝ} (ha : a ∈ positiveRoots cs)
    (hb : b ∈ positiveRoots cs) (ha0 : Bf (simpleRoot j) a = 0) (hb0 : Bf (simpleRoot j) b = 0) : a = b := by
  rw [form_simple_left hij] at ha0 hb0
  set κ := Bf (simpleRoot j) (simpleRoot i)
  have haj : a j = -(a i * κ) := by linarith
  have hbj : b j = -(b i * κ) := by linarith
  have hna := form_root_self cs ha.1
  have hnb := form_root_self cs hb.1
  rw [form_self hij, haj] at hna
  rw [form_self hij, hbj] at hnb
  have hqa : a i ^ 2 * (1 - κ ^ 2) = 1 := by linear_combination hna
  have hqb : b i ^ 2 * (1 - κ ^ 2) = 1 := by linear_combination hnb
  have hq : (1 - κ ^ 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hqa
    norm_num at hqa
  have hsq : a i ^ 2 = b i ^ 2 := by
    have : (a i ^ 2 - b i ^ 2) * (1 - κ ^ 2) = 0 := by linear_combination hqa - hqb
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hq
  have hai : 0 ≤ a i := ha.2 i
  have hbi : 0 ≤ b i := hb.2 i
  have heq : a i = b i := by
    first
    | exact (pow_left_inj₀ hai hbi two_ne_zero).1 hsq
    | nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i + b i)]
  rw [coords hij a, coords hij b, haj, hbj, heq]

theorem perp_of_tau_fix (e : Bool) {a : Fin 2 →₀ ℝ} (ha : a ∈ positiveRoots cs)
    (h : F32.tauC (F44.Bridge.to32 χ) e a = a) : ∀ j, χ.colour j = e → Bf (simpleRoot j) a = 0 := by
  unfold F32.tauC at h
  have hn : ¬∃ i, (F44.Bridge.to32 χ).colour i ≠ e ∧ a = -F32.simpleRoot i := by
    rintro ⟨i, -, h'⟩
    exact pos_ne_neg ha i h'
  rw [if_neg hn] at h
  exact perp_of_fix cs χ e a h

/-- For each colour `e` there is a positive root orthogonal to the simple root of colour `e`. -/
theorem exists_perp (hm : 3 ≤ m) (he : Even m) (e : Bool) :
    ∃ β ∈ positiveRoots cs, ∀ j, χ.colour j = e → Bf (simpleRoot j) β = 0 := by
  obtain ⟨t, ht⟩ := exists_colour hm cs χ (if ((χ.order + 2) / 2) % 2 = 1 then e else !e)
  obtain ⟨-, -, hpos, hfix⟩ := (F32.path_O cs (irred hm) (F44.Bridge.to32 χ) t).2 (opp_eq hm he cs χ t)
  have hidx : (if ((F44.Bridge.to32 χ).order + 2) / 2 % 2 = 1 then (F44.Bridge.to32 χ).colour t
      else !(F44.Bridge.to32 χ).colour t) = e := by
    show (if (χ.order + 2) / 2 % 2 = 1 then χ.colour t else !χ.colour t) = e
    rw [ht]
    split_ifs <;> simp
  rw [hidx] at hfix
  exact ⟨_, hpos, perp_of_tau_fix cs χ e hpos hfix⟩

/-- `S`: the point of the positive root `β ⊥ α_b` is `(β_w / 2) α_w`. -/
theorem xv_S (hm : 3 ≤ m) {b w : Fin 2} (hb : χ.colour b = true) (hw : χ.colour w = false) (hbw : b ≠ w)
    {β : Fin 2 →₀ ℝ} (hperp : Bf (simpleRoot b) β = 0) : xv χ β = (β w / 2) • simpleRoot w := by
  rw [F44.Bridge.xv_eq_iff, prod_eq hm cs χ hb, prod_eq hm cs χ hw, F16.Glue.geometricRepresentation_mul_apply,
    map_smul, F16.Glue.geometricRepresentation_simple_simpleRoot, map_smul, map_neg,
    F16.Glue.geometricRepresentation_simple_apply]
  rw [form_simple_left hbw.symm] at hperp
  ext k
  rcases fin2_cases hbw k with rfl | rfl
  · simp [sr_apply, hbw, hbw.symm]
    linarith
  · simp [sr_apply, hbw, hbw.symm]
    try ring

/-- `S R`: the point of the positive root `β ⊥ α_w` is `(β_b / 2) s_w α_b`. -/
theorem xv_SR (hm : 3 ≤ m) {b w : Fin 2} (hb : χ.colour b = true) (hw : χ.colour w = false) (hbw : b ≠ w)
    {β : Fin 2 →₀ ℝ} (hperp : Bf (simpleRoot w) β = 0) :
    xv χ β = (β b / 2) • σ (cs.simple w) (simpleRoot b) := by
  have hss : σ (cs.simple w) (σ (cs.simple w) (simpleRoot b)) = simpleRoot b := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, CoxeterSystem.simple_mul_simple_self,
      F16.Glue.geometricRepresentation_one_apply]
  rw [F44.Bridge.xv_eq_iff, prod_eq hm cs χ hb, prod_eq hm cs χ hw, F16.Glue.geometricRepresentation_mul_apply,
    map_smul, hss, map_smul, F16.Glue.geometricRepresentation_simple_simpleRoot,
    F16.Glue.geometricRepresentation_simple_apply]
  rw [form_simple_left hbw] at hperp
  ext k
  rcases fin2_cases hbw k with rfl | rfl
  · simp [sr_apply, hbw, hbw.symm]
    try ring
  · simp [sr_apply, hbw, hbw.symm]
    rw [F16.Glue.geometricForm_comm (simpleRoot k) (simpleRoot b)] at *
    linarith

end Points

section Total

variable {m : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
  (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2))

open Classical in
/-- **The count from two points.** If `x_A, x_B ≠ 0` are fixed by the reflections `r^(c_A) s_0`, `r^(c_B) s_0`
and `c_A + m/2 + c_B` is odd, then the points of `W x_A` fixed by `u` and the points of `W x_B` fixed by
`w_0 u` number `m, m, 2, 0` together. -/
theorem total_count (hm : 3 ≤ m) (he : Even m) {xA xB : Fin 2 →₀ ℝ} (hxA : xA ≠ 0) (hxB : xB ≠ 0)
    {cA cB : ℤ} (hA : σ (rotation(cs) ^ cA * cs.simple 0) xA = xA) (hB : σ (rotation(cs) ^ cB * cs.simple 0) xB = xB)
    (hpar : (cA + ((m / 2 : ℕ) : ℤ) + cB) % 2 = 1) (u : W) :
    (fixedOrbit(cs, xA, u)).card + (fixedOrbit(cs, xB, (rotation(cs) ^ (m / 2) * u))).card =
      (if u = 1 then m
       else if u = (cs.simple 0 * cs.simple 1) ^ (m / 2) then m
       else if cs.IsReflection u then 2 else 0) := by
  have hord := orderOf_rr cs hm
  have hw0 : rotation(cs) ^ (m / 2) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; omega)
  have hww : rotation(cs) ^ (m / 2) * rotation(cs) ^ (m / 2) = 1 := by
    rw [← pow_add, show m / 2 + m / 2 = m by obtain ⟨k, hk⟩ := he; omega]
    have := pow_orderOf_eq_one (rotation(cs))
    rw [hord] at this
    exact this
  have hpw : cs.lengthParity (rotation(cs) ^ (m / 2)) = 1 := par_pow cs _
  obtain ⟨k, rfl | rfl⟩ := rot_or_ref cs u
  · have hp : cs.lengthParity (rotation(cs) ^ k) = 1 := par_rot cs k
    have hnr : ¬ cs.IsReflection (rotation(cs) ^ k) := by
      rw [isRefl_iff]
      rintro ⟨l, hl⟩
      exact rot_ne_ref cs k l hl
    by_cases h1 : rotation(cs) ^ k = 1
    · rw [if_pos h1, h1, mul_one, card_fixPts_one cs hm hxA hA rfl, fixPts_rot cs hxB hB rfl hw0 hpw,
        Finset.card_empty, add_zero]
    · by_cases h2 : rotation(cs) ^ k = (cs.simple 0 * cs.simple 1) ^ (m / 2)
      · rw [if_neg h1, if_pos h2, h2]
        rw [fixPts_rot cs hxA hA rfl hw0 hpw, hww, card_fixPts_one cs hm hxB hB rfl, Finset.card_empty, zero_add]
      · rw [if_neg h1, if_neg h2, if_neg hnr, fixPts_rot cs hxA hA rfl h1 hp]
        rw [fixPts_rot cs hxB hB rfl ?_ ?_]
        · simp
        · intro h
          apply h2
          have := inv_eq_of_mul_eq_one_right h
          rw [← this]
          exact inv_eq_of_mul_eq_one_right hww
        · rw [map_mul, hpw, hp, one_mul]
  · have hr : cs.IsReflection (rotation(cs) ^ k * cs.simple 0) := (isRefl_iff cs _).2 ⟨k, rfl⟩
    have h1 : rotation(cs) ^ k * cs.simple 0 ≠ 1 := fun h => rot_ne_ref cs 0 k (by rw [zpow_zero, h])
    have h2 : rotation(cs) ^ k * cs.simple 0 ≠ (cs.simple 0 * cs.simple 1) ^ (m / 2) := by
      intro h
      have := congrArg cs.lengthParity h
      rw [par_ref] at this
      exact absurd (this.trans hpw) (by decide)
    rw [if_neg h1, if_neg h2, if_pos hr]
    have e : rotation(cs) ^ (m / 2) * (rotation(cs) ^ k * cs.simple 0) = rotation(cs) ^ (((m / 2 : ℕ) : ℤ) + k) * cs.simple 0 := by
      rw [← zpow_natCast, nf4]
    rw [e, card_fixPts_refl cs hm he hxA hA rfl k, card_fixPts_refl cs hm he hxB hB rfl _]
    simp only [refl_conj_iff cs hm he]
    split_ifs <;> omega

theorem colour_eq_of_ne (hm : 3 ≤ m) {e : Bool} {i i0 : Fin 2} (h1 : χ.colour i ≠ e) (h2 : χ.colour i0 ≠ e) :
    i = i0 := by
  apply colour_inj hm cs χ
  revert h1 h2
  generalize χ.colour i = x
  generalize χ.colour i0 = y
  intro h1 h2
  cases x <;> cases y <;> cases e <;> simp_all

open Classical in
theorem count_A_eq (hm : 3 ≤ m) (F : Refl) (u : W) {i0 : Fin 2} (hi0 : χ.colour i0 ≠ (labelReflection F).colour) :
    ((verts (cpf cs χ)).filter fun v => ∃ i, χ.colour i ≠ (labelReflection F).colour ∧ v.root = -simpleRoot i ∧
        F16.CoxeterSystem.geometricRepresentation cs u v.pt = v.pt).card =
      (fixedOrbit(cs, (xv χ (-simpleRoot i0)), u)).card := by
  apply Finset.card_bij (fun v _ => v.pt)
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvv, i, hi, hroot, hfix⟩ := hv
    obtain ⟨-, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hvv
    have hii : i = i0 := colour_eq_of_ne cs χ hm hi hi0
    rw [mem_fixPts]
    refine ⟨⟨g, ?_⟩, hfix⟩
    rw [hg, hroot, hii]
  · intro v1 hv1 v2 hv2 h
    rw [Finset.mem_filter] at hv1 hv2
    obtain ⟨-, i, hi, hr1, -⟩ := hv1
    obtain ⟨-, i', hi', hr2, -⟩ := hv2
    have e1 := colour_eq_of_ne cs χ hm hi hi0
    have e2 := colour_eq_of_ne cs χ hm hi' hi0
    obtain ⟨a1, p1⟩ := v1
    obtain ⟨a2, p2⟩ := v2
    simp only at h hr1 hr2
    rw [hr1, hr2, e1, e2, h]
  · intro y hy
    rw [mem_fixPts] at hy
    obtain ⟨⟨g, rfl⟩, hfix⟩ := hy
    refine ⟨⟨-simpleRoot i0, σ g (xv χ (-simpleRoot i0))⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨F44.Vert.mk_mem_verts cs χ (F44.Vert.neg_simpleRoot_mem_aPos cs i0) g, i0, hi0, rfl, hfix⟩

open Classical in
theorem count_B_eq (hm : 3 ≤ m) (he : Even m) (F : Refl) (u : W) {β : Fin 2 →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hβp : ∀ j, χ.colour j = (labelReflection F).colour → Bf (simpleRoot j) β = 0) :
    ((verts (cpf cs χ)).filter fun v => v.root ∈ positiveRoots cs ∧
        (∀ j, χ.colour j = (labelReflection F).colour →
          F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2)) (simpleRoot j) v.root = 0) ∧
        F16.CoxeterSystem.geometricRepresentation cs u v.pt = -v.pt).card =
      (fixedOrbit(cs, (xv χ β), (rotation(cs) ^ (m / 2) * u))).card := by
  obtain ⟨j0, hj0⟩ := exists_colour hm cs χ ((labelReflection F).colour)
  obtain ⟨i1, hi1⟩ := exists_colour hm cs χ (!(labelReflection F).colour)
  have hij : i1 ≠ j0 := by
    rintro rfl
    rw [hj0] at hi1
    cases h : (labelReflection F).colour <;> simp [h] at hi1
  have huniq : ∀ a, a ∈ positiveRoots cs → (∀ j, χ.colour j = (labelReflection F).colour → Bf (simpleRoot j) a = 0) → a = β :=
    fun a ha hap => perp_unique cs hij ha hβ (hap j0 hj0) (hβp j0 hj0)
  have hneg : ∀ y, σ (rotation(cs) ^ (m / 2) * u) y = y ↔ σ u y = -y := by
    intro y
    rw [F16.Glue.geometricRepresentation_mul_apply, half_turn cs hm he, neg_eq_iff_eq_neg]
  apply Finset.card_bij (fun v _ => v.pt)
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvv, hpos, hperp, hfix⟩ := hv
    obtain ⟨-, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hvv
    have hr := huniq _ hpos hperp
    rw [mem_fixPts]
    refine ⟨⟨g, ?_⟩, (hneg _).2 hfix⟩
    rw [hg, hr]
  · intro v1 hv1 v2 hv2 h
    rw [Finset.mem_filter] at hv1 hv2
    have e1 := huniq _ hv1.2.1 hv1.2.2.1
    have e2 := huniq _ hv2.2.1 hv2.2.2.1
    obtain ⟨a1, p1⟩ := v1
    obtain ⟨a2, p2⟩ := v2
    simp only at h e1 e2
    rw [e1, e2, h]
  · intro y hy
    rw [mem_fixPts] at hy
    obtain ⟨⟨g, rfl⟩, hfix⟩ := hy
    refine ⟨⟨β, σ g (xv χ β)⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨F44.Vert.mk_mem_verts cs χ ((F44.Bridge.mem_aPos cs β).2 (Or.inl hβ)) g, hβ, hβp, (hneg _).1 hfix⟩

open Classical in

theorem goal2 (hm : 3 ≤ m) (he : Even m) (F : Refl) (u : W) :
    ((verts (cpf cs χ)).filter fun v => Tmap χ F u v = v).card =
      (if u = 1 then m
       else if u = (cs.simple 0 * cs.simple 1) ^ (m / 2) then m
       else if cs.IsReflection u then 2 else 0) := by
  rw [goal2_split hm cs χ F u]
  obtain ⟨b, hb⟩ := exists_colour hm cs χ true
  obtain ⟨w, hw⟩ := exists_colour hm cs χ false
  have hbw : b ≠ w := by
    rintro rfl
    rw [hb] at hw
    exact Bool.noConfusion hw
  have hpar0 := ex_add hbw
  obtain ⟨β, hβ, hβp⟩ := exists_perp cs χ hm he ((labelReflection F).colour)
  have hβ0 : β ≠ 0 := F16.Glue.root_ne_zero cs hβ.1
  have hxne : ∀ i : Fin 2, xv χ (-simpleRoot i) ≠ 0 := fun i =>
    xv_ne_zero cs χ (neg_ne_zero.2 (F16.Glue.simpleRoot_ne_zero i))
  rw [count_B_eq cs χ hm he F u hβ hβp]
  cases F
  · rw [count_A_eq cs χ hm Refl.S u (i0 := w) (by simp [labelReflection, F32.Refl.colour, hw])]
    have hA : σ (rotation(cs) ^ (2 * (-(w.val : ℤ)) - (-(b.val : ℤ))) * cs.simple 0) (xv χ (-simpleRoot w)) = xv χ (-simpleRoot w) := by
      have h := F44.Orth.conj_fix_black cs χ (-simpleRoot w) hb (by simp [sr_apply, hbw.symm])
      rw [prod_eq hm cs χ hw] at h
      have e : rotation(cs) ^ (2 * (-(w.val : ℤ)) - (-(b.val : ℤ))) * cs.simple 0 = cs.simple w * cs.simple b * cs.simple w := by
        rw [simple_eq cs w, simple_eq cs b, nf5, nf4]
        congr 2
        ring
      rw [e]
      exact h
    have hB : σ (rotation(cs) ^ (((m / 2 : ℕ) : ℤ) + (-(w.val : ℤ))) * cs.simple 0) (xv χ β) = xv χ β := by
      rw [xv_S cs χ hm hb hw hbw (hβp b hb)]
      have e : rotation(cs) ^ (((m / 2 : ℕ) : ℤ) + (-(w.val : ℤ))) * cs.simple 0 = rotation(cs) ^ (m / 2) * cs.simple w := by
        rw [simple_eq cs w, ← zpow_natCast, nf4]
      rw [e, F16.Glue.geometricRepresentation_mul_apply, map_smul,
        F16.Glue.geometricRepresentation_simple_simpleRoot, half_turn cs hm he, smul_neg, neg_neg]
    exact total_count cs hm he (hxne w) (xv_ne_zero cs χ hβ0) hA hB (by omega) u
  · rw [count_A_eq cs χ hm Refl.SR u (i0 := b) (by simp [labelReflection, F32.Refl.colour, hb])]
    have hA : σ (rotation(cs) ^ ((-(w.val : ℤ))) * cs.simple 0) (xv χ (-simpleRoot b)) = xv χ (-simpleRoot b) := by
      have h := F44.Orth.simple_fix_white cs χ (-simpleRoot b) hw (by simp [sr_apply, hbw])
      rw [simple_eq cs w] at h
      exact h
    have hB : σ (rotation(cs) ^ (((m / 2 : ℕ) : ℤ) + (2 * (-(w.val : ℤ)) - (-(b.val : ℤ)))) * cs.simple 0) (xv χ β) = xv χ β := by
      rw [xv_SR cs χ hm hb hw hbw (hβp w hw)]
      have e : rotation(cs) ^ (((m / 2 : ℕ) : ℤ) + (2 * (-(w.val : ℤ)) - (-(b.val : ℤ)))) * cs.simple 0 =
          rotation(cs) ^ (m / 2) * (cs.simple w * cs.simple b * cs.simple w) := by
        rw [simple_eq cs w, simple_eq cs b, nf5, nf4, ← zpow_natCast, nf4]
        congr 2
        ring
      have hss : σ (cs.simple w) (σ (cs.simple w) (simpleRoot b)) = simpleRoot b := by
        rw [← F16.Glue.geometricRepresentation_mul_apply, CoxeterSystem.simple_mul_simple_self,
          F16.Glue.geometricRepresentation_one_apply]
      rw [e, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_mul_apply, map_smul, hss, map_smul,
        F16.Glue.geometricRepresentation_simple_simpleRoot, map_smul, map_neg, half_turn cs hm he, smul_neg,
        neg_neg]
    exact total_count cs hm he (hxne b) (xv_ne_zero cs χ hβ0) hA hB (by omega) u

end Total

section EndStatement

/-- Proved reduction: the vertices of `K(F, u)` are counted by the atoms of `CPF(W)` under `T = F ∘ u`. -/
theorem card_verts_Kfw {W : Type} [Group W] [Finite W] {k : ℕ}
    (cs : CoxeterSystem (CoxeterMatrix.I k) W) (χ : Bicolouring cs) (F : Refl) (u : W) :
    (verts (Kfw cs χ F u)).card = (atoms (cpf cs χ) (Tmap χ F u)).card := by
  unfold Kfw
  rw [verts_orbitC, Finset.card_map]

open Classical in
/-- Proved reduction (any complex data `Y`, any vertex map `T`): if every atom is a singleton, the atoms are
exactly the singletons `{v}` of the `T`-fixed vertices `v` of `Y`, so they are counted by the fixed vertices. -/
theorem card_atoms_of_singletons {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (h : ∀ a ∈ atoms Y T, a.card = 1) :
    (atoms Y T).card = ((verts Y).filter fun v => T v = v).card := by
  have hset : atoms Y T = ((verts Y).filter fun v => T v = v).map
      ⟨fun v => ({v} : Finset V), Finset.singleton_injective⟩ := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · intro ha
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h a ha)
      have hs := atoms_spec Y T {v} ha
      refine ⟨v, ⟨?_, ?_⟩, rfl⟩
      · unfold verts
        rw [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨⟨{v}, hs.1, Finset.mem_singleton_self v⟩, hs.1⟩
      · have h2 := hs.2.2
        rw [Finset.image_singleton, Finset.singleton_inj] at h2
        exact h2
    · rintro ⟨v, ⟨hv, hT⟩, rfl⟩
      unfold verts at hv
      rw [Finset.mem_filter] at hv
      unfold atoms
      rw [Finset.mem_filter]
      refine ⟨hv.2, Finset.singleton_nonempty v, ?_, ?_⟩
      · rw [Finset.image_singleton, hT]
      · intro t _ hts htn _
        exact (Finset.Nonempty.subset_singleton_iff htn).mp hts
  rw [hset, Finset.card_map]

/-- A singleton atom `{v}` has `T v = v`. -/
theorem fixed_of_singleton_atom {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V) (v : V)
    (hv : ({v} : Finset V) ∈ atoms Y T) : T v = v := by
  have h2 := (atoms_spec Y T {v} hv).2.2
  rw [Finset.image_singleton, Finset.singleton_inj] at h2
  exact h2

/-- Proved reduction for (a): if every atom is a singleton and no two distinct `T`-fixed vertices span an edge of
`Y`, then `O_T(Y)` has no face with two vertices. -/
theorem no_two_face {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (h : ∀ a ∈ atoms Y T, a.card = 1)
    (hne : ∀ v w : V, v ≠ w → T v = v → T w = w → ({v, w} : Finset V) ∉ Y) :
    ∀ s ∈ orbitC Y T, s.card ≠ 2 := by
  intro s hs hcard
  unfold orbitC at hs
  rw [Finset.mem_filter, Finset.mem_powerset] at hs
  obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hcard
  have hA : A ∈ (atoms Y T).map (AtomOf.emb V) := hs.1 (Finset.mem_insert_self A {B})
  have hB : B ∈ (atoms Y T).map (AtomOf.emb V) :=
    hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  rw [Finset.mem_map] at hA hB
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h a ha)
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (h b hb)
  have hvw : v ≠ w := by
    rintro rfl
    exact hAB rfl
  have hu : (({AtomOf.emb V {v}, AtomOf.emb V {w}} : Finset (AtomOf V)).biUnion AtomOf.val) =
      ({v, w} : Finset V) := by
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    rfl
  have hY := hs.2
  rw [hu] at hY
  exact hne v w hvw (fixed_of_singleton_atom Y T v ha) (fixed_of_singleton_atom Y T w hb) hY

variable {m : ℕ}

open Classical in

theorem c264_of_goal2 (m : ℕ) (hm : Even m) (h4 : 3 ≤ m) {W : Type} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (F : Refl) (u : W)
    (hcount : ((verts (cpf cs χ)).filter fun v => Tmap χ F u v = v).card =
        (if u = 1 then m
         else if u = (cs.simple 0 * cs.simple 1) ^ (m / 2) then m
         else if cs.IsReflection u then 2 else 0)) :
    (∀ s ∈ Kfw cs χ F u, s.card ≠ 2) ∧
      (verts (Kfw cs χ F u)).card =
        (if u = 1 then m
         else if u = (cs.simple 0 * cs.simple 1) ^ (m / 2) then m
         else if cs.IsReflection u then 2 else 0) := by
  have hsing : ∀ a ∈ atoms (cpf cs χ) (Tmap χ F u), a.card = 1 := goal1 h4 hm cs χ F u
  refine ⟨?_, ?_⟩
  · exact no_two_face _ _ hsing (goal3 h4 cs χ F u)
  · rw [card_verts_Kfw]
    rw [card_atoms_of_singletons _ _ hsing]
    first
    | exact hcount
    | convert hcount using 3

open Classical in
/-- `K(F, u)` has no edge, and its vertex count is `m, m, 2, 0` for
`u = 1`, the half-turn, a reflection, any other rotation. -/
theorem c264 (m : ℕ) (hm : Even m) (h4 : 3 ≤ m) {W : Type} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) (F : Refl) (u : W) :
    (∀ s ∈ Kfw cs χ F u, s.card ≠ 2) ∧
      (verts (Kfw cs χ F u)).card =
        (if u = 1 then m
         else if u = (cs.simple 0 * cs.simple 1) ^ (m / 2) then m
         else if cs.IsReflection u then 2 else 0) := by
  exact c264_of_goal2 m hm h4 cs χ F u (goal2 cs χ h4 hm F u)

end EndStatement

theorem face_card_le_one_of_no_edge {V : Type*} [DecidableEq V] {Y : Finset (Finset V)}
    (hc : F1.IsComplex Y) (hn : ∀ s ∈ Y, s.card ≠ 2) {s} (hs : s ∈ Y) : s.card ≤ 1 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  have hsub : ({x, y} : Finset V) ⊆ s := Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
  exact hn _ (hc.2 _ hs _ hsub) (Finset.card_pair hxy)

section Cycle

variable {m : ℕ} {W : Type} [Group W] [Finite W]
variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
local notation "Z" => ZMod (m + 2)
local notation "V" => Fin 2 →₀ ℝ

theorem level_singleton (hm : 3 ≤ m) (k : ℕ) : ∃! a, a ∈ lev χ k := by
  let e : Bool := if k % 2 = 0 then false else true
  obtain ⟨j, hj⟩ := exists_colour hm cs χ e
  have he (i : Fin 2) : (if k % 2 = 0 then χ.colour i else !χ.colour i) = false ↔ χ.colour i = e := by
    dsimp [e]
    split <;> cases χ.colour i <;> decide
  refine ⟨F20.qWalk (F44.Bridge.to20 χ) j k, (F44.OptApi.l1_mem_lev_iff cs χ k _).2
    ⟨j, (he j).2 hj, rfl⟩, ?_⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := (F44.OptApi.l1_mem_lev_iff cs χ k _).1 ha
  rw [colour_inj hm cs χ ((he i).1 hi |>.trans hj.symm)]

theorem cycle_coordinates (hm : 3 ≤ m) {w b : Fin 2}
    (hw : χ.colour w = false) (hb : χ.colour b = true) :
    ∃ L : Z → V, Function.Injective L ∧ (∀ z, L z ∈ aPos cs) ∧
      (∀ a ∈ aPos cs, ∃ z, L z = a) ∧ (∀ z, Rphi χ (L z) = L (z+2)) ∧
      L 0 = -simpleRoot w ∧ L 1 = simpleRoot b ∧ L (-1) = -simpleRoot b := by
  classical
  let L (z : Z) := (level_singleton cs χ hm z.val).choose
  have hL (z : Z) := (level_singleton cs χ hm z.val).choose_spec
  have hv (z : Z) : z.val ≤ χ.order + 1 := by
    rw [order_eq hm cs χ]
    have := ZMod.val_lt z
    omega
  have hA (z : Z) : L z ∈ aPos cs :=
    F44.OptApi.levels_sub cs χ _ (hv z) (hL z).1
  have hR (z : Z) : Rphi χ (L z) = L (z+2) := by
    apply (hL (z+2)).2
    have h := F44.OptApi.levels_shift cs (irred hm) χ _ (hv z)
    rw [order_eq hm cs χ] at h
    rw [ZMod.val_add, ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega : 2 < m+2), ← h]
    exact ⟨_, (hL z).1, rfl⟩
  refine ⟨L, ?_, hA, ?_, hR, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, -, hi⟩ := F44.OptApi.levels_part cs (irred hm) χ _ (hA x)
    apply ZMod.val_injective
    exact (hi _ ⟨hv x, (hL x).1⟩).trans (hi _ ⟨hv y, hxy ▸ (hL y).1⟩).symm
  · intro a ha
    obtain ⟨k, ⟨hk, hka⟩, -⟩ := F44.OptApi.levels_part cs (irred hm) χ a ha
    have hk' : k < m+2 := by rw [order_eq hm cs χ] at hk; omega
    refine ⟨(k : Z), Eq.symm ((hL (k : Z)).2 a ?_)⟩
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk']
  · exact ((hL 0).2 _ ((F44.Bridge.mem_lev_zero χ _).2 ⟨w, hw, rfl⟩)).symm
  · have hone : L 1 = simpleRoot b := by
      symm
      apply (hL 1).2
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m+2)]
      exact (F44.Bridge.mem_lev_one χ _).2 ⟨b, hb, rfl⟩
    refine ⟨hone, (F44.Bridge.rphi_bijOn cs χ).injOn (hA _) (F44.Vert.neg_simpleRoot_mem_aPos cs b) ?_⟩
    rw [hR, show (-1 : Z) + 2 = 1 by ring, hone, F44.Vert.rphi_black χ hb]

theorem double_unit (ho : ¬Even m) : ∃ d : Z, 2*d = 1 := by
  have hm := Nat.even_iff.mpr.mt ho
  have h : 2 * ((m+3)/2) = (m+2)+1 := by omega
  refine ⟨(((m+3)/2 : ℕ) : Z), ?_⟩
  calc
    _ = ((2 * ((m+3)/2) : ℕ) : Z) := by push_cast; rfl
    _ = (((m+2 : ℕ) : Z) + 1) := by rw [h, Nat.cast_add_one]
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

theorem double_induction {n : ℕ} [NeZero n] {d : ZMod n} (hd : 2*d = 1)
    (P : ZMod n → Prop) (h0 : P 0) (hstep : ∀ x, P x → P (x+2)) (x : ZMod n) : P x := by
  have h (k : ℕ) : P (2*(k : ZMod n)) := by
    induction k with
    | zero => simpa using h0
    | succ k ih => simpa [Nat.cast_succ, mul_add] using hstep _ ih
  have hp := h (d*x).val
  rwa [ZMod.natCast_zmod_val, ← mul_assoc, hd, one_mul] at hp

theorem neighbours_negative (hm : 3 ≤ m) {w b : Fin 2} (hwb : w ≠ b)
    {a : V} (ha : a ∈ aPos cs) :
    Compat χ (-simpleRoot w) a ↔ a = simpleRoot b ∨ a = -simpleRoot b := by
  constructor
  · intro hc
    rcases (F44.Bridge.mem_aPos cs _).1 ha with hp | ⟨i, rfl⟩
    · left
      have h0 := (F44.Bridge.compat_neg_simpleRoot cs (irred hm) χ w hp).1 hc
      have hn := form_root_self cs hp.1
      rw [form_self hwb, h0] at hn
      have hs : a b ^ 2 = 1 := by simpa using hn
      have hb : a b = 1 := by nlinarith [hp.2 b, sq_nonneg (a b - 1)]
      rw [coords hwb a, hb, h0, zero_smul, one_smul, add_zero]
    · rcases fin2_cases hwb i with rfl | rfl
      · exact False.elim (F44.Bridge.not_compat_self cs (irred hm) χ _ hc)
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · apply (F44.Bridge.compat_neg_simpleRoot cs (irred hm) χ w
        ⟨F16.Glue.simpleRoot_mem_roots cs b, ?_⟩).2
      · simp [sr_apply, hwb.symm]
      · intro i
        simp only [sr_apply]
        split <;> norm_num
    · exact F44.Bridge.compat_neg_neg cs (irred hm) χ hwb

theorem odd_cycle_actions (hm : 3 ≤ m) (ho : ¬Even m) {w b : Fin 2}
    (hw : χ.colour w = false) (hb : χ.colour b = true)
    (L : Z → V) (hinj : Function.Injective L) (hA : ∀ z, L z ∈ aPos cs)
    (hR : ∀ z, Rphi χ (L z) = L (z+2)) (h0 : L 0 = -simpleRoot w)
    (hp : L 1 = simpleRoot b) (hn : L (-1) = -simpleRoot b) :
    (∀ x, Sphi χ (L x) = L (-x)) ∧
      (∀ x y, Compat χ (L x) (L y) ↔ y = x+1 ∨ y = x-1) := by
  obtain ⟨d, hd⟩ := double_unit ho
  have hwb : w ≠ b := by rintro rfl; simp [hw] at hb
  constructor
  · apply double_induction hd
    · simpa [h0] using F44.Vert.sphi_white χ hw
    · intro x ih
      have hback : Sphi χ (L (-x)) = L x := by
        rw [← ih, F44.Bridge.sphi_sphi cs χ (hA x)]
      have h := F44.Bridge.srphi_srphi cs χ (hA (-(x+2)))
      rwa [hR, show -(x+2)+2 = -x by ring, hback, hR] at h
  · apply double_induction hd
    · intro y
      rw [h0, neighbours_negative cs χ hm hwb (hA y), ← hn, ← hp,
        hinj.eq_iff, hinj.eq_iff]
      simp
    · intro x ih y
      by_cases heq : x+2 = y
      · subst y
        have hne : (1 : Z) ≠ 0 := by
          intro h
          have := (ZMod.natCast_eq_zero_iff 1 (m+2)).1 (by simpa using h)
          have := Nat.le_of_dvd (by decide : 0 < 1) this
          omega
        have h1 : x+2 ≠ x+2+1 := by intro hh; apply hne; linear_combination -hh
        have h2 : x+2 ≠ x+2-1 := by intro hh; apply hne; linear_combination hh
        simp [F44.Bridge.not_compat_self cs (irred hm), h1, h2]
      · have hne : L x ≠ L (y-2) := fun h => heq (by have := hinj h; linear_combination this)
        have h := F44.Bridge.compat_rphi cs (irred hm) χ (hA x) (hA (y-2)) hne
        rw [hR, hR, sub_add_cancel, ih] at h
        rw [h]
        constructor <;> rintro (e | e)
        · left; linear_combination e
        · right; linear_combination e
        · left; linear_combination e
        · right; linear_combination e

end Cycle

section OddGroup

variable {m : ℕ} {W : Type} [Group W]
variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)

theorem rotation_double_half (hm : 3 ≤ m) {d : ℤ} (hd : 2*d = (m:ℤ)+1) (k : ℤ) :
    rotation(cs) ^ (2*d*k) = rotation(cs) ^ k := by
  have hr : rotation(cs) ^ (m : ℤ) = 1 := by
    simpa only [zpow_natCast, orderOf_rr cs hm] using pow_orderOf_eq_one (rotation(cs))
  rw [hd, add_mul, one_mul, zpow_add, zpow_mul, hr, one_zpow, one_mul]

theorem refl_ne_id {t : W} (ht : cs.IsReflection t) : t ≠ 1 := by
  obtain ⟨c, rfl⟩ := (isRefl_iff cs _).1 ht
  intro h
  apply rot_ne_ref cs 0 c
  rw [zpow_zero, h]

theorem reflection_transporter_odd (hm : 3 ≤ m) (ho : ¬Even m) {t u : W}
    (ht : cs.IsReflection t) (hu : cs.IsReflection u) :
    ∃ h : W, ∀ g : W, u*g = g*t ↔ g = h ∨ g = h*t := by
  obtain ⟨c, rfl⟩ := (isRefl_iff cs _).1 ht
  obtain ⟨k, rfl⟩ := (isRefl_iff cs _).1 hu
  set t := rotation(cs) ^ c * cs.simple 0
  set u := rotation(cs) ^ k * cs.simple 0
  let d : ℤ := ((m : ℤ)+1)/2
  have hd : 2*d = (m : ℤ)+1 := by
    have := Nat.even_iff.mpr.mt ho
    dsimp [d]
    omega
  have htt : t*t = 1 := by simp [t, nf5]
  have hcrot (j : ℤ) (hc : rotation(cs) ^ j * t = t * rotation(cs) ^ j) : rotation(cs) ^ j = 1 := by
    dsimp only [t] at hc
    rw [nf4, nf2] at hc
    have he := congrArg (fun z : W => z * rotation(cs) ^ (j-c)) (mul_right_cancel hc)
    rw [nf1, nf1, show j+c+(j-c)=2*j by ring, show c-j+(j-c)=0 by ring, zpow_zero] at he
    rw [← rotation_double_half cs hm hd j, show 2*d*j=(2*j)*d by ring, zpow_mul, he, one_zpow]
  have central (v : W) (hv : v*t = t*v) : v = 1 ∨ v = t := by
    obtain ⟨j, rfl | rfl⟩ := rot_or_ref cs v
    · exact Or.inl (hcrot j hv)
    · right
      have he : rotation(cs) ^ j * cs.simple 0 * t = rotation(cs) ^ (j-c) := nf5 cs _ _
      have hc := hcrot (j-c) (by rw [← he, ← mul_assoc t, ← hv])
      rw [← he] at hc
      calc
        _ = (rotation(cs) ^ j * cs.simple 0) * (t*t) := by rw [htt, mul_one]
        _ = t := by rw [← mul_assoc, hc, one_mul]
  let j := d*(k-c)
  let h := rotation(cs) ^ j
  have hh : u*h = h*t := by
    change rotation(cs) ^ k * cs.simple 0 * rotation(cs) ^ j = rotation(cs) ^ j * (rotation(cs) ^ c * cs.simple 0)
    rw [nf2, nf4]
    apply congrArg (fun z => z * cs.simple 0)
    have he : rotation(cs) ^ (2*j) = rotation(cs) ^ (k-c) := by
      dsimp only [j]
      rw [← mul_assoc, rotation_double_half cs hm hd]
    have he' := congrArg (fun z : W => z * rotation(cs) ^ (c-j)) he
    rw [nf1, nf1, show 2*j+(c-j)=j+c by ring, show k-c+(c-j)=k-j by ring] at he'
    exact he'.symm
  refine ⟨h, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · have hh' : h⁻¹*u = t*h⁻¹ := by
      calc
        _ = h⁻¹*(u*h)*h⁻¹ := by group
        _ = _ := by rw [hh]; group
    have hc : (h⁻¹*g)*t = t*(h⁻¹*g) := by rw [mul_assoc, ← hg, ← mul_assoc, hh', mul_assoc]
    rcases central _ hc with h1 | h1
    · exact Or.inl ((inv_mul_eq_one.mp h1).symm)
    · exact Or.inr (by rw [← h1]; group)
  · rintro (rfl | rfl)
    · exact hh
    · rw [← mul_assoc, hh, mul_assoc]

theorem reflection_of_transporter {u t g : W} (ht : cs.IsReflection t) (h : u*g = g*t) :
    cs.IsReflection u := by
  obtain ⟨v,i,hv⟩ := ht
  refine ⟨g*v, i, ?_⟩
  calc
    u = (u*g)*g⁻¹ := by group
    _ = (g*v)*cs.simple i*(g*v)⁻¹ := by rw [h, hv]; group

open Classical in
theorem card_reflection_transporter [Fintype W] (hm : 3 ≤ m) (ho : ¬Even m) (u t : W)
    (ht : cs.IsReflection t) :
    (Finset.univ.filter (fun g : W => u*g = g*t)).card = if cs.IsReflection u then 2 else 0 := by
  classical
  split_ifs with hu
  · obtain ⟨h, hh⟩ := reflection_transporter_odd cs hm ho ht hu
    have hset : (Finset.univ.filter fun g : W => u*g = g*t) = {h,h*t} := by
      ext g
      simp [hh]
    rw [hset, Finset.card_pair]
    intro he
    apply refl_ne_id cs ht
    exact mul_left_cancel (show h*t = h*1 by rw [← he, mul_one])
  · apply Finset.card_eq_zero.2
    apply Finset.eq_empty_iff_forall_notMem.2
    intro g hg
    exact hu (reflection_of_transporter cs ht (Finset.mem_filter.1 hg).2)

open Classical in
theorem card_fixPts_odd [Finite W] (hm : 3 ≤ m) (ho : ¬Even m) {x : Fin 2 →₀ ℝ} (hx : x ≠ 0)
    {t : W} (ht : cs.IsReflection t) (hfix : F16.CoxeterSystem.geometricRepresentation cs t x = x) (u : W) :
    (fixedOrbit(cs, x, u)).card = if u = 1 then m else if cs.IsReflection u then 1 else 0 := by
  obtain ⟨c,hc⟩ := (isRefl_iff cs _).1 ht
  split_ifs with hu hr
  · subst u
    exact card_fixPts_one cs hm hx hfix hc
  · obtain ⟨h, hh⟩ := reflection_transporter_odd cs hm ho ht hr
    have hrel := (hh h).2 (Or.inl rfl)
    have hset : fixedOrbit(cs, x, u) = {F16.CoxeterSystem.geometricRepresentation cs h x} := by
      ext y
      rw [mem_fixPts, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨g,rfl⟩, hy⟩
        rcases stab2 cs hx hfix (refl_ne_id cs ht) (conj_fix cs hy) with he | he
        · apply False.elim (hu ?_)
          calc u = g*(g⁻¹*u*g)*g⁻¹ := by group
               _ = 1 := by rw [he]; group
        · have hg : u*g = g*t := by rw [← he]; group
          rcases (hh g).1 hg with rfl | rfl
          · rfl
          · rw [F16.Glue.geometricRepresentation_mul_apply, hfix]
      · rintro rfl
        exact ⟨⟨h,rfl⟩, by rw [← F16.Glue.geometricRepresentation_mul_apply, hrel,
          F16.Glue.geometricRepresentation_mul_apply, hfix]⟩
    rw [hset, Finset.card_singleton]
  · obtain ⟨k,h | h⟩ := rot_or_ref cs u
    · rw [fixPts_rot cs hx hfix hc hu (by rw [h, par_rot]), Finset.card_empty]
    · exact False.elim (hr ((isRefl_iff cs u).2 ⟨k,h⟩))

end OddGroup

section LabelGeometry

variable {m : ℕ} {W : Type} [Group W] [Finite W]
variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
local notation "Z" => ZMod (m+2)
local notation "V" => Fin 2 →₀ ℝ

theorem centered_cycle (hm : 3 ≤ m) (ho : ¬Even m) (F : Refl) {i : Fin 2}
    (hi : χ.colour i ≠ (labelReflection F).colour) :
    ∃ L : Z → V, Function.Injective L ∧ (∀ x, L x ∈ aPos cs) ∧
      (∀ a ∈ aPos cs, ∃ x, L x = a) ∧ L 0 = -simpleRoot i ∧
      (∀ x, F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) (L x) = L (-x)) ∧
      (∀ x y, Compat χ (L x) (L y) ↔ y = x+1 ∨ y = x-1) := by
  obtain ⟨w,hw⟩ := exists_colour hm cs χ false
  obtain ⟨b,hb⟩ := exists_colour hm cs χ true
  obtain ⟨L,hI,hA,hE,hR,h0,hp,hn⟩ := cycle_coordinates cs χ hm hw hb
  obtain ⟨hS,hC⟩ := odd_cycle_actions cs χ hm ho hw hb L hI hA hR h0 hp hn
  obtain ⟨c,hc,hτ⟩ : ∃ c : Z, L c = -simpleRoot i ∧ ∀ x,
      F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) (L (c+x)) = L (c + -x) := by
    cases F
    · have hiw := colour_eq_of_ne cs χ hm hi (show χ.colour w ≠ (labelReflection .S).colour by simp [labelReflection, F32.Refl.colour, hw])
      refine ⟨0, hiw ▸ h0, fun x => ?_⟩
      simpa only [zero_add, labelReflection, F32.Refl.colour, ← F44.Bridge.sphi_eq_tau cs χ] using hS x
    · have hib := colour_eq_of_ne cs χ hm hi (show χ.colour b ≠ (labelReflection .SR).colour by simp [labelReflection, F32.Refl.colour, hb])
      refine ⟨-1, hib ▸ hn, fun x => ?_⟩
      rw [show (labelReflection .SR).colour = false by rfl, ← F44.Bridge.srphi_eq_tau cs χ (hA _), hR, hS]
      congr 1
      ring
  refine ⟨fun x => L (c+x), fun _ _ h => add_left_cancel (hI h), fun _ => hA _, ?_,
    by simpa using hc, hτ, ?_⟩
  · intro a ha
    obtain ⟨x,hx⟩ := hE a ha
    exact ⟨x-c, by simpa using hx⟩
  · intro x y
    simpa only [sub_eq_add_neg, add_assoc, add_right_inj] using hC (c+x) (c+y)

theorem face_labels_compat {s : Finset (CPFVtx (Fin 2))} (hs : s ∈ cpf cs χ)
    {v w} (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) : Compat χ v.root w.root := by
  obtain ⟨f,hf,g,hmem⟩ := (F44.Bridge.mem_cpf_iff cs χ s).1 hs
  obtain ⟨a,ha,rfl⟩ := (hmem v).1 hv
  obtain ⟨b,hb,rfl⟩ := (hmem w).1 hw
  exact ((F44.Bridge.mem_gammaC_iff χ f).1 hf).2 _ ha _ hb (fun he => hvw (by rw [he]))

theorem small_cast_ne_zero (hm : 3 ≤ m) {k : ℕ} (hpos : 0 < k) (hk : k ≤ 3) :
    (k : Z) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff k (m+2)).1 h)
  omega

theorem cycle_no_triangle (hm : 3 ≤ m) {x y z : Z} (hyz : y ≠ z)
    (hy : y = x+1 ∨ y = x-1) (hz : z = x+1 ∨ z = x-1) :
    ¬(z = y+1 ∨ z = y-1) := by
  have h1 : (1 : Z) ≠ 0 := small_cast_ne_zero hm (k := 1) (by decide) (by decide)
  have h3 : (3 : Z) ≠ 0 := small_cast_ne_zero hm (k := 3) (by decide) (by decide)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  all_goals first | exact False.elim (hyz rfl) | skip
  all_goals rintro (h | h)
  all_goals first | apply h1; linear_combination h | apply h1; linear_combination -h |
    apply h3; linear_combination h | apply h3; linear_combination -h

theorem cpf_card_le_two_cycle (hm : 3 ≤ m) (L : Z → V)
    (hE : ∀ a ∈ aPos cs, ∃ x, L x = a)
    (hC : ∀ x y, Compat χ (L x) (L y) ↔ y = x+1 ∨ y = x-1)
    {s : Finset (CPFVtx (Fin 2))} (hs : s ∈ cpf cs χ) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨v,hv,w,hw,p,hp,hvw,hvp,hwp⟩ := Finset.two_lt_card.1 h
  have idx {v : CPFVtx (Fin 2)} (hv : v ∈ s) := hE v.root
    ((F44.Vert.mem_verts_cpf cs χ v).1 (F44.Vert.mem_verts_of_mem_face cs χ hs hv)).1
  obtain ⟨x,hx⟩ := idx hv
  obtain ⟨y,hy⟩ := idx hw
  obtain ⟨z,hz⟩ := idx hp
  have hyz : y ≠ z := by
    rintro rfl
    exact hwp (F16.cpf_root_injOn cs χ s hs w hw p hp (hy.symm.trans hz))
  apply cycle_no_triangle hm hyz ((hC x y).1 ?_) ((hC x z).1 ?_) ((hC y z).1 ?_)
  · rw [hx,hy]; exact face_labels_compat cs χ hs hv hw hvw
  · rw [hx,hz]; exact face_labels_compat cs χ hs hv hp hvp
  · rw [hy,hz]; exact face_labels_compat cs χ hs hw hp hwp

end LabelGeometry

section OrbitBound

theorem face_card_of_rank_two {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (hY : F1.IsComplex Y) (hcard : ∀ s ∈ Y, s.card ≤ 2)
    (hfix : ∀ v w : V, v ≠ w → T v = v → T w = w → ({v,w} : Finset V) ∉ Y)
    {s} (hs : s ∈ orbitC Y T) : s.card ≤ 1 := by
  apply face_card_le_one_of_no_edge (F16.orbitC_isComplex Y T hY) _ hs
  intro e he hc
  obtain ⟨A,B,hAB,rfl⟩ := Finset.card_eq_two.mp hc
  rw [orbitC, Finset.mem_filter, Finset.mem_powerset] at he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (he.1 (Finset.mem_insert_self A {B}))
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp (he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
  have heq : ({AtomOf.emb V a,AtomOf.emb V b} : Finset (AtomOf V)).biUnion AtomOf.val = a ∪ b := by
    ext x
    simp [AtomOf.emb]
    rfl
  have hu : a ∪ b ∈ Y := heq ▸ he.2
  have sing {p q : Finset V} (hp : p ∈ atoms Y T) (hq : q ∈ atoms Y T) (hpq : p ≠ q)
      (hu : p ∪ q ∈ Y) : p.card = 1 := by
    have h := atoms_spec Y T p hp
    have hc := hcard _ hu
    have hn := Finset.card_pos.mpr h.2.1
    by_contra hne
    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := q) (s₁ := p)) (by omega)
    have hqsub : q ⊆ p := heq ▸ Finset.subset_union_right
    have hqs := atoms_spec Y T q hq
    exact hpq ((Finset.mem_filter.1 hp).2.2.2 _ hqs.1 hqsub hqs.2.1 hqs.2.2).symm
  have hne : a ≠ b := fun h => hAB (congrArg _ h)
  have hca := sing ha hb hne hu
  have hcb := sing hb ha hne.symm (by rwa [Finset.union_comm])
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hca
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp hcb
  apply hfix v w (fun h => hne (congrArg _ h)) (fixed_of_singleton_atom Y T v ha)
    (fixed_of_singleton_atom Y T w hb)
  simpa using hu

end OrbitBound

section AtomCounting

variable {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)

theorem singleton_atom_iff (v : V) :
    {v} ∈ atoms Y T ↔ v ∈ verts Y ∧ T v = v := by
  constructor
  · intro ha
    have hs := (atoms_spec Y T _ ha).1
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, hs, Finset.mem_singleton_self v⟩, hs⟩,
      fixed_of_singleton_atom Y T v ha⟩
  · rintro ⟨hv, ht⟩
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, Finset.singleton_nonempty _, by simp [ht], ?_⟩
    intro t _ hsub hne _
    exact (Finset.Nonempty.subset_singleton_iff hne).1 hsub

open Classical in
theorem card_singleton_atoms :
    ((atoms Y T).filter (fun a => a.card = 1)).card = ((verts Y).filter fun v => T v = v).card := by
  symm
  apply Finset.card_bij (fun v _ => ({v} : Finset V))
  · intro v hv
    have hv' := (Finset.mem_filter.1 hv)
    exact Finset.mem_filter.2 ⟨(singleton_atom_iff Y T v).2 hv', Finset.card_singleton v⟩
  · intro v _ w _ h
    exact Finset.singleton_injective h
  · intro a ha
    obtain ⟨ha, hc⟩ := Finset.mem_filter.1 ha
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v,Finset.mem_filter.2 ((singleton_atom_iff Y T v).1 ha),rfl⟩

theorem pair_atom_iff (hY : F1.IsComplex Y) {v w : V} (hvw : v ≠ w)
    (hface : ({v,w} : Finset V) ∈ Y) :
    ({v,w} : Finset V) ∈ atoms Y T ↔ T v = w ∧ T w = v := by
  have hv : v ∈ ({v,w} : Finset V) := Finset.mem_insert_self _ _
  have hw : w ∈ ({v,w} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  constructor
  · intro ha
    obtain ⟨_,_,hinv,hmin⟩ := Finset.mem_filter.1 ha
    have key (p : V) (hp : p ∈ ({v,w} : Finset V)) : T p ≠ p := by
      intro h
      have hsub := Finset.singleton_subset_iff.2 hp
      have he := hmin {p} (hY.2 _ hface _ hsub) hsub (Finset.singleton_nonempty _) (by simp [h])
      have hc := congrArg Finset.card he
      rw [Finset.card_pair hvw, Finset.card_singleton] at hc
      omega
    have mem (p : V) (hp : p ∈ ({v,w} : Finset V)) : T p = v ∨ T p = w := by
      have hm : T p ∈ ({v,w} : Finset V) := hinv ▸ Finset.mem_image_of_mem T hp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    exact ⟨(mem v hv).resolve_left (key v hv), (mem w hw).resolve_right (key w hw)⟩
  · rintro ⟨htv,htw⟩
    refine Finset.mem_filter.2 ⟨hface, ⟨v,hv⟩, by simp [htv,htw,Finset.pair_comm], ?_⟩
    intro a _ hsub hne hinv
    apply Finset.Subset.antisymm hsub
    obtain ⟨p,hp⟩ := hne
    have hTp : T p ∈ a := hinv ▸ Finset.mem_image_of_mem T hp
    rcases (Finset.mem_insert.1 (hsub hp)) with rfl | h
    · rw [htv] at hTp
      exact Finset.insert_subset hp (Finset.singleton_subset_iff.2 hTp)
    · obtain rfl := Finset.mem_singleton.1 h
      rw [htw] at hTp
      exact Finset.insert_subset hTp (Finset.singleton_subset_iff.2 hp)

end AtomCounting

section LiftGeometry

variable {m : ℕ} {W : Type} [Group W] [Finite W]
variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
local notation "V" => Fin 2 →₀ ℝ
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem fixed_and_edge_reflections (hm : 3 ≤ m) (F : Refl) {i : Fin 2} (hi : χ.colour i ≠ (labelReflection F).colour) :
    ∃ t₀ t : W, cs.IsReflection t₀ ∧ σ t₀ (xv χ (-simpleRoot i)) = xv χ (-simpleRoot i) ∧
      cs.IsReflection t ∧ ∀ a : V, (¬∃ j, χ.colour j ≠ (labelReflection F).colour ∧ a = -simpleRoot j) →
        xv χ (F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) a) = -σ t (xv χ a) := by
  obtain ⟨b,hb⟩ := exists_colour hm cs χ true
  obtain ⟨w,hw⟩ := exists_colour hm cs χ false
  have hbw : b ≠ w := by rintro rfl; simp [hb] at hw
  have h₁ : cs.IsReflection (cs.simple w) := ⟨1,w,by simp⟩
  have h₂ : cs.IsReflection (cs.simple w * cs.simple b * cs.simple w) :=
    ⟨cs.simple w,b,by simp⟩
  have hτ (a : V) (h : ¬∃ j, χ.colour j ≠ (labelReflection F).colour ∧ a = -simpleRoot j) :
      F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) a = σ (χ.prod ((labelReflection F).colour)) a := by
    unfold F32.tauC
    rw [ite_eq_right (show ¬∃ j, (F44.Bridge.to32 χ).colour j ≠ (labelReflection F).colour ∧ a = -F32.simpleRoot j from h)]
    rfl
  cases F
  · have hiw := colour_eq_of_ne cs χ hm hi (show χ.colour w ≠ (labelReflection .S).colour by simp [labelReflection, F32.Refl.colour,hw])
    subst i
    refine ⟨_,_,h₂,?_,h₁,?_⟩
    · have h := F44.Orth.conj_fix_black cs χ (-simpleRoot w) hb (by simp [sr_apply, hbw.symm])
      rwa [prod_eq hm cs χ hw] at h
    · intro a ha
      rw [hτ _ ha, show (labelReflection .S).colour = true by rfl, (F44.Bridge.x_comm cs χ a).1, prod_eq hm cs χ hw]
  · have hib := colour_eq_of_ne cs χ hm hi (show χ.colour b ≠ (labelReflection .SR).colour by simp [labelReflection, F32.Refl.colour,hb])
    subst i
    refine ⟨_,_,h₁,F44.Orth.simple_fix_white cs χ _ hw (by simp [sr_apply,hbw]),h₂,?_⟩
    intro a ha
    rw [hτ _ ha, show (labelReflection .SR).colour = false by rfl, (F44.Bridge.x_comm cs χ a).2,
      prod_eq hm cs χ hw, prod_eq hm cs χ hb]

theorem compatible_not_opposite (hm : 3 ≤ m) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hc : Compat χ a b) : b ≠ -a := by
  intro he
  have hn (i : Fin 2) : ¬Compat χ (-simpleRoot i) (simpleRoot i) := by
    have hp : simpleRoot i ∈ positiveRoots cs := ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => by
      rw [sr_apply]; split <;> norm_num⟩
    intro h
    simpa [sr_apply] using (F44.Bridge.compat_neg_simpleRoot cs (irred hm) χ i hp).1 h
  rcases (F44.Bridge.mem_aPos cs a).1 ha with hpa | ⟨i,rfl⟩
  · rcases (F44.Bridge.mem_aPos cs b).1 hb with hpb | ⟨i,rfl⟩
    · apply F16.Glue.root_ne_zero cs hpa.1
      ext j
      have h1 := hpa.2 j
      have h2 := hpb.2 j
      rw [he, Finsupp.neg_apply] at h2
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · have hsym := (F44.Bridge.compat_symm cs (irred hm) χ ha hb hne).1 hc
      rw [← neg_injective he] at hsym
      exact hn i hsym
  · rw [he,neg_neg] at hc
    exact hn i hc

theorem edge_points_independent (hm : 3 ≤ m) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hc : Compat χ a b) : rowDet(xv χ a, xv χ b) ≠ 0 := by
  have hra := F44.Vert.mem_roots_of_mem_aPos cs ha
  have hrb := F44.Vert.mem_roots_of_mem_aPos cs hb
  intro h
  obtain ⟨r,hr⟩ := dep_of_det0 (xv_ne_zero cs χ (F16.Glue.root_ne_zero cs hra)) h
  have he : b = r • a := by
    calc b = xv χ b - σ (χ.prod true * χ.prod false) (xv χ b) := (F44.Bridge.xv_sub cs χ b).symm
         _ = r • a := by rw [hr, map_smul, ← smul_sub, F44.Bridge.xv_sub]
  have hnorm := form_root_self cs hrb
  rw [he] at hnorm
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, form_root_self cs hra, mul_one] at hnorm
  rcases (show r = 1 ∨ r = -1 by apply eq_or_eq_neg_of_sq_eq_sq; nlinarith) with h1 | h1
  · exact hne (by simpa [h1] using he.symm)
  · exact compatible_not_opposite cs χ hm ha hb hne hc (by simpa [h1] using he)

private noncomputable abbrev liftV (g : W) (a : V) : CPFVtx (Fin 2) := ⟨a, σ g (xv χ a)⟩

private noncomputable def liftPair (a b : V) (g : W) : Finset (CPFVtx (Fin 2)) :=
  {liftV cs χ g a, liftV cs χ g b}

theorem liftPair_face (hm : 3 ≤ m) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hc : Compat χ a b) (g : W) : liftPair cs χ a b g ∈ cpf cs χ := by
  classical
  apply (F44.Bridge.mem_cpf_iff cs χ _).2
  refine ⟨{a,b},(F44.Bridge.mem_gammaC_iff χ _).2 ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb), ?_⟩,
    g, fun v => ?_⟩
  · have hc' := (F44.Bridge.compat_symm cs (irred hm) χ ha hb hne).1 hc
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro p (rfl | rfl) q (rfl | rfl) h <;> first | exact False.elim (h rfl) | assumption
  · simp only [liftPair, liftV, Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_,Or.inl rfl,rfl⟩
      · exact ⟨_,Or.inr rfl,rfl⟩
    · rintro ⟨p,(rfl | rfl),rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

omit [Finite W] in
theorem liftPair_injective {a b : V} (hne : a ≠ b) (hd : rowDet(xv χ a, xv χ b) ≠ 0) :
    Function.Injective (liftPair cs χ a b) := by
  intro g h he
  have hm (p) (hp : p ∈ liftPair cs χ a b g) : p = liftV cs χ h a ∨ p = liftV cs χ h b := by
    rw [he] at hp
    simpa only [liftPair, Finset.mem_insert, Finset.mem_singleton] using hp
  have h1 := hm _ (Finset.mem_insert_self (liftV cs χ g a) {liftV cs χ g b})
  have h2 := hm _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self (liftV cs χ g b)))
  apply F16.Glue.geometricRepresentation_injective cs
  apply lin_eq_of_det hd
  · exact congrArg CPFVtx.pt (h1.resolve_right (fun he => hne (congrArg CPFVtx.root he)))
  · exact congrArg CPFVtx.pt (h2.resolve_left (fun he => hne (congrArg CPFVtx.root he).symm))

end LiftGeometry

section OddAtoms

variable {m : ℕ} {W : Type} [Group W] [Finite W]
variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
local notation "Z" => ZMod (m+2)
local notation "V" => Fin 2 →₀ ℝ
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem half_of_double {n : ℕ} {d x y : ZMod n} (hd : 2*d = 1) (h : 2*x = y) : x = d*y := by
  calc x = (2*d)*x := by rw [hd,one_mul]
       _ = d*(2*x) := by ring
       _ = _ := by rw [h]

open Classical in
theorem odd_fixed_vertex_count (hm : 3 ≤ m) (F : Refl) (u : W) {i : Fin 2}
    (hi : χ.colour i ≠ (labelReflection F).colour) {d : Z} (hd : 2*d = 1)
    (L : Z → V) (hI : Function.Injective L) (hE : ∀ a ∈ aPos cs, ∃ x, L x = a)
    (h0 : L 0 = -simpleRoot i) (hτ : ∀ x, F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) (L x) = L (-x)) :
    ((verts (cpf cs χ)).filter (fun v => Tmap χ F u v = v)).card =
      (fixedOrbit(cs, (xv χ (-simpleRoot i)), u)).card := by
  rw [← count_A_eq cs χ hm F u hi]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro v hv
  constructor
  · intro hT
    obtain ⟨x,hx⟩ := hE v.root ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
    obtain ⟨hr,hplus,-⟩ := tmap_components hm cs χ F u v hv
    have hx' : -x = x := hI (by rw [← hτ, hx, ← hr, hT])
    have he := half_of_double hd (x := x) (y := 0) (by linear_combination -hx')
    rw [mul_zero] at he
    have hroot : v.root = -simpleRoot i := by rw [← hx,he,h0]
    refine ⟨i,hi,hroot,?_⟩
    exact (hplus ⟨i,hi,hroot⟩).symm.trans (congrArg CPFVtx.pt hT)
  · intro h
    exact (tmap_fixed_iff hm cs χ F u v hv).2 (Or.inl h)

theorem tmap_lift_eq (hm : 3 ≤ m) (F : Refl) (u t g : W) {a b : V}
    (ha : a ∈ aPos cs) (hoff : ¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ a = -simpleRoot i)
    (htau : F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) a = b)
    (hx : xv χ b = -σ t (xv χ a)) :
    Tmap χ F u (liftV cs χ g a) = liftV cs χ g b ↔
      σ (u*g) (xv χ a) = σ (g*t) (xv χ a) := by
  obtain ⟨hr,-,hp⟩ := tmap_components hm cs χ F u (liftV cs χ g a) (F44.Vert.mk_mem_verts cs χ ha g)
  have hr' := hr.trans htau
  have hp' := hp hoff
  have hext (p q : CPFVtx (Fin 2)) : p=q ↔ p.root=q.root ∧ p.pt=q.pt := by
    obtain ⟨_,_⟩ := p
    obtain ⟨_,_⟩ := q
    simp
  rw [hext]
  change _ = b ∧ _ = σ g (xv χ b) ↔ _
  rw [hr', hp', hx, map_neg, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_mul_apply]
  simp

theorem lifted_edge_atom_iff (hm : 3 ≤ m) (F : Refl) (u t : W) {a b : V}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b) (hc : Compat χ a b)
    (hτa : F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) a = b)
    (hτb : F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) b = a)
    (hna : ¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ a = -simpleRoot i)
    (hnb : ¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ b = -simpleRoot i)
    (ht : ∀ p : V, (¬∃ i, χ.colour i ≠ (labelReflection F).colour ∧ p = -simpleRoot i) →
      xv χ (F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) p) = -σ t (xv χ p)) (g : W) :
    liftPair cs χ a b g ∈ atoms (cpf cs χ) (Tmap χ F u) ↔ u*g = g*t := by
  have hface := liftPair_face cs χ hm ha hb hne hc g
  have hab : liftV cs χ g a ≠ liftV cs χ g b := fun he => hne (congrArg CPFVtx.root he)
  rw [liftPair, pair_atom_iff _ _ (F16.cpf_isComplex cs χ) hab hface,
    tmap_lift_eq cs χ hm F u t g ha hna hτa (hτa ▸ ht a hna),
    tmap_lift_eq cs χ hm F u t g hb hnb hτb (hτb ▸ ht b hnb)]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact F16.Glue.geometricRepresentation_injective cs (lin_eq_of_det (edge_points_independent cs χ hm ha hb hne hc) h₁ h₂)
  · rintro he
    rw [he]
    exact ⟨rfl,rfl⟩

theorem stable_edge_labels (hm : 3 ≤ m) (F : Refl) (u : W) {d : Z} (hd : 2*d = 1)
    (L : Z → V) (hE : ∀ a ∈ aPos cs, ∃ x, L x = a)
    (hτ : ∀ x, F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) (L x) = L (-x))
    (hC : ∀ x y, Compat χ (L x) (L y) ↔ y = x+1 ∨ y = x-1)
    {v w : CPFVtx (Fin 2)} (hvw : v ≠ w) (hf : ({v,w} : Finset _) ∈ cpf cs χ)
    (hv : Tmap χ F u v = w) :
    (v.root = L d ∧ w.root = L (-d)) ∨ (v.root = L (-d) ∧ w.root = L d) := by
  have hv' := F44.Vert.mem_verts_of_mem_face cs χ hf (Finset.mem_insert_self _ _)
  obtain ⟨x,hx⟩ := hE v.root ((F44.Vert.mem_verts_cpf cs χ v).1 hv').1
  have hy : L (-x) = w.root := by
    rw [← hτ, hx, ← (tmap_components hm cs χ F u v hv').1, hv]
  have hc := face_labels_compat cs χ hf (Finset.mem_insert_self v {w})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) hvw
  rw [←hx,←hy,hC] at hc
  rcases hc with h | h
  · have hx' := half_of_double hd (x := x) (y := -1) (by linear_combination -h)
    simp only [mul_neg, mul_one] at hx'
    subst x
    exact Or.inr ⟨hx.symm,by simpa using hy.symm⟩
  · have hx' := half_of_double hd (x := x) (y := 1) (by linear_combination -h)
    rw [mul_one] at hx'
    subst x
    exact Or.inl ⟨hx.symm,hy.symm⟩

theorem nonsingleton_atom_lift (hm : 3 ≤ m) (F : Refl) (u : W) {d : Z} (hd : 2*d = 1)
    (L : Z → V) (hE : ∀ a ∈ aPos cs, ∃ x, L x = a)
    (hτ : ∀ x, F32.tauC (F44.Bridge.to32 χ) ((labelReflection F).colour) (L x) = L (-x))
    (hC : ∀ x y, Compat χ (L x) (L y) ↔ y = x+1 ∨ y = x-1)
    {s : Finset (CPFVtx (Fin 2))} (ha : s ∈ atoms (cpf cs χ) (Tmap χ F u))
    (hn : s.card ≠ 1) : ∃ g, liftPair cs χ (L d) (L (-d)) g = s := by
  have hd' := atoms_spec _ _ s ha
  have hle := cpf_card_le_two_cycle cs χ hm L hE hC hd'.1
  have hpos := Finset.card_pos.2 hd'.2.1
  obtain ⟨v,w,hvw,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  have hswap := ((pair_atom_iff _ _ (F16.cpf_isComplex cs χ) hvw hd'.1).1 ha).1
  have hlabels := stable_edge_labels cs χ hm F u hd L hE hτ hC hvw hd'.1 hswap
  obtain ⟨f,_,g,hmem⟩ := (F44.Bridge.mem_cpf_iff cs χ _).1 hd'.1
  have he {p : CPFVtx (Fin 2)} (hp : p ∈ ({v,w} : Finset _)) : liftV cs χ g p.root = p := by
    obtain ⟨a,_,rfl⟩ := (hmem _).1 hp
    rfl
  have hv := he (Finset.mem_insert_self v {w})
  have hw := he (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  refine ⟨g,?_⟩
  rcases hlabels with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [liftPair, ←h₁, ←h₂, hv, hw]
  · rw [liftPair, ←h₂, ←h₁, hv, hw, Finset.pair_comm]

open Classical in
theorem card_swapped_atoms [Fintype W] (F : Refl) (u t : W) {a b : V} (hne : a ≠ b)
    (hd : rowDet(xv χ a, xv χ b) ≠ 0)
    (hlift : ∀ s ∈ atoms (cpf cs χ) (Tmap χ F u), s.card ≠ 1 → ∃ g, liftPair cs χ a b g = s)
    (he : ∀ g, liftPair cs χ a b g ∈ atoms (cpf cs χ) (Tmap χ F u) ↔ u*g = g*t) :
    ((atoms (cpf cs χ) (Tmap χ F u)).filter (fun s => ¬s.card = 1)).card =
      (Finset.univ.filter fun g : W => u*g = g*t).card := by
  classical
  symm
  apply Finset.card_bij (fun g _ => liftPair cs χ a b g)
  · intro g hg
    have hn : liftV cs χ g a ≠ liftV cs χ g b := fun h => hne (congrArg CPFVtx.root h)
    exact Finset.mem_filter.2 ⟨(he g).2 (Finset.mem_filter.1 hg).2, by simp [liftPair, Finset.card_pair hn]⟩
  · intro g _ h _ hgh
    exact liftPair_injective cs χ hne hd hgh
  · intro s hs
    obtain ⟨ha,hc⟩ := Finset.mem_filter.1 hs
    obtain ⟨g,rfl⟩ := hlift s ha hc
    exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, (he g).1 ha⟩, rfl⟩

end OddAtoms

section Conclusion

variable {m : ℕ} {W : Type} [Group W] [Finite W]
variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
local notation "Z" => ZMod (m+2)
local notation "V" => Fin 2 →₀ ℝ

open Classical in
theorem odd_dihedral (hm : 3 ≤ m) (ho : ¬Even m) (F : Refl) (u : W) :
    (∀ s ∈ Kfw cs χ F u, s.card ≤ 1) ∧
    (verts (Kfw cs χ F u)).card = (if u = 1 then m else if cs.IsReflection u then 3 else 0) := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨i,hi'⟩ := exists_colour hm cs χ (!(labelReflection F).colour)
  have hi : χ.colour i ≠ (labelReflection F).colour := by rw [hi']; cases (labelReflection F).colour <;> decide
  obtain ⟨L,hI,hA,hE,h0,hτ,hC⟩ := centered_cycle cs χ hm ho F hi
  obtain ⟨d,hd⟩ := double_unit ho
  have h1 : (1 : Z) ≠ 0 := small_cast_ne_zero hm (k := 1) (by decide) (by decide)
  have hd0 : d ≠ 0 := fun h => h1 (by simpa [h] using hd.symm)
  have hne : L d ≠ L (-d) := by
    intro h
    have he := hI h
    apply h1
    linear_combination he - hd
  have hc : Compat χ (L d) (L (-d)) := (hC _ _).2 (Or.inr (by linear_combination -hd))
  have hoff (x : Z) (hx : x ≠ 0) : ¬∃ j, χ.colour j ≠ (labelReflection F).colour ∧ L x = -simpleRoot j := by
    rintro ⟨j,hj,he⟩
    have heq := colour_eq_of_ne cs χ hm hj hi
    rw [heq, ← h0] at he
    exact hx (hI he)
  obtain ⟨t₀,t,ht₀,hfix,ht,htwist⟩ := fixed_and_edge_reflections cs χ hm F hi
  constructor
  · intro s hs
    exact face_card_of_rank_two _ _ (F16.cpf_isComplex cs χ)
      (fun _ => cpf_card_le_two_cycle cs χ hm L hE hC) (goal3 hm cs χ F u) hs
  · have hadd := Finset.card_filter_add_card_filter_not (s := atoms (cpf cs χ) (Tmap χ F u))
      (fun a => a.card = 1)
    have hsing := odd_fixed_vertex_count cs χ hm F u hi hd L hI hE h0 hτ
    have hx := xv_ne_zero cs χ (neg_ne_zero.2 (F16.Glue.simpleRoot_ne_zero i))
    have hcount₁ := card_fixPts_odd cs hm ho hx ht₀ hfix u
    have hcount₂ := card_swapped_atoms cs χ F u t hne (edge_points_independent cs χ hm (hA _) (hA _) hne hc)
      (fun _ ha hn => nonsingleton_atom_lift cs χ hm F u hd L hE hτ hC ha hn)
      (lifted_edge_atom_iff cs χ hm F u t (hA _) (hA _) hne hc (hτ d) (by simpa using hτ (-d))
        (hoff d hd0) (hoff (-d) (neg_ne_zero.2 hd0)) htwist)
    rw [card_verts_Kfw, ← hadd, card_singleton_atoms, hsing, hcount₁, hcount₂,
      card_reflection_transporter cs hm ho u t ht]
    by_cases hu : u = 1
    · have hn : ¬cs.IsReflection u := fun hr => refl_ne_id cs hr hu
      simp [hu, show ¬cs.IsReflection (1 : W) by rwa [hu] at hn]
    · by_cases hr : cs.IsReflection u <;> simp [hu,hr]

end Conclusion

end HXP5P91Aux

theorem P5P91.unitProof_P5P91 : P5P91.UNIT_P5P91 := by
  classical
  intro m hm W instGroup instFinite cs χ F u
  by_cases he : Even m
  · obtain ⟨hface,hcount⟩ := HXP5P91Aux.c264 m he hm cs χ F u
    exact ⟨fun s hs => HXP5P91Aux.face_card_le_one_of_no_edge (F16.Kfw_isComplex cs χ F u) hface hs,
      by simpa only [he, true_and, ite_true] using hcount⟩
  · simpa only [he, false_and, ite_false] using HXP5P91Aux.odd_dihedral cs χ hm he F u
