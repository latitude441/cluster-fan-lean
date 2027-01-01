/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanreal
public import Library.Steps.Fanlink
public import Library.Steps.Fancount
public import Library.Steps.Fantrans
public import Library.Tools198.Main
public import Library.Tools090.Main
public import Library.Base028.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FTACY

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Defs0
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- the point `exp(i t θ) x` of `V ⊕ iV` -/
noncomputable def pt (θ : ℝ) (t : ℤ) (x : V) : V × V := (Real.cos (t * θ) • x, Real.sin (t * θ) • x)

end Defs0

section Defs1
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

/-- the root of the place `x`: `d_x = l_x - γ l_x` -/
noncomputable def rt (γ : W) (w : ℤ × B → V) (x : ℤ × B) : V := w x - ϱ γ (w x)

/-- a cluster, given by the lifts of its labels in the window `[s, s + n + 1]`: as many places as nodes, and `(d_x, l_y) = 0` for `x ≠ y`, `t_x ≤ t_y` -/
structure IsCl (γ : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) (C : Finset (ℤ × B)) : Prop where
  card : C.card = Fintype.card B
  pl : ∀ x ∈ C, P x ∧ s ≤ x.1 ∧ x.1 ≤ s + n + 1
  orth : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → F16.CoxeterMatrix.geometricForm M (rt cs γ w x) (w y) = 0

/-- the link rule: the point `p` over the place `x` (first copy) and the point `q` over the place `y` (second copy) are linked if for a lift `y + m` of `y`, at a time
`-1 ≤ t_y + m (n + 2) - t_x ≤ n + 1`, one element `g` of the group moves the weights of the two lifts to the points over the two lifts -/
def Link (γ : W) (w : ℤ × B → V) (n : ℕ) (x : ℤ × B) (p : V) (y : ℤ × B) (q : V) : Prop :=
  ∃ m : ℤ, -1 ≤ y.1 + m * ((n : ℤ) + 2) - x.1 ∧ y.1 + m * ((n : ℤ) + 2) - x.1 ≤ n + 1 ∧
    ∃ g : W, ϱ g (w x) = p ∧ ϱ g (((-1 : ℝ) ^ m) • ϱ (γ ^ m) (w y)) = ((-1 : ℝ) ^ m) • q

/-- the cone over the rays `ζ^(t_x) u l_x`, `x ∈ C`, and `ζ^(t_y + 1) u' l_y`, `y ∈ D`, with `ζ = exp(iπ/(n+2))` -/
def coneCD (w : ℤ × B → V) (n : ℕ) (C : Finset (ℤ × B)) (u : W) (D : Finset (ℤ × B)) (u' : W) : Set (V × V) :=
  {z | ∃ a b : ℤ × B → ℝ, (∀ x ∈ C, 0 ≤ a x) ∧ (∀ y ∈ D, 0 ≤ b y) ∧
    z = ∑ x ∈ C, a x • pt (Real.pi / ((n : ℝ) + 2)) x.1 (ϱ u (w x)) + ∑ y ∈ D, b y • pt (Real.pi / ((n : ℝ) + 2)) (y.1 + 1) (ϱ u' (w y))}

/-- the maximal cones of the doubled fan of the weights `w`: one for each pair of clusters with sheets `u`, `u'` such that all pairs of places are linked -/
def FanW (γ : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) (s : ℤ) : Set (Set (V × V)) :=
  {K | ∃ (C D : Finset (ℤ × B)) (u u' : W), IsCl cs γ w P n s C ∧ IsCl cs γ w P n s D ∧
    (∀ x ∈ C, ∀ y ∈ D, Link cs γ w n x (ϱ u (w x)) y (ϱ u' (w y))) ∧ K = coneCD cs w n C u D u'}

end Defs1

section Defs2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

/-- `ξ` is a height function of the order `l` of the nodes: `ξ` grows by one along each edge, from the earlier node to the later node -/
def HeightOf (M : CoxeterMatrix B) (l : List B) (ξ : B → ℤ) : Prop := l.Pairwise fun i j => (coxeterGraph M).Adj i j → ξ j = ξ i + 1

/-- the places of the height function `ξ`: the pairs `(t, i)` with `t - ξ(i)` even -/
def PO (ξ : B → ℤ) (x : ℤ × B) : Prop := (2 : ℤ) ∣ x.1 - ξ x.2

/-- the weight of a place: `½ c^((t - ξ(i))/2) ω_i` -/
noncomputable def wO (c : W) (ξ : B → ℤ) (ω : B → B →₀ ℝ) (x : ℤ × B) : B →₀ ℝ := (1 / 2 : ℝ) • ϱ (c ^ ((x.1 - ξ x.2) / 2)) (ω x.2)

end Defs2

section Defs3
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable (χ : Bicolouring cs)
local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

/-- the fundamental weight of the node `i` in the frame of the time `t` -/
noncomputable def Z (ω : B → B →₀ ℝ) (t : ℤ) (i : B) : B →₀ ℝ := ϱ (gT χ t) (ω i)

/-- the bipartite places: `(t, i)` with `i` black for odd `t` and white for even `t` -/
def PB (χ : Bicolouring cs) (x : ℤ × B) : Prop := χ.colour x.2 = decide (x.1 % 2 = 1)

/-- the weight of a bipartite place, half of the fundamental weight in the frame of its time -/
noncomputable def wB (χ : Bicolouring cs) (ω : B → V) (x : ℤ × B) : V := (1 / 2 : ℝ) • Z cs χ ω x.1 x.2

end Defs3

/-- Let `l` be any order of the nodes and let `c` be the product of the simple reflections in this order (any Coxeter element). There is a height function `ξ` of `l`. For every height function
`ξ` of `l`: (1) for every cut `s` the maximal cones that are built from the places `(t, i)`, `t ≡ ξ(i) mod 2`, with the weights `½ c^((t-ξ(i))/2) ω_i` are the maximal cones of the doubled
cluster fan; (2) there are `g` in `W` and `δ` in `{0, 1}` with `c = g γ g⁻¹`, and the weight of each place `(t, i)` of `ξ` is `g` times the weight of the bipartite place `(t+δ, i)`. -/
def UNIT_FTACY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)), IsDecoration cs χ k →
      ∀ l : List B, (∀ i, i ∈ l) → l.Nodup →
        (∃ ξ, HeightOf M l ξ) ∧
        ∀ ξ : B → ℤ, HeightOf M l ξ →
          (∀ s : ℤ, FanW cs (l.map cs.simple).prod (wO cs (l.map cs.simple).prod ξ ω) (PO ξ) χ.order s =
            {K | ∃ c ∈ facets (Xi cs χ ω k), K = HXT28.coneOf (xiRay χ k) c}) ∧
          ∃ (g : W) (δ : ℤ), (δ = 0 ∨ δ = 1) ∧ (l.map cs.simple).prod = g * (χ.prod true * χ.prod false) * g⁻¹ ∧
            ∀ x, PO ξ x → PB cs χ (x.1 + δ, x.2) ∧
              wO cs (l.map cs.simple).prod ξ ω x = F16.CoxeterSystem.geometricRepresentation cs g (wB cs χ ω (x.1 + δ, x.2))

end FTACY

namespace FTACY

open F1 F16 F74

section Rot
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- multiplication by `exp(i a)` on `V ⊕ iV` -/
noncomputable def rot (a : ℝ) : V × V →ₗ[ℝ] V × V where
  toFun z := (Real.cos a • z.1 - Real.sin a • z.2, Real.sin a • z.1 + Real.cos a • z.2)
  map_add' z w := by ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' r z := by ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

theorem pt_shift (θ : ℝ) (t s : ℤ) (v : V) : pt θ (t + s) v = rot (t * θ) (pt θ s v) := by
  unfold pt rot; push_cast
  simp only [LinearMap.coe_mk, AddHom.coe_mk, add_mul, Real.cos_add, Real.sin_add]
  ext1 <;> module

theorem pt_neg (θ : ℝ) (t : ℤ) (v : V) : pt θ t (-v) = -pt θ t v := by unfold pt; ext1 <;> simp

theorem pt_half {n : ℕ} (t : ℤ) (v : V) : pt (Real.pi / ((n : ℝ) + 2)) (t + (n + 2)) v = -pt (Real.pi / ((n : ℝ) + 2)) t v := by
  have h : ((t + ((n : ℤ) + 2) : ℤ) : ℝ) * (Real.pi / ((n : ℝ) + 2)) = t * (Real.pi / ((n : ℝ) + 2)) + Real.pi := by push_cast; field_simp
  unfold pt; rw [h, Real.cos_add_pi, Real.sin_add_pi]; ext1 <;> simp

end Rot

section Zm
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem zmul_lin (χ : Bicolouring cs) : ∃ Z : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)), Function.Injective Z ∧ ∀ z, Z z = FANZETA.zmul χ z :=
  ⟨ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)), FANZETA.rotL_inj _, fun _ => rfl⟩

end Zm

end FTACY

namespace FTACY

open F1 F16 F74
open HXT190 (gT)

set_option linter.unusedSectionVars false

section Gauge
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the sum over the neighbours of the node `i` with the weights `-2 (α_j, α_i)` -/
noncomputable def nb (M : CoxeterMatrix B) (i : B) (f : B → B →₀ ℝ) : B →₀ ℝ :=
  ∑ j, (if j = i then 0 else -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i))) • f j

theorem nb_congr {i : B} {f g : B → B →₀ ℝ} (h : ∀ j, (coxeterGraph M).Adj i j → f j = g j) : nb M i f = nb M i g := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · rw [ite_eq_left hj, zero_smul, zero_smul]
  by_cases hA : (coxeterGraph M).Adj i j
  · rw [h j hA]
  · have h2 : M j i = 2 := by
      by_contra hn
      exact hA (show i ≠ j ∧ (M i j ≠ 2 ∨ M j i ≠ 2) from ⟨Ne.symm hj, Or.inr hn⟩)
    rw [ite_eq_right hj, F16.Glue.geometricForm_simpleRoot_simpleRoot, h2]; simp

theorem nb_map (g : W) (i : B) (f : B → B →₀ ℝ) : ϱ g (nb M i f) = nb M i fun j => ϱ g (f j) := by
  unfold nb; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω in
theorem simple_self (i : B) : ϱ (cs.simple i) (ω i) = -ω i + nb M i ω := by
  have h1 : ϱ (cs.simple i) (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
    have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
    rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, hω', ite_eq_left rfl, mul_one]
  have h2 := FANREAL.expand cs hω (simpleRoot i)
  have h4 : (2 : ℝ) • (simpleRoot i : B →₀ ℝ) = (2 : ℝ) • ω i + ∑ j ∈ Finset.univ.erase i, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i)) • ω j := by
    conv_lhs => rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), F16.Glue.geometricForm_simpleRoot_self, one_smul, smul_add, Finset.smul_sum]
    simp only [smul_smul]
  have h3 : nb M i ω = (2 : ℝ) • ω i - (2 : ℝ) • simpleRoot i := by
    unfold nb
    rw [h4, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_smul, zero_add, sub_add_cancel_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), neg_smul]
  rw [h1, h3]; module

include hω in
theorem simple_other {i j : B} (h : j ≠ i) : ϱ (cs.simple i) (ω j) = ω j := by
  have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, hω', ite_eq_right (Ne.symm h), mul_zero, zero_smul, sub_zero]

include hω in
theorem list_fix {j : B} : ∀ l : List B, j ∉ l → ϱ (l.map cs.simple).prod (ω j) = ω j
  | [], _ => by simp
  | i :: l, h => by
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply, list_fix l fun hj => h (List.mem_cons_of_mem _ hj),
      simple_other cs hω fun e => h (by rw [e]; exact List.mem_cons_self)]

variable (χ : Bicolouring cs)

include hω in
/-- the mesh relation of the bipartite places -/
theorem mesh {t : ℤ} {i : B} (hi : χ.colour i = decide (t % 2 = 1)) : Z cs χ ω t i + Z cs χ ω (t + 2) i = nb M i fun j => Z cs χ ω (t + 1) j := by
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  have e1 := HXT190.gT_succ χ t
  have e2 := HXT190.gT_succ χ (t + 1)
  rw [add_assoc, show (1 : ℤ) + 1 = 2 by norm_num, HXT190.time_colour_succ, ← hi] at e2
  rw [← hi] at e1
  have k1 : Z cs χ ω (t + 2) i = ϱ (gT χ t) (ϱ (χ.prod (χ.colour i)) (ω i)) := by
    unfold Z; rw [e2, F16.Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_ne cs χ hω (by cases χ.colour i <;> decide), e1, F16.Glue.geometricRepresentation_mul_apply]
  have k2 : (nb M i fun j => Z cs χ ω (t + 1) j) = nb M i fun j => ϱ (gT χ t) (ω j) := nb_congr fun j hj => by
    have hc : χ.colour j ≠ χ.colour i := by
      intro e
      have h0 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (i := i) (j := j) hj.ne e.symm
      have hcm := χ.comm i j e.symm
      have hp : (cs.simple i * cs.simple j) ^ 2 = 1 := by rw [hcm.mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
      have h3 := orderOf_dvd_of_pow_eq_one hp
      rw [F16.Glue.orderOf_simple_mul_simple] at h3
      have h4 : M i j ≠ 1 := M.off_diagonal i j hj.ne
      have h5 : M i j ≠ 0 := by intro h0; rw [h0] at h3; norm_num at h3
      have h6 := Nat.le_of_dvd (by norm_num) h3
      have hA : i ≠ j ∧ (M i j ≠ 2 ∨ M j i ≠ 2) := hj
      rcases hA.2 with h | h
      · omega
      · rw [M.symmetric] at h; omega
    unfold Z; rw [e1, F16.Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_ne cs χ hω hc]
  rw [k1, k2, ← nb_map]
  unfold Z
  rw [← map_add]
  congr 1
  rw [F44.Orth.prod_weight_eq cs χ hω rfl]
  have h := simple_self cs hω i
  have h1 : ϱ (cs.simple i) (ω i) = ω i - (2 : ℝ) • simpleRoot i := by
    have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
    rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, hω', ite_eq_left rfl, mul_one]
  rw [← h1, h]; abel

/-- a height function: the heights of neighbouring nodes differ by one -/
def IsHeight (M : CoxeterMatrix B) (ξ : B → ℤ) : Prop := ∀ i j, (coxeterGraph M).Adj i j → ξ j = ξ i + 1 ∨ ξ i = ξ j + 1

/-- the height function has the parity of the colouring: odd at the black nodes -/
def Par (χ : Bicolouring cs) (ξ : B → ℤ) : Prop := ∀ i, χ.colour i = decide (ξ i % 2 = 1)

theorem Z_shift (q t : ℤ) (i : B) : Z cs χ ω (t + 2 * q) i = ϱ ((χ.prod true * χ.prod false) ^ q) (Z cs χ ω t i) := by
  have h : gT χ (t + 2 * q) = (χ.prod true * χ.prod false) ^ q * gT χ t := by
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih => rw [show t + 2 * ((n : ℤ) + 1) = (t + 2 * n) + 2 by ring, HXT190.gT_add_two, ih, add_comm, zpow_one_add]; simp only [mul_assoc]
    | pred n ih =>
      have := HXT190.gT_add_two χ (t + 2 * (-(n : ℤ) - 1))
      rw [show t + 2 * (-(n : ℤ) - 1) + 2 = t + 2 * (-(n : ℤ)) by ring, ih] at this
      have e : (χ.prod true * χ.prod false) ^ (-(n : ℤ) - 1) = (χ.prod true * χ.prod false)⁻¹ * (χ.prod true * χ.prod false) ^ (-(n : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add]; congr 1; ring
      rw [e, mul_assoc, this, inv_mul_cancel_left]
  unfold Z; rw [h, F16.Glue.geometricRepresentation_mul_apply]

include hω in
/-- each slice of the bipartite places is the image of the fundamental weights under an element of the group -/
theorem slice [Nonempty B] {ξ : B → ℤ} (hξ : IsHeight M ξ) (hp : Par cs χ ξ) : ∃ g : W, ∀ i, Z cs χ ω (ξ i) i = ϱ g (ω i) := by
  classical
  -- the base slice
  have base : ∀ q : ℤ, ∀ ξ : B → ℤ, (∀ i, ξ i = if χ.colour i then 2 * q + 1 else 2 * q + 2) → ∃ g : W, ∀ i, Z cs χ ω (ξ i) i = ϱ g (ω i) := by
    intro q ξ h
    refine ⟨(χ.prod true * χ.prod false) ^ q, fun i => ?_⟩
    have g1 : gT χ 1 = 1 := by norm_num [gT]
    have g2 : gT χ 2 = χ.prod true := by
      have := HXT190.gT_succ χ 1
      rw [g1, one_mul, show (1 : ℤ) + 1 = 2 by norm_num, show decide ((1 : ℤ) % 2 = 1) = true by decide] at this; exact this
    rw [h i]
    cases hc : χ.colour i
    · rw [ite_eq_right (by decide), add_comm, Z_shift]; unfold Z; rw [g2, F44.Orth.prod_weight_ne cs χ hω (by rw [hc]; decide)]
    · rw [ite_eq_left rfl, add_comm, Z_shift]; unfold Z; rw [g1, F16.Glue.geometricRepresentation_one_apply]
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ ξ Finset.univ_nonempty
  obtain ⟨q, hq⟩ : ∃ q : ℤ, ∀ i, 2 * q + 2 ≤ ξ i := ⟨ξ i0 / 2 - 1, fun i => by have := hmin i (Finset.mem_univ i); omega⟩
  -- induction on the number of steps above the base slice
  have main : ∀ (N : ℕ) (ξ : B → ℤ), IsHeight M ξ → Par cs χ ξ → (∀ i, 2 * q + 1 ≤ ξ i) → ∑ i, (ξ i - 2 * q) ≤ N → ∃ g : W, ∀ i, Z cs χ ω (ξ i) i = ϱ g (ω i) := by
    intro N
    induction N with
    | zero =>
      intro ξ _ _ h1 h3
      have h4 : ∑ i : B, (1 : ℤ) ≤ ∑ i, (ξ i - 2 * q) := Finset.sum_le_sum fun i _ => by have := h1 i; omega
      have h5 : (0 : ℤ) < ∑ i : B, (1 : ℤ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast Fintype.card_pos
      push_cast at h3; omega
    | succ N ih =>
      intro ξ hξ hp h1 h3
      obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ ξ Finset.univ_nonempty
      by_cases hk : ξ k ≤ 2 * q + 2
      · refine base q ξ fun i => ?_
        have a1 := h1 i
        have a2 := hmax i (Finset.mem_univ i)
        have a3 := hp i
        cases hc : χ.colour i
        · rw [hc] at a3; rw [ite_eq_right (by decide)]
          have : ¬ ξ i % 2 = 1 := by simpa using a3.symm
          omega
        · rw [hc] at a3; rw [ite_eq_left rfl]
          have : ξ i % 2 = 1 := by simpa using a3.symm
          omega
      · -- a step down at the highest node
        have hnb : ∀ j, (coxeterGraph M).Adj k j → ξ j = ξ k - 1 := fun j hj => by
          have a2 := hmax j (Finset.mem_univ j)
          rcases hξ k j hj with h | h <;> omega
        let ξ' : B → ℤ := Function.update ξ k (ξ k - 2)
        have hk' : ξ' k = ξ k - 2 := Function.update_self _ _ _
        have ho : ∀ j, j ≠ k → ξ' j = ξ j := fun j hj => Function.update_of_ne hj _ _
        obtain ⟨g, hg⟩ := ih ξ' (fun i j hij => by
            by_cases hi : i = k
            · subst hi
              rw [hk', ho j hij.ne.symm, hnb j hij]; left; ring
            · by_cases hj : j = k
              · subst hj; rw [hk', ho i hi, hnb i hij.symm]; right; ring
              · rw [ho i hi, ho j hj]; exact hξ i j hij)
          (fun i => by
            by_cases hi : i = k
            · subst hi; rw [hk', hp i]; congr 1; apply propext; omega
            · rw [ho i hi]; exact hp i)
          (fun i => by
            by_cases hi : i = k
            · subst hi; rw [hk']; omega
            · rw [ho i hi]; exact h1 i)
          (by
            have e : ∑ i, (ξ' i - 2 * q) = ∑ i, (ξ i - 2 * q) - 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun i => ξ i - 2 * q) (Finset.mem_univ k), hk',
                Finset.sum_congr rfl fun i hi => by rw [ho i (Finset.ne_of_mem_erase hi)]]
              ring
            rw [e]; push_cast at h3; omega)
        refine ⟨g * cs.simple k, fun i => ?_⟩
        rw [F16.Glue.geometricRepresentation_mul_apply]
        by_cases hi : i = k
        · subst hi
          have hm := mesh cs hω χ (t := ξ i - 2) (i := i) (by rw [hp i]; congr 1; apply propext; omega)
          rw [sub_add_cancel, show ξ i - 2 + 1 = ξ i - 1 by ring] at hm
          have h5 := hg i
          rw [hk'] at h5
          rw [h5, nb_congr (g := fun j => ϱ g (ω j)) fun j hj => by rw [← hnb j hj, ← ho j hj.ne.symm]; exact hg j, ← nb_map] at hm
          rw [simple_self cs hω, map_add, map_neg, ← hm]; abel
        · rw [simple_other cs hω hi, ← hg i, ho i hi]
  obtain ⟨g, hg⟩ := main (∑ i, (ξ i - 2 * q)).toNat ξ hξ hp (fun i => by have := hq i; omega) (Int.self_le_toNat _)
  exact ⟨g, hg⟩

include hω in
/-- the Coxeter element of an order of the nodes, and its height function -/
theorem cox_conj [Nonempty B] {l : List B} (hall : ∀ i, i ∈ l) (hnd : l.Nodup) {ξ : B → ℤ} (hl : l.Pairwise fun i j => (coxeterGraph M).Adj i j → ξ j = ξ i + 1)
    (hp : Par cs χ ξ) : ∃ g : W, (l.map cs.simple).prod = g⁻¹ * (χ.prod true * χ.prod false) * g ∧
      ∀ (i : B) (m : ℤ), Z cs χ ω (ξ i + 2 * m) i = ϱ g (ϱ ((l.map cs.simple).prod ^ m) (ω i)) := by
  classical
  have hsplit : ∀ i j, (coxeterGraph M).Adj i j → ∀ l1 l2, l = l1 ++ i :: l2 → (j ∈ l1 ∧ ξ i = ξ j + 1) ∨ (j ∈ l2 ∧ j ∉ l1 ∧ ξ j = ξ i + 1) := by
    intro i j hij l1 l2 e
    subst e
    rw [List.pairwise_append, List.pairwise_cons] at hl
    have hj := hall j
    rcases List.mem_append.1 hj with h | h
    · exact Or.inl ⟨h, hl.2.2 j h i List.mem_cons_self hij.symm⟩
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hij.ne
      · refine Or.inr ⟨h, fun h1 => ?_, hl.2.1.1 j h hij⟩
        rw [List.nodup_append] at hnd
        exact hnd.2.2 j h1 j (List.mem_cons_of_mem _ h) rfl
  have hξ : IsHeight M ξ := fun i j hij => by
    obtain ⟨l1, l2, e⟩ := List.append_of_mem (hall i)
    rcases hsplit i j hij l1 l2 e with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2.2
  obtain ⟨g, hg⟩ := slice cs hω χ hξ hp
  set c := (l.map cs.simple).prod with hc
  have step : ∀ (N : ℕ) (l1 l2 : List B) (i : B), l1.length ≤ N → l = l1 ++ i :: l2 → ϱ g (ϱ c (ω i)) = Z cs χ ω (ξ i + 2) i := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro l1 l2 i hN e
      have hi1 : i ∉ l1 := fun h => by rw [e, List.nodup_append] at hnd; exact hnd.2.2 i h i List.mem_cons_self rfl
      have hi2 : i ∉ l2 := by rw [e, List.nodup_append, List.nodup_cons] at hnd; exact hnd.2.1.1
      have ec : c = (l1.map cs.simple).prod * (cs.simple i * (l2.map cs.simple).prod) := by rw [hc, e, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      have hm := mesh cs hω χ (t := ξ i) (i := i) (hp i)
      have e1 : ϱ c (ω i) = -ω i + nb M i fun j => ϱ (l1.map cs.simple).prod (ω j) := by
        rw [ec, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, list_fix cs hω l2 hi2, simple_self cs hω, map_add, map_neg, list_fix cs hω l1 hi1, nb_map]
      rw [e1, map_add, map_neg, nb_map, ← hg i, eq_comm, ← sub_eq_iff_eq_add'.2 hm.symm, neg_add_eq_sub]
      congr 1
      refine nb_congr fun j hj => ?_
      rcases hsplit i j hj l1 l2 e with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨l3, l4, e'⟩ := List.append_of_mem h1
        have hlen : l3.length < l1.length := by rw [e']; simp
        have h5 := ih l3.length (by omega) l3 (l4 ++ i :: l2) j le_rfl (by rw [e, e']; simp)
        rw [h2, add_assoc, show (1 : ℤ) + 1 = 2 by norm_num, ← h5]
        congr 1
        have hjl : j ∉ i :: l2 := fun h => by rw [e, List.nodup_append] at hnd; exact hnd.2.2 j h1 j h rfl
        rw [ec, F16.Glue.geometricRepresentation_mul_apply]
        congr 1
        have := list_fix cs hω (i :: l2) hjl
        rwa [List.map_cons, List.prod_cons] at this
      · rw [← h3, hg j, list_fix cs hω l1 h2]
  have hcg : ∀ i, ϱ g (ϱ c (ω i)) = ϱ (χ.prod true * χ.prod false) (ϱ g (ω i)) := fun i => by
    obtain ⟨l1, l2, e⟩ := List.append_of_mem (hall i)
    have := Z_shift cs χ (ω := ω) 1 (ξ i) i
    rw [mul_one, zpow_one] at this
    rw [step _ l1 l2 i le_rfl e, this, hg i]
  have hcc : g * c = (χ.prod true * χ.prod false) * g := by
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
    rw [FANREAL.expand cs hω v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hcg]
  have hc' : c = g⁻¹ * (χ.prod true * χ.prod false) * g := by rw [mul_assoc, ← hcc, inv_mul_cancel_left]
  refine ⟨g, hc', fun i m => ?_⟩
  rw [Z_shift, hg i, hc', show g⁻¹ * (χ.prod true * χ.prod false) * g = g⁻¹ * (χ.prod true * χ.prod false) * (g⁻¹)⁻¹ by rw [inv_inv], conj_zpow, inv_inv,
    ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
  congr 2; group

end Gauge

end FTACY

namespace FTACY

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-! ## 1. The doubled fan of a system of weights -/

section Fan
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

theorem pow_conj {g γ γ' : W} (h : γ' * g = g * γ) (m : ℤ) : γ' ^ m * g = g * γ ^ m := by
  have : γ' = g * γ * g⁻¹ := by rw [← h, mul_inv_cancel_right]
  rw [this, conj_zpow, inv_mul_cancel_right]

/-- a change of the frame by an element of the group does not change the fan -/
theorem gauge_sub {γ γ' g : W} {w w' : ℤ × B → V} {P : ℤ × B → Prop} {n : ℕ} {s : ℤ} (hγ : γ' * g = g * γ) (h : ∀ x, P x → w' x = ϱ g (w x)) :
    FanW cs γ' w' P n s ⊆ FanW cs γ w P n s := by
  have hrt : ∀ x, P x → rt cs γ' w' x = ϱ g (rt cs γ w x) := fun x hx => by
    unfold rt; rw [h x hx, map_sub, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, hγ]
  have hcl : ∀ C, IsCl cs γ' w' P n s C → IsCl cs γ w P n s C := fun C hC => ⟨hC.card, hC.pl, fun x hx y hy hxy hle => by
    have := hC.orth x hx y hy hxy hle
    rwa [hrt x (hC.pl x hx).1, h y (hC.pl y hy).1, F16.Glue.geometricForm_geometricRepresentation] at this⟩
  rintro _ ⟨C, D, u, u', hC, hD, hl, rfl⟩
  refine ⟨C, D, u * g, u' * g, hcl C hC, hcl D hD, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨m, h1, h2, g0, e1, e2⟩ := hl x hx y hy
    refine ⟨m, h1, h2, g0 * g, ?_, ?_⟩
    · rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ← h x (hC.pl x hx).1, e1]
    · rw [F16.Glue.geometricRepresentation_mul_apply cs u', ← h y (hD.pl y hy).1, ← e2, h y (hD.pl y hy).1, map_smul, map_smul, F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply cs g,
        ← pow_conj hγ m, F16.Glue.geometricRepresentation_mul_apply]
  · unfold coneCD
    ext z
    have e1 : ∀ a : ℤ × B → ℝ, ∑ x ∈ C, a x • pt (Real.pi / ((n : ℝ) + 2)) x.1 (ϱ u (w' x)) = ∑ x ∈ C, a x • pt (Real.pi / ((n : ℝ) + 2)) x.1 (ϱ (u * g) (w x)) := fun a =>
      Finset.sum_congr rfl fun x hx => by rw [h x (hC.pl x hx).1, F16.Glue.geometricRepresentation_mul_apply]
    have e2 : ∀ a : ℤ × B → ℝ, ∑ x ∈ D, a x • pt (Real.pi / ((n : ℝ) + 2)) (x.1 + 1) (ϱ u' (w' x)) = ∑ x ∈ D, a x • pt (Real.pi / ((n : ℝ) + 2)) (x.1 + 1) (ϱ (u' * g) (w x)) := fun a =>
      Finset.sum_congr rfl fun x hx => by rw [h x (hD.pl x hx).1, F16.Glue.geometricRepresentation_mul_apply]
    simp only [Set.mem_ofPred_eq, e1, e2]

theorem gauge {γ γ' g : W} {w w' : ℤ × B → V} {P : ℤ × B → Prop} {n : ℕ} {s : ℤ} (hγ : γ' * g = g * γ) (h : ∀ x, P x → w' x = ϱ g (w x)) :
    FanW cs γ' w' P n s = FanW cs γ w P n s := by
  refine (gauge_sub cs hγ h).antisymm (gauge_sub cs (g := g⁻¹) (by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hγ, mul_inv_cancel_right]) fun x hx => ?_)
  rw [h x hx, F16.Glue.geometricRepresentation_inv_apply_apply]

/-- a shift of the times by one is the multiplication by `ζ` -/
theorem shift_one {γ : W} {w : ℤ × B → V} {P : ℤ × B → Prop} {n : ℕ} {s : ℤ} {K : Set (V × V)}
    (hK : K ∈ FanW cs γ (fun x => w (x.1 + 1, x.2)) (fun x => P (x.1 + 1, x.2)) n s) : rot (Real.pi / ((n : ℝ) + 2)) '' K ∈ FanW cs γ w P n (s + 1) := by
  classical
  let e : ℤ × B → ℤ × B := fun x => (x.1 + 1, x.2)
  have he : Function.Injective e := fun x y h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by simpa [e] using h1) (by simpa [e] using h2)
  have hcl : ∀ C, IsCl cs γ (fun x => w (x.1 + 1, x.2)) (fun x => P (x.1 + 1, x.2)) n s C → IsCl cs γ w P n (s + 1) (C.image e) := fun C hC =>
    ⟨by rw [Finset.card_image_of_injective _ he, hC.card], fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2, h3⟩ := hC.pl y hy
      exact ⟨h1, by show s + 1 ≤ y.1 + 1; omega, by show y.1 + 1 ≤ s + 1 + n + 1; omega⟩, fun x hx y hy hxy hle => by
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
      exact hC.orth x0 hx0 y0 hy0 (fun h => hxy (by rw [h])) (by have : x0.1 + 1 ≤ y0.1 + 1 := hle; omega)⟩
  obtain ⟨C, D, u, u', hC, hD, hl, rfl⟩ := hK
  refine ⟨C.image e, D.image e, u, u', hcl C hC, hcl D hD, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨m, h1, h2, h3⟩ := hl x0 hx0 y0 hy0
    exact ⟨m, by show -1 ≤ y0.1 + 1 + m * ((n : ℤ) + 2) - (x0.1 + 1); linarith, by show y0.1 + 1 + m * ((n : ℤ) + 2) - (x0.1 + 1) ≤ n + 1; linarith, h3⟩
  · have hr : ∀ (t : ℤ) (v : V), rot (Real.pi / ((n : ℝ) + 2)) (pt (Real.pi / ((n : ℝ) + 2)) t v) = pt (Real.pi / ((n : ℝ) + 2)) (t + 1) v := fun t v => by
      have := FTACY.pt_shift (Real.pi / ((n : ℝ) + 2)) 1 t v
      rw [Int.cast_one, one_mul] at this
      rw [← this, add_comm 1 t]
    ext z
    constructor
    · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
      refine ⟨fun x => a (x.1 - 1, x.2), fun x => b (x.1 - 1, x.2), fun x hx => ?_, fun x hx => ?_, ?_⟩
      · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx; simpa [e] using ha x0 hx0
      · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx; simpa [e] using hb x0 hx0
      · rw [Finset.sum_image he.injOn, Finset.sum_image he.injOn, map_add, map_sum, map_sum]
        simp only [map_smul, hr, e, add_sub_cancel_right]
    · rintro ⟨a, b, ha, hb, rfl⟩
      refine ⟨_, ⟨fun x => a (e x), fun x => b (e x), fun x hx => ha _ (Finset.mem_image_of_mem e hx), fun x hx => hb _ (Finset.mem_image_of_mem e hx), rfl⟩, ?_⟩
      rw [Finset.sum_image he.injOn, Finset.sum_image he.injOn, map_add, map_sum, map_sum]
      simp only [map_smul, hr, e]

end Fan

/-! ## 2. The bipartite weights -/

section Bip
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω in
theorem wB_xv {x : ℤ × B} (hx : PB cs χ x) : wB cs χ ω x = xv χ (ϱ (gT χ x.1) (simpleRoot x.2)) := (HXT190.xv_frame cs χ ω hω x.1 x.2 hx).symm

include hM in
/-- a place in the window `[0, h + 2]` is a lift of a label -/
theorem place {x : ℤ × B} (hx : PB cs χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 2) : ∃ (a : V) (m : ℤ), a ∈ aPos cs ∧ (m = 0 ∨ (m = 1 ∧ levIdx χ a = 0)) ∧
    x.1 = levIdx χ a + m * ((χ.order : ℤ) + 2) ∧ ϱ (gT χ x.1) (simpleRoot x.2) = ((-1 : ℝ) ^ m) • ϱ ((χ.prod true * χ.prod false) ^ m) a := by
  have hST := F84.Plugs.hST cs hM χ
  have hfr : ϱ (gT χ x.1) (simpleRoot x.2) ∈ HXT190.frameB cs χ x.1 := ⟨x.2, hx, rfl⟩
  have hL := F44.OptApi.levelsL1_at cs hM χ
  by_cases h : x.1 ≤ χ.order + 1
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, x.1 = p := ⟨x.1.toNat, by omega⟩
    have hl : ϱ (gT χ x.1) (simpleRoot x.2) ∈ lev χ p := by rw [HXT190.lev_eq_frameB cs χ hST p (by omega), ← hp]; exact hfr
    refine ⟨_, 0, hL.1 p (by omega) hl, Or.inl rfl, ?_, by simp⟩
    rw [HXT41.levIdx_eq cs hM χ (by omega) hl, hp]; ring
  · have h2 : x.1 = 0 + ((χ.order : ℤ) + 2) := by omega
    have hl := hfr
    rw [h2, HXT190.frameB_deck cs χ hST, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, ← HXT190.lev_eq_frameB cs χ hST 0 (by omega)] at hl
    refine ⟨_, 1, hL.1 0 (by omega) hl, Or.inr ⟨rfl, HXT41.levIdx_eq cs hM χ (by omega) hl⟩, ?_, ?_⟩
    · rw [HXT41.levIdx_eq cs hM χ (by omega) hl, h2]; simp
    · rw [zpow_one, zpow_one, map_neg, ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false), mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply, Nat.cast_zero, h2]; simp

theorem xv_pow (m : ℤ) (a : V) : xv χ (((-1 : ℝ) ^ m) • ϱ ((χ.prod true * χ.prod false) ^ m) a) = ((-1 : ℝ) ^ m) • ϱ ((χ.prod true * χ.prod false) ^ m) (xv χ a) := by
  have h1 : ∀ r : ℝ, ∀ v, xv χ (r • v) = r • xv χ v := fun r v => F48.XApi.xv_smul cs χ r v
  rw [h1]; congr 1
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm, zpow_one_add, F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false), F44.Orth.xv_cox, ih, F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false)]
  | pred n ih =>
    have e : (χ.prod true * χ.prod false) ^ (-(n : ℤ)) = (χ.prod true * χ.prod false) * (χ.prod true * χ.prod false) ^ (-(n : ℤ) - 1) := by rw [← zpow_one_add]; congr 1; ring
    rw [e, F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false), F44.Orth.xv_cox, F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false)] at ih
    exact F16.Glue.geometricRepresentation_apply_injective cs _ ih

end Bip

end FTACY

namespace FTACY

open F1 F16 F74

set_option linter.unusedSectionVars false

section Cut
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

/-- the place `x'` is the deck image of the place `x`: the time grows by `n + 2` and the weight is `-γ l_x` -/
def Dk (γ : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) (x x' : ℤ × B) : Prop :=
  P x ∧ P x' ∧ x'.1 = x.1 + ((n : ℤ) + 2) ∧ w x' = -ϱ γ (w x)

/-- the system of weights has a deck map, its weights are different at each time, and the reflection in the root of a place is in the group -/
structure Per (γ : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) : Prop where
  up : ∀ x, P x → ∃ y, Dk cs γ w P n x y
  down : ∀ y, P y → ∃ x, Dk cs γ w P n x y
  inj : ∀ x y, P x → P y → x.1 = y.1 → w x = w y → x = y
  refl : ∀ x, P x → ∃ r : W, ϱ r (w x) = ϱ γ (w x) ∧ ∀ v, F16.CoxeterMatrix.geometricForm M (rt cs γ w x) v = 0 → ϱ r v = v

variable {γ : W} {w : ℤ × B → (B →₀ ℝ)} {P : ℤ × B → Prop} {n : ℕ}

theorem sgn_sq (m : ℤ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_zpow]; norm_num

theorem sgn_succ (m : ℤ) : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by rw [zpow_add_one₀ (by norm_num)]; ring

theorem sgn_pred (m : ℤ) : (-1 : ℝ) ^ (m - 1) = -(-1 : ℝ) ^ m := by
  have := sgn_succ (m - 1); rw [sub_add_cancel] at this; rw [this, neg_neg]

theorem pow_succ_apply (m : ℤ) (v : V) : ϱ (γ ^ (m + 1)) v = ϱ (γ ^ m) (ϱ γ v) := by rw [zpow_add_one, F16.Glue.geometricRepresentation_mul_apply]

theorem pow_pred_apply (m : ℤ) (v : V) : ϱ (γ ^ (m - 1)) (ϱ γ v) = ϱ (γ ^ m) v := by rw [← pow_succ_apply, sub_add_cancel]

theorem link_left {x x' y : ℤ × B} {p q : V} (h : Dk cs γ w P n x x') : Link cs γ w n x p y q ↔ Link cs γ w n x' (-p) y q := by
  obtain ⟨-, -, h1, h2⟩ := h
  constructor
  · rintro ⟨m, a1, a2, g, e1, e2⟩
    refine ⟨m + 1, by rw [h1]; linarith, by rw [h1]; linarith, g * γ⁻¹, ?_, ?_⟩
    · rw [h2, map_neg, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, e1]
    · rw [map_smul] at e2 ⊢
      rw [← F16.Glue.geometricRepresentation_mul_apply, add_comm m 1, zpow_one_add, mul_assoc g, inv_mul_cancel_left, add_comm 1 m, sgn_succ, neg_smul, neg_smul, F16.Glue.geometricRepresentation_mul_apply, e2]
  · rintro ⟨m, a1, a2, g, e1, e2⟩
    refine ⟨m - 1, by rw [h1] at a1; linarith, by rw [h1] at a2; linarith, g * γ, ?_, ?_⟩
    · rw [h2, map_neg, neg_inj] at e1
      rw [F16.Glue.geometricRepresentation_mul_apply, e1]
    · rw [map_smul] at e2 ⊢
      rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, ← zpow_one_add, show 1 + (m - 1) = m by ring, sgn_pred, neg_smul, neg_smul, F16.Glue.geometricRepresentation_mul_apply, e2]

theorem link_right {x y y' : ℤ × B} {p q : V} (h : Dk cs γ w P n y y') : Link cs γ w n x p y q ↔ Link cs γ w n x p y' (-q) := by
  obtain ⟨-, -, h1, h2⟩ := h
  constructor
  · rintro ⟨m, a1, a2, g, e1, e2⟩
    refine ⟨m - 1, by rw [h1]; linarith, by rw [h1]; linarith, g, e1, ?_⟩
    rw [h2, map_neg, pow_pred_apply, sgn_pred, smul_neg, smul_neg, neg_smul, neg_smul, neg_neg, neg_neg, e2]
  · rintro ⟨m, a1, a2, g, e1, e2⟩
    refine ⟨m + 1, by rw [h1] at a1; linarith, by rw [h1] at a2; linarith, g, e1, ?_⟩
    rw [h2, map_neg, smul_neg, smul_neg, map_neg, neg_inj] at e2
    rw [pow_succ_apply, sgn_succ, neg_smul, neg_smul, map_neg, e2]

/-- the vertex `(x, p)` and the vertex `(x', p')` have the same ray -/
def Rel (γ : W) (w : ℤ × B → V) (P : ℤ × B → Prop) (n : ℕ) (x : ℤ × B) (p : V) (x' : ℤ × B) (p' : V) : Prop :=
  (x' = x ∧ p' = p) ∨ (Dk cs γ w P n x x' ∧ p' = -p) ∨ (Dk cs γ w P n x' x ∧ p' = -p)

theorem rel_link {x x' y y' : ℤ × B} {p p' q q' : V} (h1 : Rel cs γ w P n x p x' p') (h2 : Rel cs γ w P n y q y' q') (h : Link cs γ w n x p y q) : Link cs γ w n x' p' y' q' := by
  have a : Link cs γ w n x' p' y q := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact h
    · exact (link_left cs h1).1 h
    · exact (link_left cs h1).2 (by rwa [neg_neg])
  rcases h2 with ⟨rfl, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · exact a
  · exact (link_right cs h2).1 a
  · exact (link_right cs h2).2 (by rwa [neg_neg])

theorem rel_pt {x x' : ℤ × B} {p p' : V} (h : Rel cs γ w P n x p x' p') (e : ℤ) : pt (Real.pi / ((n : ℝ) + 2)) (x'.1 + e) p' = pt (Real.pi / ((n : ℝ) + 2)) (x.1 + e) p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨⟨-, -, h, -⟩, rfl⟩ | ⟨⟨-, -, h, -⟩, rfl⟩
  · rfl
  · rw [h, show x.1 + ((n : ℤ) + 2) + e = (x.1 + e) + (n + 2) by ring, FTACY.pt_half, FTACY.pt_neg, neg_neg]
  · rw [h, show x'.1 + ((n : ℤ) + 2) + e = (x'.1 + e) + (n + 2) by ring, FTACY.pt_half, FTACY.pt_neg]

/-- a change of the lifts of the two clusters does not change the cone -/
theorem move {s s' : ℤ} (h : ∀ C u, IsCl cs γ w P n s C → ∃ (f : ℤ × B → ℤ × B) (u1 : W), Set.InjOn f C ∧ IsCl cs γ w P n s' (C.image f) ∧
    ∀ x ∈ C, Rel cs γ w P n x (ϱ u (w x)) (f x) (ϱ u1 (w (f x)))) : FanW cs γ w P n s ⊆ FanW cs γ w P n s' := by
  rintro _ ⟨C, D, u, u', hC, hD, hl, rfl⟩
  obtain ⟨f, u1, f1, f2, f3⟩ := h C u hC
  obtain ⟨g, u2, g1, g2, g3⟩ := h D u' hD
  refine ⟨C.image f, D.image g, u1, u2, f2, g2, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
    exact rel_link cs (f3 x0 hx0) (g3 y0 hy0) (hl x0 hx0 y0 hy0)
  · have key : ∀ (E : Finset (ℤ × B)) (f : ℤ × B → ℤ × B) (v v1 : W) (e : ℤ), Set.InjOn f E → (∀ x ∈ E, Rel cs γ w P n x (ϱ v (w x)) (f x) (ϱ v1 (w (f x)))) →
        (∀ a : ℤ × B → ℝ, (∀ x ∈ E, 0 ≤ a x) → ∃ b : ℤ × B → ℝ, (∀ x ∈ E.image f, 0 ≤ b x) ∧
          ∑ x ∈ E, a x • pt (Real.pi / ((n : ℝ) + 2)) (x.1 + e) (ϱ v (w x)) = ∑ x ∈ E.image f, b x • pt (Real.pi / ((n : ℝ) + 2)) (x.1 + e) (ϱ v1 (w x))) ∧
        (∀ b : ℤ × B → ℝ, (∀ x ∈ E.image f, 0 ≤ b x) → ∃ a : ℤ × B → ℝ, (∀ x ∈ E, 0 ≤ a x) ∧
          ∑ x ∈ E, a x • pt (Real.pi / ((n : ℝ) + 2)) (x.1 + e) (ϱ v (w x)) = ∑ x ∈ E.image f, b x • pt (Real.pi / ((n : ℝ) + 2)) (x.1 + e) (ϱ v1 (w x))) := by
      intro E f v v1 e hf hr
      constructor
      · intro a ha
        by_cases hE : E.Nonempty
        · haveI : Nonempty (ℤ × B) := ⟨hE.choose⟩
          have hi : ∀ x ∈ E, Function.invFunOn f E (f x) = x := fun x hx => hf.leftInvOn_invFunOn hx
          refine ⟨fun y => a (Function.invFunOn f E y), fun y hy => ?_, ?_⟩
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
            show 0 ≤ a _
            rw [hi x hx]; exact ha x hx
          · rw [Finset.sum_image hf]
            refine Finset.sum_congr rfl fun x hx => ?_
            dsimp only
            rw [hi x hx, rel_pt cs (hr x hx)]
        · rw [Finset.not_nonempty_iff_eq_empty] at hE; subst hE; exact ⟨fun _ => 0, by simp, by simp⟩
      · intro b hb
        refine ⟨fun x => b (f x), fun x hx => hb _ (Finset.mem_image_of_mem f hx), ?_⟩
        rw [Finset.sum_image hf]
        exact Finset.sum_congr rfl fun x hx => by rw [rel_pt cs (hr x hx)]
    have k1 := key C f u u1 0 f1 f3
    have k2 := key D g u' u2 1 g1 g3
    simp only [add_zero] at k1
    ext z
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨a', ha', ea⟩ := k1.1 a ha
      obtain ⟨b', hb', eb⟩ := k2.1 b hb
      exact ⟨a', b', ha', hb', by rw [ea, eb]⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨a', ha', ea⟩ := k1.2 a ha
      obtain ⟨b', hb', eb⟩ := k2.2 b hb
      exact ⟨a', b', ha', hb', by rw [ea, eb]⟩

theorem form_symm (a b : V) : F16.CoxeterMatrix.geometricForm M a b = F16.CoxeterMatrix.geometricForm M b a := F16.Glue.geometricForm_comm a b

theorem rt_dk {x x' : ℤ × B} (h : Dk cs γ w P n x x') : rt cs γ w x' = -ϱ γ (rt cs γ w x) := by
  unfold rt; rw [h.2.2.2, map_neg, map_sub]; abel

/-- the cut goes up by one step -/
theorem cut_up (h : Per cs γ w P n) (s : ℤ) : FanW cs γ w P n s ⊆ FanW cs γ w P n (s + 1) := by
  classical
  refine move cs fun C u hC => ?_
  have hup := h.up
  choose! δ hδ using hup
  -- the product of the reflections in the roots of the places at the time `s`
  have turn : ∀ S : Finset (ℤ × B), S ⊆ C → (∀ x ∈ S, x.1 = s) → ∃ g : W, ∀ x ∈ C, (x ∈ S → ϱ g (w x) = ϱ γ (w x)) ∧ (x ∉ S → ϱ g (w x) = w x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _; exact ⟨1, fun x _ => ⟨fun hx => absurd hx (Finset.notMem_empty x), fun _ => F16.Glue.geometricRepresentation_one_apply cs _⟩⟩
    | insert x0 S hx0 ih =>
      intro hS hs
      obtain ⟨g, hg⟩ := ih (fun x hx => hS (Finset.mem_insert_of_mem hx)) fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hc0 : x0 ∈ C := hS (Finset.mem_insert_self _ _)
      have ht0 : x0.1 = s := hs x0 (Finset.mem_insert_self _ _)
      obtain ⟨r, r1, r2⟩ := h.refl x0 (hC.pl x0 hc0).1
      refine ⟨r * g, fun x hx => ⟨fun hxS => ?_, fun hxS => ?_⟩⟩
      · rw [F16.Glue.geometricRepresentation_mul_apply]
        rcases Finset.mem_insert.1 hxS with rfl | hxS
        · rw [(hg x hx).2 hx0, r1]
        · have hne : x ≠ x0 := fun e => hx0 (e ▸ hxS)
          have ht : x.1 = s := hs x (Finset.mem_insert_of_mem hxS)
          rw [(hg x hx).1 hxS]
          refine r2 _ ?_
          have e1 := hC.orth x0 hc0 x hx hne.symm (by rw [ht0, ht])
          have e2 := hC.orth x hx x0 hc0 hne (by rw [ht0, ht])
          unfold rt at e1 e2 ⊢
          rw [map_sub, LinearMap.sub_apply] at e1 e2 ⊢
          rw [F16.Glue.geometricForm_geometricRepresentation]
          rw [form_symm (w x) (w x0), form_symm (ϱ γ (w x)) (w x0)] at e2
          linarith
      · rw [F16.Glue.geometricRepresentation_mul_apply, (hg x hx).2 fun hh => hxS (Finset.mem_insert_of_mem hh)]
        exact r2 _ (hC.orth x0 hc0 x hx (fun e => hxS (e ▸ Finset.mem_insert_self _ _)) (by rw [ht0]; exact (hC.pl x hx).2.1))
  obtain ⟨g, hg⟩ := turn (C.filter fun x => x.1 = s) (Finset.filter_subset _ _) fun x hx => (Finset.mem_filter.1 hx).2
  have g1 : ∀ x ∈ C, x.1 = s → ϱ g (w x) = ϱ γ (w x) := fun x hx hs => (hg x hx).1 (Finset.mem_filter.2 ⟨hx, hs⟩)
  have g2 : ∀ x ∈ C, x.1 ≠ s → ϱ g (w x) = w x := fun x hx hs => (hg x hx).2 fun hh => hs (Finset.mem_filter.1 hh).2
  have hD : ∀ x ∈ C, Dk cs γ w P n x (δ x) := fun x hx => hδ x (hC.pl x hx).1
  let f : ℤ × B → ℤ × B := fun x => if x.1 = s then δ x else x
  have f1 : ∀ x, x.1 = s → f x = δ x := fun x hx => ite_eq_left hx
  have f2 : ∀ x, x.1 ≠ s → f x = x := fun x hx => ite_eq_right hx
  have hinj : Set.InjOn f C := by
    intro x hx y hy hxy
    have hx := Finset.mem_coe.1 hx
    have hy := Finset.mem_coe.1 hy
    have tx := (hC.pl x hx).2
    have ty := (hC.pl y hy).2
    by_cases h1 : x.1 = s <;> by_cases h2 : y.1 = s
    · rw [f1 x h1, f1 y h2] at hxy
      refine h.inj x y (hC.pl x hx).1 (hC.pl y hy).1 (h1.trans h2.symm) ?_
      have e1 := (hD x hx).2.2.2
      rw [hxy, (hD y hy).2.2.2, neg_inj] at e1
      exact (F16.Glue.geometricRepresentation_apply_injective cs _ e1).symm
    · rw [f1 x h1, f2 y h2] at hxy
      have := (hD x hx).2.2.1
      rw [hxy] at this; omega
    · rw [f2 x h1, f1 y h2] at hxy
      have := (hD y hy).2.2.1
      rw [← hxy] at this; omega
    · rwa [f2 x h1, f2 y h2] at hxy
  refine ⟨f, u * g⁻¹, hinj, ⟨by rw [Finset.card_image_of_injOn hinj, hC.card], fun x hx => ?_, fun x hx y hy hxy hle => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    have tx := (hC.pl x0 hx0).2
    by_cases h1 : x0.1 = s
    · rw [f1 x0 h1]
      have := (hD x0 hx0).2.2.1
      exact ⟨(hD x0 hx0).2.1, by omega, by omega⟩
    · rw [f2 x0 h1]; exact ⟨(hC.pl x0 hx0).1, by omega, by omega⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
    have hne : x0 ≠ y0 := fun e => hxy (by rw [e])
    have tx := (hC.pl x0 hx0).2
    have ty := (hC.pl y0 hy0).2
    by_cases h1 : x0.1 = s <;> by_cases h2 : y0.1 = s
    · rw [f1 x0 h1, f1 y0 h2, rt_dk cs (hD x0 hx0), (hD y0 hy0).2.2.2, map_neg, map_neg, LinearMap.neg_apply, neg_neg, F16.Glue.geometricForm_geometricRepresentation]
      exact hC.orth x0 hx0 y0 hy0 hne (by omega)
    · rw [f1 x0 h1, f2 y0 h2, (hD x0 hx0).2.2.1] at hle; omega
    · rw [f2 x0 h1, f1 y0 h2, (hD y0 hy0).2.2.2]
      have e1 := hC.orth y0 hy0 x0 hx0 hne.symm (by omega)
      unfold rt at e1 ⊢
      rw [map_sub, LinearMap.sub_apply] at e1 ⊢
      rw [map_neg, map_neg, F16.Glue.geometricForm_geometricRepresentation, form_symm (w x0) (w y0), form_symm (w x0)]
      linarith
    · rw [f2 x0 h1, f2 y0 h2] at hle ⊢
      exact hC.orth x0 hx0 y0 hy0 hne hle
  · by_cases h1 : x.1 = s
    · right; left
      rw [f1 x h1]
      refine ⟨hD x hx, ?_⟩
      rw [(hD x hx).2.2.2, map_neg, ← g1 x hx h1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
    · left
      rw [f2 x h1]
      refine ⟨rfl, ?_⟩
      conv_lhs => rw [← g2 x hx h1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]

/-- the cut goes down by the period -/
theorem cut_down (h : Per cs γ w P n) (s : ℤ) : FanW cs γ w P n (s + ((n : ℤ) + 2)) ⊆ FanW cs γ w P n s := by
  classical
  refine move cs fun C u hC => ?_
  have hdn := h.down
  choose! δ hδ using hdn
  have hD : ∀ x ∈ C, Dk cs γ w P n (δ x) x := fun x hx => hδ x (hC.pl x hx).1
  have hinj : Set.InjOn δ C := by
    intro x hx y hy hxy
    have e1 := hD x hx
    have e2 := hD y hy
    rw [hxy] at e1
    exact h.inj x y (hC.pl x hx).1 (hC.pl y hy).1 (e1.2.2.1.trans e2.2.2.1.symm) (e1.2.2.2.trans e2.2.2.2.symm)
  refine ⟨δ, u * γ, hinj, ⟨by rw [Finset.card_image_of_injOn hinj, hC.card], fun x hx => ?_, fun x hx y hy hxy hle => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    have tx := (hC.pl x0 hx0).2
    have := (hD x0 hx0).2.2.1
    exact ⟨(hD x0 hx0).1, by omega, by omega⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
    have t1 := (hD x0 hx0).2.2.1
    have t2 := (hD y0 hy0).2.2.1
    have := hC.orth x0 hx0 y0 hy0 (fun e => hxy (by rw [e])) (by omega)
    rwa [rt_dk cs (hD x0 hx0), (hD y0 hy0).2.2.2, map_neg, map_neg, LinearMap.neg_apply, neg_neg, F16.Glue.geometricForm_geometricRepresentation] at this
  · right; right
    refine ⟨hD x hx, ?_⟩
    conv_rhs => rw [(hD x hx).2.2.2, map_neg, neg_neg, ← F16.Glue.geometricRepresentation_mul_apply]

theorem cut_inv (h : Per cs γ w P n) (s s' : ℤ) : FanW cs γ w P n s = FanW cs γ w P n s' := by
  have up : ∀ (N : ℕ) (s : ℤ), FanW cs γ w P n s ⊆ FanW cs γ w P n (s + N) := by
    intro N
    induction N with
    | zero => intro s; rw [Nat.cast_zero, add_zero]
    | succ N ih => intro s; rw [Nat.cast_succ, ← add_assoc]; exact (ih s).trans (cut_up cs h _)
  have dn : ∀ s, FanW cs γ w P n (s + 1) ⊆ FanW cs γ w P n s := fun s => by
    have e := up (n + 1) (s + 1)
    rw [show s + 1 + ((n + 1 : ℕ) : ℤ) = s + ((n : ℤ) + 2) by push_cast; ring] at e
    exact e.trans (cut_down cs h s)
  have one : ∀ s, FanW cs γ w P n (s + 1) = FanW cs γ w P n s := fun s => (dn s).antisymm (cut_up cs h s)
  have all : ∀ (N : ℕ) (s : ℤ), FanW cs γ w P n (s + N) = FanW cs γ w P n s := by
    intro N
    induction N with
    | zero => intro s; rw [Nat.cast_zero, add_zero]
    | succ N ih => intro s; rw [Nat.cast_succ, ← add_assoc, one, ih]
  rcases le_total s s' with hs | hs
  · have := all (s' - s).toNat s
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this; exact this.symm
  · have := all (s - s').toNat s'
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this; exact this

end Cut

end FTACY

namespace FTACY

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-- the cone over the images of two finite sets -/
theorem cone_union {ι κ U : Type} [DecidableEq ι] [Nonempty κ] [AddCommGroup U] [Module ℝ U] {f g : κ → ι} {S D : Finset κ} (hf : Set.InjOn f S) (hg : Set.InjOn g D)
    (hd : ∀ x ∈ S, ∀ y ∈ D, f x ≠ g y) (r : ι → U) : HXT28.coneOf r (S.image f ∪ D.image g) =
      {z | ∃ a b : κ → ℝ, (∀ x ∈ S, 0 ≤ a x) ∧ (∀ y ∈ D, 0 ≤ b y) ∧ z = ∑ x ∈ S, a x • r (f x) + ∑ y ∈ D, b y • r (g y)} := by
  classical
  have hdis : Disjoint (S.image f) (D.image g) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h2
    exact hd x hx y hy e.symm
  unfold HXT28.coneOf
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun x => l (f x), fun y => l (g y), fun x hx => hl _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hx)), fun y hy => hl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hy)), ?_⟩
    rw [Finset.sum_union hdis, Finset.sum_image hf, Finset.sum_image hg]
  · rintro ⟨a, b, ha, hb, rfl⟩
    have h1 : ∀ x ∈ S, Function.invFunOn f S (f x) = x := fun x hx => hf.leftInvOn_invFunOn hx
    have h2 : ∀ x ∈ D, Function.invFunOn g D (g x) = x := fun x hx => hg.leftInvOn_invFunOn hx
    have e1 : ∀ x ∈ S, (if f x ∈ S.image f then a (Function.invFunOn f S (f x)) else b (Function.invFunOn g D (f x))) = a x := fun x hx => by
      rw [ite_eq_left (Finset.mem_image_of_mem f hx), h1 x hx]
    have e2 : ∀ y ∈ D, (if g y ∈ S.image f then a (Function.invFunOn f S (g y)) else b (Function.invFunOn g D (g y))) = b y := fun y hy => by
      rw [ite_eq_right (fun h => Finset.disjoint_left.1 hdis h (Finset.mem_image_of_mem g hy)), h2 y hy]
    refine ⟨fun v => if v ∈ S.image f then a (Function.invFunOn f S v) else b (Function.invFunOn g D v), fun v hv => ?_, ?_⟩
    · rcases Finset.mem_union.1 hv with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        dsimp only; rw [e1 x hx]; exact ha x hx
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        dsimp only; rw [e2 x hx]; exact hb x hx
    · rw [Finset.sum_union hdis, Finset.sum_image hf, Finset.sum_image hg]
      congr 1
      · exact Finset.sum_congr rfl fun x hx => by dsimp only; rw [e1 x hx]
      · exact Finset.sum_congr rfl fun x hx => by dsimp only; rw [e2 x hx]

theorem gam_iff {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ (∀ a ∈ f, a ∈ aPos cs) ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  unfold gammaC; rw [Finset.mem_filter, Finset.mem_powerset]; rfl

section Bip
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the root of a bipartite place -/
noncomputable def rb (χ : Bicolouring cs) (x : ℤ × B) : B →₀ ℝ := ϱ (gT χ x.1) (simpleRoot x.2)

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω in
theorem rt_rb {x : ℤ × B} (hx : PB cs χ x) : rt cs (χ.prod true * χ.prod false) (wB cs χ ω) x = rb cs χ x := by
  unfold rt; rw [wB_xv cs χ hω hx]
  exact (F44.Bridge.xv_eq_iff cs χ _ _).1 rfl

theorem rb_inj {x y : ℤ × B} (h : x.1 = y.1) (e : rb cs χ x = rb cs χ y) : x = y := by
  unfold rb at e; rw [h] at e
  exact Prod.ext h (HXT190.simpleRoot_inj (F16.Glue.geometricRepresentation_apply_injective cs _ e))

include hM hω in
theorem per : Per cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order := by
  have hST := F84.Plugs.hST cs hM χ
  have hneg : ∀ v : B →₀ ℝ, xv χ (-ϱ (χ.prod true * χ.prod false) v) = -ϱ (χ.prod true * χ.prod false) (xv χ v) := fun v => by
    rw [← neg_one_smul ℝ (ϱ (χ.prod true * χ.prod false) v), F48.XApi.xv_smul cs χ, F44.Orth.xv_cox, neg_one_smul]
  have dk : ∀ x y, PB cs χ x → PB cs χ y → y.1 = x.1 + ((χ.order : ℤ) + 2) → rb cs χ y = -ϱ (χ.prod true * χ.prod false) (rb cs χ x) →
      Dk cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order x y := fun x y hx hy h1 h2 => by
    refine ⟨hx, hy, h1, ?_⟩
    rw [wB_xv cs χ hω hx, wB_xv cs χ hω hy]
    change xv χ (rb cs χ y) = _
    rw [h2, hneg]; rfl
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun x y hx hy h e => ?_, fun x hx => ?_⟩
  · have h : -ϱ (χ.prod true * χ.prod false) (rb cs χ x) ∈ HXT190.frameB cs χ (x.1 + ((χ.order : ℤ) + 2)) := by
      rw [HXT190.frameB_deck cs χ hST, map_neg, neg_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
      exact ⟨x.2, hx, rfl⟩
    obtain ⟨i, hi, e⟩ := h
    exact ⟨(x.1 + ((χ.order : ℤ) + 2), i), dk _ _ hx hi rfl e.symm⟩
  · have h : rb cs χ y ∈ HXT190.frameB cs χ ((y.1 - ((χ.order : ℤ) + 2)) + ((χ.order : ℤ) + 2)) := by
      rw [sub_add_cancel]; exact ⟨y.2, hy, rfl⟩
    rw [HXT190.frameB_deck cs χ hST] at h
    obtain ⟨i, hi, e⟩ := h
    refine ⟨(y.1 - ((χ.order : ℤ) + 2), i), dk _ _ hi hy (sub_add_cancel _ _).symm ?_⟩
    change _ = -ϱ (χ.prod true * χ.prod false) (ϱ (gT χ (y.1 - ((χ.order : ℤ) + 2))) (simpleRoot i))
    rw [← e, map_neg, neg_neg, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  · refine rb_inj cs χ h ?_
    rw [← rt_rb cs χ hω hx, ← rt_rb cs χ hω hy]; unfold rt; rw [e]
  · have hr : ∀ v, ϱ (gT χ x.1 * cs.simple x.2 * (gT χ x.1)⁻¹) v = v - (2 * F16.CoxeterMatrix.geometricForm M (rb cs χ x) v) • rb cs χ x := fun v => by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, map_sub, map_smul,
        ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
      congr 3
      rw [← F16.Glue.geometricForm_geometricRepresentation cs (gT χ x.1), ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]; rfl
    refine ⟨gT χ x.1 * cs.simple x.2 * (gT χ x.1)⁻¹, ?_, fun v hv => ?_⟩
    · have h1 : F16.CoxeterMatrix.geometricForm M (rb cs χ x) (wB cs χ ω x) = 1 / 2 := by
        unfold rb wB Z
        have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
        rw [map_smul, F16.Glue.geometricForm_geometricRepresentation, hω', ite_eq_left rfl, smul_eq_mul, mul_one]
      rw [hr, h1, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, ← rt_rb cs χ hω hx]
      unfold rt; abel
    · rw [rt_rb cs χ hω hx] at hv
      rw [hr, hv, mul_zero, zero_smul, sub_zero]

include hM in
theorem rb_lev {x : ℤ × B} (hx : PB cs χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : rb cs χ x ∈ aPos cs ∧ (levIdx χ (rb cs χ x) : ℤ) = x.1 := by
  have hST := F84.Plugs.hST cs hM χ
  obtain ⟨p, hp⟩ : ∃ p : ℕ, x.1 = p := ⟨x.1.toNat, by omega⟩
  have hl : rb cs χ x ∈ lev χ p := by rw [HXT190.lev_eq_frameB cs χ hST p (by omega), ← hp]; exact ⟨x.2, hx, rfl⟩
  exact ⟨(F44.OptApi.levelsL1_at cs hM χ).1 p (by omega) hl, by rw [HXT41.levIdx_eq cs hM χ (by omega) hl, hp]⟩

include hM in
theorem rb_surj {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ x : ℤ × B, PB cs χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1 ∧ rb cs χ x = a := by
  have hST := F84.Plugs.hST cs hM χ
  obtain ⟨h1, h2⟩ := HXT41.levIdx_spec cs hM χ ha
  rw [HXT190.lev_eq_frameB cs χ hST _ h1] at h2
  obtain ⟨i, hi, e⟩ := h2
  exact ⟨((levIdx χ a : ℤ), i), hi, by positivity, by show (levIdx χ a : ℤ) ≤ _; exact_mod_cast h1, e.symm⟩

/-- the clusters are the clusters of places in the window `[0, h + 1]` -/
theorem cl_lev {S : Finset (ℤ × B)} (hS : IsCl cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order 0 S) {x : ℤ × B} (hx : x ∈ S) :
    PB cs χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1 := by
  have := hS.pl x hx; exact ⟨this.1, this.2.1, by have := this.2.2; omega⟩

include hM in
theorem win_inj {x y : ℤ × B} (hx : PB cs χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1) (hy : PB cs χ y ∧ 0 ≤ y.1 ∧ y.1 ≤ χ.order + 1) (e : rb cs χ x = rb cs χ y) : x = y :=
  rb_inj cs χ (by rw [← (rb_lev cs χ hM hx.1 hx.2.1 hx.2.2).2, ← (rb_lev cs χ hM hy.1 hy.2.1 hy.2.2).2, e]) e

include hM hω in
theorem cl_fwd {S : Finset (ℤ × B)} (hS : IsCl cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order 0 S) : IsCluster χ (S.image (rb cs χ)) := by
  classical
  have hinj : Set.InjOn (rb cs χ) S := fun x hx y hy e => win_inj cs χ hM (cl_lev cs χ hS hx) (cl_lev cs χ hS hy) e
  have hmem : S.image (rb cs χ) ∈ gammaC χ := by
    refine (gam_iff χ _).2 ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      have := cl_lev cs χ hS hx
      exact (rb_lev cs χ hM this.1 this.2.1 this.2.2).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      have px := cl_lev cs χ hS hx
      have py := cl_lev cs χ hS hy
      obtain ⟨ax, lx⟩ := rb_lev cs χ hM px.1 px.2.1 px.2.2
      obtain ⟨ay, ly⟩ := rb_lev cs χ hM py.1 py.2.1 py.2.2
      have hxy : x ≠ y := fun e => hab (by rw [e])
      have hE : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, levIdx χ b < levIdx χ a → (Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M b (xv χ a) = 0) := HXT198.eulerCompat cs hM χ
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · have o := hS.orth x hx y hy hxy h.le
        rw [rt_rb cs χ hω px.1, wB_xv cs χ hω py.1] at o
        exact (F44.Bridge.compat_symm cs hM χ ay ax (Ne.symm hab)).1 ((hE _ ay _ ax (by omega)).2 o)
      · have e : levIdx χ (rb cs χ x) = levIdx χ (rb cs χ y) := by omega
        exact HXT90.compat_of_lev_adj cs hM χ (HXT41.levIdx_spec cs hM χ ax).1 e.ge (by omega) (HXT41.levIdx_spec cs hM χ ax).2 (HXT41.levIdx_spec cs hM χ ay).2 hab
      · have o := hS.orth y hy x hx hxy.symm h.le
        rw [rt_rb cs χ hω py.1, wB_xv cs χ hω px.1] at o
        exact (hE _ ax _ ay (by omega)).2 o
  refine ⟨hmem, fun D hD hsub => Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [Finset.card_image_of_injOn hinj, hS.card]
  exact (F60.gamma_pure cs χ D hD).1

include hM hω in
theorem cl_bwd {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) : ∃ S : Finset (ℤ × B), IsCl cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order 0 S ∧ S.image (rb cs χ) = C := by
  classical
  have hap : ∀ a ∈ C, a ∈ aPos cs := ((gam_iff χ C).1 hC.1).1
  have hs : ∀ a ∈ C, ∃ x : ℤ × B, PB cs χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1 ∧ rb cs χ x = a := fun a ha => rb_surj cs χ hM (hap a ha)
  haveI : Nonempty B := hM.1
  choose! p p1 p2 p3 p4 using hs
  have him : (C.image p).image (rb cs χ) = C := by
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rwa [p4 a ha]
    · intro ha; exact ⟨p a, Finset.mem_image_of_mem p ha, p4 a ha⟩
  refine ⟨C.image p, ⟨?_, fun x hx => ?_, fun x hx y hy hxy hle => ?_⟩, him⟩
  · rw [Finset.card_image_of_injOn fun a ha b hb e => by rw [← p4 a ha, ← p4 b hb, e]]
    exact F79.Base.clusterPure cs χ C hC
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨p1 a ha, p2 a ha, by have := p3 a ha; omega⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [rt_rb cs χ hω (p1 a ha), wB_xv cs χ hω (p1 b hb)]
    obtain ⟨ax, lx⟩ := rb_lev cs χ hM (p1 a ha) (p2 a ha) (p3 a ha)
    obtain ⟨ay, ly⟩ := rb_lev cs χ hM (p1 b hb) (p2 b hb) (p3 b hb)
    change F16.CoxeterMatrix.geometricForm M (rb cs χ (p a)) (xv χ (rb cs χ (p b))) = 0
    rw [form_symm]
    have h1 := HXT41.levIdx_spec cs hM χ ax
    have h2 := HXT41.levIdx_spec cs hM χ ay
    rw [p4 a ha] at h1 lx ⊢; rw [p4 b hb] at h2 ly ⊢
    exact F79.Base.pairwise cs hM χ C hC b a hb ha (fun e => hxy (by rw [e])) _ _ h2.1 (by omega) h2.2 h1.2

include hM hω in
theorem link_adj {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {x y : ℤ × B} (hx : PB cs χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1) (hy : PB cs χ y ∧ 0 ≤ y.1 ∧ y.1 ≤ χ.order + 1)
    (u u' : W) : mixedAdj cs χ ω k ⟨rb cs χ x, ϱ u (xv χ (rb cs χ x))⟩ ⟨rb cs χ y, ϱ u' (xv χ (rb cs χ y))⟩ ↔
      Link cs (χ.prod true * χ.prod false) (wB cs χ ω) χ.order x (ϱ u (wB cs χ ω x)) y (ϱ u' (wB cs χ ω y)) := by
  obtain ⟨ax, lx⟩ := rb_lev cs χ hM hx.1 hx.2.1 hx.2.2
  obtain ⟨ay, ly⟩ := rb_lev cs χ hM hy.1 hy.2.1 hy.2.2
  obtain ⟨h1, h2⟩ := FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk _ ax _ ay
  have h3 := h2 (ϱ u (xv χ (rb cs χ x))) (ϱ u' (xv χ (rb cs χ y))) ⟨_, rfl⟩ ⟨_, rfl⟩
  have ex : xv χ (rb cs χ x) = wB cs χ ω x := (wB_xv cs χ hω hx.1).symm
  have ey : xv χ (rb cs χ y) = wB cs χ ω y := (wB_xv cs χ hω hy.1).symm
  have t0 : FANLINK.time χ (rb cs χ x) 0 = x.1 := by unfold FANLINK.time; rw [lx]; ring
  have tn : ∀ n : ℤ, FANLINK.time χ (rb cs χ y) n = y.1 + n * ((χ.order : ℤ) + 2) := fun n => by unfold FANLINK.time; rw [ly]
  have l0 : ∀ v : B →₀ ℝ, FANLINK.lft χ 0 v = v := fun v => by unfold FANLINK.lft; rw [zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
  have key : ∀ m : ℤ, -1 ≤ y.1 + m * ((χ.order : ℤ) + 2) - x.1 → y.1 + m * ((χ.order : ℤ) + 2) - x.1 ≤ χ.order + 1 →
      (mixedAdj cs χ ω k ⟨rb cs χ x, ϱ u (xv χ (rb cs χ x))⟩ ⟨rb cs χ y, ϱ u' (xv χ (rb cs χ y))⟩ ↔
        ∃ g : W, ϱ g (wB cs χ ω x) = ϱ u (wB cs χ ω x) ∧ ϱ g (((-1 : ℝ) ^ m) • ϱ ((χ.prod true * χ.prod false) ^ m) (wB cs χ ω y)) = ((-1 : ℝ) ^ m) • ϱ u' (wB cs χ ω y)) := by
    intro m m1 m2
    have := h3 0 m (by rw [t0, tn]; exact m1) (by rw [t0, tn]; exact m2)
    rw [l0, zpow_zero, one_smul] at this
    rw [this, ex, ey]; rfl
  constructor
  · intro h
    obtain ⟨m, m1, m2⟩ := h1 0
    rw [t0, tn] at m1 m2
    exact ⟨m, m1, m2, (key m m1 m2).1 h⟩
  · rintro ⟨m, m1, m2, h⟩
    exact (key m m1 m2).2 h

theorem link_mul {γ : W} {w : ℤ × B → B →₀ ℝ} {n : ℕ} {x y : ℤ × B} {p q : B →₀ ℝ} (v : W) (h : Link cs γ w n x p y q) : Link cs γ w n x (ϱ v p) y (ϱ v q) := by
  obtain ⟨m, a1, a2, g, e1, e2⟩ := h
  exact ⟨m, a1, a2, v * g, by rw [F16.Glue.geometricRepresentation_mul_apply, e1], by rw [F16.Glue.geometricRepresentation_mul_apply, e2, map_smul]⟩

include hM hω in
theorem ray_pt {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {x : ℤ × B} (hx : PB cs χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1) (b : Bool) (u : W) :
    xiRay χ k ⟨b, ⟨rb cs χ x, ϱ u (xv χ (rb cs χ x))⟩⟩ = pt (Real.pi / ((χ.order : ℝ) + 2)) (x.1 + if b then 1 else 0) (ϱ u (wB cs χ ω x)) := by
  obtain ⟨ax, lx⟩ := rb_lev cs χ hM hx.1 hx.2.1 hx.2.2
  have hv : (((k (rb cs χ x)).val : ℕ) : ℤ) = x.1 := by
    rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk _ ax]
    unfold HXT41.kDec
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), lx]
  have hv' : ((k (rb cs χ x)).val : ℝ) = (x.1 : ℝ) := by exact_mod_cast hv
  unfold xiRay xiAngle pt
  dsimp only
  rw [hv', wB_xv cs χ hω hx.1]
  have e : Real.pi * ((x.1 : ℝ) + if b then 1 else 0) / ((χ.order : ℝ) + 2) = ((x.1 + if b then 1 else 0 : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) := by
    cases b <;> · push_cast; ring
  rw [e]; rfl

/-- the maximal cones of the doubled cluster fan -/
def Max (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {K | ∃ c ∈ facets (Xi cs χ ω k), K = HXT28.coneOf (xiRay χ k) c}

include hM hω in
theorem cone_eq {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {S D : Finset (ℤ × B)}
    (hS : IsCl cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order 0 S) (hD : IsCl cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order 0 D) (u u' : W) :
    HXT28.coneOf (xiRay χ k) ((S.image (rb cs χ)).image (fun a => (⟨false, ⟨a, ϱ u (xv χ a)⟩⟩ : XiVtx B)) ∪ (D.image (rb cs χ)).image (fun b => (⟨true, ⟨b, ϱ u' (xv χ b)⟩⟩ : XiVtx B))) =
      coneCD cs (wB cs χ ω) χ.order S u D u' := by
  haveI : Nonempty B := hM.1
  rw [Finset.image_image, Finset.image_image, cone_union (fun x hx y hy e => ?_) (fun x hx y hy e => ?_) (fun x _ y _ e => ?_)]
  · unfold coneCD
    ext z
    have e1 : ∀ a : ℤ × B → ℝ, ∑ x ∈ S, a x • xiRay χ k (((fun a => (⟨false, ⟨a, ϱ u (xv χ a)⟩⟩ : XiVtx B)) ∘ rb cs χ) x) = ∑ x ∈ S, a x • pt (Real.pi / ((χ.order : ℝ) + 2)) x.1 (ϱ u (wB cs χ ω x)) := fun a =>
      Finset.sum_congr rfl fun x hx => by
        rw [Function.comp_apply, ray_pt cs χ hM hω hk (cl_lev cs χ hS hx)]; simp
    have e2 : ∀ a : ℤ × B → ℝ, ∑ x ∈ D, a x • xiRay χ k (((fun a => (⟨true, ⟨a, ϱ u' (xv χ a)⟩⟩ : XiVtx B)) ∘ rb cs χ) x) = ∑ x ∈ D, a x • pt (Real.pi / ((χ.order : ℝ) + 2)) (x.1 + 1) (ϱ u' (wB cs χ ω x)) := fun a =>
      Finset.sum_congr rfl fun x hx => by
        rw [Function.comp_apply, ray_pt cs χ hM hω hk (cl_lev cs χ hD hx)]; simp
    simp only [Set.mem_ofPred_eq, e1, e2]
  · exact win_inj cs χ hM (cl_lev cs χ hS hx) (cl_lev cs χ hS hy) (congrArg (fun v : XiVtx B => v.vtx.root) e)
  · exact win_inj cs χ hM (cl_lev cs χ hD hx) (cl_lev cs χ hD hy) (congrArg (fun v : XiVtx B => v.vtx.root) e)
  · exact absurd (congrArg (fun v : XiVtx B => v.half) e) (by show ¬ (false = true); decide)

include hM hω in
/-- the doubled fan of the bipartite weights is the doubled cluster fan -/
theorem bip_fan {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) : FanW cs (χ.prod true * χ.prod false) (wB cs χ ω) (PB cs χ) χ.order 0 = Max cs χ ω k := by
  ext K
  constructor
  · rintro ⟨S, D, u, u', hS, hD, hl, rfl⟩
    refine ⟨_, (F79.mem_facets_xi_iff cs χ ω k _).2 ⟨S.image (rb cs χ), D.image (rb cs χ), cl_fwd cs χ hM hω hS, cl_fwd cs χ hM hω hD, u, u⁻¹ * u', ?_, rfl⟩, ?_⟩
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      have h := link_mul cs u⁻¹ (hl x hx y hy)
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, ← link_adj cs χ hM hω hk (cl_lev cs χ hS hx) (cl_lev cs χ hD hy)] at h
      rwa [F16.Glue.geometricRepresentation_one_apply] at h
    · rw [mul_inv_cancel_left, cone_eq cs χ hM hω hk hS hD]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨C, C', hC, hC', u, r, hadj, rfl⟩ := (F79.mem_facets_xi_iff cs χ ω k _).1 hc
    obtain ⟨S, hS, rfl⟩ := cl_bwd cs χ hM hω hC
    obtain ⟨D, hD, rfl⟩ := cl_bwd cs χ hM hω hC'
    refine ⟨S, D, u, u * r, hS, hD, fun x hx y hy => ?_, cone_eq cs χ hM hω hk hS hD u (u * r)⟩
    have h := hadj _ (Finset.mem_image_of_mem (rb cs χ) hx) _ (Finset.mem_image_of_mem (rb cs χ) hy)
    have e : xv χ (rb cs χ x) = ϱ 1 (xv χ (rb cs χ x)) := (F16.Glue.geometricRepresentation_one_apply cs _).symm
    rw [e, link_adj cs χ hM hω hk (cl_lev cs χ hS hx) (cl_lev cs χ hD hy)] at h
    have h := link_mul cs u h
    rwa [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, mul_one] at h

end Bip

end FTACY

namespace FTACY

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-! ## 1. A potential on a forest -/

section Pot
variable {T : Type} {G : SimpleGraph T}

/-- the sum of the values of the steps of a walk -/
def wsum (e : T → T → ℤ) : ∀ {u v : T}, G.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => e u v + wsum e p

theorem wsum_append (e : T → T → ℤ) : ∀ {u v w : T} (p : G.Walk u v) (q : G.Walk v w), wsum e (p.append q) = wsum e p + wsum e q
  | _, _, _, .nil, q => by simp [wsum]
  | _, _, _, .cons h p, q => by simp only [SimpleGraph.Walk.cons_append, wsum, wsum_append e p q, add_assoc]

theorem potential (hG : G.IsAcyclic) (hc : G.Preconnected) (r : T) (e : T → T → ℤ) (he : ∀ i j, G.Adj i j → e j i = -e i j) : ∃ ξ : T → ℤ, ∀ i j, G.Adj i j → ξ j = ξ i + e i j := by
  classical
  have hp : ∀ i, ∃ p : G.Walk r i, p.IsPath := fun i => ⟨(hc r i).some.toPath.1, (hc r i).some.toPath.2⟩
  choose p hp using hp
  have uq : ∀ {u v : T} (a b : G.Walk u v), a.IsPath → b.IsPath → a = b := fun a b ha hb => congrArg Subtype.val (hG.path_unique ⟨a, ha⟩ ⟨b, hb⟩)
  refine ⟨fun i => wsum e (p i), fun i j hij => ?_⟩
  by_cases h : j ∈ (p i).support
  · have h1 := (hp i).takeUntil h
    have h2 := (hp i).dropUntil h
    have e1 := uq _ _ h1 (hp j)
    have e2 := uq _ (SimpleGraph.Walk.cons hij.symm .nil) h2 (by simp [hij.ne.symm])
    have e3 := congrArg (wsum e) ((p i).take_spec h)
    rw [wsum_append, e1, e2] at e3
    simp only [wsum] at e3
    have := he i j hij
    show wsum e (p j) = wsum e (p i) + e i j
    linarith
  · have h1 : ((p i).concat hij).IsPath := (hp i).concat h hij
    have e1 := uq _ _ h1 (hp j)
    show wsum e (p j) = wsum e (p i) + e i j
    rw [← e1, SimpleGraph.Walk.concat_eq_append, wsum_append]; simp [wsum]

end Pot

section Acy
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

include cs hM in
theorem height_exists {l : List B} (hall : ∀ i, i ∈ l) (hnd : l.Nodup) : ∃ ξ, HeightOf M l ξ := by
  obtain ⟨r⟩ := hM.1
  obtain ⟨ξ, hξ⟩ := potential (F28.Glue.coxeterGraph_isAcyclic cs) hM.2.preconnected r (fun i j => if l.idxOf i < l.idxOf j then 1 else -1) (fun i j hij => by
    have hne : l.idxOf i ≠ l.idxOf j := fun e => hij.ne ((List.idxOf_inj (hall i)).1 e)
    by_cases h : l.idxOf i < l.idxOf j
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]; norm_num)
  refine ⟨ξ, List.pairwise_iff_getElem.2 fun a b ha hb hab hij => ?_⟩
  rw [hξ _ _ hij, hnd.idxOf_getElem, hnd.idxOf_getElem, ite_eq_left hab]

theorem adj_colour {i j : B} (hj : (coxeterGraph M).Adj i j) : χ.colour j ≠ χ.colour i := by
  intro e
  have hcm := χ.comm i j e.symm
  have hp : (cs.simple i * cs.simple j) ^ 2 = 1 := by rw [hcm.mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have h3 := orderOf_dvd_of_pow_eq_one hp
  rw [F16.Glue.orderOf_simple_mul_simple] at h3
  have h4 : M i j ≠ 1 := M.off_diagonal i j hj.ne
  have h5 : M i j ≠ 0 := by intro h0; rw [h0] at h3; norm_num at h3
  have h6 := Nat.le_of_dvd (by norm_num) h3
  have hA : i ≠ j ∧ (M i j ≠ 2 ∨ M j i ≠ 2) := hj
  rcases hA.2 with h | h
  · omega
  · rw [M.symmetric] at h; omega

theorem height_adj {l : List B} (hall : ∀ i, i ∈ l) {ξ : B → ℤ} (hl : HeightOf M l ξ) {i j : B} (hij : (coxeterGraph M).Adj i j) : ξ j = ξ i + 1 ∨ ξ i = ξ j + 1 := by
  obtain ⟨l1, l2, e⟩ := List.append_of_mem (hall i)
  unfold HeightOf at hl
  subst e
  rw [List.pairwise_append, List.pairwise_cons] at hl
  rcases List.mem_append.1 (hall j) with h | h
  · exact Or.inr (hl.2.2 j h i List.mem_cons_self hij.symm)
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hij.ne
    · exact Or.inl (hl.2.1.1 j h hij)

include hM in
/-- the parity of a height function is one of the two colourings -/
theorem parity {l : List B} (hall : ∀ i, i ∈ l) {ξ : B → ℤ} (hl : HeightOf M l ξ) : Par cs χ ξ ∨ Par cs χ fun i => ξ i + 1 := by
  obtain ⟨r⟩ := hM.1
  have key : ∀ {i j : B} (p : (coxeterGraph M).Walk i j), (χ.colour i = decide (ξ i % 2 = 1) ↔ χ.colour j = decide (ξ j % 2 = 1)) := by
    intro i j p
    induction p with
    | nil => rfl
    | cons h p ih =>
      rw [← ih]
      have h1 := adj_colour cs χ h
      have h2 := height_adj hall hl h
      revert h1
      rename_i u v w
      have h3 : decide (ξ v % 2 = 1) = !decide (ξ u % 2 = 1) := by
        by_cases h4 : ξ u % 2 = 1
        · rw [decide_eq_true h4, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false h4, decide_eq_true (by omega)]; rfl
      rw [h3]
      cases χ.colour u <;> cases χ.colour v <;> cases decide (ξ u % 2 = 1) <;> decide
  by_cases h : χ.colour r = decide (ξ r % 2 = 1)
  · exact Or.inl fun i => (key (hM.2.preconnected r i).some).1 h
  · refine Or.inr fun i => ?_
    have h1 : ¬ χ.colour i = decide (ξ i % 2 = 1) := fun hh => h ((key (hM.2.preconnected r i).some).2 hh)
    have h3 : decide ((ξ i + 1) % 2 = 1) = !decide (ξ i % 2 = 1) := by
      by_cases h4 : ξ i % 2 = 1
      · rw [decide_eq_true h4, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h4, decide_eq_true (by omega)]; rfl
    show χ.colour i = _
    rw [h3]; revert h1
    cases χ.colour i <;> cases decide (ξ i % 2 = 1) <;> decide

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

theorem PO_PB {ξ : B → ℤ} (hp : Par cs χ ξ) : PO ξ = PB cs χ := by
  funext x; apply propext
  unfold PO PB; rw [hp x.2, decide_eq_decide]; omega

include hM hω in
/-- the case where the parity of `ξ` is the colouring: one element of the group moves the places to the bipartite places -/
theorem par_case {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {l : List B} (hall : ∀ i, i ∈ l) (hnd : l.Nodup) {ξ : B → ℤ} (hl : HeightOf M l ξ)
    (hp : Par cs χ ξ) (s : ℤ) : FanW cs (l.map cs.simple).prod (wO cs (l.map cs.simple).prod ξ ω) (PO ξ) χ.order s = Max cs χ ω k := by
  haveI := hM.1
  obtain ⟨g, hc, hg⟩ := cox_conj cs hω χ hall hnd hl hp
  rw [← bip_fan cs χ hM hω hk, cut_inv cs (per cs χ hM hω) 0 s, ← PO_PB cs χ hp]
  refine (gauge cs (g := g) (by rw [hc]; group) fun x hx => ?_).symm
  obtain ⟨m, hm⟩ := hx
  have h := hg x.2 m
  unfold wB wO
  rw [map_smul, show (x.1 - ξ x.2) / 2 = m by omega, ← h, show ξ x.2 + 2 * m = x.1 by omega]

/-- one step of the time -/
theorem height_shift {c : W} {ξ : B → ℤ} {n : ℕ} {s : ℤ} {K : Set ((B →₀ ℝ) × (B →₀ ℝ))} (hK : K ∈ FanW cs c (wO cs c ξ ω) (PO ξ) n s) :
    rot (Real.pi / ((n : ℝ) + 2)) '' K ∈ FanW cs c (wO cs c (fun i => ξ i + 1) ω) (PO fun i => ξ i + 1) n (s + 1) := by
  refine shift_one cs ?_
  have e1 : (fun x : ℤ × B => wO cs c (fun i => ξ i + 1) ω (x.1 + 1, x.2)) = wO cs c ξ ω := by
    funext x; unfold wO; dsimp only; rw [add_sub_add_right_eq_sub]
  have e2 : (fun x : ℤ × B => PO (fun i => ξ i + 1) (x.1 + 1, x.2)) = PO ξ := by
    funext x; unfold PO; dsimp only; rw [add_sub_add_right_eq_sub]
  rw [e1, e2]; exact hK

/-- two steps of the time are the element `c⁻¹` -/
theorem height_two (c : W) (ξ : B → ℤ) (n : ℕ) (s : ℤ) : FanW cs c (wO cs c (fun i => ξ i + 1 + 1) ω) (PO fun i => ξ i + 1 + 1) n s = FanW cs c (wO cs c ξ ω) (PO ξ) n s := by
  have e2 : PO (fun i => ξ i + 1 + 1) = PO ξ := by
    funext x; apply propext; unfold PO; dsimp only; omega
  rw [e2]
  refine gauge cs (g := c⁻¹) (by group) fun x hx => ?_
  obtain ⟨m, hm⟩ := hx
  unfold wO
  rw [map_smul, ← F16.Glue.geometricRepresentation_mul_apply, show (x.1 - (ξ x.2 + 1 + 1)) / 2 = -1 + m by omega, show (x.1 - ξ x.2) / 2 = m by omega, zpow_add, zpow_neg_one]

include hM hω in
/-- the multiplication by `ζ` permutes the maximal cones -/
theorem max_rot {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) :
    Function.Injective (fun K : Set ((B →₀ ℝ) × (B →₀ ℝ)) => rot (Real.pi / ((χ.order : ℝ) + 2)) '' K) ∧
      (fun K : Set ((B →₀ ℝ) × (B →₀ ℝ)) => rot (Real.pi / ((χ.order : ℝ) + 2)) '' K) '' Max cs χ ω k = Max cs χ ω k := by
  classical
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hXi : ∀ {f}, f ∈ xiFacets cs χ ω k → f ∈ Xi cs χ ω k := fun h => by rw [← hfx] at h; exact (Finset.mem_filter.1 h).1
  have hcard : ∀ {f}, f ∈ xiFacets cs χ ω k → f.card = 2 * Fintype.card B := fun h => ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.1.1 _ (by rw [hfx]; exact h)
  have hdown : ∀ c ∈ Xi cs χ ω k, ∀ d ⊆ c, d ∈ Xi cs χ ω k := fun c hc d hd => by
    unfold Xi at hc ⊢
    obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
    exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_powerset.2 (hd.trans (Finset.mem_powerset.1 hcf))⟩
  have hinj : ∀ v v' : XiVtx B, {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → xiRay χ k v = xiRay χ k v' → v = v' := by
    intro v v' hv hv' e
    by_contra hne
    have h := ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.2.2.1.2 v v' (F74.Def.mem_verts_of_mem_Xi cs χ ω k hv (Finset.mem_singleton_self v))
      (F74.Def.mem_verts_of_mem_Xi cs χ ω k hv' (Finset.mem_singleton_self v')) hne 1 one_pos
    exact h (by rw [one_smul]; exact e)
  have hzr : ∀ z, rot (Real.pi / ((χ.order : ℝ) + 2)) z = FANZETA.zmul χ z := fun z => rfl
  have hZi : Function.Injective (rot (Real.pi / ((χ.order : ℝ) + 2)) : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) := by
    obtain ⟨Z, hZi, hZ⟩ := FTACY.zmul_lin cs χ
    intro a b e
    exact hZi (by rw [hZ, hZ, ← hzr, ← hzr, e])
  have hray : ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → xiRay χ k (FANZETA.Zv χ v) = rot (Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k v) := by
    intro v hv
    have h := F74.Def.mem_verts_of_mem_Xi cs χ ω k hv (Finset.mem_singleton_self v)
    rw [hzr]
    obtain ⟨b, v⟩ := v
    cases b
    · exact FANZETA.ray_true χ k v
    · exact FANZETA.ray_R0 cs χ k hk h
  have hvx : ∀ {c}, c ∈ xiFacets cs χ ω k → ∀ v ∈ c, {v} ∈ Xi cs χ ω k := fun hc v hv => hdown _ (hXi hc) _ (Finset.singleton_subset_iff.2 hv)
  have hZinj : ∀ v v' : XiVtx B, {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → FANZETA.Zv χ v = FANZETA.Zv χ v' → v = v' := by
    intro v v' hv hv' e
    exact hinj v v' hv hv' (hZi ((hray v hv).symm.trans ((congrArg (xiRay χ k) e).trans (hray v' hv'))))
  have hmap : ∀ c ∈ xiFacets cs χ ω k, c.image (FANZETA.Zv χ) ∈ xiFacets cs χ ω k := by
    intro c hc
    have h1 := FANZETA.Xi_zeta cs hM χ hω k hk (hXi hc)
    obtain ⟨d, hd, hcd⟩ : ∃ d ∈ xiFacets cs χ ω k, c.image (FANZETA.Zv χ) ⊆ d := by
      unfold Xi at h1
      obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.1 h1
      exact ⟨d, hd, Finset.mem_powerset.1 h⟩
    have h4 : (c.image (FANZETA.Zv χ)).card = d.card := by
      rw [Finset.card_image_of_injOn fun x hx y hy e => hZinj x y (hvx hc x hx) (hvx hc y hy) e, hcard hc, hcard hd]
    rw [Finset.eq_of_subset_of_card_le hcd h4.ge]; exact hd
  have hI : Function.Injective (fun K : Set ((B →₀ ℝ) × (B →₀ ℝ)) => rot (Real.pi / ((χ.order : ℝ) + 2)) '' K) := Set.image_injective.2 hZi
  refine ⟨hI, ?_⟩
  have hfin : (Max cs χ ω k).Finite := by
    refine ((facets (Xi cs χ ω k)).finite_toSet.image fun c => HXT28.coneOf (xiRay χ k) c).subset ?_
    rintro K ⟨c, hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_image_of_injective _ hI]) hfin
  rintro _ ⟨K, ⟨c, hc, rfl⟩, rfl⟩
  rw [hfx] at hc
  refine ⟨c.image (FANZETA.Zv χ), by rw [hfx]; exact hmap c hc, ?_⟩
  haveI := hM.1
  have hci : Set.InjOn (FANZETA.Zv χ) c := fun x hx y hy e => hZinj x y (hvx hc x hx) (hvx hc y hy) e
  dsimp only
  unfold HXT28.coneOf
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    by_cases hE : c.Nonempty
    · haveI : Nonempty (XiVtx B) := ⟨hE.choose⟩
      have hi : ∀ x ∈ c, Function.invFunOn (FANZETA.Zv χ) c (FANZETA.Zv χ x) = x := fun x hx => hci.leftInvOn_invFunOn hx
      refine ⟨fun y => a (Function.invFunOn (FANZETA.Zv χ) c y), fun y hy => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        dsimp only; rw [hi x hx]; exact ha x hx
      · rw [Finset.sum_image hci, map_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        dsimp only; rw [hi x hx, map_smul, hray x (hvx hc x hx)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hE; subst hE; exact ⟨fun _ => 0, by simp, by simp⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨_, ⟨fun x => b (FANZETA.Zv χ x), fun x hx => hb _ (Finset.mem_image_of_mem _ hx), rfl⟩, ?_⟩
    rw [Finset.sum_image hci, map_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [map_smul, hray x (hvx hc x hx)]

include hM hω in

theorem acy_fan {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {l : List B} (hall : ∀ i, i ∈ l) (hnd : l.Nodup) {ξ : B → ℤ} (hl : HeightOf M l ξ) (s : ℤ) :
    FanW cs (l.map cs.simple).prod (wO cs (l.map cs.simple).prod ξ ω) (PO ξ) χ.order s = Max cs χ ω k := by
  rcases parity cs χ hM hall hl with hp | hp
  · exact par_case cs χ hM hω hk hall hnd hl hp s
  · have hl' : HeightOf M l fun i => ξ i + 1 := hl.imp fun h hij => by dsimp only; rw [h hij]
    obtain ⟨r1, r2⟩ := max_rot cs χ hM hω hk
    ext K
    constructor
    · intro hK
      have h1 := height_shift cs hK
      rw [par_case cs χ hM hω hk hall hnd hl' hp, ← r2] at h1
      obtain ⟨K0, hK0, e⟩ := h1
      rwa [← r1 e]
    · intro hK
      rw [← r2] at hK
      obtain ⟨K0, hK0, rfl⟩ := hK
      rw [← par_case cs χ hM hω hk hall hnd hl' hp (s - 1)] at hK0
      have h1 := height_shift cs hK0
      rwa [height_two, sub_add_cancel] at h1

end Acy

end FTACY

namespace FTACY

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem unitProof_FTACY : UNIT_FTACY := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk l hall hnd
  haveI := hM.1
  refine ⟨height_exists cs hM hall hnd, fun ξ hl => ⟨fun s => acy_fan cs χ hM hω hk hall hnd hl s, ?_⟩⟩
  have base : ∀ ξ : B → ℤ, HeightOf M l ξ → Par cs χ ξ → ∃ g : W, (l.map cs.simple).prod = g * (χ.prod true * χ.prod false) * g⁻¹ ∧
      ∀ x, PO ξ x → PB cs χ x ∧ wO cs (l.map cs.simple).prod ξ ω x = F16.CoxeterSystem.geometricRepresentation cs g (wB cs χ ω x) := by
    intro ξ hl hp
    obtain ⟨g, hc, hg⟩ := cox_conj cs hω χ hall hnd hl hp
    refine ⟨g⁻¹, by rw [inv_inv, hc], fun x hx => ⟨by rw [← PO_PB cs χ hp]; exact hx, ?_⟩⟩
    obtain ⟨m, hm⟩ := hx
    have h := hg x.2 m
    unfold wB wO
    rw [map_smul, show (x.1 - ξ x.2) / 2 = m by omega, show x.1 = ξ x.2 + 2 * m by omega, h, F16.Glue.geometricRepresentation_inv_apply_apply]
  rcases parity cs χ hM hall hl with hp | hp
  · obtain ⟨g, h1, h2⟩ := base ξ hl hp
    exact ⟨g, 0, Or.inl rfl, h1, fun x hx => by rw [add_zero]; exact h2 x hx⟩
  · obtain ⟨g, h1, h2⟩ := base (fun i => ξ i + 1) (hl.imp fun h hij => by dsimp only; rw [h hij]) hp
    refine ⟨g, 1, Or.inr rfl, h1, fun x hx => ?_⟩
    have h3 := h2 (x.1 + 1, x.2) (by unfold PO at hx ⊢; dsimp only; omega)
    refine ⟨h3.1, ?_⟩
    rw [← h3.2]; unfold wO; rw [add_sub_add_right_eq_sub]

end FTACY
