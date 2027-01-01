/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrest
public import Library.Steps.Fantwo
public import Library.Steps.Fanjoin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace LASTLETTER

open F1 F16 F74
open FANPLACE (ip Fs Pl dd ll Fam)
open FANCHAR (Lists lft time IsWindow)
open FANCONE (Lif)
open FANTWO (yG)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a place `x` of the window that is not in `A` and is compatible with every place of `A`. -/
def Letter (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (A : Finset (ℤ × B)) (x : ℤ × B) : Prop :=
  Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1 ∧ x ∉ A ∧
    ∀ a ∈ A, (x.1 ≤ a.1 → ip M (dd χ x) (ll χ ω a) = 0) ∧ (a.1 ≤ x.1 → ip M (dd χ a) (ll χ ω x) = 0)

/-- `p` is the orthogonal projection of `l_x` to `V₀`, the space of the vectors that are orthogonal to `l_a` for all `a ∈ A`. -/
def IsProj (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (A : Finset (ℤ × B)) (x : ℤ × B) (p : B →₀ ℝ) : Prop :=
  (∀ a ∈ A, ip M p (ll χ ω a) = 0) ∧ ll χ ω x - p ∈ Submodule.span ℝ (ll χ ω '' (A : Set (ℤ × B)))

/-- some `g` in the pointwise stabilizer `P` of `{l_a : a ∈ A}` maps the projection of `l_x` to the projection of `l_x'`. -/
def SameType (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (A : Finset (ℤ × B)) (x x' : ℤ × B) : Prop :=
  ∃ (g : W) (p p' : B →₀ ℝ), (∀ a ∈ A, F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω a) = ll χ ω a) ∧ IsProj χ ω A x p ∧ IsProj χ ω A x' p' ∧
    F16.CoxeterSystem.geometricRepresentation cs g p = p'

/-- a letter such that no letter of the same type has a larger time. -/
def IsLast (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (A : Finset (ℤ × B)) (x : ℤ × B) : Prop :=
  Letter χ ω s A x ∧ ∀ x', Letter χ ω s A x' → SameType χ ω A x x' → x'.1 ≤ x.1

/-- `a` lists the cluster `C = A₀ + C₁`: the places of `A₀` and the last letters are exactly the lifts in the window `[s, s+h+1]` of the labels `a i`. -/
def ListsLast (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (A : Finset (ℤ × B)) (a : B → B →₀ ℝ) : Prop :=
  Lists χ a ∧ ∀ x, (x ∈ A ∨ IsLast χ ω s A x) ↔ (Lif χ a x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1)

end Defs

/-- `A` is a set of pairwise compatible places in the window `[s, s+h+1]` (different places of a window have different labels). For each letter `x` there is
exactly one last letter of the type of `x`; and `A` with the last letters is the set of the lifts in the window of the labels of a cluster `C`. -/
def LONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (A : Finset (ℤ × B)), Fam χ ω s A →
      (∀ x, Letter χ ω s A x → ∃! c, IsLast χ ω s A c ∧ SameType χ ω A x c) ∧ ∃ a, ListsLast χ ω s A a

/-- Each letter at the time `s + h` is a last letter. -/
def LTWO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (A : Finset (ℤ × B)), Fam χ ω s A →
      ∀ x, Letter χ ω s A x → x.1 = s + χ.order → IsLast χ ω s A x

/-- For each place `b` of the window (the lift number `m` of the label `a' j` of a cluster `D`) there is a set
`S` of letters such that a root `β` that is orthogonal to `l_x`, `x ∈ A₀`, is orthogonal to `y^s_C(b)` if and only if it is orthogonal to `l_x` for all `x ∈ S`.
(`yG` is `y^s_C(b)` in the frame that is moved by `c_0`; the vectors of the text are its images under `c_0`.) -/
def RCUT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (A : Finset (ℤ × B)), Fam χ ω s A → ∀ a, ListsLast χ ω s A a →
      ∀ (a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a' → IsWindow χ a a' G → ∀ (j : B) (m : ℤ), s ≤ time χ (a' j) m → time χ (a' j) m ≤ s + χ.order + 1 →
        ∃ S : Finset (ℤ × B), (∀ x ∈ S, Letter χ ω s A x) ∧ ∀ β ∈ roots cs, (∀ x ∈ A, ip M β (ll χ ω x) = 0) →
          (ip M β (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (yG χ a a' G s j m)) = 0 ↔ ∀ x ∈ S, ip M β (ll χ ω x) = 0)

def UNIT_LASTLETTER : Prop := LONE ∧ LTWO ∧ RCUT

end LASTLETTER

namespace LASTLETTER

open F1 F16 F74 FANPLACE FANCONE FANWEIGHT
open FANCHAR (Lists lft time IsWindow num)
open FANTWO (yG)

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-! ### Roots and chambers -/

theorem vexp (v : B →₀ ℝ) : v = ∑ j, v j • (simpleRoot j : B →₀ ℝ) := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  exact Finset.sum_congr rfl fun j _ => by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem gf_exp (v w : B →₀ ℝ) : gf v w = ∑ j, v j * gf (simpleRoot j) w := by
  conv_lhs => rw [vexp v]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem inv_ap (g : W) (v : B →₀ ℝ) : ρ g⁻¹ (ρ g v) = v := F16.Glue.geometricRepresentation_inv_apply_apply cs g v
theorem ap_inv (g : W) (v : B →₀ ℝ) : ρ g (ρ g⁻¹ v) = v := F16.Glue.geometricRepresentation_apply_inv_apply cs g v

theorem ip_adj (g : W) (u v : B →₀ ℝ) : ip M (ρ g⁻¹ u) v = ip M u (ρ g v) := by
  rw [← ip_rep cs g, ap_inv]
theorem ip_adj' (g : W) (u v : B →₀ ℝ) : ip M (ρ g u) v = ip M u (ρ g⁻¹ v) := by
  rw [← ip_rep cs g u, ap_inv]

theorem ip_add' (u v v' : B →₀ ℝ) : ip M u (v + v') = ip M u v + ip M u v' := by rw [ip_symm, ip_add, ip_symm, ip_symm v']
theorem ip_sub' (u v v' : B →₀ ℝ) : ip M u (v - v') = ip M u v - ip M u v' := by rw [ip_symm, ip_sub, ip_symm, ip_symm v']
theorem ip_smul_r (r : ℝ) (u v : B →₀ ℝ) : ip M u (r • v) = r * ip M u v := by rw [ip_symm, ip_smul, ip_symm]
theorem ip_sum' {ι : Type*} (S : Finset ι) (f : ι → B →₀ ℝ) (u : B →₀ ℝ) : ip M u (∑ i ∈ S, f i) = ∑ i ∈ S, ip M u (f i) := by
  rw [ip_symm, ip_sum]; exact Finset.sum_congr rfl fun i _ => ip_symm _ _
theorem ip_zero (u : B →₀ ℝ) : ip M u 0 = 0 := by unfold ip; simp
theorem ip_zero' (u : B →₀ ℝ) : ip M 0 u = 0 := by unfold ip; simp

include cs in
theorem ip_self {v : B →₀ ℝ} (h : ip M v v = 0) : v = 0 := by
  by_contra hne
  have := F16.Glue.geometricForm_pos cs v hne
  unfold ip at h; linarith

include hω in
/-- the coordinates in the simple roots -/
theorem ip_om (v : B →₀ ℝ) (i : B) : ip M v ((1 / 2 : ℝ) • ω i) = v i := by
  unfold ip
  rw [map_smul, smul_eq_mul, gf_exp, Finset.sum_congr rfl fun j _ => by rw [hω i j]]
  simp

theorem ip_root {β : B →₀ ℝ} (h : β ∈ roots cs) : ip M β β = 2 := by
  obtain ⟨w, i, rfl⟩ := h
  rw [ip_rep]; unfold ip; rw [F16.Glue.geometricForm_simpleRoot_self]; norm_num

include cs in
theorem ip_al (i : B) : ip M (simpleRoot i) (simpleRoot i) = 2 := ip_root cs (F16.Glue.simpleRoot_mem_roots cs i)

theorem root_dich {β : B →₀ ℝ} (h : β ∈ roots cs) : IsNonneg β ∨ IsNonneg (-β) := by
  rcases (F9.Glue.root_nonneg_or_nonpos cs β h).1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr fun i => by have := h1 i; rw [Finsupp.neg_apply]; linarith

theorem root_not_both {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : IsNonneg β) (h2 : IsNonneg (-β)) : False := by
  refine F16.Glue.root_ne_zero cs h (Finsupp.ext fun i => ?_)
  have a := h1 i; have b := h2 i
  rw [Finsupp.neg_apply] at b
  rw [Finsupp.zero_apply]; linarith

theorem neg_root {β : B →₀ ℝ} (h : β ∈ roots cs) : -β ∈ roots cs := (F16.Glue.neg_mem_roots_iff cs β).2 h

/-- a nonnegative root that is a multiple of a simple root is the simple root -/
theorem root_simple {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : IsNonneg β) {i : B} (h2 : ∀ j, j ≠ i → β j = 0) : β = simpleRoot i := by
  have e : β = β i • (simpleRoot i : B →₀ ℝ) := by
    conv_lhs => rw [vexp β]
    exact Finset.sum_eq_single i (fun j _ hj => by rw [h2 j hj, zero_smul]) (fun h => absurd (Finset.mem_univ i) h)
  have h3 := ip_root cs h
  rw [e, ip_smul, ip_smul_r, ip_al cs] at h3
  have h4 : β i = 1 := by nlinarith [h1 i]
  rw [e, h4, one_smul]

theorem simple_ap (i : B) (v : B →₀ ℝ) : ρ (cs.simple i) v = v - ip M (simpleRoot i) v • simpleRoot i := by
  rw [F16.Glue.geometricRepresentation_simple_apply]; rfl

/-- a simple reflection permutes the other positive roots -/
theorem simple_flip {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : IsNonneg β) {i : B} (h2 : β ≠ simpleRoot i) : IsNonneg (ρ (cs.simple i) β) := by
  rcases root_dich cs (F16.Glue.geometricRepresentation_mem_roots cs (cs.simple i) h) with h3 | h3
  · exact h3
  · exfalso
    refine h2 (root_simple cs h h1 fun j hj => ?_)
    have h4 := h3 j
    rw [simple_ap, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.smul_apply] at h4
    have h5 : (simpleRoot i : B →₀ ℝ) j = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne hj
    rw [h5, smul_zero, sub_zero] at h4
    linarith [h1 j]

/-- the vector `β` is positive at the chamber of `w` -/
def Ps (w : W) (β : B →₀ ℝ) : Prop := IsNonneg (ρ w⁻¹ β)

theorem ps_dich (w : W) {β : B →₀ ℝ} (h : β ∈ roots cs) : Ps cs w β ∨ Ps cs w (-β) := by
  unfold Ps; rw [map_neg]
  exact root_dich cs (F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ h)

theorem ps_not_both (w : W) {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : Ps cs w β) (h2 : Ps cs w (-β)) : False := by
  unfold Ps at h1 h2; rw [map_neg] at h2
  exact root_not_both cs (F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ h) h1 h2

theorem inv_step (w : W) (i : B) (v : B →₀ ℝ) : ρ (w * cs.simple i)⁻¹ v = ρ (cs.simple i) (ρ w⁻¹ v) := by
  rw [mul_inv_rev, cs.inv_simple, mulA]

theorem ps_step {w : W} {i : B} {β : B →₀ ℝ} (h : β ∈ roots cs) (h1 : Ps cs w β) (h2 : β ≠ ρ w (simpleRoot i)) : Ps cs (w * cs.simple i) β := by
  unfold Ps; rw [inv_step]
  exact simple_flip cs (F16.Glue.geometricRepresentation_mem_roots cs w⁻¹ h) h1 fun e => h2 (by rw [← e, ap_inv])

/-- a reflection of a positive root by the wall between two chambers -/
theorem ps_refl {w : W} {i : B} {β : B →₀ ℝ} (h1 : Ps cs w β) : Ps cs (w * cs.simple i) (ρ (w * cs.simple i * w⁻¹) β) := by
  unfold Ps at h1 ⊢
  rw [← mulA, show (w * cs.simple i)⁻¹ * (w * cs.simple i * w⁻¹) = w⁻¹ by group]; exact h1

theorem refl_ap (w : W) (i : B) (v : B →₀ ℝ) : ρ (w * cs.simple i * w⁻¹) v = v - ip M (ρ w (simpleRoot i)) v • ρ w (simpleRoot i) :=
  F16.Glue.geometricRepresentation_conj_apply cs w i v

/-- a point `x` of the span of a finite set with the same orthogonal roots -/
theorem generic (S : Finset (B →₀ ℝ)) : ∃ x ∈ Submodule.span ℝ (S : Set (B →₀ ℝ)), ∀ β ∈ roots cs, ip M β x = 0 → ∀ v ∈ S, ip M β v = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, fun β _ _ v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v S _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    have hf : (roots cs).Finite := by
      have : roots cs ⊆ Set.range fun p : W × B => ρ p.1 (simpleRoot p.2) := by rintro β ⟨w, i, e⟩; exact ⟨(w, i), e⟩
      exact (Set.finite_range _).subset this
    obtain ⟨t, ht⟩ := (hf.image fun β => -ip M β x / ip M β v).exists_notMem
    refine ⟨x + t • v, Submodule.add_mem _ (Submodule.span_mono (by simp) hx) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), fun β hβ h0 => ?_⟩
    rw [ip_add', ip_smul_r] at h0
    have h1 : ip M β v = 0 := by
      by_contra hne
      exact ht ⟨β, hβ, by simp only; rw [div_eq_iff hne]; linarith⟩
    rw [h1, mul_zero, add_zero] at h0
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact h1
    · exact h β hβ h0 u hu

theorem move_nonneg {lam : B →₀ ℝ} (h : ∀ i, gf (simpleRoot i) lam ≤ 0) : ∀ (n : ℕ) (g : W), cs.length g = n → IsNonneg (ρ g lam - lam) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg
    by_cases h1 : g = 1
    · intro i; rw [h1, F16.Glue.geometricRepresentation_one_apply, sub_self]; simp
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
    have hlt : cs.length (g * cs.simple i) < cs.length g := hi
    have e : g = g * cs.simple i * cs.simple i := by rw [cs.simple_mul_simple_cancel_right]
    have h2 := ih _ (hg ▸ hlt) (g * cs.simple i) rfl
    have h3 := F16.Glue.nonneg_of_length_lt cs (g * cs.simple i) i (by rw [← e]; exact hlt)
    have h4 : ρ g lam - lam = (ρ (g * cs.simple i) lam - lam) + (-(2 * gf (simpleRoot i) lam)) • ρ (g * cs.simple i) (simpleRoot i) := by
      conv_lhs => rw [e, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]
      rw [neg_smul]; abel
    intro j
    rw [h4, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (h2 j) (mul_nonneg (by linarith [h i]) (h3 j))

theorem gf_adj (g : W) (u v : B →₀ ℝ) : gf (ρ g⁻¹ u) v = gf u (ρ g v) := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs g (ρ g⁻¹ u) v, ap_inv]

/-- If `g` fixes `x` and `⟨β, λ⟩ ≤ 0` for the positive roots `β` orthogonal to `x`, then `g λ - λ` is a combination with coefficients `≥ 0` of such roots. -/
theorem fix_cone {lam x : B →₀ ℝ} (h : ∀ β ∈ positiveRoots cs, gf β x = 0 → gf β lam ≤ 0) {g : W} (hg : ρ g x = x) :
    ∃ (c : B → ℝ) (β : B → B →₀ ℝ), (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≠ 0 → β i ∈ positiveRoots cs ∧ gf (β i) x = 0) ∧ ρ g lam - lam = ∑ i, c i • β i := by
  obtain ⟨u0, hu0⟩ := F9.Glue.exists_mem_closedChamber cs x
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {u : W | ∀ i, 0 ≤ gf (simpleRoot i) (ρ u x)} cs.length (Set.toFinite _) ⟨u0, hu0⟩
  have hu' : ∀ i, 0 ≤ gf (simpleRoot i) (ρ u x) := hu
  have hpos : ∀ i, gf (simpleRoot i) (ρ u x) = 0 → IsNonneg (ρ u⁻¹ (simpleRoot i)) := by
    intro i hi
    have h1 : ρ (cs.simple i * u) x = ρ u x := by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, hi, mul_zero, zero_smul, sub_zero]
    have h2 : cs.length u ≤ cs.length (cs.simple i * u) := hmin _ (by intro j; rw [h1]; exact hu' j)
    have h3 : cs.length (cs.simple i * u) = cs.length (u⁻¹ * cs.simple i) := by rw [← cs.length_inv, mul_inv_rev, cs.inv_simple]
    have h4 := cs.length_mul_simple_ne u⁻¹ i
    refine F16.Glue.nonneg_of_length_lt cs u⁻¹ i (lt_of_le_of_ne ?_ (Ne.symm h4))
    rw [cs.length_inv, ← h3]; exact h2
  have hneg : ∀ i, gf (simpleRoot i) (ρ u x) = 0 → gf (simpleRoot i) (ρ u lam) ≤ 0 := by
    intro i hi
    rw [← gf_adj]
    exact h _ ⟨⟨u⁻¹, i, rfl⟩, hpos i hi⟩ (by rw [gf_adj]; exact hi)
  let t : ℝ := ∑ i, |gf (simpleRoot i) (ρ u lam)| / gf (simpleRoot i) (ρ u x)
  have h2 : ∀ i, gf (simpleRoot i) (ρ u lam - t • ρ u x) ≤ 0 := by
    intro i
    rw [map_sub, map_smul, smul_eq_mul]
    rcases (hu' i).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, sub_zero]; exact hneg i h0.symm
    · have h3 : |gf (simpleRoot i) (ρ u lam)| / gf (simpleRoot i) (ρ u x) ≤ t :=
        Finset.single_le_sum (f := fun i => |gf (simpleRoot i) (ρ u lam)| / gf (simpleRoot i) (ρ u x)) (fun j _ => div_nonneg (abs_nonneg _) (hu' j)) (Finset.mem_univ i)
      have h4 := mul_le_mul_of_nonneg_right h3 h0.le
      rw [div_mul_cancel₀ _ h0.ne'] at h4
      linarith [le_abs_self (gf (simpleRoot i) (ρ u lam))]
  have hy : ρ (u * g * u⁻¹) (ρ u x) = ρ u x := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, inv_ap, hg]
  have hl : ρ (u * g * u⁻¹) (ρ u lam) = ρ u (ρ g lam) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, inv_ap]
  have hD := move_nonneg cs h2 _ (u * g * u⁻¹) rfl
  have eD : ρ (u * g * u⁻¹) (ρ u lam - t • ρ u x) - (ρ u lam - t • ρ u x) = ρ u (ρ g lam - lam) := by
    rw [map_sub, map_smul, hy, hl, map_sub]; abel
  rw [eD] at hD
  have h0 : gf (ρ u (ρ g lam - lam)) (ρ u x) = 0 := by
    rw [F16.Glue.geometricForm_geometricRepresentation, map_sub, LinearMap.sub_apply]
    conv_lhs => rw [← hg, F16.Glue.geometricForm_geometricRepresentation, hg]
    exact sub_self _
  rw [gf_exp, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hD j) (hu' j))] at h0
  refine ⟨fun j => ρ u (ρ g lam - lam) j, fun j => ρ u⁻¹ (simpleRoot j), hD, fun j hj => ?_, ?_⟩
  · have h5 := (mul_eq_zero.1 (h0 j (Finset.mem_univ j))).resolve_left hj
    exact ⟨⟨⟨u⁻¹, j, rfl⟩, hpos j h5⟩, by rw [gf_adj]; exact h5⟩
  · have h7 := congrArg (ρ u⁻¹) (vexp (ρ u (ρ g lam - lam)))
    rw [inv_ap, map_sum] at h7
    exact h7.trans (Finset.sum_congr rfl fun j _ => by rw [map_smul])

/-- The same for the pointwise stabilizer of a finite set `S` and the roots that are positive at the chamber of `w`. -/
theorem fix_cone_set (w : W) (S : Finset (B →₀ ℝ)) {lam : B →₀ ℝ} (h : ∀ β ∈ roots cs, Ps cs w β → (∀ v ∈ S, ip M β v = 0) → ip M β lam ≤ 0) {g : W}
    (hg : ∀ v ∈ S, ρ g v = v) :
    ∃ (c : B → ℝ) (β : B → B →₀ ℝ), (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≠ 0 → β i ∈ roots cs ∧ Ps cs w (β i) ∧ ∀ v ∈ S, ip M (β i) v = 0) ∧ ρ g lam - lam = ∑ i, c i • β i := by
  obtain ⟨x, hx, hS⟩ := generic cs S
  have hgx : ρ g x = x := by
    refine Submodule.span_induction (p := fun x _ => ρ g x = x) (fun v hv => hg v hv) (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb]) (fun r a _ ha => by rw [map_smul, ha]) hx
  have h1 : ∀ β ∈ positiveRoots cs, gf β (ρ w⁻¹ x) = 0 → gf β (ρ w⁻¹ lam) ≤ 0 := by
    intro β hβ h0
    have h2 : ip M (ρ w β) x = 0 := by rw [ip_adj']; unfold ip; rw [h0, mul_zero]
    have h3 := h (ρ w β) (F16.Glue.geometricRepresentation_mem_roots cs w hβ.1) (by unfold Ps; rw [inv_ap]; exact hβ.2)
      (hS _ (F16.Glue.geometricRepresentation_mem_roots cs w hβ.1) h2)
    rw [ip_adj'] at h3; unfold ip at h3; linarith
  obtain ⟨c, β, c1, c2, c3⟩ := fix_cone cs h1 (g := w⁻¹ * g * w) (by rw [mulA, mulA, ap_inv, hgx])
  refine ⟨c, fun i => ρ w (β i), c1, fun i hi => ?_, ?_⟩
  · obtain ⟨d1, d2⟩ := c2 i hi
    have d3 := F16.Glue.geometricRepresentation_mem_roots cs w d1.1
    refine ⟨d3, by unfold Ps; rw [inv_ap]; exact d1.2, hS _ d3 ?_⟩
    rw [ip_adj']; unfold ip; rw [d2, mul_zero]
  · have h4 := congrArg (ρ w) c3
    rw [map_sub, mulA, mulA, ap_inv, ap_inv, map_sum] at h4
    rw [h4]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul]

end Gen

section Core
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-! ### Letters and late letters -/

/-- a letter that is compatible with all later letters -/
def Late (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (A : Finset (ℤ × B)) (x : ℤ × B) : Prop :=
  Letter χ ω s A x ∧ ∀ y, Letter χ ω s A y → x.1 < y.1 → ip M (dd χ x) (ll χ ω y) = 0

include hM hω in
theorem letter_fam {s : ℤ} {A : Finset (ℤ × B)} (hA : Fam χ ω s A) {x : ℤ × B} (h : Letter χ ω s A x) : Fam χ ω s (insert x A) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun y hy => ?_, fun y hy z hz hne hle => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨h1, h2, h3⟩
    · exact hA.1 y hy
  · rcases Finset.mem_insert.1 hy with hy' | hy' <;> rcases Finset.mem_insert.1 hz with hz' | hz'
    · exact absurd (hy'.trans hz'.symm) hne
    · rw [hy'] at hle ⊢; exact (h5 z hz').2 hle
    · rw [hz'] at hle ⊢; exact (h5 y hy').1 hle
    · exact hA.2 y hy' z hz' hne hle

theorem fam_letter {s : ℤ} {A Z : Finset (ℤ × B)} (hZ : Fam χ ω s Z) (hAZ : A ⊆ Z) {x : ℤ × B} (hx : x ∈ Z) (hn : x ∉ A) : Letter χ ω s A x := by
  obtain ⟨h1, h2, h3⟩ := hZ.1 x hx
  exact ⟨h1, h2, h3, hn, fun a ha => ⟨fun h => hZ.2 a (hAZ ha) x hx (fun e => hn (e ▸ ha)) h, fun h => hZ.2 x hx a (hAZ ha) (fun e => hn (e ▸ ha)) h⟩⟩

include hM hω in
/-- the form of two letters, the first one earlier or at the same time -/
theorem fam_nonneg {s : ℤ} {A : Finset (ℤ × B)} {x a : ℤ × B} (hx : Letter χ ω s A x) (ha : a ∈ A) (hA : Fam χ ω s A) (h2 : s + 2 ≤ x.1) : 0 ≤ ip M (dd χ a) (ll χ ω x) := by
  rcases le_or_gt a.1 x.1 with h | h
  · rw [(hx.2.2.2.2 a ha).2 h]
  · obtain ⟨p1, p2, p3⟩ := hA.1 a ha
    exact n1 cs χ hM hω p1 hx.1 (by omega) (by omega)

include hM hω in
/-- for a place `y` at the time `s + h` or `s + h + 1`, the root `d_y` is in the span of the roots of `A₀` and of the late letters. -/
theorem core_span {s : ℤ} {A : Finset (ℤ × B)} (hA : Fam χ ω s A) {y : ℤ × B} (hy : Pl χ y) (hy1 : y.1 = s + χ.order ∨ y.1 = s + χ.order + 1) :
    dd χ y ∈ Submodule.span ℝ (dd χ '' {x | x ∈ A ∨ Late cs χ ω s A x}) := by
  classical
  have e1 : s + 1 - 1 = s := by ring
  let v : ℕ → B →₀ ℝ := fun N => (N : ℝ) • ∑ a ∈ A, dd χ a + dd χ y
  have hc : ∀ N, ∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Can χ ω (s + 1) (v N) Z e := fun N => canon_ex cs χ hM hω (s + 1) (v N)
  choose Z e hZ using hc
  have hF : ∀ N, Fam χ ω s (Z N) := fun N => by have := (hZ N).1; rwa [e1] at this
  let T : Finset (ℤ × B) := Finset.Icc s (s + χ.order + 1) ×ˢ Finset.univ
  have hT : ∀ N, Z N ∈ T.powerset := fun N => Finset.mem_powerset.2 fun z hz =>
    Finset.mem_product.2 ⟨Finset.mem_Icc.2 ((hF N).1 z hz).2, Finset.mem_univ _⟩
  obtain ⟨⟨Z0, hZ0⟩, hinf⟩ := Finite.exists_infinite_fiber (fun N : ℕ => (⟨Z N, hT N⟩ : T.powerset))
  have hinf' : ({N | Z N = Z0} : Set ℕ).Infinite := by
    have := Set.infinite_coe_iff.1 hinf
    refine this.mono fun N hN => ?_
    exact congrArg Subtype.val (show _ = (⟨Z0, hZ0⟩ : T.powerset) from hN)
  obtain ⟨N0, hN0⟩ := hinf'.nonempty
  have hN0' : Z N0 = Z0 := hN0
  have big : ∀ r : ℝ, ∃ N, Z N = Z0 ∧ N0 < N ∧ r < N := fun r => by
    obtain ⟨N, h1, h2⟩ := hinf'.exists_gt (max N0 ⌈r⌉₊)
    exact ⟨N, h1, (le_max_left _ _).trans_lt h2, (Nat.le_ceil r).trans_lt (by exact_mod_cast (le_max_right _ _).trans_lt h2)⟩
  obtain ⟨N1, hN1, hN01, -⟩ := big 0
  have hZ0F : Fam χ ω s Z0 := hN0' ▸ hF N0
  let p : ℤ × B → ℝ := fun z => (e N1 z - e N0 z) / ((N1 : ℝ) - N0)
  have hpos : ∀ N, Z N = Z0 → ∀ z ∈ Z0, 0 < e N z := fun N hN z hz => (hZ N).2.1 z (hN ▸ hz)
  have hsum : ∀ N, Z N = Z0 → v N = ∑ z ∈ Z0, e N z • dd χ z := fun N hN => by
    have := (hZ N).2.2; rwa [hN] at this
  have hv : ∀ N, v N - v N0 = ((N : ℝ) - N0) • ∑ a ∈ A, dd χ a := fun N => by simp only [v]; module
  have h10 : (0 : ℝ) < (N1 : ℝ) - N0 := by have : (N0 : ℝ) < N1 := by exact_mod_cast hN01
                                           linarith
  have hpS : ∑ a ∈ A, dd χ a = ∑ z ∈ Z0, p z • dd χ z := by
    have h1 := hv N1
    rw [hsum N1 hN1, hsum N0 hN0', ← Finset.sum_sub_distrib] at h1
    have h2 : ∑ a ∈ A, dd χ a = ((N1 : ℝ) - N0)⁻¹ • ((N1 : ℝ) - N0) • ∑ a ∈ A, dd χ a := by rw [smul_smul, inv_mul_cancel₀ h10.ne', one_smul]
    rw [h2, ← h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← sub_smul, smul_smul]; congr 1; simp only [p]; field_simp
  have hli := (FANPLACE.unitProof_FANPLACE.2.2.2.2.1 B W M cs hM χ ω hω s Z0 hZ0F).2.1
  have indep : ∀ g : ℤ × B → ℝ, ∑ z ∈ Z0, g z • dd χ z = 0 → ∀ z ∈ Z0, g z = 0 := fun g hg z hz => by
    rw [← Finset.sum_coe_sort Z0 (fun z => g z • dd χ z)] at hg
    exact (Fintype.linearIndependent_iff.1 hli) (fun z => g z) hg ⟨z, hz⟩
  have haff : ∀ N, Z N = Z0 → ∀ z ∈ Z0, e N z = e N0 z + ((N : ℝ) - N0) * p z := fun N hN z hz => by
    have h1 := hv N
    rw [hsum N hN, hsum N0 hN0', hpS, Finset.smul_sum, ← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    have h2 := indep (fun z => e N z - e N0 z - ((N : ℝ) - N0) * p z) (by
      rw [← h1]; exact Finset.sum_congr rfl fun z _ => by rw [sub_smul, sub_smul, smul_smul]) z hz
    linarith
  have hp0 : ∀ z ∈ Z0, 0 ≤ p z := fun z hz => by
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨N, h1, h2, h3⟩ := big (N0 + e N0 z / (-p z))
    have h4 := hpos N h1 z hz
    rw [haff N h1 z hz] at h4
    have h5 : e N0 z / (-p z) < (N : ℝ) - N0 := by linarith
    rw [div_lt_iff₀ (by linarith)] at h5
    linarith
  obtain ⟨Y, hYZ, hY1, hY2, hY3, hY4⟩ := FANREST.trim cs χ ω (s + 1) (by rwa [e1]) hp0 hpS
  obtain ⟨hYA, hpA⟩ := uniq cs χ hM hω (s := s + 1) _ _ Y A p (fun _ => 1) le_rfl ⟨hY2, hY3, hY4⟩ ⟨by rwa [e1], fun _ _ => one_pos, Finset.sum_congr rfl fun a _ => (one_smul ℝ _).symm⟩
  have hAZ : A ⊆ Z0 := hYA ▸ hYZ

  have hlate : ∀ z ∈ Z0, z ∈ A ∨ Late cs χ ω s A z := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    refine Or.inr ⟨fam_letter cs χ hZ0F hAZ hz hzA, fun x hx hlt => ?_⟩
    obtain ⟨z1, z2, z3⟩ := hZ0F.1 z hz
    obtain ⟨x1, x2, x3, -⟩ := id hx
    rcases eq_or_lt_of_le (show s + 1 ≤ x.1 by omega) with h1 | h1
    · exact n3 cs χ hM hω z1 x1 (Or.inl (by omega))
    have hC : Can χ ω (s + 1) (v N0) Z0 (e N0) := hN0' ▸ hZ N0
    obtain ⟨q, q1, q2⟩ := canon_fun cs χ hM hω hC (slack_N cs χ hM hω x1 (s := s + 1) (by omega) (by omega) (ε := -1) (Or.inr rfl))
    have q3 : ∀ a, Pl χ a → s ≤ a.1 → a.1 ≤ s + χ.order + 1 → 0 ≤ ip M (dd χ a) (ll χ ω x) → q (dd χ a) ≤ 0 := fun a a1 a2 a3 a4 => by
      have := q2 a a1 (by omega) (by omega)
      rwa [u_eq cs χ hM hω x1 (-1), max_eq_right (by linarith)] at this
    have hh := SGINST.two_le_order cs χ hM
    have q4 : q (v N0) ≤ 0 := by
      simp only [v]
      rw [map_add, map_smul, map_sum, smul_eq_mul]
      have a1 : ∑ a ∈ A, q (dd χ a) ≤ 0 := Finset.sum_nonpos fun a ha =>
        q3 a (hA.1 a ha).1 (hA.1 a ha).2.1 (hA.1 a ha).2.2 (fam_nonneg cs χ hM hω hx ha hA (by omega))
      have a2 : q (dd χ y) ≤ 0 := q3 y hy (by omega) (by omega) (by
        rcases le_or_gt x.1 y.1 with h | h
        · exact n1 cs χ hM hω hy x1 (by omega) (by omega)
        · rw [n3 cs χ hM hω hy x1 (Or.inl (by omega))])
      have a3 : (N0 : ℝ) * ∑ a ∈ A, q (dd χ a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) a1
      linarith
    have h0 : ∀ w ∈ Z0, 0 ≤ e N0 w * max (-1 * ip M (dd χ w) (ll χ ω x)) 0 := fun w hw => mul_nonneg (hpos N0 hN0' w hw).le (le_max_right _ _)
    have q5 : ∑ w ∈ Z0, e N0 w * max (-1 * ip M (dd χ w) (ll χ ω x)) 0 ≤ 0 := by
      refine le_trans (le_of_eq ?_) q4
      rw [q1]; exact Finset.sum_congr rfl fun w _ => by rw [u_eq cs χ hM hω x1 (-1)]
    have q6 := (Finset.single_le_sum h0 hz).trans q5
    have q7 := le_of_mul_le_mul_left (q6.trans_eq (mul_zero (e N0 z)).symm) (hpos N0 hN0' z hz)
    have q8 := (le_max_left _ _).trans q7
    have q9 := n2 cs χ hM hω z1 x1 (by omega) (by omega)
    linarith
  have hd : dd χ y = ∑ z ∈ Z0, (e N0 z - N0 * p z) • dd χ z := by
    have h1 : dd χ y = v N0 - (N0 : ℝ) • ∑ a ∈ A, dd χ a := by simp only [v]; module
    rw [h1, hsum N0 hN0', hpS, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by rw [sub_smul, smul_smul]
  rw [hd]
  exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hlate z hz, rfl⟩)

include hM hω in
/-- the late letters with `A₀`, as a finite set -/
theorem core_set {s : ℤ} {A : Finset (ℤ × B)} (hA : Fam χ ω s A) :
    ∃ C : Finset (ℤ × B), (∀ x, x ∈ C ↔ x ∈ A ∨ Late cs χ ω s A x) ∧ Fam χ ω s C ∧ C.card = Fintype.card B := by
  classical
  let T : Finset (ℤ × B) := Finset.Icc s (s + χ.order + 1) ×ˢ Finset.univ
  let C := T.filter fun x => x ∈ A ∨ Late cs χ ω s A x
  have hC : ∀ x, x ∈ C ↔ x ∈ A ∨ Late cs χ ω s A x := fun x => by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_univ _⟩, h⟩⟩
    rcases h with h | h
    · exact (hA.1 x h).2
    · exact ⟨h.1.2.1, h.1.2.2.1⟩
  have hp : ∀ x ∈ C, Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1 := fun x hx => by
    rcases (hC x).1 hx with h | h
    · exact hA.1 x h
    · exact ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
  have hF : Fam χ ω s C := by
    refine ⟨hp, fun x hx y hy hne hle => ?_⟩
    rcases eq_or_lt_of_le hle with h | h
    · rw [n1e cs χ hM hω (hp y hy).1 (hp x hx).1 h, ite_eq_right (Ne.symm hne)]
    rcases (hC x).1 hx with h1 | h1 <;> rcases (hC y).1 hy with h2 | h2
    · exact hA.2 x h1 y h2 hne hle
    · exact (h2.1.2.2.2.2 x h1).1 hle
    · exact (h1.1.2.2.2.2 y h2).2 hle
    · exact h2.2 x h1.1 h
  refine ⟨C, hC, hF, ?_⟩
  have hli := (FANPLACE.unitProof_FANPLACE.2.2.2.2.1 B W M cs hM χ ω hω s C hF).2.1
  have hspan : Submodule.span ℝ (Set.range fun z : C => dd χ (z : ℤ × B)) = ⊤ := by
    have hr : (Set.range fun z : C => dd χ (z : ℤ × B)) = dd χ '' {x | x ∈ A ∨ Late cs χ ω s A x} := by
      ext v; constructor
      · rintro ⟨z, rfl⟩; exact ⟨z, (hC z).1 z.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, (hC z).2 hz⟩, rfl⟩
    rw [hr, eq_top_iff]
    intro v _
    have hbas : ∀ i, ρ (Fs χ (s + χ.order)) (simpleRoot i) ∈ Submodule.span ℝ (dd χ '' {x | x ∈ A ∨ Late cs χ ω s A x}) := by
      intro i
      rcases par cs χ (s + χ.order) i with h | h
      · exact core_span cs χ hM hω hA (y := (s + χ.order, i)) h (Or.inl rfl)
      · have h1 := core_span cs χ hM hω hA (y := (s + χ.order + 1, i)) h (Or.inr rfl)
        have h3 : ρ (Fs χ (s + χ.order)) (simpleRoot i) = dd χ (s + χ.order + 1, i) - ρ (Fs χ (s + χ.order)) (ρ (χ.prod (decide ((s + χ.order) % 2 = 1))) (simpleRoot i) - simpleRoot i) := by
          unfold dd; simp only
          rw [Fs_succ, mulA, map_sub]; abel
        rw [h3, F44.Bridge.prod_apply, sub_sub_cancel_left, map_neg, sub_neg_eq_add, map_sum]
        refine Submodule.add_mem _ h1 (Submodule.sum_mem _ fun j hj => ?_)
        rw [map_smul]
        exact Submodule.smul_mem _ _ (core_span cs χ hM hω hA (y := (s + χ.order, j)) (Finset.mem_filter.1 hj).2 (Or.inl rfl))
    rw [← ap_inv cs (Fs χ (s + χ.order)) v, vexp (ρ (Fs χ (s + χ.order))⁻¹ v), map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hbas j)
  have := finrank_span_eq_card hli
  rw [hspan, finrank_top, Module.finrank_finsupp_self] at this
  rw [this, Fintype.card_coe]

end Core

section Walk
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-! ### The walk along a set of `n` compatible places -/

/-- the product of the reflections in the roots `d_(r,i)`, `i ∈ Q`, as a map -/
noncomputable def Rr (r : ℤ) (Q : Finset B) (v : B →₀ ℝ) : B →₀ ℝ := v - ∑ i ∈ Q, ip M (dd χ (r, i)) v • dd χ (r, i)

theorem dd_orth {r : ℤ} {i j : B} (hi : Pl χ (r, i)) (hj : Pl χ (r, j)) : ip M (dd χ (r, i)) (dd χ (r, j)) = if i = j then 2 else 0 := by
  unfold dd; simp only
  rw [ip_rep]
  split_ifs with h
  · rw [h]; exact ip_al cs j
  · unfold ip; rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h (hi.trans hj.symm), mul_zero]

theorem ip_Rr {r : ℤ} {Q : Finset B} (hQ : ∀ i ∈ Q, Pl χ (r, i)) {j : B} (hj : Pl χ (r, j)) (v : B →₀ ℝ) :
    ip M (dd χ (r, j)) (Rr cs χ r Q v) = if j ∈ Q then -ip M (dd χ (r, j)) v else ip M (dd χ (r, j)) v := by
  unfold Rr
  rw [ip_sub', ip_sum']
  have h : ∀ i ∈ Q, ip M (dd χ (r, j)) (ip M (dd χ (r, i)) v • dd χ (r, i)) = if i = j then 2 * ip M (dd χ (r, j)) v else 0 := fun i hi => by
    rw [ip_smul_r, dd_orth cs χ hj (hQ i hi)]
    by_cases h : i = j
    · subst h; simp; ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs <;> ring

theorem Rr_comp {r : ℤ} {Q Q' : Finset B} (h : Q ⊆ Q') (hQ : ∀ i ∈ Q', Pl χ (r, i)) (v : B →₀ ℝ) : Rr cs χ r Q (Rr cs χ r Q' v) = Rr cs χ r (Q' \ Q) v := by
  have h1 : ∑ i ∈ Q, ip M (dd χ (r, i)) (Rr cs χ r Q' v) • dd χ (r, i) = -∑ i ∈ Q, ip M (dd χ (r, i)) v • dd χ (r, i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [ip_Rr cs χ hQ (hQ i (h hi)), ite_eq_left (h hi), neg_smul]
  conv_lhs => unfold Rr
  rw [show (∑ i ∈ Q, ip M (dd χ (r, i)) (v - ∑ i ∈ Q', ip M (dd χ (r, i)) v • dd χ (r, i)) • dd χ (r, i)) = _ from h1]
  unfold Rr
  rw [← Finset.sum_sdiff h]; abel

theorem Rr_empty (r : ℤ) (v : B →₀ ℝ) : Rr cs χ r ∅ v = v := by unfold Rr; simp

theorem Rr_insert {r : ℤ} {Q : Finset B} {i : B} (hi : i ∉ Q) (hQ : ∀ j ∈ insert i Q, Pl χ (r, j)) (v : B →₀ ℝ) :
    Rr cs χ r Q (v - ip M (dd χ (r, i)) v • dd χ (r, i)) = Rr cs χ r (insert i Q) v := by
  unfold Rr
  rw [Finset.sum_insert hi, sub_add_eq_sub_sub]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ip_sub', ip_smul_r, dd_orth cs χ (hQ j (Finset.mem_insert_of_mem hj)) (hQ i (Finset.mem_insert_self _ _)), ite_eq_right (by rintro rfl; exact hi hj), mul_zero, sub_zero]

/-- the element of `W` that acts as `Rr` -/
theorem Rr_W (r : ℤ) (Q : Finset B) : (∀ i ∈ Q, Pl χ (r, i)) → ∃ g : W, ∀ v, ρ g v = Rr cs χ r Q v := by
  induction Q using Finset.induction_on with
  | empty => exact fun _ => ⟨1, fun v => by rw [F16.Glue.geometricRepresentation_one_apply, Rr_empty]⟩
  | insert i Q hi ih =>
    intro hQ
    obtain ⟨g, hg⟩ := ih fun j hj => hQ j (Finset.mem_insert_of_mem hj)
    exact ⟨g * (Fs χ r * cs.simple i * (Fs χ r)⁻¹), fun v => by rw [mulA, refl_ap, hg]; exact Rr_insert cs χ hi hQ v⟩

/-- the product of the reflections, as an element of `W` -/
noncomputable def Re (r : ℤ) (Q : Finset B) : W := Classical.epsilon fun g : W => ∀ v, ρ g v = Rr cs χ r Q v

theorem Re_ap {r : ℤ} {Q : Finset B} (hQ : ∀ i ∈ Q, Pl χ (r, i)) (v : B →₀ ℝ) : ρ (Re cs χ r Q) v = Rr cs χ r Q v :=
  Classical.epsilon_spec (Rr_W cs χ r Q hQ) v

variable {s : ℤ} {C : Finset (ℤ × B)}

/-- the nodes of the places of `C` at the time `r` -/
def Cn (C : Finset (ℤ × B)) (r : ℤ) : Finset B := Finset.univ.filter fun i => (r, i) ∈ C

/-- the nodes of the places at the time `r` that are not in `C` -/
noncomputable def Qa (χ : Bicolouring cs) (C : Finset (ℤ × B)) (r : ℤ) : Finset B :=
  @Finset.filter B (fun i => Pl χ (r, i) ∧ (r, i) ∉ C) (Classical.decPred _) Finset.univ

/-- `m_k = C_s C_(s+1) ⋯ C_(s+k-1)` -/
noncomputable def mm (s : ℤ) (C : Finset (ℤ × B)) : ℕ → W
  | 0 => 1
  | k + 1 => mm s C k * Re cs χ (s + k) (Cn C (s + k))

/-- the chamber `m_k (∏ s_(d_(r,i)), i ∈ Q) F_r`, `r = s + k` -/
noncomputable def uu (s : ℤ) (C : Finset (ℤ × B)) (k : ℕ) (Q : Finset B) : W := mm cs χ s C k * Re cs χ (s + k) Q * Fs χ (s + k)

variable (hC : Fam χ ω s C)

include hC in
theorem Cn_pl (r : ℤ) : ∀ i ∈ Cn C r, Pl χ (r, i) := fun i hi => (hC.1 _ (Finset.mem_filter.1 hi).2).1

theorem mem_Qa {r : ℤ} {i : B} : i ∈ Qa cs χ C r ↔ Pl χ (r, i) ∧ (r, i) ∉ C :=
  (@Finset.mem_filter B (fun i => Pl χ (r, i) ∧ (r, i) ∉ C) (Classical.decPred _) Finset.univ i).trans (and_iff_right (Finset.mem_univ i))

theorem Qa_pl (r : ℤ) : ∀ i ∈ Qa cs χ C r, Pl χ (r, i) := fun i hi => ((mem_Qa cs χ).1 hi).1

include hC in

theorem mm_fix {x : ℤ × B} : ∀ k : ℕ, (∀ c ∈ C, c.1 < s + k → ip M (dd χ c) (ll χ ω x) = 0) → ρ (mm cs χ s C k) (ll χ ω x) = ll χ ω x := by
  intro k
  induction k with
  | zero => intro _; exact F16.Glue.geometricRepresentation_one_apply cs _
  | succ k ih =>
    intro h
    have h1 : Rr cs χ (s + k) (Cn C (s + k)) (ll χ ω x) = ll χ ω x := by
      unfold Rr
      rw [Finset.sum_eq_zero, sub_zero]
      intro i hi
      rw [h _ (Finset.mem_filter.1 hi).2 (by push_cast; omega), zero_smul]
    show ρ (mm cs χ s C k * _) _ = _
    rw [mulA, Re_ap cs χ (Cn_pl cs χ hC _), h1]
    exact ih fun c hc hlt => h c hc (by push_cast; omega)

include hC in
theorem mm_late {c : ℤ × B} (hc : c ∈ C) {k : ℕ} (hk : s + k ≤ c.1) : ρ (mm cs χ s C k) (ll χ ω c) = ll χ ω c :=
  mm_fix cs χ hC k fun c' hc' hlt => hC.2 c hc c' hc' (by rintro rfl; omega) (by omega)

include hM hω hC in

theorem mm_early {c : ℤ × B} (hc : c ∈ C) : ∀ k : ℕ, c.1 < s + k → ρ (mm cs χ s C k) (ll χ ω (c.1 + 2, c.2)) = ll χ ω c := by
  intro k
  have hcP := (hC.1 c hc).1
  induction k with
  | zero => intro h; have := (hC.1 c hc).2.1; simp at h; omega
  | succ k ih =>
    intro h
    have hj : ∀ i ∈ Cn C (s + k), ip M (dd χ (s + k, i)) (ll χ ω (c.1 + 2, c.2)) = -ip M (dd χ c) (ll χ ω (s + k, i)) := fun i hi =>
      n4b cs χ hM hω (Cn_pl cs χ hC _ i hi) hcP
    show ρ (mm cs χ s C k * _) _ = _
    rw [mulA, Re_ap cs χ (Cn_pl cs χ hC _)]
    rcases eq_or_lt_of_le (show c.1 ≤ s + k by push_cast at h; omega) with h1 | h1
    · have hcm : c.2 ∈ Cn C (s + k) := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h1]; exact hc⟩
      have h2 : Rr cs χ (s + k) (Cn C (s + k)) (ll χ ω (c.1 + 2, c.2)) = ll χ ω c := by
        unfold Rr
        rw [Finset.sum_eq_single c.2]
        · have e : ((s + k : ℤ), c.2) = c := by rw [← h1]
          rw [hj _ hcm, e, n1e cs χ hM hω hcP hcP rfl, ite_eq_left rfl, neg_smul, one_smul, n4a cs χ hM hω hcP, ll_2]; abel
        · intro i hi hne
          rw [hj i hi, n1e cs χ hM hω hcP (Cn_pl cs χ hC _ i hi) h1, ite_eq_right (by rintro e; exact hne (by rw [e])), neg_zero, zero_smul]
        · exact fun h => absurd hcm h
      rw [h2]; exact mm_late cs χ hC hc h1.ge
    · have h2 : Rr cs χ (s + k) (Cn C (s + k)) (ll χ ω (c.1 + 2, c.2)) = ll χ ω (c.1 + 2, c.2) := by
        unfold Rr
        rw [Finset.sum_eq_zero, sub_zero]
        intro i hi
        rw [hj i hi, hC.2 _ (Finset.mem_filter.1 hi).2 c hc (by rintro e; rw [← e] at h1; simp at h1) h1.le, neg_zero, zero_smul]
      rw [h2]; exact ih h1

theorem Fs_next (r : ℤ) (v : B →₀ ℝ) : ρ (Fs χ (r + 1)) v = Rr cs χ r (Finset.univ.filter fun i => χ.colour i = decide (r % 2 = 1)) (ρ (Fs χ r) v) := by
  rw [Fs_succ, mulA, F44.Bridge.prod_apply, map_sub, map_sum]
  unfold Rr
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  unfold dd; simp only
  rw [ip_rep]; rfl

theorem uu_insert (k : ℕ) {Q : Finset B} {i : B} (hi : i ∉ Q) (hQ : ∀ j ∈ insert i Q, Pl χ (s + k, j)) : uu cs χ s C k (insert i Q) = uu cs χ s C k Q * cs.simple i := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  rw [mulA, mulA, mulA, mulA, mulA, Re_ap cs χ hQ, Re_ap cs χ fun j hj => hQ j (Finset.mem_insert_of_mem hj), simple_ap, map_sub, map_smul, ← Rr_insert cs χ hi hQ]
  congr 4
  unfold dd; simp only
  rw [ip_rep]

include hC in
theorem uu_next (k : ℕ) : uu cs χ s C k (Qa cs χ C (s + k)) = uu cs χ s C (k + 1) ∅ := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  have h : (s + ((k + 1 : ℕ) : ℤ)) = s + k + 1 := by push_cast; ring
  show _ = ρ (mm cs χ s C k * Re cs χ (s + k) (Cn C (s + k)) * _ * _) v
  rw [mulA, mulA, mulA, mulA, mulA, h, Re_ap cs χ (Qa_pl cs χ _), Re_ap cs χ (Cn_pl cs χ hC _), Re_ap cs χ (by simp), Rr_empty, Fs_next, Rr_comp cs χ]
  · congr 2
    ext i
    simp only [mem_Qa, Cn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; rfl
  · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, Cn_pl cs χ hC _ i hi⟩
  · exact fun i hi => (Finset.mem_filter.1 hi).2

theorem uu_zero : uu cs χ s C 0 ∅ = Fs χ s := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  show ρ (1 * _ * _) v = _
  rw [one_mul, mulA, Re_ap cs χ (by simp), Rr_empty]; simp

variable (hn : C.card = Fintype.card B)

include hM hω hC hn in
theorem span_ll : Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) = ⊤ := by
  have hli := (FANPLACE.unitProof_FANPLACE.2.2.2.2.1 B W M cs hM χ ω hω s C hC).2.2
  have h1 : (Set.range fun z : C => ll χ ω (z : ℤ × B)) = ll χ ω '' (C : Set (ℤ × B)) := by ext v; simp
  rw [← h1]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card hli, Fintype.card_coe, hn, Module.finrank_finsupp_self]

include hM hω hC hn in
theorem ext_ll {u v : B →₀ ℝ} (h : ∀ c ∈ C, ip M u (ll χ ω c) = ip M v (ll χ ω c)) : u = v := by
  have h1 : ∀ w, ip M (u - v) w = 0 := fun w => by
    have hw : w ∈ Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) := by rw [span_ll cs χ hM hω hC hn]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => ip M (u - v) w = 0) ?_ (ip_zero _) (fun a b _ _ ha hb => by rw [ip_add', ha, hb, add_zero]) (fun r a _ ha => by rw [ip_smul_r, ha, mul_zero]) hw
    rintro _ ⟨c, hc, rfl⟩
    rw [ip_sub, h c hc, sub_self]
  exact sub_eq_zero.1 (ip_self cs (h1 _))

include hM hω hC hn in
theorem uu_end : uu cs χ s C (χ.order + 2) ∅ = Fs χ s * F16.longest cs Set.univ := by
  have h1 : ∀ v, ρ (mm cs χ s C (χ.order + 2)) (ρ (gam χ) v) = v := fun v => by
    have hw : v ∈ Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) := by rw [span_ll cs χ hM hω hC hn]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun v _ => ρ (mm cs χ s C (χ.order + 2)) (ρ (gam χ) v) = v) ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb]) (fun r a _ ha => by rw [map_smul, map_smul, ha]) hw
    rintro _ ⟨c, hc, rfl⟩
    rw [← ll_2]
    exact mm_early cs χ hM hω hC hc _ (by have := (hC.1 c hc).2.2; push_cast; omega)
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  unfold uu
  have h2 : (s + ((χ.order + 2 : ℕ) : ℤ)) = s + χ.order + 2 := by push_cast; ring
  rw [mulA, mulA, Re_ap cs χ (by simp), Rr_empty, h2, Fs_two, mulA, h1, Fs_h cs χ hM]

include hM hω hC in
/-- the facts at a step of the walk -/
theorem step_facts {k : ℕ} {Q : Finset B} (hQ : Q ⊆ Qa cs χ C (s + k)) {i : B} (hi : i ∈ Qa cs χ C (s + k)) (hiQ : i ∉ Q) :
    (∀ c ∈ C, (s + k ≤ c.1 → ip M (ρ (uu cs χ s C k Q) (simpleRoot i)) (ll χ ω c) = ip M (dd χ (s + k, i)) (ll χ ω c)) ∧
      (c.1 < s + k → ip M (ρ (uu cs χ s C k Q) (simpleRoot i)) (ll χ ω c) = -ip M (dd χ c) (ll χ ω (s + k, i)))) ∧
    ((∀ c ∈ C, c.1 < s + k → ip M (dd χ c) (ll χ ω (s + k, i)) = 0) → ll χ ω (s + k, i) = ρ (uu cs χ s C k Q) ((1 / 2 : ℝ) • ω i)) ∧
    ∀ i', i' ≠ i → Pl χ (s + k, i') → (∀ c ∈ C, c.1 < s + k → ip M (dd χ c) (ll χ ω (s + k, i')) = 0) →
      ip M (ρ (uu cs χ s C k Q) (simpleRoot i)) (ll χ ω (s + k, i')) = 0 := by
  have hp := Qa_pl cs χ (C := C) (s + k)
  have hQp : ∀ j ∈ Q, Pl χ (s + k, j) := fun j hj => hp j (hQ hj)
  have h0 : ρ (uu cs χ s C k Q) (simpleRoot i) = ρ (mm cs χ s C k) (dd χ (s + k, i)) := by
    unfold uu
    rw [mulA, mulA, Re_ap cs χ hQp]
    congr 1
    unfold Rr
    rw [Finset.sum_eq_zero, sub_zero]; rfl
    intro j hj
    have := dd_orth cs χ (hQp j hj) (hp i hi)
    rw [ite_eq_right (by rintro rfl; exact hiQ hj)] at this
    show ip M (dd χ (s + k, j)) (dd χ (s + k, i)) • _ = _
    rw [this, zero_smul]
  refine ⟨fun c hc => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun i' hne hi' h => ?_⟩
  · rw [h0]
    conv_lhs => rw [← mm_late cs χ hC hc h, ip_rep]
  · rw [h0]
    conv_lhs => rw [← mm_early cs χ hM hω hC hc k h, ip_rep]
    exact n4b cs χ hM hω (hp i hi) (hC.1 c hc).1
  · unfold uu
    rw [mulA, mulA, Re_ap cs χ hQp]
    conv_lhs => rw [← mm_fix cs χ hC k h]
    congr 1
    show _ = Rr cs χ (s + k) Q (ll χ ω (s + k, i))
    unfold Rr
    rw [Finset.sum_eq_zero, sub_zero]
    intro j hj
    rw [n1e cs χ hM hω (hQp j hj) (hp i hi) rfl, ite_eq_right (by intro e; have e' : j = i := congrArg Prod.snd e; exact hiQ (e' ▸ hj)), zero_smul]
  · rw [h0]
    conv_lhs => rw [← mm_fix cs χ hC k h, ip_rep]
    rw [n1e cs χ hM hω (hp i hi) hi' rfl, ite_eq_right (by rintro e; exact hne (congrArg Prod.snd e : i = i').symm)]

include hM hω hC hn in
/-- the backward induction along the walk -/
theorem walk_ind {P : ℕ → W → Prop} (h0 : P (χ.order + 2) (Fs χ s * F16.longest cs Set.univ)) (h1 : ∀ k u, k ≤ χ.order + 1 → P (k + 1) u → P k u)
    (h2 : ∀ k Q i, k ≤ χ.order + 1 → Q ⊆ Qa cs χ C (s + k) → i ∈ Qa cs χ C (s + k) → i ∉ Q → P k (uu cs χ s C k Q * cs.simple i) → P k (uu cs χ s C k Q)) :
    ∀ k, k ≤ χ.order + 2 → P k (uu cs χ s C k ∅) ∧ (k ≤ χ.order + 1 → ∀ Q ⊆ Qa cs χ C (s + k), P k (uu cs χ s C k Q)) := by
  have key : ∀ k, k ≤ χ.order + 1 → P (k + 1) (uu cs χ s C (k + 1) ∅) → ∀ Q ⊆ Qa cs χ C (s + k), P k (uu cs χ s C k Q) := by
    intro k hk hP
    have h3 : ∀ T : Finset B, T ⊆ Qa cs χ C (s + k) → P k (uu cs χ s C k (Qa cs χ C (s + k) \ T)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; rw [Finset.sdiff_empty, uu_next cs χ hC]; exact h1 k _ hk hP
      | insert i T hi ih =>
        intro hT
        have hiQ : i ∈ Qa cs χ C (s + k) := hT (Finset.mem_insert_self _ _)
        have h4 := ih fun j hj => hT (Finset.mem_insert_of_mem hj)
        have h5 : Qa cs χ C (s + k) \ T = insert i (Qa cs χ C (s + k) \ insert i T) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨a, b⟩
            by_cases hj : j = i
            · exact Or.inl hj
            · exact Or.inr ⟨a, hj, b⟩
          · rintro (rfl | ⟨a, _, b⟩)
            · exact ⟨hiQ, hi⟩
            · exact ⟨a, b⟩
        have h6 : i ∉ Qa cs χ C (s + k) \ insert i T := by simp
        rw [h5, uu_insert cs χ k h6 (by rw [← h5]; exact fun j hj => Qa_pl cs χ _ j (Finset.mem_sdiff.1 hj).1)] at h4
        exact h2 k _ i hk Finset.sdiff_subset hiQ h6 h4
    intro Q hQ
    have := h3 (Qa cs χ C (s + k) \ Q) Finset.sdiff_subset
    rwa [Finset.sdiff_sdiff_eq_self hQ] at this
  have key2 : ∀ d k, k + d = χ.order + 2 → P k (uu cs χ s C k ∅) := by
    intro d
    induction d with
    | zero => intro k hk; rw [show k = χ.order + 2 by omega, uu_end cs χ hM hω hC hn]; exact h0
    | succ d ih => intro k hk; exact key k (by omega) (ih (k + 1) (by omega)) ∅ (Finset.empty_subset _)
  exact fun k hk => ⟨key2 (χ.order + 2 - k) k (by omega), fun hk' => key k hk' (key2 (χ.order + 1 - k) (k + 1) (by omega))⟩

end Walk

section State
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

omit [Fintype B] [DecidableEq B] in
theorem sum_ap {ι : Type*} (S : Finset ι) (f : ι → B →₀ ℝ) (j : B) : (∑ i ∈ S, f i) j = ∑ i ∈ S, f i j := map_sum (Finsupp.applyAddHom j) f S

/-! ### The dual basis of a set of `n` compatible places -/

/-- `β` is orthogonal to `l_a` for `a ∈ A` -/
def Ort (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (A : Finset (ℤ × B)) (β : B →₀ ℝ) : Prop := ∀ a ∈ A, ip M β (ll χ ω a) = 0

theorem ort_neg {A : Finset (ℤ × B)} {β : B →₀ ℝ} (h : Ort cs χ ω A β) : Ort cs χ ω A (-β) := fun a ha => by rw [ip_neg, h a ha, neg_zero]

theorem ort_span {A : Finset (ℤ × B)} {β v : B →₀ ℝ} (h : Ort cs χ ω A β) (hv : v ∈ Submodule.span ℝ (ll χ ω '' (A : Set (ℤ × B)))) : ip M β v = 0 := by
  refine Submodule.span_induction (p := fun w _ => ip M β w = 0) ?_ (ip_zero _) (fun a b _ _ ha hb => by rw [ip_add', ha, hb, add_zero]) (fun r a _ ha => by rw [ip_smul_r, ha, mul_zero]) hv
  rintro _ ⟨a, ha, rfl⟩; exact h a ha

theorem dd_root (x : ℤ × B) : dd χ x ∈ roots cs := ⟨Fs χ x.1, x.2, rfl⟩

variable {s : ℤ}

/-- the roots `β_c = m_k d_c`, `k = t_c - s` -/
noncomputable def bc (s : ℤ) (C : Finset (ℤ × B)) (c : ℤ × B) : B →₀ ℝ := ρ (mm cs χ s C (c.1 - s).toNat) (dd χ c)

theorem bc_root (C : Finset (ℤ × B)) (c : ℤ × B) : bc cs χ s C c ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs _ (dd_root cs χ c)

include hM hω in
theorem bc_dual {C : Finset (ℤ × B)} (hC : Fam χ ω s C) {c c' : ℤ × B} (hc : c ∈ C) (hc' : c' ∈ C) : ip M (bc cs χ s C c) (ll χ ω c') = if c = c' then 1 else 0 := by
  have hk : (s + ((c.1 - s).toNat : ℤ)) = c.1 := by have := (hC.1 c hc).2.1; omega
  unfold bc
  rcases le_or_gt c.1 c'.1 with h | h
  · conv_lhs => rw [← mm_late cs χ hC hc' (k := (c.1 - s).toNat) (by omega), ip_rep]
    split_ifs with e
    · subst e; rw [n1e cs χ hM hω (hC.1 c hc).1 (hC.1 c hc).1 rfl, ite_eq_left rfl]
    · exact hC.2 c' hc' c hc (Ne.symm e) h
  · conv_lhs => rw [← mm_early cs χ hM hω hC hc' (c.1 - s).toNat (by omega), ip_rep, n4b cs χ hM hω (hC.1 c hc).1 (hC.1 c' hc').1]
    rw [ite_eq_right (by rintro rfl; omega), hC.2 c hc c' hc' (by rintro rfl; omega) h.le, neg_zero]

include hM hω in
theorem exp_ll {C : Finset (ℤ × B)} (hC : Fam χ ω s C) (hn : C.card = Fintype.card B) (v : B →₀ ℝ) : v = ∑ c ∈ C, ip M (bc cs χ s C c) v • ll χ ω c := by
  have hw : v ∈ Submodule.span ℝ (ll χ ω '' (C : Set (ℤ × B))) := by rw [span_ll cs χ hM hω hC hn]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun v _ => v = ∑ c ∈ C, ip M (bc cs χ s C c) v • ll χ ω c) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨c, hc, rfl⟩
    rw [Finset.sum_eq_single c]
    · rw [bc_dual cs χ hM hω hC hc hc, ite_eq_left rfl, one_smul]
    · intro c' hc' hne; rw [bc_dual cs χ hM hω hC hc' hc, ite_eq_right hne, zero_smul]
    · exact fun h => absurd hc h
  · rw [Finset.sum_eq_zero]; intro c _; rw [ip_zero, zero_smul]
  · intro a b _ _ ha hb
    conv_lhs => rw [ha, hb]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by rw [ip_add', add_smul]
  · intro r a _ ha
    conv_lhs => rw [ha]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [ip_smul_r, smul_smul]

include hM hω in
theorem exp_bc {C : Finset (ℤ × B)} (hC : Fam χ ω s C) (hn : C.card = Fintype.card B) (v : B →₀ ℝ) : v = ∑ c ∈ C, ip M v (ll χ ω c) • bc cs χ s C c := by
  refine ext_ll cs χ hM hω hC hn fun c hc => ?_
  rw [ip_sum, Finset.sum_eq_single c]
  · rw [ip_smul, bc_dual cs χ hM hω hC hc hc, ite_eq_left rfl, mul_one]
  · intro c' hc' hne; rw [ip_smul, bc_dual cs χ hM hω hC hc' hc, ite_eq_right hne, mul_zero]
  · exact fun h => absurd hc h

include hM hω in
theorem bc_ort {A C : Finset (ℤ × B)} (hC : Fam χ ω s C) (hAC : A ⊆ C) {c : ℤ × B} (hc : c ∈ C) (hcA : c ∉ A) : Ort cs χ ω A (bc cs χ s C c) := fun a ha => by
  rw [bc_dual cs χ hM hω hC hc (hAC ha), ite_eq_right (by rintro rfl; exact hcA ha)]

include hM hω in

theorem D1 {A : Finset (ℤ × B)} (hA : Fam χ ω s A) {v : B →₀ ℝ} (h : ∀ β ∈ roots cs, Ort cs χ ω A β → ip M β v = 0) :
    v ∈ Submodule.span ℝ (ll χ ω '' (A : Set (ℤ × B))) := by
  obtain ⟨C, hCm, hC, hn⟩ := core_set cs χ hM hω hA
  rw [exp_ll cs χ hM hω hC hn v]
  refine Submodule.sum_mem _ fun c hc => ?_
  by_cases hcA : c ∈ A
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hcA, rfl⟩)
  · rw [h _ (bc_root cs χ C c) (bc_ort cs χ hM hω hC (fun a ha => (hCm a).2 (Or.inl ha)) hc hcA), zero_smul]; exact Submodule.zero_mem _

include hM hω in

theorem D2 {A : Finset (ℤ × B)} (hA : Fam χ ω s A) {x : ℤ × B} (hx : Letter χ ω s A x) {v : B →₀ ℝ}
    (h : ∀ β ∈ roots cs, Ort cs χ ω A β → ip M β (ll χ ω x) = 0 → ip M β v = 0) : ∃ μ : ℝ, v - μ • ll χ ω x ∈ Submodule.span ℝ (ll χ ω '' (A : Set (ℤ × B))) := by
  obtain ⟨C, hCm, hC, hn⟩ := core_set cs χ hM hω (letter_fam cs χ hM hω hA hx)
  have hxC : x ∈ C := (hCm x).2 (Or.inl (Finset.mem_insert_self _ _))
  have hAC : A ⊆ C := fun a ha => (hCm a).2 (Or.inl (Finset.mem_insert_of_mem ha))
  refine ⟨ip M (bc cs χ s C x) v, ?_⟩
  have h1 := exp_ll cs χ hM hω hC hn v
  rw [← Finset.add_sum_erase C _ hxC] at h1
  have h2 : v - ip M (bc cs χ s C x) v • ll χ ω x = ∑ c ∈ C.erase x, ip M (bc cs χ s C c) v • ll χ ω c := sub_eq_iff_eq_add'.2 h1
  rw [h2]
  refine Submodule.sum_mem _ fun c hc => ?_
  obtain ⟨hcx, hcC⟩ := Finset.mem_erase.1 hc
  by_cases hcA : c ∈ A
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hcA, rfl⟩)
  · rw [h _ (bc_root cs χ C c) (bc_ort cs χ hM hω hC hAC hcC hcA) (by rw [bc_dual cs χ hM hω hC hcC hxC, ite_eq_right hcx]), zero_smul]; exact Submodule.zero_mem _

/-! ### The set `C = A₀ + C₁`: a root that is positive in the frame `s` is `≤ 0` on the late letters -/

section Late
variable {A C : Finset (ℤ × B)} (hA : Fam χ ω s A) (hCm : ∀ x, x ∈ C ↔ x ∈ A ∨ Late cs χ ω s A x) (hC : Fam χ ω s C) (hn : C.card = Fintype.card B)

theorem late_mem {c : ℤ × B} (hCm : ∀ x, x ∈ C ↔ x ∈ A ∨ Late cs χ ω s A x) (h : Late cs χ ω s A c) : c ∈ C := (hCm c).2 (Or.inr h)

include hCm in
theorem early_zero {x : ℤ × B} (hx : Letter χ ω s A x) {c : ℤ × B} (hc : c ∈ C) (h : c.1 < x.1) : ip M (dd χ c) (ll χ ω x) = 0 := by
  rcases (hCm c).1 hc with h1 | h1
  · exact (hx.2.2.2.2 c h1).2 h.le
  · exact h1.2 x hx h

include hM hω hA hCm in
theorem letter_of {k : ℕ} (hk : k ≤ χ.order + 1) {i : B} (hi : i ∈ Qa cs χ C (s + k)) {β : B →₀ ℝ} (hβ : Ort cs χ ω A β)
    (h : ∀ c ∈ C, (s + k ≤ c.1 → ip M β (ll χ ω c) = ip M (dd χ (s + k, i)) (ll χ ω c)) ∧ (c.1 < s + k → ip M β (ll χ ω c) = -ip M (dd χ c) (ll χ ω (s + k, i)))) :
    Letter χ ω s A (s + k, i) := by
  obtain ⟨h1, h2⟩ := (mem_Qa cs χ).1 hi
  refine ⟨h1, by simp, by simp only; omega, fun hxA => h2 ((hCm _).2 (Or.inl hxA)), fun a ha => ?_⟩
  have haC : a ∈ C := (hCm a).2 (Or.inl ha)
  have h3 := h a haC
  rw [hβ a ha] at h3
  refine ⟨fun h4 => (h3.1 h4).symm, fun h4 => ?_⟩
  rcases eq_or_lt_of_le h4 with h5 | h5
  · rw [n1e cs χ hM hω (hA.1 a ha).1 h1 h5, ite_eq_right (by rintro e; exact h2 (e ▸ haC))]
  · have := h3.2 h5; linarith

theorem ps_w0 {w : W} {β : B →₀ ℝ} (h : Ps cs w β) : Ps cs (w * F16.longest cs Set.univ) (-β) := by
  obtain ⟨st, hst⟩ := ex_st cs
  unfold Ps at h ⊢
  have e : (w * F16.longest cs Set.univ)⁻¹ = F16.longest cs Set.univ * w⁻¹ := by
    rw [mul_inv_rev]; congr 1; exact inv_eq_of_mul_eq_one_left (w0sq cs)
  rw [e, mulA, map_neg, map_neg, vexp (ρ w⁻¹ β), map_sum, ← Finset.sum_neg_distrib]
  intro j
  rw [sum_ap]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul, hst, smul_neg, neg_neg, Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (h i) ?_
  unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num

include hM hω hA hCm hC hn in

theorem lem2 {β : B →₀ ℝ} (hβ : β ∈ roots cs) (hO : Ort cs χ ω A β) (hp : Ps cs (Fs χ s) β) {c : ℤ × B} (hc : Late cs χ ω s A c) : ip M β (ll χ ω c) ≤ 0 := by
  have key := walk_ind cs χ hM hω hC hn (P := fun _ u => Ps cs u β → ∃ (j : ℕ) (i : B), j ≤ χ.order + 1 ∧ i ∈ Qa cs χ C (s + j) ∧
      ∀ c ∈ C, (s + j ≤ c.1 → ip M β (ll χ ω c) = ip M (dd χ (s + j, i)) (ll χ ω c)) ∧ (c.1 < s + j → ip M β (ll χ ω c) = -ip M (dd χ c) (ll χ ω (s + j, i))))
    (fun h => absurd (ps_not_both cs _ hβ h (ps_w0 cs hp)) id) (fun k u _ h => h) (fun k Q i hk hQ hi hiQ h hu => by
      by_cases he : β = ρ (uu cs χ s C k Q) (simpleRoot i)
      · exact ⟨k, i, hk, hi, he ▸ (step_facts cs χ hM hω hC hQ hi hiQ).1⟩
      · exact h (ps_step cs hβ hu he))
  obtain ⟨j, i, hj, hi, h⟩ := (key 0 (by omega)).1 (by rw [uu_zero]; exact hp)
  have hx := letter_of cs χ hM hω hA hCm hj hi hO h
  have hcC := late_mem cs χ hCm hc
  have hcP := hC.1 c hcC
  rcases lt_trichotomy (s + j : ℤ) c.1 with h1 | h1 | h1
  · rw [(h c hcC).1 h1.le]; exact n2 cs χ hM hω hx.1 hcP.1 (by simp only; omega) (by simp only; omega)
  · rw [(h c hcC).1 h1.le, n1e cs χ hM hω hx.1 hcP.1 h1, ite_eq_right (by rintro e; exact ((mem_Qa cs χ).1 hi).2 (e ▸ hcC))]
  · rw [(h c hcC).2 h1, early_zero cs χ hCm hx hcC h1, neg_zero]

end Late

/-! ### States -/

/-- a state at `u`: a set `X` of letters with the simple roots `α_x` of the chamber of `u` for the group `P` -/
structure St (s : ℤ) (ω : B → B →₀ ℝ) (A : Finset (ℤ × B)) (u : W) (X : Finset (ℤ × B)) (α : ℤ × B → B →₀ ℝ) : Prop where
  lt : ∀ x ∈ X, Letter χ ω s A x
  mem : ∀ x ∈ X, α x ∈ roots cs
  ort : ∀ x ∈ X, Ort cs χ ω A (α x)
  pos : ∀ x ∈ X, Ps cs u (α x)
  dual : ∀ x ∈ X, ∀ y ∈ X, ip M (α x) (ll χ ω y) = if x = y then 1 else 0
  ex : ∀ β ∈ roots cs, Ort cs χ ω A β → β = ∑ x ∈ X, ip M β (ll χ ω x) • α x
  dom : ∀ β ∈ roots cs, Ort cs χ ω A β → Ps cs u β → ∀ x ∈ X, 0 ≤ ip M β (ll χ ω x)

/-- the same type, without projections -/
def Same (ω : B → B →₀ ℝ) (A : Finset (ℤ × B)) (x x' : ℤ × B) : Prop :=
  ∃ g : W, (∀ a ∈ A, ρ g (ll χ ω a) = ll χ ω a) ∧ ρ g (ll χ ω x) - ll χ ω x' ∈ Submodule.span ℝ (ll χ ω '' (A : Set (ℤ × B)))

theorem st_same {A X : Finset (ℤ × B)} {u : W} {i : B} {α : ℤ × B → B →₀ ℝ} (h : St cs χ s ω A (u * cs.simple i) X α) (hδ : ¬ Ort cs χ ω A (ρ u (simpleRoot i))) :
    St cs χ s ω A u X α := by
  have e : u * cs.simple i * cs.simple i = u := by rw [cs.simple_mul_simple_cancel_right]
  have e2 : ρ (u * cs.simple i) (simpleRoot i) = -ρ u (simpleRoot i) := F16.Glue.geometricRepresentation_mul_simple_simpleRoot cs u i
  refine ⟨h.lt, h.mem, h.ort, fun x hx => ?_, h.dual, h.ex, fun β hβ hO hp => h.dom β hβ hO (ps_step cs hβ hp ?_)⟩
  · have := ps_step cs (h.mem x hx) (h.pos x hx) (i := i) (by
      intro e3
      apply hδ
      have := ort_neg cs χ (h.ort x hx)
      rwa [e3, e2, neg_neg] at this)
    rwa [e] at this
  · rintro rfl; exact hδ hO

include hM hω in

theorem st_step {A X : Finset (ℤ × B)} (hA : Fam χ ω s A) {u : W} {i : B} {α : ℤ × B → B →₀ ℝ} (h : St cs χ s ω A (u * cs.simple i) X α) {x : ℤ × B} (hx : Letter χ ω s A x)
    (hl : ll χ ω x = ρ u ((1 / 2 : ℝ) • ω i)) (hδ : Ort cs χ ω A (ρ u (simpleRoot i))) :
    ∃ z0 ∈ X, ip M (ρ u (simpleRoot i)) (ll χ ω z0) = -1 ∧ Same cs χ ω A x z0 ∧ ∃ α', St cs χ s ω A u (insert x (X.erase z0)) α' := by
  set δ := ρ u (simpleRoot i) with hδd
  set σ := u * cs.simple i * u⁻¹ with hσd
  have hδr : δ ∈ roots cs := ⟨u, i, rfl⟩
  have hσ : ∀ v, ρ σ v = v - ip M δ v • δ := fun v => refl_ap cs u i v
  have hσσ : ∀ v, ρ σ (ρ σ v) = v := fun v => by
    rw [← mulA, show σ * σ = u * (cs.simple i * cs.simple i) * u⁻¹ by rw [hσd]; group, cs.simple_mul_simple_self, mul_one, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  have hσip : ∀ v w, ip M (ρ σ v) w = ip M v w - ip M δ v * ip M δ w := fun v w => by rw [hσ, ip_sub, ip_smul]
  have hσadj : ∀ v w, ip M (ρ σ v) w = ip M v (ρ σ w) := fun v w => by rw [← ip_rep cs σ v, hσσ]
  have hσr : ∀ β ∈ roots cs, ρ σ β ∈ roots cs := fun β hβ => F16.Glue.geometricRepresentation_mem_roots cs σ hβ
  have hσO : ∀ β, Ort cs χ ω A β → Ort cs χ ω A (ρ σ β) := fun β hβ a ha => by rw [hσip, hβ a ha, hδ a ha]; ring
  have hval : ρ (u * cs.simple i)⁻¹ (-δ) = simpleRoot i := by
    rw [inv_step, map_neg, hδd, inv_ap, map_neg, F16.Glue.geometricRepresentation_simple_simpleRoot, neg_neg]
  have hs0 : ∀ j, (0 : ℝ) ≤ (simpleRoot i : B →₀ ℝ) j := fun j => by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num
  have hnd : Ps cs (u * cs.simple i) (-δ) := by unfold Ps; rw [hval]; exact hs0
  have hpd : Ps cs u δ := by unfold Ps; rw [hδd, inv_ap]; exact hs0
  have hnr := neg_root cs hδr
  have hnO := ort_neg cs χ hδ
  have hdom := h.dom _ hnr hnO hnd
  have hexp := h.ex _ hnr hnO
  have hc1 : ∀ z ∈ X, 0 < ip M (-δ) (ll χ ω z) → α z = -δ := by
    intro z hz hzp
    have h1 := congrArg (ρ (u * cs.simple i)⁻¹) hexp
    rw [hval, map_sum] at h1
    have h2 : ρ (u * cs.simple i)⁻¹ (α z) = simpleRoot i := by
      refine root_simple cs (F16.Glue.geometricRepresentation_mem_roots cs _ (h.mem z hz)) (h.pos z hz) fun j hj => ?_
      have h3 := congrArg (fun f : B →₀ ℝ => f j) h1
      simp only [sum_ap] at h3
      have h4 : (simpleRoot i : B →₀ ℝ) j = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne hj
      rw [h4] at h3
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw => by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg (hdom w hw) (h.pos w hw j)).1 h3.symm z hz
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h5
      exact (mul_eq_zero.1 h5).resolve_left hzp.ne'
    rw [← ap_inv cs (u * cs.simple i) (α z), h2, ← hval, ap_inv]
  obtain ⟨z0, hz0, hz0p⟩ : ∃ z ∈ X, 0 < ip M (-δ) (ll χ ω z) := by
    by_contra hno
    push Not at hno
    refine F16.Glue.root_ne_zero cs hnr (hexp.trans (Finset.sum_eq_zero fun z hz => ?_))
    rw [le_antisymm (hno z hz) (hdom z hz), zero_smul]
  have hα0 := hc1 z0 hz0 hz0p
  have hδz : ∀ z ∈ X, ip M δ (ll χ ω z) = if z0 = z then -1 else 0 := fun z hz => by
    have h1 := h.dual z0 hz0 z hz
    rw [hα0, ip_neg] at h1
    split_ifs at h1 ⊢ <;> linarith
  have hcoord : ∀ β, ip M β (ll χ ω x) = (ρ u⁻¹ β) i := fun β => by rw [hl, ← ip_om hω, ip_adj]
  have hδx : ip M δ (ll χ ω x) = 1 := by rw [hcoord, hδd, inv_ap]; exact F16.Glue.simpleRoot_apply_self i
  have hxX : x ∉ X := fun hx' => by have := hdom x hx'; rw [ip_neg, hδx] at this; linarith
  have posσ : ∀ β, Ps cs u β → Ps cs (u * cs.simple i) (ρ σ β) := fun β hβ => ps_refl cs hβ
  have posb : ∀ β, Ps cs (u * cs.simple i) β → Ps cs u (ρ σ β) := fun β hβ => by
    unfold Ps at hβ ⊢
    rwa [← mulA, show u⁻¹ * σ = (u * cs.simple i)⁻¹ by rw [hσd, mul_inv_rev, cs.inv_simple]; group]
  have hzz : ∀ β, ∀ z ∈ X.erase z0, ip M (ρ σ β) (ll χ ω z) = ip M β (ll χ ω z) := fun β z hz => by
    rw [hσip, hδz z (Finset.mem_of_mem_erase hz), ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hz)), mul_zero, sub_zero]
  have E : ∀ β ∈ roots cs, Ort cs χ ω A β → β = ip M (ρ σ β) (ll χ ω z0) • δ + ∑ z ∈ X.erase z0, ip M β (ll χ ω z) • ρ σ (α z) := by
    intro β hβ hO
    have h1 := congrArg (ρ σ) (h.ex _ (hσr β hβ) (hσO β hO))
    rw [hσσ, map_sum, ← Finset.add_sum_erase X _ hz0, map_smul, hα0] at h1
    have h2 : ρ σ (-δ) = δ := by
      rw [hσ, ip_neg', ip_root cs hδr]; module
    rw [h2] at h1
    refine h1.trans (congrArg₂ _ rfl (Finset.sum_congr rfl fun z hz => ?_))
    rw [map_smul, hzz β z hz]
  have hn0 : ∀ z ∈ X.erase z0, 0 ≤ ip M (ρ σ (α z)) (ll χ ω x) := fun z hz => by
    rw [hcoord]; exact posb _ (h.pos z (Finset.mem_of_mem_erase hz)) i
  have P1 : ∀ β ∈ roots cs, Ort cs χ ω A β → ip M β (ll χ ω x) = ip M (ρ σ β) (ll χ ω z0) + ∑ z ∈ X.erase z0, ip M β (ll χ ω z) * ip M (ρ σ (α z)) (ll χ ω x) := by
    intro β hβ hO
    conv_lhs => rw [E β hβ hO]
    rw [ip_add, ip_smul, hδx, mul_one, ip_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by rw [ip_smul]
  have domz : ∀ β ∈ roots cs, Ort cs χ ω A β → Ps cs u β → ∀ z ∈ X.erase z0, 0 ≤ ip M β (ll χ ω z) := fun β hβ hO hp z hz => by
    rw [← hzz β z hz]; exact h.dom _ (hσr β hβ) (hσO β hO) (posσ β hp) z (Finset.mem_of_mem_erase hz)
  have zero1 : ∀ β ∈ roots cs, Ort cs χ ω A β → Ps cs u β → ip M β (ll χ ω x) = 0 → ∀ z ∈ X.erase z0, 0 < ip M (ρ σ (α z)) (ll χ ω x) → ip M β (ll χ ω z) = 0 := by
    intro β hβ hO hp h0 z hz hzp
    have h1 := P1 β hβ hO
    have h2 := h.dom _ (hσr β hβ) (hσO β hO) (posσ β hp) z0 hz0
    have h3 : ∀ z ∈ X.erase z0, 0 ≤ ip M β (ll χ ω z) * ip M (ρ σ (α z)) (ll χ ω x) := fun z hz => mul_nonneg (domz β hβ hO hp z hz) (hn0 z hz)
    have h4 := Finset.single_le_sum h3 hz
    have h5 : ip M β (ll χ ω z) * ip M (ρ σ (α z)) (ll χ ω x) = 0 := le_antisymm (by linarith) (h3 z hz)
    exact (mul_eq_zero.1 h5).resolve_right hzp.ne'
  have hn' : ∀ z ∈ X.erase z0, ip M (ρ σ (α z)) (ll χ ω x) = 0 := by
    intro z hz
    by_contra hne
    have hzp := lt_of_le_of_ne (hn0 z hz) (Ne.symm hne)
    have hzX := Finset.mem_of_mem_erase hz
    obtain ⟨μ, hμ⟩ := D2 cs χ hM hω hA hx (v := ll χ ω z) fun β hβ hO h0 => by
      rcases ps_dich cs u hβ with hp | hp
      · exact zero1 β hβ hO hp h0 z hz hzp
      · have := zero1 (-β) (neg_root cs hβ) (ort_neg cs χ hO) hp (by rw [ip_neg, h0, neg_zero]) z hz hzp
        rw [ip_neg] at this; linarith
    have h1 := ort_span cs χ hδ hμ
    rw [ip_sub', ip_smul_r, hδx, hδz z hzX, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hz))] at h1
    have hμ0 : μ = 0 := by linarith
    have h2 := ort_span cs χ (hσO _ (h.ort z hzX)) hμ
    rw [ip_sub', ip_smul_r, hzz _ z hz, h.dual z hzX z hzX, ite_eq_left rfl, hμ0] at h2
    linarith
  have P2 : ∀ β ∈ roots cs, Ort cs χ ω A β → ip M β (ll χ ω x) = ip M (ρ σ β) (ll χ ω z0) := fun β hβ hO => by
    rw [P1 β hβ hO, Finset.sum_eq_zero fun z hz => by rw [hn' z hz, mul_zero], add_zero]
  have hxE : x ∉ X.erase z0 := fun hx' => hxX (Finset.mem_of_mem_erase hx')
  have hne : ∀ z ∈ X.erase z0, z ≠ x := fun z hz e => hxE (e ▸ hz)
  refine ⟨z0, hz0, by rw [hδz z0 hz0, ite_eq_left rfl], ⟨σ, fun a ha => by rw [hσ, hδ a ha, zero_smul, sub_zero], D1 cs χ hM hω hA fun β hβ hO => ?_⟩,
    fun z => if z = x then δ else ρ σ (α z), ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy z hz => ?_, fun β hβ hO => ?_, fun β hβ hO hp y hy => ?_⟩⟩
  · rw [ip_sub', ← hσadj, P2 _ (hσr β hβ) (hσO β hO), hσσ, sub_self]
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx
    · exact h.lt y (Finset.mem_of_mem_erase hy)
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · simp only [if_true]; exact hδr
    · simp only [hne y hy, if_false]; exact hσr _ (h.mem y (Finset.mem_of_mem_erase hy))
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · simp only [if_true]; exact hδ
    · simp only [hne y hy, if_false]; exact hσO _ (h.ort y (Finset.mem_of_mem_erase hy))
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · simp only [if_true]; exact hpd
    · simp only [hne y hy, if_false]; exact posb _ (h.pos y (Finset.mem_of_mem_erase hy))
  · rcases Finset.mem_insert.1 hy with hy' | hy' <;> rcases Finset.mem_insert.1 hz with hz' | hz'
    · simp only [hy', hz', if_true]; exact hδx
    · simp only [hy', if_true, (hne z hz').symm, if_false]; rw [hδz z (Finset.mem_of_mem_erase hz'), ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hz'))]
    · simp only [hz', hne y hy', if_false]; exact hn' y hy'
    · simp only [hne y hy', if_false]; rw [hzz _ z hz']; exact h.dual y (Finset.mem_of_mem_erase hy') z (Finset.mem_of_mem_erase hz')
  · rw [Finset.sum_insert hxE]
    simp only [if_true]
    rw [P2 β hβ hO]
    refine (E β hβ hO).trans (congrArg₂ _ rfl (Finset.sum_congr rfl fun z hz => ?_))
    simp only [hne z hz, if_false]
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [hcoord]; exact hp i
    · exact domz β hβ hO hp y hy

end State

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-! ### The type relation -/

theorem fix_span {A : Finset (ℤ × B)} {g : W} (h : ∀ a ∈ A, ρ g (ll χ ω a) = ll χ ω a) {v : B →₀ ℝ} (hv : v ∈ Submodule.span ℝ (ll χ ω '' (A : Set (ℤ × B)))) : ρ g v = v := by
  refine Submodule.span_induction (p := fun w _ => ρ g w = w) ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb]) (fun r a _ ha => by rw [map_smul, ha]) hv
  rintro _ ⟨a, ha, rfl⟩; exact h a ha

theorem same_refl (A : Finset (ℤ × B)) (x : ℤ × B) : Same cs χ ω A x x :=
  ⟨1, fun a _ => F16.Glue.geometricRepresentation_one_apply cs _, by rw [F16.Glue.geometricRepresentation_one_apply, sub_self]; exact Submodule.zero_mem _⟩

theorem same_symm {A : Finset (ℤ × B)} {x y : ℤ × B} (h : Same cs χ ω A x y) : Same cs χ ω A y x := by
  obtain ⟨g, h1, h2⟩ := h
  have h3 : ∀ a ∈ A, ρ g⁻¹ (ll χ ω a) = ll χ ω a := fun a ha => by conv_lhs => rw [← h1 a ha, inv_ap]
  refine ⟨g⁻¹, h3, ?_⟩
  have h4 := fix_span cs χ h3 h2
  rw [map_sub, inv_ap] at h4
  rw [show ρ g⁻¹ (ll χ ω y) - ll χ ω x = -(ll χ ω x - ρ g⁻¹ (ll χ ω y)) by abel, h4]
  exact Submodule.neg_mem _ h2

theorem same_trans {A : Finset (ℤ × B)} {x y z : ℤ × B} (h : Same cs χ ω A x y) (h' : Same cs χ ω A y z) : Same cs χ ω A x z := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h1', h2'⟩ := h'
  refine ⟨g' * g, fun a ha => by rw [mulA, h1 a ha, h1' a ha], ?_⟩
  have h3 := fix_span cs χ h1' h2
  rw [map_sub] at h3
  have h4 : ρ (g' * g) (ll χ ω x) - ll χ ω z = (ρ g (ll χ ω x) - ll χ ω y) + (ρ g' (ll χ ω y) - ll χ ω z) := by rw [mulA, ← h3]; abel
  rw [h4]; exact Submodule.add_mem _ h2 h2'

/-- the orthogonal projection exists -/
theorem ex_proj (A : Finset (ℤ × B)) (x : ℤ × B) : ∃ p, IsProj χ ω A x p := by
  classical
  let U : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ (ll χ ω '' (A : Set (ℤ × B)))
  have hr : (gf).IsRefl := fun u v h => by rw [F16.Glue.geometricForm_comm]; exact h
  have hnd : ((gf).restrict U).Nondegenerate := by
    have key : ∀ m : U, (∀ n : U, (gf).restrict U m n = 0) → m = 0 := fun m hm => by
      by_contra hne
      have := F16.Glue.geometricForm_pos cs (m : B →₀ ℝ) (fun e => hne (Subtype.ext e))
      exact this.ne' (hm m)
    exact ⟨key, fun m hm => key m fun n => by
      have := hm n
      show gf (m : B →₀ ℝ) (n : B →₀ ℝ) = 0
      rw [F16.Glue.geometricForm_comm]; exact this⟩
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hr hnd
  have hx : ll χ ω x ∈ U ⊔ (gf).orthogonal U := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, p, hp, e⟩ := Submodule.mem_sup.1 hx
  refine ⟨p, fun a ha => ?_, by rw [← e, add_sub_cancel_right]; exact hu⟩
  have := hp (ll χ ω a) (Submodule.subset_span ⟨a, ha, rfl⟩)
  unfold ip; rw [F16.Glue.geometricForm_comm]
  have h2 : gf (ll χ ω a) p = 0 := this
  rw [h2, mul_zero]

theorem same_iff (A : Finset (ℤ × B)) (x y : ℤ × B) : SameType χ ω A x y ↔ Same cs χ ω A x y := by
  constructor
  · rintro ⟨g, p, p', h1, h2, h3, h4⟩
    refine ⟨g, h1, ?_⟩
    have h5 := fix_span cs χ h1 h2.2
    have h6 : ρ g (ll χ ω x) - ll χ ω y = (ll χ ω x - p) - (ll χ ω y - p') := by rw [← h5, map_sub, h4]; abel
    rw [h6]; exact Submodule.sub_mem _ h2.2 h3.2
  · rintro ⟨g, h1, h2⟩
    obtain ⟨p, hp⟩ := ex_proj cs χ (ω := ω) A x
    refine ⟨g, p, ρ g p, h1, hp, ⟨fun a ha => ?_, ?_⟩, rfl⟩
    · conv_lhs => rw [← h1 a ha, ip_rep]
      exact hp.1 a ha
    · have h5 := fix_span cs χ h1 hp.2
      have h6 : ll χ ω y - ρ g p = (ll χ ω x - p) - (ρ g (ll χ ω x) - ll χ ω y) := by rw [← h5, map_sub]; abel
      rw [h6]; exact Submodule.sub_mem _ hp.2 h2

/-! ### The states along the walk -/

variable {s : ℤ} {A C : Finset (ℤ × B)} (hA : Fam χ ω s A) (hCm : ∀ x, x ∈ C ↔ x ∈ A ∨ Late cs χ ω s A x) (hC : Fam χ ω s C) (hn : C.card = Fintype.card B)

/-- the induction clause: a state at `u`, with the times and the types of its letters -/
def SP (s : ℤ) (ω : B → B →₀ ℝ) (A : Finset (ℤ × B)) (k : ℕ) (u : W) : Prop :=
  ∃ (X : Finset (ℤ × B)) (α : ℤ × B → B →₀ ℝ), St cs χ s ω A u X α ∧ (∀ x ∈ X, Late cs χ ω s A x ∨ s + k ≤ x.1) ∧
    ∀ x ∈ X, ∃ c, Late cs χ ω s A c ∧ Same cs χ ω A x c ∧ (x = c ∨ x.1 < c.1)

include hM hω hA hCm hC hn in
theorem sp_end : SP cs χ s ω A (χ.order + 2) (Fs χ s * F16.longest cs Set.univ) := by
  classical
  have hAC : A ⊆ C := fun a ha => (hCm a).2 (Or.inl ha)
  have hX : ∀ x, x ∈ C \ A ↔ Late cs χ ω s A x := fun x => by
    rw [Finset.mem_sdiff, hCm]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h.1.2.2.2.1⟩⟩
  have hO : ∀ x ∈ C \ A, Ort cs χ ω A (bc cs χ s C x) := fun x hx => bc_ort cs χ hM hω hC hAC (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
  have hdual : ∀ x ∈ C \ A, ∀ y ∈ C \ A, ip M (bc cs χ s C x) (ll χ ω y) = if x = y then 1 else 0 := fun x hx y hy =>
    bc_dual cs χ hM hω hC (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hy).1
  refine ⟨C \ A, bc cs χ s C, ⟨fun x hx => ((hX x).1 hx).1, fun x _ => bc_root cs χ C x, hO, fun x hx => ?_, hdual, fun β _ hβ => ?_, fun β hβr hβ hp x hx => ?_⟩,
    fun x hx => Or.inl ((hX x).1 hx), fun x hx => ⟨x, (hX x).1 hx, same_refl cs χ A x, Or.inl rfl⟩⟩
  · rcases ps_dich cs (Fs χ s) (bc_root cs χ (s := s) C x) with h | h
    · have := lem2 cs χ hM hω hA hCm hC hn (bc_root cs χ C x) (hO x hx) h ((hX x).1 hx)
      rw [hdual x hx x hx, ite_eq_left rfl] at this; linarith
    · have := ps_w0 cs h; rwa [neg_neg] at this
  · conv_lhs => rw [exp_bc cs χ hM hω hC hn β, ← Finset.sum_sdiff hAC]
    rw [add_eq_left]
    exact Finset.sum_eq_zero fun a ha => by rw [hβ a ha, zero_smul]
  · rcases ps_dich cs (Fs χ s) hβr with h | h
    · exact absurd (ps_not_both cs _ hβr hp (ps_w0 cs h)) id
    · have := lem2 cs χ hM hω hA hCm hC hn (neg_root cs hβr) (ort_neg cs χ hβ) h ((hX x).1 hx)
      rw [ip_neg] at this; linarith

include hM hω hA hCm hC in
/-- the step of the walk for a letter -/
theorem sp_step {k : ℕ} {Q : Finset B} {i : B} (hk : k ≤ χ.order + 1) (hQ : Q ⊆ Qa cs χ C (s + k)) (hi : i ∈ Qa cs χ C (s + k)) (hiQ : i ∉ Q)
    (h : SP cs χ s ω A k (uu cs χ s C k Q * cs.simple i)) :
    SP cs χ s ω A k (uu cs χ s C k Q) ∧ (Letter χ ω s A (s + k, i) → ∃ c, Late cs χ ω s A c ∧ Same cs χ ω A (s + k, i) c ∧ s + k < c.1) := by
  classical
  obtain ⟨X, α, hS, hT, hU⟩ := h
  obtain ⟨S1, S2, S3⟩ := step_facts cs χ hM hω hC hQ hi hiQ
  obtain ⟨hp, hxC⟩ := (mem_Qa cs χ).1 hi
  by_cases hδ : Ort cs χ ω A (ρ (uu cs χ s C k Q) (simpleRoot i))
  · have hx := letter_of cs χ hM hω hA hCm hk hi hδ S1
    have hl := S2 fun c hc hlt => early_zero cs χ hCm hx hc hlt
    obtain ⟨z, hz, z1, z2, α', hS'⟩ := st_step cs χ hM hω hA hS hx hl hδ
    have hδx : ip M (ρ (uu cs χ s C k Q) (simpleRoot i)) (ll χ ω (s + k, i)) = 1 := by
      rw [hl, ip_rep, ip_om hω]; exact F16.Glue.simpleRoot_apply_self i
    have hzt : s + k < z.1 := by
      have hzL := hS.lt z hz
      by_contra hlt
      have hz0 : ip M (ρ (uu cs χ s C k Q) (simpleRoot i)) (ll χ ω z) = 0 := by
        by_cases hzC : z ∈ C
        · rcases eq_or_lt_of_le (not_lt.1 hlt) with h1 | h1
          · rw [(S1 z hzC).1 h1.ge, n1e cs χ hM hω hp hzL.1 h1.symm, ite_eq_right (by rintro e; exact hxC (e ▸ hzC))]
          · rw [(S1 z hzC).2 h1, early_zero cs χ hCm hx hzC h1, neg_zero]
        · have h1 : s + k ≤ z.1 := (hT z hz).resolve_left fun h => hzC (late_mem cs χ hCm h)
          have h2 : z.1 = s + k := le_antisymm (not_lt.1 hlt) h1
          have h3 : z = (s + (k : ℤ), z.2) := by rw [← h2]
          have h4 : z.2 ≠ i := fun e => by rw [h3, e, hδx] at z1; linarith
          rw [h3]
          exact S3 z.2 h4 (h3 ▸ hzL.1) fun c hc hlt' => early_zero cs χ hCm (h3 ▸ hzL) hc hlt'
      rw [hz0] at z1; linarith
    have hnew : ∃ c, Late cs χ ω s A c ∧ Same cs χ ω A (s + k, i) c ∧ s + k < c.1 := by
      obtain ⟨c, c1, c2, c3⟩ := hU z hz
      exact ⟨c, c1, same_trans cs χ z2 c2, by rcases c3 with rfl | c3 <;> omega⟩
    refine ⟨⟨_, α', hS', fun y hy => ?_, fun y hy => ?_⟩, fun _ => hnew⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Or.inr le_rfl
      · exact hT y (Finset.mem_of_mem_erase hy)
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · obtain ⟨c, c1, c2, c3⟩ := hnew; exact ⟨c, c1, c2, Or.inr c3⟩
      · exact hU y (Finset.mem_of_mem_erase hy)
  · refine ⟨⟨X, α, st_same cs χ hS hδ, hT, hU⟩, fun hx => absurd (fun a ha => ?_) hδ⟩
    have haC := (hCm a).2 (Or.inl ha)
    rcases le_or_gt (s + k : ℤ) a.1 with h1 | h1
    · rw [(S1 a haC).1 h1]; exact (hx.2.2.2.2 a ha).1 h1
    · rw [(S1 a haC).2 h1, (hx.2.2.2.2 a ha).2 h1.le, neg_zero]

include hM hω hA hCm hC hn in
/-- a state at every chamber of the walk -/
theorem sp_all : ∀ k, k ≤ χ.order + 2 → SP cs χ s ω A k (uu cs χ s C k ∅) ∧ (k ≤ χ.order + 1 → ∀ Q ⊆ Qa cs χ C (s + k), SP cs χ s ω A k (uu cs χ s C k Q)) :=
  walk_ind cs χ hM hω hC hn (P := SP cs χ s ω A) (sp_end cs χ hM hω hA hCm hC hn)
    (fun k u _ ⟨X, α, h1, h2, h3⟩ => ⟨X, α, h1, fun x hx => (h2 x hx).imp id fun h => by push_cast at h; omega, h3⟩)
    fun k Q i hk hQ hi hiQ h => (sp_step cs χ hM hω hA hCm hC hk hQ hi hiQ h).1

include hM hω hA hCm hC hn in
/-- a letter that is not late has the type of a late letter with a larger time -/
theorem type_late {x : ℤ × B} (hx : Letter χ ω s A x) (hxC : ¬ Late cs χ ω s A x) : ∃ c, Late cs χ ω s A c ∧ Same cs χ ω A x c ∧ x.1 < c.1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x.1 = s + k := ⟨(x.1 - s).toNat, by have := hx.2.1; omega⟩
  have hx' : x = (s + (k : ℤ), x.2) := by rw [← hk]
  have hk' : k ≤ χ.order + 1 := by have := hx.2.2.1; omega
  have hi : x.2 ∈ Qa cs χ C (s + k) := (mem_Qa cs χ).2 ⟨hx' ▸ hx.1, fun h => by
    rw [← hx', hCm] at h
    exact h.elim (fun h => hx.2.2.2.1 h) hxC⟩
  have h1 := (sp_all cs χ hM hω hA hCm hC hn k (by omega)).2 hk' {x.2} (Finset.singleton_subset_iff.2 hi)
  have h2 : uu cs χ s C k {x.2} = uu cs χ s C k ∅ * cs.simple x.2 := by
    have := uu_insert cs χ (s := s) (C := C) k (Q := ∅) (i := x.2) (Finset.notMem_empty _) (by
      intro j hj; rw [insert_empty_eq, Finset.mem_singleton] at hj; subst hj; exact Qa_pl cs χ _ _ hi)
    rwa [insert_empty_eq] at this
  rw [h2] at h1
  obtain ⟨c, c1, c2, c3⟩ := (sp_step cs χ hM hω hA hCm hC hk' (Finset.empty_subset _) hi (Finset.notMem_empty _) h1).2 (hx' ▸ hx)
  exact ⟨c, c1, by rw [hx']; exact c2, by rw [hk]; exact c3⟩

include hM hω hA hCm hC hn in
/-- two late letters of one type are equal -/
theorem late_unique {c c' : ℤ × B} (hc : Late cs χ ω s A c) (hc' : Late cs χ ω s A c') (h : Same cs χ ω A c c') : c = c' := by
  classical
  obtain ⟨g, h1, h2⟩ := h
  have hAC : A ⊆ C := fun a ha => (hCm a).2 (Or.inl ha)
  obtain ⟨d, β, d1, d2, d3⟩ := fix_cone_set cs (Fs χ s) (A.image (ll χ ω)) (lam := ll χ ω c) (g := g)
    (fun β hβ hp hO => lem2 cs χ hM hω hA hCm hC hn hβ (fun a ha => hO _ (Finset.mem_image_of_mem _ ha)) hp hc)
    (fun v hv => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv; exact h1 a ha)
  have hO : ∀ i, d i ≠ 0 → Ort cs χ ω A (β i) := fun i hi a ha => (d2 i hi).2.2 _ (Finset.mem_image_of_mem _ ha)
  have k1 : ip M (ρ g (ll χ ω c) - ll χ ω c) (ll χ ω c) ≤ 0 := by
    rw [d3, ip_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [ip_smul]
    by_cases hi : d i = 0
    · rw [hi, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (d1 i) (lem2 cs χ hM hω hA hCm hC hn (d2 i hi).1 (hO i hi) (d2 i hi).2.1 hc)
  have k2 : ip M (ρ g (ll χ ω c) - ll χ ω c) (ρ g (ll χ ω c)) ≤ 0 := by
    conv_lhs => rw [d3]
    rw [ip_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [ip_smul]
    by_cases hi : d i = 0
    · rw [hi, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (d1 i) ?_
      have h3 := ort_span cs χ (hO i hi) h2
      rw [ip_sub'] at h3
      have h4 := lem2 cs χ hM hω hA hCm hC hn (d2 i hi).1 (hO i hi) (d2 i hi).2.1 hc'
      linarith
  have k3 : ip M (ρ g (ll χ ω c)) (ρ g (ll χ ω c)) = ip M (ll χ ω c) (ll χ ω c) := ip_rep cs g _ _
  have k4 : ρ g (ll χ ω c) - ll χ ω c = 0 := by
    refine ip_self cs ?_
    rw [ip_sub] at k1 k2
    have k5 := ip_symm (M := M) (ρ g (ll χ ω c)) (ll χ ω c)
    rw [ip_sub', ip_sub, ip_sub]; linarith
  rw [sub_eq_zero.1 k4] at h2
  have hcC := late_mem cs χ hCm hc
  have k6 := ort_span cs χ (bc_ort cs χ hM hω hC hAC hcC hc.1.2.2.2.1) h2
  rw [ip_sub', bc_dual cs χ hM hω hC hcC hcC, bc_dual cs χ hM hω hC hcC (late_mem cs χ hCm hc'), ite_eq_left rfl] at k6
  by_contra hne
  rw [ite_eq_right hne] at k6; linarith

include hM hω hA hCm hC hn in
/-- the late letters are the last letters -/
theorem last_iff (x : ℤ × B) : IsLast χ ω s A x ↔ Late cs χ ω s A x := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hL
    obtain ⟨c, c1, c2, c3⟩ := type_late cs χ hM hω hA hCm hC hn h1 hL
    have := h2 c c1.1 ((same_iff cs χ A x c).2 c2); omega
  · intro h
    refine ⟨h.1, fun y hy hxy => ?_⟩
    have h1 := (same_iff cs χ A x y).1 hxy
    by_cases hL : Late cs χ ω s A y
    · rw [late_unique cs χ hM hω hA hCm hC hn h hL h1]
    · obtain ⟨c, c1, c2, c3⟩ := type_late cs χ hM hω hA hCm hC hn hy hL
      have := late_unique cs χ hM hω hA hCm hC hn h c1 (same_trans cs χ h1 c2)
      rw [this]; exact c3.le

include hM hω hA hCm hC hn in
theorem one_last {x : ℤ × B} (hx : Letter χ ω s A x) : ∃! c, IsLast χ ω s A c ∧ SameType χ ω A x c := by
  have hl := last_iff cs χ hM hω hA hCm hC hn
  obtain ⟨c, c1, c2⟩ : ∃ c, Late cs χ ω s A c ∧ Same cs χ ω A x c := by
    by_cases hL : Late cs χ ω s A x
    · exact ⟨x, hL, same_refl cs χ A x⟩
    · obtain ⟨c, c1, c2, -⟩ := type_late cs χ hM hω hA hCm hC hn hx hL; exact ⟨c, c1, c2⟩
  refine ⟨c, ⟨(hl c).2 c1, (same_iff cs χ A x c).2 c2⟩, fun c' ⟨h1, h2⟩ => ?_⟩
  exact late_unique cs χ hM hω hA hCm hC hn ((hl c').1 h1) c1 (same_trans cs χ (same_symm cs χ ((same_iff cs χ A x c').1 h2)) c2)

include hM hω hA hCm hC hn in
/-- (R) for a vector `y` in the closed chamber of the walk -/
theorem cut_set {k : ℕ} (hk : k ≤ χ.order + 2) {y : B →₀ ℝ} {j : B} (hy : y = ρ (uu cs χ s C k ∅) ((1 / 2 : ℝ) • ω j)) :
    ∃ S : Finset (ℤ × B), (∀ x ∈ S, Letter χ ω s A x) ∧ ∀ β ∈ roots cs, Ort cs χ ω A β → (ip M β y = 0 ↔ ∀ x ∈ S, ip M β (ll χ ω x) = 0) := by
  classical
  obtain ⟨X, α, hS, -, -⟩ := (sp_all cs χ hM hω hA hCm hC hn k hk).1
  have hc : ∀ β, Ps cs (uu cs χ s C k ∅) β → 0 ≤ ip M β y := fun β hβ => by
    rw [hy, ← ip_adj, ip_om hω]; exact hβ j
  refine ⟨X.filter fun x => ip M (α x) y ≠ 0, fun x hx => hS.lt x (Finset.mem_filter.1 hx).1, fun β hβ hO => ?_⟩
  have hsum : ip M β y = ∑ x ∈ X, ip M β (ll χ ω x) * ip M (α x) y := by
    conv_lhs => rw [hS.ex β hβ hO]
    rw [ip_sum]; exact Finset.sum_congr rfl fun x _ => ip_smul _ _ _
  constructor
  · intro h0 x hx
    obtain ⟨hxX, hxy⟩ := Finset.mem_filter.1 hx
    have key : ∀ β ∈ roots cs, Ort cs χ ω A β → Ps cs (uu cs χ s C k ∅) β → ip M β y = 0 → ip M β (ll χ ω x) = 0 := by
      intro β hβ hO hp h0
      have h1 : ip M β y = ∑ x ∈ X, ip M β (ll χ ω x) * ip M (α x) y := by
        conv_lhs => rw [hS.ex β hβ hO]
        rw [ip_sum]; exact Finset.sum_congr rfl fun x _ => ip_smul _ _ _
      rw [h0] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun z hz => mul_nonneg (hS.dom β hβ hO hp z hz) (hc _ (hS.pos z hz))).1 h1.symm x hxX
      exact (mul_eq_zero.1 h2).resolve_right hxy
    rcases ps_dich cs (uu cs χ s C k ∅) hβ with hp | hp
    · exact key β hβ hO hp h0
    · have := key (-β) (neg_root cs hβ) (ort_neg cs χ hO) hp (by rw [ip_neg, h0, neg_zero])
      rw [ip_neg] at this; linarith
  · intro h
    rw [hsum]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hxy : ip M (α x) y = 0
    · rw [hxy, mul_zero]
    · rw [h x (Finset.mem_filter.2 ⟨hx, hxy⟩), zero_mul]

theorem ltwo : LTWO := by
  intro B W _ _ M _ _ cs hM χ ω hω s A hA x hx ht
  obtain ⟨C, hCm, hC, hn⟩ := core_set cs χ hM hω hA
  exact (last_iff cs χ hM hω hA hCm hC hn x).2 ⟨hx, fun y hy hlt => n3 cs χ hM hω hx.1 hy.1 (Or.inl (by have := hy.2.2.1; omega))⟩

end Main

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-! ### Places and lifts of labels -/

include hM in
theorem bt_shf {st : B → B} (hst : FANJOIN.IsStar cs st) (x : ℤ × B) (m : ℤ) : FANJOIN.bt χ (FANJOIN.shf χ st m x) = lft χ m (FANJOIN.bt χ x) := by
  have hT : ∀ y, FANJOIN.bt χ (FANJOIN.T cs χ st y) = lft χ 1 (FANJOIN.bt χ y) := fun y => by
    unfold FANJOIN.bt
    rw [FANJOIN.dd_T cs χ hM hst, show (1 : ℤ) = 0 + 1 by norm_num, FANFLIP.lft_succ, FANFLIP.lft_zero, map_neg]
    show -ρ (χ.prod false) (ρ (χ.prod false * χ.prod true) (dd χ y)) = _
    rw [mulA, mulA, c0c0, c0c0]
  induction m using Int.induction_on with
  | zero => rw [FANJOIN.shf_zero, FANFLIP.lft_zero]
  | succ n ih => rw [FANJOIN.shf_succ cs χ hst, hT, ih, ← FANTWO.lft_add, add_comm]
  | pred n ih =>
    have h := hT (FANJOIN.shf χ st (-n - 1) x)
    rw [← FANJOIN.shf_succ cs χ hst, sub_add_cancel, ih] at h
    have h2 := congrArg (lft χ (-1)) h
    rw [← FANTWO.lft_add, ← FANTWO.lft_add, show (-1 : ℤ) + 1 = 0 by norm_num, FANFLIP.lft_zero] at h2
    rw [← h2]; congr 1; ring

include hM hω in
/-- a place is a lift of its label -/
theorem place_lab {st : B → B} (hst : FANJOIN.IsStar cs st) {x : ℤ × B} (hx : Pl χ x) :
    FANJOIN.lab χ st x ∈ aPos cs ∧ x.1 = time χ (FANJOIN.lab χ st x) (FANJOIN.num χ x) ∧
      dd χ x = ρ (χ.prod false) (lft χ (FANJOIN.num χ x) (FANJOIN.lab χ st x)) := by
  have hr := FANJOIN.rep_range cs χ (st := st) x
  have h1 := ((FANPLACE.roots B W M cs hM χ ω hω st hst (FANJOIN.bt χ) (fun _ => rfl)).2.1 _ (FANJOIN.pl_shf cs χ hM hst hx (-FANJOIN.num χ x)) hr.1 hr.2).1
  refine ⟨FANJOIN.lab_mem cs χ hM hω hst hx, ?_, ?_⟩
  · unfold time FANJOIN.lab
    rw [h1]; unfold FANJOIN.shf; simp only; ring
  · unfold FANJOIN.lab
    rw [bt_shf cs χ hM hst, ← FANTWO.lft_add, add_neg_cancel, FANFLIP.lft_zero]
    unfold FANJOIN.bt; rw [c0c0]

include hM hω in
/-- each lift of a label is a place -/
theorem ex_lift {v : B →₀ ℝ} (hv : v ∈ aPos cs) (m : ℤ) :
    ∃ x, Pl χ x ∧ x.1 = time χ v m ∧ dd χ x = ρ (χ.prod false) (lft χ m v) ∧ ll χ ω x = ρ (χ.prod false) (lft χ m (xv χ v)) := by
  obtain ⟨i, h1, h2⟩ := (SGINST.mem_Frm cs χ).1 (FANTRUNC.mem_Fr cs χ hM hv m)
  have hp : Pl χ (time χ v m, i) := h1
  exact ⟨(time χ v m, i), hp, rfl, by rw [dd_rt, h2], by rw [ll_xv cs χ hω hp, ← FANTRUNC.X_lft cs χ, h2]⟩

variable {s : ℤ} {A C : Finset (ℤ × B)}

include hM hω in
/-- a set of `n` compatible places is the set of the lifts in the window of the labels of a cluster -/
theorem labels (hC : Fam χ ω s C) (hn : C.card = Fintype.card B) : ∃ a, Lists χ a ∧ ∀ x, x ∈ C ↔ (Lif χ a x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) := by
  classical
  obtain ⟨st, hst⟩ := ex_st cs
  have hm : ∀ x ∈ C, FANJOIN.lab χ st x ∈ aPos cs := fun x hx => FANJOIN.lab_mem cs χ hM hω hst (hC.1 x hx).1
  have key : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y.1 ≤ x.1 → FANJOIN.lab χ st x ≠ FANJOIN.lab χ st y ∧ Compat χ (FANJOIN.lab χ st x) (FANJOIN.lab χ st y) := fun x hx y hy hne hle => by
    have h := FANJOIN.compat_lab cs χ hM hω hst (hC.1 x hx).1 (hC.1 y hy).1 hne (by omega) (by have h1 := (hC.1 x hx).2.2; have h2 := (hC.1 y hy).2.1; omega)
    exact ⟨h.1, h.2.2 (hC.2 x hx y hy hne hle)⟩
  have hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → FANJOIN.lab χ st x ≠ FANJOIN.lab χ st y ∧ Compat χ (FANJOIN.lab χ st x) (FANJOIN.lab χ st y) := fun x hx y hy hne => by
    rcases le_total y.1 x.1 with h | h
    · exact key x hx y hy hne h
    · obtain ⟨h1, h2⟩ := key y hy x hx hne.symm h
      exact ⟨h1.symm, ((FANJOIN.compat_props cs χ hM).2 _ (hm y hy) _ (hm x hx)).1 h2⟩
  have hinj : Set.InjOn (FANJOIN.lab χ st) (C : Set (ℤ × B)) := fun x hx y hy e => by by_contra hne; exact (hcl x hx y hy hne).1 e
  have hD : IsCluster χ (C.image (FANJOIN.lab χ st)) := by
    refine (F76.OneSheet.isCluster_iff cs χ _).2 ⟨(F44.Bridge.mem_gammaC_iff χ _).2 ⟨fun v hv => ?_, fun v hv w hw hne => ?_⟩, by rw [Finset.card_image_of_injOn hinj, hn]⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv; exact hm x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      exact (hcl x hx y hy fun e => hne (by rw [e])).2
  obtain ⟨a, ha, hi⟩ := FANCHAR.exists_list cs χ hD
  refine ⟨a, ha, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨p1, p2, p3⟩ := place_lab cs χ hM hω hst (hC.1 x hx).1
    have h1 : FANJOIN.lab χ st x ∈ Finset.univ.image a := by rw [hi]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 h1
    exact ⟨⟨(hC.1 x hx).1, i, FANJOIN.num χ x, by rw [e]; exact p2, by rw [e]; exact p3⟩, (hC.1 x hx).2.1, (hC.1 x hx).2.2⟩
  · rintro ⟨⟨hp, i, m, h1, h2⟩, h3, h4⟩
    have h5 : a i ∈ C.image (FANJOIN.lab χ st) := by rw [← hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h5
    obtain ⟨p1, p2, p3⟩ := place_lab cs χ hM hω hst (hC.1 y hy).1
    rw [e] at p2 p3
    have hmy : m = FANJOIN.num χ y := FANTWO.time_inj cs χ (v := a i) (s := s) (by rw [← h1]; exact h3) (by rw [← h1]; exact h4)
      (by rw [← p2]; exact (hC.1 y hy).2.1) (by rw [← p2]; exact (hC.1 y hy).2.2)
    have hxy : x = y := by
      refine place_eq cs χ (by rw [h1, p2, hmy]) ?_
      have h6 : dd χ x = dd χ y := by rw [h2, p3, hmy]
      rw [dd_rt, dd_rt] at h6
      exact F16.Glue.geometricRepresentation_apply_injective cs _ h6
    rw [hxy]; exact hy

theorem lone : LONE := by
  intro B W _ _ M _ _ cs hM χ ω hω s A hA
  obtain ⟨C, hCm, hC, hn⟩ := core_set cs χ hM hω hA
  obtain ⟨a, ha, h⟩ := labels cs χ hM hω hC hn
  exact ⟨fun x hx => one_last cs χ hM hω hA hCm hC hn hx, a, ha, fun x => by rw [last_iff cs χ hM hω hA hCm hC hn, ← hCm]; exact h x⟩

theorem rcut : RCUT := by
  intro B W _ _ M _ _ cs hM χ ω hω s A hA a ha0 a' G ha' hG j m h1 h2
  obtain ⟨ha, hax⟩ := ha0
  obtain ⟨C, hCm, hC, hn⟩ := core_set cs χ hM hω hA
  have hCa : ∀ x, x ∈ C ↔ (Lif χ a x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) := fun x => by rw [hCm, ← last_iff cs χ hM hω hA hCm hC hn]; exact hax x
  obtain ⟨T, hT⟩ : ∃ T, T = time χ (a' j) m := ⟨_, rfl⟩
  rw [← hT] at h1 h2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (s + k : ℤ) = T + 1 := ⟨(T + 1 - s).toNat, by omega⟩
  obtain ⟨b, b1, b2, -, b4⟩ := ex_lift cs χ hM hω (FANCHAR.mem_ap cs χ ha' j) m
  rw [← hT] at b2
  have hlp : ∀ (v : B →₀ ℝ) (p : ℤ) (x : ℤ × B), ll χ ω x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ p (xv χ v)) →
      ll χ ω (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FANCUTF.gam χ (lft χ p (xv χ v))) := fun v p x h => by
    rw [ll_2, h]
    show F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) _ = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) _)
    rw [mulA, mulA]
  refine cut_set cs χ hM hω hA hCm hC hn (k := k) (by omega) (j := b.2) ?_
  have e1 : F16.CoxeterSystem.geometricRepresentation cs (uu cs χ s C k ∅) ((1 / 2 : ℝ) • ω b.2) =
      F16.CoxeterSystem.geometricRepresentation cs (mm cs χ s C k) (ll χ ω (b.1 + 2, b.2)) := by
    unfold uu
    have e3 : χ.colour b.2 = decide ((T + 1 + 1) % 2 = 1) := by
      have h3 : χ.colour b.2 = decide (b.1 % 2 = 1) := b1
      rw [h3, b2]; congr 1; exact propext (by omega)
    rw [mulA, mulA, Re_ap cs χ (by simp), Rr_empty, hk, Fw cs χ hω e3, b2, show T + 1 + 1 = T + 2 by ring]
  have e2 : FANCUTF.gam χ (lft χ m (xv χ (a' j))) = ∑ i, G i j • FANCUTF.gam χ (lft χ (m + num χ (a i) (a' j)) (xv χ (a i))) := by
    rw [FANCUTF.xexp cs χ hM (FANTWO.expl cs χ hG j m), FANCUTF.gam_sum]
  rw [e1, hlp _ _ _ b4, e2]
  unfold FANTWO.yG FANCUTF.yv
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_smul, map_smul, map_smul]
  by_cases hz : G i j = 0
  · rw [hz, zero_smul, zero_smul]
  congr 1
  have n1 := FANTWO.numwin cs χ hM ha ha' i j m
  have n2 : time χ (a i) (m + num χ (a i) (a' j)) ≠ time χ (a' j) m + 1 := fun h =>
    hz (FANCUTF.last_zero cs χ hM ha (FANCHAR.mem_ap cs χ ha' j) (N := fun i => m + num χ (a i) (a' j)) (g := fun i => G i j) (fun i => FANTWO.numwin cs χ hM ha ha' i j m)
      (FANTWO.expl cs χ hG j m) h)
  rw [← hT] at n1 n2
  obtain ⟨c, c1, c2, c3, c4⟩ := ex_lift cs χ hM hω (FANCHAR.mem_ap cs χ ha i) (m + num χ (a i) (a' j))
  by_cases h : s ≤ time χ (a i) (m + num χ (a i) (a' j))
  · rw [ite_eq_left h, ← c4, ← hlp _ _ _ c4]
    exact (mm_early cs χ hM hω hC ((hCa c).2 ⟨⟨c1, i, _, c2, c3⟩, by omega, by omega⟩) k (by omega)).symm
  · rw [ite_eq_right h]
    obtain ⟨d, d1, d2, d3, d4⟩ := ex_lift cs χ hM hω (FANCHAR.mem_ap cs χ ha i) (m + num χ (a i) (a' j) + 1)
    have d5 := FANTWO.time_succ cs χ (a i) (m + num χ (a i) (a' j))
    rw [FANTWO.lft_gam cs χ, map_neg, map_neg, ← d4]
    congr 1
    exact (mm_late cs χ hC ((hCa d).2 ⟨⟨d1, i, _, d2, d3⟩, by omega, by omega⟩) (by omega)).symm

theorem unitProof_LASTLETTER : UNIT_LASTLETTER := ⟨lone, ltwo, rcut⟩

end Bridge

end LASTLETTER
