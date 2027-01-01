/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanpairs
public import Library.Steps.Fancone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace CPFFLAG

open F1 F16 F74
open FANPLACE (Pl ll)
open FANCHAR (Lists lft time IsWindow)
open FANTWO (IsTrans)
open FANPAIRS (vset)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `b` is a place, `A` a finite set of places (at any times), and `v` is in the orbit of `l_b`. If for each `a ∈ A` some `g` in `W` fixes `l_a` and maps
`l_b` to `v`, then one `w` in `W` fixes all `l_a`, `a ∈ A`, and maps `l_b` to `v`. -/
def JOINTPOS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (b : ℤ × B) (A : Finset (ℤ × B)) (v : B →₀ ℝ), Pl χ b → (∀ a ∈ A, Pl χ a) →
      (∃ g : W, F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω b) = v) →
      (∀ a ∈ A, ∃ g : W, F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω a) = ll χ ω a ∧ F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω b) = v) →
        ∃ w : W, (∀ a ∈ A, F16.CoxeterSystem.geometricRepresentation cs w (ll χ ω a) = ll χ ω a) ∧ F16.CoxeterSystem.geometricRepresentation cs w (ll χ ω b) = v

/-- A set `F` of vertices of `CPF(W)`, any two of which lie in a common facet, lies in one facet. -/
def FACETFLAG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ F : Set (CPFVtx B), (∀ v ∈ F, v ∈ verts (cpf cs χ)) → (∀ v ∈ F, ∀ v' ∈ F, v ≠ v' → ∃ A ∈ facets (cpf cs χ), v ∈ A ∧ v' ∈ A) →
      ∃ A ∈ facets (cpf cs χ), ∀ v ∈ F, v ∈ A

/-- (1) `CPF(W)` is a flag complex: a finite set, any two elements of which span a face, is a face. (2) So is each of the two copies (`e = false`,
`e = true`) of `CPF(W)` in the doubled cluster fan: a finite set of rays of one copy, any two of which span a cone, spans a cone. -/
def FLAGC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ S : Finset (CPFVtx B), (∀ v ∈ S, {v} ∈ cpf cs χ) → (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → {v, v'} ∈ cpf cs χ) → S ∈ cpf cs χ) ∧
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ (e : Bool) (S : Finset (CPFVtx B)),
      (∀ v ∈ S, {XiVtx.mk e v} ∈ Xi cs χ ω k) → (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → {XiVtx.mk e v, XiVtx.mk e v'} ∈ Xi cs χ ω k) → S.image (XiVtx.mk e) ∈ Xi cs χ ω k

/-- `F₁` is a face of `CPF(W)` and `v'` a vertex such that `(v, v')` is linked for all `v ∈ F₁`. Then for each integer `s` there are clusters `C`, `D`
(listed by `a`, `a'`, with the window matrix `G` and the transition element `r = r_s(C, D)`) and `g` in `W` such that `F₁` is in `[C, g]_s` and `v'` is in `[D, g r]_s`;
and the rays `ρ₁(v)`, `v ∈ F₁`, and `ρ₂(v')` span a cone of the doubled cluster fan. -/
def LINKONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ F₁ ∈ cpf cs χ, ∀ v' ∈ verts (cpf cs χ), (∀ v ∈ F₁, mixedAdj cs χ ω k v v') →
        (∀ s : ℤ, ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (r g : W), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ IsTrans χ a a' G s r ∧
          (∀ v ∈ F₁, v ∈ vset χ a g s) ∧ v' ∈ vset χ a' (g * r) s) ∧
        F₁.image (XiVtx.mk false) ∪ {XiVtx.mk true v'} ∈ Xi cs χ ω k

/-- `C₀`, `C`, `D` are clusters (listed by `a₀`, `a`, `a'`), `r₀ = r_s(C₀, D)`, `r = r_s(C, D)`. If `S₁` is in `[C₀, g₀]_s` and `S₂` in `[D, g₀ r₀]_s`, and `C`
contains the labels of `S₁`, then `S₁` is in `[C, g]_s` and `S₂` in `[D, g r]_s` for `g = g₀ r₀ r⁻¹`. -/
def KEEP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (a₀ a a' : B → B →₀ ℝ) (G₀ G : Matrix B B ℝ), Lists χ a₀ → Lists χ a → Lists χ a' → IsWindow χ a₀ a' G₀ → IsWindow χ a a' G →
      ∀ (s : ℤ) (r₀ r g₀ g : W), IsTrans χ a₀ a' G₀ s r₀ → IsTrans χ a a' G s r → g = g₀ * r₀ * r⁻¹ → ∀ S₁ S₂ : Set (CPFVtx B),
        S₁ ⊆ vset χ a₀ g₀ s → S₂ ⊆ vset χ a' (g₀ * r₀) s → (∀ v ∈ S₁, ∃ i, v.root = a i) → S₁ ⊆ vset χ a g s ∧ S₂ ⊆ vset χ a' (g * r) s

/-- (1) For every map `T` of the vertices, the orbit complex `orbitC (CPF(W)) T` is a flag complex: a finite set of its vertices, any two of which
span a face, is a face. (2) If `T` is injective on the vertices of `CPF(W)`, the vertices of `orbitC (CPF(W)) T` (the sets in `atoms`) are exactly the orbits of `T` on the
vertices that are faces of `CPF(W)`. (3) Each complex `K(F, w)` (`Kfw`) is a flag complex. (4) Its vertices are exactly the orbits of `F ∘ w` (`Tmap`) that are faces of `CPF(W)`. -/
def ORBITFLAG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ (T : CPFVtx B → CPFVtx B) (S : Finset (AtomOf (CPFVtx B))), (∀ A ∈ S, {A} ∈ orbitC (cpf cs χ) T) →
      (∀ A ∈ S, ∀ A' ∈ S, A ≠ A' → {A, A'} ∈ orbitC (cpf cs χ) T) → S ∈ orbitC (cpf cs χ) T) ∧
    (∀ T : CPFVtx B → CPFVtx B, Set.InjOn T {v | v ∈ verts (cpf cs χ)} → ∀ s : Finset (CPFVtx B),
      s ∈ atoms (cpf cs χ) T ↔ s ∈ cpf cs χ ∧ ∃ v ∈ s, ∀ u, u ∈ s ↔ ∃ n : ℕ, T^[n] v = u) ∧
    ∀ (F : Refl) (w : W),
      (∀ S : Finset (AtomOf (CPFVtx B)), (∀ A ∈ S, {A} ∈ Kfw cs χ F w) → (∀ A ∈ S, ∀ A' ∈ S, A ≠ A' → {A, A'} ∈ Kfw cs χ F w) → S ∈ Kfw cs χ F w) ∧
      ∀ A : AtomOf (CPFVtx B), {A} ∈ Kfw cs χ F w ↔ A.val ∈ cpf cs χ ∧ ∃ v ∈ A.val, ∀ u, u ∈ A.val ↔ ∃ n : ℕ, (Tmap χ F w)^[n] v = u

def UNIT_CPFFLAG : Prop := JOINTPOS ∧ FACETFLAG ∧ FLAGC ∧ LINKONE ∧ KEEP ∧ ORBITFLAG

end CPFFLAG

namespace CPFFLAG

open F1 F16 F74 FANPLACE FANCONE FANWEIGHT
open FANCHAR (Lists lft time IsWindow)
open FANPAIRS (vset)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Joint
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- a vector in the basis of the simple roots -/
theorem vexp (v : B →₀ ℝ) : v = ∑ j, v j • (simpleRoot j : B →₀ ℝ) := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  exact Finset.sum_congr rfl fun j _ => by unfold simpleRoot; rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- the form in the coordinates of the first vector -/
theorem gf_exp (v w : B →₀ ℝ) : gf v w = ∑ j, v j * gf (simpleRoot j) w := by
  conv_lhs => rw [vexp v]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- `g λ - λ` is a combination of the simple roots with coefficients `≥ 0`, if `⟨α_i, λ⟩ ≤ 0` for all `i` -/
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

theorem inv_ap (g : W) (v : B →₀ ℝ) : ρ g⁻¹ (ρ g v) = v := F16.Glue.geometricRepresentation_inv_apply_apply cs g v
theorem ap_inv (g : W) (v : B →₀ ℝ) : ρ g (ρ g⁻¹ v) = v := F16.Glue.geometricRepresentation_apply_inv_apply cs g v

theorem gf_adj (g : W) (u v : B →₀ ℝ) : gf (ρ g⁻¹ u) v = gf u (ρ g v) := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs g (ρ g⁻¹ u) v, ap_inv]

/-- If `g` fixes `x` and `⟨α_i, λ⟩ ≤ 0` for all `i`, then `g λ - λ` is a combination with coefficients `≥ 0` of positive roots that are orthogonal to `x`. -/
theorem fix_cone {lam x : B →₀ ℝ} (h : ∀ i, gf (simpleRoot i) lam ≤ 0) {g : W} (hg : ρ g x = x) :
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
    rw [← gf_adj, gf_exp]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hpos i hi j) (h j)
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

include hM hω in
/-- the times of a place can be moved into a window without a change of the orthogonal space of its vector -/
theorem shift_place {y : ℤ × B} (hy : Pl χ y) (s : ℤ) : ∃ y', Pl χ y' ∧ s + 1 ≤ y'.1 ∧ y'.1 ≤ s + χ.order + 1 ∧ ∀ u, ip M u (ll χ ω y') = 0 ↔ ip M u (ll χ ω y) = 0 := by
  obtain ⟨st, hst⟩ := ex_st cs
  have key : ∀ k : ℤ, ∃ y', Pl χ y' ∧ y'.1 = y.1 + k * χ.order ∧ ∀ u, ip M u (ll χ ω y') = 0 ↔ ip M u (ll χ ω y) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨y, hy, by ring, fun u => Iff.rfl⟩
    | succ n ih =>
      obtain ⟨y', h1, h2, h3⟩ := ih
      refine ⟨(y'.1 + χ.order, st y'.2), pl_h cs χ hM hst h1, by simp only; rw [h2]; ring, fun u => ?_⟩
      rw [ll_h cs χ hM hω hst, ip_neg', neg_eq_zero, h3]
    | pred n ih =>
      obtain ⟨y', h1, h2, h3⟩ := ih
      refine ⟨(y'.1 - χ.order, st y'.2), pl_hb cs χ hM hst h1, by simp only; rw [h2]; ring, fun u => ?_⟩
      have h4 := ll_h cs χ hM hω hst (y'.1 - χ.order, st y'.2)
      simp only [sub_add_cancel, st_inv cs hst y'.2] at h4
      rw [← h3, h4, ip_neg', neg_eq_zero]
  have h2 := SGINST.two_le_order cs χ hM
  have hp : (0 : ℤ) < χ.order := by omega
  obtain ⟨y', h1, h3, h4⟩ := key (-((y.1 - (s + 1)) / χ.order))
  have a := Int.emod_nonneg (y.1 - (s + 1)) hp.ne'
  have b := Int.emod_lt_of_pos (y.1 - (s + 1)) hp
  have c := Int.emod_add_mul_ediv (y.1 - (s + 1)) χ.order
  exact ⟨y', h1, by rw [h3]; linarith, by rw [h3]; linarith, h4⟩

include hM hω in
/-- Lemma "pieces", the case "= 0", for every `W` (no number `m`): the roots of the canonical decomposition of `v` are orthogonal to `l_y` if `v` is a combination with
coefficients `≥ 0` of roots of the window that are orthogonal to `l_y`. -/
theorem pieces_zero {s : ℤ} {v : B →₀ ℝ} {ι : Type} {J : Finset ι} {c : ι → ℝ} {x : ι → ℤ × B} (hc : ∀ j ∈ J, 0 ≤ c j) (hx : ∀ j ∈ J, x j ∈ Win χ s)
    (hv : v = ∑ j ∈ J, c j • dd χ (x j)) {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Can χ ω s v Z e) {y : ℤ × B} (hy : Pl χ y)
    (h : ∀ j ∈ J, ip M (dd χ (x j)) (ll χ ω y) = 0) : ∀ z ∈ Z, ip M (dd χ z) (ll χ ω y) = 0 := by
  obtain ⟨y', hy', h1, h2, h3⟩ := shift_place cs χ hM hω hy s
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ z ∈ Z, ε * ip M (dd χ z) (ll χ ω y') ≤ 0 := by
    intro ε hε
    obtain ⟨q, q1, q2⟩ := canon_fun cs χ hM hω hZ (slack_N cs χ hM hω hy' h1 h2 hε)
    have q3 : q v ≤ 0 := by
      rw [hv, map_sum]
      refine Finset.sum_nonpos fun j hj => ?_
      rw [map_smul, smul_eq_mul]
      obtain ⟨p1, p2, p3⟩ := (mem_Win cs χ).1 (hx j hj)
      have := q2 _ p1 (by omega) (by omega)
      rw [u_eq cs χ hM hω hy' ε, (h3 _).2 (h j hj), mul_zero, max_self] at this
      exact mul_nonpos_of_nonneg_of_nonpos (hc j hj) this
    have h0 : ∀ z ∈ Z, 0 ≤ e z * max (ε * ip M (dd χ z) (ll χ ω y')) 0 := fun z hz => mul_nonneg (hZ.2.1 z hz).le (le_max_right _ _)
    have q4 : ∑ z ∈ Z, e z * max (ε * ip M (dd χ z) (ll χ ω y')) 0 ≤ 0 := by
      refine le_trans (le_of_eq ?_) q3
      rw [q1]; exact Finset.sum_congr rfl fun z _ => by rw [u_eq cs χ hM hω hy' ε]
    intro z hz
    have q5 := (Finset.single_le_sum h0 hz).trans q4
    have q6 := le_of_mul_le_mul_left (q5.trans_eq (mul_zero (e z)).symm) (hZ.2.1 z hz)
    exact (le_max_left _ _).trans q6
  intro z hz
  rw [← h3]
  have k1 := key 1 (Or.inl rfl) z hz
  have k2 := key (-1) (Or.inr rfl) z hz
  linarith

include hM hω in
/-- If `t_b = s + h` and `g` fixes `x`, then `g l_b - l_b` is a combination with coefficients `≥ 0` of roots `d_p`, `s ≤ t_p ≤ s + h - 1`, that are orthogonal to `x`. -/
theorem frame_cone {b : ℤ × B} (hb : Pl χ b) {s : ℤ} (hs : b.1 = s + χ.order) {x : B →₀ ℝ} {g : W} (hg : ρ g x = x) :
    ∃ (J : Finset B) (c : B → ℝ) (p : B → ℤ × B), (∀ j, 0 ≤ c j) ∧ (∀ j ∈ J, p j ∈ Win χ s) ∧ (∀ j ∈ J, ip M (dd χ (p j)) x = 0) ∧
      ρ g (ll χ ω b) - ll χ ω b = ∑ j ∈ J, c j • dd χ (p j) := by
  have hf := (frame B W M cs hM χ ω hω s).2.2.1
  have h1 : ∀ i, gf (simpleRoot i) (ρ (Fs χ s)⁻¹ (ll χ ω b)) ≤ 0 := by
    intro i
    have h2 : gf (simpleRoot i) (ρ (Fs χ s)⁻¹ (ll χ ω b)) = gf (ρ (Fs χ s) (simpleRoot i)) (ll χ ω b) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs (Fs χ s), ap_inv]
    obtain ⟨z, z1, z2, z3, z4⟩ := (hf (ρ (Fs χ s) (simpleRoot i))).1 ⟨simpleRoot i, ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => by
      unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
    have h3 := n2 cs χ hM hω z1 hb (by omega) (by omega)
    rw [h2, z4]
    unfold ip at h3; linarith
  have h2 : ρ ((Fs χ s)⁻¹ * g * Fs χ s) (ρ (Fs χ s)⁻¹ x) = ρ (Fs χ s)⁻¹ x := by
    rw [mulA, mulA, ap_inv, hg]
  obtain ⟨c, β, c1, c2, c3⟩ := fix_cone cs h1 h2
  have h3 : ∀ j, ∃ p, c j ≠ 0 → p ∈ Win χ s ∧ ρ (Fs χ s) (β j) = dd χ p := by
    intro j
    by_cases h : c j = 0
    · exact ⟨b, fun h' => absurd h h'⟩
    · obtain ⟨z, z1, z2, z3, z4⟩ := (hf (ρ (Fs χ s) (β j))).1 ⟨β j, (c2 j h).1, rfl⟩
      exact ⟨z, fun _ => ⟨(mem_Win cs χ).2 ⟨z1, z2, z3⟩, z4⟩⟩
  choose p hp using h3
  refine ⟨Finset.univ.filter fun j => c j ≠ 0, c, p, c1, fun j hj => (hp j (Finset.mem_filter.1 hj).2).1, fun j hj => ?_, ?_⟩
  · have hj' := (Finset.mem_filter.1 hj).2
    rw [← (hp j hj').2]
    unfold ip
    have := (c2 j hj').2
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (Fs χ s), ap_inv] at this
    rw [this, mul_zero]
  · have h4 := congrArg (ρ (Fs χ s)) c3
    rw [map_sub, mulA, mulA, ap_inv, ap_inv, map_sum] at h4
    rw [h4, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : c j = 0
    · rw [h, zero_smul, map_zero]; simp
    · rw [map_smul, (hp j h).2]; simp [h]

include hM hω in

theorem joint {b : ℤ × B} (hb : Pl χ b) (A : Set (ℤ × B)) (hA : ∀ a ∈ A, Pl χ a) {v : B →₀ ℝ} (hv : ∃ g : W, ρ g (ll χ ω b) = v)
    (h : ∀ a ∈ A, ∃ g : W, ρ g (ll χ ω a) = ll χ ω a ∧ ρ g (ll χ ω b) = v) :
    ∃ w : W, (∀ a ∈ A, ρ w (ll χ ω a) = ll χ ω a) ∧ ρ w (ll χ ω b) = v := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, b.1 = s + χ.order := ⟨b.1 - χ.order, by ring⟩
  have hf := (frame B W M cs hM χ ω hω s).2.2.1
  -- a vector that is positive on the roots of the window
  let ξ : B →₀ ℝ := ρ (Fs χ s) (∑ i, ω i)
  have hξ : ∀ z ∈ Win χ s, 0 < ip M (dd χ z) ξ := by
    intro z hz
    obtain ⟨z1, z2, z3⟩ := (mem_Win cs χ).1 hz
    obtain ⟨β, hβ, he⟩ := (hf (dd χ z)).2 ⟨z, z1, z2, z3, rfl⟩
    have e1 : gf β (∑ i, ω i) = ∑ j, β j := by
      rw [gf_exp]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : gf (simpleRoot j) (∑ i, ω i) = 1 := by
        rw [map_sum, Finset.sum_congr rfl fun i _ => hω i j]; simp
      rw [this, mul_one]
    have e2 : 0 < ∑ j, β j := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hβ.2 j) fun h0 => ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hβ.2 j).1 h0.symm
      exact F16.Glue.root_ne_zero cs hβ.1 (Finsupp.ext fun j => h1 j (Finset.mem_univ j))
    show 0 < 2 * gf (dd χ z) (ρ (Fs χ s) (∑ i, ω i))
    rw [he, F16.Glue.geometricForm_geometricRepresentation, e1]; linarith
  -- the element k
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image {k : W | ∀ a ∈ A, ρ k (ll χ ω a) = ll χ ω a} (fun k => ip M (ρ k v) ξ) (Set.toFinite _)
    ⟨1, fun a _ => F16.Glue.geometricRepresentation_one_apply cs _⟩
  have hk' : ∀ a ∈ A, ρ k (ll χ ω a) = ll χ ω a := hk
  have anti : ∀ z ∈ Win χ s, (∀ a ∈ A, ip M (dd χ z) (ll χ ω a) = 0) → ip M (dd χ z) (ρ k v) ≤ 0 := by
    intro z hz h0
    have hr : ∀ u, ρ (Fs χ z.1 * cs.simple z.2 * (Fs χ z.1)⁻¹) u = u - ip M (dd χ z) u • dd χ z := fun u =>
      F16.Glue.geometricRepresentation_conj_apply cs (Fs χ z.1) z.2 u
    have h1 := hmin (Fs χ z.1 * cs.simple z.2 * (Fs χ z.1)⁻¹ * k) (fun a ha => by rw [mulA, hk' a ha, hr, h0 a ha, zero_smul, sub_zero])
    rw [mulA, hr, ip_sub, ip_smul] at h1
    by_contra h2
    have := mul_pos (not_le.1 h2) (hξ z hz)
    linarith
  -- the canonical decomposition of k v - l_b
  obtain ⟨g0, hg0⟩ := hv
  obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (ρ k v - ll χ ω b)
  have hwin : ∀ z ∈ Z, z ∈ Win χ s := by
    obtain ⟨J, c, p, c1, c2, -, c4⟩ := frame_cone cs χ hM hω hb hs (x := 0) (g := k * g0) (map_zero _)
    rw [mulA, hg0] at c4
    have hn : Nonneg χ ω s (ρ k v - ll χ ω b) := by
      intro i
      rw [c4, ip_sum]
      exact Finset.sum_nonneg fun j hj => by rw [ip_smul]; exact mul_nonneg (c1 j) (nn_root cs χ hM hω (c2 j hj) i)
    intro z hz
    exact (mem_Win cs χ).2 ⟨(hZ.1.1 z hz).1, canon1 cs χ hM hω hZ.1 hZ.2.1 hZ.2.2 hn z hz⟩
  have horth : ∀ z ∈ Z, ∀ a ∈ A, ip M (dd χ z) (ll χ ω a) = 0 := by
    intro z hz a ha
    obtain ⟨g, g1, g2⟩ := h a ha
    obtain ⟨J, c, p, c1, c2, c3, c4⟩ := frame_cone cs χ hM hω hb hs (x := ll χ ω a) (g := k * g) (by rw [mulA, g1, hk' a ha])
    rw [mulA, g2] at c4
    exact pieces_zero cs χ hM hω (fun j _ => c1 j) c2 c4 hZ (hA a ha) c3 z hz
  -- the norm
  have hsum : ∀ u, ip M (ρ k v - ll χ ω b) u = ∑ z ∈ Z, e z * ip M (dd χ z) u := fun u => by
    conv_lhs => rw [hZ.2.2]
    rw [ip_sum]; exact Finset.sum_congr rfl fun z _ => by rw [ip_smul]
  have a1 : ip M (ρ k v - ll χ ω b) (ρ k v) ≤ 0 := by
    rw [hsum]
    exact Finset.sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (hZ.2.1 z hz).le (anti z (hwin z hz) (horth z hz))
  have a2 : ip M (ρ k v - ll χ ω b) (ll χ ω b) ≤ 0 := by
    rw [hsum]
    refine Finset.sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (hZ.2.1 z hz).le ?_
    obtain ⟨z1, z2, z3⟩ := (mem_Win cs χ).1 (hwin z hz)
    exact n2 cs χ hM hω z1 hb (by omega) (by omega)
  have a3 : ip M (ρ k v) (ρ k v) = ip M (ll χ ω b) (ll χ ω b) := by rw [ip_rep, ← hg0, ip_rep]
  have a4 : ip M (ρ k v - ll χ ω b) (ρ k v - ll χ ω b) ≤ 0 := by
    have e1 := ip_sub (M := M) (ρ k v) (ll χ ω b) (ρ k v)
    have e2 := ip_sub (M := M) (ρ k v) (ll χ ω b) (ll χ ω b)
    have e3 := ip_symm (M := M) (ρ k v) (ll χ ω b)
    have e4 := ip_symm (M := M) (ρ k v - ll χ ω b) (ρ k v - ll χ ω b)
    have e5 : ip M (ρ k v - ll χ ω b) (ρ k v - ll χ ω b) = ip M (ρ k v - ll χ ω b) (ρ k v) - ip M (ρ k v - ll χ ω b) (ll χ ω b) := by
      conv_lhs => rw [ip_sub]
      rw [ip_symm (M := M) (ρ k v) (ρ k v - ll χ ω b), ip_symm (M := M) (ll χ ω b) (ρ k v - ll χ ω b)]
    linarith
  have a5 : ρ k v = ll χ ω b := by
    by_contra hne
    have := F16.Glue.geometricForm_pos cs (ρ k v - ll χ ω b) (sub_ne_zero.2 hne)
    unfold ip at a4; linarith
  refine ⟨k⁻¹, fun a ha => ?_, ?_⟩
  · conv_lhs => rw [← hk' a ha]
    exact inv_ap cs k _
  · rw [← a5]; exact inv_ap cs k v

end Joint

section Flag
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM in
/-- the lift number `m` of a label is a place -/
theorem ex_place {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (m : ℤ) :
    ∃ x, Pl χ x ∧ x.1 = time χ a m ∧ ll χ ω x = ρ (χ.prod false) (lft χ m (xv χ a)) := by
  obtain ⟨i, h1, h2⟩ := (SGINST.mem_Frm cs χ).1 (FANTRUNC.mem_Fr cs χ hM ha m)
  have hp : Pl χ (time χ a m, i) := h1
  exact ⟨(time χ a m, i), hp, rfl, by rw [ll_xv cs χ hω hp, ← FANTRUNC.X_lft cs χ, h2]⟩

include hM in
/-- Theorem 1 for lifts of labels -/
theorem joint_lbl {b : B →₀ ℝ} (hb : b ∈ aPos cs) (n : ℤ) (S : Set ((B →₀ ℝ) × ℤ)) (hS : ∀ p ∈ S, p.1 ∈ aPos cs) {v : B →₀ ℝ}
    (hv : ∃ g : W, ρ g (lft χ n (xv χ b)) = v)
    (h : ∀ p ∈ S, ∃ g : W, ρ g (lft χ p.2 (xv χ p.1)) = lft χ p.2 (xv χ p.1) ∧ ρ g (lft χ n (xv χ b)) = v) :
    ∃ w : W, (∀ p ∈ S, ρ w (lft χ p.2 (xv χ p.1)) = lft χ p.2 (xv χ p.1)) ∧ ρ w (lft χ n (xv χ b)) = v := by
  obtain ⟨ω, hω⟩ : ∃ ω, IsFundamentalWeights M ω := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨xb, b1, -, b3⟩ := ex_place cs χ hM hω hb n
  have cj : ∀ (g : W) (u : B →₀ ℝ), ρ (χ.prod false * g * χ.prod false) (ρ (χ.prod false) u) = ρ (χ.prod false) (ρ g u) := fun g u => by
    rw [mulA, mulA, c0c0]
  have cj' : ∀ (g : W) (u : B →₀ ℝ), ρ (χ.prod false * g * χ.prod false) u = ρ (χ.prod false) (ρ g (ρ (χ.prod false) u)) := fun g u => by rw [mulA, mulA]
  obtain ⟨w, w1, w2⟩ := joint cs χ hM hω b1 {x | Pl χ x ∧ ∃ p ∈ S, ll χ ω x = ρ (χ.prod false) (lft χ p.2 (xv χ p.1))} (fun a ha => ha.1)
    (v := ρ (χ.prod false) v) (by obtain ⟨g, hg⟩ := hv; exact ⟨χ.prod false * g * χ.prod false, by rw [b3, cj, hg]⟩) (by
      rintro a ⟨-, p, hp, e⟩
      obtain ⟨g, g1, g2⟩ := h p hp
      exact ⟨χ.prod false * g * χ.prod false, by rw [e, cj, g1], by rw [b3, cj, g2]⟩)
  refine ⟨χ.prod false * w * χ.prod false, fun p hp => ?_, ?_⟩
  · obtain ⟨x, x1, -, x3⟩ := ex_place cs χ hM hω (hS p hp) p.2
    have := w1 x ⟨x1, p, hp, x3⟩
    rw [x3] at this
    rw [cj', this, c0c0]
  · rw [cj', ← b3, w2, c0c0]

/-- two vertices of a face -/
theorem common {A : Finset (CPFVtx B)} (hA : A ∈ cpf cs χ) : ∃ (C : Finset (B →₀ ℝ)) (u : W), C ∈ gammaC χ ∧ ∀ v ∈ A, v.root ∈ C ∧ v.pt = ρ u (xv χ v.root) := by
  obtain ⟨C, hC, u, h⟩ := (F16.CpfApi.mem_cpf_iff cs χ A).1 hA
  refine ⟨C, u, hC, fun v hv => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (h v).1 hv
  exact ⟨ha, rfl⟩

include hM in
/-- one element of `W` for all vertices -/
theorem one_elt (F : Finset (CPFVtx B)) (hF : ∀ v ∈ F, v ∈ verts (cpf cs χ))
    (h : ∀ v ∈ F, ∀ v' ∈ F, v ≠ v' → ∃ u : W, v.pt = ρ u (xv χ v.root) ∧ v'.pt = ρ u (xv χ v'.root)) : ∃ u : W, ∀ v ∈ F, v.pt = ρ u (xv χ v.root) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v F' hv ih =>
    obtain ⟨u, hu⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)) fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    obtain ⟨hb, g0, hg0⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 (hF v (Finset.mem_insert_self _ _))
    have l0 : ∀ z : B →₀ ℝ, lft χ 0 z = z := FANPAIRS.lft_zero cs χ
    obtain ⟨w, w1, w2⟩ := joint_lbl cs χ hM hb 0 {p | p.2 = 0 ∧ ∃ x ∈ F', x.root = p.1} (by
        rintro p ⟨-, x, hx, e⟩
        rw [← e]; exact ((F44.Vert.mem_verts_cpf cs χ x).1 (hF x (Finset.mem_insert_of_mem hx))).1) (v := ρ u⁻¹ v.pt)
      ⟨u⁻¹ * g0, by rw [l0, mulA, ← hg0]⟩ (by
        rintro ⟨a, m⟩ ⟨hm, x, hx, e⟩
        simp only at hm e ⊢
        subst hm e
        obtain ⟨g, g1, g2⟩ := h x (Finset.mem_insert_of_mem hx) v (Finset.mem_insert_self _ _) (fun e => hv (e ▸ hx))
        refine ⟨u⁻¹ * g, ?_, ?_⟩
        · rw [l0, mulA, ← g1, hu x hx, inv_ap]
        · rw [l0, mulA, ← g2])
    refine ⟨u * w, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [l0] at w2; rw [mulA, w2, ap_inv]
    · have := w1 (x.root, 0) ⟨rfl, x, hx, rfl⟩
      simp only [l0] at this
      rw [mulA, this]; exact hu x hx

/-- a set of compatible labels with one element of `W` lies in a facet -/
theorem to_facet {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (u : W) : ∃ A ∈ facets (cpf cs χ), ∀ v : CPFVtx B, v.root ∈ C → v.pt = ρ u (xv χ v.root) → v ∈ A := by
  obtain ⟨-, D, hD, hCD, hc⟩ := F60.gamma_pure cs χ C hC
  refine ⟨_, (F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨D, (F76.OneSheet.isCluster_iff cs χ D).2 ⟨hD, hc⟩, u, rfl⟩, fun v h1 h2 => ?_⟩
  exact Finset.mem_image.2 ⟨v.root, hCD h1, by rw [← h2]⟩

theorem facet_mem {A : Finset (CPFVtx B)} (h : A ∈ facets (cpf cs χ)) : A ∈ cpf cs χ := by
  unfold facets at h; exact (Finset.mem_filter.1 h).1

include hM in
theorem flag_core (F : Set (CPFVtx B)) (hF : ∀ v ∈ F, v ∈ verts (cpf cs χ)) (h : ∀ v ∈ F, ∀ v' ∈ F, v ≠ v' → ∃ A ∈ cpf cs χ, v ∈ A ∧ v' ∈ A) :
    ∃ A ∈ facets (cpf cs χ), ∀ v ∈ F, v ∈ A := by
  classical
  let F' : Finset (CPFVtx B) := (verts (cpf cs χ)).filter (· ∈ F)
  have mF : ∀ v, v ∈ F' ↔ v ∈ F := fun v => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hF v h, h⟩⟩
  obtain ⟨u, hu⟩ := one_elt cs χ hM F' (fun v hv => hF v ((mF v).1 hv)) fun v hv v' hv' hne => by
    obtain ⟨A, hA, h1, h2⟩ := h v ((mF v).1 hv) v' ((mF v').1 hv') hne
    obtain ⟨C, u, -, hu⟩ := common cs χ hA
    exact ⟨u, (hu v h1).2, (hu v' h2).2⟩
  have hC : F'.image CPFVtx.root ∈ gammaC χ := by
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact ((F44.Vert.mem_verts_cpf cs χ x).1 (hF x ((mF x).1 hx))).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨A, hA, h1, h2⟩ := h x ((mF x).1 hx) y ((mF y).1 hy) (fun e => hab (by rw [e]))
      obtain ⟨C, u, hC, hu⟩ := common cs χ hA
      exact ((F16.CpfApi.mem_gammaC_iff χ C).1 hC).2 _ (hu x h1).1 _ (hu y h2).1 hab
  obtain ⟨A, hA, h1⟩ := to_facet cs χ hC u
  exact ⟨A, hA, fun v hv => h1 v (Finset.mem_image_of_mem _ ((mF v).2 hv)) (hu v ((mF v).2 hv))⟩

end Flag

theorem jointpos : JOINTPOS := by
  intro B W _ _ M _ _ cs hM χ ω hω b A v hb hA hv h
  exact joint cs χ hM hω hb (A : Set (ℤ × B)) hA hv h

theorem facetflag : FACETFLAG := by
  intro B W _ _ M _ _ cs hM χ F hF h
  exact flag_core cs χ hM F hF fun v hv v' hv' hne => by
    obtain ⟨A, hA, h1⟩ := h v hv v' hv' hne
    exact ⟨A, facet_mem cs χ hA, h1⟩

theorem keep : KEEP := by
  intro B W _ _ M _ _ cs hM χ a₀ a a' G₀ G ha₀ ha ha' hG₀ hG s r₀ r g₀ g hr₀ hr hg S₁ S₂ h1 h2 h3
  subst hg
  refine ⟨fun v hv => ?_, by rw [inv_mul_cancel_right]; exact h2⟩
  obtain ⟨i₀, m, t1, t2, rfl⟩ := h1 hv
  obtain ⟨i, hi⟩ := h3 _ hv
  have hi' : a₀ i₀ = a i := hi
  have e1 := ((FANTWO.unitProof_FANTWO B W M cs hM χ a₀ a' G₀ ha₀ ha' hG₀).2.2.1 s r₀ hr₀).2.2 i₀ m t1 t2
  have e2 := ((FANTWO.unitProof_FANTWO B W M cs hM χ a a' G ha ha' hG).2.2.1 s r hr).2.2 i m (hi' ▸ t1) (hi' ▸ t2)
  rw [← hi', ← e1] at e2
  refine ⟨i, m, hi' ▸ t1, hi' ▸ t2, ?_⟩
  rw [← hi', mulA, e2, mulA, ap_inv]

/-- a face is a set of vertices -/
theorem face_verts {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {s : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) {v : CPFVtx B} (hv : v ∈ s) : v ∈ verts (cpf cs χ) := by
  unfold verts
  exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hv⟩, (F16.CpfApi.cpf_isComplex cs χ).2 _ hs _ (Finset.singleton_subset_iff.2 hv)⟩

/-- the map `F ∘ w` is injective on the vertices -/
theorem tmap_inj {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (F : Refl) (w : W) : Set.InjOn (Tmap χ F w) {v | v ∈ verts (cpf cs χ)} := by
  have hF : ∀ v ∈ verts (cpf cs χ), Fx χ F (Fx χ F v) = v := by
    cases F with
    | S => exact (F44.JvS.jvS_amb cs hM χ).2.2
    | SR => exact (F44.JvSR.jvSR_amb cs hM χ (F44.OptApi.levelsL1_at cs hM χ)).2.2
  have ha : ∀ v ∈ verts (cpf cs χ), act cs w v ∈ verts (cpf cs χ) := by
    intro v hv
    obtain ⟨h1, u, h2⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
    refine (F44.Vert.mem_verts_cpf cs χ _).2 ⟨h1, w * u, ?_⟩
    show F16.CoxeterSystem.geometricRepresentation cs w v.pt = _
    rw [h2, mulA]; rfl
  intro x hx y hy e
  have e1 : act cs w x = act cs w y := by
    rw [← hF _ (ha x hx), ← hF _ (ha y hy)]; exact congrArg (Fx χ F) e
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have e2 := congrArg CPFVtx.root e1
  have e3 := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) (congrArg CPFVtx.pt e1)
  simp only [act, inv_ap] at e2 e3
  rw [e2, e3]

theorem flagc : FLAGC := by
  intro B W _ _ M _ _ cs hM χ
  have key : ∀ S : Finset (CPFVtx B), (∀ v ∈ S, {v} ∈ cpf cs χ) → (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → {v, v'} ∈ cpf cs χ) → S ∈ cpf cs χ := by
    intro S h1 h2
    obtain ⟨A, hA, h3⟩ := flag_core cs χ hM (S : Set (CPFVtx B)) (fun v hv => face_verts cs χ (h1 v hv) (Finset.mem_singleton_self v))
      fun v hv v' hv' hne => ⟨_, h2 v hv v' hv' hne, by simp, by simp⟩
    exact (F16.CpfApi.cpf_isComplex cs χ).2 A (facet_mem cs χ hA) _ h3
  refine ⟨key, fun ω hω k hk e S h1 h2 => ?_⟩
  have h : ∀ S : Finset (CPFVtx B), S.image (XiVtx.mk e) ∈ Xi cs χ ω k ↔ S ∈ cpf cs χ := fun S =>
    F74.RowFaces.xi_half_faces cs χ ω k (fun C C' hC hC' => by
      obtain ⟨a, ha, rfl⟩ := FANDET.exists_list cs χ hC
      obtain ⟨a', ha', rfl⟩ := FANDET.exists_list cs χ hC'
      obtain ⟨G, hG⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.exists
      obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG 0
      exact ⟨r, FANPAIRS.trans_sheet cs χ hM ha ha' hG hω hk hr⟩) e S
  refine (h S).2 (key S (fun v hv => (h _).1 ?_) fun v hv v' hv' hne => (h _).1 ?_)
  · rw [Finset.image_singleton]; exact h1 v hv
  · rw [Finset.image_insert, Finset.image_singleton]; exact h2 v hv v' hv' hne

theorem orbitflag : ORBITFLAG := by
  intro B W _ _ M _ _ cs hM χ
  have key : ∀ (T : CPFVtx B → CPFVtx B) (S : Finset (AtomOf (CPFVtx B))), (∀ A ∈ S, {A} ∈ orbitC (cpf cs χ) T) →
      (∀ A ∈ S, ∀ A' ∈ S, A ≠ A' → {A, A'} ∈ orbitC (cpf cs χ) T) → S ∈ orbitC (cpf cs χ) T := by
    intro T S h1 h2
    have m1 : ∀ A ∈ S, A ∈ (atoms (cpf cs χ) T).map (AtomOf.emb _) ∧ A.val ∈ cpf cs χ := by
      intro A hA
      have := h1 A hA
      unfold orbitC at this
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 this
      exact ⟨Finset.mem_powerset.1 p1 (Finset.mem_singleton_self A), by rwa [Finset.singleton_biUnion] at p2⟩
    have m2 : ∀ A ∈ S, ∀ A' ∈ S, ∃ X ∈ cpf cs χ, A.val ⊆ X ∧ A'.val ⊆ X := by
      intro A hA A' hA'
      by_cases e : A = A'
      · subst e; exact ⟨A.val, (m1 A hA).2, subset_rfl, subset_rfl⟩
      · have := h2 A hA A' hA' e
        unfold orbitC at this
        have p2 := (Finset.mem_filter.1 this).2
        refine ⟨_, p2, fun x hx => Finset.mem_biUnion.2 ⟨A, by simp, hx⟩, fun x hx => Finset.mem_biUnion.2 ⟨A', by simp, hx⟩⟩
    have hK := F16.CpfApi.cpf_isComplex cs χ
    unfold orbitC
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun A hA => (m1 A hA).1, ?_⟩
    obtain ⟨X, hX, h3⟩ := flag_core cs χ hM {v | ∃ A ∈ S, v ∈ A.val} (by
        rintro v ⟨A, hA, hv⟩
        exact face_verts cs χ (m1 A hA).2 hv) (by
        rintro v ⟨A, hA, hv⟩ v' ⟨A', hA', hv'⟩ -
        obtain ⟨X, hX, h4, h5⟩ := m2 A hA A' hA'
        exact ⟨X, hX, h4 hv, h5 hv'⟩)
    refine hK.2 X (facet_mem cs χ hX) _ fun v hv => ?_
    obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.1 hv
    exact h3 v ⟨A, hA, hv⟩
  suffices hat : ∀ T : CPFVtx B → CPFVtx B, Set.InjOn T {v | v ∈ verts (cpf cs χ)} → ∀ s : Finset (CPFVtx B),
      s ∈ atoms (cpf cs χ) T ↔ s ∈ cpf cs χ ∧ ∃ v ∈ s, ∀ u, u ∈ s ↔ ∃ n : ℕ, T^[n] v = u by
    refine ⟨key, hat, fun F w => ⟨key _, fun A => ?_⟩⟩
    rw [← hat _ (tmap_inj cs hM χ F w) A.val]
    unfold Kfw orbitC
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff, Finset.singleton_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, -⟩; exact hs
    · intro h
      refine ⟨⟨A.val, h, rfl⟩, ?_⟩
      unfold atoms at h
      exact (Finset.mem_filter.1 h).1
  intro T hT s
  have hK := F16.CpfApi.cpf_isComplex cs χ
  have hv : ∀ s ∈ cpf cs χ, ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun s hs v hv => face_verts cs χ hs hv
  unfold atoms
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hs, ⟨v, hvs⟩, hTs, hmin⟩
    refine ⟨hs, v, hvs, ?_⟩
    have hTm : ∀ x ∈ s, T x ∈ s := fun x hx => by rw [← hTs]; exact Finset.mem_image_of_mem T hx
    have hit : ∀ n : ℕ, T^[n] v ∈ s := fun n => by
      induction n with
      | zero => exact hvs
      | succ n ih => rw [Function.iterate_succ_apply']; exact hTm _ ih
    classical
    let O := s.filter fun u => ∃ n : ℕ, T^[n] v = u
    have hO : O ⊆ s := Finset.filter_subset _ _
    have hTO : O.image T = O := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hy1, n, hn⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨hTm y hy1, n + 1, by rw [Function.iterate_succ_apply', hn]⟩
      · rw [Finset.card_image_of_injOn fun x hx y hy e => hT (hv s hs x (hO hx)) (hv s hs y (hO hy)) e]
    have := hmin O (hK.2 s hs O hO) hO ⟨v, Finset.mem_filter.2 ⟨hvs, 0, rfl⟩⟩ hTO
    intro u
    constructor
    · intro hu; rw [← this] at hu; exact (Finset.mem_filter.1 hu).2
    · rintro ⟨n, rfl⟩; exact hit n
  · rintro ⟨hs, v, hvs, ho⟩
    have hTm : ∀ x ∈ s, T x ∈ s := fun x hx => by
      obtain ⟨n, rfl⟩ := (ho x).1 hx
      exact (ho _).2 ⟨n + 1, by rw [Function.iterate_succ_apply']⟩
    have hinj : ∀ x ∈ s, ∀ y ∈ s, T x = T y → x = y := fun x hx y hy e => hT (hv s hs x hx) (hv s hs y hy) e
    have hTs : s.image T = s := Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact hTm y hy) (by rw [Finset.card_image_of_injOn fun x hx y hy e => hinj x hx y hy e])
    refine ⟨hs, ⟨v, hvs⟩, hTs, fun t ht hts ⟨u, hu⟩ hTt => ?_⟩
    have back : ∀ x ∈ s, T x ∈ t → x ∈ t := fun x hx h => by
      rw [← hTt] at h
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h
      rwa [← hinj y (hts hy) x hx e]
    have hvt : v ∈ t := by
      obtain ⟨n, hn⟩ := (ho u).1 (hts hu)
      have : ∀ n : ℕ, T^[n] v ∈ t → v ∈ t := fun n => by
        induction n with
        | zero => exact id
        | succ n ih => intro h; rw [Function.iterate_succ_apply'] at h; exact ih (back _ ((ho _).2 ⟨n, rfl⟩) h)
      exact this n (hn ▸ hu)
    refine Finset.Subset.antisymm hts fun x hx => ?_
    obtain ⟨n, rfl⟩ := (ho x).1 hx
    induction n with
    | zero => exact hvt
    | succ n ih => rw [Function.iterate_succ_apply', ← hTt]; exact Finset.mem_image_of_mem T (ih ((ho _).2 ⟨n, rfl⟩))

theorem linkone : LINKONE := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω k hk F₁ hF₁ v' hv' hl
  have cl := FANPAIRS.unitProof_FANPAIRS.1 B W M cs hM χ
  have win : ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∃ G : Matrix B B ℝ, IsWindow χ a a' G := fun a a' ha ha' =>
    ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1.exists
  -- each set `[C, g]_s` is a facet
  have fac : ∀ (a : B → B →₀ ℝ) (g : W) (s : ℤ), Lists χ a → ∃ A ∈ facets (cpf cs χ), (A : Set (CPFVtx B)) = vset χ a g s := by
    intro a g s ha
    have hsub : ∀ v, v ∈ vset χ a g s → v ∈ verts (cpf cs χ) := by
      rintro v ⟨i, m, -, -, rfl⟩
      exact (cl.2.1.1 _).2 ⟨a i, FANCHAR.mem_ap cs χ ha i, m, g, rfl⟩
    have e : (((verts (cpf cs χ)).filter (· ∈ vset χ a g s) : Finset (CPFVtx B)) : Set (CPFVtx B)) = vset χ a g s := by
      ext v
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub v h, h⟩⟩
    exact ⟨_, (cl.2.1.2.2 s _).2 ⟨a, g, ha, e⟩, e⟩
  obtain ⟨b, y'⟩ := v'
  obtain ⟨hb, u', hu'⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 hv'
  simp only at hb hu'
  have l0 : ∀ z : B →₀ ℝ, lft χ 0 z = z := FANPAIRS.lft_zero cs χ
  -- the time `s₀ = t_b - h`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℤ, s₀ = time χ b 0 - χ.order := ⟨_, rfl⟩
  -- a facet `[C, g₀]` that contains `F₁`
  obtain ⟨C₀, u, hC₀, hu⟩ := common cs χ hF₁
  obtain ⟨A₀, hA₀, hA₀'⟩ := to_facet cs χ hC₀ u
  obtain ⟨a, g₀, ha, hag⟩ := (cl.2.1.2.2 s₀ A₀).1 hA₀
  have hF : ∀ v ∈ F₁, v ∈ vset χ a g₀ s₀ := fun v hv => by
    rw [← hag]; exact hA₀' v (hu v hv).1 (hu v hv).2
  -- Theorem 1
  obtain ⟨w, w1, w2⟩ := joint_lbl cs χ hM hb 0
    {p | ∃ i, a i = p.1 ∧ s₀ ≤ time χ (a i) p.2 ∧ time χ (a i) p.2 ≤ s₀ + χ.order + 1 ∧ FANPAIRS.cls (a i) p.2 (F16.CoxeterSystem.geometricRepresentation cs g₀ (lft χ p.2 (xv χ (a i)))) ∈ F₁}
    (by rintro p ⟨i, hi, -⟩; rw [← hi]; exact FANCHAR.mem_ap cs χ ha i) (v := F16.CoxeterSystem.geometricRepresentation cs g₀⁻¹ y')
    ⟨g₀⁻¹ * u', by rw [l0, mulA, ← hu']⟩ (by
      rintro ⟨c, m⟩ ⟨i, hi, t1, t2, hm⟩
      simp only at hi t1 t2 hm ⊢
      subst hi
      have hai := FANCHAR.mem_ap cs χ ha i
      have h1 := hl _ hm
      have hy : ∃ g : W, ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs g₀ (lft χ m (xv χ (a i))) = F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i)) :=
        ((F44.Vert.mem_verts_cpf cs χ _).1 ((cl.2.1.1 _).2 ⟨a i, hai, m, g₀, rfl⟩)).2
      obtain ⟨g, g1, g2⟩ := (((FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk (a i) hai b hb).2 _ y' hy ⟨u', hu'⟩ m 0
        (by change -1 ≤ time χ b 0 - time χ (a i) m; omega) (by change time χ b 0 - time χ (a i) m ≤ _; omega)).1 h1)
      have g1' : F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ (a i))) = F16.CoxeterSystem.geometricRepresentation cs g₀ (lft χ m (xv χ (a i))) := by
        refine Eq.trans g1 ?_
        rw [smul_smul, ← mul_zpow]; norm_num
      have g2' : F16.CoxeterSystem.geometricRepresentation cs g (lft χ 0 (xv χ b)) = y' := by
        refine Eq.trans g2 ?_
        rw [zpow_zero, one_smul]
      exact ⟨g₀⁻¹ * g, by rw [mulA, g1', inv_ap], by rw [mulA, g2']⟩)
  -- a cluster `D` that contains `b`
  obtain ⟨-, D, hD, hbD, hDc⟩ := F60.gamma_pure cs χ {b} ((F16.CpfApi.mem_gammaC_iff χ _).2 ⟨by simpa using hb, by simp⟩)
  obtain ⟨a', ha', hD'⟩ := FANDET.exists_list cs χ ((F76.OneSheet.isCluster_iff cs χ D).2 ⟨hD, hDc⟩)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hD' ▸ hbD (Finset.mem_singleton_self b) : b ∈ Finset.univ.image a')
  obtain ⟨G, hG⟩ := win a a' ha ha'
  obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG s₀
  have hF1 : ∀ v ∈ F₁, v ∈ vset χ a (g₀ * w) s₀ := by
    intro v hv
    obtain ⟨i, m, t1, t2, rfl⟩ := hF v hv
    refine ⟨i, m, t1, t2, ?_⟩
    rw [mulA, w1 (a i, m) ⟨i, rfl, t1, t2, hv⟩]
  have hv1 : (⟨b, y'⟩ : CPFVtx B) ∈ vset χ a' (g₀ * w * r) s₀ := by
    subst hj
    have t1 : s₀ ≤ time χ (a' j) 0 := by have := χ.order.cast_nonneg (α := ℤ); omega
    have t2 : time χ (a' j) 0 ≤ s₀ + χ.order + 1 := by omega
    refine ⟨j, 0, t1, t2, ?_⟩
    rw [mulA, hr j 0 t1 t2, FANTWO.yG_bot cs χ hM ha ha' hG (by omega), mulA, w2, ap_inv]
    unfold FANPAIRS.cls
    rw [zpow_zero, one_smul]
  obtain ⟨A, hA, eA⟩ := fac a (g₀ * w) s₀ ha
  obtain ⟨A', hA', eA'⟩ := fac a' (g₀ * w * r) s₀ ha'
  have hAA : ∀ v ∈ A, ∀ v' ∈ A', mixedAdj cs χ ω k v v' := by
    intro v hv v' hv'
    refine (FANPAIRS.unitProof_FANPAIRS.2.1 B W M cs hM χ ω hω k hk a a' G ha ha' hG s₀ r hr (g₀ * w) (g₀ * w * r)).2 rfl v ?_ v' ?_
    · rw [← eA]; exact hv
    · rw [← eA']; exact hv'
  have hFA : ∀ v ∈ F₁, v ∈ A := fun v hv => by rw [← Finset.mem_coe, eA]; exact hF1 v hv
  have hvA : (⟨b, y'⟩ : CPFVtx B) ∈ A' := by rw [← Finset.mem_coe, eA']; exact hv1
  refine ⟨fun s => ?_, ?_⟩
  · obtain ⟨a₁, g₁, ha₁, e₁⟩ := (cl.2.1.2.2 s A).1 hA
    obtain ⟨a₂, g₂, ha₂, e₂⟩ := (cl.2.1.2.2 s A').1 hA'
    obtain ⟨G₁, hG₁⟩ := win a₁ a₂ ha₁ ha₂
    obtain ⟨r₁, hr₁⟩ := FANTWO.trans_exists cs χ hM ha₁ ha₂ hG₁ s
    have h := (FANPAIRS.unitProof_FANPAIRS.2.1 B W M cs hM χ ω hω k hk a₁ a₂ G₁ ha₁ ha₂ hG₁ s r₁ hr₁ g₁ g₂).1 (by
      rw [← e₁, ← e₂]; exact fun v hv v' hv' => hAA v hv v' hv')
    exact ⟨a₁, a₂, G₁, r₁, g₁, ha₁, ha₂, hG₁, hr₁, fun v hv => by rw [← e₁]; exact hFA v hv, by rw [← h, ← e₂]; exact hvA⟩
  · unfold Xi
    refine Finset.mem_biUnion.2 ⟨A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true), ?_, Finset.mem_powerset.2 ?_⟩
    · unfold xiFacets
      refine Finset.mem_image.2 ⟨(A, A'), ?_, rfl⟩
      rw [F76.XiBase.mem_filter_inst, Finset.mem_product]
      exact ⟨⟨hA, hA'⟩, hAA⟩
    · refine Finset.union_subset_union (Finset.image_subset_image hFA) ?_
      rw [Finset.singleton_subset_iff]
      exact Finset.mem_image_of_mem _ hvA

theorem unitProof_CPFFLAG : UNIT_CPFFLAG := ⟨jointpos, facetflag, flagc, linkone, keep, orbitflag⟩

end CPFFLAG
