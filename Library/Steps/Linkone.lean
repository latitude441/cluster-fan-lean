/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanjoin
public import Library.Steps.Fanrs
public import Library.Steps.Fanpairs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of the two present papers. -/

namespace LINKONE

open F1 F16 F74 FANPLACE FANJOIN

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The printed Definition 1.1: the ordered pair `(v, v')` is linked if `v = [x; g l_x]` and `v' = [x'; g l_x']` for places `x`, `x'` with `-1 ≤ t_x' - t_x ≤ h + 1` and one `g ∈ W`. -/
def Linked (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (v v' : CPFVtx B) : Prop :=
  ∃ x x' : ℤ × B, Pl χ x ∧ Pl χ x' ∧ -1 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ χ.order + 1 ∧
    ∃ g : W, v = cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) ∧
      v' = cl χ st x' (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x'))

/-- `(A, A')` is a linked pair of facets of `CPF(W)`. -/
def LinkedF [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (A A' : Finset (CPFVtx B)) : Prop :=
  A ∈ facets (cpf cs χ) ∧ A' ∈ facets (cpf cs χ) ∧ ∀ v ∈ A, ∀ v' ∈ A', Linked χ ω st v v'

/-- `τ(A, A')`: the cone spanned by the vectors `ρ₁(v)`, `v ∈ A`, and `ρ₂(v')`, `v' ∈ A'`. -/
noncomputable def tau (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (A A' : Finset (CPFVtx B)) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  coneOf (xiRay χ k) (A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true))

/-- The set of the cones `τ(A, A')` for the linked pairs `(A, A')` of facets. -/
def Taus [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) := {K | ∃ A A', LinkedF cs χ ω st A A' ∧ K = tau χ k A A'}

end Defs

/-- The linked pairs and the symmetries, for `m = 1`.

Source. "Cluster parking functions and the doubled cluster fan", Lemma 5.14, parts (3) and (4), for `m = 1`; this is Lemma 2.12, parts (3) and (4), of "Convex polytopes and cluster stability
spaces from doubled cluster fans".

Notation. `Pl χ x` says that `x = (t, i)` is a place; `ll χ ω x` is `l_x`; `cl χ st x y` is the class `[x; y]`; `st` is `i ↦ i*`; `Rx χ`, `Sx χ`, `SRx χ` are `R`, `S₁`, `S₂`; `act cs w` is `w` on the
vertices. `xiRay χ k ⟨false, v⟩` is `ρ₁(v)` and `xiRay χ k ⟨true, v⟩` is `ρ₂(v)`. A point of `V_ℂ` is the pair (real part, imaginary part); `wmul`, `zmul`, `conj` are `w`, `ζ = exp(πi/(h+2))` and
the complex conjugation on it, and `zy χ t y` is `ζ^t y`.

Statement. (0) The names are the printed ones: for a place `x = (t, i)` and `y ∈ W l_x`, `R[x; y] = [(t+2, i); y]`, `S₁[x; y] = [(-t, i); y]`, `S₂[x; y] = [(-t-2, i); y]`, `w[x; y] = [x; w y]`,
`ρ₁[x; y] = ζ^t y` and `ρ₂[x; y] = ζ^(t+1) y`. (1) The relation `Linked` does not depend on the choice of the places: for all places `x`, `x'` with `-1 ≤ t_x' - t_x ≤ h + 1` and `y ∈ W l_x`, `y' ∈ W l_x'`,
the pair `([x; y], [x'; y'])` is linked if and only if `y = g l_x` and `y' = g l_x'` for one `g ∈ W`. (2) If `(v, v')` is linked, then `(w v, w v')` for each `w ∈ W`, `(R v', v)` and `(S₁ v, S₂ v')`
are linked. (3) If `(A, A')` is a linked pair of facets, then `(wA, wA')`, `(R A', A)` and `(S₁ A, S₂ A')` are linked pairs of facets, and `w τ(A, A') = τ(wA, wA')`, `ζ τ(A, A') = τ(R A', A)` and
`conj τ(A, A') = τ(S₁ A, S₂ A')`. (4) Each of the maps `w`, `ζ`, `conj` permutes the set of the cones `τ(A, A')`: the map `K ↦ (image of K)` is a bijection of this set onto itself.

Hand proof. (1) A theorem of the library compares a condition without places with the condition for given lifts; the first does not name the lifts, so the second does not depend on them. (2) Let `v = [x; g l_x]`, `v' = [x'; g l_x']`,
`x = (t, i)`, `x' = (t', i')` and `d = t' - t`, so `-1 ≤ d ≤ h + 1`. For `w` replace `g` by `w g`. Write `sh x = (t+h+2, i*)`; then `[sh x; -y] = [x; y]`, `l_(sh x) = -γ l_x` and `l_(t+2, i) = γ l_x`.
For `(R v', v)` take the places `(t'+2, i')` and `sh x`: their times differ by `h - d`, which is again between `-1` and `h + 1`, and the element `g γ⁻¹` gives both vertices. For `(S₁ v, S₂ v')` take the
places `(-t, i)` and `sh (-t'-2, i')`: their times differ by `h - d` again. As `l_(-t, i) = c_1 l_x`, the element `g c_1` gives both vertices. (The Lean proof uses the two library statements on the
condition without places, `FANZETA.adj_zeta` and `F78.SymPair.pair_lemma`, and (1).) (3) `R`, `S₁`, `S₂` and `w` are automorphisms of the complex, so they map facets to facets, and by (2) they keep the linked pairs. The
maps `w`, `ζ`, `conj` are linear and injective, and they map the vectors `ρ_ν` of the vertices to those of the images: `w ρ_ν(v) = ρ_ν(w v)`, `ζ ρ₁(v) = ρ₂(v)`, `ζ ρ₂(v) = ρ₁(R v)`,
`conj ρ_ν(v) = ρ_ν(S_ν v)`. So the cone goes to the cone of the images. (4) By (3) the map goes from the set of these cones into itself, it is injective, and the set is finite.

Fidelity. This is the whole of the printed parts (3) and (4) for `m = 1` and only for `m = 1`; `m ≥ 2` is `VIII11M.UNIT_VIII11M`. `Linked` is the printed Definition 1.1. The print defines the linked pairs
of level `m` in Definition 5.4 and says there that for `m = 1` this is Definition 1.1; that sentence is not proved here. `W` is finite and irreducible, given by a Coxeter system with a
two-colouring. No hypothesis is added: the weights `ω`, the map `st` and the numbers `k` (which only encode the angles of the rays) are those of the notation, and (0) says what the vectors are. Parts (1)
and (2) of the printed lemma are other theorems of the library. The statement is on the cones `τ(A, A')`, the maximal cones; for all cones of the fan see `FANZETA.UNIT_FANZETA`. -/
def UNIT_LINKONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, IsStar cs st → ∀ k, IsDecoration cs χ k →
      (∀ x, Pl χ x → ∀ (g : W) (y : B →₀ ℝ), y = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x) →
        Rx χ (cl χ st x y) = cl χ st (x.1 + 2, x.2) y ∧ Sx χ (cl χ st x y) = cl χ st (-x.1, x.2) y ∧ SRx χ (cl χ st x y) = cl χ st (-x.1 - 2, x.2) y ∧
        (∀ w : W, act cs w (cl χ st x y) = cl χ st x (F16.CoxeterSystem.geometricRepresentation cs w y)) ∧
        xiRay χ k ⟨false, cl χ st x y⟩ = zy χ x.1 y ∧ xiRay χ k ⟨true, cl χ st x y⟩ = zy χ (x.1 + 1) y) ∧
      (∀ x x', Pl χ x → Pl χ x' → -1 ≤ x'.1 - x.1 → x'.1 - x.1 ≤ χ.order + 1 → ∀ y y' : B →₀ ℝ,
        (∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) → (∃ g : W, y' = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x')) →
        (Linked χ ω st (cl χ st x y) (cl χ st x' y') ↔
          ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x) ∧ y' = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x'))) ∧
      (∀ v v', Linked χ ω st v v' →
        (∀ w : W, Linked χ ω st (act cs w v) (act cs w v')) ∧ Linked χ ω st (Rx χ v') v ∧ Linked χ ω st (Sx χ v) (SRx χ v')) ∧
      (∀ A A', LinkedF cs χ ω st A A' →
        (∀ w : W, LinkedF cs χ ω st (A.image (act cs w)) (A'.image (act cs w)) ∧ FANZETA.wmul cs w '' tau χ k A A' = tau χ k (A.image (act cs w)) (A'.image (act cs w))) ∧
        (LinkedF cs χ ω st (A'.image (Rx χ)) A ∧ FANZETA.zmul χ '' tau χ k A A' = tau χ k (A'.image (Rx χ)) A) ∧
        LinkedF cs χ ω st (A.image (Sx χ)) (A'.image (SRx χ)) ∧ FANZETA.conj '' tau χ k A A' = tau χ k (A.image (Sx χ)) (A'.image (SRx χ))) ∧
      (∀ w : W, Set.BijOn (fun K => FANZETA.wmul cs w '' K) (Taus cs χ ω st k) (Taus cs χ ω st k)) ∧
      Set.BijOn (fun K => FANZETA.zmul χ '' K) (Taus cs χ ω st k) (Taus cs χ ω st k) ∧
      Set.BijOn (fun K => FANZETA.conj '' K) (Taus cs χ ω st k) (Taus cs χ ω st k)

end LINKONE

namespace LINKONE

open F1 F16 F74 FANPLACE FANJOIN
open HXT41 (levIdx)
open FANLINK (lft time)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B} (hst : IsStar cs st)
  {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hω hst in
theorem ll_pow (x : ℤ × B) (m : ℤ) : ll χ ω (shf χ st m x) = ((-1 : ℝ) ^ m) • ρ (gam χ ^ m) (ll χ ω x) := by
  induction m using Int.induction_on with
  | zero => rw [shf_zero, zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]
  | succ n ih =>
    rw [shf_succ cs χ hst, ll_T cs χ hM hω hst, ih, map_smul, ← mulA, zpow_add_one₀ (by norm_num), mul_neg_one, neg_smul, ← zpow_one_add, add_comm (1 : ℤ)]
  | pred n ih =>
    have e : shf χ st (-(n : ℤ)) x = T cs χ st (shf χ st (-(n : ℤ) - 1) x) := by rw [← shf_succ cs χ hst]; congr 1; ring
    rw [e, ll_T cs χ hM hω hst] at ih
    have h2 : ll χ ω (shf χ st (-(n : ℤ) - 1) x) = -ρ (gam χ)⁻¹ (-ρ (gam χ) (ll χ ω (shf χ st (-(n : ℤ) - 1) x))) := by
      rw [map_neg, neg_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
    rw [h2, ih, map_smul, ← mulA, zpow_sub_one₀ (by norm_num), inv_neg_one, mul_neg_one, neg_smul, ← zpow_neg_one (gam χ), ← zpow_add, show (-1 : ℤ) + -(n : ℤ) = -(n : ℤ) - 1 by ring]

theorem gam_c0 (m : ℤ) : gam χ ^ m * χ.prod false = χ.prod false * (χ.prod true * χ.prod false) ^ m := by
  have h : SemiconjBy (χ.prod false) (χ.prod true * χ.prod false) (gam χ) := by unfold SemiconjBy gam; rw [mul_assoc]
  exact (h.zpow_right m).eq.symm

include hM hω hst in
/-- a place as a lift of its label -/
theorem lift_spec {x : ℤ × B} (hx : Pl χ x) : time χ (lab χ st x) (num χ x) = x.1 ∧ ll χ ω x = ρ (χ.prod false) (lft χ (num χ x) (xv χ (lab χ st x))) := by
  have hu := pl_shf cs χ hM hst hx (-num χ x)
  obtain ⟨h0, h1⟩ := rep_range cs χ (st := st) x
  have ht := rep_time cs χ (st := st) x
  have ha := lab_mem cs χ hM hω hst hx
  constructor
  · have h2 := pos_bt cs χ hM hst (lev_pos cs χ hM hω hst) hu h0 h1
    unfold time
    change (levIdx χ (bt χ (shf χ st (-num χ x) x)) : ℤ) + _ = _
    rw [h2, ht, Int.emod_def]
    unfold num; ring
  · have h3 := ll_pow cs χ hM hω hst (shf χ st (-num χ x) x) (num χ x)
    rw [shf_add cs χ hst, add_neg_cancel, shf_zero] at h3
    have h4 : ll χ ω (shf χ st (-num χ x) x) = ρ (χ.prod false) (xv χ (lab χ st x)) := by
      rw [xv_lam cs χ hM hω hst ha, ← mulA, HXT190.colour_prod_sq, F16.Glue.geometricRepresentation_one_apply]
      exact lam_bt cs χ hM hω hu
    rw [h3, h4, ← mulA, gam_c0, mulA]
    unfold lft
    rw [map_smul]

theorem sgn_sq (m : ℤ) (y : B →₀ ℝ) : ((-1 : ℝ) ^ m) • ((-1 : ℝ) ^ m) • y = y := by
  rw [smul_smul, ← mul_zpow]; norm_num

include hM hω hst in
theorem orb_xv {x : ℤ × B} (hx : Pl χ x) {y : B →₀ ℝ} (h : ∃ g : W, y = ρ g (ll χ ω x)) : ∃ g : W, ((-1 : ℝ) ^ num χ x) • y = ρ g (xv χ (lab χ st x)) := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g * χ.prod false * (χ.prod true * χ.prod false) ^ num χ x, ?_⟩
  rw [(lift_spec cs χ hM hω hst hx).2]
  unfold lft
  rw [map_smul, map_smul, sgn_sq, mulA, mulA]

include hM hω hst hk in
/-- the condition without places is the condition for any choice of the places -/
theorem adj_at {x x' : ℤ × B} (hx : Pl χ x) (hx' : Pl χ x') (h0 : -1 ≤ x'.1 - x.1) (h1 : x'.1 - x.1 ≤ χ.order + 1) {y y' : B →₀ ℝ}
    (hy : ∃ g : W, y = ρ g (ll χ ω x)) (hy' : ∃ g : W, y' = ρ g (ll χ ω x')) :
    mixedAdj cs χ ω k (cl χ st x y) (cl χ st x' y') ↔ ∃ g : W, y = ρ g (ll χ ω x) ∧ y' = ρ g (ll χ ω x') := by
  obtain ⟨t1, l1⟩ := lift_spec cs χ hM hω hst hx
  obtain ⟨t2, l2⟩ := lift_spec cs χ hM hω hst hx'
  have H := (FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk (lab χ st x) (lab_mem cs χ hM hω hst hx) (lab χ st x') (lab_mem cs χ hM hω hst hx')).2
    (((-1 : ℝ) ^ num χ x) • y) (((-1 : ℝ) ^ num χ x') • y') (orb_xv cs χ hM hω hst hx hy) (orb_xv cs χ hM hω hst hx' hy') (num χ x) (num χ x')
    (by rw [t1, t2]; exact h0) (by rw [t1, t2]; exact h1)
  rw [sgn_sq, sgn_sq] at H
  refine H.trans ⟨?_, ?_⟩
  · rintro ⟨g, e1, e2⟩
    refine ⟨g * χ.prod false, ?_, ?_⟩
    · rw [l1, ← mulA, mul_assoc, HXT190.colour_prod_sq, mul_one, e1]
    · rw [l2, ← mulA, mul_assoc, HXT190.colour_prod_sq, mul_one, e2]
  · rintro ⟨g, e1, e2⟩
    refine ⟨g * χ.prod false, ?_, ?_⟩
    · rw [mulA, ← l1, e1]
    · rw [mulA, ← l2, e2]

include hM hω hst in
theorem linked_verts {v v' : CPFVtx B} (h : Linked χ ω st v v') : v ∈ verts (cpf cs χ) ∧ v' ∈ verts (cpf cs χ) := by
  obtain ⟨x, x', hx, hx', -, -, g, rfl, rfl⟩ := h
  exact ⟨cl_mem cs χ hM hω hst hx g, cl_mem cs χ hM hω hst hx' g⟩

include hM hω hst hk in
/-- the relation of the library is the printed relation -/
theorem adj_iff {v v' : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hv' : v' ∈ verts (cpf cs χ)) : mixedAdj cs χ ω k v v' ↔ Linked χ ω st v v' := by
  constructor
  · intro h
    obtain ⟨x, hx, a0, a1, r1, g, p1⟩ := vert_cl cs χ hM hω hst hv
    obtain ⟨x', hx', b0, b1, r2, g', p2⟩ := vert_cl cs χ hM hω hst hv'
    have e1 : v = cl χ st x (ρ g (ll χ ω x)) := by rw [cl_window cs χ a0 a1, ← r1, ← p1]
    have e2 : v' = cl χ st x' (ρ g' (ll χ ω x')) := by rw [cl_window cs χ b0 b1, ← r2, ← p2]
    obtain ⟨z, hz, c0, c1, u, e3⟩ : ∃ z, Pl χ z ∧ -1 ≤ z.1 - x.1 ∧ z.1 - x.1 ≤ χ.order + 1 ∧ ∃ u : W, v' = cl χ st z (ρ u (ll χ ω z)) := by
      by_cases hc : -1 ≤ x'.1 - x.1
      · exact ⟨x', hx', hc, by omega, g', e2⟩
      · refine ⟨T cs χ st x', pl_T cs χ hM hst hx', ?_, ?_, g' * (gam χ)⁻¹, ?_⟩
        · unfold T; dsimp only; omega
        · unfold T; dsimp only; omega
        · rw [ll_T cs χ hM hω hst, map_neg, mulA, F16.Glue.geometricRepresentation_inv_apply_apply, cl_T cs χ hst]
          exact e2
    rw [e1, e3] at h
    obtain ⟨q, q1, q2⟩ := (adj_at cs χ hM hω hst hk hx hz c0 c1 ⟨g, rfl⟩ ⟨u, rfl⟩).1 h
    exact ⟨x, z, hx, hz, c0, c1, q, by rw [e1, q1], by rw [e3, q2]⟩
  · rintro ⟨x, x', hx, hx', h0, h1, g, rfl, rfl⟩
    exact (adj_at cs χ hM hω hst hk hx hx' h0 h1 ⟨g, rfl⟩ ⟨g, rfl⟩).2 ⟨g, rfl, rfl⟩

theorem act_cl (w : W) (x : ℤ × B) (y : B →₀ ℝ) : act cs w (cl χ st x y) = cl χ st x (ρ w y) := by
  unfold act cl
  dsimp only
  rw [map_smul]

theorem linked_act {v v' : CPFVtx B} (h : Linked χ ω st v v') (w : W) : Linked χ ω st (act cs w v) (act cs w v') := by
  obtain ⟨x, x', hx, hx', h0, h1, g, rfl, rfl⟩ := h
  exact ⟨x, x', hx, hx', h0, h1, w * g, by rw [act_cl, mulA], by rw [act_cl, mulA]⟩

include hM hω hst in
theorem linked_sym {v v' : CPFVtx B} (hk : IsDecoration cs χ k) (h : Linked χ ω st v v') : Linked χ ω st (Rx χ v') v ∧ Linked χ ω st (Sx χ v) (SRx χ v') := by
  obtain ⟨hv, hv'⟩ := linked_verts cs χ hM hω hst h
  have ha := (adj_iff cs χ hM hω hst hk hv hv').2 h
  constructor
  · exact (adj_iff cs χ hM hω hst hk (F47.OptApi.rx_mem_verts cs χ hv') hv).1 (FANZETA.adj_zeta cs hM χ hω k hk hv hv' ha)
  · have h1 := F78.SymPair.pair_lemma cs hM χ ω hω k hk hv hv' ha
    have e1 : Tmap χ Refl.S 1 v = Sx χ v := congrArg (Sx χ) (F74.Def.act_one cs v)
    have e2 : Tmap χ Refl.SR 1 v' = SRx χ v' := congrArg (SRx χ) (F74.Def.act_one cs v')
    rw [e1, e2] at h1
    exact (adj_iff cs χ hM hω hst hk (F52.Shared.sx_mem_verts (F18.CoxFactor.mk B M W cs χ hM) hv) (F52.Shared.srx_mem_verts (F18.CoxFactor.mk B M W cs χ hM) hv')).1 h1

/-- an automorphism of the complex maps facets to facets -/
theorem aut_facet {f : CPFVtx B → CPFVtx B} (hf : FANRS.IsAut (cpf cs χ) f) {s : Finset (CPFVtx B)} (hs : s ∈ facets (cpf cs χ)) : s.image f ∈ facets (cpf cs χ) := by
  classical
  obtain ⟨hB, hF⟩ := hf
  rw [F1.Glue.mem_facets_iff] at hs ⊢
  obtain ⟨h1, h2⟩ := hs
  have hsv := cpf_face_subset_verts cs χ s h1
  refine ⟨(hF s hsv).1 h1, fun t ht hst => ?_⟩
  have htv := cpf_face_subset_verts cs χ t ht
  let r := (verts (cpf cs χ)).filter fun v => f v ∈ t
  have hr : r.image f = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hB.surjOn (Finset.mem_coe.2 (htv hy))
      exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hy⟩, rfl⟩
  have hrX : r ∈ cpf cs χ := (hF r (Finset.filter_subset _ _)).2 (by rw [hr]; exact ht)
  have hsr : s ⊆ r := fun v hv => Finset.mem_filter.2 ⟨hsv hv, hst (Finset.mem_image_of_mem _ hv)⟩
  rw [h2 r hrX hsr, hr]

include hM in
theorem act_facet (w : W) {s : Finset (CPFVtx B)} (hs : s ∈ facets (cpf cs χ)) : s.image (act cs w) ∈ facets (cpf cs χ) := by
  convert HXT74.act_mem_facets cs χ w hs

include hM hω hst hk in
theorem linkedF_xi {A A' : Finset (CPFVtx B)} (h : LinkedF cs χ ω st A A') : A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true) ∈ Xi cs χ ω k := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hV : ∀ {s : Finset (CPFVtx B)}, s ∈ facets (cpf cs χ) → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun hs v hv =>
    cpf_face_subset_verts cs χ _ (Finset.mem_filter.1 hs).1 hv
  unfold Xi
  refine Finset.mem_biUnion.2 ⟨_, ?_, Finset.mem_powerset.2 (Finset.Subset.refl _)⟩
  unfold xiFacets
  exact Finset.mem_image.2 ⟨(A, A'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, fun v hv v' hv' =>
    (adj_iff cs χ hM hω hst hk (hV h1 v hv) (hV h2 v' hv')).2 (h3 v hv v' hv')⟩, rfl⟩

/-- the image of the set of the vertices of `τ(A, A')` under a map of the two copies -/
theorem im_un (Z : XiVtx B → XiVtx B) {f g : CPFVtx B → CPFVtx B} {b : Bool} (h1 : ∀ v, Z ⟨false, v⟩ = ⟨b, f v⟩) (h2 : ∀ v, Z ⟨true, v⟩ = ⟨!b, g v⟩) (A A' : Finset (CPFVtx B)) :
    (A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true)).image Z = (A.image f).image (XiVtx.mk b) ∪ (A'.image g).image (XiVtx.mk (!b)) := by
  rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]
  congr 1
  · exact Finset.image_congr fun v _ => h1 v
  · exact Finset.image_congr fun v _ => h2 v

theorem taus_fin : (Taus cs χ ω st k).Finite := by
  refine (((facets (cpf cs χ)).product (facets (cpf cs χ))).finite_toSet.image fun p => tau χ k p.1 p.2).subset ?_
  rintro K ⟨A, A', h, rfl⟩
  exact ⟨(A, A'), Finset.mem_coe.2 (Finset.mem_product.2 ⟨h.1, h.2.1⟩), rfl⟩

theorem taus_bij {f : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)} (hf : Function.Injective f) (h : ∀ K ∈ Taus cs χ ω st k, f '' K ∈ Taus cs χ ω st k) :
    Set.BijOn (fun K => f '' K) (Taus cs χ ω st k) (Taus cs χ ω st k) := by
  have hi : Set.InjOn (fun K => f '' K) (Taus cs χ ω st k) := (Set.image_injective.2 hf).injOn
  refine ⟨h, hi, ?_⟩
  have e : (fun K => f '' K) '' Taus cs χ ω st k = Taus cs χ ω st k :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 h) (Set.ncard_image_of_injective _ (Set.image_injective.2 hf)).ge (taus_fin cs χ)
  exact e.ge

end Main

theorem unitProof_LINKONE : UNIT_LINKONE := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst k hk
  obtain ⟨-, -, ⟨-, nr⟩, ns, -⟩ := FANJOIN.notation_proof B W M cs hM χ ω hω st hst k hk
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  obtain ⟨-, hZ⟩ := FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk
  obtain ⟨-, ⟨aR, aS, aT⟩, -, -⟩ := FANRS.unitProof_FANRS B W M cs hM χ
  have hV : ∀ {s : Finset (CPFVtx B)}, s ∈ facets (cpf cs χ) → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun hs v hv =>
    cpf_face_subset_verts cs χ _ (Finset.mem_filter.1 hs).1 hv
  have injW : ∀ w : W, Function.Injective (FANZETA.wmul cs w) := fun w x y h =>
    Prod.ext (F16.Glue.geometricRepresentation_apply_injective cs w (congrArg Prod.fst h)) (F16.Glue.geometricRepresentation_apply_injective cs w (congrArg Prod.snd h))
  have injZ : Function.Injective (FANZETA.zmul (B := B) χ) := FANZETA.rotL_inj _
  have injC : Function.Injective (FANZETA.conj (B := B)) := fun x y h => by
    have a1 : x.1 = y.1 := (congrArg Prod.fst h : (FANZETA.conj x).1 = (FANZETA.conj y).1)
    have a2 : -x.2 = -y.2 := (congrArg Prod.snd h : (FANZETA.conj x).2 = (FANZETA.conj y).2)
    exact Prod.ext a1 (neg_injective a2)
  have eC : ⇑(LinearMap.prodMap (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (-LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) = FANZETA.conj (B := B) := by
    funext z; rfl
  have key : ∀ A A', LinkedF cs χ ω st A A' →
        (∀ w : W, LinkedF cs χ ω st (A.image (act cs w)) (A'.image (act cs w)) ∧ FANZETA.wmul cs w '' tau χ k A A' = tau χ k (A.image (act cs w)) (A'.image (act cs w))) ∧
        (LinkedF cs χ ω st (A'.image (Rx χ)) A ∧ FANZETA.zmul χ '' tau χ k A A' = tau χ k (A'.image (Rx χ)) A) ∧
        LinkedF cs χ ω st (A.image (Sx χ)) (A'.image (SRx χ)) ∧ FANZETA.conj '' tau χ k A A' = tau χ k (A.image (Sx χ)) (A'.image (SRx χ)) := by
    intro A A' h
    have hI := hF.2.2.1 _ (linkedF_xi cs χ hM hω hst hk h)
    obtain ⟨h1, h2, h3⟩ := h
    have hmem : ∀ a ∈ A.image (XiVtx.mk false) ∪ A'.image (XiVtx.mk true), (∃ v ∈ verts (cpf cs χ), a = ⟨false, v⟩) ∨ ∃ v ∈ verts (cpf cs χ), a = ⟨true, v⟩ := by
      intro a ha
      rcases Finset.mem_union.1 ha with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact Or.inl ⟨v, hV h1 v hv, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h; exact Or.inr ⟨v, hV h2 v hv, rfl⟩
    refine ⟨fun w => ⟨⟨act_facet cs χ hM w h1, act_facet cs χ hM w h2, ?_⟩, ?_⟩, ⟨⟨aut_facet cs χ aR h2, h1, ?_⟩, ?_⟩, ⟨aut_facet cs χ aS h1, aut_facet cs χ aT h2, ?_⟩, ?_⟩
    · intro v hv v' hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hv'
      exact linked_act cs χ (h3 u hu u' hu') w
    · have h := FANZETA.image_cone hI (LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs w) (F16.CoxeterSystem.geometricRepresentation cs w)) (injW w)
        (fun v => ⟨v.half, act cs w v.vtx⟩) (fun a ha => by
          rcases hmem a ha with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
          · exact (((hZ v hv).1 w).2 false).symm
          · exact (((hZ v hv).1 w).2 true).symm)
      rw [im_un _ (b := false) (f := act cs w) (g := act cs w) (fun _ => rfl) (fun _ => rfl)] at h
      exact h
    · intro v hv v' hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact (linked_sym cs χ hM hω hst hk (h3 v' hv' u hu)).1
    · have h := FANZETA.image_cone hI (ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2))) injZ (FANZETA.Zv χ) (fun a ha => by
          rcases hmem a ha with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
          · exact ((hZ v hv).2.1.2.1).symm
          · exact ((hZ v hv).2.1.2.2).symm)
      rw [im_un _ (b := true) (f := id) (g := Rx χ) (fun _ => rfl) (fun _ => rfl), Finset.image_id, Finset.union_comm (A.image (XiVtx.mk true))] at h
      exact h
    · intro v hv v' hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hv'
      exact (linked_sym cs χ hM hω hst hk (h3 u hu u' hu')).2
    · have h := FANZETA.image_cone hI (LinearMap.prodMap (LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (-LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) (by rw [eC]; exact injC)
        (fun v => if v.half then ⟨true, SRx χ v.vtx⟩ else ⟨false, Sx χ v.vtx⟩) (fun a ha => by
          rcases hmem a ha with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
          · rw [eC]; exact ((hZ v hv).2.2.2.2.1).symm
          · rw [eC]; exact ((hZ v hv).2.2.2.2.2).symm)
      rw [eC, im_un _ (b := false) (f := Sx χ) (g := SRx χ) (fun _ => rfl) (fun _ => rfl)] at h
      exact h
  refine ⟨fun x hx g y hy => ?_, fun x x' hx hx' h0 h1 y y' hy hy' => ?_, fun v v' h => ⟨linked_act cs χ h, linked_sym cs χ hM hω hst hk h⟩, key,
    fun w => taus_bij cs χ (injW w) ?_, taus_bij cs χ injZ ?_, taus_bij cs χ injC ?_⟩
  · obtain ⟨e1, e2, e3⟩ := ns x hx g y hy
    exact ⟨e1, e2, e3, fun w => act_cl cs χ w x y, (nr x hx y).1, (nr x hx y).2⟩
  · rw [← adj_at cs χ hM hω hst hk hx hx' h0 h1 hy hy', adj_iff cs χ hM hω hst hk]
    · obtain ⟨g, rfl⟩ := hy; exact cl_mem cs χ hM hω hst hx g
    · obtain ⟨g, rfl⟩ := hy'; exact cl_mem cs χ hM hω hst hx' g
  · rintro _ ⟨A, A', h, rfl⟩
    exact ⟨_, _, ((key A A' h).1 w).1, ((key A A' h).1 w).2⟩
  · rintro _ ⟨A, A', h, rfl⟩
    exact ⟨_, _, (key A A' h).2.1.1, (key A A' h).2.1.2⟩
  · rintro _ ⟨A, A', h, rfl⟩
    exact ⟨_, _, (key A A' h).2.2.1, (key A A' h).2.2.2⟩

end LINKONE
