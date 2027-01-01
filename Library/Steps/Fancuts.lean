/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fancone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANCUTS

open F1 F16 F74 FANCHAR FANPLACE FANCONE
open HXT41 (levIdx)

/-- The map `ϱ` from `H` to `V`: the basis vector of the lift number `m` of the label `a i` goes to the root `d_a` of this lift. -/
noncomputable def rhoV {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a : B → B →₀ ℝ) : HH B →ₗ[ℝ] (B →₀ ℝ) :=
  (Finsupp.linearCombination ℝ fun p : B × ℤ => F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ p.2 (a p.1)) : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))

/-- The map `ϱ` and the cut spaces: `ϱ` maps the vector of a lift of `D` to the root of this lift, and it is injective on each cut space. -/
def RHO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      (∀ j m, rhoV χ a (eB χ a a' G (j, m)) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m (a' j))) ∧
      ∀ s, ∀ w ∈ cut χ a a' G s, rhoV χ a w = 0 → w = 0

/-- The operators Up and Dn on the vectors of V.

Source. A step towards Proposition 4.4 and Lemma 4.6 of the paper on the doubled cluster fan: the action of Up and Dn
on the vectors of V.

Hand proof. The map rho sends the lift b~ of a label b of the second cluster to the vector d_b, and it is injective on
the cut space V_s at each time s. The printed formula is the image under rho of a truncation of w. This truncation
lies in V_(s+1), and it differs from Up w by a vector of B_(<s+1) + A_(>=s+1). That sum meets the cut space V_(s+1)
only in 0, so the truncation is Up w. Applying rho gives the formula for rho(Up w). The proof for Dn is the same with
the time reversed.

Fidelity. The formula is used in the text and is not a numbered statement of the paper. Only m = 1.
-/
def OPS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      (∀ U : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → ∀ w s, rhoV χ a ((U w).1 (s + 1)) = upV χ ω a' s (rhoV χ a (w.1 s))) ∧
      ∀ D : Module.End ℝ (cutSeq χ a a' G), IsDn χ a a' G D → ∀ w s, rhoV χ a ((D w).1 (s - 1)) = dnV χ ω a s (rhoV χ a (w.1 s))

/-- For `x ∈ X_s` there is an element of the cut space at `s` with the vector `d_x`; if `d_x = ∑ g_b d_b` with lifts `b` of `D` in `[s, s + h]`, then
this element is `∑ g_b b~`.

Source. Lemma 4.6(1) of the paper on the doubled cluster fan.

Hand proof. Let x be a label of the first cluster C with lift at a time in the window of s. The vectors that are fixed
by the projection attached to C at time s and that are killed by a sufficiently high power of Up form a space which
contains d_x. Going back down from that power with Dn shows that d_x = rho(v) for a vector v of the cut space V_s. The
map rho is injective on combinations of lifts of labels of the second cluster D in one window, so the expansion d_x =
sum_b g_b d_b is unique. Hence v = sum_b g_b b~.

Fidelity. This route is not the printed one, which uses an inequality for truncations. Only m = 1 and only part (1);
parts (2) and (3) of the lemma are not here.
-/
def XINV : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ (s : ℤ) (x : ℤ × B), Xs χ ω a a' s x → ∃ w ∈ cut χ a a' G s, rhoV χ a w = dd χ x ∧
        ∀ (g : B → ℝ) (N : B → ℤ), (∀ j, g j ≠ 0 → s ≤ time χ (a' j) (N j) ∧ time χ (a' j) (N j) ≤ s + χ.order) →
          dd χ x = ∑ j, g j • F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ (N j) (a' j)) → w = ∑ j, g j • eB χ a a' G (j, N j)

/-- The cone `K_s` spans the cut space at `s`.

Source. Lemma 4.8 of the paper on the doubled cluster fan.

Hand proof. The cut space V_s is spanned by the projections of the lifts b~ with s <= t_b <= s + h - 1. At a late time
T these projections are the lifts b~ themselves for b in the slice X_T. The operator Dn maps the span at time t + 1
into the span at time t, so by descent all of them lie in the span of the preimages of the vectors d_x, x in X_s.
Conversely each d_x, x in X_s, has a preimage in V_s by XINV. So V_s is the span of these preimages.

Fidelity. Only m = 1. The statement is for the linear span of the d_x, x in X_s, where the printed text also uses the
cone.
-/
def SPAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ s : ℤ, Submodule.map (rhoV χ a) (cut χ a a' G s) = Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' s x})

/-- Source. Lemmas 4.6(1) and 4.8 of the paper on the doubled cluster fan, and a step towards Proposition 4.7. It is the
conjunction of RHO, OPS, XINV and SPAN.

Hand proof. RHO: rho is defined on the basis of the lifts a~ of the labels of the first cluster C by rho(a~) = d_a.
The matrix G expands b~ in the a~ in the same way as d_b in the d_a, so rho(b~) = d_b for each lift b of a label of
the second cluster D. A vector of a cut space V_s is a combination of lifts of D in one window. If its image is 0, the
pairing with l_b for the latest lift b that occurs gives the coefficient of b, so this coefficient is 0; hence the
vector is 0, and rho is injective on V_s. The proofs of OPS, XINV and SPAN are given with their statements
above.

Fidelity. Only m = 1. The unit gives the tools for Proposition 4.7 (the map rho and its inverse on the vectors d_x);
it does not state that proposition.
-/
def UNIT_FANCUTS : Prop := RHO ∧ OPS ∧ XINV ∧ SPAN

end FANCUTS

namespace FANCUTS

open F1 F16 F74 FANCHAR FANPLACE FANCONE SGINST Module
open HXT41 (levIdx)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section Abs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]
variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

local notation "τA" => tm α ((h : ℤ) + 2)
local notation "τB" => tm β ((h : ℤ) + 2)

include hd in
theorem dn_in {s : ℤ} {w : H} (hw : InV bA bB α β h (s + 1) w) : InV bA bB α β h s (tr bA τA (fun t => t < s) w) := by
  refine ⟨sup_tr _ _ _ _, ?_⟩
  have e := tr_true bA τA (S := fun t => t < s) w
  rw [show tr bA τA (fun t => t < s) w = w - tr bA τA (fun t => ¬ t < s) w from eq_sub_of_add_eq e.symm]
  exact (hw.2.mono fun t ht => by linarith).sub (A_ge hd ((sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht))

include hd in
theorem up_in {s : ℤ} {w : H} (hw : InV bA bB α β h s w) : InV bA bB α β h (s + 1) (tr bB τB (fun t => s + 1 ≤ t) w) := by
  refine ⟨?_, sup_tr _ _ _ _⟩
  have e := tr_true bB τB (S := fun t => s + 1 ≤ t) w
  rw [show tr bB τB (fun t => s + 1 ≤ t) w = w - tr bB τB (fun t => ¬ s + 1 ≤ t) w from eq_sub_of_add_eq e.symm]
  exact (hw.1.mono fun t ht => by linarith).sub (B_lt hd ((sup_tr _ _ _ _).mono fun t ht => not_le.1 ht))

include hd in
theorem compl_zero {s : ℤ} {x : H} (hx : InV bA bB α β h s x) {y z : H} (hy : Sup bB τB (fun t => t < s) y) (hz : Sup bA τA (fun t => s ≤ t) z) (e : x = y + z) : x = 0 := by
  have z0 : z = 0 := by
    refine Sup.disj (b := bA) (S := fun t => s ≤ t) hz ?_
    have := hx.1.sub (B_lt hd hy)
    rw [e, add_sub_cancel_left] at this
    exact this.mono fun t ht => by simpa using ht
  rw [z0, add_zero] at e
  exact Sup.disj (b := bB) (S := fun t => t < s) (e ▸ hy) (hx.2.mono fun t ht => by simpa using ht)

include hd in
theorem B_range {s : ℤ} {w : H} (hw : InV bA bB α β h s w) : Sup bB τB (fun t => s ≤ t ∧ t < s + h) w := fun p hp => ⟨hw.2 p hp, A_lt hd hw.1 p hp⟩
end Abs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

set_option maxHeartbeats 800000 in
theorem dat {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    ∃ bA bB : Basis (B × ℤ) ℝ (HH B), (∀ p, bA p = eA p) ∧ (∀ p, bB p = eB χ a a' G p) ∧
      Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) ∧
      SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (levIdx χ v : ℤ)) a a' G := by
  obtain ⟨G0, hP, hw, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := fwd cs χ hM ha ha' hP hG
  have hGK := laurent_swap G K (fun i j => num χ (a i) (a' j)) σ hKG
  let κ : B → B → ℤ := fun i j => num χ (a i) (a' j)
  let e : HH B ≃ₗ[ℝ] HH B := (LinearEquiv.ofLinearMap (sub G κ) (sub (fun b i => K i b) (fun b i => σ i b))
    (sub_sub (fun b i => K i b) (fun j i => G i j) (fun b i => σ i b) (fun j i => κ i j) (fun i' i n => by
      rw [← hGK i' i n]))
    (sub_sub G K κ σ hKG) : ((B × ℤ) →₀ ℝ) ≃ₗ[ℝ] ((B × ℤ) →₀ ℝ))
  let bA : Basis (B × ℤ) ℝ (HH B) := (Finsupp.basisSingleOne : Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ))
  let bB : Basis (B × ℤ) ℝ (HH B) := bA.map e
  have hA : ∀ p, bA p = eA p := fun p => congrFun (Finsupp.coe_basisSingleOne (R := ℝ) (ι := B × ℤ)) p
  have hB : ∀ p, bB p = eB χ a a' G p := fun p => by
    rw [Basis.map_apply, hA]; exact sub_single G κ p.1 p.2
  have hAB : ∀ i m, eA (i, m) = ∑ j, K i j • eB χ a a' G (j, m + σ i j) := fun i m => by
    have h1 : e.symm (eA (i, m)) = ∑ j, K i j • eA (j, m + σ i j) := sub_single (fun b i => K i b) (fun b i => σ i b) i m
    rw [← e.apply_symm_apply (eA (i, m)), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hA, ← hB]; rfl
  have hd : Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    refine ⟨fun i m => ?_, fun j m => ?_, fun i => by positivity, fun i => ?_, fun q p hp => ?_, fun q p hp => ?_⟩
    · rw [hA, hA, shft_eA]
    · rw [hB, hB]; unfold eB; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, shft_eA]
      simp only [add_right_comm]
    · have := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1; omega
    · obtain ⟨j, m⟩ := q
      rw [hB, eB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply] at hi
      split_ifs at hi with h1
      · subst h1
        have hg : G i j ≠ 0 := fun h => hi (by rw [h]; simp)
        have t1 : (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧ (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := hP.time i j
        have t2 : ¬ (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) = 0 := fun h =>
          hg (hP.G_late (by change (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) ≤ 1; omega) (Or.inl h))
        have t3 : (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) := by omega
        simp only [tm]
        constructor <;> linarith [t1.1]
      · simp at hi
    · obtain ⟨i, m⟩ := q
      rw [hA, hAB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hB, Basis.repr_self, Finsupp.single_apply] at hj
      split_ifs at hj with h1
      · subst h1
        have hk : K i j ≠ 0 := fun h => hj (by rw [h]; simp)
        have := hKt i j hk
        simp only [time] at this
        simp only [tm]
        constructor <;> linarith [this.1, this.2]
      · simp at hj
  exact ⟨bA, bB, hA, hB, hd, hP⟩

section Main
variable {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G)

local notation "lvl" => (fun v : B →₀ ℝ => (levIdx χ v : ℤ))
local notation "τa" => tm (fun i => (levIdx χ (a i) : ℤ)) ((χ.order : ℤ) + 2)
local notation "τb" => tm (fun j => (levIdx χ (a' j) : ℤ)) ((χ.order : ℤ) + 2)

/-- The map `ϱ` in the moved frame. -/
noncomputable def r0 (a : B → B →₀ ℝ) : HH B →ₗ[ℝ] (B →₀ ℝ) := (ρ (χ.prod false)).comp (rhoV χ a)

theorem r0_back (w : HH B) : rhoV χ a w = ρ (χ.prod false) (r0 cs χ a w) := by unfold r0; rw [LinearMap.comp_apply, c0c0]

theorem rhoV_eA (i : B) (m : ℤ) : rhoV χ a (eA (i, m)) = ρ (χ.prod false) (lft χ m (a i)) := by
  have := Finsupp.linearCombination_single ℝ (v := fun p : B × ℤ => ρ (χ.prod false) (lft χ p.2 (a p.1))) (1 : ℝ) (i, m)
  rw [one_smul] at this
  exact this

theorem r0_eA (i : B) (m : ℤ) : r0 cs χ a (eA (i, m)) = (deck cs χ hM).f m (a i) := by
  unfold r0; rw [LinearMap.comp_apply, rhoV_eA, c0c0]; rfl

theorem r0_eB (hP : SGAL.Gal.Pair (deck cs χ hM) lvl a a' G) (j : B) (m : ℤ) : r0 cs χ a (eB χ a a' G (j, m)) = (deck cs χ hM).f m (a' j) := by
  rw [hP.lift_exp j m]; unfold eB; rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, r0_eA cs χ hM]; rfl

variable (a a' G) in
/-- The abstract data. -/
structure Setup (bA bB : Basis (B × ℤ) ℝ (HH B)) : Prop where
  hA : ∀ p, bA p = eA p
  hB : ∀ p, bB p = eB χ a a' G p
  hd : Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)
  hP : SGAL.Gal.Pair (deck cs χ hM) (fun v => (levIdx χ v : ℤ)) a a' G
  rA : ∀ i m, r0 cs χ a (bA (i, m)) = (deck cs χ hM).f m (a i)
  rB : ∀ j m, r0 cs χ a (bB (j, m)) = (deck cs χ hM).f m (a' j)
  cut : ∀ s w, w ∈ cut χ a a' G s ↔ InV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order s w
  spa : ∀ S w, w ∈ spA χ a S ↔ Sup bA τa (fun t => t ∈ S) w
  spb : ∀ S w, w ∈ spB χ a a' G S ↔ Sup bB τb (fun t => t ∈ S) w

include ha ha' hG in
theorem setup : ∃ bA bB, Setup cs χ hM a a' G bA bB := by
  obtain ⟨bA, bB, hA, hB, hd, hP⟩ := dat cs χ hM ha ha' hG
  have hsA : ∀ S w, w ∈ spA χ a S ↔ Sup bA (tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spA
    rw [show (eA : B × ℤ → HH B) = bA from funext fun p => (hA p).symm]; rfl
  have hsB : ∀ S w, w ∈ spB χ a a' G S ↔ Sup bB (tm (fun j => (levIdx χ (a' j) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spB
    rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]; rfl
  refine ⟨bA, bB, hA, hB, hd, hP, fun i m => by rw [hA, r0_eA cs χ hM], fun j m => by rw [hB, r0_eB cs χ hM hP], fun s w => ?_, hsA, hsB⟩
  unfold FANCHAR.cut; rw [Submodule.mem_inf, hsA, hsB]; rfl

variable {bA bB : Basis (B × ℤ) ℝ (HH B)} (S : Setup cs χ hM a a' G bA bB)

local notation "IN" => InV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order

include S ha' hω in
theorem up_st {s : ℤ} {w : HH B} (hw : IN s w) : rhoV χ a (tr bB τb (fun t => s + 1 ≤ t) w) = upV χ ω a' s (rhoV χ a w) := by
  rw [up_eq cs χ hM hω ha', r0_back, r0_back, c0c0]
  congr 1
  exact rho_up S.hP (r0 cs χ a) S.rB s fun p hp => ⟨(B_range S.hd hw p hp).1, by have := (B_range S.hd hw p hp).2; rw [SGINST.gal_h]; linarith⟩

include S ha hω in
theorem dn_st {s : ℤ} {w : HH B} (hw : IN s w) : rhoV χ a (tr bA τa (fun t => t < s - 1) w) = dnV χ ω a s (rhoV χ a w) := by
  rw [dn_eq cs χ hM hω ha, r0_back, r0_back, c0c0]
  congr 1
  exact rho_dn S.hP (r0 cs χ a) S.rA (s - 1) fun p hp => ⟨by have := B_ge S.hd hw.2 p hp; rw [SGINST.gal_h]; linarith, by have := hw.1 p hp; rw [SGINST.gal_h]; beta_reduce at this; linarith⟩

include S in
theorem fix_st {s : ℤ} {w : HH B} (hw : IN s w) : (gal cs χ hM).pc (CC cs χ hM a) s (r0 cs χ a w) = r0 cs χ a w := by
  have h := rho_dn S.hP (r0 cs χ a) S.rA s (w := w) fun p hp => ⟨by have := B_ge S.hd hw.2 p hp; rw [SGINST.gal_h]; linarith, by have := hw.1 p hp; rw [SGINST.gal_h]; beta_reduce at this; linarith⟩
  rw [← h]; exact congrArg _ (tr_eq_self hw.1)

include S in
theorem seed_st {s : ℤ} {b : B →₀ ℝ} (hb : b ∈ CC cs χ hM a' s) : ρ (χ.prod false) ((gal cs χ hM).pc (CC cs χ hM a) s b) ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G s) := by
  obtain ⟨j, m, ht, rfl⟩ := S.hP.memB.1 hb
  have sB : Sup bB τb (fun t => s ≤ t) (bB (j, m)) := fun p hp => by
    rw [Basis.repr_self, Finsupp.single_apply] at hp
    have : (j, m) = p := by by_contra h; exact hp (ite_eq_right h)
    rw [← this]; exact ht.le
  have e := tr_true bA τa (S := fun t => t < s) (bB (j, m))
  have h1 : IN s (tr bA τa (fun t => t < s) (bB (j, m))) := by
    refine ⟨sup_tr _ _ _ _, ?_⟩
    rw [show tr bA τa (fun t => t < s) (bB (j, m)) = bB (j, m) - tr bA τa (fun t => ¬ t < s) (bB (j, m)) from eq_sub_of_add_eq e.symm]
    exact sB.sub (A_ge S.hd ((sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht))
  refine ⟨_, (S.cut s _).2 h1, ?_⟩
  rw [r0_back]; congr 1
  have h := rho_dn S.hP (r0 cs χ a) S.rA s (w := bB (j, m)) fun p hp => by
    have := S.hd.BA (j, m) p hp
    have e2 : τb (j, m) = s := ht.symm
    rw [e2] at this
    exact ⟨by rw [SGINST.gal_h]; linarith [this.2], this.1⟩
  rw [← S.rB]; exact h

/-- Repeated `Up`, in the moved frame. -/
noncomputable def Pn (a' : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : ℕ → (B →₀ ℝ)
  | 0 => v
  | n + 1 => (gal cs χ hM).pd (CC cs χ hM a') (s + n) (Pn a' s v n)

theorem Pn_head (s : ℤ) (v : B →₀ ℝ) (n : ℕ) : Pn cs χ hM a' s v (n + 1) = Pn cs χ hM a' (s + 1) ((gal cs χ hM).pd (CC cs χ hM a') s v) n := by
  induction n with
  | zero => unfold Pn; simp [Pn]
  | succ n ih =>
    rw [Pn, ih]
    conv_rhs => rw [Pn]
    congr 2; push_cast; ring

include ha' in
theorem Pn_van (s : ℤ) (v : B →₀ ℝ) (n : ℕ) (hn : n ≤ χ.order + 2) : ∀ t : ℤ, ∀ b ∈ CC cs χ hM a' t, s + χ.order + 2 ≤ t → t < s + n + (χ.order + 2) →
    (gal cs χ hM).B ((gal cs χ hM).X b) (Pn cs χ hM a' s v n) = 0 := by
  have hD := clu cs χ hM ha'
  induction n with
  | zero => intro t b _ h1 h2; push_cast at h2; omega
  | succ n ih =>
    intro t b hb h1 h2
    push_cast at h2
    rw [Pn]
    rcases (show t < s + n + (χ.order + 2) ∨ t = s + n + (χ.order + 2) by omega) with h | h
    · rw [SGAL.Gal.pd_apply, map_add, ih (by omega) t b hb h1 h, zero_add, map_sum]
      refine Finset.sum_eq_zero fun b' hb' => ?_
      rw [map_smul, hD.van _ _ _ _ hb' hb (by omega) (by rw [SGINST.gal_h]; omega), smul_zero]
    · subst h
      obtain ⟨b', hb', rfl⟩ := hD.deck' (s + n) b hb
      classical
      rw [SGAL.Gal.X_deck, SGAL.Gal.cX_pd hD.sub (hD.sub _ hb'), ite_eq_left hb', neg_zero]

include ha' in
theorem Pn_nil (s : ℤ) (v : B →₀ ℝ) : Pn cs χ hM a' s v (χ.order + 2) = 0 := by
  refine (clu cs χ hM ha').span (s + χ.order + 2) _ fun t h1 h2 b hb => ?_
  exact Pn_van cs χ hM ha' s v _ le_rfl t b hb h1 (by rw [SGINST.gal_h] at h2; push_cast; omega)

include ha ha' hω in
theorem climb {I : ℤ → Submodule ℝ (B →₀ ℝ)} {J : ℤ → (B →₀ ℝ) → Prop} (h1 : ∀ s v, v ∈ I (s + 1) → dnV χ ω a (s + 1) v ∈ I s)
    (h2 : ∀ s, ∀ b ∈ CC cs χ hM a' s, ρ (χ.prod false) ((gal cs χ hM).pc (CC cs χ hM a) s b) ∈ I s) (h3 : ∀ s v, J s v → J (s + 1) (upV χ ω a' s v))
    (h4 : ∀ s v, J s v → (gal cs χ hM).pc (CC cs χ hM a) s (ρ (χ.prod false) v) = ρ (χ.prod false) v) :
    ∀ (n : ℕ) (s : ℤ) (v : B →₀ ℝ), J s v → Pn cs χ hM a' s (ρ (χ.prod false) v) n = 0 → v ∈ I s := by
  intro n
  induction n with
  | zero =>
    intro s v _ h
    have : v = 0 := by rw [← c0c0 cs χ v]; unfold Pn at h; rw [h, map_zero]
    rw [this]; exact zero_mem _
  | succ n ih =>
    intro s v hv h
    have e1 : ρ (χ.prod false) (upV χ ω a' s v) = (gal cs χ hM).pd (CC cs χ hM a') s (ρ (χ.prod false) v) := by rw [up_eq cs χ hM hω ha', c0c0]
    have h5 := ih (s + 1) _ (h3 s v hv) (by rw [e1, ← Pn_head]; exact h)
    have h6 := h1 s _ h5
    rw [dn_eq cs χ hM hω ha, e1, add_sub_cancel_right, SGAL.Gal.pd_apply, map_add, h4 s v hv, map_add, c0c0, map_sum, map_sum] at h6
    have h7 : ∑ b ∈ CC cs χ hM a' s, ρ (χ.prod false) ((gal cs χ hM).pc (CC cs χ hM a) s ((gal cs χ hM).B ((gal cs χ hM).c ((gal cs χ hM).X b)) (ρ (χ.prod false) v) • b)) ∈ I s :=
      Submodule.sum_mem _ fun b hb => by rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ (h2 s b hb)
    exact (Submodule.add_mem_iff_left _ h7).1 h6

include S in
/-- `ϱ` is injective on the combinations of the lifts of `D` in one window. -/
theorem inj_win {s : ℤ} {u : HH B} (hu : Sup bB τb (fun t => s ≤ t ∧ t ≤ s + χ.order + 1) u) (h0 : r0 cs χ a u = 0) : u = 0 := by
  have hD := SGAL.Gal.clu_CL (deck cs χ hM) S.hP.hB
  by_contra hne
  have hs : (bB.repr u).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h; exact hne (bB.repr.injective (by rw [h, map_zero]))
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun q => τb q) hs
  have hp0 := Finsupp.mem_support_iff.1 hp
  have hm := mB S.hP p
  have key := Sup.ext_lin (b := bB) (τ := τb) (w := u) (S := fun t => s ≤ t ∧ t ≤ τb p) (fun q hq => ⟨(hu q hq).1, hmax q (Finsupp.mem_support_iff.2 hq)⟩)
    (f := (Finsupp.lapply p ∘ₗ bB.repr.toLinearMap : HH B →ₗ[ℝ] ℝ)) (g := (gal cs χ hM).B ((gal cs χ hM).X ((deck cs χ hM).f p.2 (a' p.1))) ∘ₗ r0 cs χ a) fun q hq => ?_
  · have : bB.repr u p = (gal cs χ hM).B ((gal cs χ hM).X ((deck cs χ hM).f p.2 (a' p.1))) (r0 cs χ a u) := key
    rw [h0, map_zero] at this; exact hp0 this
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, S.rB q.1 q.2]
    change bB.repr (bB q) p = _
    rw [Basis.repr_self, Finsupp.single_apply]
    have hq' := mB S.hP q
    by_cases hqp : q = p
    · subst hqp; rw [ite_eq_left rfl, (gal cs χ hM).wt_self (hD.sub _ hm)]
    · rw [ite_eq_right hqp]
      rcases lt_or_eq_of_le hq.2 with h | h
      · rw [hD.van _ _ _ _ hq' hm h (by have := (hu p hp0).2; rw [SGINST.gal_h]; linarith [hq.1])]
      · rw [(gal cs χ hM).wt_orth (hD.sub _ hm) (h ▸ hD.sub _ hq')]
        intro h'
        apply hqp
        have hk : q.2 = p.2 := by
          have q1 := (Int.ediv_emod_unique (SGAL.Lpos (gal cs χ hM)) (a := τb q) (r := (levIdx χ (a' q.1) : ℤ)) (q := q.2)).mpr ⟨by simp only [tm]; rw [SGINST.gal_h]; ring, S.hP.b0 _, S.hP.b1 _⟩
          have q2 := (Int.ediv_emod_unique (SGAL.Lpos (gal cs χ hM)) (a := τb p) (r := (levIdx χ (a' p.1) : ℤ)) (q := p.2)).mpr ⟨by simp only [tm]; rw [SGINST.gal_h]; ring, S.hP.b0 _, S.hP.b1 _⟩
          rw [← q1.1, ← q2.1, h]
        rw [hk] at h'
        exact Prod.ext (S.hP.binj ((deck cs χ hM).inj _ h')).symm hk

include S in
theorem inj_cut {s : ℤ} {w : HH B} (hw : IN s w) (h0 : rhoV χ a w = 0) : w = 0 :=
  inj_win cs χ hM S (s := s) ((B_range S.hd hw).mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (by unfold r0; rw [LinearMap.comp_apply, h0, map_zero])

include S hω ha ha' in
theorem im_dn (s : ℤ) (v : B →₀ ℝ) (hv : v ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G (s + 1))) :
    dnV χ ω a (s + 1) v ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G s) := by
  obtain ⟨w, hw, rfl⟩ := hv
  have hw' := (S.cut _ _).1 hw
  refine ⟨_, (S.cut _ _).2 (dn_in S.hd hw'), ?_⟩
  have := dn_st cs χ hM hω ha S hw'
  rwa [add_sub_cancel_right] at this

include S hω ha ha' in
theorem im_up (s : ℤ) (v : B →₀ ℝ) (hv : v ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G s)) :
    upV χ ω a' s v ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G (s + 1)) := by
  obtain ⟨w, hw, rfl⟩ := hv
  have hw' := (S.cut _ _).1 hw
  exact ⟨_, (S.cut _ _).2 (up_in S.hd hw'), up_st cs χ hM hω ha' S hw'⟩

include hM hω ha ha' in
theorem K_fix (s : ℤ) (v : B →₀ ℝ) (hv : Ks χ ω a a' s v) : (gal cs χ hM).pc (CC cs χ hM a) s (ρ (χ.prod false) v) = ρ (χ.prod false) v := by
  rw [SGAL.Gal.pc_apply, Finset.sum_eq_zero, sub_zero]
  intro b hb
  obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp ((clu cs χ hM ha).sub _ hb)
  have hl : Lif χ a (s, i) := (mem_lif cs χ hM ha (s, i)).2 ⟨hi, hb⟩
  have e := ipv cs χ hM hω (y := (s, i)) hi v
  rw [show (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ s i)) (ρ (χ.prod false) v) = ip M v (ll χ ω (s, i)) from e.symm]
  obtain ⟨c, h1, h2, rfl⟩ := hv
  rw [ip_sum, Finset.sum_eq_zero, zero_smul]
  intro x _
  rw [ip_smul]
  by_cases hc : c x = 0
  · rw [hc, zero_mul]
  · obtain ⟨g1, g2, g3, g4, -⟩ := h2 x hc
    rw [le_antisymm (g4 (s, i) hl le_rfl (by simp only; omega)) (n1 cs χ hM hω g1 hi (by simp only; omega) (by simp only; omega)), mul_zero]

include S hω ha ha' in
theorem K_im (s : ℤ) (v : B →₀ ℝ) (hv : Ks χ ω a a' s v) : v ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G s) :=
  climb cs χ hM hω ha ha' (I := fun s => Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G s)) (J := fun s v => Ks χ ω a a' s v) (im_dn cs χ hM hω ha ha' S)
    (fun s b hb => seed_st cs χ hM S hb) (fun s v h => (cones B W M cs hM χ ω hω a a' ha ha' s v h).1) (K_fix cs χ hM hω ha ha') _ s v hv (Pn_nil cs χ hM ha' s _)

theorem K_le (s : ℤ) (v : B →₀ ℝ) (hv : Ks χ ω a a' s v) : v ∈ Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' s x}) := by
  obtain ⟨c, h1, h2, rfl⟩ := hv
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hc : c x = 0
  · rw [hc, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, h2 x hc, rfl⟩)

include hM hω ha ha' in
theorem sp_dn (s : ℤ) (v : B →₀ ℝ) (hv : v ∈ Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' (s + 1) x})) :
    dnV χ ω a (s + 1) v ∈ Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' s x}) := by
  have e : ∀ v, dnV χ ω a (s + 1) v = ((ρ (χ.prod false)).comp (((gal cs χ hM).pc (CC cs χ hM a) (s + 1 - 1)).comp (ρ (χ.prod false)))) v := fun v => dn_eq cs χ hM hω ha (s + 1) v
  rw [e]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, hx, rfl⟩ := hv
    rw [← e]
    have := (cones B W M cs hM χ ω hω a a' ha ha' (s + 1) _ (K_root cs χ hx)).2
    rw [add_sub_cancel_right] at this
    exact K_le cs χ s _ this
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul q v _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

include hM hω ha ha' in
theorem sp_seed (s : ℤ) (b : B →₀ ℝ) (hb : b ∈ CC cs χ hM a' s) :
    ρ (χ.prod false) ((gal cs χ hM).pc (CC cs χ hM a) s b) ∈ Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' s x}) := by
  have hC := clu cs χ hM ha
  have hD := clu cs χ hM ha'
  have h2 := SGINST.two_le_order cs χ hM
  obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp (hD.sub _ hb)
  by_cases hc : rt cs χ s i ∈ CC cs χ hM a s
  · rw [SGAL.Gal.pc_apply, Finset.sum_eq_single (rt cs χ s i)]
    · rw [(gal cs χ hM).wt_self (hC.sub _ hc), one_smul, sub_self, map_zero]; exact zero_mem _
    · intro v hv hne; rw [(gal cs χ hM).wt_orth (hC.sub _ hv) (hC.sub _ hc) hne, zero_smul]
    · intro h; exact absurd hc h
  · rw [SGAL.Gal.pc_apply, Finset.sum_eq_zero, sub_zero]
    · refine Submodule.subset_span ⟨(s, i), (adm_iff cs χ hM hω ha ha' s (s, i)).2 ⟨⟨hi, le_rfl, by simp only; omega⟩, SGAL.Gal.adm_seed hC hD hb hc⟩, dd_rt cs χ (s, i)⟩
    · intro v hv; rw [(gal cs χ hM).wt_orth (hC.sub _ hv) (hD.sub _ hb) (fun h => hc (h ▸ hv)), zero_smul]

include S hω ha ha' in
theorem im_le (s : ℤ) (v : B →₀ ℝ) (hv : v ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G s)) : v ∈ Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' s x}) :=
  climb cs χ hM hω ha ha' (I := fun s => Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' s x})) (J := fun s v => v ∈ Submodule.map (rhoV χ a) (FANCHAR.cut χ a a' G s))
    (sp_dn cs χ hM hω ha ha') (sp_seed cs χ hM hω ha ha') (im_up cs χ hM hω ha ha' S)
    (fun s v h => by obtain ⟨w, hw, rfl⟩ := h; exact fix_st cs χ hM S ((S.cut _ _).1 hw)) _ s v hv (Pn_nil cs χ hM ha' s _)

end Main

theorem rho : RHO := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' G hG
  obtain ⟨bA, bB, S⟩ := setup cs χ hM ha ha' hG
  refine ⟨fun j m => ?_, fun s w hw h0 => inj_cut cs χ hM S ((S.cut _ _).1 hw) h0⟩
  rw [r0_back, r0_eB cs χ hM S.hP]; rfl

theorem ops : OPS := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' ha ha' G hG
  obtain ⟨bA, bB, S⟩ := setup cs χ hM ha ha' hG
  refine ⟨fun U hU w s => ?_, fun D hD w s => ?_⟩
  · have hw := (S.cut _ _).1 (w.2.1 s)
    rw [← up_st cs χ hM hω ha' S hw]
    congr 1
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hU w (s + 1))
    rw [add_sub_cancel_right] at e
    have h1 := (S.cut _ _).1 ((U w).2.1 (s + 1))
    have h2 := up_in S.hd hw
    have t := tr_true bB (tm (fun j => (levIdx χ (a' j) : ℤ)) ((χ.order : ℤ) + 2)) (S := fun t => s + 1 ≤ t) (w.1 s)
    refine (sub_eq_zero.1 (compl_zero S.hd (s := s + 1) ⟨h2.1.sub h1.1, h2.2.sub h1.2⟩ (y := y - tr bB (tm (fun j => (levIdx χ (a' j) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => ¬ s + 1 ≤ t) (w.1 s)) (z := z)
      (((S.spb _ _).1 hy).sub ((sup_tr _ _ _ _).mono fun t ht => not_le.1 ht)) ((S.spa _ _).1 hz) ?_)).symm
    rw [show y = w.1 s - (U w).1 (s + 1) - z from eq_sub_of_add_eq e, show tr bB (tm (fun j => (levIdx χ (a' j) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => s + 1 ≤ t) (w.1 s) = _ from eq_sub_of_add_eq t.symm]
    abel
  · have hw := (S.cut _ _).1 (w.2.1 s)
    rw [← dn_st cs χ hM hω ha S hw]
    congr 1
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hD w (s - 1))
    rw [sub_add_cancel] at e
    have h1 := (S.cut _ _).1 ((D w).2.1 (s - 1))
    have h2 := dn_in S.hd (s := s - 1) (w := w.1 s) (by rw [sub_add_cancel]; exact hw)
    have t := tr_true bA (tm (fun i => (levIdx χ (a i) : ℤ)) ((χ.order : ℤ) + 2)) (S := fun t => t < s - 1) (w.1 s)
    refine (sub_eq_zero.1 (compl_zero S.hd (s := s - 1) ⟨h2.1.sub h1.1, h2.2.sub h1.2⟩ (y := y) (z := z - tr bA (tm (fun i => (levIdx χ (a i) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => ¬ t < s - 1) (w.1 s))
      ((S.spb _ _).1 hy) (((S.spa _ _).1 hz).sub ((sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht)) ?_)).symm
    rw [show y = w.1 s - (D w).1 (s - 1) - z from eq_sub_of_add_eq e, show tr bA (tm (fun i => (levIdx χ (a i) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => t < s - 1) (w.1 s) = _ from eq_sub_of_add_eq t.symm]
    abel

theorem xinv : XINV := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' ha ha' G hG s x hx
  obtain ⟨bA, bB, S⟩ := setup cs χ hM ha ha' hG
  obtain ⟨w, hw, h⟩ := K_im cs χ hM hω ha ha' S s _ (K_root cs χ hx)
  refine ⟨w, hw, h, fun g N hN hg => ?_⟩
  have hw' := (S.cut _ _).1 hw
  refine sub_eq_zero.1 (inj_win cs χ hM S (s := s) (((B_range S.hd hw').mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩).sub ?_) ?_)
  · intro p hp
    rw [map_sum, Finsupp.finsetSum_apply] at hp
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [map_smul, Finsupp.smul_apply, ← S.hB, Basis.repr_self, Finsupp.single_apply] at hj
    by_cases e : (j, N j) = p
    · have hg0 : g j ≠ 0 := fun h => hj (by rw [h, zero_smul])
      rw [← e]
      exact ⟨(hN j hg0).1, (hN j hg0).2.trans (by linarith)⟩
    · rw [ite_eq_right e, smul_zero] at hj; exact absurd rfl hj
  · rw [map_sub, sub_eq_zero]
    unfold r0; rw [LinearMap.comp_apply, LinearMap.comp_apply, h, hg]
    congr 1
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, (rho B W M cs hM χ a a' ha ha' G hG).1]

theorem spanned : SPAN := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' ha ha' G hG s
  obtain ⟨bA, bB, S⟩ := setup cs χ hM ha ha' hG
  refine le_antisymm (fun v hv => im_le cs χ hM hω ha ha' S s v hv) (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact K_im cs χ hM hω ha ha' S s _ (K_root cs χ hx)

theorem unitProof_FANCUTS : UNIT_FANCUTS := ⟨rho, ops, xinv, spanned⟩

end FANCUTS
