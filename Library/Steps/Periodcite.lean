/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Stabholprint
public import Library.Steps.Linkone
public import Library.Steps.Fansphere
public import Library.Steps.Viii11j
public import Library.Steps.Fiveflips1
public import Library.Steps.Mlweak

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 8.7 with the printed proof, from Proposition A.13 in the words of its own paper

Source: the paper on the geometry of the doubled cluster fan, Theorem 8.7 and Appendix B; W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups* (unpublished), Proposition A.13. The definitions of the first section are those of the repository of that paper, with the same names and the
same text (there: `IsCf`, `cf`, `gV`, `LK`, `vtop`, `IsCrd`, `psiV`, `phiV`, `Stc`, `QU`, `FCh`, `IsRf`, `OnMir`, `FlatCh`, `IsSolm`). There a vertex is a class `[x; y]` of a place and a vector, for each level `m`; in the present text it is a pair of an almost positive root and a vector.
This file proves that for `m = 1` the two descriptions give the same stars, the same functions `Q^P` and the same flat charts. So the cited proposition, word for word, gives the hypothesis `STABPRINT.PropA13` (`prop_of_period`) and Theorem 8.7 (`stab_hol_cited`). The hand proof and
the comparison with the text are in the comments of these two theorems and of `FullPeriod`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Topology Filter

namespace PERIODCITE
open F1 F16 F74 FUSSPL VIII11M
open FANCHAR (lft)
open HXT41 (levIdx)

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the usual topology of the real space with the basis `B` -/
@[instance_reducible]
noncomputable def vtop (B : Type) : TopologicalSpace (B →₀ ℝ) := TopologicalSpace.induced (fun v => (v : B → ℝ)) inferInstance

/-- `r` is the coefficient of `d_a` in the expansion of `d_b` by the lifts of the vertices of the facet `A` with `t_b + δ ≤ t ≤ t_b + δ + L - 1` -/
def IsCf (χ : Bicolouring cs) (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) (r : ℝ) : Prop :=
  ∃ C y f, Fct χ st m C y f A ∧ ∃ x ∈ C, ∃ z y', IsPl χ z ∧ a = cl χ st m x (y x) ∧ b = cl χ st m z y' ∧ z.1 + δ ≤ x.1 ∧ x.1 ≤ z.1 + δ + Lp χ m - 1 ∧
    ∃ G : ℤ × B → ℝ, dv χ z = ∑ e ∈ Wn χ m C (z.1 + δ), G e • dv χ e ∧ r = G x

open Classical in
/-- the coefficient of `IsCf` -/
noncomputable def cf (χ : Bicolouring cs) (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) : ℝ :=
  if h : ∃ r, IsCf χ st m δ A a b r then h.choose else 0

/-- the entry `G^(A,A')_ab`, `a` a vertex of the facet `A`, `b` a vertex of `A'`: the coefficient of `d_a` in the expansion `d_b = ∑ G_eb d_e`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1` -/
noncomputable def gV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) : ℝ := cf χ st m (1 - Lp χ m) A a b

/-- `(A, A')` is a linked pair of facets -/
def LK (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop :=
  (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m ∧ (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m ∧ Linked χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ))))

/-- `z = ∑ p_a r_1(a) + ∑ q_b r_2(b)` with `p, q ≥ 0`, `p` zero off `A` and `q` zero off `A'`, for a linked pair `(A, A')` of facets -/
def IsCrd (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) (p q : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) : Prop :=
  ∃ A A', LK χ st m A A' ∧ (∀ v, 0 ≤ p v) ∧ (∀ v, 0 ≤ q v) ∧ (∀ v, v ∉ A → p v = 0) ∧ (∀ v, v ∉ A' → q v = 0) ∧
    z = ∑ a ∈ A, p a • rv χ m false a + ∑ b ∈ A', q b • rv χ m true b

open Classical in
/-- `ψ(z)`, the first coordinate vector of `z` -/
noncomputable def psiV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
  if h : ∃ p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ), IsCrd χ st m z p.1 p.2 then h.choose.1 else 0

open Classical in
/-- `φ(z)`, the second coordinate vector of `z` -/
noncomputable def phiV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
  if h : ∃ p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ), IsCrd χ st m z p.1 p.2 then h.choose.2 else 0

/-- `St(A)`: the union of the cones `cone(A, A')` over the facets `A'` linked with `A` -/
def Stc (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ A', LK χ st m A A' ∧ z ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A'}

/-- `Q^A(z)_a = ψ_a(z) + i ∑_b G_ab φ_b(z)`; the sum is over all vertices `b`, and `φ(z)` has a finite support -/
noncomputable def QU (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : Set ((ℤ × B) × (B →₀ ℝ))) : ℂ :=
  psiV χ st m z a + Complex.I * (∑ᶠ b, gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b * phiV χ st m z b : ℝ)

attribute [local instance] vtop

/-- `c` is a flat chart at `z₀`: on each star `St(A)` the coordinates of `c` and the `Q^A_a` are linear in each other, with real matrices -/
structure FCh (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) : Prop where
  src : z₀ ∈ c.source
  dn : ∃ T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → B → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, ∀ z ∈ c.source, ∀ A, z ∈ Stc χ st m A → ∀ i, c z i = ∑ a ∈ A, (T A i a : ℂ) * QU χ st m A z a
  up : ∃ S : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → B → ℝ, ∀ z ∈ c.source, ∀ A, z ∈ Stc χ st m A → ∀ a ∈ A, QU χ st m A z a = ∑ i, (S A a i : ℂ) * c z i

/-- `w` is a conjugate of a simple reflection -/
def IsRf (cs : CoxeterSystem M W) (w : W) : Prop := ∃ (u : W) (i : B), w = u * cs.simple i * u⁻¹

/-- `z` is on a mirror: a reflection of `W` fixes `z` -/
def OnMir (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  ∃ w : W, IsRf cs w ∧ F16.CoxeterSystem.geometricRepresentation cs w z.1 = z.1 ∧ F16.CoxeterSystem.geometricRepresentation cs w z.2 = z.2

/-- the flat charts of the regular part -/
def FlatCh (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) : Prop :=
  (∀ z ∈ c.source, ¬ OnMir cs z) ∧ ∃ z₀, FCh χ st m z₀ c

end Defs

section Dict
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

include hM hst in
theorem star : FANJOIN.IsStar cs st := fun i => by rw [MLWEAK.lon_Fw hM χ]; exact hst i

theorem shk_shf (k : ℤ) (x : ℤ × B) : shk χ st 1 k x = FANJOIN.shf χ st k x := by
  unfold shk FANJOIN.shf
  refine Prod.ext (by push_cast; ring) ?_
  simp only [Nat.cast_one, one_mul, Int.even_iff]

omit [Fintype B] [DecidableEq B] in
theorem sgv_pow (k : ℤ) (y : B →₀ ℝ) : sgv k y = (-1 : ℝ) ^ k • y := by
  unfold sgv; split_ifs with h
  · rw [h.neg_one_zpow, one_smul]
  · rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_one_smul]

include hM hst in
theorem cl_shf {x : ℤ × B} (hx : IsPl χ x) (k : ℤ) (y : B →₀ ℝ) : FANJOIN.cl χ st (FANJOIN.shf χ st k x) ((-1 : ℝ) ^ k • y) = FANJOIN.cl χ st x y := by
  unfold FANJOIN.cl
  rw [FANJOIN.lab_shf cs χ hM (star hM χ hst) hx k]
  have h : FANJOIN.num χ (FANJOIN.shf χ st k x) = FANJOIN.num χ x + k := by
    unfold FANJOIN.num FANJOIN.shf; simp only; exact Int.add_mul_ediv_right _ _ (by omega)
  rw [h, smul_smul, zpow_add₀ (by norm_num), mul_assoc, ← mul_zpow]; norm_num

open Classical in
/-- the vertex of `CPF(W)` that belongs to the class `[x; y]` -/
noncomputable def J (χ : Bicolouring cs) (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) : CPFVtx B := if h : v.Nonempty then FANJOIN.cl χ st h.some.1 h.some.2 else ⟨0, 0⟩

include hM hst in
theorem J_cl {x : ℤ × B} (hx : IsPl χ x) (y : B →₀ ℝ) : J χ st (cl χ st 1 x y) = FANJOIN.cl χ st x y := by
  have h : (cl χ st 1 x y).Nonempty := ⟨_, cl_self χ x y⟩
  unfold J; rw [dite_eq_left h]
  obtain ⟨k, hk⟩ := h.some_mem
  rw [hk]
  show FANJOIN.cl χ st (shk χ st 1 k x) (sgv (((1 : ℕ) : ℤ) * k) y) = _
  rw [shk_shf, Nat.cast_one, one_mul, sgv_pow, cl_shf hM χ hst hx]

theorem sq1 (n : ℤ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_zpow]; norm_num

include hM hst in
theorem J_inj {x x' : ℤ × B} (hx : IsPl χ x) (hx' : IsPl χ x') {y y' : B →₀ ℝ} (h : FANJOIN.cl χ st x y = FANJOIN.cl χ st x' y') : cl χ st 1 x y = cl χ st 1 x' y' := by
  have hs := star hM χ hst
  have h1 : FANJOIN.lab χ st x = FANJOIN.lab χ st x' := congrArg CPFVtx.root h
  have h2 : ((-1 : ℝ) ^ FANJOIN.num χ x) • y = ((-1 : ℝ) ^ FANJOIN.num χ x') • y' := congrArg CPFVtx.pt h
  have hi := (FANPLACE.roots B W M cs hM χ (VIII11J.om M) (VIII11J.om_fw (cs := cs)) st hs (FANJOIN.bt χ) (fun _ => rfl)).1.injOn
    ⟨FANJOIN.pl_shf cs χ hM hs hx (-FANJOIN.num χ x), FANJOIN.rep_range cs χ x⟩ ⟨FANJOIN.pl_shf cs χ hM hs hx' (-FANJOIN.num χ x'), FANJOIN.rep_range cs χ x'⟩ h1
  have e : x' = FANJOIN.shf χ st (FANJOIN.num χ x' - FANJOIN.num χ x) x := by
    have := congrArg (FANJOIN.shf χ st (FANJOIN.num χ x')) hi
    rw [FANJOIN.shf_add cs χ hs, FANJOIN.shf_add cs χ hs, add_neg_cancel, FANJOIN.shf_zero] at this
    rw [sub_eq_add_neg]; exact this.symm
  refine (VIII11M.cl_iff hM χ hst).2 ⟨FANJOIN.num χ x' - FANJOIN.num χ x, by rw [shk_shf]; exact e, ?_⟩
  rw [Nat.cast_one, one_mul, sgv_pow, zpow_sub₀ (by norm_num), div_eq_of_eq_mul (b := (-1 : ℝ) ^ FANJOIN.num χ x) (c := (-1 : ℝ) ^ FANJOIN.num χ x' * (-1 : ℝ) ^ FANJOIN.num χ x) (zpow_ne_zero _ (by norm_num))
    (by rw [mul_assoc, sq1, mul_one]), mul_smul, h2, smul_smul, sq1, one_smul]

include hM hst in
/-- the rays of a class are the rays of its vertex -/
theorem rv_J {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {x : ℤ × B} (hx : IsPl χ x) (b : Bool) (y : B →₀ ℝ) :
    rv χ 1 b (cl χ st 1 x y) = F74.xiRay χ k ⟨b, J χ st (cl χ st 1 x y)⟩ := by
  rw [J_cl hM χ hst hx, FANJOIN.ray_cl cs χ hM (VIII11J.om_fw (cs := cs)) (star hM χ hst) hk hx, rv_cl χ, rr_phv, FANJOIN.zy_eq]
  unfold ROTCM.phv
  have e : Real.pi * ((((1 : ℕ) : ℤ) * x.1 + FUSSRAY.bt b : ℤ) : ℝ) / (((1 * χ.order : ℕ) : ℝ) + 2) = ((x.1 + if b then 1 else 0 : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) := by
    unfold FUSSRAY.bt; cases b <;> simp <;> ring
  rw [e]

/-- the vertices of a facet, from a list of places -/
noncomputable def vx (χ : Bicolouring cs) (st : B → B) (p : B → ℤ × B) (g : W) (i : B) : Set ((ℤ × B) × (B →₀ ℝ)) := cl χ st 1 (p i) (σ g (lv χ (p i)))

/-- `p` lists the lifts in `[0, h + 1]` of the labels of the cluster with the list `c` -/
def Pls (χ : Bicolouring cs) (c : B → B →₀ ℝ) (p : B → ℤ × B) : Prop := ∀ i, IsPl χ (p i) ∧ 0 ≤ (p i).1 ∧ (p i).1 ≤ χ.order + 1 ∧ FANJOIN.bt χ (p i) = c i

include hM hst in
theorem J_vx {c : B → B →₀ ℝ} {p : B → ℤ × B} (hp : Pls χ c p) (g : W) (i : B) : J χ st (vx χ st p (g * χ.prod false) i) = ⟨c i, σ g (F16.xv χ (c i))⟩ := by
  obtain ⟨h0, h1, h2, h3⟩ := hp i
  unfold vx
  rw [J_cl hM χ hst h0, FANJOIN.cl_window cs χ h1 h2, h3, ← VIII11J.ll_lv, FANPLACE.ll_xv cs χ (VIII11J.om_fw (cs := cs)) h0, ← FANJOIN.bt_rt, h3, ← FANPLACE.mulA, mul_assoc, HXT190.colour_prod_sq, mul_one]

include hM hst in
theorem pls_ex {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) : ∃ p, Pls χ c p := by
  have hR := (FANPLACE.roots B W M cs hM χ (VIII11J.om M) (VIII11J.om_fw (cs := cs)) st (star hM χ hst) (FANJOIN.bt χ) (fun _ => rfl)).1.surjOn
  have ha : ∀ i, c i ∈ aPos cs := fun i => ((F16.CpfApi.mem_gammaC_iff _ _).1 hc.2.1).1 (Finset.mem_image_of_mem c (Finset.mem_univ i))
  choose p hp using fun i => hR (ha i)
  exact ⟨p, fun i => ⟨(hp i).1.1, (hp i).1.2.1, (hp i).1.2.2, (hp i).2⟩⟩

include hM hst in
theorem pls_cmp {c : B → B →₀ ℝ} (hc : Function.Injective c) (hg : Finset.univ.image c ∈ gammaC χ) {p : B → ℤ × B} (hp : Pls χ c p) :
    Function.Injective p ∧ Cmp χ 1 0 (Finset.univ.image p) := by
  have hi : Function.Injective p := fun i j h => hc (by rw [← (hp i).2.2.2, ← (hp j).2.2.2, h])
  have hG := (F16.CpfApi.mem_gammaC_iff _ _).1 hg
  refine ⟨hi, (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨(hp i).1, (hp i).2.1, ?_⟩
    have := (hp i).2.2.1; unfold Lp; push_cast; linarith
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hij : c j ≠ c i := fun h => hne (by rw [hc h])
    have h1 := hG.2 _ (Finset.mem_image_of_mem c (Finset.mem_univ j)) _ (Finset.mem_image_of_mem c (Finset.mem_univ i)) hij
    have h2 := (FANJOIN.compat_lab cs χ hM (VIII11J.om_fw (cs := cs)) (star hM χ hst) (hp j).1 (hp i).1 hne.symm (by linarith) (by linarith [(hp j).2.2.1, (hp i).2.1])).2
    rw [FANJOIN.lab_window cs χ (hp j).2.1 (hp j).2.2.1, FANJOIN.lab_window cs χ (hp i).2.1 (hp i).2.2.1, (hp j).2.2.2, (hp i).2.2.2, VIII11J.dd_dv, VIII11J.ll_lv] at h2
    exact h2.1 h1

include hM hst in
/-- a cluster of `CPF(W)` and an element of `W` give a facet of classes -/
theorem fcs_of {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) {p : B → ℤ × B} (hp : Pls χ c p) (g : W) :
    IsCl χ st 1 (orb χ st 1 (Finset.univ.image p)) ∧ Set.range (vx χ st p g) = fac χ st 1 (orb χ st 1 (Finset.univ.image p)) g 0 := by
  obtain ⟨hi, hZ⟩ := pls_cmp hM χ hst hc.1 hc.2.1 hp
  refine ⟨cl_of_card hM χ le_rfl hst (orb_PC hM χ le_rfl hst hZ) 0 (by rw [Wn_orb hM χ le_rfl hst hZ, Finset.card_image_of_injective _ hi, Finset.card_univ]), ?_⟩
  unfold fac
  rw [Wn_orb hM χ le_rfl hst hZ]
  ext v
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i), rfl⟩
  · rintro ⟨a, ha, rfl⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact ⟨i, rfl⟩

include hM hst in
/-- each facet of classes comes from a cluster and an element of `W` -/
theorem of_fcs {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : A ∈ Fcs χ st 1) : ∃ (c : B → B →₀ ℝ) (p : B → ℤ × B) (g : W), FANCHAR.Lists χ c ∧ Pls χ c p ∧ A = Set.range (vx χ st p (g * χ.prod false)) := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  have hcard := cl_card hM χ le_rfl hst hC 0
  let e : B ≃ Wn χ 1 C 0 := Fintype.equivOfCardEq (by simpa using hcard.symm)
  have hZ := (Cmp_def χ).1 (Wn_Cmp hM χ hC.1 0)
  let p : B → ℤ × B := fun i => (e i : ℤ × B)
  have hp : Pls χ (fun i => FANJOIN.bt χ (p i)) p := fun i => ⟨(hZ.1 _ (e i).2).1, (hZ.1 _ (e i).2).2.1, by have := (hZ.1 _ (e i).2).2.2; unfold Lp at this; push_cast at this; linarith, rfl⟩
  have hR := (FANPLACE.roots B W M cs hM χ (VIII11J.om M) (VIII11J.om_fw (cs := cs)) st (star hM χ hst) (FANJOIN.bt χ) (fun _ => rfl)).1
  have hinj : Function.Injective fun i => FANJOIN.bt χ (p i) := fun i j h => e.injective (Subtype.ext (hR.injOn ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1⟩ ⟨(hp j).1, (hp j).2.1, (hp j).2.2.1⟩ h))
  have hpi : Function.Injective p := fun i j h => e.injective (Subtype.ext h)
  have hG : Finset.univ.image (fun i => FANJOIN.bt χ (p i)) ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff _ _).2 ⟨fun b hb => ?_, fun a ha b hb hne => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb; exact hR.mapsTo ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      have key : ∀ i j, p i ≠ p j → (p j).1 ≤ (p i).1 → Compat χ (FANJOIN.bt χ (p i)) (FANJOIN.bt χ (p j)) := fun i j hne hle => by
        have h2 := (FANJOIN.compat_lab cs χ hM (VIII11J.om_fw (cs := cs)) (star hM χ hst) (hp i).1 (hp j).1 hne (by linarith) (by linarith [(hp i).2.2.1, (hp j).2.1])).2
        rw [FANJOIN.lab_window cs χ (hp i).2.1 (hp i).2.2.1, FANJOIN.lab_window cs χ (hp j).2.1 (hp j).2.2.1, VIII11J.dd_dv, VIII11J.ll_lv] at h2
        exact h2.2 (hZ.2 _ (e j).2 _ (e i).2 hne.symm hle)
      have hij : p i ≠ p j := fun h => hne (by rw [h])
      rcases le_total (p j).1 (p i).1 with h | h
      · exact key i j hij h
      · exact (((FANJOIN.compat_props cs χ hM).2 _ (hR.mapsTo ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1⟩) _ (hR.mapsTo ⟨(hp j).1, (hp j).2.1, (hp j).2.2.1⟩))).2 (key j i hij.symm h)
  have hL : FANCHAR.Lists χ fun i => FANJOIN.bt χ (p i) := by
    obtain ⟨b, hb, hb'⟩ := CLSTAB.list_of_face cs χ hG
    have hsub : Finset.univ.image (fun i => FANJOIN.bt χ (p i)) ⊆ Finset.univ.image b := fun y hy => by obtain ⟨j, rfl⟩ := hb' y hy; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
    have he := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hb.1])
    exact ⟨hinj, by rw [he]; exact hb.2⟩
  refine ⟨_, p, g * χ.prod false, hL, hp, ?_⟩
  rw [mul_assoc, HXT190.colour_prod_sq, mul_one]
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨e.symm ⟨a, ha⟩, by unfold vx; simp only [p, Equiv.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩; exact ⟨p i, (e i).2, rfl⟩

/-- `v` is a class `[x; y]` of a place `x` -/
def Cls (χ : Bicolouring cs) (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Prop := ∃ x y, IsPl χ x ∧ v = cl χ st 1 x y

include hM hst in
theorem J_uniq {v v' : Set ((ℤ × B) × (B →₀ ℝ))} (h : Cls χ st v) (h' : Cls χ st v') (e : J χ st v = J χ st v') : v = v' := by
  obtain ⟨x, y, hx, rfl⟩ := h
  obtain ⟨x', y', hx', rfl⟩ := h'
  rw [J_cl hM χ hst hx, J_cl hM χ hst hx'] at e
  exact J_inj hM χ hst hx hx' e

theorem vx_cls {c : B → B →₀ ℝ} {p : B → ℤ × B} (hp : Pls χ c p) (g : W) (i : B) : Cls χ st (vx χ st p g i) := ⟨p i, _, (hp i).1, rfl⟩

include hM hst in
theorem fcs_cls {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : A ∈ Fcs χ st 1) {v : Set ((ℤ × B) × (B →₀ ℝ))} (hv : v ∈ A) : Cls χ st v := by
  obtain ⟨c, p, g, -, hp, rfl⟩ := of_fcs hM χ hst hA
  obtain ⟨i, rfl⟩ := hv
  exact vx_cls χ hp _ i

include hM hst in
theorem fcs_facet {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st 1) : A.image (J χ st) ∈ facets (cpf cs χ) := by
  obtain ⟨c, p, g, hc, hp, h⟩ := of_fcs hM χ hst hA
  refine (FANPAIRS.facet_iff cs χ hM 0 _).2 ⟨c, g, hc, ?_⟩
  rw [FANPAIRS.vset_zero cs χ hM hc, Finset.coe_image, h]
  ext v
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, J_vx hM χ hst hp g i⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, J_vx hM χ hst hp g i⟩

include hM hst in
theorem linked_J {v v' : Set ((ℤ × B) × (B →₀ ℝ))} (h : LkV χ st 1 v v') : LINKONE.Linked χ (VIII11J.om M) st (J χ st v) (J χ st v') := by
  obtain ⟨x, x', g, hx, hx', h0, h1, rfl, rfl, -⟩ := h
  unfold Lp at h1; push_cast at h1
  exact ⟨x, x', hx, hx', by linarith, by linarith, g, by rw [J_cl hM χ hst hx, VIII11J.ll_lv], by rw [J_cl hM χ hst hx', VIII11J.ll_lv]⟩

include hM hst in
/-- two classes whose vertices are linked are linked -/
theorem linked_of_adj {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {x x' : ℤ × B} (hx : IsPl χ x) (hx' : IsPl χ x') {a b : W}
    (h : F74.mixedAdj cs χ (VIII11J.om M) k (J χ st (cl χ st 1 x (σ a (lv χ x)))) (J χ st (cl χ st 1 x' (σ b (lv χ x'))))) :
    LkV χ st 1 (cl χ st 1 x (σ a (lv χ x))) (cl χ st 1 x' (σ b (lv χ x'))) := by
  have hs := star hM χ hst
  obtain ⟨n, n0, n1⟩ := win_ex hM χ (st := st) (m := 1) x.1 x'
  have hp := sh_pl' hM χ hst (m := 1) hx' n
  have e1 : cl χ st 1 x' (σ b (lv χ x')) = cl χ st 1 (shk χ st 1 n x') (sgv (((1 : ℕ) : ℤ) * n) (σ b (lv χ x'))) := (cl_sh hM χ hst n x' _).symm
  have e2 : ∃ g : W, sgv (((1 : ℕ) : ℤ) * n) (σ b (lv χ x')) = σ g (FANPLACE.ll χ (VIII11J.om M) (shk χ st 1 n x')) := by
    refine ⟨b * ((χ.prod false * χ.prod true) ^ n)⁻¹, ?_⟩
    rw [VIII11J.ll_lv, lv_sh hM χ le_rfl hst, sgv_pow, sgv_pow, map_smul, rho_mul, rho_inv]
  unfold Lp at n1; push_cast at n1
  rw [e1] at h ⊢
  rw [J_cl hM χ hst hx, J_cl hM χ hst hp] at h
  obtain ⟨g, g1, g2⟩ := (LINKONE.adj_at cs χ hM (VIII11J.om_fw (cs := cs)) hs hk hx hp (by linarith) (by linarith) ⟨a, by rw [VIII11J.ll_lv]⟩ e2).1 h
  rw [VIII11J.ll_lv] at g1 g2
  refine ⟨x, shk χ st 1 n x', g, hx, hp, by linarith, by unfold Lp; push_cast; linarith, by rw [g1], by rw [g2], ?_⟩
  by_cases hd : (shk χ st 1 n x').1 - x.1 ≤ χ.order
  · exact Or.inl hd
  · right
    have := FANPLACE.n3 cs χ hM (VIII11J.om_fw (cs := cs)) hx hp (Or.inr (Or.inr (by omega)))
    rw [VIII11J.dd_dv, VIII11J.ll_lv] at this; exact this

/-- the sum of `p` over the classes of `A` over one vertex -/
noncomputable def dwn (χ : Bicolouring cs) (st : B → B) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (p : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) (u : CPFVtx B) : ℝ := ∑ v ∈ A, if J χ st v = u then p v else 0

include hM hst in
theorem dwn_val {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (hA : ∀ v ∈ A, Cls χ st v) {p : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ} (hp : ∀ v, v ∉ A → p v = 0) {v : Set ((ℤ × B) × (B →₀ ℝ))} (hv : Cls χ st v) :
    dwn χ st A p (J χ st v) = p v := by
  unfold dwn
  by_cases h : v ∈ A
  · rw [Finset.sum_eq_single_of_mem v h fun v' hv' hne => ite_eq_right fun e => hne (J_uniq hM χ hst (hA _ hv') hv e)]
    exact ite_eq_left rfl
  · rw [hp v h]
    exact Finset.sum_eq_zero fun v' hv' => ite_eq_right fun e => h ((J_uniq hM χ hst (hA _ hv') hv e) ▸ hv')

include hM hst in
theorem crd_xi {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {z : (B →₀ ℝ) × (B →₀ ℝ)} {p q : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ} {A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))}
    (hL : LK χ st 1 A A') (hp0 : ∀ v, 0 ≤ p v) (hq0 : ∀ v, 0 ≤ q v) (hp : ∀ v, v ∉ A → p v = 0) (hq : ∀ v, v ∉ A' → q v = 0)
    (hz : z = ∑ a ∈ A, p a • rv χ 1 false a + ∑ b ∈ A', q b • rv χ 1 true b) :
    ∃ F ∈ F74.Xi cs χ (VIII11J.om M) k, (∀ s : F74.XiVtx B, 0 ≤ (if s.half then dwn χ st A' q s.vtx else dwn χ st A p s.vtx)) ∧ (∀ s ∉ F, (if s.half then dwn χ st A' q s.vtx else dwn χ st A p s.vtx) = 0) ∧
      FANSPHERE.fanPt (F74.xiRay χ k) (fun s : F74.XiVtx B => if s.half then dwn χ st A' q s.vtx else dwn χ st A p s.vtx) = z := by
  classical
  obtain ⟨h1, h2, h3⟩ := hL
  have cA : ∀ v ∈ A, Cls χ st v := fun v hv => fcs_cls hM χ hst h1 hv
  have cA' : ∀ v ∈ A', Cls χ st v := fun v hv => fcs_cls hM χ hst h2 hv
  have hF : (A.image (J χ st)).image (F74.XiVtx.mk false) ∪ (A'.image (J χ st)).image (F74.XiVtx.mk true) ∈ F74.Xi cs χ (VIII11J.om M) k := by
    refine LINKONE.linkedF_xi cs χ hM (VIII11J.om_fw (cs := cs)) (star hM χ hst) hk ⟨fcs_facet hM χ hst h1, fcs_facet hM χ hst h2, fun v hv v' hv' => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hv'
    exact linked_J hM χ hst (h3 w hw w' hw')
  have hsup : ∀ s ∉ (A.image (J χ st)).image (F74.XiVtx.mk false) ∪ (A'.image (J χ st)).image (F74.XiVtx.mk true), (if s.half then dwn χ st A' q s.vtx else dwn χ st A p s.vtx) = 0 := by
    rintro ⟨b, u⟩ hs
    rw [Finset.mem_union, not_or] at hs
    cases b
    · exact Finset.sum_eq_zero fun v hv => ite_eq_right fun (e : J χ st v = u) => hs.1 (Finset.mem_image_of_mem _ (by rw [← e]; exact Finset.mem_image_of_mem _ hv))
    · exact Finset.sum_eq_zero fun v hv => ite_eq_right fun (e : J χ st v = u) => hs.2 (Finset.mem_image_of_mem _ (by rw [← e]; exact Finset.mem_image_of_mem _ hv))
  refine ⟨_, hF, fun s => ?_, hsup, ?_⟩
  · split_ifs
    · exact Finset.sum_nonneg fun v _ => by split_ifs; exacts [hq0 v, le_rfl]
    · exact Finset.sum_nonneg fun v _ => by split_ifs; exacts [hp0 v, le_rfl]
  · rw [FANSPHERE.fanPt_eq _ hsup, Finset.sum_union, hz]
    · congr 1
      · rw [Finset.sum_image fun a _ b _ h => (F74.XiVtx.mk.inj h).2, Finset.sum_image fun a ha b hb h => J_uniq hM χ hst (cA a ha) (cA b hb) h]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hc := cA v hv
        obtain ⟨x, y, hx, rfl⟩ := hc
        rw [rv_J hM χ hst hk hx]
        congr 1
        exact dwn_val hM χ hst cA hp ⟨x, y, hx, rfl⟩
      · rw [Finset.sum_image fun a _ b _ h => (F74.XiVtx.mk.inj h).2, Finset.sum_image fun a ha b hb h => J_uniq hM χ hst (cA' a ha) (cA' b hb) h]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hc := cA' v hv
        obtain ⟨x, y, hx, rfl⟩ := hc
        rw [rv_J hM χ hst hk hx]
        congr 1
        exact dwn_val hM χ hst cA' hq ⟨x, y, hx, rfl⟩
    · refine Finset.disjoint_left.2 fun s h1 h2 => ?_
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨u', -, h⟩ := Finset.mem_image.1 h2
      cases (F74.XiVtx.mk.inj h).1

include hM hst in
/-- the coordinates of a point in the fan are unique -/
theorem crd_uniq {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {z : (B →₀ ℝ) × (B →₀ ℝ)} {p q p' q' : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ} (h : IsCrd χ st 1 z p q) (h' : IsCrd χ st 1 z p' q') :
    p = p' ∧ q = q' := by
  obtain ⟨A, A', hL, hp0, hq0, hp, hq, hz⟩ := h
  obtain ⟨A1, A1', hL1, hp0', hq0', hp', hq', hz'⟩ := h'
  obtain ⟨F, hF, f1, f2, f3⟩ := crd_xi hM χ hst hk hL hp0 hq0 hp hq hz
  obtain ⟨F', hF', f1', f2', f3'⟩ := crd_xi hM χ hst hk hL1 hp0' hq0' hp' hq' hz'
  have he := FANSPHERE.coord_eq (CLSTAB.xiFan cs χ hM (VIII11J.om_fw (cs := cs)) hk) hF hF' f1 f1' f2 f2' (f3.trans f3'.symm)
  have cA : ∀ v ∈ A, Cls χ st v := fun v hv => fcs_cls hM χ hst hL.1 hv
  have cA' : ∀ v ∈ A', Cls χ st v := fun v hv => fcs_cls hM χ hst hL.2.1 hv
  have cB : ∀ v ∈ A1, Cls χ st v := fun v hv => fcs_cls hM χ hst hL1.1 hv
  have cB' : ∀ v ∈ A1', Cls χ st v := fun v hv => fcs_cls hM χ hst hL1.2.1 hv
  constructor
  · funext v
    by_cases hv : Cls χ st v
    · have := congrFun he ⟨false, J χ st v⟩
      simp only [Bool.false_eq_true, ite_false] at this
      rwa [dwn_val hM χ hst cA hp hv, dwn_val hM χ hst cB hp' hv] at this
    · rw [hp v fun h => hv (cA v h), hp' v fun h => hv (cB v h)]
  · funext v
    by_cases hv : Cls χ st v
    · have := congrFun he ⟨true, J χ st v⟩
      simp only [ite_true] at this
      rwa [dwn_val hM χ hst cA' hq hv, dwn_val hM χ hst cB' hq' hv] at this
    · rw [hq v fun h => hv (cA' v h), hq' v fun h => hv (cB' v h)]

include hM hst in
theorem psi_phi {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {z : (B →₀ ℝ) × (B →₀ ℝ)} {p q : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ} (h : IsCrd χ st 1 z p q) :
    psiV χ st 1 z = p ∧ phiV χ st 1 z = q := by
  have hx : ∃ p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ), IsCrd χ st 1 z p.1 p.2 := ⟨(p, q), h⟩
  unfold psiV phiV
  rw [dite_eq_left hx, dite_eq_left hx]
  exact crd_uniq hM χ hst hk hx.choose_spec h

include hM hst in
/-- the coefficient does not depend on the lifts -/
theorem cf_eq {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {δ : ℤ} (hA : Fct χ st 1 C y f A) {x z : ℤ × B} (hx : x ∈ C) (hz : IsPl χ z) (h0 : z.1 + δ ≤ x.1) (h1 : x.1 ≤ z.1 + δ + Lp χ 1 - 1) {G : ℤ × B → ℝ}
    (hG : dv χ z = ∑ e ∈ Wn χ 1 C (z.1 + δ), G e • dv χ e) (v : B →₀ ℝ) : cf χ st 1 δ A (cl χ st 1 x (y x)) (cl χ st 1 z v) = G x := by
  have hm : 1 ≤ 1 := le_rfl
  have hex : ∃ r, IsCf χ st 1 δ A (cl χ st 1 x (y x)) (cl χ st 1 z v) r := ⟨_, C, y, f, hA, x, hx, z, v, hz, rfl, rfl, h0, h1, G, hG, rfl⟩
  unfold cf
  rw [dite_eq_left hex]
  obtain ⟨C1, y1, f1, hA1, x1, hx1, z1, v1, hz1, e1, e2, g0, g1, G1, hG1, e3⟩ := hex.choose_spec
  rw [e3]
  obtain ⟨rfl, hy, -⟩ := fct_uniq hM χ hm hst hA hA1
  obtain ⟨k, k1, -⟩ := (VIII11M.cl_iff hM χ hst).1 e1
  obtain ⟨k', k1', -⟩ := (VIII11M.cl_iff hM χ hst).1 e2
  have t1 : x1.1 = x.1 + k * Lp χ 1 := by rw [k1]; rfl
  have t2 : z1.1 = z.1 + k' * Lp χ 1 := by rw [k1']; rfl
  have hC := hA.clu.1
  have ek : x1 = shk χ st 1 k' x := by
    refine SL_win hM χ (st := st) (m := 1) ?_ ?_ ?_
    · exact SL_trans hM χ hst (SL_symm hM χ hst ⟨k, k1⟩) ⟨k', rfl⟩
    · have : (shk χ st 1 k' x).1 = x.1 + k' * Lp χ 1 := rfl
      rw [this]; omega
    · have : (shk χ st 1 k' x).1 = x.1 + k' * Lp χ 1 := rfl
      rw [this]; omega
  have mv : ∀ e, dv χ (shk χ st 1 k' e) = VIII11M.sg ((1 : ℕ) * k') • σ ((χ.prod false * χ.prod true) ^ k') (dv χ e) := fun e => by rw [dv_sh hM χ hst, sgv_sg]
  have es : ∑ e ∈ Wn χ 1 C (z1.1 + δ), G1 e • dv χ e = ∑ e ∈ Wn χ 1 C (z.1 + δ), G1 (shk χ st 1 k' e) • dv χ (shk χ st 1 k' e) := by
    refine Finset.sum_nbij' (shk χ st 1 (-k')) (shk χ st 1 k') (fun e he => ?_) (fun e he => ?_) (fun e _ => ?_) (fun e _ => ?_) (fun e _ => ?_)
    · obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 he
      have : (shk χ st 1 (-k') e).1 = e.1 - k' * Lp χ 1 := by rw [sh_fst' χ]; ring
      exact (mem_Wn χ).2 ⟨hC.sh e p1 _, by rw [this]; omega, by rw [this]; omega⟩
    · obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 he
      have : (shk χ st 1 k' e).1 = e.1 + k' * Lp χ 1 := rfl
      exact (mem_Wn χ).2 ⟨hC.sh e p1 _, by rw [this]; omega, by rw [this]; omega⟩
    · rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
    · rw [sh_sh' hM χ hst, neg_add_cancel, sh_zero']
    · rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
  have h3 : dv χ z = ∑ e ∈ Wn χ 1 C (z.1 + δ), G1 (shk χ st 1 k' e) • dv χ e := by
    have h4 : VIII11M.sg ((1 : ℕ) * k') • σ ((χ.prod false * χ.prod true) ^ k') (dv χ z) = VIII11M.sg ((1 : ℕ) * k') • σ ((χ.prod false * χ.prod true) ^ k') (∑ e ∈ Wn χ 1 C (z.1 + δ), G1 (shk χ st 1 k' e) • dv χ e) := by
      rw [← mv z, ← k1', hG1, es, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [mv, map_smul, smul_comm]
    have h5 := congrArg (σ ((χ.prod false * χ.prod true) ^ k')⁻¹) (smul_right_injective (B →₀ ℝ) (VIII11M.sg_ne (((1 : ℕ) : ℤ) * k')) h4)
    rwa [VIII11M.rho_inv, VIII11M.rho_inv] at h5
  have h6 := FIVEFLIPS.uniq_exp hM χ (m := 1) hC (h3.symm.trans hG) x ((mem_Wn χ).2 ⟨hx, h0, h1⟩)
  rw [ek]; exact h6

include hM hst in
/-- the lift number `n` of a root is the root `d` of the shifted place -/
theorem dv_lft {x : ℤ × B} (n : ℤ) : σ (χ.prod false) (lft χ n (FANJOIN.bt χ x)) = dv χ (shk χ st 1 n x) := by
  have h : χ.prod false * (χ.prod true * χ.prod false) ^ n * χ.prod false = (χ.prod false * χ.prod true) ^ n := by
    have h1 : χ.prod false * (χ.prod true * χ.prod false) * (χ.prod false)⁻¹ = χ.prod false * χ.prod true := by group
    have h2 : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left (HXT190.colour_prod_sq cs χ false)
    rw [← h1, conj_zpow, h2]
  rw [dv_sh hM χ hst, sgv_pow, Nat.cast_one, one_mul]
  unfold lft FANJOIN.bt
  rw [map_smul, VIII11J.dd_dv, ← VIII11M.rho_mul, ← VIII11M.rho_mul, h]

include hM hst in
theorem lev_pl {x : ℤ × B} (hx : IsPl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : (levIdx χ (FANJOIN.bt χ x) : ℤ) = x.1 := by
  have h := (LINKONE.lift_spec cs χ hM (VIII11J.om_fw (cs := cs)) (star hM χ hst) hx).1
  rw [FANJOIN.lab_window cs χ h0 h1, FANJOIN.num_window cs χ h0 h1] at h
  unfold FANLINK.time at h; linarith

include hM hst in
/-- the numbers `G^(A,A')_ab` are the entries of the window matrix -/
theorem gV_win {c b : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) {p p' : B → ℤ × B} (hp : Pls χ c p) (hp' : Pls χ b p') {G : Matrix B B ℝ} (hG : FANCHAR.IsWindow χ c b G) (g g' : W) (i j : B) :
    gV χ st 1 (Set.range (vx χ st p g)) (vx χ st p g i) (vx χ st p' g' j) = G i j := by
  classical
  have hm : 1 ≤ 1 := le_rfl
  obtain ⟨hC, hr⟩ := fcs_of hM χ hst hc hp g
  obtain ⟨hinj, hZ⟩ := pls_cmp hM χ hst hc.1 hc.2.1 hp
  set C := orb χ st 1 (Finset.univ.image p) with hCdef
  obtain ⟨y, f, hF, hf⟩ := fct_ex hM χ hm hst hC g 0
  have hpC : ∀ i, p i ∈ Wn χ 1 C 0 := fun i => by rw [hCdef, Wn_orb hM χ hm hst hZ]; exact Finset.mem_image_of_mem p (Finset.mem_univ i)
  have hy : ∀ i, y (p i) = σ g (lv χ (p i)) := fun i => by rw [← hf]; exact hF.el 0 _ (hpC i)
  have hLp : Lp χ 1 = χ.order + 2 := by unfold Lp; push_cast; ring
  set t := (p' j).1 with ht
  -- the lifts of the window `[t - h - 1, t]`
  choose n hn1 hn2 using fun i => win_ex hM χ (st := st) (m := 1) (t + (1 - Lp χ 1)) (p i)
  have heW : ∀ i, shk χ st 1 (n i) (p i) ∈ Wn χ 1 C (t + (1 - Lp χ 1)) := fun i => (mem_Wn χ).2 ⟨hC.1.sh _ ((mem_Wn χ).1 (hpC i)).1 _, hn1 i, hn2 i⟩
  have hsl : ∀ i i', SL χ st 1 (p i) (p i') → i = i' := fun i i' h => hinj (win_ne hM χ ((mem_Wn χ).1 (hpC i)).2 ((mem_Wn χ).1 (hpC i')).2 h)
  have heinj : ∀ i i', shk χ st 1 (n i) (p i) = shk χ st 1 (n i') (p i') → i = i' := fun i i' h => hsl i i' (SL_trans hM χ hst ⟨n i, rfl⟩ (SL_symm hM χ hst ⟨n i', h⟩))
  have himg : Finset.univ.image (fun i => shk χ st 1 (n i) (p i)) = Wn χ 1 C (t + (1 - Lp χ 1)) := by
    refine Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he; exact heW i
    · rw [cl_card hM χ hm hst hC, Finset.card_image_of_injective _ heinj, Finset.card_univ]
  -- the lifts of the window `[t - h, t + 1]`
  let k : B → ℤ := fun i => FANCHAR.num χ (c i) (b j)
  have hlb : (levIdx χ (b j) : ℤ) = t := by rw [← (hp' j).2.2.2]; exact lev_pl hM χ hst (hp' j).1 (hp' j).2.1 (hp' j).2.2.1
  have hlc : ∀ i, (levIdx χ (c i) : ℤ) = (p i).1 := fun i => by rw [← (hp i).2.2.2]; exact lev_pl hM χ hst (hp i).1 (hp i).2.1 (hp i).2.2.1
  have hk : ∀ i, t - χ.order ≤ (shk χ st 1 (k i) (p i)).1 ∧ (shk χ st 1 (k i) (p i)).1 ≤ t + 1 := fun i => by
    have h1 := (hp i).2.1
    have h2 := (hp i).2.2.1
    have h3 := (hp' j).2.1
    have h4 := (hp' j).2.2.1
    rw [sh_fst', hLp]
    simp only [k]
    unfold FANCHAR.num
    rw [hlb, hlc]
    split_ifs <;> constructor <;> omega
  have hd : dv χ (p' j) = ∑ i, G i j • dv χ (shk χ st 1 (k i) (p i)) := by
    have h1 := congrArg (σ (χ.prod false)) (hG j)
    rw [← (hp' j).2.2.2, map_sum] at h1
    have h2 : σ (χ.prod false) (FANJOIN.bt χ (p' j)) = dv χ (p' j) := by
      have := dv_lft hM χ hst (x := p' j) 0
      rwa [sh_zero', FANFLIP.lft_zero] at this
    rw [h2] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← dv_lft hM χ hst, (hp i).2.2.2, (hp' j).2.2.2]
  -- the coefficient at the time `t + 1` is zero
  have htop : ∀ i, (shk χ st 1 (k i) (p i)).1 = t + 1 → G i j = 0 := fun i hi => by
    have hpl := fun i' => sh_pl' hM χ hst (m := 1) (hp i').1 (k i')
    have h0 := FANPLACE.n3 cs χ hM (VIII11J.om_fw (cs := cs)) (hp' j).1 (hpl i) (Or.inl (by rw [hi]; ring))
    rw [VIII11J.dd_dv, VIII11J.ll_lv, hd] at h0
    change VIII11M.ip M _ _ = 0 at h0
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at h0
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
      have h3 := e1 hM χ (rfl : (shk χ st 1 (k i) (p i)).1 = (shk χ st 1 (k i) (p i)).1); unfold bk at h3
      rwa [h3, ite_eq_left rfl, mul_one] at h0
    · intro i' _ hne
      have hne' : shk χ st 1 (k i') (p i') ≠ shk χ st 1 (k i) (p i) := fun h => hne (hsl _ _ (SL_trans hM χ hst ⟨k i', rfl⟩ (SL_symm hM χ hst ⟨k i, h⟩)))
      have hW : ∀ i, shk χ st 1 (k i) (p i) ∈ Wn χ 1 C (t - χ.order) := fun i => (mem_Wn χ).2 ⟨hC.1.sh _ ((mem_Wn χ).1 (hpC i)).1 _, (hk i).1, by rw [hLp]; linarith [(hk i).2]⟩
      have h3 := ((Cmp_def χ).1 (Wn_Cmp hM χ hC.1 (t - χ.order))).2 _ (hW i') _ (hW i) hne' (by rw [hi]; exact (hk i').2)
      unfold bk at h3
      rw [map_smul, LinearMap.smul_apply, h3, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hd' : dv χ (p' j) = ∑ i, G i j • dv χ (shk χ st 1 (n i) (p i)) := by
    rw [hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (shk χ st 1 (k i) (p i)).1 = t + 1
    · rw [htop i h, zero_smul, zero_smul]
    · have h1 := hk i
      have h2 := hn1 i
      have h3 := hn2 i
      rw [hLp] at h2 h3
      rw [win_ne hM χ (s := t - χ.order - 1) (x := shk χ st 1 (k i) (p i)) (y := shk χ st 1 (n i) (p i)) ⟨by omega, by rw [hLp]; omega⟩ ⟨by omega, by rw [hLp]; omega⟩
        (SL_trans hM χ hst (SL_symm hM χ hst ⟨k i, rfl⟩) ⟨n i, rfl⟩)]
  have hsum : dv χ (p' j) = ∑ e ∈ Wn χ 1 C (t + (1 - Lp χ 1)), (∑ i, if shk χ st 1 (n i) (p i) = e then G i j else 0) • dv χ e := by
    rw [hd', ← himg, Finset.sum_image fun a _ b _ h => heinj a b h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun i' _ hne => ite_eq_right fun h => hne (heinj _ _ h)) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]
  have hcl : vx χ st p g i = cl χ st 1 (shk χ st 1 (n i) (p i)) (y (shk χ st 1 (n i) (p i))) := by
    unfold vx
    rw [tw_all hM χ hst hC.1 hF.tw ((mem_Wn χ).1 (hpC i)).1, cl_sh hM χ hst, hy]
  unfold gV
  rw [hr, hcl]
  unfold vx
  rw [cf_eq hM χ hst hF ((mem_Wn χ).1 (heW i)).1 (hp' j).1 (hn1 i) (hn2 i) hsum]
  rw [Finset.sum_eq_single i (fun i' _ hne => ite_eq_right fun h => hne (heinj _ _ h)) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]

open Classical in
/-- the facet of classes of a cluster and an element, as a finite set -/
noncomputable def Af (χ : Bicolouring cs) (st : B → B) (p : B → ℤ × B) (g : W) : Finset (Set ((ℤ × B) × (B →₀ ℝ))) := Finset.univ.image (vx χ st p (g * χ.prod false))

theorem Af_coe (p : B → ℤ × B) (g : W) : (Af χ st p g : Set (Set ((ℤ × B) × (B →₀ ℝ)))) = Set.range (vx χ st p (g * χ.prod false)) := by
  unfold Af; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]

include hM hst in
theorem vx_inj {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) {p : B → ℤ × B} (hp : Pls χ c p) (g : W) : Function.Injective (vx χ st p (g * χ.prod false)) := fun i j h => by
  have := congrArg (J χ st) h
  rw [J_vx hM χ hst hp, J_vx hM χ hst hp] at this
  exact hc.1 (congrArg CPFVtx.root this)

include hM hst in
theorem Af_LK {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {c b : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) (hb : FANCHAR.Lists χ b) {p p' : B → ℤ × B} (hp : Pls χ c p) (hp' : Pls χ b p')
    {r : W} (hr : CLJUMP.IsTrans χ c b r) (g : W) : LK χ st 1 (Af χ st p g) (Af χ st p' (g * r)) := by
  have hω := VIII11J.om_fw (cs := cs)
  refine ⟨?_, ?_, ?_⟩
  · rw [Af_coe, (fcs_of hM χ hst hc hp _).2]; exact ⟨_, _, (fcs_of hM χ hst hc hp (g * χ.prod false)).1, rfl⟩
  · rw [Af_coe, (fcs_of hM χ hst hb hp' _).2]; exact ⟨_, _, (fcs_of hM χ hst hb hp' (g * r * χ.prod false)).1, rfl⟩
  · rw [Af_coe, Af_coe]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine linked_of_adj hM χ hst hk (hp i).1 (hp' j).1 ?_
    have h1 := J_vx hM χ hst hp g i
    have h2 := J_vx hM χ hst hp' (g * r) j
    unfold vx at h1 h2
    rw [h1, h2]
    obtain ⟨r0, hr0⟩ := ROTCM.u1e B W M cs hM χ _ hω k hk _ _ hc.2 hb.2
    have hrr : r = r0 := CLSTAB.trans_uniq cs χ hM hc hb hr (CLSTAB.sheet_trans cs χ hM hω hk hc hb hr0)
    have h3 := hr0 _ (Finset.mem_image_of_mem c (Finset.mem_univ i)) _ (Finset.mem_image_of_mem b (Finset.mem_univ j))
    rw [← hrr] at h3
    have h4 := (F74.Act.mixedAdj_act cs χ (VIII11J.om M) k g _ _).2 h3
    rw [VIII11M.rho_mul]; exact h4

include hM hst in
theorem rv_vx {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {c : B → B →₀ ℝ} {p : B → ℤ × B} (hp : Pls χ c p) (g : W) (q : Bool) (i : B) :
    rv χ 1 q (vx χ st p (g * χ.prod false) i) = F74.xiRay χ k ⟨q, ⟨c i, σ g (F16.xv χ (c i))⟩⟩ := by
  have h := rv_J hM χ hst hk (hp i).1 q (σ (g * χ.prod false) (lv χ (p i)))
  have h2 := J_vx hM χ hst hp g i
  unfold vx at h2 ⊢
  rw [h, h2]

include hM hst in
/-- on the star of a facet the functions `Q^A_a` are the coordinates `Q^P` of formula (B.1) -/
theorem QU_pt {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k) {P : CLCHART.VC cs → VIII10A.TT χ × VIII10A.TT χ} (hP : JOIN68.IsPi cs χ k P) {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) {p : B → ℤ × B}
    (hp : Pls χ c p) (g : W) {u : CLCHART.VC cs} (hu : u ∈ APPB.St cs χ k c g) :
    (CLCHART.toVC cs).symm u ∈ Stc χ st 1 (Af χ st p g) ∧ ∀ i, QU χ st 1 (Af χ st p g) ((CLCHART.toVC cs).symm u) (vx χ st p (g * χ.prod false) i) = APPB.QP P hc u i := by
  classical
  obtain ⟨b, r, y, x, hb, hr, hy, hx, rfl⟩ := hu
  obtain ⟨p', hp'⟩ := pls_ex hM χ hst hb
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 c b hc hb).1
  have hL := Af_LK hM χ hst hk hc hb hp hp' hr g
  have i1 := vx_inj hM χ hst hc hp g
  have i2 := vx_inj hM χ hst hb hp' (g * r)
  rw [LinearEquiv.symm_apply_apply]
  set z := CLSTAB.act cs g (CLSTAB.pt cs χ k c b r y x) with hz
  let p0 : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ := fun v => ∑ i, if vx χ st p (g * χ.prod false) i = v then y i else 0
  let q0 : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ := fun v => ∑ j, if vx χ st p' (g * r * χ.prod false) j = v then x j else 0
  have hp0 : ∀ i, p0 (vx χ st p (g * χ.prod false) i) = y i := fun i => by
    show (∑ i', if vx χ st p (g * χ.prod false) i' = vx χ st p (g * χ.prod false) i then y i' else 0) = _
    rw [Finset.sum_eq_single i (fun i' _ hne => ite_eq_right fun h => hne (i1 h)) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]
  have hq0 : ∀ j, q0 (vx χ st p' (g * r * χ.prod false) j) = x j := fun j => by
    show (∑ i', if vx χ st p' (g * r * χ.prod false) i' = vx χ st p' (g * r * χ.prod false) j then x i' else 0) = _
    rw [Finset.sum_eq_single j (fun i' _ hne => ite_eq_right fun h => hne (i2 h)) (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]
  have hp1 : ∀ v, v ∉ Af χ st p g → p0 v = 0 := fun v hv => Finset.sum_eq_zero fun i _ => ite_eq_right fun (h : vx χ st p (g * χ.prod false) i = v) => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hq1 : ∀ v, v ∉ Af χ st p' (g * r) → q0 v = 0 := fun v hv => Finset.sum_eq_zero fun i _ => ite_eq_right fun (h : vx χ st p' (g * r * χ.prod false) i = v) => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hsum : z = ∑ a ∈ Af χ st p g, p0 a • rv χ 1 false a + ∑ b ∈ Af χ st p' (g * r), q0 b • rv χ 1 true b := by
    rw [hz, CLSTAB.act_pt]
    unfold Af
    rw [Finset.sum_image fun a _ b _ h => i1 h, Finset.sum_image fun a _ b _ h => i2 h]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [hp0, rv_vx hM χ hst hk hp]
    · exact Finset.sum_congr rfl fun i _ => by rw [hq0, rv_vx hM χ hst hk hp']
  have hcrd : IsCrd χ st 1 z p0 q0 := ⟨_, _, hL, fun v => Finset.sum_nonneg fun i _ => by split_ifs; exacts [hy i, le_rfl], fun v => Finset.sum_nonneg fun i _ => by split_ifs; exacts [hx i, le_rfl], hp1, hq1, hsum⟩
  obtain ⟨e1, e2⟩ := psi_phi hM χ hst hk hcrd
  refine ⟨⟨_, hL, ?_⟩, fun i => ?_⟩
  · rw [hsum]
    unfold tau
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a ha => ?_) (Submodule.sum_mem _ fun a ha => ?_)
    · exact Submodule.smul_mem _ (⟨p0 a, Finset.sum_nonneg fun i _ => by split_ifs; exacts [hy i, le_rfl]⟩ : NNReal) (Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩))
    · exact Submodule.smul_mem _ (⟨q0 a, Finset.sum_nonneg fun i _ => by split_ifs; exacts [hx i, le_rfl]⟩ : NNReal) (Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩))
  · rw [APPB.QP_pt hM hP hc hb hr hy hx hG]
    unfold QU
    rw [e1, e2, hp0]
    congr 3
    rw [finsum_eq_sum_of_support_subset (s := Af χ st p' (g * r)) _ fun v hv => by
      by_contra hn
      exact hv (by show _ * q0 v = 0; rw [hq1 v hn, mul_zero])]
    unfold Af
    rw [Finset.sum_image fun a _ b _ h => i2 h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq0]
    congr 1
    have h3 := gV_win hM χ hst hc hp hp' hG (g * χ.prod false) (g * r * χ.prod false) i j
    rwa [← Af_coe] at h3

end Dict

section Main
open CLCHART CLHALF CLFOLDOPP VIII10A
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] vtop
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- `f` is a flat function of level `m` near `z₀` -/
def IsSolm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1)) else 0) ∧
    fderiv ℂ f z z = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z

/-- **The part of Proposition A.13 of the paper on Milnor fibres that the present text cites**, for the level `m`, in the words of the repository of that paper. There is a homeomorphism `Ψ : V × V → V × V` that commutes with `W`; it carries the complement of the mirrors onto the regular
points; each point outside the mirrors has a flat chart; and in each flat chart `c` the map `f ↦ f ∘ Ψ` carries the flat functions onto the complex linear combinations of the components of `c`.
FIDELITY. The clauses are taken without a change from the theorem `RealForms.full_period_map_real` of that repository, which has a formal proof for each `m ≥ 1` and no cited hypothesis; the clauses of that theorem that are not used here (the conjugation, the rotation, the scaling rules, the loops, the real flat functions) are left out.
The involution `st` is determined by its equation. -/
def FullPeriod (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), (∀ w z, Ψ (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (Ψ z)) ∧
      (∀ z, ¬ OnMir cs z ↔ toVC cs (Ψ z) ∈ Reg cs) ∧
      (∀ z, ¬ OnMir cs z → ∃ c, FlatCh cs χ st m c ∧ z ∈ c.source) ∧
      ∀ c, FlatCh cs χ st m c → ∀ z ∈ c.source, ∃ e : Reg cs, e.1 = toVC cs (Ψ z) ∧
        ∀ f : (B → ℂ) → ℂ, IsSolm cs χ m f (vc cs e.1) ↔ ∃ d : B → ℂ, ∀ᶠ z' in 𝓝 z, f (vc cs (toVC cs (Ψ z'))) = ∑ i, d i * c z' i

theorem solm_one (f : (B → ℂ) → ℂ) (x : B → ℂ) : IsSolm cs χ 1 f x ↔ IsSol cs χ f x := by
  unfold IsSolm IsSol
  simp only [Nat.cast_one, one_mul]

/-- the coordinates `V × V → V_ℂ` as a homeomorphism -/
noncomputable def tauH (cs : CoxeterSystem M W) : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ VC cs where
  toEquiv := (toVC cs).toEquiv
  continuous_toFun := by
    have h : Continuous fun v : B →₀ ℝ => (v : B → ℝ) := continuous_induced_dom
    exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk (continuous_induced_rng.2 ?_) (continuous_induced_rng.2 ?_)
    · have : (fun v : B →₀ ℝ => (v : B → ℝ)) ∘ (fun u : VC cs => ((toVC cs).symm u).1) = fun u : VC cs => u.1 := by funext u; exact congrArg Prod.fst ((toVC cs).apply_symm_apply u)
      exact this ▸ (continuous_fst : Continuous (Prod.fst : (B → ℝ) × (B → ℝ) → _))
    · have : (fun v : B →₀ ℝ => (v : B → ℝ)) ∘ (fun u : VC cs => ((toVC cs).symm u).2) = fun u : VC cs => u.2 := by funext u; exact congrArg Prod.snd ((toVC cs).apply_symm_apply u)
      exact this ▸ (continuous_snd : Continuous (Prod.snd : (B → ℝ) × (B → ℝ) → _))

theorem mir_reg (z : (B →₀ ℝ) × (B →₀ ℝ)) : ¬ OnMir cs z ↔ toVC cs z ∈ Reg cs := by
  have key : ∀ t : W, t • toVC cs z = toVC cs z ↔ σ t z.1 = z.1 ∧ σ t z.2 = z.2 := fun t => by
    show toVC cs (CLSTAB.act cs t ((toVC cs).symm (toVC cs z))) = _ ↔ _
    rw [LinearEquiv.symm_apply_apply, (toVC cs).injective.eq_iff]
    exact Prod.ext_iff
  constructor
  · intro h t ht he
    obtain ⟨u, i, rfl⟩ := ht
    exact h ⟨_, ⟨u, i, rfl⟩, (key _).1 he⟩
  · rintro h ⟨w, ⟨u, i, rfl⟩, h2⟩
    exact h _ ⟨u, i, rfl⟩ ((key _).2 h2)

theorem map_unit {S T : Matrix B B ℝ} (h : S * T = 1) (v : B → ℂ) : (S.map ((↑) : ℝ → ℂ)).mulVec ((T.map ((↑) : ℝ → ℂ)).mulVec v) = v := APPB.mat_inv h v

theorem sum_bump {V : Type*} [AddCommGroup V] [Module ℝ V] (y : B → ℝ) (X : B → V) (i : B) (s : ℝ) : ∑ l, (y l + if l = i then s else 0) • X l = ∑ l, y l • X l + s • X i := by
  have h : ∑ l, (if l = i then s else 0) • X l = s • X i := by
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [ite_eq_right hl, zero_smul]) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]
  rw [← h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => add_smul _ _ _

/-- a flat chart of the paper on Milnor fibres gives a flat chart of the present text, by a real invertible matrix. For the matrices `T`, `S` of a facet at `z₀`: on its star `Q = S T Q`; the point `z₀` moved by a small `s > 0` along the ray of the vertex `i` is in the star, and there `Q` has
changed by `s e_i`; so `S T e_i = e_i`. -/
theorem chart_flat (hM : IsIrreducible M) {st : B → B} (hst : ∀ i, σ (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : F74.IsDecoration cs χ k)
    {P : VC cs → TT χ × TT χ} (hP : JOIN68.IsPi cs χ k P) {z₀ : VC cs} {c₀ : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)} (hc₀ : FlatCh cs χ st 1 c₀) (hz : (tauH cs).symm z₀ ∈ c₀.source)
    {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) {g : W} (hg : z₀ ∈ APPB.St cs χ k c g) :
    ∃ S T : Matrix B B ℝ, S * T = 1 ∧ T * S = 1 ∧ APPB.IsFlatChart k P z₀ hc g fun u => (S.map ((↑) : ℝ → ℂ)).mulVec (c₀ ((tauH cs).symm u)) := by
  obtain ⟨-, z₁, -, ⟨T, hT⟩, ⟨S, hS⟩⟩ := hc₀
  have hsrc : ∀ᶠ u in 𝓝 z₀, (tauH cs).symm u ∈ c₀.source := (tauH cs).symm.continuous.continuousAt.eventually (c₀.open_source.mem_nhds hz)
  -- the matrices of one facet
  have key : ∀ (c' : B → B →₀ ℝ) (hc' : FANCHAR.Lists χ c') (g' : W), ∃ S' T' : Matrix B B ℝ, (∀ u, (tauH cs).symm u ∈ c₀.source → u ∈ APPB.St cs χ k c' g' →
      c₀ ((tauH cs).symm u) = (T'.map ((↑) : ℝ → ℂ)).mulVec (APPB.QP P hc' u) ∧ APPB.QP P hc' u = (S'.map ((↑) : ℝ → ℂ)).mulVec (c₀ ((tauH cs).symm u))) ∧ (z₀ ∈ APPB.St cs χ k c' g' → S' * T' = 1) := by
    intro c' hc' g'
    obtain ⟨p, hp⟩ := pls_ex hM χ hst hc'
    have hi := vx_inj hM χ hst hc' hp g'
    refine ⟨fun i l => S (Af χ st p g') (vx χ st p (g' * χ.prod false) i) l, fun l i => T (Af χ st p g') l (vx χ st p (g' * χ.prod false) i), ?_, ?_⟩
    · intro u hu hs
      obtain ⟨q1, q2⟩ := QU_pt hM χ hst hk hP hc' hp g' hs
      constructor
      · funext l
        refine (hT _ hu _ q1 l).trans ?_
        unfold Af
        rw [Finset.sum_image fun a _ b _ h => hi h]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (q2 i)
      · funext i
        exact (q2 i).symm.trans (hS _ hu _ q1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rintro ⟨b, r, y, x, hb, hr, hy, hx, e0⟩
      obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 c' b hc' hb).1
      set S' : Matrix B B ℝ := fun i l => S (Af χ st p g') (vx χ st p (g' * χ.prod false) i) l with hS'
      set T' : Matrix B B ℝ := fun l i => T (Af χ st p g') l (vx χ st p (g' * χ.prod false) i) with hT'
      have hE : ∀ u, (tauH cs).symm u ∈ c₀.source → u ∈ APPB.St cs χ k c' g' → ((S' * T').map ((↑) : ℝ → ℂ)).mulVec (APPB.QP P hc' u) = APPB.QP P hc' u := by
        intro u hu hs
        obtain ⟨q1, q2⟩ := QU_pt hM χ hst hk hP hc' hp g' hs
        have k1 : c₀ ((tauH cs).symm u) = (T'.map ((↑) : ℝ → ℂ)).mulVec (APPB.QP P hc' u) := by
          funext l
          refine (hT _ hu _ q1 l).trans ?_
          unfold Af
          rw [Finset.sum_image fun a _ b _ h => hi h]
          exact Finset.sum_congr rfl fun i _ => congrArg _ (q2 i)
        have k2 : APPB.QP P hc' u = (S'.map ((↑) : ℝ → ℂ)).mulVec (c₀ ((tauH cs).symm u)) := by
          funext i
          exact (q2 i).symm.trans (hS _ hu _ q1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have k3 : (S' * T').map ((↑) : ℝ → ℂ) = S'.map ((↑) : ℝ → ℂ) * T'.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)
        rw [k3, ← Matrix.mulVec_mulVec, ← k1, ← k2]
      ext l i
      -- the point moved by `s` along the ray of the vertex `i`
      let v : (B →₀ ℝ) × (B →₀ ℝ) := CLSTAB.act cs g' (F74.xiRay χ k ⟨false, ⟨c' i, F16.xv χ (c' i)⟩⟩)
      let w : (B →₀ ℝ) × (B →₀ ℝ) := CLSTAB.act cs g' (CLSTAB.pt cs χ k c' b r y x)
      have hmv : ∀ s : ℝ, CLSTAB.act cs g' (CLSTAB.pt cs χ k c' b r (fun l => y l + if l = i then s else 0) x) = w + s • v := fun s => by
        show _ = CLSTAB.act cs g' _ + s • CLSTAB.act cs g' _
        rw [← map_smul, ← map_add]
        congr 1
        unfold CLSTAB.pt
        rw [add_right_comm]
        exact congrArg (· + _) (sum_bump y (fun l => F74.xiRay χ k ⟨false, ⟨c' l, F16.xv χ (c' l)⟩⟩) i s)
      have hcont : Continuous fun s : ℝ => toVC cs (w + s • v) := by
        show Continuous fun s : ℝ => ((fun b => w.1 b + s * v.1 b, fun b => w.2 b + s * v.2 b) : (B → ℝ) × (B → ℝ))
        fun_prop
      have h0 : toVC cs (w + (0 : ℝ) • v) = z₀ := by rw [zero_smul, add_zero]; exact e0.symm
      have hz0 : z₀ ∈ APPB.St cs χ k c' g' := ⟨b, r, y, x, hb, hr, hy, hx, e0⟩
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (tauH cs).symm (toVC cs (w + s • v)) ∈ c₀.source ∧ 0 < s := by
        refine Filter.Eventually.and (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin
        have := hcont.tendsto 0
        rw [h0] at this
        exact this.eventually hsrc
      obtain ⟨s, hs1, hs2⟩ := hev.exists
      have hy' : ∀ l, 0 ≤ y l + if l = i then s else 0 := fun l => add_nonneg (hy l) (by split_ifs; exacts [hs2.le, le_rfl])
      have hst' : toVC cs (w + s • v) ∈ APPB.St cs χ k c' g' := ⟨b, r, _, x, hb, hr, hy', hx, by rw [hmv]⟩
      have q0 := hE z₀ hz hz0
      have q1 := hE _ hs1 hst'
      have q2 : APPB.QP P hc' (toVC cs (w + s • v)) = APPB.QP P hc' z₀ + fun l => if l = i then (s : ℂ) else 0 := by
        funext l
        rw [← hmv, Pi.add_apply, e0, APPB.QP_pt hM hP hc' hb hr hy' hx hG, APPB.QP_pt hM hP hc' hb hr hy hx hG]
        generalize (∑ j, G l j * x j) = K
        by_cases hl : l = i
        · simp only [ite_eq_left hl]; push_cast; ring
        · simp only [ite_eq_right hl]; push_cast; ring
      rw [q2, Matrix.mulVec_add, q0] at q1
      have q3 := congrFun (add_left_cancel q1) l
      have q4 : (((S' * T').map ((↑) : ℝ → ℂ)).mulVec fun l => if l = i then (s : ℂ) else 0) l = ((S' * T') l i : ℂ) * s := by
        unfold Matrix.mulVec dotProduct
        simp only [Matrix.map_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [q4] at q3
      have hs3 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs2.ne'
      rw [Matrix.one_apply]
      by_cases hl : l = i
      · rw [ite_eq_left hl] at q3 ⊢
        have := mul_right_cancel₀ hs3 (q3.trans (one_mul _).symm)
        exact_mod_cast this
      · rw [ite_eq_right hl] at q3 ⊢
        have := (mul_eq_zero.1 q3).resolve_right hs3
        exact_mod_cast this
  obtain ⟨S₀, T₀, h1, h2⟩ := key c hc g
  have hST := h2 hg
  have hTS := mul_eq_one_comm.1 hST
  refine ⟨S₀, T₀, hST, hTS, ?_, ?_, fun c' hc' g' hg' => ?_⟩
  · have hl : Continuous ((S₀.map ((↑) : ℝ → ℂ)).mulVecLin) := LinearMap.continuous_of_finiteDimensional _
    filter_upwards [hsrc] with u hu
    exact hl.continuousAt.comp ((c₀.continuousAt hu).comp (f := (tauH cs).symm) (tauH cs).symm.continuous.continuousAt)
  · filter_upwards [hsrc] with u hu hs
    exact (h1 u hu hs).2.symm
  · obtain ⟨S₁, T₁, h3, h4⟩ := key c' hc' g'
    refine ⟨S₀ * T₁, (IsUnit.of_mul_eq_one _ hST).mul (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 (h4 hg'))), ?_⟩
    filter_upwards [hsrc] with u hu hs
    have k3 : (S₀ * T₁).map ((↑) : ℝ → ℂ) = S₀.map ((↑) : ℝ → ℂ) * T₁.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)
    rw [k3, ← Matrix.mulVec_mulVec, ← (h3 u hu hs).1]

/-- the combinations of the components of two maps that differ by an invertible matrix are the same -/
theorem comb_eq {S T : Matrix B B ℝ} (h : T * S = 1) (d : B → ℂ) (v : B → ℂ) : ∑ i, d i * v i = ∑ i, (∑ l, d l * (T l i : ℂ)) * ((S.map ((↑) : ℝ → ℂ)).mulVec v) i := by
  have h1 := map_unit h v
  conv_lhs => rw [← h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

theorem comb_eq' (S : Matrix B B ℝ) (d : B → ℂ) (v : B → ℂ) : ∑ i, d i * ((S.map ((↑) : ℝ → ℂ)).mulVec v) i = ∑ i, (∑ l, d l * (S l i : ℂ)) * v i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- **The translation.** Proposition A.13 in the words of the paper on Milnor fibres, at the level `1`, gives the statement that the present text uses.

HAND PROOF. (1) A place `x = (t, i)` with `0 ≤ t ≤ h + 1` is a label of `CPF(W)`, and the class `[x; y]` goes to the vertex `(label of x, y)` (`J_cl`); this map is well defined and injective on the classes of places (`J_inj`), and the rays agree (`rv_J`). (2) A facet of classes is a facet `[C, g]_0` of `CPF(W)`
and conversely (`of_fcs`, `fcs_of`), and two classes are linked if and only if their vertices are joined in the doubled complex (`linked_J`, `linked_of_adj`). (3) So the cones are those of the doubled cluster fan. As this is a fan, the coordinates of a point are unique (`crd_uniq`), and at a point of `τ(C, D, g)` they
are its coefficients on the two copies. (4) The number `G^(A,A')_ab` is defined there by the lifts of `C` with times in `[t_b - h - 1, t_b]`, here by those in `[t_b - h, t_b + 1]`. The two sets differ only by lifts at the times `t_b - h - 1` and `t_b + 1`. The coefficient of a lift `a` at the time `t_b + 1` is
`⟨d_b, l_a⟩ = 0`, because it is the last of its window and is orthogonal to `d_b`. So the numbers agree (`gV_win`). (5) By (3) and (4) the functions `Q^A` are the maps `Q^P` of formula (B.1) on the stars (`QU_pt`). (6) So a flat chart `c` of that paper gives `S_* c`, a flat chart of the present text that belongs to `P_*`
(`chart_flat`). By the uniqueness of the flat chart, `Q = S_* c` near `z₀`, with a real invertible matrix `S_*`. So the components of `Q` and of `c` have the same linear combinations. (7) The two systems for the flat functions agree by Lemma B.6(1). So `Υ = Ψ`, in the coordinates of `V_ℂ`, has all properties.

FIDELITY. The hypothesis is `FullPeriod cs χ 1`, the cited proposition at the level `1`; the conclusion is `STABPRINT.PropA13`. -/
theorem prop_of_period (hM : IsIrreducible M) (h : FullPeriod cs χ 1) : STABPRINT.PropA13 cs χ := by
  obtain ⟨st, hst0⟩ := FANPLACE.ex_st cs
  have hst : ∀ i, σ (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i) := fun i => by rw [← MLWEAK.lon_Fw hM χ]; exact hst0 i
  obtain ⟨Ψ, p1, p2, p3, p4⟩ := h st hst
  intro k hk P hP
  refine ⟨((tauH cs).symm.trans Ψ).trans (tauH cs), fun g z => ?_, fun z => ?_, fun z₀ hz₀ c hc g hg Q hQ f => ?_⟩
  · show toVC cs (Ψ ((toVC cs).symm (g • z))) = g • toVC cs (Ψ ((toVC cs).symm z))
    have e1 : (toVC cs).symm (g • z) = FUSSRAY.wL cs g ((toVC cs).symm z) := (toVC cs).symm_apply_apply _
    have e2 : g • toVC cs (Ψ ((toVC cs).symm z)) = toVC cs (FUSSRAY.wL cs g (Ψ ((toVC cs).symm z))) := by
      show toVC cs (CLSTAB.act cs g ((toVC cs).symm (toVC cs _))) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    rw [e1, p1, e2]
  · show toVC cs (Ψ ((toVC cs).symm z)) ∈ Reg cs ↔ _
    rw [← p2, mir_reg, LinearEquiv.apply_symm_apply]
  · have hm : ¬ OnMir cs ((tauH cs).symm z₀) := by
      rw [mir_reg]; show toVC cs ((toVC cs).symm z₀) ∈ _; rwa [LinearEquiv.apply_symm_apply]
    obtain ⟨c₀, hc₀, hsrc⟩ := p3 _ hm
    obtain ⟨S, T, hST, hTS, hF⟩ := chart_flat hM hst hk hP hc₀ hsrc hc hg
    obtain ⟨c1, hc1, -, hU, -⟩ := (APPB.compare hM hk hP hz₀).1
    have hα : P z₀ ∈ Ut χ (⟨c1, hc1⟩, Finset.univ.filter fun i => (P z₀).2.1 (CLHALF.lab hc1 i) ≠ 0) := hU
    have hQ' : ∀ᶠ u in 𝓝 z₀, Q u = (S.map ((↑) : ℝ → ℂ)).mulVec (c₀ ((tauH cs).symm u)) := by
      filter_upwards [APPB.flat_eq hM hk hP hz₀ hc hg hα hQ, APPB.flat_eq hM hk hP hz₀ hc hg hα hF] with u a1 a2
      exact a1.trans a2.symm
    obtain ⟨e, he, h5⟩ := p4 c₀ hc₀ _ hsrc
    have hev : vc cs ((((tauH cs).symm.trans Ψ).trans (tauH cs)) z₀) = vc cs e.1 := by rw [he]; rfl
    rw [hev, APPB6.flat_functions hM e f, FLISO3.solP_iff, ← solm_one, h5 f]
    have t1 : Tendsto (tauH cs).symm (𝓝 z₀) (𝓝 ((tauH cs).symm z₀)) := (tauH cs).symm.continuous.continuousAt
    have t2 : Tendsto (tauH cs) (𝓝 ((tauH cs).symm z₀)) (𝓝 z₀) := by
      have := (tauH cs).continuous.continuousAt (x := (tauH cs).symm z₀)
      unfold ContinuousAt at this
      rwa [Homeomorph.apply_symm_apply] at this
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨fun i => ∑ l, d l * (T l i : ℂ), ?_⟩
      filter_upwards [t1.eventually hd, hQ'] with u a1 a2
      refine (show _ = _ from a1).trans ?_
      rw [a2]; exact comb_eq hTS d _
    · rintro ⟨d, hd⟩
      refine ⟨fun i => ∑ l, d l * (S l i : ℂ), ?_⟩
      filter_upwards [t2.eventually hd, t2.eventually hQ'] with u a1 a2
      rw [Homeomorph.symm_apply_apply] at a2
      have a3 : f (vc cs (toVC cs (Ψ ((tauH cs).symm (tauH cs u))))) = ∑ i, d i * Q (tauH cs u) i := a1
      rw [Homeomorph.symm_apply_apply, a2] at a3
      rw [a3]; exact comb_eq' S d _

/-- **Theorem 8.7 with the printed proof**, from Proposition A.13 in the words of the paper on Milnor fibres.

HAND PROOF. `prop_of_period` and `STABPRINT.stab_hol_print`; the printed proof is in the comment of the latter.

FIDELITY. The conclusion is word for word that of the formal theorem for Theorem 8.7. The only hypothesis besides the irreducibility of `W` is the cited proposition. Lemma A.10 of the same paper, which the print also cites, is not a hypothesis: at the level `1` it is proved here (`APPB.flat_ex`, `APPB.flat_eq`). -/
theorem stab_hol_cited (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (h : FullPeriod cs χ 1) : FLISO3.S_hol cs hM χ :=
  STABPRINT.stab_hol_print cs hM χ (prop_of_period hM h)

end Main
end PERIODCITE
