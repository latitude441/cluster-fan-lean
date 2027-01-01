/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P3rl
public import Library.Steps.H4
public import Library.Steps.C2
public import Library.Steps.W4d
public import Library.Steps.R1
public import Library.Steps.Lyr
public import Library.Steps.E3a
public import Library.Steps.F2a
public import Library.Steps.V3
public import Library.Steps.W3
public import Library.Base051.Coweight
public import Library.Steps.Sg1
public import Library.Steps.Cc
public import Library.Steps.P3c83s
public import Library.Steps.Nfpos
public import Library.Steps.P3c12k
public import Library.Steps.C153
public import Library.Steps.P3r12c
public import Library.Steps.D12
public import Library.Steps.R7
public import Library.Steps.P3ht
public import Library.Steps.L85rowb
public import Library.Steps.P3tau
public import Library.Steps.D10
public import Library.Steps.W4a
public import Library.Steps.S2
public import Library.Steps.S3
public import Library.Steps.S4
public import Library.Steps.D1
public import Library.Steps.D9
public import Library.Steps.P4l31e
public import Library.Steps.R5
public import Library.Base027.Glue
public import Library.Steps.F2bc
public import Library.Steps.P3flat
public import Library.Steps.P3s93x
public import Library.Steps.P3s94
public import Library.Steps.P3l67
public import Library.Steps.P4e6ex
public import Library.Steps.P4shape
public import Library.Steps.P3p214n
public import Library.Steps.R6
public import Library.Base029.Glue
public import Library.Steps.T3c
public import Library.Steps.K2pMain
public import Library.Steps.K4p
public import Library.Steps.P6tab
public import Library.Base002.CoxParabolicPort
public import Library.Steps.Conj13
public import Library.Steps.Sg4br
public import Library.Steps.P3shdMain
public import Library.Steps.P3htop
public import Library.Steps.Rotcm
public import Library.Steps.Lfold3
public import Library.Steps.P6i3
public import Library.Steps.P3s91
public import Library.Steps.Ltj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace REM3

open F1 F16 L84F MSTHM2 P3RL
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

/-- `r = ρ_c(x)`: the vector with `(r, y) = -E_c(x, y)` for all `y`. -/
def IsRho (M : CoxeterMatrix B) (c : List B) (x r : B →₀ ℝ) : Prop := ∀ y, ip M r y = -EF M c x y

end Defs

/-- The text after Definition 9.8. -/
def UNIT_RHO : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), IsCoxWord c →
    (∀ x, ∃! r, IsRho M c x r) ∧
    (∀ x r, IsRho M c x r → gr cs (cs.wordProd c)⁻¹ r = r + x) ∧
    Function.Bijective (fun v => gr cs (cs.wordProd c)⁻¹ v - v) ∧
    (∀ x r, gr cs (cs.wordProd c)⁻¹ r - r = x ↔ IsRho M c x r) ∧
    (∀ d : List B, IsCoxWord d → (EF M c = EF M d ↔ cs.wordProd c = cs.wordProd d)) ∧
    (∀ d : List B, IsCoxWord d → ∀ u : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), (∀ x y, ip M (u x) (u y) = ip M x y) →
      (∀ x, u (gr cs (cs.wordProd c) x) = gr cs (cs.wordProd d) (u x)) →
        (∀ x r, IsRho M c x r → IsRho M d (u x) (u r)) ∧ ∀ x y, EF M d (u x) (u y) = EF M c x y) ∧
    ∀ P : Set (B →₀ ℝ), IsIdeal cs c P → IsFilter cs c (positiveRoots cs \ P)

/-- The diagram maps that fix a Coxeter element, and the automorphism `Θ_w`. -/
def UNIT_THETA : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), IsCoxWord c →
    ∀ τ : Equiv.Perm B, (∀ i j, ip M (simpleRoot (τ i)) (simpleRoot (τ j)) = ip M (simpleRoot i) (simpleRoot j)) →
      (∀ x y, ip M (tw τ x) (tw τ y) = ip M x y) ∧
      (∀ a, IsLabel cs a → IsLabel cs (tw τ a)) ∧
      (∀ g : W, ∃! g' : W, ∀ x, gr cs g' (tw τ x) = tw τ (gr cs g x)) ∧
      ((∀ x, tw τ (gr cs (cs.wordProd c) x) = gr cs (cs.wordProd c) (tw τ x)) ↔ ∀ x y, EF M c (tw τ x) (tw τ y) = EF M c x y) ∧
      ((∀ x, tw τ (gr cs (cs.wordProd c) x) = gr cs (cs.wordProd c) (tw τ x)) →
        (∀ a, IsLabel cs a → cvec cs c (tw τ a) = tw τ (cvec cs c a)) ∧
        (∀ a b, IsLabel cs a → IsLabel cs b → a ≠ b → (Compat cs c a b ↔ Compat cs c (tw τ a) (tw τ b))) ∧
        ∀ w : W, Set.BijOn (Th cs τ w) (Vtx cs c) (Vtx cs c) ∧
          (∀ F : Finset (CPFVtx B), (∀ v ∈ F, v ∈ Vtx cs c) → (F ∈ cpfD cs c Set.univ ↔ F.image (Th cs τ w) ∈ cpfD cs c Set.univ)) ∧
          ∀ (S : Finset (B →₀ ℝ)) (g g' : W), (∀ a ∈ S, IsLabel cs a) → (∀ x, gr cs g' (tw τ x) = tw τ (gr cs g x)) →
            (fc cs c S g).image (Th cs τ w) = fc cs c (S.image (tw τ)) (w * g'))

section Rho
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

theorem ip_simple (r : B →₀ ℝ) (j : B) : ip M r (simpleRoot j) = crd M r j := ip_symm _ _

theorem isRho_iff {c : List B} (hc : IsCoxWord c) (x r : B →₀ ℝ) : IsRho M c x r ↔ ∀ j, crd M r j = -eu M c x j := by
  constructor
  · intro h j
    rw [← ip_simple, h, EF_eq hc, pr_simple]
  · intro h y
    rw [ip_symm]
    have h1 : ip M y r = pr y (crd M r) := (pr_crd y r).symm
    rw [h1, EF_eq hc]
    unfold pr
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h]; ring

theorem rho_aux (cs : CoxeterSystem M W) (x : B →₀ ℝ) : ∀ c : List B, c.Nodup → ∀ r : B →₀ ℝ, (∀ j ∈ c, crd M r j = -eu M c x j) →
    gr cs (cs.wordProd c)⁻¹ r = r + (c.map fun i => x i • simpleRoot i).sum
  | [], _, r, _ => by simp [cs.wordProd_nil, gr_one]
  | s :: c, hn, r, h => by
    have hs : gr cs (cs.simple s) r = r + x s • simpleRoot s := by
      rw [gr_simple, h s List.mem_cons_self]
      simp only [eu, if_true]
      rw [neg_smul, sub_neg_eq_add]
    have hn' := List.nodup_cons.1 hn
    rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, gr_mul, hs, rho_aux cs x c hn'.2 _ ?_]
    · simp only [List.map_cons, List.sum_cons]; abel
    · intro j hj
      have hjs : j ≠ s := fun e => hn'.1 (e ▸ hj)
      rw [crd_add, crd_smul, h j (List.mem_cons_of_mem _ hj)]
      simp only [eu, hjs, hj, if_true, if_false]
      have : crd M (simpleRoot s) j = cC M s j := by rw [cC_comm]; rfl
      rw [this]; ring

theorem sum_word {c : List B} (hc : IsCoxWord c) (x : B →₀ ℝ) : (c.map fun i => x i • (simpleRoot i : B →₀ ℝ)).sum = x := by
  rw [← List.sum_toFinset _ hc.1]
  have : c.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hc.2 i)
  rw [this]; exact (eq_sum_simple x).symm

theorem rho_eq (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {x r : B →₀ ℝ} (h : IsRho M c x r) :
    gr cs (cs.wordProd c)⁻¹ r = r + x := by
  rw [rho_aux cs x c hc.1 r fun j _ => (isRho_iff hc x r).1 h j, sum_word hc]

variable [Finite W]

theorem rho_exists (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) (x : B →₀ ℝ) : ∃ r, IsRho M c x r := by
  obtain ⟨r, hr⟩ := exists_vec cs fun j => -eu M c x j
  exact ⟨r, (isRho_iff hc x r).2 hr⟩

theorem rho_unique (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {x r r' : B →₀ ℝ} (h : IsRho M c x r) (h' : IsRho M c x r') : r = r' :=
  crd_injective cs fun j => by rw [(isRho_iff hc x r).1 h, (isRho_iff hc x r').1 h']

theorem cm1_bij (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) : Function.Bijective (fun v => gr cs (cs.wordProd c)⁻¹ v - v) := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := gr cs (cs.wordProd c)⁻¹ - LinearMap.id
  have hs : Function.Surjective L := fun x => by
    obtain ⟨r, hr⟩ := rho_exists cs hc x
    exact ⟨r, by change gr cs (cs.wordProd c)⁻¹ r - r = x; rw [rho_eq cs hc hr]; abel⟩
  exact ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩

theorem rho_iff (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) (x r : B →₀ ℝ) :
    gr cs (cs.wordProd c)⁻¹ r - r = x ↔ IsRho M c x r := by
  constructor
  · intro h
    obtain ⟨r', hr'⟩ := rho_exists cs hc x
    have : r = r' := (cm1_bij cs hc).1 (by
      change gr cs (cs.wordProd c)⁻¹ r - r = gr cs (cs.wordProd c)⁻¹ r' - r'
      rw [h, rho_eq cs hc hr']; abel)
    exact this ▸ hr'
  · intro h; rw [rho_eq cs hc h]; abel

theorem EF_det (cs : CoxeterSystem M W) {c d : List B} (hc : IsCoxWord c) (hd : IsCoxWord d) :
    EF M c = EF M d ↔ cs.wordProd c = cs.wordProd d := by
  refine ⟨fun h => ?_, fun h => EF_elt cs hc hd h⟩
  have h1 : ∀ v, gr cs (cs.wordProd c)⁻¹ v = gr cs (cs.wordProd d)⁻¹ v := fun v => by
    have h2 := (rho_iff cs hc _ v).1 rfl
    have h3 : IsRho M d (gr cs (cs.wordProd c)⁻¹ v - v) v := fun y => by rw [h2 y, h]
    have h4 := (rho_iff cs hd _ v).2 h3
    exact (sub_left_inj.1 h4).symm
  exact inv_injective (F16.Glue.geometricRepresentation_injective cs (LinearMap.ext h1))

theorem rho_conj (cs : CoxeterSystem M W) {c d : List B} (hc : IsCoxWord c) (hd : IsCoxWord d) (u : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hu : ∀ x, u (gr cs (cs.wordProd c) x) = gr cs (cs.wordProd d) (u x)) {x r : B →₀ ℝ} (h : IsRho M c x r) : IsRho M d (u x) (u r) := by
  rw [← rho_iff cs hd]
  have h1 := (rho_iff cs hc x r).2 h
  have h2 : ∀ y, gr cs (cs.wordProd d)⁻¹ (u y) = u (gr cs (cs.wordProd c)⁻¹ y) := fun y => by
    apply gr_inj cs (cs.wordProd d)
    rw [gr_gr_inv, ← hu, gr_gr_inv]
  rw [h2, ← map_sub, h1]

theorem unitProof_RHO : UNIT_RHO := by
  intro B W _ M _ _ cs c hc
  refine ⟨fun x => ?_, fun x r h => rho_eq cs hc h, cm1_bij cs hc, rho_iff cs hc, fun d hd => EF_det cs hc hd, fun d hd u ho hu => ?_, fun P hP => ?_⟩
  · obtain ⟨r, hr⟩ := rho_exists cs hc x
    exact ⟨r, hr, fun r' h' => rho_unique cs hc h' hr⟩
  · refine ⟨fun x r h => rho_conj cs hc hd u hu h, fun x y => ?_⟩
    obtain ⟨r, hr⟩ := rho_exists cs hc x
    have h1 := rho_conj cs hc hd u hu hr (u y)
    rw [ho, hr y] at h1
    exact (neg_injective h1).symm
  · refine ⟨fun x hx => hx.1, fun x hx y hy hxy hp => ⟨hy, fun hyP => hx.2 (hP.2 y hyP x hx.1 hxy hp)⟩⟩

end Rho

section Theta
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

theorem ip_basis (i j : B) : ip M (simpleRoot i) (simpleRoot j) = cC M i j := rfl

theorem ip_tw {τ : Equiv.Perm B} (h : ∀ i j, ip M (simpleRoot (τ i)) (simpleRoot (τ j)) = ip M (simpleRoot i) (simpleRoot j)) (x y : B →₀ ℝ) :
    ip M (tw τ x) (tw τ y) = ip M x y := by
  have key : ∀ a b : B →₀ ℝ, ip M a b = ∑ i, ∑ j, a i * (cC M i j * b j) := fun a b => by
    have : ip M a b = pr a (crd M b) := (pr_crd a b).symm
    rw [this]; unfold pr
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [crd_eq_sum, Finset.mul_sum]
  rw [key, key, ← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MSL.tw_apply, MSL.tw_apply]
  have := h i j; rw [ip_basis, ip_basis] at this; rw [this]

theorem diag_of (cs : CoxeterSystem M W) [Finite W] {τ : Equiv.Perm B}
    (h : ∀ i j, ip M (simpleRoot (τ i)) (simpleRoot (τ j)) = ip M (simpleRoot i) (simpleRoot j)) (i j : B) : M (τ i) (τ j) = M i j := by
  have h1 := h i j
  unfold ip at h1
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot] at h1
  have h2 : Real.cos (Real.pi / M (τ i) (τ j)) = Real.cos (Real.pi / M i j) := by linarith
  have hz : ∀ a b : B, M a b ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs
  have hp : ∀ a b : B, (1:ℝ) ≤ M a b := fun a b => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hz a b)
  have hr : ∀ a b : B, Real.pi / M a b ∈ Set.Icc 0 Real.pi := fun a b =>
    ⟨by have := hp a b; positivity, div_le_self Real.pi_pos.le (hp a b)⟩
  have h3 := Real.injOn_cos (hr _ _) (hr _ _) h2
  have ha := hp (τ i) (τ j); have hb := hp i j
  have h4 : (M (τ i) (τ j) : ℝ) = M i j := by
    have hpi := Real.pi_pos
    rw [div_eq_div_iff (by linarith) (by linarith)] at h3
    exact (mul_left_cancel₀ hpi.ne' h3).symm
  exact_mod_cast h4

theorem gr_word_tw [Finite W] (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) : ∀ (c : List B) (x : B →₀ ℝ),
    tw τ (gr cs (cs.wordProd c) x) = gr cs (cs.wordProd (c.map τ)) (tw τ x)
  | [], x => by simp [cs.wordProd_nil, gr_one]
  | s :: c, x => by
    rw [List.map_cons, cs.wordProd_cons, cs.wordProd_cons, gr_mul, gr_mul, MSL.tw_gr_simple cs hτ, gr_word_tw cs hτ c]

theorem isCox_map {τ : Equiv.Perm B} {c : List B} (hc : IsCoxWord c) : IsCoxWord (c.map τ) :=
  ⟨hc.1.map τ.injective, fun i => List.mem_map.2 ⟨τ.symm i, hc.2 _, τ.apply_symm_apply i⟩⟩

theorem tw_surj (τ : Equiv.Perm B) : Function.Surjective (tw τ) := LinearMap.injective_iff_surjective.1 (MSL.tw_inj τ)

variable [Finite W]

theorem tw_EF (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (h : ∀ i j, ip M (simpleRoot (τ i)) (simpleRoot (τ j)) = ip M (simpleRoot i) (simpleRoot j))
    {c : List B} (hc : IsCoxWord c) (x y : B →₀ ℝ) : EF M (c.map τ) (tw τ x) (tw τ y) = EF M c x y :=
  ((unitProof_RHO B W M cs c hc).2.2.2.2.2.1 _ (isCox_map hc) (tw τ) (ip_tw h) (gr_word_tw cs (diag_of cs h) c)).2 x y

theorem fix_word (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) {c : List B} :
    (∀ x, tw τ (gr cs (cs.wordProd c) x) = gr cs (cs.wordProd c) (tw τ x)) ↔ cs.wordProd (c.map τ) = cs.wordProd c := by
  constructor
  · intro h
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := tw_surj τ y
    exact (gr_word_tw cs hτ c x).symm.trans (h x)
  · intro h x; rw [gr_word_tw cs hτ, h]

theorem label_tw (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) {a : B →₀ ℝ} (ha : IsLabel cs a) : IsLabel cs (tw τ a) := by
  rcases ha with ha | ⟨i, rfl⟩
  · exact Or.inl (MSL.pos_tw hτ ha)
  · exact Or.inr ⟨τ i, by rw [map_neg, MSL.tw_simple]⟩

theorem compat_tw1 (cs : CoxeterSystem M W) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j) {c : List B}
    (hE : ∀ x y, EF M c (tw τ x) (tw τ y) = EF M c x y) {a b : B →₀ ℝ} (h : Compat cs c a b) : Compat cs c (tw τ a) (tw τ b) := by
  rcases h with ⟨i, rfl, h⟩ | ⟨i, rfl, h⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨τ i, by rw [map_neg, MSL.tw_simple], by rw [MSL.tw_apply]; exact h⟩
  · exact Or.inr (Or.inl ⟨τ i, by rw [map_neg, MSL.tw_simple], by rw [MSL.tw_apply]; exact h⟩)
  · exact Or.inr (Or.inr ⟨MSL.pos_tw hτ h1, MSL.pos_tw hτ h2, by rw [hE]; exact h3, by rw [hE]; exact h4⟩)

theorem unitProof_THETA : UNIT_THETA := by
  intro B W _ M _ _ cs c hc τ h
  have hτ := diag_of cs h
  have hfix : (∀ x, tw τ (gr cs (cs.wordProd c) x) = gr cs (cs.wordProd c) (tw τ x)) ↔ ∀ x y, EF M c (tw τ x) (tw τ y) = EF M c x y := by
    rw [fix_word cs hτ, ← EF_det cs (isCox_map hc) hc]
    constructor
    · intro e x y; rw [← tw_EF cs h hc x y, e]
    · intro e; funext x y
      obtain ⟨x, rfl⟩ := tw_surj τ x; obtain ⟨y, rfl⟩ := tw_surj τ y
      rw [tw_EF cs h hc, e]
  have hth : ∀ g : W, ∃! g' : W, ∀ x, gr cs g' (tw τ x) = tw τ (gr cs g x) := fun g => by
    obtain ⟨g', hg⟩ := MSL.exists_theta cs hτ g
    refine ⟨g', fun x => (hg x).symm, fun g2 h2 => ?_⟩
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := tw_surj τ y
    exact (h2 x).trans (hg x)
  refine ⟨ip_tw h, fun a ha => label_tw cs hτ ha, hth, hfix, fun hf => ?_⟩
  have hE := hfix.1 hf
  have hcv : ∀ a, IsLabel cs a → cvec cs c (tw τ a) = tw τ (cvec cs c a) := fun a ha => by
    have h1 := isCVec_ray hc ha
    rw [← cvec_eq hc ha] at h1
    have h2 := isCVec_ray hc (label_tw cs hτ ha)
    rw [← cvec_eq hc (label_tw cs hτ ha)] at h2
    refine isCVec_unique (label_tw cs hτ ha) h2 ⟨fun i hi j => ?_, fun hp y => ?_⟩
    · obtain ⟨k, rfl⟩ := τ.surjective i
      obtain ⟨l, rfl⟩ := τ.surjective j
      have : a = -simpleRoot k := MSL.tw_inj τ (by rw [hi, map_neg, MSL.tw_simple])
      rw [← MSL.tw_simple, ip_tw h, h1.1 k this l]
      simp only [τ.injective.eq_iff]
    · have hp' : a ∈ positiveRoots cs := by
        rcases ha with ha | ⟨i, rfl⟩
        · exact ha
        · exact absurd (by rw [map_neg, MSL.tw_simple]) (pos_not_nsr hp (τ i))
      obtain ⟨y, rfl⟩ := tw_surj τ y
      rw [ip_tw h, h1.2 hp', hE]
  have hinv : ∀ x y, EF M c (tw τ⁻¹ x) (tw τ⁻¹ y) = EF M c x y := fun x y => by
    have e : ∀ z, tw τ (tw τ⁻¹ z) = z := fun z => by
      ext j; obtain ⟨k, rfl⟩ := τ.surjective j
      rw [MSL.tw_apply]
      obtain ⟨l, rfl⟩ := (τ⁻¹).surjective k
      rw [MSL.tw_apply]; simp
    rw [← hE, e, e]
  have hback : ∀ z : B →₀ ℝ, tw τ⁻¹ (tw τ z) = z := fun z => by
    ext j; obtain ⟨k, rfl⟩ := (τ⁻¹).surjective j
    rw [MSL.tw_apply]
    obtain ⟨l, rfl⟩ := τ.surjective k
    rw [MSL.tw_apply]; simp
  have hτ' : ∀ i j, M (τ⁻¹ i) (τ⁻¹ j) = M i j := fun i j => by rw [← hτ]; simp
  have hcomp : ∀ a b, Compat cs c a b ↔ Compat cs c (tw τ a) (tw τ b) := fun a b =>
    ⟨compat_tw1 cs hτ hE, fun h1 => by have := compat_tw1 cs hτ' hinv h1; rwa [hback, hback] at this⟩
  have hform : ∀ (w : W) (S : Finset (B →₀ ℝ)) (g g' : W), (∀ a ∈ S, IsLabel cs a) → (∀ x, gr cs g' (tw τ x) = tw τ (gr cs g x)) →
      (fc cs c S g).image (Th cs τ w) = fc cs c (S.image (tw τ)) (w * g') := fun w S g g' hS hg => by
    unfold fc
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    change (⟨tw τ a, gr cs w (tw τ (gr cs g (cvec cs c a)))⟩ : CPFVtx B) = ⟨tw τ a, gr cs (w * g') (cvec cs c (tw τ a))⟩
    rw [hcv a (hS a ha), gr_mul, hg]
  refine ⟨hcv, fun a b _ _ _ => hcomp a b, fun w => ?_⟩
  have hinj : Function.Injective (Th cs τ w) := fun v v' e => by
    have e1 : tw τ v.root = tw τ v'.root := congrArg CPFVtx.root e
    have e2 : gr cs w (tw τ v.pt) = gr cs w (tw τ v'.pt) := congrArg CPFVtx.pt e
    have e3 := MSL.tw_inj τ e1; have e4 := MSL.tw_inj τ (gr_inj cs w e2)
    cases v; cases v'; simp only at e3 e4; rw [e3, e4]
  have hmap : ∀ F ∈ cpfD cs c Set.univ, F.image (Th cs τ w) ∈ cpfD cs c Set.univ := fun F hF => by
    obtain ⟨S, g, h1, h2, rfl⟩ := mem_cpfD.1 hF
    obtain ⟨g', hg, _⟩ := hth g
    rw [hform w S g g' (fun a ha => (h1 a ha).1) hg]
    refine mem_cpfD.2 ⟨_, _, fun a ha => ?_, fun a ha b hb hab => ?_, rfl⟩
    · obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨label_tw cs hτ (h1 a0 ha0).1, trivial⟩
    · obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hb
      exact (hcomp a0 b0).1 (h2 a0 ha0 b0 hb0 fun e => hab (congrArg _ e))
  have hsurj : ∀ F ∈ cpfD cs c Set.univ, ∃ F' ∈ cpfD cs c Set.univ, F'.image (Th cs τ w) = F := fun F hF =>
    Finset.surj_on_of_inj_on_of_card_le (s := cpfD cs c Set.univ) (t := cpfD cs c Set.univ) (fun F _ => F.image (Th cs τ w)) (fun F hF => hmap F hF)
      (fun F1 F2 _ _ e => Finset.image_injective hinj e) le_rfl F hF |>.imp fun F' h => ⟨h.1, h.2.symm⟩
  have hiff : ∀ F : Finset (CPFVtx B), F ∈ cpfD cs c Set.univ ↔ F.image (Th cs τ w) ∈ cpfD cs c Set.univ := fun F =>
    ⟨hmap F, fun hF => by obtain ⟨F', h1, h2⟩ := hsurj _ hF; exact Finset.image_injective hinj h2 ▸ h1⟩
  refine ⟨⟨fun v hv => ?_, hinj.injOn, fun v hv => ?_⟩, fun F _ => hiff F, hform w⟩
  · have := hmap _ (vtx_face hv)
    rw [Finset.image_singleton] at this
    exact face_vtx this (Finset.mem_singleton_self _)
  · obtain ⟨F', h1, h2⟩ := hsurj _ (vtx_face hv)
    obtain ⟨v', hv', e⟩ := Finset.mem_image.1 (h2.symm ▸ Finset.mem_singleton_self v)
    exact ⟨v', face_vtx h1 hv', e⟩

end Theta
end REM3

namespace REM3

open F26

/-- The set `-A`. -/
def NegS {B : Type} (A : Set (B →₀ ℝ)) : Set (B →₀ ℝ) := {x | -x ∈ A}

/-- The layers and the slices. -/
def UNIT_SLICE : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (e : Bool),
      (∀ γ ∈ positiveRoots cs, ∃! s : ℕ, W4B.IsLayer χ e γ s) ∧
      (∀ (γ δ : B →₀ ℝ) (s : ℕ), W4B.IsLayer χ e γ s → W4B.IsLayer χ e δ s → γ ≠ δ → E1.formP M γ δ = 0) ∧
      (∀ γ ∈ positiveRoots cs, ∀ s : ℕ, W4B.InSlice χ e γ s ↔ W4B.IsLayer χ (!e) γ s) ∧
      ∀ b ∈ F16.aPos cs, ∃! s : ℕ, s ≤ χ.order + 1 ∧ W4B.InSlice χ e b s

/-- `E` is not symmetric when the Coxeter graph has an edge. -/
def UNIT_ENOTSYM : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    ((∃ i j : B, (coxeterGraph M).Adj i j) → ¬ ∀ x y, E1.Eform (Glue.toF16 χ) e x y = E1.Eform (Glue.toF16 χ) e y x)

/-- Definitions 4.1 and 4.3, the swap of `J` and `J'`, the roots at a point, the old faces. -/
def UNIT_WALLS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    (∀ (i : B) (Ψ : Set (B →₀ ℝ)), G1.IsPlane (cs := cs) Ψ → ¬ G1.IsNonBasic cs Ψ (simpleRoot i)) ∧
    (∀ γ : B →₀ ℝ, IsClosed ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' G2.Wall χ e γ) ∧
      Convex ℝ (G2.Wall χ e γ) ∧ (0 : B →₀ ℝ) ∈ G2.Wall χ e γ ∧ ∀ x ∈ G2.Wall χ e γ, ∀ t : ℝ, 0 ≤ t → t • x ∈ G2.Wall χ e γ) ∧
    (∀ i : B, G2.Wall χ e (simpleRoot i) = {x | E1.formP M (simpleRoot i) x = 0}) ∧
    ((∀ x y, E1.Eform (Glue.toF16 χ) (!e) x y = E1.Eform (Glue.toF16 χ) e y x) ∧
      (∀ S, G4.LamCone χ (!e) S = NegS (G4.LamCone χ e S)) ∧
      (∀ γ, G2.Wall χ (!e) γ = NegS (G2.Wall χ e γ)) ∧
      (∀ N, C1.ON χ (!e) N = NegS (C1.ON χ e N)) ∧
      ∀ N Y, C2.IsPiece χ e N Y → C2.IsPiece χ (!e) N (NegS Y)) ∧
    (∀ (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)), G4.IsCarrier χ e y S →
      G5.Ro χ e y = {γ | γ ∈ positiveRoots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0}) ∧
    (∀ q : B →₀ ℝ, C1.IsCoClosed cs (R0.NQ cs q) ∧
      (∀ (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)), G4.IsCarrier χ e y S →
        (y ∈ C1.ON χ e (R0.NQ cs q) ↔ ∃ γ ∈ R0.NQ cs q, ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0)) ∧
      (∀ S S' : Finset (B →₀ ℝ), S ⊆ S' → (¬ ∃ γ ∈ R0.NQ cs q, ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0) →
        ¬ ∃ γ ∈ R0.NQ cs q, ∀ b ∈ S', E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0) ∧
      ((R0.NQ cs q) = ∅ → ∀ S : Finset (B →₀ ℝ), ¬ ∃ γ ∈ R0.NQ cs q, ∀ b ∈ S, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0) ∧
      ((R0.NQ cs q).Nonempty → (0 : B →₀ ℝ) ∈ C1.ON χ e (R0.NQ cs q)))

/-- Midpoints and half-differences of the atoms of a free face. -/
def UNIT_MID : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    (∀ S : Finset (B →₀ ℝ), R0.IsFree χ e S → ∀ b ∈ S, b ∈ positiveRoots cs ∧ E3A.Flab (Glue.toF16 χ) e b ∈ S ∧
      E3A.Flab (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = b) ∧
    ∀ b ∈ F16.aPos cs, (∀ j : B, χ.colour j = e → b ≠ -simpleRoot j) →
      R1.Mo χ e b = (1 / 2 : ℝ) • ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e), b j • simpleRoot j ∧
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (R1.Mo χ e b) = -R1.Mo χ e b ∧
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (R1.Po χ e b) = R1.Po χ e b ∧
      (∀ j : B, χ.colour j = e → E1.formP M (simpleRoot j) (R1.Po χ e b) = 0) ∧
      R1.Mo χ e b ∈ R0.C0 χ e ∧
      (E3A.Flab (Glue.toF16 χ) e b = b → R1.Mo χ e b = E1.lamP (Glue.toF16 χ) e b ∧ R1.Po χ e b = 0)

section SliceP
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem unitProof_SLICE : UNIT_SLICE := by
  intro B W _ M _ _ cs hirr χ e
  have hu := (LYR.unitProof_LYR B W M cs hirr χ e).2.2.1
  have hu' := (LYR.unitProof_LYR B W M cs hirr χ (!e)).2.2.1
  have hso : ∀ γ ∈ positiveRoots cs, ∀ s, W4B.InSlice χ e γ s ↔ W4B.IsLayer χ (!e) γ s := fun γ hγ s => by
    refine ⟨fun h => ?_, HXW4DAux.slice_of_layer cs χ e γ s⟩
    obtain ⟨t, ht, -⟩ := hu' γ hγ
    have h1 := (W4B.unitProof_W4B B W M cs hirr χ e).1 γ hγ s h
    have h2 := (W4B.unitProof_W4B B W M cs hirr χ e).1 γ hγ t (HXW4DAux.slice_of_layer cs χ e γ t ht)
    have h3 := (hu γ hγ).unique h1 h2
    have a1 := h1.1; have a2 := h2.1
    have : s = t := by omega
    exact this ▸ ht
  refine ⟨hu, fun γ δ s h1 h2 hne => ?_, hso, fun b hb => ?_⟩
  · have h3 : F16.CoxeterMatrix.geometricForm M γ δ = 0 := (W4E.unitProof_W4E B W M cs hirr χ e).2.1 γ δ s h1 h2 hne
    unfold E1.formP
    rw [h3, mul_zero]
  · by_cases hp : b ∈ positiveRoots cs
    · obtain ⟨s, hs, hs'⟩ := hu' b hp
      exact ⟨s, ⟨by have := hs.2.1; omega, (hso b hp s).2 hs⟩, fun t ht => hs' t ((hso b hp t).1 ht.2)⟩
    · obtain hb | ⟨i, rfl⟩ := (F16.mem_aPos cs _).1 hb
      · exact absurd hb hp
      · have key : ∀ s, W4B.InSlice χ e (-simpleRoot i) s → (s = 0 ∧ χ.colour i = !e) ∨ (s = χ.order + 1 ∧ χ.colour i = e) := by
          rintro s (⟨h, j, hj, hij⟩ | ⟨h1, h2, j, hj, hij⟩ | ⟨h, j, hj, hij⟩)
          · exact Or.inl ⟨h, by rw [HXW4DAux.sr_inj (neg_injective hij)]; exact hj⟩
          · exact absurd rfl (HXW4DAux.pos_ne_neg cs (HXW4DAux.mid_pos cs hirr χ e _ s h1 h2 j hj hij) i)
          · exact Or.inr ⟨h, by rw [HXW4DAux.sr_inj (neg_injective hij)]; exact hj⟩
        by_cases hc : χ.colour i = e
        · refine ⟨χ.order + 1, ⟨le_rfl, Or.inr (Or.inr ⟨rfl, i, hc, rfl⟩)⟩, fun t ht => ?_⟩
          rcases key t ht.2 with ⟨-, h⟩ | ⟨h, -⟩
          · rw [hc] at h; cases e <;> simp at h
          · exact h
        · have hc' : χ.colour i = !e := by revert hc; cases χ.colour i <;> cases e <;> simp
          refine ⟨0, ⟨by omega, Or.inl ⟨rfl, i, hc', rfl⟩⟩, fun t ht => ?_⟩
          rcases key t ht.2 with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd h hc

end SliceP

theorem adj_form {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (h : (coxeterGraph M).Adj i j) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≠ 0 := by
  intro h0
  have h1 : M i j ≠ 2 := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
    · exact h
    · rwa [M.symmetric] at h
  have h0 : -Real.cos (Real.pi / M i j) = 0 := (F16.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j).symm.trans h0
  have hz := F16.Glue.coxeterMatrix_ne_zero cs i j
  have hp : (1:ℝ) ≤ M i j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz
  have h2 : Real.cos (Real.pi / M i j) = Real.cos (Real.pi / 2) := by rw [Real.cos_pi_div_two]; linarith
  have hpi := Real.pi_pos
  have h3 := Real.injOn_cos ⟨by positivity, div_le_self hpi.le hp⟩ ⟨by positivity, by linarith⟩ h2
  rw [div_eq_div_iff (by linarith) (by norm_num)] at h3
  have h4 : (M i j : ℝ) = 2 := (mul_left_cancel₀ hpi.ne' h3).symm
  exact h1 (by exact_mod_cast h4)

theorem unitProof_ENOTSYM : UNIT_ENOTSYM := by
  rintro B W _ M _ _ cs χ e ⟨i, j, hij⟩ hs
  have hne : i ≠ j := hij.ne
  have hcol : χ.colour i ≠ χ.colour j := fun h => by
    have h1 := HXE1Aux.G_same (χ := Glue.toF16 χ) hne h
    unfold E1.formP at h1
    exact adj_form cs hij (by
      have h2 : (2:ℝ) * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := h1
      linarith)
  have main : ∀ a b : B, a ≠ b → χ.colour a = e → χ.colour b = !e → E1.formP M (simpleRoot a) (simpleRoot b) = 0 := by
    intro a b hab ha hb
    have h1 := hs (simpleRoot a) (simpleRoot b)
    have h2 : E1.Eform (Glue.toF16 χ) e (simpleRoot b) (simpleRoot a) = 0 := by
      exact ((E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.1 b (simpleRoot a) hb).trans (Finsupp.single_eq_of_ne hab.symm)
    have h3 := (E1.unitProof_E1 B W M cs (Glue.toF16 χ) e).2.2.1 (simpleRoot a) (simpleRoot b)
    rw [← h3, h1, h2]; ring
  have hz : E1.formP M (simpleRoot i) (simpleRoot j) = 0 := by
    by_cases hi : χ.colour i = e
    · exact main i j hne hi (by revert hcol hi; cases χ.colour i <;> cases χ.colour j <;> cases e <;> simp)
    · rw [HXE1Aux.fsymm]
      exact main j i hne.symm (by revert hcol hi; cases χ.colour i <;> cases χ.colour j <;> cases e <;> simp)
        (by revert hi; cases χ.colour i <;> cases e <;> simp)
  unfold E1.formP at hz
  exact adj_form cs hij (by
    have h2 : (2:ℝ) * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := hz
    linarith)

section WallsP
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

theorem simple_not_nb [Finite W] (cs : CoxeterSystem M W) (i : B) (Ψ : Set (B →₀ ℝ)) : ¬ G1.IsNonBasic cs Ψ (simpleRoot i) := by
  rintro ⟨h1, h2, h3⟩
  refine h3 ⟨h1, h2, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  have hco : ∀ k, (simpleRoot i : B →₀ ℝ) k = ∑ β ∈ T, c β * β k := fun k => by
    conv_lhs => rw [hsum]
    rw [Finsupp.finsetSum_apply]; rfl
  have hii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  obtain ⟨β, hβ, hpos⟩ : ∃ β ∈ T, 0 < c β * β i := by
    by_contra h
    push_neg at h
    have := Finset.sum_nonpos h
    rw [← hco, hii] at this; linarith
  have hb := hT β hβ
  have hc : 0 < c β := lt_of_le_of_ne hb.2.2.2 fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hz : ∀ k, k ≠ i → β k = 0 := fun k hk => by
    have h0 : (simpleRoot i : B →₀ ℝ) k = 0 := Finsupp.single_eq_of_ne hk
    rw [hco] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun δ hδ => mul_nonneg (hT δ hδ).2.2.2 ((hT δ hδ).2.1.2 k)).1 h0 β hβ
    exact (mul_eq_zero.1 this).resolve_left hc.ne'
  have hβe : β = β i • simpleRoot i := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [simpleRoot]
    · rw [hz k hk]; simp [simpleRoot, Finsupp.single_eq_of_ne hk]
  have h4 := HXG2Aux.form_root cs hb.2.1.1
  have h5 := HXG2Aux.form_root cs h2.1
  rw [hβe, HXG2Aux.formP_smul, h5] at h4
  have h6 : 0 ≤ β i := hb.2.1.2 i
  have h7 : β i = 1 := by nlinarith
  exact hb.2.2.1 (by rw [hβe, h7, one_smul])

theorem fneg (x y : B →₀ ℝ) : E1.formP M x (-y) = -E1.formP M x y := by unfold E1.formP; rw [map_neg]; ring

theorem isFirst_unique [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) {Ψ : Set (B →₀ ℝ)} (hΨ : G1.IsPlane (cs := cs) Ψ)
    {γ : B →₀ ℝ} (hγ : G1.IsNonBasic cs Ψ γ) {b b' : B →₀ ℝ} (h : G2.IsFirst χ e Ψ b) (h' : G2.IsFirst χ (!e) Ψ b') :
    b ≠ b' ∧ ∃ a a' : ℝ, 0 < a ∧ 0 < a' ∧ γ = a • b + a' • b' := by
  obtain ⟨β₁, β₂, hne, hb, hE1, hE2, -⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨γ, hγ⟩
  have e1 : b = β₁ := by
    obtain ⟨h1, d, h2, h3, h4⟩ := h
    rcases (hb b).1 h1 with rfl | rfl
    · rfl
    · rcases (hb d).1 h2 with rfl | rfl
      · linarith
      · exact absurd rfl h3
  have e2 : b' = β₂ := by
    obtain ⟨h1, d, h2, h3, h4⟩ := h'
    rw [HXE1Aux.Eswap, Bool.not_not] at h4
    rcases (hb b').1 h1 with rfl | rfl
    · rcases (hb d).1 h2 with rfl | rfl
      · exact absurd rfl h3
      · linarith
    · rfl
  subst e1; subst e2
  have k1 : G1.IsBasic cs Ψ b := h.1
  have k2 : G1.IsBasic cs Ψ b' := h'.1
  obtain ⟨a, a', ha, ha', h3⟩ := HXG2Aux.rank2 hΨ hγ k1 k2 hne.symm
  obtain ⟨c', c, hc', hc, h4⟩ := HXG2Aux.rank2 hΨ hγ k2 k1 hne
  refine ⟨hne, a, a', ha, ?_, h3⟩
  have h5 : (a - c) • b + (a' - c') • b' = 0 := by
    have : a • b + a' • b' - (c' • b' + c • b) = 0 := by rw [← h3, ← h4, sub_self]
    rw [← this, sub_smul, sub_smul]; abel
  have := (HXC1hAux.indep (cs := cs) k1.2.1.1 k1.2.1.2 k2.2.1.1 k2.2.1.2 hne h5).2
  linarith

theorem wall_swap1 [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (γ x : B →₀ ℝ) (hx : -x ∈ G2.Wall χ e γ) :
    x ∈ G2.Wall χ (!e) γ := by
  have h0 : E1.formP M γ x = 0 := by have := hx.1; rw [fneg] at this; linarith
  refine ⟨h0, fun Ψ hΨ hγ b' hb' => ?_⟩
  obtain ⟨β₁, β₂, hne, hb, hE1, hE2, -⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨γ, hγ⟩
  have hf : G2.IsFirst χ e Ψ β₁ := ⟨(hb _).2 (Or.inl rfl), β₂, (hb _).2 (Or.inr rfl), hne.symm, hE1⟩
  obtain ⟨-, a, a', ha, ha', h3⟩ := isFirst_unique χ e hΨ hγ hf hb'
  have h4 := hx.2 Ψ hΨ hγ β₁ hf
  rw [fneg] at h4
  rw [h3, HXG2Aux.formP_comb] at h0
  by_contra h5
  push_neg at h5
  nlinarith [mul_pos ha' h5, mul_nonneg ha.le (by linarith : 0 ≤ E1.formP M β₁ x)]

theorem wall_swap [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) : G2.Wall χ (!e) γ = NegS (G2.Wall χ e γ) := by
  ext x
  refine ⟨fun h => ?_, wall_swap1 χ e γ x⟩
  have := wall_swap1 χ (!e) γ (-x) (by rwa [neg_neg])
  rwa [Bool.not_not] at this

theorem on_swap [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) : C1.ON χ (!e) N = NegS (C1.ON χ e N) := by
  ext x
  simp only [C1.ON, wall_swap, Set.mem_iUnion, NegS, Set.mem_setOf_eq]

theorem unitProof_WALLS : UNIT_WALLS := by
  intro B W _ M _ _ cs χ e
  have hwz : ∀ (e : Bool) (γ : B →₀ ℝ), (0 : B →₀ ℝ) ∈ G2.Wall χ e γ := fun e γ =>
    ⟨by unfold E1.formP; simp, fun _ _ _ _ _ => by unfold E1.formP; simp⟩
  refine ⟨fun i Ψ _ => simple_not_nb cs i Ψ, fun γ => ⟨HXC1oAux.wall_closed χ e γ, ?_, hwz e γ, ?_⟩, fun i => ?_,
    ⟨fun x y => ?_, fun S => ?_, wall_swap χ e, on_swap χ e, fun N Y hY => ?_⟩, fun y S hS => ?_, fun q => ⟨HXH4Aux.nq_coclosed χ e q, fun y S hS => ?_, ?_, ?_, ?_⟩⟩
  · intro x hx y hy a b ha hb hab
    have hl : ∀ β : B →₀ ℝ, E1.formP M β (a • x + b • y) = a * E1.formP M β x + b * E1.formP M β y := fun β => by
      rw [HXR1Aux.formP_add_right, HXR1Aux.formP_smul_right, HXR1Aux.formP_smul_right]
    refine ⟨by rw [hl, hx.1, hy.1]; ring, fun Ψ hΨ h1 β h2 => ?_⟩
    rw [hl]
    nlinarith [mul_nonneg ha (neg_nonneg.2 (hx.2 Ψ hΨ h1 β h2)), mul_nonneg hb (neg_nonneg.2 (hy.2 Ψ hΨ h1 β h2))]
  · intro x hx t ht
    refine ⟨by rw [HXR1Aux.formP_smul_right, hx.1, mul_zero], fun Ψ hΨ h1 β h2 => ?_⟩
    rw [HXR1Aux.formP_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hx.2 Ψ hΨ h1 β h2)
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun Ψ _ h1 => absurd h1 (simple_not_nb cs i Ψ)⟩⟩
  · have h := HXE1Aux.Eswap (cs := cs) (χ := Glue.toF16 χ) (!e) x y
    rwa [Bool.not_not] at h
  · ext y
    simp only [G4.LamCone, NegS, Set.mem_setOf_eq]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    simp only [HXE1Aux.lamP_not, smul_neg, Finset.sum_neg_distrib]
    exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [← h, neg_neg]⟩
  · obtain ⟨x, hx, rfl⟩ := hY
    refine ⟨-x, fun h => hx (by rw [on_swap] at h; simpa [NegS] using h), ?_⟩
    have himg : (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ (!e) N)ᶜ = Homeomorph.neg (B → ℝ) '' ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) := by
      rw [Set.image_image, on_swap]
      ext f
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨-z, hz, by ext k; simp⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨-z, by simpa [NegS] using hz, by ext k; simp⟩
    have hx' : (x : B → ℝ) ∈ (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ := ⟨x, hx, rfl⟩
    have hh := (Homeomorph.neg (B → ℝ)).image_connectedComponentIn hx'
    have e1 : ((-x : B →₀ ℝ) : B → ℝ) = Homeomorph.neg (B → ℝ) (x : B → ℝ) := by ext k; simp
    ext y
    simp only [NegS, Set.mem_setOf_eq]
    rw [himg, e1, ← hh]
    constructor
    · intro h; exact ⟨_, h, by ext k; simp⟩
    · rintro ⟨z, hz, hzy⟩
      have : ((-y : B →₀ ℝ) : B → ℝ) = z := by ext k; have := congrFun hzy k; simp at this ⊢; linarith
      rwa [this]
  · ext γ
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (((G4.unitProof_G4 B W M cs χ e γ h1).1 y S hS).2 h2).2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((G4.unitProof_G4 B W M cs χ e γ h1).1 y S hS).1 ⟨h1.1, h2⟩⟩
  · unfold C1.ON
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨γ, h, h2⟩; exact ⟨γ, h, (((G4.unitProof_G4 B W M cs χ e γ h.1).1 y S hS).2 h2).2⟩
    · rintro ⟨γ, h, h2⟩; exact ⟨γ, h, ((G4.unitProof_G4 B W M cs χ e γ h.1).1 y S hS).1 ⟨h.1.1, h2⟩⟩
  · rintro S S' hs h ⟨γ, h1, h2⟩; exact h ⟨γ, h1, fun b hb => h2 b (hs hb)⟩
  · rintro h S ⟨γ, h1, -⟩; rw [h] at h1; exact h1
  · rintro ⟨γ, h⟩; exact Set.mem_iUnion₂.2 ⟨γ, h, hwz e γ⟩

end WallsP

section MidP
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem lam_cK (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) :
    E1.lamP (Glue.toF16 χ) e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) x) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (E1.lamP (Glue.toF16 χ) e x) := by
  have h := HXE1Aux.lam_cJ (cs := cs) (χ := Glue.toF16 χ) (!e) x
  rw [HXE1Aux.lamP_not, HXE1Aux.lamP_not, Bool.not_not, map_neg, neg_neg] at h
  have h2 := congrArg Neg.neg h
  rw [neg_neg] at h2
  exact h2

theorem c_sq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, Glue.prod_mul_self, map_one]; rfl

theorem cJo (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (l : B) (hl : χ.colour l = !e) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) l = y l := HXE1Aux.cJ_coord_other (χ := Glue.toF16 χ) e y l hl

theorem cJs (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (k : B) (hk : χ.colour k = e) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) k = y k - E1.formP M (simpleRoot k) y :=
  HXE1Aux.cJ_coord_same (χ := Glue.toF16 χ) e y k hk

theorem pair_lamJ (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) (j : B) (hj : χ.colour j = e) :
    E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e x) = x j := by
  rw [HXE1Aux.fsymm, HXE1Aux.lamPair, Finset.sum_eq_single j]
  · have hj' : (Glue.toF16 χ).colour j = e := hj
    rw [if_pos hj']; simp [simpleRoot]
  · intro k _ hk; simp [simpleRoot, Finsupp.single_eq_of_ne hk]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem unitProof_MID : UNIT_MID := by
  intro B W _ M _ _ cs χ e
  have hinv := fun b hb => HXW4DAux.flab_invol cs χ e b hb
  constructor
  · rintro S ⟨hS, hF, hn⟩ b hb
    obtain ⟨hsub, hcom⟩ : S ⊆ F16.aPos cs ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat (Glue.toF16 χ) a b := by
      unfold F16.gammaC at hS; have h := (@Finset.mem_filter _ _ (_) _ _).1 hS; exact ⟨Finset.mem_powerset.1 h.1, h.2⟩
    have hFb : E3A.Flab (Glue.toF16 χ) e b ∈ S := by
      have : E3A.Flab (Glue.toF16 χ) e b ∈ (S : Set (B →₀ ℝ)) := hF ▸ Set.mem_image_of_mem _ hb
      exact this
    refine ⟨?_, hFb, hinv b (hsub hb)⟩
    obtain h | ⟨i, rfl⟩ := (F16.mem_aPos cs _).1 (hsub hb)
    · exact h
    · exfalso
      by_cases hc : χ.colour i = e
      · exact hn i hc hb
      · have hc' : χ.colour i = !e := by revert hc; cases χ.colour i <;> cases e <;> simp
        have hv : E3A.Flab (Glue.toF16 χ) e (-F16.simpleRoot i) = simpleRoot i := by
          have hv0 : E3A.Flab (Glue.toF16 χ) e (-F16.simpleRoot i) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (-simpleRoot i) := HXW4DAux.flab_move cs χ e _ fun j hj h => hc (by rw [HXW4DAux.sr_inj (neg_injective h)]; exact hj)
          rw [hv0]
          ext k
          by_cases hk : χ.colour k = !e
          · rw [cJs cs χ (!e) _ k hk, fneg]
            by_cases hki : k = i
            · subst hki; rw [show E1.formP M (simpleRoot k) (simpleRoot k) = 2 from HXE1Aux.G_self k]; simp [simpleRoot]; norm_num
            · rw [show E1.formP M (simpleRoot k) (simpleRoot i) = 0 from HXE1Aux.G_same (χ := Glue.toF16 χ) hki (hk.trans hc'.symm)]; simp [simpleRoot, Finsupp.single_eq_of_ne hki]
          · have hk' : χ.colour k = !(!e) := by revert hk; cases χ.colour k <;> cases e <;> simp
            have hki : k ≠ i := fun h => hk (h ▸ hc')
            rw [cJo cs χ (!e) _ k hk']; simp [simpleRoot, Finsupp.single_eq_of_ne hki]
        rw [hv] at hFb
        have hne : (-simpleRoot i : B →₀ ℝ) ≠ simpleRoot i := fun h => by
          have := DFunLike.congr_fun h i; simp [simpleRoot] at this; norm_num at this
        have h1 := ((E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).1.2.2.2 i (simpleRoot i) (hsub hFb) hne.symm).1 (hcom _ hb _ hFb hne)
        simp [simpleRoot] at h1
  · intro b hb hn
    set l := E1.lamP (Glue.toF16 χ) e b with hl
    have hFl : E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) l := by
      rw [HXW4DAux.flab_move cs χ e b hn]; exact lam_cK cs χ e b
    have hM : R1.Mo χ e b = (1 / 2 : ℝ) • (l - F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) l) := by
      unfold R1.Mo; rw [hFl, ← sub_eq_add_neg]
    have hP : R1.Po χ e b = (1 / 2 : ℝ) • (l + F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) l) := by
      unfold R1.Po; rw [hFl, sub_neg_eq_add]
    have hPe : F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (R1.Po χ e b) = R1.Po χ e b := by
      rw [hP, map_smul, map_add, c_sq, add_comm]
    have hMs : R1.Mo χ e b = (1 / 2 : ℝ) • ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e), b j • simpleRoot j := by
      rw [hM]
      congr 1
      ext k
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
      by_cases hk : χ.colour k = e
      · rw [cJs cs χ e _ k hk, hl, pair_lamJ cs χ e b k hk, Finset.sum_eq_single k]
        · simp [simpleRoot]
        · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
        · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) h
      · have hk' : χ.colour k = !e := by revert hk; cases χ.colour k <;> cases e <;> simp
        rw [cJo cs χ e _ k hk', sub_self]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        have hjk : k ≠ j := fun h => hk (h ▸ (Finset.mem_filter.1 hj).2)
        simp [simpleRoot, Finsupp.single_eq_of_ne hjk]
    refine ⟨hMs, ?_, hPe, fun j hj => ?_, ?_, fun hF => ?_⟩
    · rw [hM, map_smul, map_sub, c_sq, ← smul_neg, neg_sub]
    · have := cJs cs χ e (R1.Po χ e b) j hj
      have h2 := DFunLike.congr_fun hPe j
      have h3 := this.symm.trans h2
      linarith
    · refine ⟨fun j => if χ.colour j = e then (1 / 2 : ℝ) * b j else 0, fun j => ?_, ?_⟩
      · dsimp only
        split_ifs with hj
        · have := HXE3AAux.coeff_nonneg (cs := cs) j hb (hn j hj); positivity
        · exact le_rfl
      · rw [hMs, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [if_pos (Finset.mem_filter.1 hj).2, mul_smul]
    · unfold R1.Mo R1.Po
      rw [hF]
      exact ⟨by rw [← two_smul ℝ, smul_smul]; norm_num; rfl, by rw [sub_self, smul_zero]⟩

end MidP
end REM3

namespace REM3

open F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Definition 1.5: the face `[S, g]` as the set of its vertices `(b, g λ_b)`, `b ∈ S`. -/
noncomputable def PFace (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (g : W) : Finset (CPFVtx B) :=
  S.image fun b => ⟨b, CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b)⟩

/-- Definition 1.5: the map `F` on the vertices `(b, y)`; `J` is the colour class `e`. -/
noncomputable def PF (χ : Bicolouring cs) (e : Bool) (z : CPFVtx B) : CPFVtx B :=
  if ∃ j, χ.colour j = e ∧ z.root = -simpleRoot j then z else ⟨E3A.Flab χ e z.root, -z.pt⟩

/-- The map `F ∘ w`. -/
noncomputable def PFw (χ : Bicolouring cs) (e : Bool) (w : W) (z : CPFVtx B) : CPFVtx B := PF χ e (act cs w z)

/-- The face `[S, g]` is kept by `F ∘ w`. -/
def Kept (χ : Bicolouring cs) (e : Bool) (w : W) (F : Finset (CPFVtx B)) : Prop := F.image (PFw χ e w) = F

/-- The coset `g W_{I \ {j}}`. -/
def Cos (cs : CoxeterSystem M W) (j : B) (g : W) : Set W := {x | g⁻¹ * x ∈ parabolic cs {j}ᶜ}

end Defs

/-- Display (1.1) and the text around it. -/
def UNIT_KEEP : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    ∀ S ∈ gammaC χ, ∀ g w : W,
      (Kept χ e w (PFace χ e S g) ↔ S.image (E3A.Flab χ e) = S ∧
        (∀ b ∈ S, (∀ j, χ.colour j = e → b ≠ -simpleRoot j) →
          CoxeterSystem.geometricRepresentation cs (w * g) (E1.lamP χ e b) =
            -CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e (E3A.Flab χ e b))) ∧
        ∀ j, χ.colour j = e → -simpleRoot j ∈ S →
          CoxeterSystem.geometricRepresentation cs (w * g) (TWM.fundW M j) = CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)) ∧
      (Kept χ e w (PFace χ e S g) → ∀ z ∈ PFace χ e S g, PFw χ e w z ∈ PFace χ e S g ∧ PFw χ e w (PFw χ e w z) = z ∧
        (PFw χ e w z).root = E3A.Flab χ e z.root)

/-- The case `w = 1`. -/
def UNIT_W1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    (∀ S ∈ gammaC χ, ∀ g : W, Kept χ e 1 (PFace χ e S g) ↔ ∀ b ∈ S, ∃ j, χ.colour j = e ∧ b = -simpleRoot j) ∧
    (∀ j, χ.colour j = e → E1.lamP χ e (-simpleRoot j) = -TWM.fundW M j) ∧
    (∀ S ∈ gammaC χ, ∀ g : W, Kept χ e 1 (PFace χ e S g) → ∀ z ∈ PFace χ e S g, PFw χ e 1 z = z) ∧
    ∃ φ : CPFVtx B → Set W,
      (∀ j, χ.colour j = e → ∀ g : W, φ ⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ = Cos cs j g) ∧
      Set.BijOn (fun F : Finset (CPFVtx B) => φ '' (F : Set (CPFVtx B)))
        {F | ∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F}
        {C | ∃ A : Set B, (∀ j ∈ A, χ.colour j = e) ∧ ∃ g : W, C = (fun j => Cos cs j g) '' A} ∧
      (∀ F ∈ {F | ∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F},
        ∀ F' ∈ {F | ∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F},
        (F ⊆ F' ↔ φ '' (F : Set (CPFVtx B)) ⊆ φ '' (F' : Set (CPFVtx B)))) ∧
      ∀ F ∈ {F | ∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F},
        ∃ F' ∈ {F | ∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F},
          F ⊆ F' ∧ F'.card = (Finset.univ.filter fun j => χ.colour j = e).card

section Keep
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)

local notation "σ" => CoxeterSystem.geometricRepresentation cs

omit [Fintype B] [Group W] [Finite W] in
theorem vtx_ext {a b : CPFVtx B} (h1 : a.root = b.root) (h2 : a.pt = b.pt) : a = b := by
  cases a; cases b; simp only at h1 h2; rw [h1, h2]

theorem gam {S : Finset (B →₀ ℝ)} (h : S ∈ gammaC χ) : S ⊆ aPos cs ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compat χ a b := by
  unfold gammaC at h; have h := (@Finset.mem_filter _ _ (_) _ _).1 h; exact ⟨Finset.mem_powerset.1 h.1, h.2⟩

theorem gam_mk {S : Finset (B →₀ ℝ)} (h : S ⊆ aPos cs) (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compat χ a b) : S ∈ gammaC χ := by
  unfold gammaC; exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_powerset.2 h, h2⟩

theorem lam_inj : Function.Injective (E1.lamP χ e) := fun x y h => by
  ext k
  have h1 : ∀ z : B →₀ ℝ, E1.formP M (E1.lamP χ e z) (simpleRoot k) = if χ.colour k = e then z k else -z k := fun z => by
    rw [HXE1Aux.lamPair, Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  have h2 := h1 x
  rw [h, h1 y] at h2
  split_ifs at h2 <;> linarith

theorem lam_neg (x : B →₀ ℝ) : E1.lamP χ e (-x) = -E1.lamP χ e x := by
  have := (HXF2AAux.lamL χ e).map_neg x
  exact this

theorem flab_J {b : B →₀ ℝ} (h : ∃ j, χ.colour j = e ∧ b = -simpleRoot j) : E3A.Flab χ e b = b := by
  unfold E3A.Flab; exact ite_eq_left h

theorem pt_neg (z : CPFVtx B) (h : ¬ ∃ j, χ.colour j = e ∧ z.root = -simpleRoot j) (w : W) :
    PFw χ e w z = ⟨E3A.Flab χ e z.root, -σ w z.pt⟩ := by unfold PFw PF; exact ite_eq_right h

theorem pt_fix (z : CPFVtx B) (h : ∃ j, χ.colour j = e ∧ z.root = -simpleRoot j) (w : W) :
    PFw χ e w z = ⟨z.root, σ w z.pt⟩ := by unfold PFw PF; exact ite_eq_left h

theorem pfw_root (z : CPFVtx B) (w : W) : (PFw χ e w z).root = E3A.Flab χ e z.root := by
  by_cases h : ∃ j, χ.colour j = e ∧ z.root = -simpleRoot j
  · rw [pt_fix χ e z h, flab_J χ e h]
  · rw [pt_neg χ e z h]

theorem mem_pface {S : Finset (B →₀ ℝ)} {g : W} {z : CPFVtx B} : z ∈ PFace χ e S g ↔ z.root ∈ S ∧ z.pt = σ g (E1.lamP χ e z.root) := by
  unfold PFace
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨hb, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨z.root, h1, by cases z; simp only at h2 ⊢; rw [h2]⟩

theorem mulA (a b : W) (x : B →₀ ℝ) : σ (a * b) x = σ a (σ b x) := by rw [map_mul]; rfl

theorem gr_inj1 (g : W) {x y : B →₀ ℝ} (h : σ g x = σ g y) : x = y := by
  have := congrArg (σ g⁻¹) h
  rw [← mulA, ← mulA, inv_mul_cancel, map_one] at this
  exact this

theorem root_ne_zero_of {b : B →₀ ℝ} (h : b ∈ positiveRoots cs) (h' : -b ∈ positiveRoots cs) : False := by
  refine F16.Glue.root_ne_zero cs h.1 (Finsupp.ext fun k => ?_)
  have h1 := h.2 k; have h2 := h'.2 k
  rw [Finsupp.neg_apply] at h2
  exact le_antisymm (by linarith : b k ≤ 0) h1

theorem flab_inv {b : B →₀ ℝ} (hb : b ∈ aPos cs) : E3A.Flab χ e (E3A.Flab χ e b) = b :=
  HXW4DAux.flab_invol cs ⟨χ.colour, χ.comm⟩ e b hb

theorem unitProof_KEEP : UNIT_KEEP := by
  intro B W _ M _ _ cs χ e S hS g w
  obtain ⟨hs, hc⟩ := gam χ hS
  have hJ : ∀ j, χ.colour j = e → E1.lamP χ e (-simpleRoot j) = -TWM.fundW M j := fun j hj => HXW3Aux.lam_negJ (cs := cs) (χ := χ) e j hj
  have fwd : Kept χ e w (PFace χ e S g) → ∀ b ∈ S, PFw χ e w ⟨b, CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b)⟩ ∈ PFace χ e S g := fun h b hb => by
    have : PFw χ e w ⟨b, CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b)⟩ ∈ (PFace χ e S g).image (PFw χ e w) :=
      Finset.mem_image_of_mem _ ((mem_pface χ e).2 ⟨hb, rfl⟩)
    rwa [show (PFace χ e S g).image (PFw χ e w) = PFace χ e S g from h] at this
  have hback : S.image (E3A.Flab χ e) = S → (∀ b ∈ S, PFw χ e w ⟨b, CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b)⟩ ∈ PFace χ e S g) → Kept χ e w (PFace χ e S g) := fun h1 h2 => by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      have hy' := (mem_pface χ e).1 hy
      have := h2 y.root hy'.1
      rw [← hy'.2] at this; exact this
    · intro hz
      have hz' := (mem_pface χ e).1 hz
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.1 (h1.symm ▸ hz'.1 : z.root ∈ S.image (E3A.Flab χ e))
      refine Finset.mem_image.2 ⟨⟨b, CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b)⟩, (mem_pface χ e).2 ⟨hb, rfl⟩, ?_⟩
      have h3 := (mem_pface χ e).1 (h2 b hb)
      have h4 : (PFw χ e w ⟨b, CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b)⟩).root = z.root := by rw [pfw_root]; exact hbz
      have h5 := h3.2
      rw [h4, ← hz'.2] at h5
      exact vtx_ext h4 h5
  have himg : Kept χ e w (PFace χ e S g) → S.image (E3A.Flab χ e) = S := fun h => by
    have hsub : S.image (E3A.Flab χ e) ⊆ S := fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      have := ((mem_pface χ e).1 (fwd h a ha)).1
      rwa [pfw_root] at this
    refine Finset.Subset.antisymm hsub fun b hb => Finset.mem_image.2 ⟨E3A.Flab χ e b, hsub (Finset.mem_image_of_mem _ hb), flab_inv χ e (hs hb)⟩
  constructor
  · constructor
    · intro h
      refine ⟨himg h, fun b hb hn => ?_, fun j hj hjS => ?_⟩
      · have h1 := ((mem_pface χ e).1 (fwd h b hb)).2
        rw [pt_neg χ e _ (by rintro ⟨j, hj, h⟩; exact hn j hj h)] at h1
        rw [mulA, ← h1, neg_neg]
      · have h1 := ((mem_pface χ e).1 (fwd h _ hjS)).2
        rw [pt_fix χ e _ ⟨j, hj, rfl⟩] at h1
        simp only [hJ j hj, map_neg] at h1
        rw [mulA]; exact neg_injective h1
    · rintro ⟨h1, h2, h3⟩
      refine hback h1 fun b hb => ?_
      have hFb : E3A.Flab χ e b ∈ S := h1 ▸ Finset.mem_image_of_mem _ hb
      by_cases h : ∃ j, χ.colour j = e ∧ b = -simpleRoot j
      · obtain ⟨j, hj, rfl⟩ := h
        rw [pt_fix χ e _ ⟨j, hj, rfl⟩]
        refine (mem_pface χ e).2 ⟨hb, ?_⟩
        simp only [hJ j hj, map_neg]
        rw [← mulA, h3 j hj hb]
      · rw [pt_neg χ e _ h]
        refine (mem_pface χ e).2 ⟨hFb, ?_⟩
        change -CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b)) = _
        rw [← mulA, h2 b hb fun j hj hh => h ⟨j, hj, hh⟩, neg_neg]
  · intro h z hz
    have hz' := (mem_pface χ e).1 hz
    have hkey : ∀ y ∈ PFace χ e S g, PFw χ e w y ∈ PFace χ e S g := fun y hy => by
      have : PFw χ e w y ∈ (PFace χ e S g).image (PFw χ e w) := Finset.mem_image_of_mem _ hy
      rwa [show (PFace χ e S g).image (PFw χ e w) = PFace χ e S g from h] at this
    refine ⟨hkey z hz, ?_, pfw_root χ e z w⟩
    have h2 := (mem_pface χ e).1 (hkey _ (hkey z hz))
    have hr : (PFw χ e w (PFw χ e w z)).root = z.root := by rw [pfw_root, pfw_root]; exact flab_inv χ e (hs hz'.1)
    exact vtx_ext hr (by rw [h2.2, hr, hz'.2])

end Keep

section One
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)

local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem neg_compat {i j : B} (h : i ≠ j) : Compat χ (-simpleRoot i) (-simpleRoot j) := by
  refine ((E3A.unitProof_E3A B W M cs χ true).1.2.2.2 i _ ((mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩)) fun h2 => h (HXW4DAux.sr_inj (neg_injective h2)).symm).2 ?_
  simp [simpleRoot, Finsupp.single_eq_of_ne h]

theorem not_both {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) (i : B) (h1 : -simpleRoot i ∈ S) (h2 : simpleRoot i ∈ S) : False := by
  obtain ⟨hs, hc⟩ := gam χ hS
  have hne : (-simpleRoot i : B →₀ ℝ) ≠ simpleRoot i := fun h => by
    have := DFunLike.congr_fun h i; simp [simpleRoot] at this; norm_num at this
  have h3 := ((E3A.unitProof_E3A B W M cs χ true).1.2.2.2 i (simpleRoot i) (hs h2) hne.symm).1 (hc _ h1 _ h2 hne)
  simp [simpleRoot] at h3

include χ in
theorem om_pair (i j : B) : CoxeterMatrix.geometricForm M (simpleRoot j) ((2 : ℝ) • TWM.fundW M i) = if j = i then 1 else 0 := by
  have h := (E1.unitProof_E1 B W M cs χ true)
  rw [map_smul, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl]; exact h.1 j
  · rw [ite_eq_right hji]; exact h.2.1 i j hji

include χ in
theorem stab_om (w : W) (i : B) : σ w (TWM.fundW M i) = TWM.fundW M i ↔ w ∈ parabolic cs {i}ᶜ := by
  have hh := (F51.Coweight.stab_coweight cs (fun i => (2 : ℝ) • TWM.fundW M i) (fun i j => om_pair χ i j) i).1 w
  rw [← hh]
  change _ ↔ CoxeterSystem.geometricRepresentation cs w ((2 : ℝ) • TWM.fundW M i) = (2 : ℝ) • TWM.fundW M i
  rw [map_smul]
  exact ⟨fun h => by rw [h], fun h => smul_right_injective _ (two_ne_zero) h⟩

include χ in
theorem om_eq_iff (i : B) (g g' : W) : σ g (TWM.fundW M i) = σ g' (TWM.fundW M i) ↔ Cos cs i g = Cos cs i g' := by
  have h1 : σ g (TWM.fundW M i) = σ g' (TWM.fundW M i) ↔ g⁻¹ * g' ∈ parabolic cs {i}ᶜ := by
    rw [← stab_om χ, mulA]
    constructor
    · intro h; rw [← h, ← mulA, inv_mul_cancel, map_one]; rfl
    · intro h
      have := congrArg (σ g) h
      rw [← mulA, mul_inv_cancel, map_one] at this
      exact this.symm
  rw [h1]
  constructor
  · intro h; ext x
    simp only [Cos, Set.mem_ofPred_eq]
    constructor
    · intro hx; have := mul_mem (inv_mem h) hx; rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    · intro hx; have := mul_mem h hx; rwa [mul_assoc, mul_inv_cancel_left] at this
  · intro h
    have : g' ∈ Cos cs i g' := by simp [Cos, one_mem]
    rw [← h] at this; exact this

include χ in
theorem cos_node {i j : B} {g g' : W} (h : Cos cs i g = Cos cs j g') : i = j := by
  by_contra hne
  have hg : g ∈ Cos cs i g := by simp [Cos, one_mem]
  rw [h] at hg
  have hgj : g * cs.simple j ∈ Cos cs i g := by
    change g⁻¹ * (g * cs.simple j) ∈ parabolic cs {i}ᶜ
    rw [inv_mul_cancel_left]
    exact Subgroup.subset_closure ⟨j, fun h => hne h.symm, rfl⟩
  rw [h] at hgj
  have hs : cs.simple j ∈ parabolic cs {j}ᶜ := by
    have := mul_mem (inv_mem (show g'⁻¹ * g ∈ parabolic cs {j}ᶜ from hg)) (show g'⁻¹ * (g * cs.simple j) ∈ parabolic cs {j}ᶜ from hgj)
    have e1 : (g'⁻¹ * g)⁻¹ * (g'⁻¹ * (g * cs.simple j)) = cs.simple j := by group
    rwa [e1] at this
  have h1 := (stab_om χ (cs.simple j) j).2 hs
  have h2 := F16.Glue.geometricRepresentation_simple_apply cs j (TWM.fundW M j)
  rw [h1] at h2
  have h3 : (2 * CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M j)) = 1 := (E1.unitProof_E1 B W M cs χ true).1 j
  have h4 := DFunLike.congr_fun h2 j
  rw [Finsupp.sub_apply, Finsupp.smul_apply, show (simpleRoot j : B →₀ ℝ) j = 1 from Finsupp.single_eq_same, smul_eq_mul, mul_one] at h4
  linarith

theorem unitProof_W1 : UNIT_W1 := by
  intro B W _ M _ _ cs χ e
  have hJ : ∀ j, χ.colour j = e → E1.lamP χ e (-simpleRoot j) = -TWM.fundW M j := fun j hj => HXW3Aux.lam_negJ (cs := cs) (χ := χ) e j hj
  have one : ∀ x, CoxeterSystem.geometricRepresentation cs 1 x = x := fun x => by rw [map_one]; rfl
  have part1 : ∀ S ∈ gammaC χ, ∀ g : W, Kept χ e 1 (PFace χ e S g) ↔ ∀ b ∈ S, ∃ j, χ.colour j = e ∧ b = -simpleRoot j := by
    intro S hS g
    obtain ⟨hs, hc⟩ := gam χ hS
    rw [(unitProof_KEEP B W M cs χ e S hS g 1).1]
    constructor
    · rintro ⟨h1, h2, h3⟩ b hb
      by_contra hn
      have h4 := h2 b hb fun j hj h => hn ⟨j, hj, h⟩
      have hFb : E3A.Flab χ e b ∈ S := h1 ▸ Finset.mem_image_of_mem _ hb
      rw [one_mul, ← map_neg, ← lam_neg] at h4
      have h5 : b = -E3A.Flab χ e b := lam_inj χ e (gr_inj1 g h4)
      have h6 : -b ∈ S := by rw [h5, neg_neg]; exact hFb
      rcases (mem_aPos cs b).1 (hs hb) with hp | ⟨i, rfl⟩
      · rcases (mem_aPos cs (-b)).1 (hs h6) with hp' | ⟨i, hi⟩
        · exact root_ne_zero_of hp hp'
        · have : b = simpleRoot i := neg_injective hi
          exact not_both χ hS i (this ▸ h6) (this ▸ hb)
      · exact not_both χ hS i hb (by rwa [neg_neg] at h6)
    · intro h
      refine ⟨?_, fun b hb hn => ?_, fun j _ _ => by rw [one_mul]⟩
      · exact (Finset.image_congr (g := id) fun b hb => flab_J χ e (h b hb)).trans Finset.image_id
      · obtain ⟨j, hj, h1⟩ := h b hb; exact absurd h1 (hn j hj)
  refine ⟨part1, hJ, fun S hS g hk z hz => ?_, ?_⟩
  · have hz' := (mem_pface χ e).1 hz
    rw [pt_fix χ e z ((part1 S hS g).1 hk _ hz'.1), one]
  · -- the map to the Coxeter complex
    let V : Set (CPFVtx B) := {z | ∃ j, χ.colour j = e ∧ ∃ g : W, z = ⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩}
    let φ : CPFVtx B → Set W := fun z => {x | ∃ j, ∃ g : W, z = ⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ ∧ x ∈ Cos cs j g}
    have hφ : ∀ j (g : W), φ ⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ = Cos cs j g := fun j g => by
      ext x
      constructor
      · rintro ⟨k, g', h1, h2⟩
        have hk : j = k := HXW4DAux.sr_inj (neg_injective (congrArg CPFVtx.root h1))
        subst hk
        have h3 := neg_injective (congrArg CPFVtx.pt h1)
        rw [(om_eq_iff χ j g g').1 h3]; exact h2
      · intro h; exact ⟨j, g, rfl, h⟩
    have hinj : Set.InjOn φ V := by
      rintro _ ⟨j, _, g, rfl⟩ _ ⟨k, _, g', rfl⟩ h
      rw [hφ, hφ] at h
      have hjk := cos_node χ h
      subst hjk
      rw [(om_eq_iff χ j g g').2 h]
    have hKV : ∀ F, (∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F) →
        ∃ A : Finset B, (∀ j ∈ A, χ.colour j = e) ∧ ∃ g : W, F = A.image fun j => (⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ : CPFVtx B) := by
      rintro F ⟨S, hS, g, rfl, hk⟩
      have h := (part1 S hS g).1 hk
      refine ⟨Finset.univ.filter fun j => χ.colour j = e ∧ -simpleRoot j ∈ S, fun j hj => (Finset.mem_filter.1 hj).2.1, g, ?_⟩
      ext z
      rw [mem_pface, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨j, hj, h3⟩ := h _ h1
        refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, h3 ▸ h1⟩, vtx_ext h3.symm ?_⟩
        rw [h2, h3, hJ j hj, map_neg]
      · rintro ⟨j, hj, rfl⟩
        have hj := (Finset.mem_filter.1 hj).2
        exact ⟨hj.2, by simp only [hJ j hj.1, map_neg]⟩
    have hVK : ∀ (A : Finset B) (g : W), (∀ j ∈ A, χ.colour j = e) →
        ∃ S ∈ gammaC χ, ∃ g' : W, (A.image fun j => (⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ : CPFVtx B)) = PFace χ e S g' ∧
          Kept χ e 1 (A.image fun j => (⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ : CPFVtx B)) := by
      intro A g hA
      have hS : (A.image fun j => (-simpleRoot j : B →₀ ℝ)) ∈ gammaC χ := by
        refine gam_mk χ (fun b hb => ?_) fun a ha b hb hab => ?_
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb; exact (mem_aPos cs _).2 (Or.inr ⟨j, rfl⟩)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha; obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
          exact neg_compat χ fun h => hab (by rw [h])
      have heq : (A.image fun j => (⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ : CPFVtx B)) =
          PFace χ e (A.image fun j => (-simpleRoot j : B →₀ ℝ)) g := by
        unfold PFace
        rw [Finset.image_image]
        refine Finset.image_congr fun j hj => ?_
        simp only [Function.comp, hJ j (hA j hj), map_neg]
      refine ⟨_, hS, g, heq, ?_⟩
      rw [heq, part1 _ hS g]
      intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨j, hA j hj, rfl⟩
    have hsubV : ∀ F, (∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F) → (F : Set (CPFVtx B)) ⊆ V := fun F hF z hz => by
      obtain ⟨A, hA, g, rfl⟩ := hKV F hF
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact ⟨j, hA j hj, g, rfl⟩
    have himg : ∀ (A : Finset B) (g : W), φ '' ((A.image fun j => (⟨-simpleRoot j, -CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)⟩ : CPFVtx B) : Finset (CPFVtx B)) : Set (CPFVtx B)) =
        (fun j => Cos cs j g) '' (A : Set B) := fun A g => by
      rw [Finset.coe_image, Set.image_image]
      exact Set.image_congr fun j _ => hφ j g
    have hord : ∀ F ∈ {F | ∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F},
        ∀ F' ∈ {F | ∃ S ∈ gammaC χ, ∃ g : W, F = PFace χ e S g ∧ Kept χ e 1 F},
        (F ⊆ F' ↔ φ '' (F : Set (CPFVtx B)) ⊆ φ '' (F' : Set (CPFVtx B))) := fun F hF F' hF' => by
      rw [hinj.image_subset_image_iff (hsubV F hF) (hsubV F' hF'), Finset.coe_subset]
    refine ⟨φ, fun j _ g => hφ j g, ⟨fun F hF => ?_, fun F hF F' hF' h => ?_, ?_⟩, hord, fun F hF => ?_⟩
    · obtain ⟨A, hA, g, rfl⟩ := hKV F hF
      exact ⟨A, fun j hj => hA j hj, g, himg A g⟩
    · exact Finset.Subset.antisymm ((hord F hF F' hF').2 (le_of_eq h)) ((hord F' hF' F hF).2 (le_of_eq h.symm))
    · rintro C ⟨A, hA, g, rfl⟩
      have hc : ((Finset.univ.filter fun j => j ∈ A : Finset B) : Set B) = A := by ext; simp
      refine ⟨_, hVK (Finset.univ.filter fun j => j ∈ A) g fun j hj => hA j (Finset.mem_filter.1 hj).2, ?_⟩
      exact (himg _ g).trans (by rw [hc])
    · obtain ⟨A, hA, g, rfl⟩ := hKV F hF
      refine ⟨_, hVK (Finset.univ.filter fun j => χ.colour j = e) g fun j hj => (Finset.mem_filter.1 hj).2,
        Finset.image_subset_image fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hA j hj⟩, ?_⟩
      exact Finset.card_image_of_injective _ fun i j h => HXW4DAux.sr_inj (neg_injective (congrArg CPFVtx.root h))

end One
end REM3

namespace REM3

open F1 F16 F18 HXRF RHOP DIMC
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The text after the definition of `corr_J` and `r_J`. -/
def UNIT_CORR : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    bw Q w ≤ 1 ∧ (corrJ Q F w = 0 ∨ corrJ Q F w = -2 ∨ corrJ Q F w = 2) ∧
    (∀ t : Q.G, corrJ Q F (t * w * t⁻¹) = corrJ Q F w ∧ SG2.rJ Q F (t * w * t⁻¹) = SG2.rJ Q F w) ∧
    2 * SG2.rJ Q F w = twoR Q F w ∧
    dim (Kfw Q.cs Q.chi F w) = SG2.rJ Q F w - 1 ∧
    (∃ p k : ℤ, 2 * p = nonreal Q w ∧ 2 * k = corrJ Q F w ∧ dim (Kfw Q.cs Q.chi F w) = sizeJ Q F - 1 - p - k) ∧
    ((∀ b : Q.B, ¬ Br Q b) → corrJ Q F w = 0 ∧ ∃ p : ℤ, 2 * p = nonreal Q w ∧ dim (Kfw Q.cs Q.chi F w) = sizeJ Q F - 1 - p)

/-- The trace is never `0`, and the comparison of the two colourings. -/
def UNIT_TRACE : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    (∀ (F : F16.Refl) (g : Equiv.Perm (LTJ.Vt Q)), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) → ∀ φ, LTJ.Induced Q g φ →
      LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = LTJ.sg ((Fintype.card Q.B : ℤ) - SG2.rJ Q F w) * SG2.NF Q F w ∧
      LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) ≠ 0) ∧
    SG2.rJ Q F16.Refl.S w + SG2.rJ Q F16.Refl.SR w = (Fintype.card Q.B : ℤ) - nonreal Q w ∧ Even (nonreal Q w) ∧
    ∀ g g' : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F16.Refl.S w v) → (∀ v, (g' v : CPFVtx Q.B) = Tmap Q.chi F16.Refl.SR w v) →
      ∀ φ φ', LTJ.Induced Q g φ → LTJ.Induced Q g' φ' →
        (SG2.NF Q F16.Refl.S w = SG2.NF Q F16.Refl.SR w ↔
          LinearMap.trace ℚ _ (φ' (Fintype.card Q.B)) = LTJ.sg (Fintype.card Q.B : ℤ) * LinearMap.trace ℚ _ (φ (Fintype.card Q.B)))

theorem corr3 (Q : CoxFactor) (F : F16.Refl) (w : Q.G) : corrJ Q F w = 0 ∨ corrJ Q F w = -2 ∨ corrJ Q F w = 2 := by
  have h := (SG1.unitProof_SG1 Q F w).2.2.1
  unfold corrJ
  have h2 : bw Q w = 0 ∨ bw Q w = 1 := by omega
  rcases h2 with h2 | h2 <;> rw [h2] <;> split_ifs <;> simp

theorem two_rJ (Q : CoxFactor) (F : F16.Refl) (w : Q.G) : 2 * SG2.rJ Q F w = twoR Q F w := by
  have h := SG1.unitProof_SG1 Q F w
  obtain ⟨k, hk, -⟩ := h.2.1.2
  have h1 := h.1.2
  unfold SG2.rJ
  omega

theorem unitProof_CORR : UNIT_CORR := by
  intro Q F w
  have h := SG1.unitProof_SG1 Q F w
  have h2 := two_rJ Q F w
  obtain ⟨k, hk, -⟩ := h.2.1.2
  have h1 := h.1.2
  obtain ⟨m, hm, hd⟩ := P3C12K.unitProof_P3C12K Q F w
  have hrf : (PRINTBR.reflLen Q.cs (w * w) : ℤ) = nonreal Q w := by
    have h3 := P3R12C.unitProof_P3R12C Q.B Q.G Q.M Q.cs ∅ w 0
    have h4 := h3.1.symm.trans h3.2
    have h5 : (P3RF.nonreal Q.cs w : ℤ) = nonreal Q w := rfl
    have h6 := h.1.1
    have h7 : ((nonreal Q w / 2 : ℕ) : ℚ) = (PRINTBR.reflLen Q.cs (w * w) : ℚ) / 2 := by
      have h8 : P3RF.nonreal Q.cs w = nonreal Q w := rfl
      rw [h8] at h4; simp at h4; linarith
    obtain ⟨p, hp⟩ := h6
    have h9 : nonreal Q w / 2 = p := by omega
    rw [h9] at h7
    have h10 : (PRINTBR.reflLen Q.cs (w * w) : ℚ) = ((p + p : ℕ) : ℚ) := by push_cast; linarith
    rw [hp]; exact_mod_cast h10
  have hrd : dim (Kfw Q.cs Q.chi F w) = SG2.rJ Q F w - 1 := by
    rw [hd]; omega
  obtain ⟨p, hp⟩ := h.1.1
  have hdd : dim (Kfw Q.cs Q.chi F w) = sizeJ Q F - 1 - p - k := by
    rw [hrd]; omega
  refine ⟨h.2.2.1, corr3 Q F w, fun t => ?_, h2, hrd, ⟨p, k, by omega, by omega, hdd⟩, fun hb => ?_⟩
  · have hc := CC.unitProof_CC Q F t w
    refine ⟨hc, ?_⟩
    unfold SG2.rJ twoR
    rw [hc, COR153Aux.fixP_conj, COR153Aux.fixN_conj]
  · have hc : corrJ Q F w = 0 := by unfold corrJ; rw [h.2.2.2 hb]; simp
    refine ⟨hc, p, by omega, by rw [hdd]; omega⟩

theorem sg_sq (k : ℤ) : LTJ.sg k * LTJ.sg k = 1 := by
  unfold LTJ.sg
  rw [← Int.cast_mul, ← Units.val_mul, ← zpow_add, ← two_mul, zpow_mul]; simp

theorem sg_add (a b : ℤ) : LTJ.sg (a + b) = LTJ.sg a * LTJ.sg b := by
  unfold LTJ.sg
  rw [zpow_add]; push_cast; ring

theorem sg_even {k : ℤ} (h : Even k) : LTJ.sg k = 1 := by
  obtain ⟨m, rfl⟩ := h; rw [sg_add, sg_sq]

theorem nf_pos (Q : CoxFactor) (F : F16.Refl) (w : Q.G) : 0 < SG2.NF Q F w := NFPOS.unitProof_NFPOS Q F w

theorem unitProof_TRACE : UNIT_TRACE := by
  intro Q w
  have tr : ∀ (F : F16.Refl) (g : Equiv.Perm (LTJ.Vt Q)), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) → ∀ φ, LTJ.Induced Q g φ →
      LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = LTJ.sg ((Fintype.card Q.B : ℤ) - SG2.rJ Q F w) * SG2.NF Q F w := by
    intro F g hg φ hφ
    obtain ⟨⟨N, Fc, hs⟩, h2⟩ := P3C83S.unitProof_P3C83S.1 Q F w
    obtain ⟨h3, h4, -⟩ := h2 N Fc hs
    choose! R hR using h3
    have h5 := h4 R hR
    rw [(h5.2 g hg φ hφ).1, h5.1]
  have hp := (SG1.unitProof_SG1 Q F16.Refl.S w).1.1
  have hsum : SG2.rJ Q F16.Refl.S w + SG2.rJ Q F16.Refl.SR w = (Fintype.card Q.B : ℤ) - nonreal Q w := by
    have a := (SG1.unitProof_SG1 Q F16.Refl.S w)
    have b := (SG1.unitProof_SG1 Q F16.Refl.SR w)
    have a1 := a.1.2; have b1 := b.1.2; have c := a.2.1.1
    have a2 := two_rJ Q F16.Refl.S w; have b2 := two_rJ Q F16.Refl.SR w
    have hJ : sizeJ Q F16.Refl.S + sizeJ Q F16.Refl.SR = Fintype.card Q.B := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q.B)) (fun j => Q.chi.colour j = false)
      simp only [Bool.not_eq_false] at h
      rw [Finset.card_univ] at h
      have e1 : sizeJ Q F16.Refl.S = ((Finset.univ.filter fun j => Q.chi.colour j = false).card : ℤ) := by
        unfold sizeJ; exact congrArg (fun s : Finset Q.B => (s.card : ℤ)) (Finset.ext fun i => by rw [Finset.mem_filter, Finset.mem_filter]; exact Iff.rfl)
      have e2 : sizeJ Q F16.Refl.SR = ((Finset.univ.filter fun j => Q.chi.colour j = true).card : ℤ) := by
        unfold sizeJ; exact congrArg (fun s : Finset Q.B => (s.card : ℤ)) (Finset.ext fun i => by rw [Finset.mem_filter, Finset.mem_filter]; exact Iff.rfl)
      rw [e1, e2]
      exact_mod_cast h
    obtain ⟨p, hp⟩ := hp
    omega
  refine ⟨fun F g hg φ hφ => ⟨tr F g hg φ hφ, ?_⟩, hsum, hp, fun g g' hg hg' φ φ' hφ hφ' => ?_⟩
  · rw [tr F g hg φ hφ]
    refine mul_ne_zero (fun h => ?_) (nf_pos Q F w).ne'
    have := sg_sq ((Fintype.card Q.B : ℤ) - SG2.rJ Q F w)
    rw [h] at this; norm_num at this
  · rw [tr _ g hg φ hφ, tr _ g' hg' φ' hφ', ← mul_assoc, ← sg_add]
    have e : LTJ.sg ((Fintype.card Q.B : ℤ) + ((Fintype.card Q.B : ℤ) - SG2.rJ Q F16.Refl.S w)) = LTJ.sg ((Fintype.card Q.B : ℤ) - SG2.rJ Q F16.Refl.SR w) := by
      have h1 : (Fintype.card Q.B : ℤ) + ((Fintype.card Q.B : ℤ) - SG2.rJ Q F16.Refl.S w) =
          ((Fintype.card Q.B : ℤ) - SG2.rJ Q F16.Refl.SR w) + ((nonreal Q w : ℤ) + 2 * SG2.rJ Q F16.Refl.SR w) := by linarith
      rw [h1, sg_add, sg_even (k := (nonreal Q w : ℤ) + 2 * SG2.rJ Q F16.Refl.SR w), mul_one]
      exact (Int.even_natCast _).2 hp |>.add (even_two_mul _)
    rw [e]
    have hne : LTJ.sg ((Fintype.card Q.B : ℤ) - SG2.rJ Q F16.Refl.SR w) ≠ 0 := fun h => by
      have := sg_sq ((Fintype.card Q.B : ℤ) - SG2.rJ Q F16.Refl.SR w)
      rw [h] at this; norm_num at this
    exact ⟨fun h => by rw [h], fun h => (mul_left_cancel₀ hne h).symm⟩

end REM3

namespace REM3

open F26

/-- Definitions 4.13 and 4.15, and Definition 4.8 (realised faces and cells). -/
def UNIT_CHART : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 1 < Fintype.card B →
    ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    (∀ y ∈ R0.VQ cs q, ∃! v, R6.IsHat χ e q y v) ∧
    (∀ C : Set (B →₀ ℝ), R5.IsFanFace cs q C → ∃! C' : Set (B →₀ ℝ), C' ⊆ R2.Dq χ e q ∧ R5.IsFanFace cs q C' ∧
      ∃ h ∈ R0B.Stab cs q, C' = (CoxeterSystem.geometricRepresentation cs h) '' C) ∧
    ∀ u : W, R0B.IsElliptic cs q u →
      (∀ C : Set (B →₀ ℝ), R5.IsFanFace cs q C → C ⊆ R0B.Lfix cs u →
        (R6.IsChartCone χ e q u C ↔ ∀ R : Set (B →₀ ℝ), R ⊆ C → R5.IsFanFace cs q R → Module.finrank ℝ (Submodule.span ℝ R) = 1 → R6.IsChartCone χ e q u R)) ∧
      ∀ S : Finset (B →₀ ℝ), R0.IsFree χ e S → ∀ g ∈ R0B.Stab cs q,
        (R0B.IsRealised χ e u g S ↔ ∀ b ∈ S,
          CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) (R1.Mo χ e b) = -R1.Mo χ e b ∧
          CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) (R1.Po χ e b) = R1.Po χ e b) ∧
        (R0B.IsRealised χ e u g S → R6.Cell χ e g S ⊆ R0B.Lfix cs u)

section
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem fz (x : B →₀ ℝ) : E1.formP M x 0 = 0 := by unfold E1.formP; simp

/-- A cone over one spanning vector of a simplicial face of the fan is a face of the fan. -/
theorem ray_fan (q : B →₀ ℝ) {C : Set (B →₀ ℝ)} (hC : R5.IsFanFace cs q C) (s : Finset (B →₀ ℝ))
    (hs : LinearIndependent ℝ (fun x : s => (x : B →₀ ℝ)))
    (hCs : C = {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ x ∈ s, 0 ≤ t x) ∧ y = ∑ x ∈ s, t x • x}) {x : B →₀ ℝ} (hx : x ∈ s) :
    R5.IsFanFace cs q {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • x} := by
  classical
  have hxC : x ∈ C := by
    rw [hCs]
    refine ⟨fun z => if z = x then 1 else 0, fun z _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [Finset.sum_ite_eq', hx]
  have hxV := HXR5.fanFace_sub_VQ cs q hC hxC
  have hx0 : x ≠ 0 := hs.ne_zero ⟨x, hx⟩
  refine ⟨fun γ => SignType.sign (E1.formP M γ x), ⟨x, hxV, fun _ _ => rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨Submodule.smul_mem _ _ hxV, fun γ _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · rw [HXR5.fP_smul, sign_eq_zero_iff.1 h, mul_zero]
    · rw [HXR5.fP_smul]; exact mul_nonneg ht (sign_eq_one_iff.1 h).le
    · rw [HXR5.fP_smul]; exact mul_nonpos_of_nonneg_of_nonpos ht (sign_eq_neg_one_iff.1 h).le
  · rintro y ⟨hyV, hy⟩
    obtain ⟨σ, -, hCσ⟩ := hC
    have hxσ : x ∈ R5.FanFaceOf cs q σ := hCσ ▸ hxC
    have hfin : (R0.PhiQ cs q).Finite := (HXG4cAux.roots_fin cs).subset fun γ h => h.1
    -- a small multiple of `y` can be added and subtracted
    obtain ⟨ε, hε, hεP⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ x ≠ 0 → ε * |E1.formP M γ y| ≤ |E1.formP M γ x| := by
      have : ∀ T : Finset (B →₀ ℝ), ∃ ε : ℝ, 0 < ε ∧ ∀ γ ∈ T, E1.formP M γ x ≠ 0 → ε * |E1.formP M γ y| ≤ |E1.formP M γ x| := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact ⟨1, one_pos, by simp⟩
        | insert a T _ ih =>
          obtain ⟨ε, hε, h⟩ := ih
          by_cases ha : E1.formP M a x = 0
          · refine ⟨ε, hε, fun γ hγ h0 => ?_⟩
            rcases Finset.mem_insert.1 hγ with rfl | hγ
            · exact absurd ha h0
            · exact h γ hγ h0
          · have hp : 0 < |E1.formP M a x| := abs_pos.2 ha
            have hq : 0 < |E1.formP M a y| + 1 := by positivity
            refine ⟨min ε (|E1.formP M a x| / (|E1.formP M a y| + 1)), lt_min hε (div_pos hp hq), fun γ hγ h0 => ?_⟩
            rcases Finset.mem_insert.1 hγ with rfl | hγ
            · calc _ ≤ |E1.formP M γ x| / (|E1.formP M γ y| + 1) * |E1.formP M γ y| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
                _ ≤ |E1.formP M γ x| / (|E1.formP M γ y| + 1) * (|E1.formP M γ y| + 1) := by
                  apply mul_le_mul_of_nonneg_left _ (div_pos hp hq).le; linarith
                _ = _ := div_mul_cancel₀ _ hq.ne'
            · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (h γ hγ h0)
      obtain ⟨ε, h1, h2⟩ := this hfin.toFinset
      exact ⟨ε, h1, fun γ hγ => h2 γ (hfin.mem_toFinset.2 hγ)⟩
    have hmem : ∀ c : ℝ, |c| ≤ ε → x + c • y ∈ C := by
      intro c hc
      rw [hCσ]
      refine ⟨Submodule.add_mem _ hxV (Submodule.smul_mem _ _ hyV), fun γ hγ => ?_⟩
      have h1 := hxσ.2 γ hγ
      have e1 : E1.formP M γ (x + c • y) = E1.formP M γ x + c * E1.formP M γ y := by rw [HXR5.fP_add, HXR5.fP_smul]
      by_cases h0 : E1.formP M γ x = 0
      · have h2 := (hy γ hγ).1 (by simp [h0])
        rw [e1, h0, h2]; simp
      · have h3 := hεP γ hγ h0
        have h4 : |c * E1.formP M γ y| ≤ |E1.formP M γ x| := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans h3
        rw [e1]
        refine ⟨fun h => absurd (h1.1 h) h0, fun h => ?_, fun h => ?_⟩
        · have h5 := h1.2.1 h
          rw [abs_of_nonneg h5] at h4
          have := neg_abs_le (c * E1.formP M γ y); linarith
        · have h5 := h1.2.2 h
          rw [abs_of_nonpos h5] at h4
          have := le_abs_self (c * E1.formP M γ y); linarith
    have h1 := hmem ε (by rw [abs_of_pos hε])
    have h2 := hmem (-ε) (by rw [abs_neg, abs_of_pos hε])
    rw [hCs] at h1 h2
    obtain ⟨a, ha, ha'⟩ := h1
    obtain ⟨b, hb, hb'⟩ := h2
    have hsum : ∑ z ∈ s, (a z + b z - if z = x then 2 else 0) • z = 0 := by
      simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← ha', ← hb', ite_smul, zero_smul, Finset.sum_ite_eq', hx, if_true]
      module
    have hli := (linearIndepOn_finset_iff (R := ℝ) (s := s) (v := fun z : B →₀ ℝ => z)).1 hs _ hsum
    have hz : ∀ z ∈ s, z ≠ x → a z = 0 := fun z hz hzx => by
      have := hli z hz; rw [ite_eq_right hzx] at this
      have := ha z hz; have := hb z hz; linarith
    have hax : x + ε • y = a x • x := by
      rw [ha', Finset.sum_eq_single x (fun z hz' hzx => by rw [hz z hz' hzx, zero_smul]) fun h => absurd hx h]
    have hyx : y = ((a x - 1) / ε) • x := by
      have h3 : ε • y = (a x - 1) • x := by rw [sub_smul, one_smul, ← hax]; abel
      rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    refine ⟨_, ?_, hyx⟩
    by_contra hneg
    push_neg at hneg
    obtain ⟨γ, hγ, hγx⟩ : ∃ γ ∈ R0.PhiQ cs q, E1.formP M γ x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx0 (HXR5.vq_zero cs q hxV fun γ hγ => h γ hγ)
    have h5 : E1.formP M γ y = (a x - 1) / ε * E1.formP M γ x := by
      conv_lhs => rw [hyx]
      rw [HXR5.fP_smul]
    rcases lt_or_gt_of_ne hγx with h | h
    · have := (hy γ hγ).2.2 (sign_eq_neg_one_iff.2 h)
      nlinarith [mul_pos_of_neg_of_neg hneg h]
    · have := (hy γ hγ).2.1 (sign_eq_one_iff.2 h)
      nlinarith [mul_neg_of_neg_of_pos hneg h]

theorem c0_cone (χ : Bicolouring cs) (e : Bool) (s : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ) (f : (B →₀ ℝ) → (B →₀ ℝ))
    (ht : ∀ x ∈ s, 0 ≤ t x) (hf : ∀ x ∈ s, f x ∈ R0.C0 χ e) : ∑ x ∈ s, t x • f x ∈ R0.C0 χ e := by
  choose! k hk using hf
  refine ⟨fun j => ∑ x ∈ s, t x * (if x ∈ s then k x j else 0), fun j => Finset.sum_nonneg fun x hx => mul_nonneg (ht x hx) (by rw [ite_eq_left hx]; exact (hk x hx).1 j), ?_⟩
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(hk x hx).2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [ite_eq_left hx, mul_smul]

theorem unitProof_CHART : UNIT_CHART := by
  intro B W _ M _ _ cs hirr hcard χ e q hq
  have huniq : ∀ {y : B →₀ ℝ} {h h' : W}, h ∈ R0B.Stab cs q → h' ∈ R0B.Stab cs q →
      CoxeterSystem.geometricRepresentation cs h y ∈ R2.Dq χ e q → CoxeterSystem.geometricRepresentation cs h' y ∈ R2.Dq χ e q →
      CoxeterSystem.geometricRepresentation cs h y = CoxeterSystem.geometricRepresentation cs h' y := by
    intro y h h' hh hh' h1 h2
    have h3 : CoxeterSystem.geometricRepresentation cs (h' * h⁻¹) (CoxeterSystem.geometricRepresentation cs h y) = CoxeterSystem.geometricRepresentation cs h' y := by
      rw [← HXR5.rep_mul, inv_mul_cancel_right]
    have h4 := HXR5.face_fix cs q (HXR6.Dq_isFan hirr hcard χ e hq) (HXR4Aux.stab_mul hh' (HXR4Aux.stab_inv hh)) h1 (by rw [h3]; exact h2)
    rw [← h4, h3]
  have hface : ∀ C : Set (B →₀ ℝ), R5.IsFanFace cs q C → ∃ h ∈ R0B.Stab cs q,
      (CoxeterSystem.geometricRepresentation cs h) '' C ⊆ R2.Dq χ e q ∧ R5.IsFanFace cs q ((CoxeterSystem.geometricRepresentation cs h) '' C) := by
    intro C hC
    obtain ⟨y0, hy0, rfl⟩ := HXD3Lib.fanFace_own q hC
    obtain ⟨h, hh, hD⟩ := D12S.hat_exists hirr hcard χ e hq hy0
    refine ⟨h, hh, ?_, ?_⟩
    · rw [HXD3Lib.stab_face q hh]
      obtain ⟨σ, hσ, hDσ⟩ := HXR6.Dq_isFan hirr hcard χ e hq
      rw [hDσ] at hD ⊢
      rintro x ⟨hxV, hx⟩
      refine ⟨hxV, fun γ hγ => ?_⟩
      have h1 := hD.2 γ hγ
      have h2 := hx γ hγ
      have key : ∀ r : ℝ, r = E1.formP M γ (CoxeterSystem.geometricRepresentation cs h y0) →
          (r = 0 → E1.formP M γ x = 0) ∧ (0 < r → 0 ≤ E1.formP M γ x) ∧ (r < 0 → E1.formP M γ x ≤ 0) := by
        rintro r rfl
        exact ⟨fun h => h2.1 (sign_eq_zero_iff.2 h), fun h => h2.2.1 (sign_eq_one_iff.2 h), fun h => h2.2.2 (sign_eq_neg_one_iff.2 h)⟩
      obtain ⟨k0, k1, k2⟩ := key _ rfl
      refine ⟨fun hs => k0 (h1.1 hs), fun hs => ?_, fun hs => ?_⟩
      · rcases (h1.2.1 hs).lt_or_eq with h3 | h3
        · exact k1 h3
        · exact (k0 h3.symm).ge
      · rcases (h1.2.2 hs).lt_or_eq with h3 | h3
        · exact k2 h3
        · exact (k0 h3).le
    · rw [HXD3Lib.stab_face q hh]
      exact ⟨_, ⟨_, HXR5.stab_VQ cs q hh hy0, fun _ _ => rfl⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun C hC => ?_, fun u hu => ⟨fun C hC hL => ⟨fun h R hR hRf _ => ?_, fun h => ?_⟩, fun S hS g hg => ?_⟩⟩
  · obtain ⟨h, hh, hD⟩ := D12S.hat_exists hirr hcard χ e hq hy
    refine ⟨_, ⟨hD, h, hh, rfl⟩, ?_⟩
    rintro v ⟨hv, h', hh', rfl⟩
    exact huniq hh' hh hv hD
  · obtain ⟨h, hh, h1, h2⟩ := hface C hC
    refine ⟨_, ⟨h1, h2, h, hh, rfl⟩, ?_⟩
    rintro C' ⟨h3, -, h', hh', rfl⟩
    exact Set.image_congr fun y hy => huniq hh' hh (h3 ⟨y, hy, rfl⟩) (h1 ⟨y, hy, rfl⟩)
  · obtain ⟨-, -, k, hk, h1, h2⟩ := h
    exact ⟨hRf, hR.trans hL, k, hk, (Set.image_mono hR).trans h1, (Set.image_mono hR).trans h2⟩
  · obtain ⟨s, hs, hCs⟩ := (R5.unitProof_R5 B W M cs hirr hcard χ e q hq u hu).2.2.2 C hC hL
    obtain ⟨k, hk, h1, -⟩ := hface C hC
    refine ⟨hC, hL, k⁻¹, HXR4Aux.stab_inv hk, by rw [inv_inv]; exact h1, ?_⟩
    rw [inv_inv]
    have hray : ∀ x ∈ s, x ∈ C := fun x hx => by
      classical
      rw [hCs]
      refine ⟨fun z => if z = x then 1 else 0, fun z _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp [Finset.sum_ite_eq', hx]
    have hC0 : ∀ x ∈ s, CoxeterSystem.geometricRepresentation cs k x ∈ R0.C0 χ e := by
      intro x hx
      have hR := ray_fan q hC s hs hCs hx
      have hsub : {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • x} ⊆ C := by
        rintro _ ⟨t, ht, rfl⟩
        have h2 := hray x hx
        rw [hCs] at h2 ⊢
        obtain ⟨c, hc, hc'⟩ := h2
        exact ⟨fun z => t * c z, fun z hz => mul_nonneg ht (hc z hz), by
          rw [hc', Finset.smul_sum]; exact Finset.sum_congr rfl fun z _ => smul_smul _ _ _⟩
      have hx0 : x ≠ 0 := hs.ne_zero ⟨x, hx⟩
      have hspan : Submodule.span ℝ {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • x} = Submodule.span ℝ {x} := by
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
        · rintro _ ⟨t, _, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
        · rintro _ rfl; exact ⟨1, zero_le_one, (one_smul _ _).symm⟩
      obtain ⟨-, -, k', hk', h3, h4⟩ := h _ hsub hR (by rw [hspan]; exact finrank_span_singleton hx0)
      have hxR : x ∈ {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • x} := ⟨1, zero_le_one, (one_smul _ _).symm⟩
      rw [huniq hk (HXR4Aux.stab_inv hk') (h1 ⟨x, hray x hx, rfl⟩) (h3 ⟨x, hxR, rfl⟩)]
      exact h4 ⟨x, hxR, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hCs] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [map_sum]
    simp only [map_smul]
    exact c0_cone χ e s t _ ht hC0
  · have hfree := (unitProof_MID B W M cs χ e).1 S hS
    have hreal : R0B.IsRealised χ e u g S ↔ ∀ b ∈ S,
          CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) (R1.Mo χ e b) = -R1.Mo χ e b ∧
          CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) (R1.Po χ e b) = R1.Po χ e b := by
      constructor
      · intro h b hb
        obtain ⟨-, hF, hFF⟩ := hfree b hb
        have h1 : CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) (E1.lamP (Glue.toF16 χ) e b) = -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) := h b hb
        have h2 : CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) (E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)) = -E1.lamP (Glue.toF16 χ) e b := by
          have := h _ hF; rw [hFF] at this; exact this
        unfold R1.Mo R1.Po
        constructor
        · rw [map_smul, map_add, h1, h2]; module
        · rw [map_smul, map_sub, h1, h2]; module
      · intro h b hb
        obtain ⟨h1, h2⟩ := h b hb
        have e1 : E1.lamP (Glue.toF16 χ) e b = R1.Mo χ e b + R1.Po χ e b := by unfold R1.Mo R1.Po; module
        have e2 : E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b) = R1.Mo χ e b - R1.Po χ e b := by unfold R1.Mo R1.Po; module
        change CoxeterSystem.geometricRepresentation cs (g⁻¹ * u * g) _ = _
        rw [e2, e1, map_add, h1, h2]; abel
    refine ⟨hreal, fun h => ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    change CoxeterSystem.geometricRepresentation cs u _ = -_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun o ho => ?_
    unfold R3.atoms at ho
    obtain ⟨b, hb, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 ho
    have h1 := (hreal.1 h b hb).1
    have hM : ∀ v, v = R1.Mo χ e b → CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs g v) =
        -CoxeterSystem.geometricRepresentation cs g v := fun v hv => by
      rw [hv]
      have h2 := congrArg (CoxeterSystem.geometricRepresentation cs g) h1
      rw [← HXR5.rep_mul, map_neg, show g * (g⁻¹ * u * g) = u * g by group, HXR5.rep_mul] at h2
      exact h2
    rw [map_smul, ← smul_neg]
    exact congrArg _ (hM _ (HXR6.MoOf_eq χ e b))

end
end REM3

namespace REM3

open F1 F16 F18 P3TAU

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The map `b ↦ b* = -w₀ b`, and the opposition of `W`. -/
def UNIT_STAR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ i, longest cs Set.univ * cs.simple i * longest cs Set.univ = cs.simple (opp cs Set.univ i)) ∧
    (∀ i, thetaV cs (-simpleRoot i) = -simpleRoot (opp cs Set.univ i)) ∧
    Set.BijOn (thetaV cs) (positiveRoots cs) (positiveRoots cs) ∧
    Set.BijOn (thetaV cs) (aPos cs) (aPos cs)

/-- The coefficients of `τ_A` and the fixed simple roots. -/
def UNIT_TAUA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → (∃ b : B, D1.IsBranch M b) → ∀ (χ : Bicolouring cs) (A : Finset B), A ⊆ K0 χ →
      (∀ x ∈ roots cs, tauA χ A x ∈ roots cs) ∧
      (∀ (x : B →₀ ℝ) (i : B), i ∉ K0 χ → tauA χ A x i = x (opp cs Set.univ i)) ∧
      ∀ k ∈ A, opp cs Set.univ k ∈ K0 χ ∧
        tauA χ A (simpleRoot k) = (if opp cs Set.univ k ∈ A then simpleRoot (opp cs Set.univ k) else -simpleRoot (opp cs Set.univ k)) ∧
        (tauA χ A (simpleRoot k) = simpleRoot k ↔ opp cs Set.univ k = k)

/-- The order of `τ₋τ₊` on the labels. -/
def UNIT_LABORD : Prop :=
  ∀ Q : CoxFactor, ∀ k : ℕ,
    ((∀ x, CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x = -x) →
      ((∀ a ∈ aPos Q.cs, (Rphi Q.chi)^[k] a = a) ↔ (Q.chi.order + 2) / 2 ∣ k)) ∧
    ((¬ ∀ x, CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x = -x) →
      ((∀ a ∈ aPos Q.cs, (Rphi Q.chi)^[k] a = a) ↔ Q.chi.order + 2 ∣ k))

/-- `Fix(-w₀) = Fix(θ)`, and a flat of the dimension of `Fix(θ)` in `Fix(θ)` is `Fix(θ)`. -/
def UNIT_FIXTH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ x, thetaV cs x = x ↔ CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) x = -x) ∧
    ∀ X : Submodule ℝ (B →₀ ℝ), X ≤ LinearMap.ker (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) + LinearMap.id) →
      Module.finrank ℝ X = Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) + LinearMap.id)) →
        (X : Set (B →₀ ℝ)) = {x | thetaV cs x = x}

section Th
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem th_simple (cs : CoxeterSystem M W) (i : B) : thetaV cs (simpleRoot i) = simpleRoot (opp cs Set.univ i) := by
  have h : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot (opp cs Set.univ i) := F9.longest_simpleRoot cs i
  unfold thetaV; rw [h, neg_neg]

theorem opp_inv (cs : CoxeterSystem M W) : Function.Involutive (opp cs Set.univ) := (F7.opp_univ_spec cs).1

theorem th_apply (cs : CoxeterSystem M W) (x : B →₀ ℝ) (i : B) : thetaV cs x i = x (opp cs Set.univ i) := by
  induction x using Finsupp.induction_linear with
  | zero => unfold thetaV; simp
  | add f g hf hg => unfold thetaV at *; rw [map_add, neg_add, Finsupp.add_apply, hf, hg]; rfl
  | single j c =>
    have e : (Finsupp.single j c : B →₀ ℝ) = c • simpleRoot j := by simp [simpleRoot]
    have h : thetaV cs (c • simpleRoot j) = c • simpleRoot (opp cs Set.univ j) := by
      rw [← th_simple]; unfold thetaV; rw [map_smul, smul_neg]
    rw [e, h]
    by_cases hj : opp cs Set.univ j = i
    · subst hj; rw [opp_inv cs j]; simp [simpleRoot]
    · have h2 : opp cs Set.univ i ≠ j := fun h => hj (by rw [← h, opp_inv cs i])
      simp [simpleRoot, Finsupp.single_eq_of_ne (Ne.symm hj), Finsupp.single_eq_of_ne h2]

theorem th_inv (cs : CoxeterSystem M W) (x : B →₀ ℝ) : thetaV cs (thetaV cs x) = x := by
  ext i; rw [th_apply, th_apply, opp_inv cs i]

theorem th_root (cs : CoxeterSystem M W) {x : B →₀ ℝ} (hx : x ∈ roots cs) : thetaV cs x ∈ roots cs :=
  (F16.Glue.neg_mem_roots_iff cs _).2 (F16.Glue.geometricRepresentation_mem_roots cs _ hx)

theorem th_pos (cs : CoxeterSystem M W) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) : thetaV cs x ∈ positiveRoots cs :=
  ⟨th_root cs hx.1, fun i => by rw [th_apply]; exact hx.2 _⟩

theorem th_neg (cs : CoxeterSystem M W) (x : B →₀ ℝ) : thetaV cs (-x) = -thetaV cs x := by unfold thetaV; rw [map_neg]

theorem unitProof_STAR : UNIT_STAR := by
  intro B W _ _ M _ _ cs
  have h2 : ∀ i, thetaV cs (-simpleRoot i) = -simpleRoot (opp cs Set.univ i) := fun i => by rw [th_neg, th_simple]
  have h4 : Set.MapsTo (thetaV cs) (aPos cs) (aPos cs) := fun a ha => by
    rcases (mem_aPos cs a).1 ha with h | ⟨i, rfl⟩
    · exact (mem_aPos cs _).2 (Or.inl (th_pos cs h))
    · exact (mem_aPos cs _).2 (Or.inr ⟨_, h2 i⟩)
  refine ⟨(F7.opp_univ_spec cs).2.1, h2, ?_, ?_⟩
  · exact ⟨fun x hx => th_pos cs hx, fun x _ y _ h => by rw [← th_inv cs x, h, th_inv], fun x hx => ⟨_, th_pos cs hx, th_inv cs x⟩⟩
  · exact ⟨h4, fun x _ y _ h => by rw [← th_inv cs x, h, th_inv], fun x hx => ⟨_, h4 hx, th_inv cs x⟩⟩

theorem unitProof_FIXTH : UNIT_FIXTH := by
  intro B W _ _ M _ _ cs
  have h1 : ∀ x, thetaV cs x = x ↔ CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) x = -x := fun x => by
    unfold thetaV; exact ⟨fun h => by rw [← h, neg_neg]; exact congrArg _ h, fun h => by rw [h, neg_neg]⟩
  refine ⟨h1, fun X hX hd => ?_⟩
  rw [Submodule.eq_of_le_of_finrank_eq hX hd]
  ext x
  rw [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq, h1, LinearMap.add_apply, LinearMap.id_apply]
  exact eq_neg_iff_add_eq_zero.symm

end Th

section Tau
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

omit [Finite W] in
/-- A product of commuting simple reflections: the coordinates outside, a vector orthogonal to all of them, and its own simple roots. -/
theorem prod_facts (χ : Bicolouring cs) (c : Bool) (S : Finset B) : ∀ (hS : ∀ i ∈ S, χ.colour i = c)
    (hcomm : Set.Pairwise (S : Set B) (fun i j => Commute (cs.simple i) (cs.simple j))),
    (∀ x j, j ∉ S → CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hcomm) x j = x j) ∧
    (∀ k, k ∉ S → χ.colour k = c → CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hcomm) (simpleRoot k) = simpleRoot k) ∧
    ∀ k ∈ S, CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hcomm) (simpleRoot k) = -simpleRoot k := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨fun x j _ => ?_, fun k _ _ => ?_, fun k hk => absurd hk (Finset.notMem_empty k)⟩ <;> simp
  | insert a S ha ih =>
    intro hS hcomm
    have hS' : ∀ i ∈ S, χ.colour i = c := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hc' : Set.Pairwise (S : Set B) (fun i j => Commute (cs.simple i) (cs.simple j)) := hcomm.mono fun _ hi => Finset.mem_insert_of_mem hi
    obtain ⟨h1, h2, h3⟩ := ih hS' hc'
    have hac := hS a (Finset.mem_insert_self a S)
    have horth : ∀ k, k ≠ a → χ.colour k = c → CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot k) = 0 := fun k hk hkc =>
      F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hk) (hac.trans hkc.symm)
    have hself : CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot a) = 1 := by
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; simp
    have hs : ∀ y, CoxeterSystem.geometricRepresentation cs ((insert a S).noncommProd cs.simple hcomm) y =
        CoxeterSystem.geometricRepresentation cs (cs.simple a) (CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hc') y) := fun y => by
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, F16.Glue.geometricRepresentation_mul_apply]
    refine ⟨fun x j hj => ?_, fun k hk hkc => ?_, fun k hk => ?_⟩
    · rw [Finset.mem_insert, not_or] at hj
      rw [hs, F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, h1 x j hj.2]
      simp [simpleRoot, Finsupp.single_eq_of_ne hj.1]
    · rw [Finset.mem_insert, not_or] at hk
      rw [hs, h2 k hk.2 hkc, F16.Glue.geometricRepresentation_simple_apply, horth k hk.1 hkc]; simp
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hs, h2 k ha hac, F16.Glue.geometricRepresentation_simple_apply, hself]; module
      · have hka : k ≠ a := fun h => ha (h ▸ hk)
        rw [hs, h3 k hk, map_neg, F16.Glue.geometricRepresentation_simple_apply, horth k hka (hS' k hk)]; simp

theorem unitProof_TAUA : UNIT_TAUA := by
  rintro B W _ _ M _ _ cs hirr ⟨b, hb⟩ χ A hA
  have heven : Even χ.order := Nat.even_iff.2 (D10.unitProof_D10 B W M cs ⟨χ.colour, χ.comm⟩ hirr b hb).1
  have hcol : ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i := (W4A.unitProof_W4A B W M cs hirr ⟨χ.colour, χ.comm⟩ true).2.2.2.2.1 heven
  have hK : ∀ i, i ∈ K0 χ ↔ χ.colour i = k0col cs := fun i => by unfold K0; simp
  let S := (K0 χ \ A).filter (fun j => χ.colour j = k0col cs)
  have hSm : ∀ i, i ∈ S ↔ i ∈ K0 χ ∧ i ∉ A := fun i => by
    simp only [S, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨And.left, fun h => ⟨h, (hK i).1 h.1⟩⟩
  obtain ⟨h1, h2, h3⟩ := prod_facts χ (k0col cs) S (fun i hi => (hK i).1 ((hSm i).1 hi).1)
    (fun i hi j hj _ => χ.comm i j ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))
  refine ⟨fun x hx => F16.Glue.geometricRepresentation_mem_roots cs _ (th_root cs hx), fun x i hi => ?_, fun k hk => ?_⟩
  · refine (h1 (thetaV cs x) i fun h => hi ((hSm i).1 h).1).trans (th_apply cs x i)
  · have hkK : opp cs Set.univ k ∈ K0 χ := (hK _).2 ((hcol k).trans ((hK k).1 (hA hk)))
    have hval : tauA χ A (simpleRoot k) = (if opp cs Set.univ k ∈ A then simpleRoot (opp cs Set.univ k) else -simpleRoot (opp cs Set.univ k)) := by
      have e : tauA χ A (simpleRoot k) = CoxeterSystem.geometricRepresentation cs (cK χ (k0col cs) (K0 χ \ A)) (simpleRoot (opp cs Set.univ k)) := by
        unfold tauA; rw [th_simple]
      rw [e]
      split_ifs with h
      · exact h2 _ (fun h' => ((hSm _).1 h').2 h) ((hK _).1 hkK)
      · exact h3 _ ((hSm _).2 ⟨hkK, h⟩)
    refine ⟨hkK, hval, ?_⟩
    have hinj : ∀ i j : B, (simpleRoot i : B →₀ ℝ) = simpleRoot j → i = j := fun i j h => Finsupp.single_left_injective one_ne_zero h
    rw [hval]
    constructor
    · intro h
      split_ifs at h with h4
      · exact hinj _ _ h
      · exfalso
        have h5 := DFunLike.congr_fun h k
        by_cases h6 : opp cs Set.univ k = k
        · rw [h6] at h4; exact h4 hk
        · simp [simpleRoot, Finsupp.single_eq_of_ne (Ne.symm h6)] at h5
    · intro h; rw [h, ite_eq_left hk]

end Tau

section Ord

theorem rx_root (Q : CoxFactor) (k : ℕ) (v : CPFVtx Q.B) : ((Rx Q.chi)^[k] v).root = (Rphi Q.chi)^[k] v.root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

theorem unitProof_LABORD : UNIT_LABORD := by
  intro Q k
  have hv : ∀ a ∈ aPos Q.cs, (⟨a, xv Q.chi a⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi) := fun a ha =>
    (F44.Vert.mem_verts_cpf Q.cs Q.chi ⟨a, xv Q.chi a⟩).2 ⟨ha, 1, (F16.Glue.geometricRepresentation_one_apply Q.cs _).symm⟩
  have hper : ∀ a ∈ aPos Q.cs, (Rphi Q.chi)^[Q.chi.order + 2] a = a := fun a ha => by
    have := congrArg CPFVtx.root (HXP3HT.rx_period Q (hv a ha)); rwa [rx_root] at this
  have hhalf : Even Q.chi.order → ∀ a ∈ aPos Q.cs, (Rphi Q.chi)^[(Q.chi.order + 2) / 2] a = -CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) a :=
    fun he a ha => by
      have h := congrArg CPFVtx.root (HXP3HT.r0_half Q Refl.SR he (hv a ha))
      rw [HXP3HT.r0_sr_iter Q _ (hv a ha), rx_root] at h; exact h
  have hmul : ∀ (p : ℕ), (∀ a ∈ aPos Q.cs, (Rphi Q.chi)^[p] a = a) → ∀ q, ∀ a ∈ aPos Q.cs, (Rphi Q.chi)^[p * q] a = a := by
    intro p hp q a ha
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp a ha, ih]
  have hpos : 0 < Q.chi.order + 2 := by omega
  obtain ⟨i⟩ := Q.irr.1
  have hi : (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := (mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩)
  constructor
  · intro hn
    have he : Even Q.chi.order := ((P3HT.unitProof_P3P86 Q Refl.SR).2.2.1 hn).1
    constructor
    · intro h
      obtain ⟨m, hm⟩ := L85Row.fix_label Q hi (h _ hi)
      obtain ⟨j, hj⟩ := he
      refine ⟨m, ?_⟩
      have : (Q.chi.order + 2) / 2 = j + 1 := by omega
      rw [this]
      have h3 : 2 * k = 2 * ((j + 1) * m) := by rw [hm, hj]; ring
      omega
    · rintro ⟨q, rfl⟩
      exact hmul _ (fun a ha => by rw [hhalf he a ha, hn, neg_neg]) q
  · intro hn
    constructor
    · intro h
      have hd := L85Row.fix_label Q hi (h _ hi)
      by_contra hnd
      rcases Nat.even_or_odd Q.chi.order with he | ho
      · obtain ⟨m, hm⟩ := hd
        obtain ⟨j, hj⟩ := he
        have hk : k = (j + 1) * m := by
          have h3 : 2 * k = 2 * ((j + 1) * m) := by rw [hm, hj]; ring
          omega
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact hnd ⟨r, by rw [hk, hr, hj]; ring⟩
        · have hfix : ∀ a ∈ aPos Q.cs, -CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) a = a := fun a ha => by
            have h4 : k = (Q.chi.order + 2) / 2 + (Q.chi.order + 2) * r := by
              have : (Q.chi.order + 2) / 2 = j + 1 := by omega
              rw [this, hk, hr, hj]; ring
            have h5 := h a ha
            rw [h4, Function.iterate_add_apply, hmul _ hper r a ha, hhalf ⟨j, hj⟩ a ha] at h5
            exact h5
          refine hn fun x => ?_
          have h6 : ∀ i, CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (simpleRoot i) = -simpleRoot i := fun i => by
            have := hfix (-simpleRoot i) ((mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩))
            rwa [map_neg, neg_neg] at this
          induction x using Finsupp.induction_linear with
          | zero => simp
          | add f g hf hg => rw [map_add, hf, hg, neg_add]
          | single i c =>
            have e1 : Finsupp.single i c = c • simpleRoot i := by simp [simpleRoot]
            rw [e1, map_smul, h6 i, smul_neg]
      · have hcop : Nat.Coprime (Q.chi.order + 2) 2 := by
          rw [Nat.coprime_two_right]
          obtain ⟨j, hj⟩ := ho; exact ⟨j + 1, by omega⟩
        exact hnd (hcop.dvd_of_dvd_mul_left hd)
    · rintro ⟨q, rfl⟩; exact hmul _ hper q

end Ord
end REM3

namespace REM3

open F26

/-- "Regions". -/
def UNIT_REGION : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ),
    (∃ ρ : B →₀ ℝ, ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) ∧
    ∀ ρ : B →₀ ℝ, (∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      R0.NQ cs (q - ε • ρ) = R0.NQ cs q ∪ R0.PhiQpos cs q ∧
      C1.ON χ e (R0.NQ cs q) ⊆ C1.ON χ e (R0.NQ cs (q - ε • ρ)) ∧
      ∀ Y : Set (B →₀ ℝ), C2.IsPiece χ e (R0.NQ cs q) Y →
        (∀ R : Set (B →₀ ℝ), C2.IsPiece χ e (R0.NQ cs (q - ε • ρ)) R → (R ∩ Y).Nonempty → R ⊆ Y) ∧
        (∃ R : Set (B →₀ ℝ), C2.IsPiece χ e (R0.NQ cs (q - ε • ρ)) R ∧ R ⊆ Y) ∧
        ∀ R : Set (B →₀ ℝ),
          C2.NPlus χ e (R0.NQ cs (q - ε • ρ)) R =
            (C2.NPlus χ e (R0.NQ cs (q - ε • ρ)) R ∩ R0.NQ cs q) ∪ (C2.NPlus χ e (R0.NQ cs (q - ε • ρ)) R ∩ R0.PhiQ cs q) ∧
          C2.NMinus χ e (R0.NQ cs (q - ε • ρ)) R =
            (C2.NMinus χ e (R0.NQ cs (q - ε • ρ)) R ∩ R0.NQ cs q) ∪ (C2.NMinus χ e (R0.NQ cs (q - ε • ρ)) R ∩ R0.PhiQ cs q) ∧
          Disjoint (R0.NQ cs q) (R0.PhiQ cs q)

theorem conn_of_mem {B : Type} {A : Set (B → ℝ)} {x y : B → ℝ} (h : y ∈ connectedComponentIn A x) :
    connectedComponentIn A y = connectedComponentIn A x := (connectedComponentIn_eq h).symm

theorem unitProof_REGION : UNIT_REGION := by
  intro B W _ M _ _ cs χ e q
  refine ⟨S3Aux.exists_rho cs, fun ρ hρ => ?_⟩
  obtain ⟨ε₀, h0, hε⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ q → ε₀ * E1.formP M γ ρ ≤ E1.formP M γ q := by
    have hfin : (positiveRoots cs).Finite := (HXG4cAux.roots_fin cs).subset fun γ h => h.1
    have : ∀ T : Finset (B →₀ ℝ), (∀ γ ∈ T, 0 < E1.formP M γ ρ) → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ γ ∈ T, 0 < E1.formP M γ q → ε₀ * E1.formP M γ ρ ≤ E1.formP M γ q := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => exact fun _ => ⟨1, one_pos, by simp⟩
      | insert a T _ ih =>
        intro hT
        obtain ⟨ε, h1, h2⟩ := ih fun γ hγ => hT γ (Finset.mem_insert_of_mem hγ)
        have ha := hT a (Finset.mem_insert_self a T)
        by_cases hq : 0 < E1.formP M a q
        · refine ⟨min ε (E1.formP M a q / E1.formP M a ρ), lt_min h1 (div_pos hq ha), fun γ hγ h => ?_⟩
          rcases Finset.mem_insert.1 hγ with rfl | hγ
          · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le).trans (div_mul_cancel₀ _ ha.ne').le
          · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hT γ (Finset.mem_insert_of_mem hγ)).le).trans (h2 γ hγ h)
        · refine ⟨ε, h1, fun γ hγ h => ?_⟩
          rcases Finset.mem_insert.1 hγ with rfl | hγ
          · exact absurd h hq
          · exact h2 γ hγ h
    obtain ⟨ε, h1, h2⟩ := this hfin.toFinset fun γ hγ => hρ γ (hfin.mem_toFinset.1 hγ)
    exact ⟨ε, h1, fun γ hγ => h2 γ (hfin.mem_toFinset.2 hγ)⟩
  refine ⟨ε₀, h0, fun ε h1 h2 => ?_⟩
  have hN : R0.NQ cs (q - ε • ρ) = R0.NQ cs q ∪ R0.PhiQpos cs q := by
    ext γ
    have hl : E1.formP M γ (q - ε • ρ) = E1.formP M γ q - ε * E1.formP M γ ρ := by rw [HXR5.fP_sub, HXR5.fP_smul]
    constructor
    · rintro ⟨hγ, h⟩
      rw [hl] at h
      rcases lt_trichotomy (E1.formP M γ q) 0 with h3 | h3 | h3
      · exact Or.inl ⟨hγ, h3⟩
      · exact Or.inr ⟨hγ, h3⟩
      · have := hε γ hγ h3
        have := mul_lt_mul_of_pos_right h2 (hρ γ hγ)
        linarith
    · have hp : ∀ γ ∈ positiveRoots cs, 0 < ε * E1.formP M γ ρ := fun γ hγ => mul_pos h1 (hρ γ hγ)
      rintro (⟨hγ, h⟩ | ⟨hγ, h⟩)
      · exact ⟨hγ, by rw [hl]; have := hp γ hγ; linarith⟩
      · exact ⟨hγ, by rw [hl, h]; have := hp γ hγ; linarith⟩
  have hON : C1.ON χ e (R0.NQ cs q) ⊆ C1.ON χ e (R0.NQ cs (q - ε • ρ)) := by
    rw [hN]; exact Set.biUnion_subset_biUnion_left Set.subset_union_left
  have hdis : Disjoint (R0.NQ cs q) (R0.PhiQ cs q) := Set.disjoint_left.2 fun γ h h' => by
    have a := h.2; have b := h'.2; rw [b] at a; exact lt_irrefl _ a
  refine ⟨hN, hON, fun Y hY => ⟨fun R hR hRY => ?_, ?_, fun R => ⟨?_, ?_, hdis⟩⟩⟩
  · obtain ⟨x, hx, rfl⟩ := hY
    obtain ⟨x', hx', rfl⟩ := hR
    obtain ⟨z, hz1, hz2⟩ := hRY
    intro y hy
    simp only [Set.mem_ofPred_eq] at hz1 hz2 hy ⊢
    rw [← conn_of_mem hz1] at hy
    rw [← conn_of_mem hz2]
    exact connectedComponentIn_mono _ (Set.image_mono (Set.compl_subset_compl.2 hON)) hy
  · obtain ⟨w, hw⟩ : Y.Nonempty := by
      obtain ⟨x, hx, rfl⟩ := hY
      exact ⟨x, mem_connectedComponentIn ⟨x, hx, rfl⟩⟩
    obtain ⟨R, hR, -⟩ := (S2.unitProof_S2 B W M cs χ e q ρ ε _ _ Y rfl hY hρ h1 rfl hN).1 w hw
    exact ⟨R, hR⟩
  all_goals
    ext γ
    constructor
    · intro h
      have h3 : γ ∈ R0.NQ cs (q - ε • ρ) := h.1
      rw [hN] at h3
      rcases h3 with h3 | h3
      · exact Or.inl ⟨h, h3⟩
      · exact Or.inr ⟨h, h3.1.1, h3.2⟩
    · rintro (h | h) <;> exact h.1

/-- Charts of dimension two, and rank three. -/
def UNIT_RANK3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C →
    Module.finrank ℝ (Submodule.span ℝ C) ≤ (Finset.univ.filter fun j => χ.colour j = e).card ∧
    (Fintype.card B = 3 → (Finset.univ.filter fun j => χ.colour j = e).card ≤ 2) ∧
    ∀ g ∈ R0B.Stab cs q, (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C ⊆ R2.Dq χ e q →
    ∀ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)) (T : Finset (B →₀ ℝ)),
    S4.IsSimpleOfDq χ e q Δ → (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) →
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) →
    T ⊆ Δ → (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C =
      {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} →
    ∀ v₀ ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C),
    let X : Set (B →₀ ℝ) := {v | v ∈ R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C) ∧
      (v : B → ℝ) ∈ connectedComponentIn
        ((fun x : B →₀ ℝ => (x : B → ℝ)) '' R7.NewSet χ e q ((CoxeterSystem.geometricRepresentation cs g⁻¹) '' C))
        (v₀ : B → ℝ)}
    (∃ v ∈ X, ∃ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S ∧ R0B.IsRealised χ e u g S) →
    T.card = Module.finrank ℝ (Submodule.span ℝ C) ∧
    (T.card ≤ 2 → ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (∃ x ∈ X, E1.formP M i x = 0) → (∃ x ∈ X, E1.formP M j x = 0) →
      (0 : B →₀ ℝ) ∈ X ∧ R0.NQ cs q = ∅) ∧
    (Fintype.card B = 3 → (R0.NQ cs q).Nonempty → ∀ i ∈ T, ∀ j ∈ T, (∃ x ∈ X, E1.formP M i x = 0) → (∃ x ∈ X, E1.formP M j x = 0) → i = j)

section R3P
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem finrank_img (g : W) (C : Set (B →₀ ℝ)) :
    Module.finrank ℝ (Submodule.span ℝ ((CoxeterSystem.geometricRepresentation cs g) '' C)) = Module.finrank ℝ (Submodule.span ℝ C) := by
  rw [Submodule.span_image]
  have hinj : Function.Injective (CoxeterSystem.geometricRepresentation cs g) := fun x y h => by
    rw [← HXR5.rep_inv_rep cs g x, h, HXR5.rep_inv_rep]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

theorem c0_span (χ : Bicolouring cs) (e : Bool) {A : Set (B →₀ ℝ)} (h : A ⊆ R0.C0 χ e) :
    Module.finrank ℝ (Submodule.span ℝ A) ≤ (Finset.univ.filter fun j => χ.colour j = e).card := by
  classical
  let U := (Finset.univ.filter fun j => χ.colour j = e).image (fun j => (simpleRoot j : B →₀ ℝ))
  have h1 : Submodule.span ℝ A ≤ Submodule.span ℝ (U : Set (B →₀ ℝ)) := by
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨t, -, rfl⟩ := h hx
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj)))
  exact (Submodule.finrank_mono h1).trans ((finrank_span_finset_le_card U).trans Finset.card_image_le)

theorem unitProof_RANK3 : UNIT_RANK3 := by
  classical
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu C hC
  have hdim : Module.finrank ℝ (Submodule.span ℝ C) ≤ (Finset.univ.filter fun j => χ.colour j = e).card := by
    obtain ⟨-, -, h, hh, -, h2⟩ := hC
    rw [← finrank_img (cs := cs) h⁻¹ C]
    exact c0_span χ e h2
  have h32 : Fintype.card B = 3 → (Finset.univ.filter fun j => χ.colour j = e).card ≤ 2 := by
    intro h3
    by_contra hc
    push Not at hc
    have hall : (Finset.univ.filter fun j => χ.colour j = e) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 hcard
    obtain ⟨i⟩ := hirr.1
    obtain ⟨j, hij⟩ := hirr.2.preconnected.exists_adj_of_nontrivial i
    have h1 : χ.colour i = e := (Finset.mem_filter.1 (Finset.eq_univ_iff_forall.1 hall i)).2
    have h2 : χ.colour j = e := (Finset.mem_filter.1 (Finset.eq_univ_iff_forall.1 hall j)).2
    refine adj_form cs hij ?_
    have := HXE1Aux.G_same (χ := Glue.toF16 χ) (k := i) (l := j) hij.ne (h1.trans h2.symm)
    unfold E1.formP at this
    have h4 : (2:ℝ) * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := this
    linarith
  refine ⟨hdim, h32, fun g hg hD Δ ev T hΔ hev hdual hT hCT v₀ hv₀ => ?_⟩
  intro X hreal
  have hS4 := (S4.unitProof_S4 B W M cs hirr hcard χ e q hq u hu C hC g hg hD Δ ev T hΔ hev hdual hT hCT v₀ hv₀ hreal).2
  have hpair : ∀ (t : (B →₀ ℝ) → ℝ), ∀ i ∈ T, E1.formP M i (∑ l ∈ T, t l • ev l) = t i := by
    intro t i hi
    have h1 : E1.formP M i (∑ l ∈ T, t l • ev l) = ∑ l ∈ T, t l * E1.formP M i (ev l) := by
      unfold E1.formP; rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]; ring
    rw [h1, Finset.sum_eq_single i]
    · rw [hdual i (hT hi) i (hT hi), ite_eq_left rfl, mul_one]
    · intro l hl hli; rw [hdual i (hT hi) l (hT hl), ite_eq_right (Ne.symm hli), mul_zero]
    · intro h; exact absurd hi h
  have hTc : T.card = Module.finrank ℝ (Submodule.span ℝ C) := by
    rw [← finrank_img (cs := cs) g⁻¹ C, hCT]
    have hli : LinearIndependent ℝ (fun i : T => ev i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 := hpair (fun l => if h : l ∈ T then c ⟨l, h⟩ else 0) i i.2
      rw [dite_eq_left i.2] at h1
      rw [← h1, ← Finset.sum_coe_sort T]
      have : (∑ l : T, (if h : (l : B →₀ ℝ) ∈ T then c ⟨l, h⟩ else 0) • ev l) = 0 := by
        rw [← hc]; exact Finset.sum_congr rfl fun l _ => by rw [dite_eq_left l.2]
      rw [this]; exact fz _
    have hspan : Submodule.span ℝ {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ i ∈ T, 0 ≤ t i) ∧ y = ∑ i ∈ T, t i • ev i} = Submodule.span ℝ (Set.range fun i : T => ev i) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨t, -, rfl⟩
        exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        exact ⟨fun l => if l = i then 1 else 0, fun l _ => by dsimp only; split_ifs <;> norm_num, by simp [Finset.sum_ite_eq']⟩
    rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
  have key : T.card ≤ 2 → ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (∃ x ∈ X, E1.formP M i x = 0) → (∃ x ∈ X, E1.formP M j x = 0) →
      (0 : B →₀ ℝ) ∈ X ∧ R0.NQ cs q = ∅ := by
    intro h2 i hi j hj hij h3 h4
    have hTe : T = {i, j} := (Finset.eq_of_subset_of_card_le (by
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hi
      · rw [Finset.mem_singleton.1 hx]; exact hj) (by rw [Finset.card_pair hij]; exact h2)).symm
    obtain ⟨x, hx, hx0⟩ := hS4 T subset_rfl fun k hk => by
      rw [hTe] at hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact h3
      · rw [Finset.mem_singleton.1 hk]; exact h4
    have hxz : x = 0 := by
      have h5 : x ∈ (CoxeterSystem.geometricRepresentation cs g⁻¹) '' C := hx.1.1
      rw [hCT] at h5
      obtain ⟨t, -, ht⟩ := h5
      rw [ht]
      refine Finset.sum_eq_zero fun k hk => ?_
      have := hpair t k hk
      rw [← ht, hx0 k hk] at this
      rw [← this, zero_smul]
    subst hxz
    refine ⟨hx, ?_⟩
    obtain ⟨-, S, ⟨hS, t, ht, hsum⟩, hnew⟩ := hx.1
    have hSe : S = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hli := (V3.unitProof_V3 B W M cs (Glue.toF16 χ) S hS).2.2 e
      rw [Fintype.linearIndependent_iff] at hli
      have := hli (fun b => t b) (by rw [Finset.sum_coe_sort S (fun b => t b • E1.lamP (Glue.toF16 χ) e b)]; exact hsum.symm) ⟨b, hb⟩
      exact (ht b hb).ne' this
    subst hSe
    refine Set.eq_empty_iff_forall_notMem.2 fun γ hγ => hnew γ hγ ⟨hγ.1.1, fun b hb => absurd hb (Finset.notMem_empty b)⟩
  refine ⟨hTc, key, fun h3 hne i hi j hj h4 h5 => ?_⟩
  by_contra hij
  have := (key (by rw [hTc]; exact hdim.trans (h32 h3)) i hi j hj hij h4 h5).2
  rw [this] at hne
  exact Set.not_nonempty_empty hne

end R3P
end REM3

namespace REM3

open F1 F16 F18 P3HT

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The dihedral group that `F` and `R₀` generate on the vertices, and its reflections. -/
def UNIT_DIHED : Prop :=
  ∀ (Q : CoxFactor) (F : Refl), ∃ f r : Equiv.Perm {v // v ∈ verts (cpf Q.cs Q.chi)},
    (∀ v, ((f v : _) : CPFVtx Q.B) = Fx Q.chi F v) ∧ (∀ v, ((r v : _) : CPFVtx Q.B) = R0 Q F v) ∧
    f * f = 1 ∧ f * r * f = r⁻¹ ∧ orderOf r = Q.chi.order + 2 ∧
    Nat.card (Subgroup.closure {f, r}) = 2 * (Q.chi.order + 2) ∧
    (∀ g ∈ Subgroup.closure {f, r}, (∃ i : ℕ, g = r ^ i) ∨ ∃ i : ℕ, g = f * r ^ i) ∧
    (Even Q.chi.order → ∀ i j : ℤ, (∃ g ∈ Subgroup.closure {f, r}, g * (f * r ^ i) * g⁻¹ = f * r ^ j) ↔ (Even i ↔ Even j)) ∧
    (Odd Q.chi.order → ∀ i j : ℤ, ∃ g ∈ Subgroup.closure {f, r}, g * (f * r ^ i) * g⁻¹ = f * r ^ j) ∧
    ((∃ g ∈ Subgroup.closure {f, r}, g * f * g⁻¹ = f * r⁻¹) ↔ Odd Q.chi.order)

section Dih
variable {G : Type} [Group G] {f r : G}

theorem fr (hf : f * f = 1) (h : f * r * f = r⁻¹) (k : ℤ) : f * r ^ k * f = (r ^ k)⁻¹ := by
  have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_left hf
  have h1 : (MulAut.conj f) (r ^ k) = (MulAut.conj f r) ^ k := map_zpow _ _ _
  simp only [MulAut.conj_apply, hfi, h] at h1
  rw [h1, inv_zpow]

theorem clo (hf : f * f = 1) (h : f * r * f = r⁻¹) (hr : 0 < orderOf r) {g : G} (hg : g ∈ Subgroup.closure {f, r}) :
    (∃ i : ℕ, g = r ^ i) ∨ ∃ i : ℕ, g = f * r ^ i := by
  have hfo : IsOfFinOrder r := orderOf_pos_iff.1 hr
  have nat : ∀ k : ℤ, ∃ i : ℕ, r ^ k = r ^ i := fun k => by
    obtain ⟨i, hi⟩ := (hfo.mem_powers_iff_mem_zpowers (y := r ^ k)).2 ⟨k, rfl⟩
    exact ⟨i, hi.symm⟩
  have main : (∃ i : ℤ, g = r ^ i) ∨ ∃ i : ℤ, g = f * r ^ i := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact Or.inr ⟨0, by simp⟩
      · exact Or.inl ⟨1, by rw [zpow_one]; exact hx⟩
    | one => exact Or.inl ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      have hc : ∀ k : ℤ, r ^ k * f = f * r ^ (-k) := fun k => by
        rw [zpow_neg, ← fr hf h k, ← mul_assoc, ← mul_assoc, hf, one_mul]
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i + j, (zpow_add r i j).symm⟩
      · exact Or.inr ⟨-i + j, by rw [← mul_assoc, hc, mul_assoc, ← zpow_add]⟩
      · exact Or.inr ⟨i + j, by rw [mul_assoc, ← zpow_add]⟩
      · exact Or.inl ⟨-i + j, by rw [mul_assoc, ← mul_assoc (r ^ i), hc, mul_assoc, ← mul_assoc, hf, one_mul, ← zpow_add]⟩
    | inv x _ hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨-i, (zpow_neg r i).symm⟩
      · refine Or.inr ⟨i, ?_⟩
        rw [mul_inv_rev, ← fr hf h i, inv_eq_of_mul_eq_one_left hf, mul_assoc, hf, mul_one]
  rcases main with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl (nat i)
  · obtain ⟨j, hj⟩ := nat i; exact Or.inr ⟨j, by rw [hj]⟩

theorem conj_r (hf : f * f = 1) (h : f * r * f = r⁻¹) (k i : ℤ) : r ^ k * (f * r ^ i) * (r ^ k)⁻¹ = f * r ^ (i - 2 * k) := by
  have hc : r ^ k * f = f * r ^ (-k) := by rw [zpow_neg, ← fr hf h k, ← mul_assoc, ← mul_assoc, hf, one_mul]
  rw [← mul_assoc, hc, mul_assoc, mul_assoc, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 2; ring

theorem conj_f (hf : f * f = 1) (h : f * r * f = r⁻¹) (k i : ℤ) : (f * r ^ k) * (f * r ^ i) * (f * r ^ k)⁻¹ = f * r ^ (2 * k - i) := by
  have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_left hf
  have : (f * r ^ k) * (f * r ^ i) * (f * r ^ k)⁻¹ = f * (r ^ k * (f * r ^ i) * (r ^ k)⁻¹) * f := by rw [mul_inv_rev, hfi]; group
  rw [this, conj_r hf h, mul_assoc f, fr hf h, ← zpow_neg]; congr 2; ring

theorem card_clo (hf : f * f = 1) (h : f * r * f = r⁻¹) (hr : 2 < orderOf r) :
    Nat.card (Subgroup.closure {f, r}) = 2 * orderOf r := by
  classical
  have hfo : IsOfFinOrder r := orderOf_pos_iff.1 (by omega)
  have hnot : ∀ k : ℤ, f ≠ r ^ k := fun k hk => by
    have h1 : f * r * f = r := by rw [hk, ← zpow_add_one, ← zpow_add, show k + 1 + k = k + k + 1 by ring, zpow_add_one, zpow_add, ← hk, hf, one_mul]
    rw [h] at h1
    have h2 : r ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← h1]; exact inv_mul_cancel r
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
    omega
  have hfm : f ∈ Subgroup.closure {f, r} := Subgroup.subset_closure (Or.inl rfl)
  have hrm : r ∈ Subgroup.closure {f, r} := Subgroup.subset_closure (Or.inr rfl)
  have e : (Subgroup.closure {f, r} : Set G) = ((Finset.range (orderOf r)).image (fun i => r ^ i) ∪ (Finset.range (orderOf r)).image (fun i => f * r ^ i) : Finset G) := by
    ext g
    simp only [SetLike.mem_coe, Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union, Set.mem_image, Set.mem_Iio]
    constructor
    · intro hg
      rcases clo hf h (by omega) hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i % orderOf r, Nat.mod_lt _ (by omega), pow_mod_orderOf r i⟩
      · exact Or.inr ⟨i % orderOf r, Nat.mod_lt _ (by omega), by rw [pow_mod_orderOf]⟩
    · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
      · exact Subgroup.pow_mem _ hrm i
      · exact Subgroup.mul_mem _ hfm (Subgroup.pow_mem _ hrm i)
  have hc : Nat.card (Subgroup.closure {f, r}) = (Subgroup.closure {f, r} : Set G).ncard := (Nat.card_coe_set_eq _)
  rw [hc, e, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn, Finset.card_range, two_mul]
  · intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (Finset.mem_coe.1 hi |> Finset.mem_range.1) (Finset.mem_coe.1 hj |> Finset.mem_range.1) (mul_left_cancel hij)
  · intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (Finset.mem_coe.1 hi |> Finset.mem_range.1) (Finset.mem_coe.1 hj |> Finset.mem_range.1) hij
  · rw [Finset.disjoint_left]
    intro g h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
    refine hnot ((i : ℤ) - j) ?_
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← hj, mul_inv_cancel_right]

theorem conj_dih (hf : f * f = 1) (h : f * r * f = r⁻¹) (hr : 0 < orderOf r) (i j : ℤ) :
    (∃ g ∈ Subgroup.closure {f, r}, g * (f * r ^ i) * g⁻¹ = f * r ^ j) ↔ ∃ k : ℤ, (orderOf r : ℤ) ∣ i + j - 2 * k := by
  have hfm : f ∈ Subgroup.closure {f, r} := Subgroup.subset_closure (Or.inl rfl)
  have hrm : r ∈ Subgroup.closure {f, r} := Subgroup.subset_closure (Or.inr rfl)
  have key : ∀ a b : ℤ, r ^ a = r ^ b ↔ (orderOf r : ℤ) ∣ a - b := fun a b => by
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one]
  constructor
  · rintro ⟨g, hg, hgg⟩
    rcases clo hf h hr hg with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← zpow_natCast, conj_r hf h] at hgg
      have := (key _ _).1 (mul_left_cancel hgg)
      exact ⟨k + j, by convert this using 1; ring⟩
    · rw [← zpow_natCast, conj_f hf h] at hgg
      have := (key _ _).1 (mul_left_cancel hgg)
      exact ⟨k, by rw [← Int.dvd_neg]; convert this using 1; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨f * r ^ k, Subgroup.mul_mem _ hfm (Subgroup.zpow_mem _ hrm k), ?_⟩
    rw [conj_f hf h]; congr 1
    exact (key _ _).2 (by rw [← Int.dvd_neg]; convert hk using 1; ring)

end Dih

theorem unitProof_DIHED : UNIT_DIHED := by
  intro Q F
  have hfm : ∀ v : {v // v ∈ verts (cpf Q.cs Q.chi)}, Fx Q.chi F v ∈ verts (cpf Q.cs Q.chi) := fun v => F56.Base.fx_mem_verts Q F v.2
  have hrm : ∀ v : {v // v ∈ verts (cpf Q.cs Q.chi)}, R0 Q F v ∈ verts (cpf Q.cs Q.chi) := fun v => HXP3HT.r0_mem Q F v.2
  let f : Equiv.Perm {v // v ∈ verts (cpf Q.cs Q.chi)} :=
    ⟨fun v => ⟨_, hfm v⟩, fun v => ⟨_, hfm v⟩, fun v => Subtype.ext (F56.Base.fx_fx Q F v.2), fun v => Subtype.ext (F56.Base.fx_fx Q F v.2)⟩
  let ro : {v // v ∈ verts (cpf Q.cs Q.chi)} → {v // v ∈ verts (cpf Q.cs Q.chi)} := fun v => ⟨_, hrm v⟩
  have hiter : ∀ (k : ℕ) v, ((ro^[k] v : _) : CPFVtx Q.B) = (R0 Q F)^[k] v := fun k v => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hU := HXP3HT.p86 Q F
  have hper : ∀ v, ro^[Q.chi.order + 2] v = v := fun v => Subtype.ext ((hiter _ v).trans (hU.1.1 v v.2))
  let r : Equiv.Perm {v // v ∈ verts (cpf Q.cs Q.chi)} :=
    ⟨ro, ro^[Q.chi.order + 1], fun v => (Function.iterate_succ_apply ro _ v).symm.trans (hper v), fun v => (Function.iterate_succ_apply' ro _ v).symm.trans (hper v)⟩
  have hrp : ∀ (k : ℕ) v, (((r ^ k) v : _) : CPFVtx Q.B) = (R0 Q F)^[k] v := fun k v => by
    rw [← hiter]; congr 1
  have hff : f * f = 1 := Equiv.ext fun v => Subtype.ext (F56.Base.fx_fx Q F v.2)
  have hfrf : f * r * f = r⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun v => Subtype.ext ?_)
    change Fx Q.chi F (R0 Q F (Fx Q.chi F (R0 Q F v))) = v
    have hv := v.2
    cases F
    · change Fx Q.chi Refl.S (Fx Q.chi Refl.SR (Fx Q.chi Refl.S (Fx Q.chi Refl.S (Fx Q.chi Refl.SR (Fx Q.chi Refl.S v))))) = v
      rw [F56.Base.fx_fx Q Refl.S (F56.Base.fx_mem_verts Q Refl.SR (F56.Base.fx_mem_verts Q Refl.S hv)), F56.Base.fx_fx Q Refl.SR (F56.Base.fx_mem_verts Q Refl.S hv), F56.Base.fx_fx Q Refl.S hv]
    · change Fx Q.chi Refl.SR (Fx Q.chi Refl.S (Fx Q.chi Refl.SR (Fx Q.chi Refl.SR (Fx Q.chi Refl.S (Fx Q.chi Refl.SR v))))) = v
      rw [F56.Base.fx_fx Q Refl.SR (F56.Base.fx_mem_verts Q Refl.S (F56.Base.fx_mem_verts Q Refl.SR hv)), F56.Base.fx_fx Q Refl.S (F56.Base.fx_mem_verts Q Refl.SR hv), F56.Base.fx_fx Q Refl.SR hv]
  have hord : orderOf r = Q.chi.order + 2 := by
    refine (orderOf_eq_iff (by omega)).2 ⟨Equiv.ext fun v => Subtype.ext ((hrp _ v).trans (hU.1.1 v v.2)), fun m hm h0 h1 => ?_⟩
    obtain ⟨v, hv, hne⟩ := hU.1.2 m h0 hm
    exact hne ((hrp m ⟨v, hv⟩).symm.trans (by rw [h1]; rfl))
  have hh : 0 < Q.chi.order := by unfold F16.Bicolouring.order; exact orderOf_pos _
  have h0 : 0 < orderOf r := by omega
  have heven : Even Q.chi.order → ∀ i j : ℤ, (∃ g ∈ Subgroup.closure {f, r}, g * (f * r ^ i) * g⁻¹ = f * r ^ j) ↔ (Even i ↔ Even j) := by
    intro he i j
    rw [conj_dih hff hfrf h0, hord, ← Int.even_add]
    obtain ⟨m, hm⟩ := he
    constructor
    · rintro ⟨k, q, hq⟩
      exact ⟨k + (m + 1) * q, by rw [hm] at hq; push_cast at hq; linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k, 0, by rw [hk]; ring⟩
  have hodd : Odd Q.chi.order → ∀ i j : ℤ, ∃ g ∈ Subgroup.closure {f, r}, g * (f * r ^ i) * g⁻¹ = f * r ^ j := by
    intro ho i j
    rw [conj_dih hff hfrf h0, hord]
    obtain ⟨m, hm⟩ := ho
    exact ⟨(i + j) * (m + 2), -(i + j), by rw [hm]; push_cast; ring⟩
  refine ⟨f, r, fun _ => rfl, fun _ => rfl, hff, hfrf, hord, ?_, fun g hg => clo hff hfrf h0 hg, heven, hodd, ?_⟩
  · rw [card_clo hff hfrf (by omega), hord]
  · constructor
    · rintro ⟨g, hg, hgg⟩
      by_contra hno
      have := (heven (Nat.not_odd_iff_even.1 hno) 0 (-1)).1 ⟨g, hg, by rw [zpow_zero, mul_one, hgg, zpow_neg_one]⟩
      exact absurd (this.1 (by decide)) (by decide)
    · intro ho
      obtain ⟨g, hg, hgg⟩ := hodd ho 0 (-1)
      exact ⟨g, hg, by rw [zpow_zero, mul_one, zpow_neg_one] at hgg; exact hgg⟩

/-- Two cells meet face to face inside `X`. -/
def UNIT_CELLS : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (X : Set E) (𝒞 : Set (Finset E)),
    let ri : Finset E → Set E := fun S => {x | ∃ t : E → ℝ, (∀ v ∈ S, 0 < t v) ∧ x = ∑ v ∈ S, t v • v}
    let cone : Finset E → Set E := fun S => {x | ∃ t : E → ℝ, (∀ v ∈ S, 0 ≤ t v) ∧ x = ∑ v ∈ S, t v • v}
    (∀ S ∈ 𝒞, ∀ S' ∈ 𝒞, (ri S ∩ ri S').Nonempty → S = S') → (∀ S ∈ 𝒞, ∀ R ⊆ S, R ∈ 𝒞 ↔ (ri R ∩ X).Nonempty) →
    ∀ S ∈ 𝒞, ∀ S' ∈ 𝒞,
      (∀ x ∈ X, x ∈ cone S → x ∈ cone S' → ∃ R ∈ 𝒞, x ∈ ri R ∧ R ⊆ S ∧ R ⊆ S' ∧
        (∀ T ⊆ S, x ∈ ri T → T = R) ∧ ∀ T ⊆ S', x ∈ ri T → T = R) ∧
      X ∩ cone S ∩ cone S' = X ∩ {x | ∃ t : E → ℝ, (∀ v, 0 ≤ t v) ∧ (∀ v, t v ≠ 0 → v ∈ S ∧ v ∈ S') ∧ x = ∑ v ∈ S, t v • v} ∧
      ∀ R ⊆ S, R ⊆ S' → S.card = R.card + 1 → S ≠ S' → S'.card ≤ S.card → X ∩ cone S ∩ cone S' = X ∩ cone R

theorem unitProof_CELLS : UNIT_CELLS := by
  classical
  intro E _ _ X 𝒞 ri cone hdis hsub
  have carr : ∀ (S : Finset E) (x : E), x ∈ cone S → ∃ R ⊆ S, x ∈ ri R := by
    rintro S x ⟨t, ht, rfl⟩
    refine ⟨S.filter fun v => t v ≠ 0, Finset.filter_subset _ _, t, fun v hv => ?_, ?_⟩
    · exact lt_of_le_of_ne (ht v (Finset.mem_filter.1 hv).1) (Ne.symm (Finset.mem_filter.1 hv).2)
    · rw [Finset.sum_filter_of_ne]; intro v _ hv h0; exact hv (by rw [h0, zero_smul])
  have cmono : ∀ {R S : Finset E}, R ⊆ S → cone R ⊆ cone S := by
    rintro R S hRS _ ⟨t, ht, rfl⟩
    refine ⟨fun v => if v ∈ R then t v else 0, fun v _ => by dsimp only; split_ifs with h; exacts [ht v h, le_rfl], ?_⟩
    rw [← Finset.sum_subset hRS fun v _ hv => by dsimp only; rw [ite_eq_right hv, zero_smul]]
    exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [ite_eq_left hv]
  have ricone : ∀ {S : Finset E}, ri S ⊆ cone S := by rintro S _ ⟨t, ht, rfl⟩; exact ⟨t, fun v hv => (ht v hv).le, rfl⟩
  have main : ∀ S ∈ 𝒞, ∀ S' ∈ 𝒞, ∀ x ∈ X, x ∈ cone S → x ∈ cone S' → ∃ R ∈ 𝒞, x ∈ ri R ∧ R ⊆ S ∧ R ⊆ S' ∧
        (∀ T ⊆ S, x ∈ ri T → T = R) ∧ ∀ T ⊆ S', x ∈ ri T → T = R := by
    intro S hS S' hS' x hx h1 h2
    obtain ⟨R, hR, hxR⟩ := carr S x h1
    obtain ⟨R', hR', hxR'⟩ := carr S' x h2
    have hRC := (hsub S hS R hR).2 ⟨x, hxR, hx⟩
    have hRC' := (hsub S' hS' R' hR').2 ⟨x, hxR', hx⟩
    have e : R = R' := hdis R hRC R' hRC' ⟨x, hxR, hxR'⟩
    subst e
    exact ⟨R, hRC, hxR, hR, hR', fun T hT hxT => hdis T ((hsub S hS T hT).2 ⟨x, hxT, hx⟩) R hRC ⟨x, hxT, hxR⟩,
      fun T hT hxT => hdis T ((hsub S' hS' T hT).2 ⟨x, hxT, hx⟩) R hRC ⟨x, hxT, hxR⟩⟩
  intro S hS S' hS'
  refine ⟨main S hS S' hS', ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      obtain ⟨R, -, ⟨t, ht, rfl⟩, hRS, hRS', -, -⟩ := main S hS S' hS' x hx h1 h2
      refine ⟨hx, fun v => if v ∈ R then t v else 0, fun v => by dsimp only; split_ifs with h; exacts [(ht v h).le, le_rfl], fun v hv => ?_, ?_⟩
      · by_cases h : v ∈ R
        · exact ⟨hRS h, hRS' h⟩
        · exact absurd (ite_eq_right h) hv
      · rw [← Finset.sum_subset hRS fun v _ hv => by dsimp only; rw [ite_eq_right hv, zero_smul]]
        exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [ite_eq_left hv]
    · rintro ⟨hx, t, ht, hts, rfl⟩
      refine ⟨⟨hx, t, fun v _ => ht v, rfl⟩, t, fun v _ => ht v, ?_⟩
      have h1 : ∀ T : Finset E, S ∩ S' ⊆ T → ∑ v ∈ S ∩ S', t v • v = ∑ v ∈ T, t v • v := fun T hT =>
        Finset.sum_subset hT fun v _ hv => by
          by_contra h
          have : t v ≠ 0 := fun h0 => h (by rw [h0, zero_smul])
          exact hv (Finset.mem_inter.2 (hts v this))
      rw [← h1 S Finset.inter_subset_left, h1 S' Finset.inter_subset_right]
  · intro R hR hR' hc hne hc'
    have hi : S ∩ S' = R := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter hR hR') ?_).symm
      by_contra hlt
      have h1 : S.card ≤ (S ∩ S').card := by omega
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h1
      have h3 : S ⊆ S' := by rw [← h2]; exact Finset.inter_subset_right
      exact hne (Finset.eq_of_subset_of_card_le h3 hc')
    ext x
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      obtain ⟨T, -, hxT, hTS, hTS', -, -⟩ := main S hS S' hS' x hx h1 h2
      exact ⟨hx, cmono (by rw [← hi]; exact Finset.subset_inter hTS hTS') (ricone hxT)⟩
    · rintro ⟨hx, h1⟩; exact ⟨⟨hx, cmono hR h1⟩, cmono hR' h1⟩

/-- The parking complex has no edges, and the simplices fixed by `F ∘ w` are closed under taking subsets. -/
def UNIT_RANK1 : Prop :=
  ∀ Q : CoxFactor, Fintype.card Q.B = 1 → (∀ s ∈ cpf Q.cs Q.chi, s.card ≤ 1) ∧
    ∀ (F : Refl) (w : Q.G), ∀ s ∈ cpf Q.cs Q.chi, s.image (Tmap Q.chi F w) = s → ∀ t ⊆ s, t.image (Tmap Q.chi F w) = t

theorem unitProof_RANK1 : UNIT_RANK1 := by
  intro Q hQ
  have h1 : ∀ s ∈ cpf Q.cs Q.chi, s.card ≤ 1 := by
    intro s hs
    unfold cpf at hs
    obtain ⟨⟨S, g⟩, hp, rfl⟩ := Finset.mem_image.1 hs
    have hS := (Finset.mem_product.1 hp).1
    have := (V3.unitProof_V3 Q.B Q.G Q.M Q.cs Q.chi S hS).2.1
    exact Finset.card_image_le.trans (this.trans hQ.le)
  refine ⟨h1, fun F w s hs hfix t ht => ?_⟩
  rcases Finset.eq_empty_or_nonempty t with rfl | hne
  · rfl
  · have : t = s := Finset.eq_of_subset_of_card_le ht ((h1 s hs).trans hne.card_pos)
    rw [this, hfix]

end REM3

namespace REM3

open F26

/-- Adjacency of the nodes `1, …, n` of type `D_n`: `{i, i+1}` for `i ≤ n - 2`, and `{n - 2, n}` (the branch node is `n - 2`). -/
def DnAdj (n i j : ℕ) : Prop :=
  (i + 1 = j ∧ j ≤ n - 1) ∨ (j + 1 = i ∧ i ≤ n - 1) ∨ (i = n - 2 ∧ j = n) ∨ (i = n ∧ j = n - 2)

open Classical in
/-- `e` numbers the nodes of `M` as in type `D_n`; the node with the number `i` is `e.symm (i - 1)`. -/
def IsDn {B : Type} (M : CoxeterMatrix B) (n : ℕ) (e : B ≃ Fin n) : Prop :=
  ∀ k l : B, M k l = if k = l then 1 else if DnAdj n (e k + 1) (e l + 1) then 3 else 2

/-- The colour classes of `D_n`. -/
def UNIT_DNCOL : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (n : ℕ) (hn : 4 ≤ n)
    (e : B ≃ Fin n), IsDn M n e →
    D1.IsBranch M (e.symm ⟨n - 3, by omega⟩) ∧
    (χ.colour (e.symm ⟨n - 3, by omega⟩) = χ.colour (e.symm ⟨0, by omega⟩) ↔ Odd n) ∧
    (Even n → (Finset.univ.filter fun i => χ.colour i = χ.colour (e.symm ⟨0, by omega⟩)).card = n / 2 + 1 ∧
      (Finset.univ.filter fun i => χ.colour i ≠ χ.colour (e.symm ⟨0, by omega⟩)).card = n / 2 - 1) ∧
    (Odd n → (Finset.univ.filter fun i => χ.colour i = χ.colour (e.symm ⟨0, by omega⟩)).card = (n - 1) / 2 ∧
      (Finset.univ.filter fun i => χ.colour i ≠ χ.colour (e.symm ⟨0, by omega⟩)).card = (n + 1) / 2)

/-- Three odd arms are exactly the graphs `D_{2k}`, `k ≥ 2`. -/
def UNIT_D2K : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    (∀ b, D1.IsBranch M b → Nat.card (D1.Arm M b) = 3 ∧
      ((∀ A : D1.Arm M b, Odd A.supp.ncard) → ∃ A₁ A₂ A₃ : D1.Arm M b, A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧ (∀ A, A = A₁ ∨ A = A₂ ∨ A = A₃) ∧
        A₁.supp.ncard = 1 ∧ A₂.supp.ncard = 1 ∧ Odd A₃.supp.ncard ∧ Fintype.card B = A₃.supp.ncard + 3)) ∧
    ((∃ b, D1.IsBranch M b ∧ ∀ A : D1.Arm M b, Odd A.supp.ncard) ↔ ∃ k, 2 ≤ k ∧ ∃ e : B ≃ Fin (2 * k), IsDn M (2 * k) e) ∧
    ∀ (k : ℕ) (hk : 2 ≤ k) (e : B ≃ Fin (2 * k)), IsDn M (2 * k) e →
      let b := e.symm ⟨2 * k - 3, by omega⟩
      D1.IsBranch M b ∧ ∃ A₁ A₂ A₃ : D1.Arm M b, A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧ (∀ A, A = A₁ ∨ A = A₂ ∨ A = A₃) ∧
        A₁.supp.ncard = 1 ∧ A₂.supp.ncard = 1 ∧ A₃.supp.ncard = 2 * k - 3

open private armCount from Library.Steps.P4l31e

section Dn
variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem dn_adj {n : ℕ} {e : B ≃ Fin n} (h : IsDn M n e) (k l : B) :
    (coxeterGraph M).Adj k l ↔ k ≠ l ∧ DnAdj n (e k + 1) (e l + 1) := by
  rw [D1Aux.adj_iff M k l, h k l]
  by_cases h1 : k = l
  · simp [h1]
  · by_cases h2 : DnAdj n (e k + 1) (e l + 1) <;> simp [h1, h2]

theorem dn_adj' {n : ℕ} {e : B ≃ Fin n} (h : IsDn M n e) (i j : Fin n) :
    (coxeterGraph M).Adj (e.symm i) (e.symm j) ↔ i ≠ j ∧ DnAdj n (i + 1) (j + 1) := by
  rw [dn_adj h, e.apply_symm_apply, e.apply_symm_apply, Ne, e.symm.injective.eq_iff]

theorem dn_branch {n : ℕ} (hn : 4 ≤ n) {e : B ≃ Fin n} (h : IsDn M n e) : D1.IsBranch M (e.symm ⟨n - 3, by omega⟩) := by
  have hsub : ({e.symm ⟨n - 4, by omega⟩, e.symm ⟨n - 2, by omega⟩, e.symm ⟨n - 1, by omega⟩} : Set B) ⊆
      (coxeterGraph M).neighborSet (e.symm ⟨n - 3, by omega⟩) := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    all_goals
      refine (dn_adj' h _ _).2 ⟨by simp only [Ne, Fin.mk.injEq]; omega, ?_⟩
      unfold DnAdj; dsimp only; omega
  have hc : ({e.symm ⟨n - 4, by omega⟩, e.symm ⟨n - 2, by omega⟩, e.symm ⟨n - 1, by omega⟩} : Set B).ncard = 3 := by
    refine Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      · intro h; have := congrArg Fin.val (e.symm.injective h); dsimp only at this; omega
  have := Set.ncard_le_ncard hsub
  rw [hc] at this; exact this

theorem ev_card (m : ℕ) : ((Finset.range m).filter fun i => Even i).card = (m + 1) / 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; obtain ⟨k, hk⟩ := h; omega
    · rw [ih]; rw [Nat.not_even_iff_odd] at h; obtain ⟨k, hk⟩ := h; omega

theorem unitProof_DNCOL : UNIT_DNCOL := by
  classical
  intro B W _ M _ cs χ n hn e h
  have hne : ∀ i j : Fin n, i ≠ j → DnAdj n (i + 1) (j + 1) → χ.colour (e.symm i) ≠ χ.colour (e.symm j) := fun i j h1 h2 =>
    Glue.colour_ne_of_adj χ ((dn_adj' h i j).2 ⟨h1, h2⟩)
  have bne : ∀ a b c : Bool, a ≠ b → (a = c ↔ ¬ b = c) := by decide
  have hpath : ∀ i (hi : i ≤ n - 2), χ.colour (e.symm ⟨i, by omega⟩) = χ.colour (e.symm ⟨0, by omega⟩) ↔ Even i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h1 := hne ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (by simp) (by unfold DnAdj; dsimp only; omega)
      rw [bne _ _ _ h1, ih (by omega), Nat.even_add_one]
  have hlast : χ.colour (e.symm ⟨n - 1, by omega⟩) = χ.colour (e.symm ⟨0, by omega⟩) ↔ Even n := by
    have h1 := hne ⟨n - 1, by omega⟩ ⟨n - 3, by omega⟩ (by simp only [Ne, Fin.mk.injEq]; omega) (by unfold DnAdj; dsimp only; omega)
    rw [bne _ _ _ h1, hpath (n - 3) (by omega)]
    constructor
    · intro h2; rw [Nat.not_even_iff_odd] at h2; obtain ⟨m, hm⟩ := h2; exact ⟨m + 2, by omega⟩
    · rintro ⟨m, hm⟩ ⟨l, hl⟩; omega
  have hcard : (Finset.univ.filter fun i => χ.colour i = χ.colour (e.symm ⟨0, by omega⟩)).card = n / 2 + if Even n then 1 else 0 := by
    have h1 : (Finset.univ.filter fun i => χ.colour i = χ.colour (e.symm ⟨0, by omega⟩)).card =
        ((Finset.range n).filter fun i => if i = n - 1 then Even n else Even i).card := by
      refine Finset.card_bij (fun i _ => (e i : ℕ)) (fun i hi => ?_) (fun i _ j _ hij => e.injective (Fin.ext hij)) (fun i hi => ?_)
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (e i).2, ?_⟩
        have hi' := (Finset.mem_filter.1 hi).2
        by_cases h2 : (e i : ℕ) = n - 1
        · rw [ite_eq_left h2, ← hlast, ← hi']; congr 1; rw [e.symm_apply_eq]; exact Fin.ext h2.symm
        · rw [ite_eq_right h2, ← hpath (e i) (by have := (e i).2; omega), ← hi']; congr 1; exact e.symm_apply_apply i
      · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hi
        rw [Finset.mem_range] at h2
        refine ⟨e.symm ⟨i, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by rw [e.apply_symm_apply]⟩
        by_cases h4 : i = n - 1
        · subst h4; rw [ite_eq_left rfl] at h3; exact hlast.2 h3
        · rw [ite_eq_right h4] at h3; exact (hpath i (by omega)).2 h3
    rw [h1]
    have h2 : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by rw [← Finset.range_add_one]; congr 1; omega
    rw [h2, Finset.filter_insert]
    simp only [ite_true]
    have h3 : ((Finset.range (n - 1)).filter fun i => if i = n - 1 then Even n else Even i) = (Finset.range (n - 1)).filter fun i => Even i :=
      Finset.filter_congr fun i hi => by rw [ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
    rw [h3]
    split_ifs with h4
    · rw [Finset.card_insert_of_notMem (by simp), ev_card]; omega
    · rw [ev_card]; omega
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B)) (fun i => χ.colour i = χ.colour (e.symm ⟨0, by omega⟩))
  rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin, hcard] at htot
  refine ⟨dn_branch hn h, ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [hpath (n - 3) (by omega)]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  · rw [ite_eq_left h1] at hcard htot; obtain ⟨m, hm⟩ := h1
    exact ⟨hcard, by simp only [Ne]; omega⟩
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 h1)] at hcard htot; obtain ⟨m, hm⟩ := h1
    exact ⟨by rw [hcard]; omega, by simp only [Ne]; omega⟩

theorem lone_arm {b x : B} (hx : x ≠ b) (h : ∀ w, (coxeterGraph M).Adj x w → w = b) :
    ((D1Aux.Hb M b).connectedComponentMk ⟨x, hx⟩).supp = {⟨x, hx⟩} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨s, hs, t, ht, hadj⟩ := D1Aux.boundary (D1Aux.Hb M b) (S := {⟨x, hx⟩}) (Set.mem_singleton _) hne
    (SimpleGraph.ConnectedComponent.eq.1 hy).symm
  rw [Set.mem_singleton_iff] at hs
  subst hs
  exact t.2 (h t.1 hadj)

theorem unitProof_D2K : UNIT_D2K := by
  classical
  intro B W _ M _ _ cs hirr
  obtain ⟨⟨htree, huniq, hdeg, hlab⟩, hone, hthree⟩ := D1.unitProof_D1 B W M cs hirr
  have h3 : ∀ b, D1.IsBranch M b → Nat.card (D1.Arm M b) = 3 := fun b hb => by rw [armCount M b htree, hdeg b hb]
  have hpart : ∀ (k : ℕ) (hk : 2 ≤ k) (e : B ≃ Fin (2 * k)), IsDn M (2 * k) e →
      D1.IsBranch M (e.symm ⟨2 * k - 3, by omega⟩) ∧ ∃ A₁ A₂ A₃ : D1.Arm M (e.symm ⟨2 * k - 3, by omega⟩), A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧ (∀ A, A = A₁ ∨ A = A₂ ∨ A = A₃) ∧
        A₁.supp.ncard = 1 ∧ A₂.supp.ncard = 1 ∧ A₃.supp.ncard = 2 * k - 3 := by
    intro k hk e he
    have hb := dn_branch (n := 2 * k) (by omega) he
    refine ⟨hb, ?_⟩
    generalize hbe : e.symm ⟨2 * k - 3, by omega⟩ = b at hb
    have hne : ∀ i : Fin (2 * k), (i : ℕ) ≠ 2 * k - 3 → e.symm i ≠ b := fun i hi h => by
      rw [← hbe] at h; exact hi (congrArg Fin.val (e.symm.injective h))
    have hlone : ∀ i : Fin (2 * k), 2 * k - 2 ≤ (i : ℕ) → ∀ w, (coxeterGraph M).Adj (e.symm i) w → w = b := fun i hi w hw => by
      have h1 := (dn_adj' he i (e w)).1 (by rwa [e.symm_apply_apply])
      have h2 := h1.2; have h4 : (i : ℕ) ≠ e w := fun h => h1.1 (Fin.ext h)
      have h5 := i.2
      unfold DnAdj at h2
      have h3 : (e w : ℕ) = 2 * k - 3 := by omega
      rw [← hbe, ← e.symm_apply_apply w]; congr 1; exact Fin.ext h3
    have n1 := hne ⟨2 * k - 2, by omega⟩ (by dsimp only; omega)
    have n2 := hne ⟨2 * k - 1, by omega⟩ (by dsimp only; omega)
    have n3 := hne ⟨2 * k - 4, by omega⟩ (by dsimp only; omega)
    have s1 := lone_arm n1 (hlone _ (by dsimp only; omega))
    have s2 := lone_arm n2 (hlone _ (by dsimp only; omega))
    let A₁ : D1.Arm M b := (D1Aux.Hb M b).connectedComponentMk ⟨_, n1⟩
    let A₂ : D1.Arm M b := (D1Aux.Hb M b).connectedComponentMk ⟨_, n2⟩
    let A₃ : D1.Arm M b := (D1Aux.Hb M b).connectedComponentMk ⟨_, n3⟩
    have d : ∀ {i j : Fin (2 * k)} (hi : e.symm i ≠ b) (hj : e.symm j ≠ b), (i : ℕ) ≠ j →
        ((D1Aux.Hb M b).connectedComponentMk ⟨_, hi⟩).supp = {⟨_, hi⟩} →
        (D1Aux.Hb M b).connectedComponentMk ⟨_, hi⟩ ≠ (D1Aux.Hb M b).connectedComponentMk ⟨_, hj⟩ := fun hi hj hij hs h => by
      have h1 : (⟨_, hj⟩ : ({b}ᶜ : Set B)) ∈ ((D1Aux.Hb M b).connectedComponentMk ⟨_, hi⟩).supp := h.symm
      rw [hs, Set.mem_singleton_iff] at h1
      exact hij (congrArg Fin.val (e.symm.injective (congrArg Subtype.val h1))).symm
    have d12 : A₁ ≠ A₂ := d n1 n2 (by dsimp only; omega) s1
    have d13 : A₁ ≠ A₃ := d n1 n3 (by dsimp only; omega) s1
    have d23 : A₂ ≠ A₃ := d n2 n3 (by dsimp only; omega) s2
    have hall : ∀ A : D1.Arm M b, A = A₁ ∨ A = A₂ ∨ A = A₃ := by
      have : Fintype (D1.Arm M b) := Fintype.ofFinite _
      have hc : ({A₁, A₂, A₃} : Finset (D1.Arm M b)) = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_eq_three.2 ⟨A₁, A₂, A₃, d12, d13, d23, rfl⟩, ← Nat.card_eq_fintype_card, h3 b hb])
      intro A
      have := Finset.mem_univ A
      rw [← hc] at this
      simpa using this
    have c1 : A₁.supp.ncard = 1 := by change ((D1Aux.Hb M b).connectedComponentMk ⟨_, n1⟩).supp.ncard = 1; rw [s1, Set.ncard_singleton]
    have c2 : A₂.supp.ncard = 1 := by change ((D1Aux.Hb M b).connectedComponentMk ⟨_, n2⟩).supp.ncard = 1; rw [s2, Set.ncard_singleton]
    have hcard := HXD9G.card_arms A₁ A₂ A₃ d12 d13 d23 hall
    rw [Fintype.card_congr e, Fintype.card_fin, c1, c2] at hcard
    exact ⟨A₁, A₂, A₃, d12, d13, d23, hall, c1, c2, by omega⟩
  refine ⟨fun b hb => ⟨h3 b hb, fun hodd => ?_⟩, ⟨?_, ?_⟩, hpart⟩
  · have : Fintype (D1.Arm M b) := Fintype.ofFinite _
    obtain ⟨x, y, z, hxy, hxz, hyz, hu⟩ := Finset.card_eq_three.1 (show (Finset.univ : Finset (D1.Arm M b)).card = 3 by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h3 b hb])
    have hall : ∀ C : D1.Arm M b, C = x ∨ C = y ∨ C = z := fun C => by have := Finset.mem_univ C; rw [hu] at this; simpa using this
    have hbig : ∀ P Q : D1.Arm M b, P ≠ Q → P.supp.ncard = 1 ∨ Q.supp.ncard = 1 := fun P Q hPQ => by
      by_contra hcon
      push Not at hcon
      exact hPQ (hthree b hb P Q (HXD9G.big_of_odd (hodd P) hcon.1) (HXD9G.big_of_odd (hodd Q) hcon.2))
    have fin : ∀ P Q R : D1.Arm M b, P ≠ Q → P ≠ R → Q ≠ R → (∀ C, C = P ∨ C = Q ∨ C = R) → P.supp.ncard = 1 → Q.supp.ncard = 1 →
        ∃ A₁ A₂ A₃ : D1.Arm M b, A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧ (∀ A, A = A₁ ∨ A = A₂ ∨ A = A₃) ∧
        A₁.supp.ncard = 1 ∧ A₂.supp.ncard = 1 ∧ Odd A₃.supp.ncard ∧ Fintype.card B = A₃.supp.ncard + 3 := fun P Q R h1 h2 h4 h5 h6 h7 =>
      ⟨P, Q, R, h1, h2, h4, h5, h6, h7, hodd R, by have := HXD9G.card_arms P Q R h1 h2 h4 h5; omega⟩
    by_cases hx : x.supp.ncard = 1
    · by_cases hy : y.supp.ncard = 1
      · exact fin x y z hxy hxz hyz hall hx hy
      · exact fin x z y hxz hxy hyz.symm (fun C => by rcases hall C with h | h | h <;> simp [h]) hx ((hbig y z hyz).resolve_left hy)
    · exact fin y z x hyz hxy.symm hxz.symm (fun C => by rcases hall C with h | h | h <;> simp [h]) ((hbig x y hxy).resolve_left hx) ((hbig x z hxz).resolve_left hx)
  · rintro ⟨b, hb, hodd⟩
    obtain ⟨k, y, f, f', hP, hcard⟩ := HXD9G.graph_data cs hirr b hb (h3 b hb) hodd
    have gr := HXD9G.gram (M := M) (hlab b hb)
    let ψ : Fin (2 * (k + 2)) → B := fun i => if (i : ℕ) = 2 * k + 3 then f' else if (i : ℕ) = 2 * k + 2 then f else y (2 * k + 1 - i)
    have gff : CoxeterMatrix.geometricForm M (simpleRoot f) (simpleRoot f) = 1 := by rw [gr, ite_eq_left rfl]
    have gff' : CoxeterMatrix.geometricForm M (simpleRoot f') (simpleRoot f') = 1 := by rw [gr, ite_eq_left rfl]
    have sy : ∀ x y : B →₀ ℝ, CoxeterMatrix.geometricForm M x y = CoxeterMatrix.geometricForm M y x := fun x y => Glue.geometricForm_comm x y
    have hg : ∀ i j : Fin (2 * (k + 2)), CoxeterMatrix.geometricForm M (simpleRoot (ψ i)) (simpleRoot (ψ j)) =
        if i = j then 1 else if DnAdj (2 * (k + 2)) (i + 1) (j + 1) then -1/2 else 0 := by
      intro i j
      have hi := i.2; have hj := j.2
      have hij : i = j ↔ (i : ℕ) = j := Fin.ext_iff
      have h23 : ¬ 2 * k + 2 = 2 * k + 3 := by omega
      simp only [hij, DnAdj, ψ]
      by_cases a1 : (i : ℕ) = 2 * k + 3 <;> by_cases a2 : (j : ℕ) = 2 * k + 3 <;>
        by_cases a3 : (i : ℕ) = 2 * k + 2 <;> by_cases a4 : (j : ℕ) = 2 * k + 2 <;>
        simp only [a1, a2, a3, a4, h23, ite_true, ite_false] <;> try omega
      all_goals first
        | (rw [gff']; rw [ite_eq_left (by omega)])
        | (rw [gff]; rw [ite_eq_left (by omega)])
        | (rw [hP.hcc]; split_ifs <;> first | rfl | omega)
        | (rw [sy, hP.hcc]; split_ifs <;> first | rfl | omega)
        | (rw [hP.hc' _ (by omega)]; split_ifs <;> first | rfl | omega)
        | (rw [hP.hc _ (by omega)]; split_ifs <;> first | rfl | omega)
        | (rw [sy, hP.hc' _ (by omega)]; split_ifs <;> first | rfl | omega)
        | (rw [sy, hP.hc _ (by omega)]; split_ifs <;> first | rfl | omega)
        | (rw [hP.hg _ _ (by omega) (by omega)]; split_ifs <;> first | rfl | omega | exact (ite_eq_left (by assumption)).symm | exact (ite_eq_right (by assumption)).symm)
    have hinj : Function.Injective ψ := fun i j h => by
      by_contra hne
      have := hg i j
      rw [h, gr, ite_eq_left rfl, ite_eq_right hne] at this
      split_ifs at this <;> norm_num at this
    have hbij : Function.Bijective ψ := (Fintype.bijective_iff_injective_and_card ψ).2 ⟨hinj, by rw [Fintype.card_fin, hcard]; ring⟩
    let E := Equiv.ofBijective ψ hbij
    refine ⟨k + 2, by omega, E.symm, fun u v => ?_⟩
    have hu : ψ (E.symm u) = u := E.apply_symm_apply u
    have hv : ψ (E.symm v) = v := E.apply_symm_apply v
    have h1 := hg (E.symm u) (E.symm v)
    rw [hu, hv, gr] at h1
    by_cases huv : u = v
    · rw [ite_eq_left huv, huv]; exact M.diagonal v
    · rw [ite_eq_right huv] at h1 ⊢
      rw [ite_eq_right (fun h => huv (E.symm.injective h))] at h1
      by_cases hD : DnAdj (2 * (k + 2)) (E.symm u + 1) (E.symm v + 1)
      · rw [ite_eq_left hD] at h1 ⊢
        have : (coxeterGraph M).Adj u v := by by_contra hh; rw [ite_eq_right hh] at h1; norm_num at h1
        exact hlab b hb u v this
      · rw [ite_eq_right hD] at h1 ⊢
        by_contra hh
        rw [ite_eq_left ((D1Aux.adj_iff M u v).2 ⟨huv, hh⟩)] at h1; norm_num at h1
  · rintro ⟨k, hk, e, he⟩
    obtain ⟨hb, A₁, A₂, A₃, -, -, -, hall, c1, c2, c3⟩ := hpart k hk e he
    refine ⟨_, hb, fun A => ?_⟩
    rcases hall A with rfl | rfl | rfl
    · rw [c1]; exact odd_one
    · rw [c2]; exact odd_one
    · rw [c3]; exact ⟨k - 2, by omega⟩

end Dn
end REM3

namespace REM3

/-- The correction as a signed count at a chamber with a chart cone of a new realised face. -/
def UNIT_COUNT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    F26.IsIrreducible M → 1 < Fintype.card B → ∀ (χ : F26.Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u → ∀ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C →
    ∀ (S : Finset (B →₀ ℝ)) (g' : W), R0.IsFree χ e S → R7.IsNew χ e q S → g' ∈ R0B.Stab cs q → R0B.IsRealised χ e u g' S →
    (∀ x ∈ R6.CellInt χ e g' S, R6.FaceAt cs q x = C) → ∀ D : Set (B →₀ ℝ), D3.IsLChamber cs q u D → C ⊆ D →
    ∀ (Δ : Finset (B →₀ ℝ)) (ev : (B →₀ ℝ) → (B →₀ ℝ)), S4.IsSimpleOfDq χ e q Δ → (∀ i ∈ Δ, ev i ∈ R0.VQ cs q) →
    (∀ i ∈ Δ, ∀ l ∈ Δ, E1.formP M i (ev l) = if i = l then 1 else 0) → ∀ wq : W, D3.IsLongestG χ e q wq →
    ∀ g ∈ R0B.Stab cs q, (F26.CoxeterSystem.geometricRepresentation cs g⁻¹) '' D ⊆ R2.Dq χ e q →
    ∃ T ⊆ Δ, (F26.CoxeterSystem.geometricRepresentation cs g⁻¹) '' D = D12S.coneT ev T ∧ (∀ i ∈ T, D12S.starF cs wq i = i) ∧
      open Classical in
      D2.corrK χ e Set.univ u = ∑ i ∈ (Δ \ T).filter (fun i => D12S.starF cs wq i = i), (if i ∈ D12S.D0 χ e Δ then -1 else 1 : ℤ)

open Classical in
theorem unitProof_COUNT : UNIT_COUNT := by
  intro B W _ M _ _ cs hirr hcard χ e q hq u hu C hC S g' hfree hnew hg' hreal hface D hD hCD Δ ev hΔ hev hdual wq hwq g hg hgD
  obtain ⟨-, -, -, -, -, -, h45⟩ := D3.unitProof_D3 B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev (by intro i hi l hl; rw [hdual i hi l hl]; congr) wq hwq
  obtain ⟨T, hTΔ, hTcone, hTstar, hTcard, hrays, -⟩ := h45 D hD g hg hgD
  refine ⟨T, hTΔ, hTcone, hTstar, ?_⟩
  have hN := D12.unitProof_D12 B W M cs hirr hcard χ e q hq u hu C hC S g' hfree hnew hg' hreal hface D hD hCD
  have hrays' : (D3.chartRays χ e q u D).ncard = (T \ D12S.D0 χ e Δ).card := hrays
  have eA := D12S.p1_proof B W M cs hirr hcard χ e q hq u hu Δ ev hΔ hev (by intro i hi l hl; rw [hdual i hi l hl]; congr) wq hwq
  have eB : Module.finrank ℝ (D2.fixK cs Set.univ u (-1)) = T.card := by rw [D12S.p2fix_proof B W M cs u, hTcard]
  have eΔ : ∑ i ∈ Δ.filter (fun i => D12S.starF cs wq i = i), D12S.sgn (D12S.D0 χ e Δ) i =
      ∑ i ∈ T, D12S.sgn (D12S.D0 χ e Δ) i + ∑ i ∈ (Δ \ T).filter (fun i => D12S.starF cs wq i = i), D12S.sgn (D12S.D0 χ e Δ) i := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sdiff hTΔ, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (show D12S.starF cs wq i = i from hTstar i hi)]
  have eT := D12S.sum_sgn (D12S.D0 χ e Δ) T
  change _ = ∑ i ∈ (Δ \ T).filter (fun i => D12S.starF cs wq i = i), D12S.sgn (D12S.D0 χ e Δ) i
  rw [eΔ, eT] at eA
  unfold D2.rK at hN
  rw [hrays', eB] at hN
  have eA' := congrArg (fun z : ℤ => (z : ℚ)) eA
  have : ((D2.corrK χ e Set.univ u : ℤ) : ℚ) = ((∑ i ∈ (Δ \ T).filter (fun i => D12S.starF cs wq i = i), D12S.sgn (D12S.D0 χ e Δ) i : ℤ) : ℚ) := by
    push_cast at eA' hN ⊢
    linarith
  exact_mod_cast this

section Norm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `U` is a plane of `Φ`: a two-dimensional subspace that holds two non-proportional roots. -/
def NPlane (Φ : Set E) (U : Submodule ℝ E) : Prop :=
  Module.finrank ℝ U = 2 ∧ ∃ α ∈ Φ, ∃ β ∈ Φ, α ∈ U ∧ β ∈ U ∧ ∀ c : ℝ, β ≠ c • α

/-- `β` is a basic root of the plane `U`: a positive root of `U` that is no positive combination of two non-proportional positive roots of `U`. -/
def NBasic (Pos : Set E) (U : Submodule ℝ E) (β : E) : Prop :=
  β ∈ Pos ∧ β ∈ U ∧ ∀ γ ∈ Pos, ∀ δ ∈ Pos, γ ∈ U → δ ∈ U → (∀ c : ℝ, δ ≠ c • γ) → ∀ s t : ℝ, 0 < s → 0 < t → β ≠ s • γ + t • δ

/-- `γ` is non-basic in the plane `U`. -/
def NNonbasic (Φ Pos : Set E) (U : Submodule ℝ E) (γ : E) : Prop := NPlane Φ U ∧ γ ∈ Pos ∧ γ ∈ U ∧ ¬ NBasic Pos U γ

/-- The wall of `γ`, for the choice `β₁` of a basic root in every plane. -/
def NWall (Φ Pos : Set E) (β₁ : Submodule ℝ E → E) (γ : E) : Set E :=
  {x | inner ℝ γ x = 0 ∧ ∀ U, NNonbasic Φ Pos U γ → inner ℝ (β₁ U) x ≤ 0}

/-- `N` is co-closed in planes. -/
def NCo (Φ Pos N : Set E) : Prop := N ⊆ Pos ∧ ∀ γ ∈ N, ∀ U, NNonbasic Φ Pos U γ → ∃ β ∈ N, NBasic Pos U β

/-- `O(N)`, the union of the walls of the roots of `N`. -/
def NOld (Φ Pos : Set E) (β₁ : Submodule ℝ E → E) (N : Set E) : Set E := {x | ∃ γ ∈ N, x ∈ NWall Φ Pos β₁ γ}

/-- The reflection of a non-zero vector. -/
noncomputable def nrefl (α x : E) : E := x - (2 * inner ℝ α x / inner ℝ α α) • α

/-- The rescaling `α ↦ √2 α / |α|`. -/
noncomputable def nsc (α : E) : E := (√2 / ‖α‖) • α

end Norm

/-- One norm is no restriction. -/
def UNIT_NORM : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ Pos : Set E), (0 : E) ∉ Φ → (∀ α ∈ Φ, ∀ x ∈ Φ, nrefl α x ∈ Φ) →
    (∀ α ∈ Φ, ∀ c : ℝ, c • α ∈ Φ → c = 1 ∨ c = -1) → Pos ⊆ Φ → (∀ α ∈ Pos, -α ∉ Pos) →
    let Φ' := nsc '' Φ
    let Pos' := nsc '' Pos
    (0 : E) ∉ Φ' ∧ (∀ α ∈ Φ', ∀ x ∈ Φ', nrefl α x ∈ Φ') ∧ (∀ α ∈ Φ', ∀ c : ℝ, c • α ∈ Φ' → c = 1 ∨ c = -1) ∧
    (∀ α ∈ Φ', inner ℝ α α = (2 : ℝ)) ∧ (∀ α ∈ Φ, nrefl (nsc α) = nrefl α) ∧ Set.InjOn nsc Φ ∧ (∀ α ∈ Pos', -α ∉ Pos') ∧
    (∀ U, NPlane Φ' U ↔ NPlane Φ U) ∧
    (∀ U, ∀ β ∈ Pos, NBasic Pos' U (nsc β) ↔ NBasic Pos U β) ∧
    (∀ U, ∀ γ ∈ Pos, NNonbasic Φ' Pos' U (nsc γ) ↔ NNonbasic Φ Pos U γ) ∧
    (∀ N ⊆ Pos, NCo Φ' Pos' (nsc '' N) ↔ NCo Φ Pos N) ∧
    ∀ β₁ : Submodule ℝ E → E, (∀ U γ, NNonbasic Φ Pos U γ → NBasic Pos U (β₁ U)) →
      (∀ U γ, NNonbasic Φ' Pos' U γ → NBasic Pos' U (nsc (β₁ U))) ∧
      (∀ γ ∈ Pos, NWall Φ' Pos' (fun U => nsc (β₁ U)) (nsc γ) = NWall Φ Pos β₁ γ) ∧
      (∀ N ⊆ Pos, NOld Φ' Pos' (fun U => nsc (β₁ U)) (nsc '' N) = NOld Φ Pos β₁ N) ∧
      ∀ Cy : E → Set E, (∀ y, ∀ γ ∈ Pos, (y ∈ NWall Φ Pos β₁ γ ↔ ∀ z ∈ Cy y, inner ℝ γ z = 0)) →
        ∀ y, ∀ γ ∈ Pos', (y ∈ NWall Φ' Pos' (fun U => nsc (β₁ U)) γ ↔ ∀ z ∈ Cy y, inner ℝ γ z = 0)

theorem unitProof_NORM : UNIT_NORM := by
  intro E _ _ Φ Pos h0 hst hred hPos hneg
  have hpos : ∀ α ∈ Φ, 0 < √2 / ‖α‖ := fun α hα => div_pos (by positivity) (norm_pos_iff.2 fun h => h0 (h ▸ hα))
  have hmem : ∀ (U : Submodule ℝ E), ∀ α ∈ Φ, nsc α ∈ U ↔ α ∈ U := fun U α hα => U.smul_mem_iff (hpos α hα).ne'
  have hin : ∀ α ∈ Φ, ∀ x, inner ℝ (nsc α) x = √2 / ‖α‖ * inner ℝ α x := fun α _ x => real_inner_smul_left _ _ _
  have hin0 : ∀ α ∈ Φ, ∀ x, inner ℝ (nsc α) x = 0 ↔ inner ℝ α x = 0 := fun α hα x => by
    rw [hin α hα, mul_eq_zero, or_iff_right (hpos α hα).ne']
  have hinle : ∀ α ∈ Φ, ∀ x, inner ℝ (nsc α) x ≤ 0 ↔ inner ℝ α x ≤ 0 := fun α hα x => by
    rw [hin α hα]; exact ⟨fun h => by by_contra hh; push Not at hh; exact absurd h (not_le.2 (mul_pos (hpos α hα) hh)), fun h => mul_nonpos_of_nonneg_of_nonpos (hpos α hα).le h⟩
  have hprop : ∀ α ∈ Φ, ∀ β ∈ Φ, (∀ c : ℝ, nsc β ≠ c • nsc α) ↔ ∀ c : ℝ, β ≠ c • α := fun α hα β hβ => by
    have a := (hpos α hα).ne'; have b := (hpos β hβ).ne'
    constructor
    · intro h c hc
      refine h (√2 / ‖β‖ * c * (√2 / ‖α‖)⁻¹) ?_
      unfold nsc; rw [smul_smul, inv_mul_cancel_right₀ a, ← smul_smul, ← hc]
    · intro h c hc
      refine h ((√2 / ‖β‖)⁻¹ * (c * (√2 / ‖α‖))) ?_
      rw [← smul_smul, ← smul_smul]; change β = _ • c • nsc α
      rw [← hc]; unfold nsc; rw [smul_smul, inv_mul_cancel₀ b, one_smul]
  have hself : ∀ α ∈ Φ, inner ℝ (nsc α) (nsc α) = (2 : ℝ) := fun α hα => by
    have hn : ‖α‖ ≠ 0 := fun h => h0 (norm_eq_zero.1 h ▸ hα)
    unfold nsc; rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; nlinarith [this]
  have hrefl : ∀ α ∈ Φ, nrefl (nsc α) = nrefl α := fun α hα => by
    funext x
    have hn : ‖α‖ ≠ 0 := fun h => h0 (norm_eq_zero.1 h ▸ hα)
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    unfold nrefl; rw [hself α hα, hin α hα, real_inner_self_eq_norm_sq]
    unfold nsc; rw [smul_smul]; congr 2
    have h1 : 2 * (√2 / ‖α‖ * inner ℝ α x) / 2 * (√2 / ‖α‖) = (√2 * √2) * inner ℝ α x / (‖α‖ * ‖α‖) := by ring
    rw [h1, hs, pow_two]
  have hnorm : ∀ α x : E, α ≠ 0 → ‖nrefl α x‖ = ‖x‖ := fun α x hα => by
    have hn : (inner ℝ α α : ℝ) ≠ 0 := inner_self_ne_zero.2 hα
    have h1 : ‖nrefl α x‖ ^ 2 = ‖x‖ ^ 2 := by
      unfold nrefl
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_left, real_inner_comm α x]
      field_simp; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have hsm : ∀ α ∈ Φ, ∀ x ∈ Φ, nrefl (nsc α) (nsc x) = nsc (nrefl α x) := fun α hα x _ => by
    rw [hrefl α hα]
    unfold nsc; rw [hnorm α x fun h => h0 (h ▸ hα)]
    unfold nrefl; rw [real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring
  have hinj : Set.InjOn nsc Φ := fun α hα β hβ h => by
    have a := (hpos α hα); have b := (hpos β hβ)
    have h1 : β = ((√2 / ‖β‖)⁻¹ * (√2 / ‖α‖)) • α := by
      rw [← smul_smul]; change β = _ • nsc α; rw [h]; unfold nsc; rw [smul_smul, inv_mul_cancel₀ b.ne', one_smul]
    have hc : 0 < (√2 / ‖β‖)⁻¹ * (√2 / ‖α‖) := mul_pos (inv_pos.2 b) a
    rcases hred α hα _ (h1 ▸ hβ) with h2 | h2
    · rw [h1, h2, one_smul]
    · rw [h2] at hc; norm_num at hc
  have hnscneg : ∀ α : E, nsc (-α) = -nsc α := fun α => by unfold nsc; rw [norm_neg, smul_neg]
  have hplane : ∀ U, NPlane (nsc '' Φ) U ↔ NPlane Φ U := fun U => by
    constructor
    · rintro ⟨h1, _, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, h2, h3, h4⟩
      exact ⟨h1, α, hα, β, hβ, (hmem U α hα).1 h2, (hmem U β hβ).1 h3, (hprop α hα β hβ).1 h4⟩
    · rintro ⟨h1, α, hα, β, hβ, h2, h3, h4⟩
      exact ⟨h1, _, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, (hmem U α hα).2 h2, (hmem U β hβ).2 h3, (hprop α hα β hβ).2 h4⟩
  have hbas : ∀ U, ∀ β ∈ Pos, NBasic (nsc '' Pos) U (nsc β) ↔ NBasic Pos U β := fun U β hβ => by
    have b := hpos β (hPos hβ)
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨hβ, (hmem U β (hPos hβ)).1 h1, fun γ hγ δ hδ hγU hδU hp s t hs ht heq => ?_⟩
      have c := hpos γ (hPos hγ); have d := hpos δ (hPos hδ)
      refine h2 _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ ((hmem U γ (hPos hγ)).2 hγU) ((hmem U δ (hPos hδ)).2 hδU) ((hprop γ (hPos hγ) δ (hPos hδ)).2 hp)
        (√2 / ‖β‖ * s * (√2 / ‖γ‖)⁻¹) (√2 / ‖β‖ * t * (√2 / ‖δ‖)⁻¹) (mul_pos (mul_pos b hs) (inv_pos.2 c)) (mul_pos (mul_pos b ht) (inv_pos.2 d)) ?_
      unfold nsc
      rw [smul_smul, smul_smul, inv_mul_cancel_right₀ c.ne', inv_mul_cancel_right₀ d.ne', ← smul_smul, ← smul_smul, ← smul_add, ← heq]
    · rintro ⟨-, h1, h2⟩
      refine ⟨⟨β, hβ, rfl⟩, (hmem U β (hPos hβ)).2 h1, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ hγU hδU hp s t hs ht heq
      have c := hpos γ (hPos hγ); have d := hpos δ (hPos hδ)
      refine h2 γ hγ δ hδ ((hmem U γ (hPos hγ)).1 hγU) ((hmem U δ (hPos hδ)).1 hδU) ((hprop γ (hPos hγ) δ (hPos hδ)).1 hp)
        ((√2 / ‖β‖)⁻¹ * (s * (√2 / ‖γ‖))) ((√2 / ‖β‖)⁻¹ * (t * (√2 / ‖δ‖))) (mul_pos (inv_pos.2 b) (mul_pos hs c)) (mul_pos (inv_pos.2 b) (mul_pos ht d)) ?_
      rw [← smul_smul, ← smul_smul, ← smul_smul, ← smul_smul, ← smul_add]
      change β = _ • (s • nsc γ + t • nsc δ)
      rw [← heq]; unfold nsc; rw [smul_smul, inv_mul_cancel₀ b.ne', one_smul]
  have hnon : ∀ U, ∀ γ ∈ Pos, NNonbasic (nsc '' Φ) (nsc '' Pos) U (nsc γ) ↔ NNonbasic Φ Pos U γ := fun U γ hγ => by
    unfold NNonbasic
    rw [hplane, hbas U γ hγ, hmem U γ (hPos hγ)]
    exact ⟨fun h => ⟨h.1, hγ, h.2.2⟩, fun h => ⟨h.1, ⟨γ, hγ, rfl⟩, h.2.2⟩⟩
  refine ⟨?_, ?_, ?_, ?_, hrefl, hinj, ?_, hplane, hbas, hnon, ?_, ?_⟩
  · rintro ⟨α, hα, h⟩
    have := hself α hα; rw [h, inner_zero_left] at this; norm_num at this
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨x, hx, rfl⟩
    rw [hsm α hα x hx]; exact ⟨_, hst α hα x hx, rfl⟩
  · rintro _ ⟨α, hα, rfl⟩ c ⟨β, hβ, h⟩
    have h1 := hself β hβ
    rw [h, real_inner_smul_left, real_inner_smul_right, hself α hα] at h1
    have : (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro _ ⟨α, hα, rfl⟩; exact hself α hα
  · rintro _ ⟨α, hα, rfl⟩ ⟨β, hβ, h⟩
    rw [← hnscneg] at h
    have hna : -α ∈ Φ := by
      have h1 := hst α (hPos hα) α (hPos hα)
      have hn : (inner ℝ α α : ℝ) ≠ 0 := inner_self_ne_zero.2 fun h => h0 (h ▸ hPos hα)
      have : nrefl α α = -α := by unfold nrefl; rw [mul_div_assoc, div_self hn, mul_one, two_smul]; abel
      rwa [this] at h1
    exact hneg α hα (hinj (hPos hβ) hna h ▸ hβ)
  · intro N hN
    constructor
    · rintro ⟨-, h⟩
      refine ⟨hN, fun γ hγ U hU => ?_⟩
      obtain ⟨_, ⟨β, hβ, rfl⟩, h1⟩ := h _ ⟨γ, hγ, rfl⟩ U ((hnon U γ (hN hγ)).2 hU)
      exact ⟨β, hβ, (hbas U β (hN hβ)).1 h1⟩
    · rintro ⟨-, h⟩
      refine ⟨Set.image_mono hN, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩ U hU
      obtain ⟨β, hβ, h1⟩ := h γ hγ U ((hnon U γ (hN hγ)).1 hU)
      exact ⟨_, ⟨β, hβ, rfl⟩, (hbas U β (hN hβ)).2 h1⟩
  · intro β₁ hβ₁
    have hwall : ∀ γ ∈ Pos, NWall (nsc '' Φ) (nsc '' Pos) (fun U => nsc (β₁ U)) (nsc γ) = NWall Φ Pos β₁ γ := fun γ hγ => by
      ext x
      unfold NWall
      simp only [Set.mem_ofPred_eq]
      rw [hin0 γ (hPos hγ)]
      refine and_congr_right fun _ => forall_congr' fun U => ?_
      rw [hnon U γ hγ]
      refine forall_congr' fun hU => hinle _ (hPos (hβ₁ U γ hU).1) x
    refine ⟨?_, hwall, fun N hN => ?_, fun Cy hCy y => ?_⟩
    · intro U γ hU
      obtain ⟨γ, hγ, rfl⟩ := hU.2.1
      have h1 := hβ₁ U γ ((hnon U γ hγ).1 hU)
      exact (hbas U _ h1.1).2 h1
    · ext x
      constructor
      · rintro ⟨_, ⟨γ, hγ, rfl⟩, h⟩; exact ⟨γ, hγ, by rwa [hwall γ (hN hγ)] at h⟩
      · rintro ⟨γ, hγ, h⟩; exact ⟨_, ⟨γ, hγ, rfl⟩, by rwa [hwall γ (hN hγ)]⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      rw [hwall γ hγ, hCy y γ hγ]
      exact forall_congr' fun z => forall_congr' fun _ => (hin0 γ (hPos hγ) z).symm

section Rot
open F1 F16 F18 P3HT

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The rotations. -/
def UNIT_ROT : Prop :=
  ∀ (Q : CoxFactor) (F : Refl),
    ((∀ v ∈ verts (cpf Q.cs Q.chi), R0 Q F v = Rx Q.chi v) ∨ ∀ v ∈ verts (cpf Q.cs Q.chi), R0 Q F (Rx Q.chi v) = v ∧ Rx Q.chi (R0 Q F v) = v) ∧
    (∀ (k : ℕ) (w : Q.G), IsSimpAut (cpf Q.cs Q.chi) (R0 Q F)^[k] ∧ IsSimpAut (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[k] (act Q.cs w v)) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k] (act Q.cs w v) = act Q.cs w ((R0 Q F)^[k] v)) ∧
    (NegOne Q → ∀ k : ℕ, (Q.chi.order + 2) / 2 < k → k ≤ Q.chi.order + 1 → ∀ w : Q.G, ∃ k' : ℕ, 0 < k' ∧ k' < (Q.chi.order + 2) / 2 ∧ ∃ w' : Q.G,
      orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[k] (act Q.cs w v)) = orbitC (cpf Q.cs Q.chi) (fun v => (R0 Q F)^[k'] (act Q.cs w' v))) ∧
    ∀ k : ℕ, ((Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))).im = 0 ↔
      (∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k] v = v) ∨
        Even Q.chi.order ∧ ∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k] v = (R0 Q F)^[(Q.chi.order + 2) / 2] v)

theorem im_zero (N k : ℕ) (hN : 0 < N) : (Complex.exp (2 * Real.pi * Complex.I * k / N)).im = 0 ↔ N ∣ 2 * k := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : (2 * Real.pi * Complex.I * k / N : ℂ) = ((2 * Real.pi * k / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_im, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (n : ℝ) * N = 2 * k := by
      have hp := Real.pi_ne_zero
      field_simp at hn
      linarith
    have h2 : n * N = 2 * k := by exact_mod_cast h1
    exact Int.natCast_dvd_natCast.1 ⟨n, by push_cast; rw [← h2]; ring⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : (2 : ℝ) * k = N * m := by exact_mod_cast hm
    field_simp
    push_cast
    linarith

theorem unitProof_ROT : UNIT_ROT := by
  intro Q F
  have hU := HXP3HT.p86 Q F
  have hpos : 0 < Q.chi.order := by unfold F16.Bicolouring.order; exact orderOf_pos _
  have hR : IsSimpAut (cpf Q.cs Q.chi) (R0 Q F) := by
    cases F
    · exact F56.Rot.isSimpAut_comp _ _ _ (F56.Base.fx_isSimpAut Q Refl.SR) (F56.Base.fx_isSimpAut Q Refl.S)
    · exact F56.Rot.isSimpAut_comp _ _ _ (F56.Base.fx_isSimpAut Q Refl.S) (F56.Base.fx_isSimpAut Q Refl.SR)
  have hper : ∀ k : ℕ, (∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[k] v = v) ↔ Q.chi.order + 2 ∣ k := by
    have hmul : ∀ q : ℕ, ∀ v ∈ verts (cpf Q.cs Q.chi), (R0 Q F)^[(Q.chi.order + 2) * q] v = v := fun q v hv => by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hU.1.1 v hv, ih]
    refine fun k => ⟨fun h => ?_, fun ⟨q, hq⟩ v hv => by rw [hq]; exact hmul q v hv⟩
    by_contra hnd
    obtain ⟨v, hv, hne⟩ := hU.1.2 _ (Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)) (Nat.mod_lt k (by omega))
    refine hne ?_
    have h2 := h v hv
    rw [← Nat.mod_add_div k (Q.chi.order + 2), Function.iterate_add_apply, hmul _ v hv] at h2
    exact h2
  refine ⟨?_, fun k w => ⟨F56.Rot.isSimpAut_iterate _ _ hR k, F56.Rot.isSimpAut_comp _ _ _ (F56.Rot.isSimpAut_iterate _ _ hR k) (F52.Shared.act_isSimpAut Q w),
    fun v hv => HXP3HT.r0_act Q F w k hv⟩, fun hn k hk hk' w => ?_, fun k => ?_⟩
  · cases F
    · right
      intro v hv
      refine ⟨?_, HXP3HT.r0_s Q hv⟩
      have h1 := HXP3HT.r0_mem Q Refl.S (F56.Base.rx_mem_verts Q hv)
      exact HXP3HT.rx_iter_inj Q 1 h1 hv (HXP3HT.r0_s Q (F56.Base.rx_mem_verts Q hv))
    · exact Or.inl fun v hv => HXP3HT.r0_sr Q hv
  · obtain ⟨⟨j, hj⟩, -, h⟩ := hU.2.2.1 hn
    refine ⟨k - (Q.chi.order + 2) / 2, by omega, by omega, w0 Q * w, ?_⟩
    refine F56.Base.orbitC_congr _ (cpf_isComplex Q.cs Q.chi) _ _ fun v hv => ?_
    have := (h w).2.1 (k - (Q.chi.order + 2) / 2) v hv
    rwa [Nat.sub_add_cancel hk.le] at this
  · have h1 := im_zero (Q.chi.order + 2) k (by omega)
    push_cast at h1
    rw [h1, hper]
    constructor
    · rintro ⟨m, hm⟩
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, by rw [hr] at hm; have : 2 * k = 2 * ((Q.chi.order + 2) * r) := by rw [hm]; ring
                            omega⟩
      · right
        have he : Even Q.chi.order := by
          by_contra ho
          rw [Nat.not_even_iff_odd] at ho
          have h2 : Odd ((Q.chi.order + 2) * m) := (ho.add_even even_two).mul ⟨r, hr⟩
          rw [← hm] at h2
          exact (Nat.not_odd_iff_even.2 (even_two_mul k)) h2
        refine ⟨he, fun v hv => ?_⟩
        obtain ⟨j, hj⟩ := he
        have h3 : k = (Q.chi.order + 2) / 2 + (Q.chi.order + 2) * r := by
          have h4 : (Q.chi.order + 2) / 2 = j + 1 := by omega
          have h5 : 2 * k = 2 * ((j + 1) + (Q.chi.order + 2) * r) := by rw [hm, hr, hj]; ring
          rw [h4]; omega
        rw [h3, Function.iterate_add_apply, (hper _).2 ⟨r, rfl⟩ v hv]
    · rintro (⟨m, hm⟩ | ⟨⟨j, hj⟩, h⟩)
      · exact ⟨2 * m, by rw [hm]; ring⟩
      · refine (hper (2 * k)).1 fun v hv => ?_
        have hmem := HXP3HT.r0_iter_mem Q F k hv
        rw [two_mul, Function.iterate_add_apply, h _ hmem, h v hv, ← Function.iterate_add_apply]
        have h4 : (Q.chi.order + 2) / 2 + (Q.chi.order + 2) / 2 = Q.chi.order + 2 := by omega
        rw [h4]; exact hU.1.1 v hv

end Rot
end REM3

namespace REM3

open F26

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The open chamber `w C`, `C` the dominant chamber. -/
def Chb {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (w : W) : Set (B →₀ ℝ) :=
  {x | ∃ p : B →₀ ℝ, (∀ k, 0 < E1.formP M (simpleRoot k) p) ∧ x = σ cs w p}

/-- `u ≤ v` in the weak order: the hyperplanes that separate `C` from `u C` separate `C` from `v C`. -/
def WLe {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (u v : W) : Prop :=
  W4B.invSet cs u ⊆ W4B.invSet cs v

/-- `a` is the join of `x` and `z` in the weak order. -/
def IsJn {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (x z a : W) : Prop :=
  WLe cs x a ∧ WLe cs z a ∧ ∀ b, WLe cs x b → WLe cs z b → WLe cs a b

/-- `a` is the meet of `x` and `z` in the weak order. -/
def IsMt {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (x z a : W) : Prop :=
  WLe cs a x ∧ WLe cs a z ∧ ∀ b, WLe cs b x → WLe cs b z → WLe cs b a

/-- `r` is a lattice congruence of the weak order. -/
def IsLCong {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (r : W → W → Prop) : Prop :=
  Equivalence r ∧ (∀ x y z a b, r x y → IsJn cs x z a → IsJn cs y z b → r a b) ∧ ∀ x y z a b, r x y → IsMt cs x z a → IsMt cs y z b → r a b

/-- The two examples `A₂` and `B₂`, for every rank-two group `I₂(m)`, `m ≥ 3`. -/
def UNIT_LATT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i j : B),
    (∀ k, k = i ∨ k = j) → i ≠ j → 3 ≤ M i j → χ.colour i = e →
    let c : ℝ := 2 * Real.cos (Real.pi / M i j)
    let δ : B →₀ ℝ := simpleRoot i + c • simpleRoot j
    let H : Set (B →₀ ℝ) := {x | 0 < E1.formP M (simpleRoot j) x}
    let P₁ : Set (B →₀ ℝ) := {x | E1.formP M (simpleRoot j) x < 0 ∧ 0 < E1.formP M δ x}
    let P₂ : Set (B →₀ ℝ) := {x | E1.formP M (simpleRoot j) x < 0 ∧ E1.formP M δ x < 0}
    (M i j = 3 → c = 1) ∧ (M i j = 4 → c = √2) ∧
    (∀ x y, E1.Eform (Glue.toF16 χ) e x y = x i * y i + x j * y j - c * (x i * y j)) ∧
    G2.Wall χ e (simpleRoot i) = {x | E1.formP M (simpleRoot i) x = 0} ∧
    G2.Wall χ e (simpleRoot j) = {x | E1.formP M (simpleRoot j) x = 0} ∧
    G2.Wall χ e δ = {x | E1.formP M δ x = 0 ∧ E1.formP M (simpleRoot j) x ≤ 0} ∧
    ∀ q ∈ Chb cs (cs.simple j * cs.simple i),
      R0.NQ cs q = {simpleRoot j, δ} ∧
      C1.ON χ e (R0.NQ cs q) = {x | E1.formP M (simpleRoot j) x = 0} ∪ {x | E1.formP M δ x = 0 ∧ E1.formP M (simpleRoot j) x ≤ 0} ∧
      (∀ Y, C2.IsPiece χ e (R0.NQ cs q) Y ↔ Y = H ∨ Y = P₁ ∨ Y = P₂) ∧ H ≠ P₁ ∧ H ≠ P₂ ∧ P₁ ≠ P₂ ∧
      Convex ℝ H ∧ Convex ℝ P₁ ∧ Convex ℝ P₂ ∧
      (Chb cs 1 ⊆ H ∧ Chb cs (cs.simple i) ⊆ H ∧ Chb cs (cs.simple i * cs.simple j) ⊆ H ∧
        (4 ≤ M i j → Chb cs (cs.simple i * cs.simple j * cs.simple i) ⊆ H)) ∧
      Chb cs (cs.simple j) ⊆ P₁ ∧
      (Chb cs (cs.simple j * cs.simple i) ⊆ P₂ ∧ Chb cs (F16.longest cs Set.univ) ⊆ P₂ ∧
        Chb cs (cs.simple j * cs.simple i * cs.simple j) ⊆ P₂) ∧
      ¬ ∃ r : W → W → Prop, IsLCong cs r ∧ ∀ u v, r u v ↔ ∃ Y, C2.IsPiece χ e (R0.NQ cs q) Y ∧ Chb cs u ⊆ Y ∧ Chb cs v ⊆ Y

section R2
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem fadd (x y z : B →₀ ℝ) : E1.formP M (x + y) z = E1.formP M x z + E1.formP M y z := by unfold E1.formP; rw [map_add, LinearMap.add_apply]; ring
theorem fsmul (t : ℝ) (y z : B →₀ ℝ) : E1.formP M (t • y) z = t * E1.formP M y z := by unfold E1.formP; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
theorem fnegl (y z : B →₀ ℝ) : E1.formP M (-y) z = -E1.formP M y z := by unfold E1.formP; rw [map_neg, LinearMap.neg_apply]; ring
theorem faddr (x y z : B →₀ ℝ) : E1.formP M z (x + y) = E1.formP M z x + E1.formP M z y := by unfold E1.formP; rw [map_add]; ring
theorem fsmulr (t : ℝ) (y z : B →₀ ℝ) : E1.formP M z (t • y) = t * E1.formP M z y := by unfold E1.formP; rw [map_smul, smul_eq_mul]; ring

theorem refl_s (k : B) (x : B →₀ ℝ) : σ cs (cs.simple k) x = x - E1.formP M (simpleRoot k) x • simpleRoot k := by
  rw [Glue.geometricRepresentation_simple_apply]; rfl

theorem f_self (k : B) : E1.formP M (simpleRoot k) (simpleRoot k) = 2 := by
  unfold E1.formP
  have : CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 1 := Glue.geometricForm_simpleRoot_self k
  change (2:ℝ) * CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = 2
  rw [this]; ring

theorem dom_pos {p : B →₀ ℝ} (hp : ∀ k, 0 < E1.formP M (simpleRoot k) p) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) : 0 < E1.formP M γ p := by
  classical
  have h1 : γ = ∑ k, γ k • simpleRoot k := by
    ext l
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single l]
    · simp [simpleRoot]
    · intro k _ hk; simp [simpleRoot, Finsupp.single_eq_of_ne (Ne.symm hk)]
    · intro h; exact absurd (Finset.mem_univ l) h
  have h2 : E1.formP M γ p = ∑ k, γ k * E1.formP M (simpleRoot k) p := by
    conv_lhs => rw [h1]
    have : ∀ s : Finset B, E1.formP M (∑ k ∈ s, γ k • simpleRoot k) p = ∑ k ∈ s, γ k * E1.formP M (simpleRoot k) p := by
      intro s
      induction s using Finset.induction_on with
      | empty => unfold E1.formP; simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fadd, fsmul, ih]
    exact this _
  rw [h2]
  have h0 : ∃ k, γ k ≠ 0 := by
    by_contra h; push Not at h
    have : γ = 0 := by ext k; exact h k
    have h3 := HXG2Aux.form_root cs hγ.1
    rw [this] at h3; unfold E1.formP at h3; simp at h3
  obtain ⟨k, hk⟩ := h0
  refine Finset.sum_pos' (fun l _ => mul_nonneg (hγ.2 l) (hp l).le) ⟨k, Finset.mem_univ k, mul_pos (lt_of_le_of_ne (hγ.2 k) (Ne.symm hk)) (hp k)⟩

theorem root_cases {γ : B →₀ ℝ} (hγ : γ ∈ roots cs) : γ ∈ positiveRoots cs ∨ -γ ∈ positiveRoots cs := by
  rcases (Glue.root_nonneg_or_nonpos cs γ hγ).1 with h | h
  · exact Or.inl ⟨hγ, h⟩
  · exact Or.inr ⟨(Glue.neg_mem_roots_iff cs γ).2 hγ, fun k => by rw [Finsupp.neg_apply]; linarith [h k]⟩

theorem not_pos_neg {γ : B →₀ ℝ} (h1 : γ ∈ positiveRoots cs) (h2 : -γ ∈ positiveRoots cs) : False := by
  refine (Glue.root_nonneg_or_nonpos cs γ h1.1).2 ⟨h1.2, fun k => ?_⟩
  have := h2.2 k; rw [Finsupp.neg_apply] at this; linarith

/-- the sign of a root on a chamber -/
theorem ch_sign {w : W} {x : B →₀ ℝ} (hx : x ∈ Chb cs w) {γ : B →₀ ℝ} (h : σ cs w⁻¹ γ ∈ positiveRoots cs) : 0 < E1.formP M γ x := by
  obtain ⟨p, hp, rfl⟩ := hx
  have := dom_pos hp h
  rwa [← HXR5.fP_rep cs w, show σ cs w (σ cs w⁻¹ γ) = γ by rw [← Glue.geometricRepresentation_mul_apply, mul_inv_cancel]; exact Glue.geometricRepresentation_one_apply cs γ] at this

theorem ch_sign' {w : W} {x : B →₀ ℝ} (hx : x ∈ Chb cs w) {γ : B →₀ ℝ} (h : -σ cs w⁻¹ γ ∈ positiveRoots cs) : E1.formP M γ x < 0 := by
  have := ch_sign hx (γ := -γ) (by rwa [map_neg])
  rw [fnegl] at this; linarith

theorem w0_inv {γ : B →₀ ℝ} (h : γ ∈ positiveRoots cs) : -σ cs (F16.longest cs Set.univ)⁻¹ γ ∈ positiveRoots cs := by
  have h1 : ∀ x, σ cs (F16.longest cs Set.univ)⁻¹ x = σ cs (F16.longest cs Set.univ) x := fun x => by
    classical
    have h2 : σ cs (F16.longest cs Set.univ) (σ cs (F16.longest cs Set.univ) x) = x := by
      have := th_inv cs x
      unfold P3TAU.thetaV at this
      rw [map_neg, neg_neg] at this; exact this
    conv_lhs => rw [← h2]
    rw [← Glue.geometricRepresentation_mul_apply, inv_mul_cancel]; exact Glue.geometricRepresentation_one_apply cs _
  rw [h1]
  classical
  exact th_pos cs h

omit [Finite W] in
theorem comp_eq {A U V : Set (B → ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hA : A = U ∪ V) (hc : Convex ℝ U) {x : B → ℝ} (hx : x ∈ U) :
    connectedComponentIn A x = U := by
  have hxA : x ∈ A := by rw [hA]; exact Or.inl hx
  refine Set.Subset.antisymm ?_ ?_
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV ?_ ⟨x, mem_connectedComponentIn hxA, hx⟩
    rw [← hA]; exact connectedComponentIn_subset A x
  · exact hc.isPreconnected.subset_connectedComponentIn hx (by rw [hA]; exact Set.subset_union_left)

end R2

set_option maxHeartbeats 2000000 in
theorem unitProof_LATT : UNIT_LATT := by
  classical
  intro B W _ M _ _ cs χ e i j hU hij hm hi c δ H P₁ P₂
  have hj : χ.colour j ≠ e := by
    intro h
    have h1 := χ.comm i j (hi.trans h.symm)
    have h2 : M i j = 2 := by
      have := HXE1Aux.G_same (χ := Glue.toF16 χ) (k := i) (l := j) hij (hi.trans h.symm)
      have h3 : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / M i j) := by
        rw [Glue.geometricForm_simpleRoot_simpleRoot]
      have h4 : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
        have h5 : (2:ℝ) * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := this
        linarith
      have := D1Aux.cos_ge_half hm
      rw [h3] at h4; linarith
    omega
  have hc1 : 1 ≤ c := by have := D1Aux.cos_ge_half hm; change 1 ≤ 2 * Real.cos (Real.pi / M i j); linarith
  have fij : E1.formP M (simpleRoot i) (simpleRoot j) = -c := by
    unfold E1.formP
    have : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / M i j) := by
      rw [Glue.geometricForm_simpleRoot_simpleRoot]
    change 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(2 * Real.cos (Real.pi / M i j))
    rw [this]; ring
  have fji : E1.formP M (simpleRoot j) (simpleRoot i) = -c := by rw [S2Aux.formP_comm]; exact fij
  have fii := f_self (M := M) i
  have fjj := f_self (M := M) j
  have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have ejj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
  have eij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  have hext : ∀ {x y : B →₀ ℝ}, x i = y i → x j = y j → x = y := fun h1 h2 => by
    ext k; rcases hU k with rfl | rfl <;> assumption
  have hδ : σ cs (cs.simple j) (simpleRoot i) = δ := by rw [refl_s, fji]; change _ = simpleRoot i + c • simpleRoot j; module
  have hpi := Glue.simpleRoot_mem_positiveRoots cs i
  have hpj := Glue.simpleRoot_mem_positiveRoots cs j
  have hiej : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot j := fun h => by have := DFunLike.congr_fun h i; rw [eii, eji] at this; exact one_ne_zero this
  have hpδ : δ ∈ positiveRoots cs := hδ ▸ (Glue.simple_apply_mem_positiveRoots cs j hpi hiej).1
  have hδi : δ i = 1 := by change (simpleRoot i + c • simpleRoot j : B →₀ ℝ) i = 1; rw [Finsupp.add_apply, Finsupp.smul_apply, eii, eji]; simp
  have hδj : δ j = c := by change (simpleRoot i + c • simpleRoot j : B →₀ ℝ) j = c; rw [Finsupp.add_apply, Finsupp.smul_apply, eij, ejj]; simp
  have hδni : δ ≠ simpleRoot i := fun h => by have := DFunLike.congr_fun h j; rw [hδj, eij] at this; linarith
  have hδnj : δ ≠ simpleRoot j := fun h => by have := DFunLike.congr_fun h i; rw [hδi, eji] at this; exact one_ne_zero this
  have hE : ∀ x y, E1.Eform (Glue.toF16 χ) e x y = x i * y i + x j * y j - c * (x i * y j) := fun x y => by
    unfold E1.Eform
    have h1 : (Finset.univ : Finset B) = {i, j} := by ext k; simp [hU k]
    have h2 : (Finset.univ.filter fun k => (Glue.toF16 χ).colour k = e) = {i} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (hU k).resolve_right fun h' => hj (h' ▸ h), fun h => h ▸ hi⟩
    have h3 : (Finset.univ.filter fun k => (Glue.toF16 χ).colour k = !e) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; refine (hU k).resolve_left fun h' => ?_
        rw [h'] at h; have h4 : χ.colour i = !e := h; rw [hi] at h4; cases e <;> cases h4
      · intro h; rw [h]; change χ.colour j = !e; revert hj; cases χ.colour j <;> cases e <;> simp
    rw [h2, h3, h1, Finset.sum_pair hij, Finset.sum_singleton, Finset.sum_singleton]; have h9 : E1.formP M (F16.simpleRoot i) (F16.simpleRoot j) = -c := fij
    rw [h9]; ring
  have hwi : G2.Wall χ e (simpleRoot i) = {x | E1.formP M (simpleRoot i) x = 0} := (unitProof_WALLS B W M cs χ e).2.2.1 i
  have hwj : G2.Wall χ e (simpleRoot j) = {x | E1.formP M (simpleRoot j) x = 0} := (unitProof_WALLS B W M cs χ e).2.2.1 j
  have hfr : Module.finrank ℝ (B →₀ ℝ) = 2 := by
    rw [Module.finrank_finsupp_self]
    have h1 : (Finset.univ : Finset B) = {i, j} := by ext k; simp [hU k]
    rw [← Finset.card_univ, h1, Finset.card_pair hij]
  have hlin : LinearIndependent ℝ ![(simpleRoot i : B →₀ ℝ), simpleRoot j] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := DFunLike.congr_fun h i
    have h2 := DFunLike.congr_fun h j
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eii, eji] at h1
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eij, ejj] at h2
    simp at h1 h2; exact ⟨h1, h2⟩
  have hall : ∀ Ψ, G1.IsPlane (cs := cs) Ψ → Ψ = roots cs := by
    rintro Ψ ⟨U, h1, -, rfl⟩
    have : U = ⊤ := Submodule.eq_top_of_finrank_eq (h1.trans hfr.symm)
    subst this; ext γ; simp
  have hPl : G1.IsPlane (cs := cs) (roots cs) := ⟨⊤, by rw [finrank_top]; exact hfr, ⟨_, hpi.1, _, hpj.1, trivial, trivial, hlin⟩, by ext γ; simp⟩
  have hbi : G1.IsBasic cs (roots cs) (simpleRoot i) := by by_contra h; exact simple_not_nb cs i _ ⟨hpi.1, hpi, h⟩
  have hbj : G1.IsBasic cs (roots cs) (simpleRoot j) := by by_contra h; exact simple_not_nb cs j _ ⟨hpj.1, hpj, h⟩
  have hnb : G1.IsNonBasic cs (roots cs) δ := by
    refine ⟨hpδ.1, hpδ, fun h => h.2.2 ⟨{simpleRoot i, simpleRoot j}, fun b => if b = simpleRoot i then 1 else c, ?_, ?_⟩⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨hpi.1, hpi, hδni.symm, by dsimp only; rw [ite_eq_left rfl]; norm_num⟩
      · rw [Finset.mem_singleton.1 hb]; exact ⟨hpj.1, hpj, hδnj.symm, by dsimp only; rw [ite_eq_right hiej.symm]; linarith⟩
    · rw [Finset.sum_pair hiej]; dsimp only; rw [ite_eq_left rfl, ite_eq_right hiej.symm, one_smul]
  obtain ⟨b₁, b₂, hb12, hbas, hE1, -⟩ := G1.unitProof_G1 B W M cs χ e _ hPl ⟨δ, hnb⟩
  have hEij : E1.Eform (Glue.toF16 χ) e (simpleRoot i) (simpleRoot j) = -c := by rw [hE, eii, eij, eji, ejj]; ring
  have hEji : E1.Eform (Glue.toF16 χ) e (simpleRoot j) (simpleRoot i) = 0 := by rw [hE, eii, eij, eji, ejj]; ring
  have hfirst : ∀ b, G2.IsFirst χ e (roots cs) b ↔ b = simpleRoot j := by
    have hb' : ∀ b, G1.IsBasic cs (roots cs) b → b = simpleRoot i ∨ b = simpleRoot j := fun b hb => by
      have h1 := (hbas _).1 hbi; have h2 := (hbas _).1 hbj; have h3 := (hbas _).1 hb
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      all_goals first
        | exact absurd (h1.trans h2.symm) hiej
        | exact Or.inl (h3.trans h1.symm)
        | exact Or.inr (h3.trans h2.symm)
    intro b
    constructor
    · rintro ⟨h1, b', h2, h3, h4⟩
      rcases hb' b h1 with rfl | rfl
      · rcases hb' b' h2 with rfl | rfl
        · exact absurd rfl h3
        · rw [hEji] at h4; exact absurd h4 (lt_irrefl _)
      · rfl
    · rintro rfl; exact ⟨hbj, _, hbi, hiej, by rw [hEij]; linarith⟩
  have hwδ : G2.Wall χ e δ = {x | E1.formP M δ x = 0 ∧ E1.formP M (simpleRoot j) x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 _ hPl hnb _ ((hfirst _).2 rfl)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun Ψ hΨ _ b hb => by rw [hall Ψ hΨ, hfirst] at hb; rw [hb]; exact h2⟩
  refine ⟨fun h => ?_, fun h => ?_, hE, hwi, hwj, hwδ, ?_⟩
  · change 2 * Real.cos (Real.pi / M i j) = 1; rw [h]; push_cast; rw [Real.cos_pi_div_three]; norm_num
  · change 2 * Real.cos (Real.pi / M i j) = √2; rw [h]; push_cast; rw [Real.cos_pi_div_four]; ring
  intro q hq
  have inv2 : ∀ (a b : W) (x : B →₀ ℝ), σ cs (a * b)⁻¹ x = σ cs b⁻¹ (σ cs a⁻¹ x) := fun a b x => by rw [mul_inv_rev, Glue.geometricRepresentation_mul_apply]
  have sinv : ∀ (k : B) (x : B →₀ ℝ), σ cs (cs.simple k)⁻¹ x = σ cs (cs.simple k) x := fun k x => by rw [cs.inv_simple]
  have sself : ∀ k, σ cs (cs.simple k) (simpleRoot k) = -simpleRoot k := fun k => by rw [refl_s, f_self]; module
  have ss : ∀ (k : B) x, σ cs (cs.simple k) (σ cs (cs.simple k) x) = x := fun k x => by
    rw [← Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self]; exact Glue.geometricRepresentation_one_apply cs x
  have hsδ : σ cs (cs.simple j) δ = simpleRoot i := by rw [← hδ, ss]
  have hδ' : σ cs (cs.simple i) (simpleRoot j) ∈ positiveRoots cs := (Glue.simple_apply_mem_positiveRoots cs i hpj hiej.symm).1
  have hδ'i : (σ cs (cs.simple i) (simpleRoot j)) i = c := by rw [refl_s, fij, Finsupp.sub_apply, Finsupp.smul_apply, eii, eji]; simp
  have hδ'j : (σ cs (cs.simple i) (simpleRoot j)) j = 1 := by rw [refl_s, fij, Finsupp.sub_apply, Finsupp.smul_apply, eij, ejj]; simp
  have hNQ : R0.NQ cs q = {simpleRoot j, δ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      have h3 : γ ≠ simpleRoot j := fun h => hne (Or.inl h)
      have h4 : γ ≠ δ := fun h => hne (Or.inr h)
      have h5 := (Glue.simple_apply_mem_positiveRoots cs j h1 h3).1
      have h6 : σ cs (cs.simple j) γ ≠ simpleRoot i := fun h => h4 (by rw [← hδ, ← h, ss])
      have h7 := (Glue.simple_apply_mem_positiveRoots cs i h5 h6).1
      have := ch_sign hq (γ := γ) (by rw [inv2, sinv, sinv]; exact h7)
      linarith
    · rintro (rfl | rfl)
      · exact ⟨hpj, ch_sign' hq (by rw [inv2, sinv, sinv, sself, map_neg, neg_neg]; exact hδ')⟩
      · exact ⟨hpδ, ch_sign' hq (by rw [inv2, sinv, sinv, hsδ, sself, neg_neg]; exact hpi)⟩
  have hON : C1.ON χ e (R0.NQ cs q) = {x | E1.formP M (simpleRoot j) x = 0} ∪ {x | E1.formP M δ x = 0 ∧ E1.formP M (simpleRoot j) x ≤ 0} := by
    rw [hNQ]; unfold C1.ON; rw [Set.biUnion_pair, hwj, hwδ]
  -- the three open convex sets in coordinates
  let co : (B →₀ ℝ) → (B → ℝ) := fun z => z
  let f : (B →₀ ℝ) → (B → ℝ) →ₗ[ℝ] ℝ := fun γ => ((2:ℝ) • CoxeterMatrix.geometricForm M γ).comp (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.toLinearMap
  have hf : ∀ γ z, f γ (co z) = E1.formP M γ z := fun γ z => by
    change (2:ℝ) • CoxeterMatrix.geometricForm M γ ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm (z : B → ℝ)) = 2 * CoxeterMatrix.geometricForm M γ z
    rw [smul_eq_mul]; congr 2; ext k; rfl
  have hfc : ∀ γ, Continuous (f γ) := fun γ => LinearMap.continuous_of_finiteDimensional _
  have hco : ∀ y : B → ℝ, ∃ z : B →₀ ℝ, co z = y := fun y => ⟨Finsupp.equivFunOnFinite.symm y, by ext k; rfl⟩
  let H' : Set (B → ℝ) := {y | 0 < f (simpleRoot j) y}
  let P₁' : Set (B → ℝ) := {y | f (simpleRoot j) y < 0 ∧ 0 < f δ y}
  let P₂' : Set (B → ℝ) := {y | f (simpleRoot j) y < 0 ∧ f δ y < 0}
  have oH : IsOpen H' := isOpen_lt continuous_const (hfc _)
  have oP₁ : IsOpen P₁' := (isOpen_lt (hfc _) continuous_const).inter (isOpen_lt continuous_const (hfc _))
  have oP₂ : IsOpen P₂' := (isOpen_lt (hfc _) continuous_const).inter (isOpen_lt (hfc _) continuous_const)
  have cH : Convex ℝ H' := convex_halfSpace_gt (f _).isLinear 0
  have cP₁ : Convex ℝ P₁' := (convex_halfSpace_lt (f _).isLinear 0).inter (convex_halfSpace_gt (f _).isLinear 0)
  have cP₂ : Convex ℝ P₂' := (convex_halfSpace_lt (f _).isLinear 0).inter (convex_halfSpace_lt (f _).isLinear 0)
  have hA : (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ = H' ∪ (P₁' ∪ P₂') := by
    ext y
    obtain ⟨z, rfl⟩ := hco y
    have h1 : co z ∈ (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ ↔ z ∉ C1.ON χ e (R0.NQ cs q) := by
      constructor
      · rintro ⟨z', h, h'⟩; rwa [← (DFunLike.coe_injective h' : z' = z)]
      · exact fun h => ⟨z, h, rfl⟩
    rw [h1, hON]
    simp only [Set.mem_union, Set.mem_ofPred_eq, H', P₁', P₂', hf, not_or, not_and, not_le]
    constructor
    · rintro ⟨h2, h3⟩
      rcases lt_or_gt_of_ne h2 with h4 | h4
      · rcases lt_trichotomy (E1.formP M δ z) 0 with h5 | h5 | h5
        · exact Or.inr (Or.inr ⟨h4, h5⟩)
        · exact absurd (h3 h5) (not_lt.2 h4.le)
        · exact Or.inr (Or.inl ⟨h4, h5⟩)
      · exact Or.inl h4
    · rintro (h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩)
      · exact ⟨h2.ne', fun _ => h2⟩
      · exact ⟨h2.ne, fun h => absurd h h3.ne'⟩
      · exact ⟨h2.ne, fun h => absurd h h3.ne⟩
  have d1 : Disjoint H' (P₁' ∪ P₂') := Set.disjoint_left.2 fun y h h' => by
    rcases h' with h' | h' <;> exact absurd h (not_lt.2 h'.1.le)
  have d2 : Disjoint P₁' (H' ∪ P₂') := Set.disjoint_left.2 fun y h h' => by
    rcases h' with h' | h'
    · exact absurd h' (not_lt.2 h.1.le)
    · exact absurd h.2 (not_lt.2 h'.2.le)
  have d3 : Disjoint P₂' (H' ∪ P₁') := Set.disjoint_left.2 fun y h h' => by
    rcases h' with h' | h'
    · exact absurd h' (not_lt.2 h.1.le)
    · exact absurd h'.2 (not_lt.2 h.2.le)
  have pull : ∀ (Z' : Set (B → ℝ)) (Z : Set (B →₀ ℝ)), (∀ z, co z ∈ Z' ↔ z ∈ Z) → {y : B →₀ ℝ | (y : B → ℝ) ∈ Z'} = Z := fun Z' Z h => by ext z; exact h z
  have eH : {y : B →₀ ℝ | (y : B → ℝ) ∈ H'} = H := pull _ _ fun z => by simp only [H', H, Set.mem_ofPred_eq, hf]
  have eP₁ : {y : B →₀ ℝ | (y : B → ℝ) ∈ P₁'} = P₁ := pull _ _ fun z => by simp only [P₁', P₁, Set.mem_ofPred_eq, hf]
  have eP₂ : {y : B →₀ ℝ | (y : B → ℝ) ∈ P₂'} = P₂ := pull _ _ fun z => by simp only [P₂', P₂, Set.mem_ofPred_eq, hf]
  have chH1 : Chb cs 1 ⊆ H := fun x hx => ch_sign hx (by rw [inv_one, show σ cs 1 (simpleRoot j) = simpleRoot j from Glue.geometricRepresentation_one_apply cs _]; exact hpj)
  have chHi : Chb cs (cs.simple i) ⊆ H := fun x hx => ch_sign hx (by rw [sinv]; exact hδ')
  have hδ'ne : σ cs (cs.simple i) (simpleRoot j) ≠ simpleRoot j := fun h => by have := DFunLike.congr_fun h i; rw [hδ'i, eji] at this; linarith
  have chHij : Chb cs (cs.simple i * cs.simple j) ⊆ H := fun x hx => ch_sign hx (by
    rw [inv2, sinv, sinv]; exact (Glue.simple_apply_mem_positiveRoots cs j hδ' hδ'ne).1)
  have cge : 4 ≤ M i j → √2 ≤ c := fun h => by have := D1Aux.cos_ge_sqrt h; change _ ≤ 2 * Real.cos (Real.pi / M i j); linarith
  have c2 : 4 ≤ M i j → 2 ≤ c * c := fun h => by
    have h1 := cge h; have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
  have chP₁ : Chb cs (cs.simple j) ⊆ P₁ := fun x hx =>
    ⟨ch_sign' hx (by rw [sinv, sself, neg_neg]; exact hpj), ch_sign hx (by rw [sinv, hsδ]; exact hpi)⟩
  have chP₂ : Chb cs (cs.simple j * cs.simple i) ⊆ P₂ := fun x hx =>
    ⟨ch_sign' hx (by rw [inv2, sinv, sinv, sself, map_neg, neg_neg]; exact hδ'), ch_sign' hx (by rw [inv2, sinv, sinv, hsδ, sself, neg_neg]; exact hpi)⟩
  have chP₂0 : Chb cs (F16.longest cs Set.univ) ⊆ P₂ := fun x hx => ⟨ch_sign' hx (w0_inv hpj), ch_sign' hx (w0_inv hpδ)⟩
  obtain ⟨ρ, hρ⟩ := S3Aux.exists_rho cs
  have hne : ∀ w, (Chb cs w).Nonempty := fun w => ⟨_, ρ, fun k => hρ _ (Glue.simpleRoot_mem_positiveRoots cs k), rfl⟩
  have nHP₁ : ∀ x, x ∈ H → x ∈ P₁ → False := fun x h h' => absurd h (not_lt.2 h'.1.le)
  have nHP₂ : ∀ x, x ∈ H → x ∈ P₂ → False := fun x h h' => absurd h (not_lt.2 h'.1.le)
  have nP₁P₂ : ∀ x, x ∈ P₁ → x ∈ P₂ → False := fun x h h' => absurd h.2 (not_lt.2 h'.2.le)
  obtain ⟨x1, hx1⟩ := hne 1
  obtain ⟨xj, hxj⟩ := hne (cs.simple j)
  obtain ⟨x0, hx0⟩ := hne (F16.longest cs Set.univ)
  have hpc : ∀ Y, C2.IsPiece χ e (R0.NQ cs q) Y ↔ Y = H ∨ Y = P₁ ∨ Y = P₂ := by
    intro Y
    have kH : ∀ x, x ∈ H → {y : B →₀ ℝ | (y : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (x : B → ℝ)} = H := fun x hx => by
      rw [hA, comp_eq oH (oP₁.union oP₂) d1 rfl cH (x := (x : B → ℝ)) (by rw [← eH] at hx; exact hx)]; exact eH
    have kP₁ : ∀ x, x ∈ P₁ → {y : B →₀ ℝ | (y : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (x : B → ℝ)} = P₁ := fun x hx => by
      rw [hA, comp_eq oP₁ (oH.union oP₂) d2 (by ext y; simp only [Set.mem_union]; tauto) cP₁ (x := (x : B → ℝ)) (by rw [← eP₁] at hx; exact hx)]; exact eP₁
    have kP₂ : ∀ x, x ∈ P₂ → {y : B →₀ ℝ | (y : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ) (x : B → ℝ)} = P₂ := fun x hx => by
      rw [hA, comp_eq oP₂ (oH.union oP₁) d3 (by ext y; simp only [Set.mem_union]; tauto) cP₂ (x := (x : B → ℝ)) (by rw [← eP₂] at hx; exact hx)]; exact eP₂
    have hmem : ∀ x : B →₀ ℝ, x ∉ C1.ON χ e (R0.NQ cs q) ↔ x ∈ H ∨ x ∈ P₁ ∨ x ∈ P₂ := fun x => by
      have h1 : (x : B → ℝ) ∈ (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e (R0.NQ cs q))ᶜ ↔ x ∉ C1.ON χ e (R0.NQ cs q) := by
        constructor
        · rintro ⟨z', h, h'⟩; rwa [← (DFunLike.coe_injective h' : z' = x)]
        · exact fun h => ⟨x, h, rfl⟩
      rw [← h1, hA, ← eH, ← eP₁, ← eP₂]; rfl
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hmem x).1 hx with h | h | h
      · exact Or.inl (kH x h)
      · exact Or.inr (Or.inl (kP₁ x h))
      · exact Or.inr (Or.inr (kP₂ x h))
    · rintro (rfl | rfl | rfl)
      · exact ⟨x1, (hmem x1).2 (Or.inl (chH1 hx1)), (kH x1 (chH1 hx1)).symm⟩
      · exact ⟨xj, (hmem xj).2 (Or.inr (Or.inl (chP₁ hxj))), (kP₁ xj (chP₁ hxj)).symm⟩
      · exact ⟨x0, (hmem x0).2 (Or.inr (Or.inr (chP₂0 hx0))), (kP₂ x0 (chP₂0 hx0)).symm⟩
  have cvx : ∀ (Z' : Set (B → ℝ)) (Z : Set (B →₀ ℝ)), {y : B →₀ ℝ | (y : B → ℝ) ∈ Z'} = Z → Convex ℝ Z' → Convex ℝ Z := fun Z' Z h hc => by
    rw [← h]; intro x hx y hy a b ha hb hab
    have h1 := hc hx hy ha hb hab
    have h2 : ((a • x + b • y : B →₀ ℝ) : B → ℝ) = a • (x : B → ℝ) + b • (y : B → ℝ) := by ext k; simp
    rw [Set.mem_ofPred_eq, h2]; exact h1
  refine ⟨hNQ, hON, hpc, fun h => nHP₁ x1 (chH1 hx1) (h ▸ chH1 hx1), fun h => nHP₂ x1 (chH1 hx1) (h ▸ chH1 hx1), fun h => nP₁P₂ xj (chP₁ hxj) (h ▸ chP₁ hxj),
    cvx _ _ eH cH, cvx _ _ eP₁ cP₁, cvx _ _ eP₂ cP₂, ⟨chH1, chHi, chHij, fun h x hx => ch_sign hx ?_⟩, chP₁, ⟨chP₂, chP₂0, fun x hx => ?_⟩, ?_⟩
  · rw [inv2, inv2, sinv, sinv, sinv]
    refine (Glue.simple_apply_mem_positiveRoots cs i (Glue.simple_apply_mem_positiveRoots cs j hδ' hδ'ne).1 fun hh => ?_).1
    have h1 := DFunLike.congr_fun hh j
    have h2 : E1.formP M (simpleRoot j) (σ cs (cs.simple i) (simpleRoot j)) = 2 - c * c := by
      rw [refl_s, fij, HXR5.fP_sub, HXR5.fP_smul, fjj, fji]; ring
    rw [refl_s (cs := cs) j, Finsupp.sub_apply, Finsupp.smul_apply, hδ'j, ejj, eij, h2, smul_eq_mul] at h1
    have := c2 h; linarith
  · refine ⟨ch_sign' hx ?_, ch_sign' hx ?_⟩
    · rw [inv2, inv2, sinv, sinv, sinv, sself, map_neg, map_neg, neg_neg]; exact (Glue.simple_apply_mem_positiveRoots cs j hδ' hδ'ne).1
    · rw [inv2, inv2, sinv, sinv, sinv, hsδ, sself, map_neg, neg_neg, hδ]; exact hpδ
  · rintro ⟨r, ⟨hr, hjn, -⟩, hrY⟩
    have inv1 : W4B.invSet cs (1 : W) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun γ hγ => by
      have h1 := hγ.2; rw [inv_one, show σ cs 1 γ = γ from Glue.geometricRepresentation_one_apply cs γ] at h1
      exact not_pos_neg hγ.1 ⟨(Glue.neg_mem_roots_iff cs γ).2 hγ.1.1, h1⟩
    have inv0 : W4B.invSet cs (F16.longest cs Set.univ) = positiveRoots cs := by
      ext γ; exact ⟨fun h => h.1, fun h => ⟨h, (w0_inv h).2⟩⟩
    have invk : ∀ k, W4B.invSet cs (cs.simple k) ⊆ {simpleRoot k} := fun k γ hγ => by
      by_contra hne
      have h1 := (Glue.simple_apply_mem_positiveRoots cs k hγ.1 hne).1
      have h2 := hγ.2; rw [sinv] at h2
      exact not_pos_neg h1 ⟨(Glue.neg_mem_roots_iff cs _).2 h1.1, h2⟩
    have invk' : ∀ k, simpleRoot k ∈ W4B.invSet cs (cs.simple k) := fun k => ⟨Glue.simpleRoot_mem_positiveRoots cs k, by
      rw [sinv, sself, neg_neg]; exact (Glue.simpleRoot_mem_positiveRoots cs k).2⟩
    have j1 : IsJn cs 1 (cs.simple j) (cs.simple j) := ⟨by unfold WLe; rw [inv1]; exact Set.empty_subset _, subset_rfl, fun b _ h => h⟩
    have j2 : IsJn cs (cs.simple i) (cs.simple j) (F16.longest cs Set.univ) := by
      refine ⟨by unfold WLe; rw [inv0]; exact fun γ h => h.1, by unfold WLe; rw [inv0]; exact fun γ h => h.1, fun b h1 h2 => ?_⟩
      have a1 := (h1 (invk' i)).2; have a2 := (h2 (invk' j)).2
      unfold WLe; rw [inv0]
      intro γ hγ
      refine ⟨hγ, fun k => ?_⟩
      have h3 : γ = γ i • simpleRoot i + γ j • simpleRoot j := hext
        (by rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eii, eji]; simp) (by rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eij, ejj]; simp)
      have h4 : (-(σ cs b⁻¹ γ)) k = γ i * (-(σ cs b⁻¹ (simpleRoot i))) k + γ j * (-(σ cs b⁻¹ (simpleRoot j))) k := by
        conv_lhs => rw [h3]
        rw [map_add, map_smul, map_smul]; simp only [Finsupp.neg_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
      rw [h4]; exact add_nonneg (mul_nonneg (hγ.2 i) (a1 k)) (mul_nonneg (hγ.2 j) (a2 k))
    have h1 : r 1 (cs.simple i) := (hrY _ _).2 ⟨H, (hpc H).2 (Or.inl rfl), chH1, chHi⟩
    obtain ⟨Y, hY, hY1, hY2⟩ := (hrY _ _).1 (hjn _ _ _ _ _ h1 j1 j2)
    rcases (hpc Y).1 hY with rfl | rfl | rfl
    · exact nHP₁ xj (hY1 hxj) (chP₁ hxj)
    · exact nP₁P₂ x0 (hY2 hx0) (chP₂0 hx0)
    · exact nP₁P₂ xj (chP₁ hxj) (hY1 hxj)

end REM3

namespace REM3

open F26

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The five labels of `A₂` in the cyclic order of Section 2.2: `-α₂, α₁, α₁ + α₂, α₂, -α₁` (`i` is the node `1`, `j` the node `2`). -/
noncomputable def A2L {B : Type} (i j : B) : Fin 5 → (B →₀ ℝ) :=
  ![-simpleRoot j, simpleRoot i, simpleRoot i + simpleRoot j, simpleRoot j, -simpleRoot i]

open Classical in
/-- The examples in type `A₂` with `J = {1}` of Sections 2.1, 2.2, 4.2 and 7.2, and the example after the text on fixed simplices. -/
def UNIT_A2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i j : B),
    (∀ k, k = i ∨ k = j) → i ≠ j → M i j = 3 → χ.colour i = e →
    -- Section 2.1: `h = 3`, the labels, the slices, `F`
    (χ.order = 3 ∧ Function.Injective (A2L i j) ∧ (∀ b : B →₀ ℝ, b ∈ F16.aPos cs ↔ ∃ s, b = A2L i j s) ∧
      (∀ (b : B →₀ ℝ) (s : ℕ), W4B.InSlice χ e b s ↔ ∃ t : Fin 5, s = t ∧ b = A2L i j t) ∧
      (∀ t, E3A.Flab (Glue.toF16 χ) e (A2L i j t) = A2L i j (![3, 2, 1, 0, 4] t))) ∧
    -- Section 2.2: the pentagon
    ((∀ s t : Fin 5, s ≠ t → (F16.Compat (Glue.toF16 χ) (A2L i j s) (A2L i j t) ↔ t = s + 1 ∨ s = t + 1)) ∧
      (∀ s : Fin 5, ({A2L i j s, A2L i j (s + 1)} : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ)) ∧
      ∀ S ∈ F16.gammaC (Glue.toF16 χ), ∃ s : Fin 5, S ⊆ {A2L i j s, A2L i j (s + 1)}) ∧
    -- Section 1 and Section 7.2: the non-empty faces kept by `F ∘ s₁`, and the block of each of them
    ((∀ S ∈ F16.gammaC (Glue.toF16 χ), S.Nonempty → ∀ g : W,
        (Kept (Glue.toF16 χ) e (cs.simple i) (PFace (Glue.toF16 χ) e S g) ↔
          (S = {simpleRoot i, simpleRoot i + simpleRoot j} ∧ σ cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j) ∨
          (S = {-simpleRoot i} ∧ σ cs g⁻¹ (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)))) ∧
      (¬ Kept (Glue.toF16 χ) e (cs.simple i) (PFace (Glue.toF16 χ) e {simpleRoot i} 1) ∧
        ¬ Kept (Glue.toF16 χ) e (cs.simple i) (PFace (Glue.toF16 χ) e {simpleRoot i + simpleRoot j} 1)) ∧
      ({x | ∃ g : W, x = PFace (Glue.toF16 χ) e {simpleRoot i, simpleRoot i + simpleRoot j} g ∧ σ cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j} : Set (Finset (F16.CPFVtx B))).ncard = 2 ∧
      ({x | ∃ g : W, x = PFace (Glue.toF16 χ) e {-simpleRoot i} g ∧ σ cs g⁻¹ (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)} : Set (Finset (F16.CPFVtx B))).ncard = 1 ∧
      ({q | ∃ g : W, q = σ cs g (TWM.fundW M j)} : Set (B →₀ ℝ)) = {TWM.fundW M j, σ cs (cs.simple j) (TWM.fundW M j), σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)} ∧
      (∀ t : ℝ, 0 < t → R0.NQ cs (t • TWM.fundW M j) = ∅ ∧ R0.NQ cs (t • σ cs (cs.simple j) (TWM.fundW M j)) = {simpleRoot j} ∧
        R0.NQ cs (t • σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)) = {simpleRoot i, simpleRoot i + simpleRoot j}) ∧
      ∀ t : ℝ, t < 0 → R0.NQ cs (t • TWM.fundW M j) = {simpleRoot j, simpleRoot i + simpleRoot j} ∧ R0.NQ cs (t • σ cs (cs.simple j) (TWM.fundW M j)) = {simpleRoot i} ∧
        R0.NQ cs (t • σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)) = ∅) ∧
    -- Section 4.2: `q = ω₂`, `u = s₁`
    (R0.IsBlockVec χ e (TWM.fundW M j) ∧ R0B.Stab cs (TWM.fundW M j) = {1, cs.simple i} ∧ R0B.IsElliptic cs (TWM.fundW M j) (cs.simple i) ∧
      R0B.Lfix cs (cs.simple i) = {x | ∃ t : ℝ, x = t • simpleRoot i} ∧
      (∀ S, R0.IsFree χ e S ∧ S.Nonempty ↔ S = {simpleRoot i, simpleRoot i + simpleRoot j}) ∧
      R3.atoms χ e {simpleRoot i, simpleRoot i + simpleRoot j} = {{simpleRoot i, simpleRoot i + simpleRoot j}} ∧
      R3.MoOf χ e {simpleRoot i, simpleRoot i + simpleRoot j} = (1 / 2 : ℝ) • simpleRoot i ∧
      R0B.IsRealised χ e (cs.simple i) 1 {simpleRoot i, simpleRoot i + simpleRoot j} ∧
      R0B.IsRealised χ e (cs.simple i) (cs.simple i) {simpleRoot i, simpleRoot i + simpleRoot j} ∧
      σ cs (cs.simple i) ((1 / 2 : ℝ) • simpleRoot i) = -((1 / 2 : ℝ) • simpleRoot i) ∧
      ∀ γ ∈ positiveRoots cs, E1.formP M γ ((1 / 2 : ℝ) • simpleRoot i) * E1.formP M γ (-((1 / 2 : ℝ) • simpleRoot i)) < 0)

section A2
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The pairings with the two simple roots determine a vector, and their values. -/
structure A2F (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (i j : B) : Prop where
  ext' : ∀ x y : B →₀ ℝ, x = y ↔ E1.formP M (simpleRoot i) x = E1.formP M (simpleRoot i) y ∧ E1.formP M (simpleRoot j) x = E1.formP M (simpleRoot j) y
  a1 : ∀ x, E1.formP M (simpleRoot i) (σ cs (cs.simple i) x) = -E1.formP M (simpleRoot i) x
  b1 : ∀ x, E1.formP M (simpleRoot j) (σ cs (cs.simple i) x) = E1.formP M (simpleRoot i) x + E1.formP M (simpleRoot j) x
  a2 : ∀ x, E1.formP M (simpleRoot i) (σ cs (cs.simple j) x) = E1.formP M (simpleRoot i) x + E1.formP M (simpleRoot j) x
  b2 : ∀ x, E1.formP M (simpleRoot j) (σ cs (cs.simple j) x) = -E1.formP M (simpleRoot j) x
  ii : E1.formP M (simpleRoot i) (simpleRoot i) = 2
  jj : E1.formP M (simpleRoot j) (simpleRoot j) = 2
  ij : E1.formP M (simpleRoot i) (simpleRoot j) = -1
  ji : E1.formP M (simpleRoot j) (simpleRoot i) = -1
  oii : E1.formP M (simpleRoot i) (TWM.fundW M i) = 1
  oij : E1.formP M (simpleRoot i) (TWM.fundW M j) = 0
  oji : E1.formP M (simpleRoot j) (TWM.fundW M i) = 0
  ojj : E1.formP M (simpleRoot j) (TWM.fundW M j) = 1
  ce : χ.prod e = cs.simple i
  ce' : χ.prod (!e) = cs.simple j
  la : ∀ x, E1.formP M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e x) = x i
  lb : ∀ x, E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e x) = -x j
  colj : χ.colour j = !e
  grp : ∀ w : W, w = 1 ∨ w = cs.simple i ∨ w = cs.simple j ∨ w = cs.simple i * cs.simple j ∨ w = cs.simple j * cs.simple i ∨ w = cs.simple i * cs.simple j * cs.simple i
  pos : positiveRoots cs = {simpleRoot i, simpleRoot j, simpleRoot i + simpleRoot j}
  ord : χ.order = 3

theorem a2f (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) {i j : B} (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hm : M i j = 3)
    (hi : χ.colour i = e) : A2F cs χ e i j := by
  classical
  have gij : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -1/2 := by
    rw [Glue.geometricForm_simpleRoot_simpleRoot, hm]; push_cast; rw [Real.cos_pi_div_three]; ring
  have fij : E1.formP M (simpleRoot i) (simpleRoot j) = -1 := by
    change (2:ℝ) * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -1; rw [gij]; ring
  have fji : E1.formP M (simpleRoot j) (simpleRoot i) = -1 := by rw [S2Aux.formP_comm]; exact fij
  have fii := f_self (M := M) i
  have fjj := f_self (M := M) j
  have colj : χ.colour j = !e := by
    have : χ.colour j ≠ e := fun h => by
      have h5 : (2:ℝ) * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := HXE1Aux.G_same (χ := Glue.toF16 χ) (k := i) (l := j) hij (hi.trans h.symm)
      rw [gij] at h5; norm_num at h5
    revert this; cases χ.colour j <;> cases e <;> simp
  have hw := fun k l => HXE1Aux.weight_pair cs k (simpleRoot l)
  have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have ejj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
  have eij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  have huniv : (Finset.univ : Finset B) = {i, j} := by ext k; simp [hU k]
  have he : (Finset.univ.filter fun k => χ.colour k = e) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; refine (hU k).resolve_right fun h' => ?_
      rw [h', colj] at h; revert h; cases e <;> simp
    · intro h; rw [h]; exact hi
  have he' : (Finset.univ.filter fun k => χ.colour k = !e) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; refine (hU k).resolve_left fun h' => ?_
      rw [h', hi] at h; revert h; cases e <;> simp
    · intro h; rw [h]; exact colj
  have hsing : ∀ (k : B) (S : Finset B), S = {k} → ∀ hc, S.noncommProd cs.simple hc = cs.simple k := by
    rintro k _ rfl hc; exact Finset.noncommProd_singleton _ _
  have ce : χ.prod e = cs.simple i := hsing i _ he _
  have ce' : χ.prod (!e) = cs.simple j := hsing j _ he' _
  have hcoord : ∀ x : B →₀ ℝ, x = x i • simpleRoot i + x j • simpleRoot j := fun x => by
    ext k; rcases hU k with rfl | rfl
    · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eii, eji]; simp
    · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eij, ejj]; simp
  have ext' : ∀ x y : B →₀ ℝ, x = y ↔ E1.formP M (simpleRoot i) x = E1.formP M (simpleRoot i) y ∧ E1.formP M (simpleRoot j) x = E1.formP M (simpleRoot j) y := fun x y => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    have key : ∀ z : B →₀ ℝ, E1.formP M (simpleRoot i) z = 2 * z i - z j ∧ E1.formP M (simpleRoot j) z = 2 * z j - z i := fun z => by
      constructor <;> conv_lhs => rw [hcoord z]
      · rw [faddr, fsmulr, fsmulr, fii, fij]; ring
      · rw [faddr, fsmulr, fsmulr, fji, fjj]; ring
    rw [(key x).1, (key y).1] at h1; rw [(key x).2, (key y).2] at h2
    ext k; rcases hU k with rfl | rfl <;> linarith
  have a1 : ∀ x, E1.formP M (simpleRoot i) (σ cs (cs.simple i) x) = -E1.formP M (simpleRoot i) x := fun x => by rw [refl_s, HXR5.fP_sub, fsmulr, fii]; ring
  have b1 : ∀ x, E1.formP M (simpleRoot j) (σ cs (cs.simple i) x) = E1.formP M (simpleRoot i) x + E1.formP M (simpleRoot j) x := fun x => by
    rw [refl_s, HXR5.fP_sub, fsmulr, fji]; ring
  have a2 : ∀ x, E1.formP M (simpleRoot i) (σ cs (cs.simple j) x) = E1.formP M (simpleRoot i) x + E1.formP M (simpleRoot j) x := fun x => by
    rw [refl_s, HXR5.fP_sub, fsmulr, fij]; ring
  have b2 : ∀ x, E1.formP M (simpleRoot j) (σ cs (cs.simple j) x) = -E1.formP M (simpleRoot j) x := fun x => by rw [refl_s, HXR5.fP_sub, fsmulr, fjj]; ring
  have lp : ∀ (x : B →₀ ℝ) (k : B), E1.formP M (simpleRoot k) (E1.lamP (Glue.toF16 χ) e x) = if χ.colour k = e then x k else -x k := fun x k => by
    rw [S2Aux.formP_comm]
    refine (HXE1Aux.lamPair (cs := cs) (χ := Glue.toF16 χ) e x (simpleRoot k)).trans ?_
    rw [Finset.sum_eq_single k]
    · have : (simpleRoot k : B →₀ ℝ) k = 1 := Finsupp.single_eq_same
      rw [this, mul_one]; rfl
    · intro l _ hl
      have : (simpleRoot k : B →₀ ℝ) l = 0 := Finsupp.single_eq_of_ne hl
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_univ k) h
  have hbraid : cs.simple i * cs.simple j * cs.simple i = cs.simple j * cs.simple i * cs.simple j := by
    have h := cs.simple_mul_simple_pow i j
    rw [hm] at h
    have h1 : (cs.simple i * cs.simple j * cs.simple i) * (cs.simple j * cs.simple i * cs.simple j) = 1 := by
      rw [← h, pow_succ, pow_two]; simp only [mul_assoc]
    have h2 : (cs.simple j * cs.simple i * cs.simple j) * (cs.simple j * cs.simple i * cs.simple j) = 1 := by
      simp only [mul_assoc, cs.simple_mul_simple_cancel_left, cs.simple_mul_simple_self]
    exact mul_right_cancel (h1.trans h2.symm)
  have grp : ∀ w : W, w = 1 ∨ w = cs.simple i ∨ w = cs.simple j ∨ w = cs.simple i * cs.simple j ∨ w = cs.simple j * cs.simple i ∨ w = cs.simple i * cs.simple j * cs.simple i := fun w => by
    induction w using cs.simple_induction_right with
    | one => exact Or.inl rfl
    | mul_simple_right w k ih =>
      rcases hU k with rfl | rfl <;> rcases ih with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (one_mul _))
      · exact Or.inl (cs.simple_mul_simple_self k)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inl (by rw [mul_assoc, cs.simple_mul_simple_self, mul_one])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [mul_assoc _ (cs.simple k) (cs.simple k), cs.simple_mul_simple_self, mul_one]))))
      · exact Or.inr (Or.inr (Or.inl (one_mul _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (cs.simple_mul_simple_self k)
      · exact Or.inr (Or.inl (by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbraid.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hbraid, mul_assoc _ (cs.simple k) (cs.simple k), cs.simple_mul_simple_self, mul_one])))))
  have hiej : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot j := fun h => by have := DFunLike.congr_fun h i; rw [eii, eji] at this; exact one_ne_zero this
  have ri : σ cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by rw [refl_s, fii]; module
  have rj : σ cs (cs.simple j) (simpleRoot j) = -simpleRoot j := by rw [refl_s, fjj]; module
  have rij : σ cs (cs.simple i) (simpleRoot j) = simpleRoot i + simpleRoot j := by rw [refl_s, fij]; module
  have rji : σ cs (cs.simple j) (simpleRoot i) = simpleRoot i + simpleRoot j := by rw [refl_s, fji]; module
  have pos : positiveRoots cs = {simpleRoot i, simpleRoot j, simpleRoot i + simpleRoot j} := by
    have hpi := Glue.simpleRoot_mem_positiveRoots cs i
    have hpj := Glue.simpleRoot_mem_positiveRoots cs j
    ext γ
    constructor
    · intro hγ
      have hall : ∀ (w : W) (x : B →₀ ℝ), (x = simpleRoot i ∨ x = simpleRoot j ∨ x = simpleRoot i + simpleRoot j ∨ x = -simpleRoot i ∨ x = -simpleRoot j ∨ x = -(simpleRoot i + simpleRoot j)) →
          (σ cs w x = simpleRoot i ∨ σ cs w x = simpleRoot j ∨ σ cs w x = simpleRoot i + simpleRoot j ∨ σ cs w x = -simpleRoot i ∨ σ cs w x = -simpleRoot j ∨ σ cs w x = -(simpleRoot i + simpleRoot j)) := by
        intro w
        induction w using cs.simple_induction_left with
        | one => intro x hx; rwa [show σ cs 1 x = x from Glue.geometricRepresentation_one_apply cs x]
        | mul_simple_left w k ih =>
          intro x hx
          rw [Glue.geometricRepresentation_mul_apply]
          have h1 := ih x hx
          generalize σ cs w x = y at h1
          rcases hU k with rfl | rfl <;> rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [map_neg, map_add, ri, rj, rij, rji, neg_neg] <;> simp
      obtain ⟨w, k, hk⟩ := hγ.1
      have h1 := hall w (simpleRoot k) (by rcases hU k with rfl | rfl <;> simp)
      rw [hk] at h1
      have hn : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y → γ ≠ -(x • simpleRoot i + y • simpleRoot j) := fun x y hx hy hxy h => by
        have h2 := hγ.2 i; have h3 := hγ.2 j
        rw [h, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eii, eji] at h2
        rw [h, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eij, ejj] at h3
        simp at h2 h3; linarith
      rcases h1 with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd (by rw [h]; module) (hn 1 0 (by norm_num) (by norm_num) (by norm_num))
      · exact absurd (by rw [h]; module) (hn 0 1 (by norm_num) (by norm_num) (by norm_num))
      · exact absurd (by rw [h]; module) (hn 1 1 (by norm_num) (by norm_num) (by norm_num))
    · rintro (rfl | rfl | rfl)
      · exact hpi
      · exact hpj
      · rw [← rij]; exact (Glue.simple_apply_mem_positiveRoots cs i hpj hiej.symm).1
  have ord : χ.order = 3 := by
    have ho : ∀ k l : B, orderOf (cs.simple k * cs.simple l) = M k l := fun k l => F27.Glue.orderOf_simple_mul_simple cs k l
    unfold Bicolouring.order
    cases e
    · have : χ.prod true = cs.simple j := ce'
      rw [this, ce, ho, M.symmetric, hm]
    · have : χ.prod false = cs.simple j := ce'
      rw [this, ce, ho, hm]
  exact ⟨ext', a1, b1, a2, b2, fii, fjj, fij, fji, by rw [S2Aux.formP_comm]; exact (hw i i).trans eii, by rw [S2Aux.formP_comm]; exact (hw j i).trans eij,
    by rw [S2Aux.formP_comm]; exact (hw i j).trans eji, by rw [S2Aux.formP_comm]; exact (hw j j).trans ejj, ce, ce', fun x => by rw [lp, ite_eq_left hi],
    fun x => by rw [lp, ite_eq_right (by rw [colj]; cases e <;> simp)], colj, grp, pos, ord⟩

theorem a2l_vals {χ : Bicolouring cs} {e : Bool} {i j : B} (f : A2F cs χ e i j) (s : Fin 5) :
    E1.formP M (simpleRoot i) (A2L i j s) = ![1, 2, 1, -1, -2] s ∧ E1.formP M (simpleRoot j) (A2L i j s) = ![-2, -1, 1, 2, 1] s := by
  fin_cases s <;> simp [A2L, HXR5.fP_neg, faddr, f.ii, f.ij, f.ji, f.jj] <;> norm_num

theorem a2_part1 {χ : Bicolouring cs} {e : Bool} {i j : B} (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hi : χ.colour i = e) (f : A2F cs χ e i j) :
    χ.order = 3 ∧ Function.Injective (A2L i j) ∧ (∀ b : B →₀ ℝ, b ∈ F16.aPos cs ↔ ∃ s, b = A2L i j s) ∧
      (∀ (b : B →₀ ℝ) (s : ℕ), W4B.InSlice χ e b s ↔ ∃ t : Fin 5, s = t ∧ b = A2L i j t) ∧
      (∀ t, E3A.Flab (Glue.toF16 χ) e (A2L i j t) = A2L i j (![3, 2, 1, 0, 4] t)) := by
  classical
  have hinj : Function.Injective (A2L i j) := fun s t h => by
    have h1 := a2l_vals f s; have h2 := a2l_vals f t
    rw [h] at h1
    have h3 := h1.1.symm.trans h2.1; have h4 := h1.2.symm.trans h2.2
    revert h3 h4
    fin_cases s <;> fin_cases t <;> simp <;> norm_num
  have ri : σ cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by rw [refl_s, f.ii]; module
  have rj : σ cs (cs.simple j) (simpleRoot j) = -simpleRoot j := by rw [refl_s, f.jj]; module
  have rij : σ cs (cs.simple i) (simpleRoot j) = simpleRoot i + simpleRoot j := by rw [refl_s, f.ij]; module
  have rji : σ cs (cs.simple j) (simpleRoot i) = simpleRoot i + simpleRoot j := by rw [refl_s, f.ji]; module
  have ce1 : ∀ k, χ.colour k = e → k = i := fun k hk => (hU k).resolve_right fun h => by rw [h, f.colj] at hk; revert hk; cases e <;> simp
  have ce2 : ∀ k, χ.colour k = (!e) → k = j := fun k hk => (hU k).resolve_left fun h => by rw [h, hi] at hk; revert hk; cases e <;> simp
  have s1 : σ cs (F9.altProd (χ.prod e) (χ.prod (!e)) 0) (simpleRoot i) = simpleRoot i := Glue.geometricRepresentation_one_apply cs _
  have s2 : σ cs (F9.altProd (χ.prod e) (χ.prod (!e)) 1) (simpleRoot j) = simpleRoot i + simpleRoot j := by
    change σ cs (χ.prod e * 1) (simpleRoot j) = _; rw [mul_one, f.ce, rij]
  have s3 : σ cs (F9.altProd (χ.prod e) (χ.prod (!e)) 2) (simpleRoot i) = simpleRoot j := by
    change σ cs (χ.prod e * (χ.prod (!e) * 1)) (simpleRoot i) = _
    rw [mul_one, f.ce, f.ce', Glue.geometricRepresentation_mul_apply, rji, map_add, ri, rij]; abel
  refine ⟨f.ord, hinj, fun b => ?_, fun b s => ?_, fun t => ?_⟩
  · have h1 : b ∈ F16.aPos cs ↔ b ∈ positiveRoots cs ∨ ∃ k, b = -simpleRoot k := F16.mem_aPos cs b
    rw [h1, f.pos]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨k, rfl⟩)
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · rcases hU k with rfl | rfl
        · exact ⟨4, rfl⟩
        · exact ⟨0, rfl⟩
    · rintro ⟨s, rfl⟩
      fin_cases s
      · exact Or.inr ⟨j, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr ⟨i, rfl⟩
  · constructor
    · rintro (⟨rfl, k, hk, rfl⟩ | ⟨h1, h2, k, hk, rfl⟩ | ⟨rfl, k, hk, rfl⟩)
      · rw [ce2 k hk]; exact ⟨0, rfl, rfl⟩
      · rw [f.ord] at h2
        interval_cases s
        · rw [ite_eq_left (by decide)] at hk; rw [ce1 k hk]; exact ⟨1, rfl, s1⟩
        · rw [ite_eq_right (by decide)] at hk; rw [ce2 k hk]; exact ⟨2, rfl, s2⟩
        · rw [ite_eq_left (by decide)] at hk; rw [ce1 k hk]; exact ⟨3, rfl, s3⟩
      · rw [ce1 k hk, f.ord]; exact ⟨4, rfl, rfl⟩
    · rintro ⟨t, rfl, rfl⟩
      fin_cases t
      · exact Or.inl ⟨rfl, j, f.colj, rfl⟩
      · exact Or.inr (Or.inl ⟨le_rfl, by rw [f.ord]; norm_num, i, hi, s1.symm⟩)
      · exact Or.inr (Or.inl ⟨by norm_num, by rw [f.ord]; norm_num, j, f.colj, s2.symm⟩)
      · exact Or.inr (Or.inl ⟨by norm_num, by rw [f.ord], i, hi, s3.symm⟩)
      · exact Or.inr (Or.inr ⟨by rw [f.ord], i, hi, rfl⟩)
  · have hne : ∀ t : Fin 5, t ≠ 4 → E3A.Flab (Glue.toF16 χ) e (A2L i j t) = σ cs (cs.simple j) (A2L i j t) := fun t ht => by
      have : ¬ ∃ k, (Glue.toF16 χ).colour k = e ∧ A2L i j t = -F16.simpleRoot k := by
        rintro ⟨k, hk, h⟩; rw [ce1 k hk] at h; exact ht (hinj (h.trans (show -F16.simpleRoot i = A2L i j 4 from rfl)))
      rw [← f.ce']; unfold E3A.Flab; exact ite_eq_right this
    fin_cases t
    · exact (hne 0 (by decide)).trans (by change σ cs (cs.simple j) (-simpleRoot j) = simpleRoot j; rw [map_neg, rj, neg_neg])
    · exact (hne 1 (by decide)).trans rji
    · exact (hne 2 (by decide)).trans (by change σ cs (cs.simple j) (simpleRoot i + simpleRoot j) = simpleRoot i; rw [map_add, rji, rj]; module)
    · exact (hne 3 (by decide)).trans rj
    · exact ite_eq_left ⟨i, hi, rfl⟩

theorem a2_part2 {χ : Bicolouring cs} {e : Bool} {i j : B} (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hi : χ.colour i = e) (f : A2F cs χ e i j) :
    (∀ s t : Fin 5, s ≠ t → (F16.Compat (Glue.toF16 χ) (A2L i j s) (A2L i j t) ↔ t = s + 1 ∨ s = t + 1)) := by
  classical
  obtain ⟨-, hinj, haP, -, hF⟩ := a2_part1 hU hij hi f
  obtain ⟨⟨hsy, hF1, hF2, hng⟩, -⟩ := E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e
  have hm : ∀ s, A2L i j s ∈ F16.aPos cs := fun s => (haP _).2 ⟨s, rfl⟩
  have hn : ∀ {s t : Fin 5}, s ≠ t → A2L i j s ≠ A2L i j t := fun h h' => h (hinj h')
  have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have ejj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
  have eij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  have hF' : E3A.Flab' (Glue.toF16 χ) e (A2L i j 1) = A2L i j 4 ∧ E3A.Flab' (Glue.toF16 χ) e (A2L i j 2) = A2L i j 3 := by
    have hne : ∀ t : Fin 5, t ≠ 0 → E3A.Flab' (Glue.toF16 χ) e (A2L i j t) = σ cs (cs.simple i) (A2L i j t) := fun t ht => by
      have : ¬ ∃ k, (Glue.toF16 χ).colour k = !e ∧ A2L i j t = -F16.simpleRoot k := by
        rintro ⟨k, hk, h⟩
        have hk' : χ.colour k = !e := hk
        have : k = j := (hU k).resolve_left fun h => by rw [h, hi] at hk'; revert hk'; cases e <;> simp
        rw [this] at h; exact ht (hinj (h.trans (show -F16.simpleRoot j = A2L i j 0 from rfl)))
      rw [← f.ce]; unfold E3A.Flab'; exact ite_eq_right this
    constructor
    · refine (hne 1 (by decide)).trans ?_
      change σ cs (cs.simple i) (simpleRoot i) = -simpleRoot i; rw [refl_s, f.ii]; module
    · refine (hne 2 (by decide)).trans ?_
      change σ cs (cs.simple i) (simpleRoot i + simpleRoot j) = simpleRoot j; rw [refl_s, faddr, f.ii, f.ij]; module
  have sy : ∀ s t : Fin 5, s ≠ t → (F16.Compat (Glue.toF16 χ) (A2L i j s) (A2L i j t) ↔ F16.Compat (Glue.toF16 χ) (A2L i j t) (A2L i j s)) := fun s t h => hsy _ (hm s) _ (hm t) (hn h)
  have n0 : ∀ t : Fin 5, t ≠ 0 → (F16.Compat (Glue.toF16 χ) (A2L i j 0) (A2L i j t) ↔ A2L i j t j = 0) := fun t h => hng j _ (hm t) (hn h)
  have n4 : ∀ t : Fin 5, t ≠ 4 → (F16.Compat (Glue.toF16 χ) (A2L i j 4) (A2L i j t) ↔ A2L i j t i = 0) := fun t h => hng i _ (hm t) (hn h)
  have F1 : ∀ s t : Fin 5, s ≠ t → (F16.Compat (Glue.toF16 χ) (A2L i j (![3, 2, 1, 0, 4] s)) (A2L i j (![3, 2, 1, 0, 4] t)) ↔ F16.Compat (Glue.toF16 χ) (A2L i j s) (A2L i j t)) := fun s t h => by
    rw [← hF s, ← hF t]; exact hF1 _ (hm s) _ (hm t) (hn h)
  have c01 : F16.Compat (Glue.toF16 χ) (A2L i j 0) (A2L i j 1) := (n0 1 (by decide)).2 eij
  have c02 : ¬ F16.Compat (Glue.toF16 χ) (A2L i j 0) (A2L i j 2) := fun h => by
    have := (n0 2 (by decide)).1 h; change (simpleRoot i + simpleRoot j : B →₀ ℝ) j = 0 at this; rw [Finsupp.add_apply, eij, ejj] at this; norm_num at this
  have c03 : ¬ F16.Compat (Glue.toF16 χ) (A2L i j 0) (A2L i j 3) := fun h => by
    have := (n0 3 (by decide)).1 h; change (simpleRoot j : B →₀ ℝ) j = 0 at this; rw [ejj] at this; norm_num at this
  have c04 : F16.Compat (Glue.toF16 χ) (A2L i j 0) (A2L i j 4) := (n0 4 (by decide)).2 (by change (-simpleRoot i : B →₀ ℝ) j = 0; rw [Finsupp.neg_apply, eij, neg_zero])
  have c41 : ¬ F16.Compat (Glue.toF16 χ) (A2L i j 4) (A2L i j 1) := fun h => by
    have := (n4 1 (by decide)).1 h; change (simpleRoot i : B →₀ ℝ) i = 0 at this; rw [eii] at this; norm_num at this
  have c42 : ¬ F16.Compat (Glue.toF16 χ) (A2L i j 4) (A2L i j 2) := fun h => by
    have := (n4 2 (by decide)).1 h; change (simpleRoot i + simpleRoot j : B →₀ ℝ) i = 0 at this; rw [Finsupp.add_apply, eii, eji] at this; norm_num at this
  have c43 : F16.Compat (Glue.toF16 χ) (A2L i j 4) (A2L i j 3) := (n4 3 (by decide)).2 eji
  have c12 : F16.Compat (Glue.toF16 χ) (A2L i j 1) (A2L i j 2) := (hF2 _ (hm 1) _ (hm 2) (hn (by decide))).1 (by rw [hF'.1, hF'.2]; exact c43)
  have c23 : F16.Compat (Glue.toF16 χ) (A2L i j 2) (A2L i j 3) := (F1 2 3 (by decide)).1 ((sy 1 0 (by decide)).2 c01)
  have c13 : ¬ F16.Compat (Glue.toF16 χ) (A2L i j 1) (A2L i j 3) := fun h => c02 ((sy 2 0 (by decide)).1 ((F1 1 3 (by decide)).2 h))
  intro s t hst
  fin_cases s <;> fin_cases t
  all_goals first
    | exact absurd rfl hst
    | exact iff_of_true c01 (by decide)
    | exact iff_of_true ((sy 1 0 (by decide)).2 c01) (by decide)
    | exact iff_of_false c02 (by decide)
    | exact iff_of_false (fun h => c02 ((sy 2 0 (by decide)).1 h)) (by decide)
    | exact iff_of_false c03 (by decide)
    | exact iff_of_false (fun h => c03 ((sy 3 0 (by decide)).1 h)) (by decide)
    | exact iff_of_true c04 (by decide)
    | exact iff_of_true ((sy 4 0 (by decide)).2 c04) (by decide)
    | exact iff_of_true c12 (by decide)
    | exact iff_of_true ((sy 2 1 (by decide)).2 c12) (by decide)
    | exact iff_of_false c13 (by decide)
    | exact iff_of_false (fun h => c13 ((sy 3 1 (by decide)).1 h)) (by decide)
    | exact iff_of_false c41 (by decide)
    | exact iff_of_false (fun h => c41 ((sy 1 4 (by decide)).1 h)) (by decide)
    | exact iff_of_true c23 (by decide)
    | exact iff_of_true ((sy 3 2 (by decide)).2 c23) (by decide)
    | exact iff_of_false c42 (by decide)
    | exact iff_of_false (fun h => c42 ((sy 2 4 (by decide)).1 h)) (by decide)
    | exact iff_of_true c43 (by decide)
    | exact iff_of_true ((sy 3 4 (by decide)).2 c43) (by decide)

open Classical in
theorem a2_part2b {χ : Bicolouring cs} {e : Bool} {i j : B} (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hi : χ.colour i = e) (f : A2F cs χ e i j) :
    (∀ s : Fin 5, ({A2L i j s, A2L i j (s + 1)} : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ)) ∧
      (∀ S ∈ F16.gammaC (Glue.toF16 χ), ∃ s : Fin 5, S ⊆ {A2L i j s, A2L i j (s + 1)}) ∧
      ∀ S ∈ F16.gammaC (Glue.toF16 χ), S.Nonempty → S.image (E3A.Flab (Glue.toF16 χ) e) = S → S = {simpleRoot i, simpleRoot i + simpleRoot j} ∨ S = {-simpleRoot i} := by
  obtain ⟨-, hinj, haP, -, hF⟩ := a2_part1 hU hij hi f
  have hC := a2_part2 hU hij hi f
  have hne : ∀ s : Fin 5, s ≠ s + 1 := by decide
  have hT : ∀ S ∈ F16.gammaC (Glue.toF16 χ), ∃ T : Finset (Fin 5), S = T.image (A2L i j) ∧ ∀ s ∈ T, ∀ t ∈ T, s ≠ t → t = s + 1 ∨ s = t + 1 := fun S hS => by
    obtain ⟨h1, h2⟩ := gam (Glue.toF16 χ) hS
    refine ⟨Finset.univ.filter fun s => A2L i j s ∈ S, ?_, fun s hs t ht hst => ?_⟩
    · ext b
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hb; obtain ⟨s, rfl⟩ := (haP b).1 (h1 hb); exact ⟨s, hb, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact hs
    · exact (hC s t hst).1 (h2 _ (Finset.mem_filter.1 hs).2 _ (Finset.mem_filter.1 ht).2 fun h => hst (hinj h))
  refine ⟨fun s => gam_mk (Glue.toF16 χ) ?_ ?_, fun S hS => ?_, fun S hS hSn hFS => ?_⟩
  · intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (haP _).2 ⟨_, rfl⟩
    · rw [Finset.mem_singleton.1 hb]; exact (haP _).2 ⟨_, rfl⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
    · exact absurd rfl hab
    · rw [Finset.mem_singleton.1 hb]; exact (hC _ _ (hne s)).2 (Or.inl rfl)
    · rw [Finset.mem_singleton.1 ha]; exact (hC _ _ (hne s).symm).2 (Or.inr rfl)
    · exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  · obtain ⟨T, rfl, h⟩ := hT S hS
    have : ∀ T : Finset (Fin 5), (∀ s ∈ T, ∀ t ∈ T, s ≠ t → t = s + 1 ∨ s = t + 1) → ∃ s, T ⊆ {s, s + 1} := by decide
    obtain ⟨s, hs⟩ := this T h
    refine ⟨s, fun b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
    rcases Finset.mem_insert.1 (hs ht) with rfl | h1
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · obtain ⟨T, rfl, h⟩ := hT S hS
    have hT2 : T.image (![3, 2, 1, 0, 4] : Fin 5 → Fin 5) = T := by
      refine Finset.image_injective hinj ?_
      rw [Finset.image_image] at hFS ⊢
      rw [← hFS]
      conv_rhs => rw [hFS]
      rw [← hFS]
      exact Finset.image_congr fun t _ => (hF t).symm
    have hT3 : T.Nonempty := Finset.image_nonempty.1 hSn
    have : ∀ T : Finset (Fin 5), (∀ s ∈ T, ∀ t ∈ T, s ≠ t → t = s + 1 ∨ s = t + 1) → T.image (![3, 2, 1, 0, 4] : Fin 5 → Fin 5) = T → T.Nonempty → T = {1, 2} ∨ T = {4} := by decide
    rcases this T h hT2 hT3 with rfl | rfl
    · left; rw [Finset.image_insert, Finset.image_singleton]; rfl
    · right; rw [Finset.image_singleton]; rfl

open Classical in
theorem a2_part3a {χ : Bicolouring cs} {e : Bool} {i j : B} (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hi : χ.colour i = e) (f : A2F cs χ e i j) :
    ∀ S ∈ F16.gammaC (Glue.toF16 χ), S.Nonempty → ∀ g : W,
        (Kept (Glue.toF16 χ) e (cs.simple i) (PFace (Glue.toF16 χ) e S g) ↔
          (S = {simpleRoot i, simpleRoot i + simpleRoot j} ∧ σ cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j) ∨
          (S = {-simpleRoot i} ∧ σ cs g⁻¹ (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j))) := by
  obtain ⟨-, hinj, haP, -, hF⟩ := a2_part1 hU hij hi f
  obtain ⟨-, -, hS3⟩ := a2_part2b hU hij hi f
  have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have ejj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
  have eij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  have F1 : E3A.Flab (Glue.toF16 χ) e (simpleRoot i) = simpleRoot i + simpleRoot j := hF 1
  have F2 : E3A.Flab (Glue.toF16 χ) e (simpleRoot i + simpleRoot j) = simpleRoot i := hF 2
  have F4 : E3A.Flab (Glue.toF16 χ) e (-simpleRoot i) = -simpleRoot i := hF 4
  have ce1 : ∀ k, χ.colour k = e → k = i := fun k hk => (hU k).resolve_right fun h => by rw [h, f.colj] at hk; revert hk; cases e <;> simp
  have hne12 : (A2L i j 1) ≠ A2L i j 2 := fun h => absurd (hinj h) (by decide)
  have hne14 : (A2L i j 1) ≠ A2L i j 4 := fun h => absurd (hinj h) (by decide)
  have hne24 : (A2L i j 2) ≠ A2L i j 4 := fun h => absurd (hinj h) (by decide)
  have e1 : ∀ g : W, (σ cs (cs.simple i * g) (E1.lamP (Glue.toF16 χ) e (simpleRoot i)) = -σ cs g (E1.lamP (Glue.toF16 χ) e (simpleRoot i + simpleRoot j)) ∧
      σ cs (cs.simple i * g) (E1.lamP (Glue.toF16 χ) e (simpleRoot i + simpleRoot j)) = -σ cs g (E1.lamP (Glue.toF16 χ) e (simpleRoot i))) ↔
      σ cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j := fun g => by
    rcases f.grp g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [f.ext', mul_inv_rev, cs.inv_simple, inv_one, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_one_apply, HXR5.fP_neg,
        f.a1, f.b1, f.a2, f.b2, f.la, f.lb, f.oij, f.ojj, f.oii, f.oji, Finsupp.add_apply, eii, ejj, eij, eji] <;> norm_num
  have e2 : ∀ g : W, σ cs (cs.simple i * g) (TWM.fundW M i) = σ cs g (TWM.fundW M i) ↔ σ cs g⁻¹ (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j) := fun g => by
    rcases f.grp g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [f.ext', mul_inv_rev, cs.inv_simple, inv_one, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_one_apply, HXR5.fP_neg,
        f.a1, f.b1, f.a2, f.b2, f.oij, f.ojj, f.oii, f.oji] <;> norm_num
  intro S hS hSn g
  have hK := (unitProof_KEEP B W M cs (Glue.toF16 χ) e S hS g (cs.simple i)).1
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := hK.1 h
    rcases hS3 S hS hSn h1 with rfl | rfl
    · refine Or.inl ⟨rfl, (e1 g).1 ⟨?_, ?_⟩⟩
      · have := h2 _ (Finset.mem_insert_self _ _) fun k hk h => hne14 (by rw [ce1 k hk] at h; exact h)
        rw [F1] at this; exact this
      · have := h2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) fun k hk h => hne24 (by rw [ce1 k hk] at h; exact h)
        rw [F2] at this; exact this
    · exact Or.inr ⟨rfl, (e2 g).1 (h3 i hi (Finset.mem_singleton_self _))⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · have h' := (e1 g).2 h
      refine hK.2 ⟨?_, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.image_singleton, F1, F2, Finset.pair_comm]
      · intro b hb _
        rcases Finset.mem_insert.1 hb with rfl | hb
        · rw [F1]; exact h'.1
        · rw [Finset.mem_singleton.1 hb, F2]; exact h'.2
      · intro k hk hb
        rw [ce1 k hk] at hb
        rcases Finset.mem_insert.1 hb with hb | hb
        · exact absurd hb.symm hne14
        · exact absurd (Finset.mem_singleton.1 hb).symm hne24
    · refine hK.2 ⟨by rw [Finset.image_singleton, F4], ?_, ?_⟩
      · intro b hb hb'; exact absurd (Finset.mem_singleton.1 hb) (hb' i hi)
      · intro k hk _; rw [ce1 k hk]; exact (e2 g).2 h

theorem posE {χ : Bicolouring cs} {e : Bool} {i j : B} (f : A2F cs χ e i j) (P : (B →₀ ℝ) → Prop) :
    (∀ γ ∈ positiveRoots cs, P γ) ↔ P (simpleRoot i) ∧ P (simpleRoot j) ∧ P (simpleRoot i + simpleRoot j) := by
  rw [f.pos]
  constructor
  · intro h; exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
  · rintro ⟨h1, h2, h3⟩ γ (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3

theorem nqE {χ : Bicolouring cs} {e : Bool} {i j : B} (f : A2F cs χ e i j) (q : B →₀ ℝ) :
    R0.NQ cs q = {γ | (γ = simpleRoot i ∧ E1.formP M (simpleRoot i) q < 0) ∨ (γ = simpleRoot j ∧ E1.formP M (simpleRoot j) q < 0) ∨
      (γ = simpleRoot i + simpleRoot j ∧ E1.formP M (simpleRoot i) q + E1.formP M (simpleRoot j) q < 0)} := by
  ext γ
  unfold R0.NQ
  rw [f.pos]
  constructor
  · rintro ⟨(rfl | rfl | rfl), h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [← fadd]; exact h⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨Or.inl rfl, h⟩
    · exact ⟨Or.inr (Or.inl rfl), h⟩
    · exact ⟨Or.inr (Or.inr rfl), by rw [fadd]; exact h⟩

open Classical in
theorem a2_part3b {χ : Bicolouring cs} {e : Bool} {i j : B} (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hi : χ.colour i = e) (f : A2F cs χ e i j) :
    (¬ Kept (Glue.toF16 χ) e (cs.simple i) (PFace (Glue.toF16 χ) e {simpleRoot i} 1) ∧
        ¬ Kept (Glue.toF16 χ) e (cs.simple i) (PFace (Glue.toF16 χ) e {simpleRoot i + simpleRoot j} 1)) ∧
      ({x | ∃ g : W, x = PFace (Glue.toF16 χ) e {simpleRoot i, simpleRoot i + simpleRoot j} g ∧ σ cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j} : Set (Finset (F16.CPFVtx B))).ncard = 2 ∧
      ({x | ∃ g : W, x = PFace (Glue.toF16 χ) e {-simpleRoot i} g ∧ σ cs g⁻¹ (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)} : Set (Finset (F16.CPFVtx B))).ncard = 1 ∧
      ({q | ∃ g : W, q = σ cs g (TWM.fundW M j)} : Set (B →₀ ℝ)) = {TWM.fundW M j, σ cs (cs.simple j) (TWM.fundW M j), σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)} ∧
      (∀ t : ℝ, 0 < t → R0.NQ cs (t • TWM.fundW M j) = ∅ ∧ R0.NQ cs (t • σ cs (cs.simple j) (TWM.fundW M j)) = {simpleRoot j} ∧
        R0.NQ cs (t • σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)) = {simpleRoot i, simpleRoot i + simpleRoot j}) ∧
      ∀ t : ℝ, t < 0 → R0.NQ cs (t • TWM.fundW M j) = {simpleRoot j, simpleRoot i + simpleRoot j} ∧ R0.NQ cs (t • σ cs (cs.simple j) (TWM.fundW M j)) = {simpleRoot i} ∧
        R0.NQ cs (t • σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)) = ∅ := by
  obtain ⟨-, hinj, haP, -, hF⟩ := a2_part1 hU hij hi f
  have hKe := a2_part3a hU hij hi f
  have hsub : ({A2L i j 1, A2L i j 2} : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ) := (a2_part2b hU hij hi f).1 1
  have hne12 : (A2L i j 1) ≠ A2L i j 2 := fun h => absurd (hinj h) (by decide)
  have hne14 : (A2L i j 1) ≠ A2L i j 4 := fun h => absurd (hinj h) (by decide)
  have hne24 : (A2L i j 2) ≠ A2L i j 4 := fun h => absurd (hinj h) (by decide)
  have g1 : ({A2L i j 1} : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ) := gam_mk _ (fun b hb => (gam _ hsub).1 (by rw [Finset.mem_singleton.1 hb]; exact Finset.mem_insert_self _ _))
    fun a ha b hb h => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) h
  have g2 : ({A2L i j 2} : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ) := gam_mk _ (fun b hb => (gam _ hsub).1 (by rw [Finset.mem_singleton.1 hb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    fun a ha b hb h => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) h
  have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have ejj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
  have eij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  have st1 : ∀ g : W, σ cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j ↔ g = 1 ∨ g = cs.simple i := fun g => by
    constructor
    · intro h
      rcases f.grp g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals
        exfalso; revert h
        simp only [f.ext', mul_inv_rev, cs.inv_simple, Glue.geometricRepresentation_mul_apply, f.a1, f.b1, f.a2, f.b2, f.oij, f.ojj]; norm_num
    · rintro (rfl | rfl) <;> simp only [f.ext', cs.inv_simple, inv_one, Glue.geometricRepresentation_one_apply, f.a1, f.b1, f.oij, f.ojj] <;> norm_num
  have st2 : ∀ g : W, σ cs g⁻¹ (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j) → σ cs g (E1.lamP (Glue.toF16 χ) e (-simpleRoot i)) = σ cs (cs.simple j * cs.simple i) (E1.lamP (Glue.toF16 χ) e (-simpleRoot i)) := fun g => by
    rcases f.grp g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [f.ext', mul_inv_rev, cs.inv_simple, inv_one, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_one_apply,
        f.a1, f.b1, f.a2, f.b2, f.la, f.lb, f.oij, f.ojj, Finsupp.neg_apply, eii, eij] <;> norm_num
  have v1 : E1.formP M (simpleRoot i) (σ cs (cs.simple j) (TWM.fundW M j)) = 1 ∧ E1.formP M (simpleRoot j) (σ cs (cs.simple j) (TWM.fundW M j)) = -1 := by
    rw [f.a2, f.b2, f.oij, f.ojj]; norm_num
  have v2 : E1.formP M (simpleRoot i) (σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)) = -1 ∧ E1.formP M (simpleRoot j) (σ cs (cs.simple i * cs.simple j) (TWM.fundW M j)) = 0 := by
    rw [Glue.geometricRepresentation_mul_apply, f.a1, f.b1, v1.1, v1.2]; norm_num
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases (hKe _ g1 (Finset.singleton_nonempty _) 1).1 h with ⟨h, -⟩ | ⟨h, -⟩
    · have : A2L i j 2 ∈ ({A2L i j 1} : Finset (B →₀ ℝ)) := by
        change _ = ({A2L i j 1, A2L i j 2} : Finset (B →₀ ℝ)) at h; rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact hne12 (Finset.mem_singleton.1 this).symm
    · exact hne14 (Finset.singleton_injective h)
  · rcases (hKe _ g2 (Finset.singleton_nonempty _) 1).1 h with ⟨h, -⟩ | ⟨h, -⟩
    · have : A2L i j 1 ∈ ({A2L i j 2} : Finset (B →₀ ℝ)) := by
        change _ = ({A2L i j 1, A2L i j 2} : Finset (B →₀ ℝ)) at h; rw [h]; exact Finset.mem_insert_self _ _
      exact hne12 (Finset.mem_singleton.1 this)
    · exact hne24 (Finset.singleton_injective h)
  · rw [Set.ncard_eq_two]
    refine ⟨PFace (Glue.toF16 χ) e {simpleRoot i, simpleRoot i + simpleRoot j} 1, PFace (Glue.toF16 χ) e {simpleRoot i, simpleRoot i + simpleRoot j} (cs.simple i), fun h => ?_, ?_⟩
    · have h1 : (⟨simpleRoot i, σ cs 1 (E1.lamP (Glue.toF16 χ) e (simpleRoot i))⟩ : F16.CPFVtx B) ∈ PFace (Glue.toF16 χ) e {simpleRoot i, simpleRoot i + simpleRoot j} 1 :=
        (mem_pface _ e).2 ⟨Finset.mem_insert_self _ _, rfl⟩
      rw [h] at h1
      have h2 : σ cs 1 (E1.lamP (Glue.toF16 χ) e (simpleRoot i)) = σ cs (cs.simple i) (E1.lamP (Glue.toF16 χ) e (simpleRoot i)) := ((mem_pface _ e).1 h1).2
      rw [f.ext', Glue.geometricRepresentation_one_apply, f.a1, f.la, eii] at h2
      norm_num at h2
    · ext x
      constructor
      · rintro ⟨g, rfl, h⟩
        rcases (st1 g).1 h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨_, rfl, (st1 _).2 (Or.inl rfl)⟩
        · exact ⟨_, rfl, (st1 _).2 (Or.inr rfl)⟩
  · rw [Set.ncard_eq_one]
    refine ⟨PFace (Glue.toF16 χ) e {-simpleRoot i} (cs.simple j * cs.simple i), ?_⟩
    ext x
    constructor
    · rintro ⟨g, rfl, h⟩
      change PFace (Glue.toF16 χ) e {-simpleRoot i} g = PFace (Glue.toF16 χ) e {-simpleRoot i} (cs.simple j * cs.simple i)
      have h1 := st2 g h
      ext z
      rw [mem_pface, mem_pface]
      refine and_congr_right fun hz => ?_
      rw [Finset.mem_singleton.1 hz]
      exact ⟨fun h => h.trans h1, fun h => h.trans h1.symm⟩
    · intro h
      exact ⟨_, h, by rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]⟩
  · ext q
    constructor
    · rintro ⟨g, rfl⟩
      have : σ cs g (TWM.fundW M j) = TWM.fundW M j ∨ σ cs g (TWM.fundW M j) = σ cs (cs.simple j) (TWM.fundW M j) ∨ σ cs g (TWM.fundW M j) = σ cs (cs.simple i * cs.simple j) (TWM.fundW M j) := by
        rcases f.grp g with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [f.ext', Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_one_apply, f.a1, f.b1, f.a2, f.b2, f.oij, f.ojj] <;> norm_num
      exact this
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, (Glue.geometricRepresentation_one_apply cs _).symm⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  all_goals
    refine ⟨?_, ?_, ?_⟩ <;> rw [nqE f] <;> simp only [fsmulr, f.oij, f.ojj, v1.1, v1.2, v2.1, v2.2] <;> ext γ <;>
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_insert_iff]
  · have a : ¬ t * 0 < 0 := by simp
    have b : ¬ t * 1 < 0 := by linarith
    have c : ¬ t * 0 + t * 1 < 0 := by linarith
    simp only [a, b, c]; tauto
  · have a : ¬ t * 1 < 0 := by linarith
    have b : t * -1 < 0 := by linarith
    have c : ¬ t * 1 + t * -1 < 0 := by linarith
    simp only [a, b, c]; tauto
  · have a : t * -1 < 0 := by linarith
    have b : ¬ t * 0 < 0 := by simp
    have c : t * -1 + t * 0 < 0 := by linarith
    simp only [a, b, c]; tauto
  · have a : ¬ t * 0 < 0 := by simp
    have b : t * 1 < 0 := by linarith
    have c : t * 0 + t * 1 < 0 := by linarith
    simp only [a, b, c]; tauto
  · have a : t * 1 < 0 := by linarith
    have b : ¬ t * -1 < 0 := by linarith
    have c : ¬ t * 1 + t * -1 < 0 := by linarith
    simp only [a, b, c]; tauto
  · have a : ¬ t * -1 < 0 := by linarith
    have b : ¬ t * 0 < 0 := by simp
    have c : ¬ t * -1 + t * 0 < 0 := by linarith
    simp only [a, b, c]; tauto

open Classical in
theorem a2_part4 {χ : Bicolouring cs} {e : Bool} {i j : B} (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hi : χ.colour i = e) (f : A2F cs χ e i j) :
    R0.IsBlockVec χ e (TWM.fundW M j) ∧ R0B.Stab cs (TWM.fundW M j) = {1, cs.simple i} ∧ R0B.IsElliptic cs (TWM.fundW M j) (cs.simple i) ∧
      R0B.Lfix cs (cs.simple i) = {x | ∃ t : ℝ, x = t • simpleRoot i} ∧
      (∀ S, R0.IsFree χ e S ∧ S.Nonempty ↔ S = {simpleRoot i, simpleRoot i + simpleRoot j}) ∧
      R3.atoms χ e {simpleRoot i, simpleRoot i + simpleRoot j} = {{simpleRoot i, simpleRoot i + simpleRoot j}} ∧
      R3.MoOf χ e {simpleRoot i, simpleRoot i + simpleRoot j} = (1 / 2 : ℝ) • simpleRoot i ∧
      R0B.IsRealised χ e (cs.simple i) 1 {simpleRoot i, simpleRoot i + simpleRoot j} ∧
      R0B.IsRealised χ e (cs.simple i) (cs.simple i) {simpleRoot i, simpleRoot i + simpleRoot j} ∧
      σ cs (cs.simple i) ((1 / 2 : ℝ) • simpleRoot i) = -((1 / 2 : ℝ) • simpleRoot i) ∧
      ∀ γ ∈ positiveRoots cs, E1.formP M γ ((1 / 2 : ℝ) • simpleRoot i) * E1.formP M γ (-((1 / 2 : ℝ) • simpleRoot i)) < 0 := by
  obtain ⟨-, hinj, haP, -, hF⟩ := a2_part1 hU hij hi f
  obtain ⟨hpair, -, hS3⟩ := a2_part2b hU hij hi f
  have hsub : ({simpleRoot i, simpleRoot i + simpleRoot j} : Finset (B →₀ ℝ)) ∈ F16.gammaC (Glue.toF16 χ) := hpair 1
  have hne12 : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot i + simpleRoot j := fun h => absurd (@hinj 1 2 h) (by decide)
  have hne14 : (-simpleRoot i : B →₀ ℝ) ≠ simpleRoot i := fun h => absurd (@hinj 4 1 h) (by decide)
  have hne24 : (-simpleRoot i : B →₀ ℝ) ≠ simpleRoot i + simpleRoot j := fun h => absurd (@hinj 4 2 h) (by decide)
  have F1 : E3A.Flab (Glue.toF16 χ) e (simpleRoot i) = simpleRoot i + simpleRoot j := hF 1
  have F2 : E3A.Flab (Glue.toF16 χ) e (simpleRoot i + simpleRoot j) = simpleRoot i := hF 2
  have ce1 : ∀ k, χ.colour k = e → k = i := fun k hk => (hU k).resolve_right fun h => by rw [h, f.colj] at hk; revert hk; cases e <;> simp
  have eii : (simpleRoot i : B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have ejj : (simpleRoot j : B →₀ ℝ) j = 1 := Finsupp.single_eq_same
  have eij : (simpleRoot i : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hij.symm
  have eji : (simpleRoot j : B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  have hst : R0B.Stab cs (TWM.fundW M j) = {1, cs.simple i} := by
    ext g
    change σ cs g (TWM.fundW M j) = TWM.fundW M j ↔ g = 1 ∨ g = cs.simple i
    constructor
    · intro h
      rcases f.grp g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      all_goals
        exfalso; revert h
        simp only [f.ext', Glue.geometricRepresentation_mul_apply, f.a1, f.b1, f.a2, f.b2, f.oij, f.ojj]; norm_num
    · rintro (rfl | rfl) <;> simp only [f.ext', Glue.geometricRepresentation_one_apply, f.a1, f.b1, f.oij, f.ojj] <;> norm_num
  have hre : ∀ g : W, R0B.conj (cs.simple i) g = cs.simple i → R0B.IsRealised χ e (cs.simple i) g {simpleRoot i, simpleRoot i + simpleRoot j} := by
    intro g hg b hb
    rw [hg]
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [F1]; simp only [f.ext', HXR5.fP_neg, f.a1, f.b1, f.la, f.lb, Finsupp.add_apply, eii, ejj, eij, eji]; norm_num
    · rw [Finset.mem_singleton.1 hb, F2]; simp only [f.ext', HXR5.fP_neg, f.a1, f.b1, f.la, f.lb, Finsupp.add_apply, eii, ejj, eij, eji]; norm_num
  refine ⟨fun k hk => by rw [ce1 k hk]; exact f.oij, hst, ⟨by rw [hst]; exact Or.inr rfl, fun y => ?_⟩, ?_, fun S => ?_, ?_, ?_, hre 1 (by unfold R0B.conj; simp),
    hre _ (by unfold R0B.conj; simp), ?_, ?_⟩
  · have hiq : (simpleRoot i : B →₀ ℝ) ∈ R0.PhiQ cs (TWM.fundW M j) := ⟨(Glue.simpleRoot_mem_positiveRoots cs i).1, f.oij⟩
    constructor
    · intro h γ hγ
      have h1 : E1.formP M (simpleRoot i) y = 0 := by
        have := congrArg (E1.formP M (simpleRoot i)) h; rw [f.a1] at this; linarith
      have key : ∀ γ ∈ positiveRoots cs, E1.formP M γ (TWM.fundW M j) = 0 → E1.formP M γ y = 0 := by
        rw [posE f]
        refine ⟨fun _ => h1, fun h => ?_, fun h => ?_⟩
        · rw [f.ojj] at h; norm_num at h
        · rw [fadd, f.oij, f.ojj] at h; norm_num at h
      rcases root_cases hγ.1 with h2 | h2
      · exact key γ h2 hγ.2
      · have := key _ h2 (by rw [fnegl, hγ.2, neg_zero])
        rw [fnegl] at this; linarith
    · intro h
      have h1 := h _ hiq
      rw [f.ext', f.a1, f.b1, h1]; norm_num
  · ext y
    change σ cs (cs.simple i) y = -y ↔ ∃ t : ℝ, y = t • simpleRoot i
    constructor
    · intro h
      rw [f.ext', f.a1, f.b1, HXR5.fP_neg, HXR5.fP_neg] at h
      refine ⟨E1.formP M (simpleRoot i) y / 2, ?_⟩
      rw [f.ext', fsmulr, fsmulr, f.ii, f.ji]
      constructor
      · ring
      · linarith [h.2]
    · rintro ⟨t, rfl⟩
      rw [f.ext', f.a1, f.b1, HXR5.fP_neg, HXR5.fP_neg, fsmulr, fsmulr, f.ii, f.ji]
      constructor
      · rfl
      · ring
  · constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have h2' : S.image (E3A.Flab (Glue.toF16 χ) e) = S := by
        apply Finset.coe_injective; rw [Finset.coe_image]; exact h2
      rcases hS3 S h1 h4 h2' with h | rfl
      · exact h
      · exact absurd (Finset.mem_singleton_self _) (h3 i hi)
    · rintro rfl
      refine ⟨⟨hsub, ?_, fun k hk hb => ?_⟩, Finset.insert_nonempty _ _⟩
      · rw [← Finset.coe_image, Finset.image_insert, Finset.image_singleton, F1, F2, Finset.pair_comm]
      · rw [ce1 k hk] at hb
        rcases Finset.mem_insert.1 hb with hb | hb
        · exact hne14 hb
        · exact hne24 (Finset.mem_singleton.1 hb)
  · unfold R3.atoms
    rw [Finset.image_insert, Finset.image_singleton, F1, F2, Finset.pair_comm (simpleRoot i + simpleRoot j) (simpleRoot i)]
    simp
  · unfold R3.MoOf
    rw [Finset.card_pair hne12, Finset.sum_pair hne12]
    simp only [f.ext', fsmulr, faddr, f.la, f.lb, Finsupp.add_apply, eii, ejj, eij, eji, f.ii, f.ji]; norm_num
  · simp only [f.ext', f.a1, f.b1, HXR5.fP_neg, fsmulr, f.ii, f.ji]; norm_num
  · rw [posE f]
    simp only [HXR5.fP_neg, fsmulr, fadd, f.ii, f.ji]; norm_num

theorem unitProof_A2 : UNIT_A2 := by
  intro B W _ M _ _ cs χ e i j hU hij hm hi
  have f := a2f cs χ e hU hij hm hi
  exact ⟨a2_part1 hU hij hi f, ⟨a2_part2 hU hij hi f, (a2_part2b hU hij hi f).1, (a2_part2b hU hij hi f).2.1⟩,
    ⟨a2_part3a hU hij hi f, a2_part3b hU hij hi f⟩, a2_part4 hU hij hi f⟩

end A2
end REM3

namespace REM3

section wallN
open F26

/-- The wall of a positive root is the union of the cones of the cluster faces with `n - 1` labels in its hyperplane. -/
def UNIT_WALLU : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool),
    ∀ γ ∈ positiveRoots cs,
      G2.Wall χ e γ = {y | ∃ S ∈ F16.gammaC (Glue.toF16 χ), S.card = Fintype.card B - 1 ∧ (∀ x ∈ G4.LamCone χ e S, E1.formP M γ x = 0) ∧ y ∈ G4.LamCone χ e S}

theorem fsumr {B : Type} [Fintype B] {M : CoxeterMatrix B} (γ : B →₀ ℝ) (S : Finset (B →₀ ℝ)) (f : (B →₀ ℝ) → B →₀ ℝ) :
    E1.formP M γ (∑ b ∈ S, f b) = ∑ b ∈ S, E1.formP M γ (f b) := by
  unfold E1.formP; rw [map_sum, Finset.mul_sum]

theorem unitProof_WALLU : UNIT_WALLU := by
  classical
  intro B W _ M _ _ cs χ e γ hγ
  obtain ⟨g1, g2, -⟩ := G4.unitProof_G4 B W M cs χ e γ hγ
  have hcone : ∀ S, γ ∈ G3.PhiS χ e S ↔ γ ∈ roots cs ∧ ∀ x ∈ G4.LamCone χ e S, E1.formP M γ x = 0 := fun S => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro x ⟨t, -, rfl⟩
      rw [fsumr]
      refine Finset.sum_eq_zero fun b hb => ?_
      unfold E1.formP; rw [map_smul, smul_eq_mul]
      have := h2 b hb; unfold E1.formP at this
      rw [mul_left_comm, this, mul_zero]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun b hb => h2 _ ⟨fun c => if c = b then 1 else 0, fun c _ => ?_, ?_⟩⟩
      · dsimp only; split_ifs <;> norm_num
      · rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd hb h
  apply Set.eq_of_subset_of_subset
  · intro y hy
    -- the finite union of the closed cones
    set F : Finset (Finset (B →₀ ℝ)) := (F16.gammaC (Glue.toF16 χ)).filter fun S => S.card = Fintype.card B - 1 ∧ γ ∈ G3.PhiS χ e S with hF
    have hcl : IsClosed (⋃ S ∈ F, {f : B → ℝ | ∃ z : B →₀ ℝ, z ∈ G4.LamCone χ e S ∧ ⇑z = f}) :=
      Set.Finite.isClosed_biUnion F.finite_toSet fun S hS => HXF2BCAux.cone_closed (Glue.toF16 χ) e ((Finset.mem_filter.1 hS).1)
    have hmem : (⇑y : B → ℝ) ∈ closure (⋃ S ∈ F, {f : B → ℝ | ∃ z : B →₀ ℝ, z ∈ G4.LamCone χ e S ∧ ⇑z = f}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y', hy', hd⟩ := C2a.unitProof_C2a B W M cs χ e γ hγ y hy (ε / 2) (by linarith)
      refine ⟨⇑y', ?_, ?_⟩
      · have hgy : γ ∈ G5.Ro χ e y' := by rw [hy']; exact rfl
        obtain ⟨S', hS', t', ht', hyt⟩ := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).1 y'
        have hc : G4.IsCarrier χ e y' S' := ⟨hS', t', ht', hyt⟩
        have h1 := (C2n.unitProof_C2n B W M cs χ e γ y' hy' S' hc).1
        have h2 : γ ∈ G3.PhiS χ e S' := (g1 y' S' hc).2 hgy.2
        refine Set.mem_biUnion (show S' ∈ F from Finset.mem_filter.2 ⟨hS', h1, h2⟩) ⟨y', ?_, rfl⟩
        exact ⟨t', fun b hb => (ht' b hb).le, hyt⟩
      · rw [dist_pi_lt_iff hε]
        intro i
        rw [Real.dist_eq, abs_sub_comm]
        linarith [hd i]
    rw [hcl.closure_eq] at hmem
    obtain ⟨S, hS, z, hz, hzy⟩ := Set.mem_iUnion₂.1 hmem
    have hzy' : z = y := DFunLike.coe_injective hzy
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hS
    exact ⟨S, h1, h2, ((hcone S).1 h3).2, hzy' ▸ hz⟩
  · rintro y ⟨S, h1, -, h3, h4⟩
    exact (g2 y).2 ⟨S, h1, (hcone S).2 ⟨hγ.1, h3⟩, h4⟩

end wallN

section tops
open F16 F18
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/--
For `X = X_K` the element of minimal length of the top is that of the given element. -/
def UNIT_TOPS : Prop :=
  (∀ (Q : CoxFactor) (A : Set (Q.B →₀ ℝ)), A ⊆ roots Q.cs → ∀ y ∈ S94.PFof Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M A),
    (∃ (u ξ : Q.G), PRINTBR.absOrd Q.cs ξ (PRINTBR.coxC Q.chi) ∧ PRINTBR.coset u (PRINTBR.ncPar Q.cs ξ) ⊆ y ∧
      PRINTBR.coset u (PRINTBR.ncPar Q.cs ξ) ∈ S94.PFof Q.cs (PRINTBR.coxC Q.chi) (QGFlats.flatOf Q.M A) ∧
      (∀ v, v ∈ QGFlats.flatOf Q.M A ↔ ∃ x ∈ PRINTBR.fixSp Q.cs ξ, v = CoxeterSystem.geometricRepresentation Q.cs u x) ∧
      Module.finrank ℝ (PRINTBR.fixSp Q.cs ξ) = Module.finrank ℝ (QGFlats.flatOf Q.M A)) ∧
    ∀ u ξ : Q.G, y = PRINTBR.coset u (PRINTBR.ncPar Q.cs ξ) →
      (∀ v ∈ PRINTBR.fixSp Q.cs ξ, CoxeterSystem.geometricRepresentation Q.cs u v ∈ QGFlats.flatOf Q.M A) →
      Module.finrank ℝ (PRINTBR.fixSp Q.cs ξ) ≤ Module.finrank ℝ (QGFlats.flatOf Q.M A)) ∧
  ∀ (Q : CoxFactor) (K : Set Q.B), ∀ (m π : Q.G), π ∈ PRINTBR.NC Q.cs Q.chi →
    (∀ v ∈ PRINTBR.fixSp Q.cs π, CoxeterSystem.geometricRepresentation Q.cs m v ∈ QGFlats.flatOf Q.M (simpleRoot '' K)) →
    (∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs π), Q.cs.length m ≤ Q.cs.length x) →
    ∃ ξ ∈ PRINTBR.NC Q.cs Q.chi, PRINTBR.coset m (PRINTBR.ncPar Q.cs ξ) ⊆ PRINTBR.coset m (PRINTBR.ncPar Q.cs π) ∧
      (∀ v, v ∈ QGFlats.flatOf Q.M (simpleRoot '' K) ↔ ∃ x ∈ PRINTBR.fixSp Q.cs ξ, v = CoxeterSystem.geometricRepresentation Q.cs m x) ∧
      ∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs ξ), Q.cs.length m ≤ Q.cs.length x

local notation "ρ" => CoxeterSystem.geometricRepresentation

theorem mem_flatOf (Q : CoxFactor) (A : Set (Q.B →₀ ℝ)) (v : Q.B →₀ ℝ) :
    v ∈ QGFlats.flatOf Q.M A ↔ ∀ r ∈ A, CoxeterMatrix.geometricForm Q.M r v = 0 := by
  unfold QGFlats.flatOf
  rw [Submodule.mem_iInf]
  refine forall_congr' fun r => ?_
  rw [Submodule.mem_iInf]
  exact Iff.rfl

theorem topK (Q : CoxFactor) (K : Set Q.B) (m π : Q.G) (hπ : π ∈ PRINTBR.NC Q.cs Q.chi)
    (hX : ∀ v ∈ PRINTBR.fixSp Q.cs π, ρ Q.cs m v ∈ QGFlats.flatOf Q.M (simpleRoot '' K))
    (hmin : ∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs π), Q.cs.length m ≤ Q.cs.length x) :
    ∃ ξ ∈ PRINTBR.NC Q.cs Q.chi, PRINTBR.coset m (PRINTBR.ncPar Q.cs ξ) ⊆ PRINTBR.coset m (PRINTBR.ncPar Q.cs π) ∧
      (∀ v, v ∈ QGFlats.flatOf Q.M (simpleRoot '' K) ↔ ∃ x ∈ PRINTBR.fixSp Q.cs ξ, v = ρ Q.cs m x) ∧
      ∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar Q.cs ξ), Q.cs.length m ≤ Q.cs.length x := by
  classical
  have hflat : ∀ v, v ∈ QGFlats.flatOf Q.M (simpleRoot '' K) ↔ ∀ k ∈ K, CoxeterMatrix.geometricForm Q.M (simpleRoot k) v = 0 := fun v => by
    rw [mem_flatOf]; exact ⟨fun h k hk => h _ ⟨k, hk, rfl⟩, by rintro h _ ⟨k, hk, rfl⟩; exact h k hk⟩
  obtain ⟨ξ, hξ, hW⟩ := P3S93X.unitProof_S93X Q.B Q.G Q.M Q.cs Q.chi K m π hπ (fun v hv k hk => (hflat _).1 (hX v hv) k hk) hmin
  have hpara : ∀ u ∈ parabolic Q.cs K, ∀ v ∈ QGFlats.flatOf Q.M (simpleRoot '' K), ρ Q.cs u v = v := fun u hu v hv => by
    have h := HXP3FLAT.para_fix Q (Finset.univ.filter fun i => i ∈ K) v (fun i hi => (hflat v).1 hv i (Finset.mem_filter.1 hi).2) u
      (by have : ((Finset.univ.filter fun i => i ∈ K : Finset Q.B) : Set Q.B) = K := by ext i; simp
          rw [this]; exact hu)
    exact h
  have hsub : PRINTBR.ncPar Q.cs ξ ⊆ PRINTBR.ncPar Q.cs π := by
    intro x hx
    rw [← hW] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    intro v hv
    rw [S9NC.mf, S9NC.rho_mul, S9NC.rho_mul, hpara u hu _ (hX v hv), S9NC.rho_inv]
  refine ⟨ξ, hξ, ?_, fun v => ⟨fun hv => ?_, ?_⟩, ?_⟩
  · rintro x ⟨y, hy, rfl⟩; exact ⟨y, hsub hy, rfl⟩
  · refine ⟨ρ Q.cs m⁻¹ v, ?_, (S9NC.rho_inv' Q.cs m v).symm⟩
    have h1 : ξ ∈ PRINTBR.ncPar Q.cs ξ := show PRINTBR.fixSp Q.cs ξ ≤ PRINTBR.fixSp Q.cs ξ from le_rfl
    rw [← hW] at h1
    obtain ⟨u, hu, hξu⟩ := h1
    rw [S9NC.mf]
    conv_lhs => rw [hξu]
    rw [S9NC.rho_mul, S9NC.rho_mul, S9NC.rho_inv', hpara u hu v hv]
  · rintro ⟨x, hx, rfl⟩
    rw [hflat]
    intro k hk
    have h1 : m⁻¹ * Q.cs.simple k * m ∈ PRINTBR.ncPar Q.cs ξ := by rw [← hW]; exact ⟨_, Subgroup.subset_closure ⟨k, hk, rfl⟩, rfl⟩
    have h2 := (S9NC.mf Q.cs _ x).1 (h1 hx)
    rw [S9NC.rho_mul, S9NC.rho_mul] at h2
    have h3 := congrArg (ρ Q.cs m) h2
    rw [S9NC.rho_inv'] at h3
    exact (HXP3FLAT.hsi Q k _).1 h3
  · rintro x ⟨y, hy, rfl⟩; exact hmin _ ⟨y, hsub hy, rfl⟩

theorem flat_transl (Q : CoxFactor) (A : Set (Q.B →₀ ℝ)) (hA : A ⊆ roots Q.cs) :
    ∃ (g : Q.G) (K : Set Q.B), ∀ v, v ∈ QGFlats.flatOf Q.M A ↔ ρ Q.cs g⁻¹ v ∈ QGFlats.flatOf Q.M (simpleRoot '' K) := by
  classical
  obtain ⟨g, P, h⟩ := HXP3FLAT.para Q (QGFlats.flatOf Q.M A : Set (Q.B →₀ ℝ))
  refine ⟨g, (P : Set Q.B), fun v => ?_⟩
  rw [mem_flatOf Q (simpleRoot '' (P : Set Q.B))]
  constructor
  · rintro hv _ ⟨i, hi, rfl⟩
    have h1 := (h (g * Q.cs.simple i * g⁻¹)).2 (by
      rw [show g⁻¹ * (g * Q.cs.simple i * g⁻¹) * g = Q.cs.simple i by group]
      exact HXP3FLAT.simple_mem Q P hi) v hv
    refine (HXP3FLAT.hsi Q i _).1 ?_
    have := congrArg (ρ Q.cs g⁻¹) h1
    change ρ Q.cs g⁻¹ (ρ Q.cs (g * Q.cs.simple i * g⁻¹) v) = _ at this
    rwa [S9NC.rho_mul, S9NC.rho_mul, S9NC.rho_inv] at this
  · intro hv
    rw [mem_flatOf]
    intro r hr
    obtain ⟨x, i, hxi⟩ := hA hr
    -- the reflection of `r`
    have hrefl : ∀ z, ρ Q.cs (x * Q.cs.simple i * x⁻¹) z = z ↔ CoxeterMatrix.geometricForm Q.M r z = 0 := fun z => by
      have h1 : CoxeterMatrix.geometricForm Q.M r z = CoxeterMatrix.geometricForm Q.M (simpleRoot i) (ρ Q.cs x⁻¹ z) := by
        rw [← hxi, ← S9NC.form_rho Q.cs x (simpleRoot i), S9NC.rho_inv']
      rw [h1, S9NC.rho_mul, S9NC.rho_mul]
      refine Iff.trans ?_ (HXP3FLAT.hsi Q i (ρ Q.cs x⁻¹ z))
      change _ ↔ ρ Q.cs (Q.cs.simple i) (ρ Q.cs x⁻¹ z) = ρ Q.cs x⁻¹ z
      constructor
      · intro h; have := congrArg (ρ Q.cs x⁻¹) h; rwa [S9NC.rho_inv] at this
      · intro h; rw [h, S9NC.rho_inv']
    have h2 := (h (x * Q.cs.simple i * x⁻¹)).1 fun z hz => (hrefl z).2 ((mem_flatOf Q A z).1 hz r hr)
    have h3 := HXP3FLAT.para_fix Q P (ρ Q.cs g⁻¹ v) (fun i hi => hv _ ⟨i, hi, rfl⟩) _ h2
    change ρ Q.cs (g⁻¹ * (x * Q.cs.simple i * x⁻¹) * g) (ρ Q.cs g⁻¹ v) = ρ Q.cs g⁻¹ v at h3
    rw [S9NC.rho_mul, S9NC.rho_mul, S9NC.rho_inv'] at h3
    have h4 := congrArg (ρ Q.cs g) h3
    rw [S9NC.rho_inv', S9NC.rho_inv'] at h4
    exact (hrefl v).1 h4

theorem unitProof_TOPS : UNIT_TOPS := by
  classical
  refine ⟨fun Q A hA y hy => ⟨?_, fun u ξ hyu hX => ?_⟩, topK⟩
  · obtain ⟨w, π, hπ, rfl, hX⟩ := hy
    obtain ⟨g, K, hg⟩ := flat_transl Q A hA
    -- the element of minimal length of `g⁻¹ w W_π`
    obtain ⟨m, hm, hmin⟩ : ∃ m ∈ PRINTBR.coset (g⁻¹ * w) (PRINTBR.ncPar Q.cs π), ∀ x ∈ PRINTBR.coset (g⁻¹ * w) (PRINTBR.ncPar Q.cs π), Q.cs.length m ≤ Q.cs.length x := by
      have hne : (PRINTBR.coset (g⁻¹ * w) (PRINTBR.ncPar Q.cs π)).Nonempty := ⟨g⁻¹ * w * π, π, show PRINTBR.fixSp Q.cs π ≤ PRINTBR.fixSp Q.cs π from le_rfl, rfl⟩
      exact Set.exists_min_image _ _ (Set.toFinite _) hne
    obtain ⟨p, hp, rfl⟩ := hm
    have hmul : ∀ a b : Q.G, a ∈ PRINTBR.ncPar Q.cs π → b ∈ PRINTBR.ncPar Q.cs π → a * b ∈ PRINTBR.ncPar Q.cs π := fun a b ha hb v hv => by
      rw [S9NC.mf, S9NC.rho_mul, (S9NC.mf _ _ _).1 (hb hv), (S9NC.mf _ _ _).1 (ha hv)]
    have hsubc : PRINTBR.coset (g⁻¹ * w * p) (PRINTBR.ncPar Q.cs π) ⊆ PRINTBR.coset (g⁻¹ * w) (PRINTBR.ncPar Q.cs π) := by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨p * y, hmul p y hp hy, by group⟩
    obtain ⟨ξ, hξ, h1, h2, -⟩ := topK Q K (g⁻¹ * w * p) π hπ (fun v hv => by
      rw [S9NC.rho_mul, (S9NC.mf _ _ _).1 (hp hv), S9NC.rho_mul]; exact (hg _).1 (hX v hv)) fun x hx => hmin x (hsubc hx)
    have h2' : ∀ v, v ∈ QGFlats.flatOf Q.M A ↔ ∃ x ∈ PRINTBR.fixSp Q.cs ξ, v = ρ Q.cs (w * p) x := fun v => by
      rw [hg, h2]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [show g⁻¹ * w * p = g⁻¹ * (w * p) by group, S9NC.rho_mul]
      constructor
      · intro h; have := congrArg (ρ Q.cs g) h; rwa [S9NC.rho_inv', S9NC.rho_inv'] at this
      · intro h; rw [h]
    refine ⟨w * p, ξ, hξ, ?_, ⟨w * p, ξ, hξ, rfl, fun v hv => (h2' _).2 ⟨v, hv, rfl⟩⟩, h2', ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hz'⟩ := h1 ⟨y, hy, rfl⟩
      have hyz : y = z := mul_left_cancel hz'
      exact ⟨p * y, hmul p y hp (hyz ▸ hz), by group⟩
    · have hinj : Function.Injective (ρ Q.cs (w * p)) := fun a b h => by
        have := congrArg (ρ Q.cs (w * p)⁻¹) h; rwa [S9NC.rho_inv, S9NC.rho_inv] at this
      have hmap : (PRINTBR.fixSp Q.cs ξ).map (ρ Q.cs (w * p)) = QGFlats.flatOf Q.M A := by
        ext v; rw [Submodule.mem_map, h2']
        exact exists_congr fun x => and_congr_right fun _ => eq_comm
      rw [← hmap]
      exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
  · have hinj : Function.Injective (ρ Q.cs u) := fun a b h => by
      have := congrArg (ρ Q.cs u⁻¹) h; rwa [S9NC.rho_inv, S9NC.rho_inv] at this
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (PRINTBR.fixSp Q.cs ξ))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hX v hv

end tops
end REM3

namespace REM3

open F1 F16 F18 HXRF RHOP LCDNE

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- `e₁ ↦ e₂ ↦ -e₁`, `e₃ ↦ e₄ ↦ -e₃`. -/
def v4 : SPerm 4 := ⟨⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩, ![1, -1, 1, -1], by decide⟩

/-- `e₁ ↦ e₂ ↦ e₃ ↦ e₄ ↦ -e₁`, `e₅ ↦ -e₅`. -/
def v5 : SPerm 5 := ⟨⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩, ![1, 1, 1, -1, -1], by decide⟩

/-- The coordinates of type `D_n`: `T` carries `α_i` to `e_i - e_(i+1)` for `i < n` and `α_n` to `e_(n-1) + e_n`, and `W` into the signed
permutations with an even number of signs; `e` numbers the nodes. -/
def IsDnCoord (Q : CoxFactor) (n : ℕ) (e : Q.B ≃ Fin n) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] Vec n) : Prop :=
  IsDn Q.M n e ∧ SG5BR.IsDModel Q n T ∧
    (∀ i j : Fin n, j.val = i.val + 1 → T (simpleRoot (e.symm i)) = Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ∧
    ∀ i j : Fin n, i.val + 2 = n → j.val + 1 = n → T (simpleRoot (e.symm j)) = Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)

open Classical in
/-- The numbers. -/
def UNIT_DEX : Prop :=
  (∀ (Q : CoxFactor) (e : Q.B ≃ Fin 4) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] Vec 4), IsDnCoord Q 4 e T → ∀ w : Q.G,
    (∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v4 (T x)) → ∀ F : F16.Refl,
      InD v4 ∧ w * w ≠ 1 ∧ (∀ x, CoxeterSystem.geometricRepresentation Q.cs (w * w) x = -x) ∧ fixP Q w = 0 ∧ fixN Q w = 0 ∧
      (InJ Q F (e.symm 1) → sizeJ Q F = 1 ∧ sizeJ' Q F = 3 ∧ corrJ Q F w = -2 ∧ fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F = 2 * (-1)) ∧
      (¬ InJ Q F (e.symm 1) → sizeJ Q F = 3 ∧ sizeJ' Q F = 1 ∧ corrJ Q F w = 2 ∧ fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F = 2 * 1) ∧
      SG2.rJ Q F w = 0 ∧ Kfw Q.cs Q.chi F w = {∅}) ∧
  ∀ (Q : CoxFactor) (e : Q.B ≃ Fin 5) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] Vec 5), IsDnCoord Q 5 e T → ∀ w : Q.G,
    (∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v5 (T x)) → ∀ F : F16.Refl,
      InD v5 ∧ fixP Q w = 0 ∧ fixN Q w = 1 ∧ corrJ Q F w = 0 ∧
      (InJ Q F (e.symm 2) → sizeJ Q F = 2 ∧ sizeJ' Q F = 3 ∧ SG2.rJ Q F w = 0 ∧ Kfw Q.cs Q.chi F w = {∅} ∧
        fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F - (-2) = 2 * 1) ∧
      (¬ InJ Q F (e.symm 2) → sizeJ Q F = 3 ∧ sizeJ' Q F = 2 ∧ SG2.rJ Q F w = 1 ∧ dim (Kfw Q.cs Q.chi F w) = 0 ∧
        fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F - 2 = 2 * 0)

instance (n i j : ℕ) : Decidable (DnAdj n i j) := by unfold DnAdj; infer_instance

open Classical in
theorem cyc4 : cycles v4 = {{0, 1}, {2, 3}} := by
  have h : ∀ i j, v4.σ.SameCycle i j ↔ j ∈ (![{0, 1}, {0, 1}, {2, 3}, {2, 3}] : Fin 4 → Finset (Fin 4)) i := by decide
  have h2 : (fun i => Finset.univ.filter fun j => v4.σ.SameCycle i j) = (![{0, 1}, {0, 1}, {2, 3}, {2, 3}] : Fin 4 → Finset (Fin 4)) := by
    funext i; ext j; rw [Finset.mem_filter, h]; simp
  unfold cycles
  rw [h2]
  ext O
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

open Classical in
theorem cyc5 : cycles v5 = {{0, 1, 2, 3}, {4}} := by
  have h : ∀ i j, v5.σ.SameCycle i j ↔ j ∈ (![{0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {4}] : Fin 5 → Finset (Fin 5)) i := by decide
  have h2 : (fun i => Finset.univ.filter fun j => v5.σ.SameCycle i j) = (![{0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {4}] : Fin 5 → Finset (Fin 5)) := by
    funext i; ext j; rw [Finset.mem_filter, h]; simp
  unfold cycles
  rw [h2]
  ext O
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩

theorem br_iff (Q : CoxFactor) {n : ℕ} (e : Q.B ≃ Fin n) (h : IsDn Q.M n e) (i : Fin n) :
    DIMC.Br Q (e.symm i) ↔ (Finset.univ.filter fun j : Fin n => j ≠ i ∧ DnAdj n (i + 1) (j + 1)).card = 3 := by
  classical
  unfold DIMC.Br
  have hs : {j | j ≠ e.symm i ∧ bf Q (simpleRoot (e.symm i)) (simpleRoot j) ≠ 0} = e.symm '' ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ DnAdj n (i + 1) (j + 1) : Finset (Fin n)) : Set (Fin n)) := by
    ext j
    obtain ⟨k, rfl⟩ := e.symm.surjective j
    rw [e.symm.injective.mem_set_image, Finset.mem_coe, Finset.mem_filter]
    change (e.symm k ≠ e.symm i ∧ bf Q (simpleRoot (e.symm i)) (simpleRoot (e.symm k)) ≠ 0) ↔ _
    rw [e.symm.injective.ne_iff]
    simp only [Finset.mem_univ, true_and]
    refine and_congr_right fun hk => ?_
    have h1 : bf Q (simpleRoot (e.symm i)) (simpleRoot (e.symm k)) = -Real.cos (Real.pi / Q.M (e.symm i) (e.symm k)) := F16.Glue.geometricForm_simpleRoot_simpleRoot _ _
    rw [h1, h, ite_eq_right (fun h => hk (e.symm.injective h).symm), e.apply_symm_apply, e.apply_symm_apply]
    by_cases h2 : DnAdj n (i + 1) (k + 1)
    · rw [ite_eq_left h2]; simp only [h2, iff_true]; push_cast; rw [Real.cos_pi_div_three]; norm_num
    · rw [ite_eq_right h2]; simp only [h2, iff_false]; push_cast; rw [Real.cos_pi_div_two]; norm_num
  rw [hs, Set.ncard_image_of_injective _ e.symm.injective, Set.ncard_coe_finset]

theorem sizes (Q : CoxFactor) (F : F16.Refl) (b : Q.B) :
    (InJ Q F b → sizeJ Q F = (Finset.univ.filter fun i => Q.chi.colour i = Q.chi.colour b).card ∧ sizeJ' Q F = (Finset.univ.filter fun i => Q.chi.colour i ≠ Q.chi.colour b).card) ∧
    (¬ InJ Q F b → sizeJ' Q F = (Finset.univ.filter fun i => Q.chi.colour i = Q.chi.colour b).card ∧ sizeJ Q F = (Finset.univ.filter fun i => Q.chi.colour i ≠ Q.chi.colour b).card) := by
  classical
  have hb : ∀ x y z : Bool, y = z → (x = z ↔ x = y) := by decide
  have hb' : ∀ x y z : Bool, y ≠ z → (x = z ↔ x ≠ y) := by decide
  constructor
  · intro h
    have key : ∀ i, InJ Q F i ↔ Q.chi.colour i = Q.chi.colour b := fun i => hb _ _ _ h
    unfold sizeJ sizeJ'
    simp only [key]
    first | exact ⟨trivial, trivial⟩ | exact ⟨trivial, rfl⟩ | simp
  · intro h
    have key : ∀ i, InJ Q F i ↔ Q.chi.colour i ≠ Q.chi.colour b := fun i => hb' _ _ _ h
    unfold sizeJ sizeJ'
    simp only [key, not_not]
    first | exact ⟨trivial, trivial⟩ | exact ⟨trivial, rfl⟩ | simp

theorem kfw_triv (Q : CoxFactor) (F : F16.Refl) (w : Q.G) (h : dim (Kfw Q.cs Q.chi F w) = -1) : Kfw Q.cs Q.chi F w = {∅} := by
  classical
  have hc : IsComplex (Kfw Q.cs Q.chi F w) := F16.OrbitApi.orbitC_isComplex _ _ (F16.CpfApi.cpf_isComplex Q.cs Q.chi)
  unfold dim at h
  have h1 : (Kfw Q.cs Q.chi F w).sup Finset.card = 0 := by omega
  ext s
  rw [Finset.mem_singleton]
  constructor
  · intro hs
    have := Finset.le_sup (f := Finset.card) hs
    rw [h1] at this
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 this)
  · rintro rfl; exact hc.1

theorem unitProof_DEX : UNIT_DEX := by
  classical
  constructor
  · intro Q e T ⟨hD, hT, hT1, hT2⟩ w hw F
    have hInD : InD v4 := by unfold InD; decide
    have hP := P3L67.unitProof_P3L67 4 le_rfl Q T hT w v4 hInD hw F
    have p1 : ∏ j ∈ ({0, 1} : Finset (Fin 4)), v4.ε j = -1 := by decide
    have p2 : ∏ j ∈ ({2, 3} : Finset (Fin 4)), v4.ε j = -1 := by decide
    have hne : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
    have hq : qneg v4 = 2 := by
      unfold qneg
      rw [cyc4, Finset.filter_true_of_mem, Finset.card_pair hne]
      intro O hO
      rcases Finset.mem_insert.1 hO with rfl | hO
      · exact ⟨by decide, p1⟩
      · rw [Finset.mem_singleton.1 hO]; exact ⟨by decide, p2⟩
    have h0 : fixP Q w = 0 := by
      rw [hP.2.2.1, cyc4, Finset.filter_false_of_mem]
      · simp
      · intro O hO
        rcases Finset.mem_insert.1 hO with rfl | hO
        · rw [p1]; norm_num
        · rw [Finset.mem_singleton.1 hO, p2]; norm_num
    have h1 : fixN Q w = 0 := by
      rw [hP.2.2.2, cyc4, Finset.filter_false_of_mem, Finset.filter_false_of_mem]
      · simp
      · intro O hO
        rcases Finset.mem_insert.1 hO with rfl | hO
        · exact fun h => absurd h.2 (by decide)
        · rw [Finset.mem_singleton.1 hO]; exact fun h => absurd h.2 (by decide)
      · intro O hO
        rcases Finset.mem_insert.1 hO with rfl | hO
        · rw [p1]; norm_num
        · rw [Finset.mem_singleton.1 hO, p2]; norm_num
    have hc : corrJ Q F w ≠ 0 := hP.1.2 (by rw [hq]; decide)
    have hbr : (∃ b, DIMC.Br Q b ∧ InJ Q F b) ↔ InJ Q F (e.symm 1) := by
      have : ∀ i : Fin 4, (Finset.univ.filter fun j : Fin 4 => j ≠ i ∧ DnAdj 4 (i + 1) (j + 1)).card = 3 ↔ i = 1 := by decide
      constructor
      · rintro ⟨b, hb, hj⟩
        obtain ⟨i, rfl⟩ := e.symm.surjective b
        rw [br_iff Q e hD, this] at hb
        rwa [hb] at hj
      · intro h; exact ⟨_, (br_iff Q e hD 1).2 ((this 1).2 rfl), h⟩
    have hcv := hP.2.1 hc
    obtain ⟨-, h2, h3, -⟩ := unitProof_DNCOL Q.B Q.G Q.M Q.cs ⟨Q.chi.colour, Q.chi.comm⟩ 4 le_rfl e hD
    have h2' : Q.chi.colour (e.symm 1) ≠ Q.chi.colour (e.symm 0) := fun h => absurd (h2.1 h) (by decide)
    obtain ⟨h4, h5⟩ := h3 (by decide)
    have s1 := sizes Q F (e.symm 0)
    have hJ : InJ Q F (e.symm 0) ↔ ¬ InJ Q F (e.symm 1) := by
      have : ∀ x y z : Bool, x ≠ y → (y = z ↔ ¬ x = z) := by decide
      exact this _ _ _ h2'
    have h4' : (Finset.univ.filter fun i => Q.chi.colour i = Q.chi.colour (e.symm 0)).card = 3 := h4
    have h5' : (Finset.univ.filter fun i => Q.chi.colour i ≠ Q.chi.colour (e.symm 0)).card = 1 := h5
    rw [h4', h5'] at s1
    have hr := two_rJ Q F w
    have hd := (unitProof_CORR Q F w).2.2.2.2.1
    have hww : ∀ x, CoxeterSystem.geometricRepresentation Q.cs (w * w) x = -x := fun x => by
      rw [map_mul]
      apply T.injective
      change T (CoxeterSystem.geometricRepresentation Q.cs w (CoxeterSystem.geometricRepresentation Q.cs w x)) = _
      rw [hw, hw, map_neg]
      funext k
      fin_cases k <;> simp [LCDNE.act, v4]
    have hfin : (InJ Q F (e.symm 1) → sizeJ Q F = 1 ∧ sizeJ' Q F = 3 ∧ corrJ Q F w = -2) ∧ (¬ InJ Q F (e.symm 1) → sizeJ Q F = 3 ∧ sizeJ' Q F = 1 ∧ corrJ Q F w = 2) := by
      constructor
      · intro h
        have h6 := s1.2 (fun h' => hJ.1 h' h)
        exact ⟨by exact_mod_cast h6.2, by exact_mod_cast h6.1, by rw [hcv, ite_eq_left (hbr.2 h)]⟩
      · intro h
        have h6 := s1.1 (hJ.2 h)
        exact ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2, by rw [hcv, ite_eq_right (fun h' => h (hbr.1 h'))]⟩
    have hr0 : SG2.rJ Q F w = 0 := by
      unfold twoR at hr
      by_cases h : InJ Q F (e.symm 1)
      · obtain ⟨a, b, c⟩ := hfin.1 h; omega
      · obtain ⟨a, b, c⟩ := hfin.2 h; omega
    refine ⟨hInD, fun h => ?_, hww, h0, h1, fun h => ?_, fun h => ?_, hr0, kfw_triv Q F w (by rw [hd, hr0]; rfl)⟩
    · have h7 := hww (simpleRoot (e.symm 0))
      rw [h, map_one] at h7
      have h8 := DFunLike.congr_fun h7 (e.symm 0)
      change (simpleRoot (e.symm 0) : Q.B →₀ ℝ) (e.symm 0) = -(simpleRoot (e.symm 0) : Q.B →₀ ℝ) (e.symm 0) at h8
      rw [show (simpleRoot (e.symm 0) : Q.B →₀ ℝ) (e.symm 0) = 1 from Finsupp.single_eq_same] at h8
      norm_num at h8
    · obtain ⟨a, b, c⟩ := hfin.1 h; exact ⟨a, b, c, by omega⟩
    · obtain ⟨a, b, c⟩ := hfin.2 h; exact ⟨a, b, c, by omega⟩
  · intro Q e T ⟨hD, hT, hT1, hT2⟩ w hw F
    have hInD : InD v5 := by unfold InD; decide
    have hP := P3L67.unitProof_P3L67 5 (by norm_num) Q T hT w v5 hInD hw F
    have p1 : ∏ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), v5.ε j = -1 := by decide
    have p2 : ∏ j ∈ ({4} : Finset (Fin 5)), v5.ε j = -1 := by decide
    have hne : ({0, 1, 2, 3} : Finset (Fin 5)) ≠ {4} := by decide
    have hq : qneg v5 = 1 := by
      unfold qneg
      rw [cyc5, Finset.filter_insert, Finset.filter_singleton, ite_eq_left ⟨by decide, p1⟩, ite_eq_right (fun h => absurd h.1 (by decide))]
      rfl
    have h0 : fixP Q w = 0 := by
      rw [hP.2.2.1, cyc5, Finset.filter_false_of_mem]
      · simp
      · intro O hO
        rcases Finset.mem_insert.1 hO with rfl | hO
        · rw [p1]; norm_num
        · rw [Finset.mem_singleton.1 hO, p2]; norm_num
    have h1 : fixN Q w = 1 := by
      rw [hP.2.2.2, cyc5, Finset.filter_false_of_mem, Finset.filter_insert, Finset.filter_singleton, ite_eq_right (fun h => absurd h.2 (by decide)), ite_eq_left ⟨p2, by decide⟩]
      · simp
      · intro O hO
        rcases Finset.mem_insert.1 hO with rfl | hO
        · rw [p1]; norm_num
        · rw [Finset.mem_singleton.1 hO, p2]; norm_num
    have hc : corrJ Q F w = 0 := by
      by_contra h
      have := (hP.1.1 h).1
      rw [hq] at this; exact absurd this (by decide)
    obtain ⟨-, h2, -, h3⟩ := unitProof_DNCOL Q.B Q.G Q.M Q.cs ⟨Q.chi.colour, Q.chi.comm⟩ 5 (by norm_num) e hD
    have h2' : Q.chi.colour (e.symm 2) = Q.chi.colour (e.symm 0) := h2.2 (by decide)
    obtain ⟨h4, h5⟩ := h3 (by decide)
    have s1 := sizes Q F (e.symm 0)
    have hJ : InJ Q F (e.symm 0) ↔ InJ Q F (e.symm 2) := by unfold InJ; rw [h2']
    have h4' : (Finset.univ.filter fun i => Q.chi.colour i = Q.chi.colour (e.symm 0)).card = 2 := h4
    have h5' : (Finset.univ.filter fun i => Q.chi.colour i ≠ Q.chi.colour (e.symm 0)).card = 3 := h5
    rw [h4', h5'] at s1
    have hr := two_rJ Q F w
    have hd := (unitProof_CORR Q F w).2.2.2.2.1
    unfold twoR at hr
    refine ⟨hInD, h0, h1, hc, fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, b⟩ := s1.1 (hJ.2 h)
      push_cast at a b
      have hr0 : SG2.rJ Q F w = 0 := by omega
      exact ⟨a, b, hr0, kfw_triv Q F w (by rw [hd, hr0]; rfl), by omega⟩
    · obtain ⟨b, a⟩ := s1.2 (fun h' => h (hJ.1 h'))
      push_cast at a b
      have hr0 : SG2.rJ Q F w = 1 := by omega
      exact ⟨a, b, hr0, by rw [hd, hr0]; rfl, by omega⟩

end REM3

namespace REM3

open F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder

/-- If `-1` is no eigenvalue of `w`, then the faces kept by `F ∘ w` are the `[S, g]` with labels `-α_j`, `j ∈ J`, and `g ω_j ∈ Fix(w)`; `F ∘ w` fixes each vertex. -/
def UNIT_NEGFIX : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (w : W),
    (∀ x, CoxeterSystem.geometricRepresentation cs w x = -x → x = 0) → ∀ S ∈ gammaC χ, ∀ g : W,
      (Kept χ e w (PFace χ e S g) ↔ (∀ b ∈ S, ∃ j, χ.colour j = e ∧ b = -simpleRoot j) ∧
        ∀ j, -simpleRoot j ∈ S → CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)) =
          CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)) ∧
      (Kept χ e w (PFace χ e S g) → ∀ z ∈ PFace χ e S g, PFw χ e w z = z)

theorem unitProof_NEGFIX : UNIT_NEGFIX := by
  intro B W _ M _ _ cs χ e w hw S hS g
  have hJ : ∀ j, χ.colour j = e → E1.lamP χ e (-simpleRoot j) = -TWM.fundW M j := fun j hj => HXW3Aux.lam_negJ (cs := cs) (χ := χ) e j hj
  obtain ⟨hs, hc⟩ := gam χ hS
  have part1 : Kept χ e w (PFace χ e S g) ↔ (∀ b ∈ S, ∃ j, χ.colour j = e ∧ b = -simpleRoot j) ∧
        ∀ j, -simpleRoot j ∈ S → CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j)) =
          CoxeterSystem.geometricRepresentation cs g (TWM.fundW M j) := by
    rw [(unitProof_KEEP B W M cs χ e S hS g w).1]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hA : ∀ b ∈ S, ∃ j, χ.colour j = e ∧ b = -simpleRoot j := by
        intro b hb
        by_contra hn
        have hFb : E3A.Flab χ e b ∈ S := h1 ▸ Finset.mem_image_of_mem _ hb
        have h4 := h2 b hb fun j hj h => hn ⟨j, hj, h⟩
        have hn' : ¬ ∃ j, χ.colour j = e ∧ E3A.Flab χ e b = -simpleRoot j := fun h => hn (by
          have h5 := flab_J χ e h
          rw [flab_inv χ e (hs hb)] at h5
          rwa [← h5] at h)
        have h5 := h2 _ hFb fun j hj h => hn' ⟨j, hj, h⟩
        rw [flab_inv χ e (hs hb)] at h5
        rw [mulA] at h4 h5
        have h6 := hw (CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b) + CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e (E3A.Flab χ e b)))
          (by rw [map_add, h4, h5]; abel)
        have h7 : CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e b) = CoxeterSystem.geometricRepresentation cs g (E1.lamP χ e (-E3A.Flab χ e b)) := by
          rw [lam_neg, map_neg]; exact eq_neg_of_add_eq_zero_left h6
        have h5 : b = -E3A.Flab χ e b := lam_inj χ e (gr_inj1 g h7)
        have h6 : -b ∈ S := by rw [h5, neg_neg]; exact hFb
        rcases (mem_aPos cs b).1 (hs hb) with hp | ⟨i, rfl⟩
        · rcases (mem_aPos cs (-b)).1 (hs h6) with hp' | ⟨i, hi⟩
          · exact root_ne_zero_of hp hp'
          · have : b = simpleRoot i := neg_injective hi
            exact not_both χ hS i (this ▸ h6) (this ▸ hb)
        · exact not_both χ hS i hb (by rwa [neg_neg] at h6)
      refine ⟨hA, fun j hj => ?_⟩
      obtain ⟨k, hk, hkj⟩ := hA _ hj
      have : j = k := HXW4DAux.sr_inj (neg_injective hkj)
      subst this
      rw [← mulA]; exact h3 j hk hj
    · rintro ⟨h, h3⟩
      refine ⟨?_, fun b hb hn => ?_, fun j _ hj => by rw [mulA]; exact h3 j hj⟩
      · exact (Finset.image_congr (g := id) fun b hb => flab_J χ e (h b hb)).trans Finset.image_id
      · obtain ⟨j, hj, h1⟩ := h b hb; exact absurd h1 (hn j hj)
  refine ⟨part1, fun hk z hz => ?_⟩
  have hz' := (mem_pface χ e).1 hz
  obtain ⟨h, h3⟩ := part1.1 hk
  obtain ⟨j, hj, hzj⟩ := h _ hz'.1
  rw [pt_fix χ e z ⟨j, hj, hzj⟩]
  refine vtx_ext rfl ?_
  change CoxeterSystem.geometricRepresentation cs w z.pt = z.pt
  rw [hz'.2, hzj, hJ j hj, map_neg, map_neg, h3 j (hzj ▸ hz'.1)]

end REM3

namespace REM3

open F1 F16 F18 HXRF RHOP
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The edges of `E₆` with the numbers of Bourbaki: `1 - 3 - 4 - 5 - 6` and `2 - 4`. -/
def E6Adj (i j : ℕ) : Prop := (i, j) ∈ [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4), (3, 1), (4, 3), (5, 4), (6, 5), (4, 2)]

instance (i j : ℕ) : Decidable (E6Adj i j) := by unfold E6Adj; infer_instance

/-- `ν` numbers the nodes of `M` as in type `E₆`; the node with the number `i` is `ν.symm (i - 1)`. -/
def IsE6 {B : Type} (M : CoxeterMatrix B) (ν : B ≃ Fin 6) : Prop :=
  ∀ k l : B, M k l = if k = l then 1 else if E6Adj (ν k + 1) (ν l + 1) then 3 else 2

/-- The colour of the class `J` for the map `F`. -/
def JB : F16.Refl → Bool
  | F16.Refl.S => false
  | F16.Refl.SR => true

/-- The six atoms `A₁, A₅, A₃, A₆, A₂, A₄` of the hexagon, in this order. -/
noncomputable def HexA {B : Type} [Fintype B] (M : CoxeterMatrix B) (ν : B ≃ Fin 6) : Fin 6 → CPFVtx B :=
  let a := fun k : Fin 6 => (simpleRoot (ν.symm k) : B →₀ ℝ)
  let ω := fun k : Fin 6 => TWM.fundW M (ν.symm k)
  ![⟨-a 0, -ω 0⟩, ⟨-a 5, -ω 5⟩, ⟨-a 0, ω 0 - ω 5⟩, ⟨-a 5, ω 0⟩, ⟨-a 0, ω 5⟩, ⟨-a 5, ω 5 - ω 0⟩]

/-- The example in type `E₆` (the node with the number `i` has the index `i - 1`). -/
def UNIT_E6 : Prop :=
  ∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 6), IsE6 Q.M ν →
    let a := fun k : Fin 6 => (simpleRoot (ν.symm k) : Q.B →₀ ℝ)
    let s := fun k : Fin 6 => Q.cs.simple (ν.symm k)
    let ω := fun k : Fin 6 => TWM.fundW Q.M (ν.symm k)
    let ρ := CoxeterSystem.geometricRepresentation Q.cs
    let V' := Submodule.span ℝ ({a 1, a 2, a 3, a 4} : Set (Q.B →₀ ℝ))
    let w := s 1 * s 3 * s 4 * s 1 * s 3 * s 2
    -- the values of `w`, and `w² = -1` on `V'`
    (ρ w (a 0) = a 0 + a 1 + a 2 + (2 : ℝ) • a 3 + a 4 ∧ ρ w (a 1) = a 4 ∧ ρ w (a 2) = -(a 1 + a 2 + (2 : ℝ) • a 3 + a 4) ∧
      ρ w (a 3) = a 1 + a 2 + a 3 ∧ ρ w (a 4) = -a 1 ∧ ρ w (a 5) = a 1 + a 3 + a 4 + a 5 ∧ ∀ x ∈ V', ρ (w * w) x = -x) ∧
    -- `Fix(w)`, `Fix(-w)`, the orthogonal sum, `Z(w)`, the odd branch component
    ((∀ x, ρ w x = x ↔ ∃ t u : ℝ, x = t • ω 0 + u • ω 5) ∧ (∀ x, ρ w x = -x → x = 0) ∧ fixP Q w = 2 ∧ fixN Q w = 0 ∧ nonreal Q w = 2 * 2 ∧
      (∀ x ∈ V', E1.formP Q.M x (ω 0) = 0 ∧ E1.formP Q.M x (ω 5) = 0) ∧ (∀ x, ∃ y ∈ V', ∃ t u : ℝ, x = y + t • ω 0 + u • ω 5) ∧
      (∀ γ ∈ roots Q.cs, (∀ x, ρ w x = x ∨ ρ w x = -x → E1.formP Q.M γ x = 0) ↔ γ ∈ V') ∧
      w ∈ parabolic Q.cs {i | ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4} ∧ bw Q w = 1) ∧
    -- the table
    (∀ F : F16.Refl, sizeJ Q F = 3 ∧ sizeJ' Q F = 3 ∧
      (InJ Q F (ν.symm 3) → (∀ k, InJ Q F (ν.symm k) ↔ k = 0 ∨ k = 3 ∨ k = 5) ∧ corrJ Q F w = -2 ∧ SG2.rJ Q F w = 2 ∧
        dim (Kfw Q.cs Q.chi F w) = 1 ∧ fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F = 2 * 1) ∧
      (¬ InJ Q F (ν.symm 3) → (∀ k, InJ Q F (ν.symm k) ↔ k = 1 ∨ k = 2 ∨ k = 4) ∧ corrJ Q F w = 2 ∧ SG2.rJ Q F w = 0 ∧
        Kfw Q.cs Q.chi F w = {∅} ∧ fixP Q w + fixN Q w + sizeJ Q F - sizeJ' Q F = 2 * 1 ∧
        ∀ S ∈ gammaC Q.chi, ∀ g : Q.G, Kept Q.chi (JB F) w (PFace Q.chi (JB F) S g) → S = ∅)) ∧
    -- the hexagon
    ∀ F : F16.Refl, InJ Q F (ν.symm 3) →
      let A := HexA Q.M ν
      Function.Injective A ∧ (∀ t, PFw Q.chi (JB F) w (A t) = A t) ∧
      (∀ X : Finset (CPFVtx Q.B), (∃ S ∈ gammaC Q.chi, ∃ g : Q.G, X = PFace Q.chi (JB F) S g ∧ Kept Q.chi (JB F) w X) ↔
        X = ∅ ∨ (∃ t, X = {A t}) ∨ ∃ t, X = {A t, A (t + 1)}) ∧
      (E1.formP Q.M (ω 0) (ω 0) = 4 / 3 ∧ E1.formP Q.M (ω 5) (ω 5) = 4 / 3 ∧ E1.formP Q.M (ω 0) (ω 5) = 2 / 3) ∧
      ∀ t, ρ w (A t).pt = (A t).pt ∧ E1.formP Q.M (A t).pt (A t).pt = 4 / 3 ∧ E1.formP Q.M (A t).pt (A (t + 1)).pt = 2 / 3

/-- The Cartan matrix of `E₆`. -/
def E6C : Fin 6 → Fin 6 → ℝ :=
  ![![2, 0, -1, 0, 0, 0], ![0, 2, 0, -1, 0, 0], ![-1, 0, 2, -1, 0, 0], ![0, -1, -1, 2, -1, 0], ![0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, -1, 2]]

section Six
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ν : B ≃ Fin 6)

local notation "a" => fun k : Fin 6 => (simpleRoot (ν.symm k) : B →₀ ℝ)
local notation "ω" => fun k : Fin 6 => TWM.fundW M (ν.symm k)
local notation "ρ" => CoxeterSystem.geometricRepresentation cs

set_option linter.unusedSectionVars false

theorem gaddl (x y z : B →₀ ℝ) : E1.formP M (x + y) z = E1.formP M x z + E1.formP M y z := by unfold E1.formP; rw [map_add, LinearMap.add_apply]; ring
theorem gsmull (t : ℝ) (y z : B →₀ ℝ) : E1.formP M (t • y) z = t * E1.formP M y z := by unfold E1.formP; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
theorem gaddr (x y z : B →₀ ℝ) : E1.formP M z (x + y) = E1.formP M z x + E1.formP M z y := by unfold E1.formP; rw [map_add]; ring
theorem gsmulr (t : ℝ) (y z : B →₀ ℝ) : E1.formP M z (t • y) = t * E1.formP M z y := by unfold E1.formP; rw [map_smul, smul_eq_mul]; ring
theorem gnegr (y z : B →₀ ℝ) : E1.formP M z (-y) = -E1.formP M z y := by unfold E1.formP; rw [map_neg]; ring
theorem gsubr (x y z : B →₀ ℝ) : E1.formP M z (x - y) = E1.formP M z x - E1.formP M z y := by unfold E1.formP; rw [map_sub]; ring
theorem gcomm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  unfold E1.formP; rw [F16.Glue.geometricForm_comm]

theorem cart (h : IsE6 M ν) (k l : Fin 6) : E1.formP M (a k) (a l) = E6C k l := by
  change (2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm l)) = _
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h]
  simp only [ν.symm.injective.eq_iff, ν.apply_symm_apply]
  have h2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have h3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have key : ∀ k l : Fin 6, ((if k = l then 1 else if E6Adj (k + 1) (l + 1) then 3 else 2 : ℕ) = 1 ∧ k = l) ∨
      ((if k = l then 1 else if E6Adj (k + 1) (l + 1) then 3 else 2 : ℕ) = 3 ∧ k ≠ l ∧ E6Adj (k + 1) (l + 1)) ∨
      ((if k = l then 1 else if E6Adj (k + 1) (l + 1) then 3 else 2 : ℕ) = 2 ∧ k ≠ l ∧ ¬ E6Adj (k + 1) (l + 1)) := by decide
  rcases key k l with ⟨h1, h4⟩ | ⟨h1, h4, h5⟩ | ⟨h1, h4, h5⟩
  · rw [h1]; subst h4; push_cast; rw [div_one, Real.cos_pi]; fin_cases k <;> simp [E6C]
  · rw [h1]; push_cast; rw [h3]
    revert h4 h5; fin_cases k <;> fin_cases l <;> simp [E6C, E6Adj]
  · rw [h1]; push_cast; rw [h2]
    revert h4 h5; fin_cases k <;> fin_cases l <;> simp [E6C, E6Adj]

theorem ex6 (x : B →₀ ℝ) : x = x (ν.symm 0) • a 0 + x (ν.symm 1) • a 1 + x (ν.symm 2) • a 2 + x (ν.symm 3) • a 3 + x (ν.symm 4) • a 4 + x (ν.symm 5) • a 5 := by
  have h1 : x = ∑ i : B, x i • (simpleRoot i : B →₀ ℝ) := by
    ext k
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_lhs => rw [h1, ← ν.symm.sum_comp, Fin.sum_univ_six]

theorem crd (k l : Fin 6) : (a k) (ν.symm l) = if k = l then 1 else 0 := by
  change (simpleRoot (ν.symm k) : B →₀ ℝ) (ν.symm l) = _
  by_cases h : k = l
  · subst h; rw [ite_eq_left rfl]; exact Finsupp.single_eq_same
  · rw [ite_eq_right h]; exact Finsupp.single_eq_of_ne fun h' => h (ν.symm.injective h').symm

theorem ext6 {x y : B →₀ ℝ} (h : ∀ k : Fin 6, x (ν.symm k) = y (ν.symm k)) : x = y := by
  ext b; have := h (ν b); rwa [ν.symm_apply_apply] at this

theorem pr6 (h : IsE6 M ν) (x : B →₀ ℝ) :
    E1.formP M (a 0) x = 2 * x (ν.symm 0) - x (ν.symm 2) ∧ E1.formP M (a 1) x = 2 * x (ν.symm 1) - x (ν.symm 3) ∧
    E1.formP M (a 2) x = 2 * x (ν.symm 2) - x (ν.symm 0) - x (ν.symm 3) ∧ E1.formP M (a 3) x = 2 * x (ν.symm 3) - x (ν.symm 1) - x (ν.symm 2) - x (ν.symm 4) ∧
    E1.formP M (a 4) x = 2 * x (ν.symm 4) - x (ν.symm 3) - x (ν.symm 5) ∧ E1.formP M (a 5) x = 2 * x (ν.symm 5) - x (ν.symm 4) := by
  have key : ∀ k, E1.formP M (a k) x = x (ν.symm 0) * E6C k 0 + x (ν.symm 1) * E6C k 1 + x (ν.symm 2) * E6C k 2 + x (ν.symm 3) * E6C k 3 +
      x (ν.symm 4) * E6C k 4 + x (ν.symm 5) * E6C k 5 := fun k => by
    conv_lhs => rw [ex6 ν x]
    simp only [gaddr, gsmulr]
    rw [cart ν h, cart ν h, cart ν h, cart ν h, cart ν h, cart ν h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;> simp [E6C] <;> ring

theorem extP (h : IsE6 M ν) {x y : B →₀ ℝ} (h1 : ∀ k : Fin 6, E1.formP M (a k) x = E1.formP M (a k) y) : x = y := by
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pr6 ν h x
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := pr6 ν h y
  have h0 := h1 0; have h2 := h1 1; have h3 := h1 2; have h4 := h1 3; have h5 := h1 4; have h6 := h1 5
  rw [x0, y0] at h0; rw [x1, y1] at h2; rw [x2, y2] at h3; rw [x3, y3] at h4; rw [x4, y4] at h5; rw [x5, y5] at h6
  refine ext6 ν fun k => ?_
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

include cs in
theorem omP (k l : Fin 6) : E1.formP M (a k) (ω l) = if k = l then 1 else 0 := by
  rw [gcomm]
  refine (HXE1Aux.weight_pair cs (ν.symm l) _).trans ?_
  exact crd ν k l

include cs in
theorem omc (h : IsE6 M ν) :
    ((ω 0) (ν.symm 0) = 4 / 3 ∧ (ω 0) (ν.symm 1) = 1 ∧ (ω 0) (ν.symm 2) = 5 / 3 ∧ (ω 0) (ν.symm 3) = 2 ∧ (ω 0) (ν.symm 4) = 4 / 3 ∧ (ω 0) (ν.symm 5) = 2 / 3) ∧
    ((ω 5) (ν.symm 0) = 2 / 3 ∧ (ω 5) (ν.symm 1) = 1 ∧ (ω 5) (ν.symm 2) = 4 / 3 ∧ (ω 5) (ν.symm 3) = 2 ∧ (ω 5) (ν.symm 4) = 5 / 3 ∧ (ω 5) (ν.symm 5) = 4 / 3) ∧
    ((ω 3) (ν.symm 3) = 6 ∧ (ω 1) (ν.symm 1) = 2 ∧ (ω 2) (ν.symm 2) = 10 / 3 ∧ (ω 4) (ν.symm 4) = 10 / 3) := by
  have hp := fun l k => omP cs ν k l
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pr6 ν h (ω 0)
    rw [hp] at x0 x1 x2 x3 x4 x5
    simp at x0 x1 x2 x3 x4 x5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pr6 ν h (ω 5)
    rw [hp] at x0 x1 x2 x3 x4 x5
    simp at x0 x1 x2 x3 x4 x5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pr6 ν h (ω 3)
      rw [hp] at x0 x1 x2 x3 x4 x5
      simp at x0 x1 x2 x3 x4 x5
      linarith
    · obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pr6 ν h (ω 1)
      rw [hp] at x0 x1 x2 x3 x4 x5
      simp at x0 x1 x2 x3 x4 x5
      linarith
    · obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pr6 ν h (ω 2)
      rw [hp] at x0 x1 x2 x3 x4 x5
      simp at x0 x1 x2 x3 x4 x5
      linarith
    · obtain ⟨x0, x1, x2, x3, x4, x5⟩ := pr6 ν h (ω 4)
      rw [hp] at x0 x1 x2 x3 x4 x5
      simp at x0 x1 x2 x3 x4 x5
      linarith

theorem rs (k : Fin 6) (x : B →₀ ℝ) : ρ (cs.simple (ν.symm k)) x = x - E1.formP M (a k) x • a k := by
  rw [F16.Glue.geometricRepresentation_simple_apply]; rfl

theorem ra (h : IsE6 M ν) (k l : Fin 6) : ρ (cs.simple (ν.symm k)) (a l) = a l - E6C k l • a k := by
  rw [rs, cart ν h]

/-- One step in the pairings with the simple roots. -/
theorem stp (h : IsE6 M ν) (k : Fin 6) (x : B →₀ ℝ) (v u : Fin 6 → ℝ) (h1 : ∀ l, E1.formP M (a l) x = v l) (h2 : ∀ l, v l - v k * E6C l k = u l) :
    ∀ l, E1.formP M (a l) (ρ (cs.simple (ν.symm k)) x) = u l := fun l => by
  rw [rs, gsubr, gsmulr, h1, h1, cart ν h, h2]

theorem mulB (g g' : W) (x : B →₀ ℝ) : ρ (g * g') x = ρ g (ρ g' x) := by rw [map_mul]; rfl

/-- The element `w = s₂ s₄ s₅ s₂ s₄ s₃`. -/
noncomputable def w6 : W := cs.simple (ν.symm 1) * cs.simple (ν.symm 3) * cs.simple (ν.symm 4) * cs.simple (ν.symm 1) * cs.simple (ν.symm 3) * cs.simple (ν.symm 2)

theorem w6a (h : IsE6 M ν) : ρ (w6 cs ν) (a 0) = a 0 + a 1 + a 2 + (2 : ℝ) • a 3 + a 4 ∧ ρ (w6 cs ν) (a 1) = a 4 ∧
    ρ (w6 cs ν) (a 2) = -(a 1 + a 2 + (2 : ℝ) • a 3 + a 4) ∧ ρ (w6 cs ν) (a 3) = a 1 + a 2 + a 3 ∧ ρ (w6 cs ν) (a 4) = -a 1 ∧
    ρ (w6 cs ν) (a 5) = a 1 + a 3 + a 4 + a 5 := by
  have hr := ra cs ν h
  unfold w6
  simp only [mulB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hr, map_sub, map_smul] <;> simp [E6C] <;> module

theorem w6x (h : IsE6 M ν) (x : B →₀ ℝ) :
    (ρ (w6 cs ν) x) (ν.symm 0) = x (ν.symm 0) ∧
    (ρ (w6 cs ν) x) (ν.symm 1) = x (ν.symm 0) - x (ν.symm 2) + x (ν.symm 3) - x (ν.symm 4) + x (ν.symm 5) ∧
    (ρ (w6 cs ν) x) (ν.symm 2) = x (ν.symm 0) - x (ν.symm 2) + x (ν.symm 3) ∧
    (ρ (w6 cs ν) x) (ν.symm 3) = 2 * x (ν.symm 0) - 2 * x (ν.symm 2) + x (ν.symm 3) + x (ν.symm 5) ∧
    (ρ (w6 cs ν) x) (ν.symm 4) = x (ν.symm 0) + x (ν.symm 1) - x (ν.symm 2) + x (ν.symm 5) ∧
    (ρ (w6 cs ν) x) (ν.symm 5) = x (ν.symm 5) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6a cs ν h
  have key : ρ (w6 cs ν) x = x (ν.symm 0) • (a 0 + a 1 + a 2 + (2 : ℝ) • a 3 + a 4) + x (ν.symm 1) • a 4 + x (ν.symm 2) • -(a 1 + a 2 + (2 : ℝ) • a 3 + a 4) +
      x (ν.symm 3) • (a 1 + a 2 + a 3) + x (ν.symm 4) • -a 1 + x (ν.symm 5) • (a 1 + a 3 + a 4 + a 5) := by
    conv_lhs => rw [ex6 ν x]
    simp only [map_add, map_smul] at h0 h1 h2 h3 h4 h5 ⊢
    rw [h0, h1, h2, h3, h4, h5]
  have hc : ∀ k l : Fin 6, (simpleRoot (ν.symm k) : B →₀ ℝ) (ν.symm l) = if k = l then 1 else 0 := crd ν
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, hc, smul_eq_mul] <;> simp <;> ring

/-- `V'`, the span of `α₂, …, α₅`. -/
noncomputable def V6 : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ ({(simpleRoot (ν.symm 1) : B →₀ ℝ), simpleRoot (ν.symm 2), simpleRoot (ν.symm 3), simpleRoot (ν.symm 4)} : Set (B →₀ ℝ))

theorem mV (x : B →₀ ℝ) : x ∈ V6 ν ↔ x (ν.symm 0) = 0 ∧ x (ν.symm 5) = 0 := by
  have hc : ∀ k l : Fin 6, (simpleRoot (ν.symm k) : B →₀ ℝ) (ν.symm l) = if k = l then 1 else 0 := crd ν
  constructor
  · intro h
    refine Submodule.span_induction (p := fun x _ => x (ν.symm 0) = 0 ∧ x (ν.symm 5) = 0) ?_ ⟨rfl, rfl⟩ ?_ ?_ h
    · rintro y (rfl | rfl | rfl | rfl) <;> simp only [hc] <;> simp
    · rintro x y _ _ ⟨h1, h2⟩ ⟨h3, h4⟩; rw [Finsupp.add_apply, Finsupp.add_apply, h1, h2, h3, h4]; simp
    · rintro t x _ ⟨h1, h2⟩; rw [Finsupp.smul_apply, Finsupp.smul_apply, h1, h2]; simp
  · rintro ⟨h0, h5⟩
    rw [ex6 ν x, h0, h5, zero_smul, zero_smul, zero_add, add_zero]
    have hm : ∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 → (simpleRoot (ν.symm k) : B →₀ ℝ) ∈ V6 ν := fun k hk => Submodule.subset_span (by
      rcases hk with rfl | rfl | rfl | rfl <;> simp)
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 1 (by simp))) (Submodule.smul_mem _ _ (hm 2 (by simp))))
      (Submodule.smul_mem _ _ (hm 3 (by simp)))) (Submodule.smul_mem _ _ (hm 4 (by simp)))

theorem w6sq (h : IsE6 M ν) (x : B →₀ ℝ) (hx : x ∈ V6 ν) : ρ (w6 cs ν * w6 cs ν) x = -x := by
  obtain ⟨h0, h5⟩ := (mV ν x).1 hx
  rw [mulB]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := w6x cs ν h (ρ (w6 cs ν) x)
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := w6x cs ν h x
  refine ext6 ν fun k => ?_
  rw [Finsupp.neg_apply]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem w6neg (h : IsE6 M ν) (x : B →₀ ℝ) (hx : ρ (w6 cs ν) x = -x) : x = 0 := by
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := w6x cs ν h x
  rw [hx] at b0 b1 b2 b3 b4 b5
  simp only [Finsupp.neg_apply] at b0 b1 b2 b3 b4 b5
  refine ext6 ν fun k => ?_
  rw [Finsupp.zero_apply]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

include cs in
theorem omlin (h : IsE6 M ν) (t u : ℝ) (k : Fin 6) : (t • (ω 0) + u • (ω 5) : B →₀ ℝ) (ν.symm k) =
    t * ![4 / 3, 1, 5 / 3, 2, 4 / 3, 2 / 3] k + u * ![2 / 3, 1, 4 / 3, 2, 5 / 3, 4 / 3] k := by
  obtain ⟨⟨a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := omc cs ν h
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  fin_cases k
  · exact congrArg₂ (fun p q => t * p + u * q) a0 b0
  · exact congrArg₂ (fun p q => t * p + u * q) a1 b1
  · exact congrArg₂ (fun p q => t * p + u * q) a2 b2
  · exact congrArg₂ (fun p q => t * p + u * q) a3 b3
  · exact congrArg₂ (fun p q => t * p + u * q) a4 b4
  · exact congrArg₂ (fun p q => t * p + u * q) a5 b5

theorem w6fix (h : IsE6 M ν) (x : B →₀ ℝ) : ρ (w6 cs ν) x = x ↔ x = E1.formP M (a 0) x • (ω 0) + E1.formP M (a 5) x • (ω 5) := by
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := w6x cs ν h x
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pr6 ν h x
  constructor
  · intro hx
    rw [hx] at b0 b1 b2 b3 b4 b5
    refine ext6 ν fun k => ?_
    rw [omlin cs ν h, p0, p5]
    fin_cases k <;> simp <;> linarith
  · intro hx
    have hk := fun k => (congrArg (fun y : B →₀ ℝ => y (ν.symm k)) hx).trans (omlin cs ν h _ _ k)
    have c0 := hk 0; have c1 := hk 1; have c2 := hk 2; have c3 := hk 3; have c4 := hk 4; have c5 := hk 5
    simp only [p0, p5] at c0 c1 c2 c3 c4 c5
    simp at c0 c1 c2 c3 c4 c5
    refine ext6 ν fun k => ?_
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem w6fix' (h : IsE6 M ν) (x : B →₀ ℝ) : ρ (w6 cs ν) x = x ↔ ∃ t u : ℝ, x = t • (ω 0) + u • (ω 5) := by
  refine ⟨fun hx => ⟨_, _, (w6fix cs ν h x).1 hx⟩, ?_⟩
  rintro ⟨t, u, hx⟩
  refine (w6fix cs ν h x).2 ?_
  have hp := fun k l => omP cs ν k l
  have e0 : E1.formP M (a 0) x = t := by rw [hx, gaddr, gsmulr, gsmulr, hp, hp]; simp
  have e5 : E1.formP M (a 5) x = u := by rw [hx, gaddr, gsmulr, gsmulr, hp, hp]; simp
  rw [e0, e5]; exact hx

/-- Two elements that act on the plane of `ω₁` and `ω₆` as reflections of the hexagon. -/
theorem hexg (h : IsE6 M ν) : (∃ g : W, ρ g (ω 0) = ω 0 ∧ ρ g (ω 5) = ω 0 - ω 5) ∧ ∃ g : W, ρ g (ω 0) = ω 5 - ω 0 ∧ ρ g (ω 5) = ω 5 := by
  have hp := fun k l => omP cs ν k l
  have b0 : ∀ l, E1.formP M (a l) (ω 0) = (![1, 0, 0, 0, 0, 0] : Fin 6 → ℝ) l := fun l => by rw [hp]; fin_cases l <;> simp
  have b5 : ∀ l, E1.formP M (a l) (ω 5) = (![0, 0, 0, 0, 0, 1] : Fin 6 → ℝ) l := fun l => by rw [hp]; fin_cases l <;> simp
  constructor
  · refine ⟨cs.simple (ν.symm 5) * (cs.simple (ν.symm 4) * (cs.simple (ν.symm 3) * (cs.simple (ν.symm 2) * (cs.simple (ν.symm 1) * (cs.simple (ν.symm 3) *
      (cs.simple (ν.symm 4) * cs.simple (ν.symm 5))))))), ?_, ?_⟩ <;> simp only [mulB]
    · have hf : ∀ k : Fin 6, k ≠ 0 → ρ (cs.simple (ν.symm k)) (ω 0) = ω 0 := fun k hk => by rw [rs, hp, ite_eq_right hk, zero_smul, sub_zero]
      simp only at hf ⊢
      rw [hf 5 (by decide), hf 4 (by decide), hf 3 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide), hf 5 (by decide)]
    · have h1 := stp cs ν h 5 _ _ ![0, 0, 0, 0, 1, -1] b5 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h2 := stp cs ν h 4 _ _ ![0, 0, 0, 1, -1, 0] h1 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h3 := stp cs ν h 3 _ _ ![0, 1, 1, -1, 0, 0] h2 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h4 := stp cs ν h 1 _ _ ![0, -1, 1, 0, 0, 0] h3 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h5 := stp cs ν h 2 _ _ ![1, -1, -1, 1, 0, 0] h4 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h6 := stp cs ν h 3 _ _ ![1, 0, 0, -1, 1, 0] h5 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h7 := stp cs ν h 4 _ _ ![1, 0, 0, 0, -1, 1] h6 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h8 := stp cs ν h 5 _ _ ![1, 0, 0, 0, 0, -1] h7 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      refine extP ν h fun k => ?_
      rw [gsubr, b0, b5]
      refine (h8 k).trans ?_
      fin_cases k <;> simp
  · refine ⟨cs.simple (ν.symm 0) * (cs.simple (ν.symm 2) * (cs.simple (ν.symm 3) * (cs.simple (ν.symm 4) * (cs.simple (ν.symm 1) * (cs.simple (ν.symm 3) *
      (cs.simple (ν.symm 2) * cs.simple (ν.symm 0))))))), ?_, ?_⟩ <;> simp only [mulB]
    · have h1 := stp cs ν h 0 _ _ ![-1, 0, 1, 0, 0, 0] b0 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h2 := stp cs ν h 2 _ _ ![0, 0, -1, 1, 0, 0] h1 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h3 := stp cs ν h 3 _ _ ![0, 1, 0, -1, 1, 0] h2 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h4 := stp cs ν h 1 _ _ ![0, -1, 0, 0, 1, 0] h3 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h5 := stp cs ν h 4 _ _ ![0, -1, 0, 1, -1, 1] h4 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h6 := stp cs ν h 3 _ _ ![0, 0, 1, -1, 0, 1] h5 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h7 := stp cs ν h 2 _ _ ![1, 0, -1, 0, 0, 1] h6 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      have h8 := stp cs ν h 0 _ _ ![-1, 0, 0, 0, 0, 1] h7 (by intro l; fin_cases l <;> simp [E6C] <;> norm_num)
      refine extP ν h fun k => ?_
      rw [gsubr, b0, b5]
      refine (h8 k).trans ?_
      fin_cases k <;> simp
    · have hf : ∀ k : Fin 6, k ≠ 5 → ρ (cs.simple (ν.symm k)) (ω 5) = ω 5 := fun k hk => by rw [rs, hp, ite_eq_right hk, zero_smul, sub_zero]
      simp only at hf ⊢
      rw [hf 0 (by decide), hf 2 (by decide), hf 3 (by decide), hf 1 (by decide), hf 4 (by decide), hf 3 (by decide), hf 2 (by decide), hf 0 (by decide)]

/-- The points `g ω_j`: whole pairings with the simple roots, and whole coordinates of `g ω_j - ω_j`. -/
theorem lat (h : IsE6 M ν) (j : Fin 6) (g : W) : (∀ k, ∃ m : ℤ, E1.formP M (a k) (ρ g (ω j)) = m) ∧ ∀ k, ∃ m : ℤ, (ρ g (ω j) - ω j) (ν.symm k) = m := by
  induction g using cs.simple_induction_left with
  | one =>
    have h1 : ρ 1 (ω j) = ω j := by rw [map_one]; rfl
    rw [h1]
    refine ⟨fun k => ⟨if k = j then 1 else 0, ?_⟩, fun k => ⟨0, by rw [sub_self]; simp⟩⟩
    rw [omP cs ν]; push_cast; rfl
  | mul_simple_left g i ih =>
    obtain ⟨i, rfl⟩ := ν.symm.surjective i
    obtain ⟨h1, h2⟩ := ih
    have hC : ∀ k l, ∃ m : ℤ, E6C k l = m := fun k l => by
      fin_cases k <;> fin_cases l <;> first | (refine ⟨0, ?_⟩; norm_num [E6C]; done) | (refine ⟨2, ?_⟩; norm_num [E6C]; done) | (refine ⟨-1, ?_⟩; norm_num [E6C]; done)
    rw [mulB, rs]
    obtain ⟨p, hp⟩ := h1 i
    constructor
    · intro k
      obtain ⟨m, hm⟩ := h1 k; obtain ⟨c, hc⟩ := hC k i
      exact ⟨m - p * c, by rw [gsubr, gsmulr, cart ν h, hm, hp, hc]; push_cast; ring⟩
    · intro k
      obtain ⟨m, hm⟩ := h2 k
      refine ⟨m - p * if i = k then 1 else 0, ?_⟩
      rw [sub_right_comm, Finsupp.sub_apply, hm, Finsupp.smul_apply, hp, smul_eq_mul]
      rw [show (simpleRoot (ν.symm i) : B →₀ ℝ) (ν.symm k) = if i = k then 1 else 0 from crd ν i k]
      push_cast; rfl

theorem finv (g : W) (x y : B →₀ ℝ) : E1.formP M (ρ g x) (ρ g y) = E1.formP M x y := by
  unfold E1.formP; rw [F16.Glue.geometricForm_geometricRepresentation]

include cs in
theorem omw (j : Fin 6) (y : B →₀ ℝ) : E1.formP M (ω j) y = y (ν.symm j) := HXE1Aux.weight_pair cs (ν.symm j) y

/-- A point of the orbit of `ω_j` in the plane of `ω₁` and `ω₆`, with its whole coordinates. -/
theorem plane (h : IsE6 M ν) (j : Fin 6) (g : W) (hx : ρ (w6 cs ν) (ρ g (ω j)) = ρ g (ω j)) :
    ∃ s t : ℤ, ρ g (ω j) = (s : ℝ) • (ω 0) + (t : ℝ) • (ω 5) ∧ 4 * ((s : ℝ) * s + s * t + t * t) = 3 * (ω j) (ν.symm j) := by
  have h1 := (w6fix cs ν h _).1 hx
  obtain ⟨s, hs⟩ := (lat cs ν h j g).1 0
  obtain ⟨t, ht⟩ := (lat cs ν h j g).1 5
  rw [hs, ht] at h1
  refine ⟨s, t, h1, ?_⟩
  have h2 : E1.formP M (ρ g (ω j)) (ρ g (ω j)) = (ω j) (ν.symm j) := by rw [finv]; exact omw cs ν j _
  obtain ⟨⟨a0, -, -, -, -, a5⟩, ⟨b0, -, -, -, -, b5⟩, -⟩ := omc cs ν h
  rw [h1] at h2
  simp only [gaddl, gaddr, gsmull, gsmulr] at h2
  have e := fun j y => omw (M := M) cs ν j y
  simp only at e a0 a5 b0 b5 h2 ⊢
  rw [e, e, e, e, a0, a5, b0, b5] at h2
  linarith

theorem par (s t N : ℤ) (h : 4 * (s * s + s * t + t * t) = N) : 4 ∣ N := ⟨_, h.symm⟩

theorem plane_j (h : IsE6 M ν) (j : Fin 6) (g : W) (hx : ρ (w6 cs ν) (ρ g (ω j)) = ρ g (ω j)) : j = 0 ∨ j = 5 := by
  obtain ⟨s, t, -, h2⟩ := plane cs ν h j g hx
  obtain ⟨-, -, c3, c1, c2, c4⟩ := omc cs ν h
  have key : ∀ N : ℤ, 3 * (ω j) (ν.symm j) = N → ¬ 4 ∣ N → False := fun N h3 h4 => h4 (par s t N (by rw [h3] at h2; exact_mod_cast h2))
  fin_cases j
  · exact Or.inl rfl
  · exact (key 6 (by have : (TWM.fundW M (ν.symm 1)) (ν.symm 1) = 2 := c1
                     simp only [Fin.mk_one]; rw [this]; norm_num) (by decide)).elim
  · exact (key 10 (by have : (TWM.fundW M (ν.symm 2)) (ν.symm 2) = 10 / 3 := c2
                      simp only [Fin.reduceFinMk]; rw [this]; norm_num) (by decide)).elim
  · exact (key 18 (by have : (TWM.fundW M (ν.symm 3)) (ν.symm 3) = 6 := c3
                      simp only [Fin.reduceFinMk]; rw [this]; norm_num) (by decide)).elim
  · exact (key 10 (by have : (TWM.fundW M (ν.symm 4)) (ν.symm 4) = 10 / 3 := c4
                      simp only [Fin.reduceFinMk]; rw [this]; norm_num) (by decide)).elim
  · exact Or.inr rfl

theorem six_sol (s t : ℤ) (h : s * s + s * t + t * t = 1) : (s = 1 ∧ t = 0) ∨ (s = -1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 0 ∧ t = -1) ∨ (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1) := by
  have h1 : s ≤ 1 := by nlinarith [sq_nonneg (s + 2 * t), sq_nonneg s]
  have h2 : -1 ≤ s := by nlinarith [sq_nonneg (s + 2 * t), sq_nonneg s]
  have h3 : t ≤ 1 := by nlinarith [sq_nonneg (2 * s + t), sq_nonneg t]
  have h4 : -1 ≤ t := by nlinarith [sq_nonneg (2 * s + t), sq_nonneg t]
  interval_cases s <;> interval_cases t <;> simp_all

theorem plane0 (h : IsE6 M ν) (g : W) (hx : ρ (w6 cs ν) (ρ g (ω 0)) = ρ g (ω 0)) : ρ g (ω 0) = ω 0 ∨ ρ g (ω 0) = -ω 5 ∨ ρ g (ω 0) = ω 5 - ω 0 := by
  obtain ⟨s, t, h1, h2⟩ := plane cs ν h 0 g hx
  obtain ⟨⟨a0, -, -, -, -, a5⟩, ⟨b0, -, -, -, -, b5⟩, -⟩ := omc cs ν h
  obtain ⟨m, hm⟩ := (lat cs ν h 0 g).2 0
  rw [h1, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply] at hm
  simp only [smul_eq_mul] at a0 b0 hm h2
  rw [a0, b0] at hm; rw [a0] at h2
  have hm' : 4 * s + 2 * t - 4 = 3 * m := by have : (4 * s + 2 * t - 4 : ℝ) = 3 * m := by linarith
                                             exact_mod_cast this
  have h3 : s * s + s * t + t * t = 1 := by have : (s * s + s * t + t * t : ℝ) = 1 := by linarith
                                            exact_mod_cast this
  rcases six_sol s t h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; rw [h1]; push_cast; module
  · omega
  · omega
  · right; left; rw [h1]; push_cast; module
  · omega
  · right; right; rw [h1]; push_cast; module

theorem plane5 (h : IsE6 M ν) (g : W) (hx : ρ (w6 cs ν) (ρ g (ω 5)) = ρ g (ω 5)) : ρ g (ω 5) = ω 5 ∨ ρ g (ω 5) = -ω 0 ∨ ρ g (ω 5) = ω 0 - ω 5 := by
  obtain ⟨s, t, h1, h2⟩ := plane cs ν h 5 g hx
  obtain ⟨⟨a0, -, -, -, -, a5⟩, ⟨b0, -, -, -, -, b5⟩, -⟩ := omc cs ν h
  obtain ⟨m, hm⟩ := (lat cs ν h 5 g).2 0
  rw [h1, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply] at hm
  simp only [smul_eq_mul] at a0 b0 b5 hm h2
  rw [a0, b0] at hm; rw [b5] at h2
  have hm' : 4 * s + 2 * t - 2 = 3 * m := by have : (4 * s + 2 * t - 2 : ℝ) = 3 * m := by linarith
                                             exact_mod_cast this
  have h3 : s * s + s * t + t * t = 1 := by have : (s * s + s * t + t * t : ℝ) = 1 := by linarith
                                            exact_mod_cast this
  rcases six_sol s t h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · right; left; rw [h1]; push_cast; module
  · left; rw [h1]; push_cast; module
  · omega
  · right; right; rw [h1]; push_cast; module
  · omega

include cs in
theorem inn (h : IsE6 M ν) : E1.formP M (ω 0) (ω 0) = 4 / 3 ∧ E1.formP M (ω 5) (ω 5) = 4 / 3 ∧ E1.formP M (ω 0) (ω 5) = 2 / 3 ∧ E1.formP M (ω 5) (ω 0) = 2 / 3 := by
  obtain ⟨⟨a0, -, -, -, -, a5⟩, ⟨b0, -, -, -, -, b5⟩, -⟩ := omc cs ν h
  exact ⟨(omw cs ν 0 _).trans a0, (omw cs ν 5 _).trans b5, (omw cs ν 0 _).trans b0, (omw cs ν 5 _).trans a5⟩

/-- The six pairs of neighbours. -/
theorem prs (h : IsE6 M ν) : (∃ g : W, ρ g (ω 0) = ω 0 ∧ ρ g (ω 5) = ω 5) ∧ (∃ g : W, ρ g (ω 0) = ω 0 ∧ ρ g (ω 5) = ω 0 - ω 5) ∧
    (∃ g : W, ρ g (ω 0) = ω 5 - ω 0 ∧ ρ g (ω 5) = ω 5) ∧ (∃ g : W, ρ g (ω 0) = -ω 5 ∧ ρ g (ω 5) = ω 0 - ω 5) ∧
    (∃ g : W, ρ g (ω 0) = ω 5 - ω 0 ∧ ρ g (ω 5) = -ω 0) ∧ (∃ g : W, ρ g (ω 0) = -ω 5 ∧ ρ g (ω 5) = -ω 0) := by
  obtain ⟨⟨g, g0, g5⟩, ⟨k, k0, k5⟩⟩ := hexg cs ν h
  simp only at g0 g5 k0 k5 ⊢
  refine ⟨⟨1, ?_, ?_⟩, ⟨g, g0, g5⟩, ⟨k, k0, k5⟩, ⟨g * k, ?_, ?_⟩, ⟨k * g, ?_, ?_⟩, ⟨g * k * g, ?_, ?_⟩⟩
  · rw [map_one]; rfl
  · rw [map_one]; rfl
  · rw [mulB, k0, map_sub, g0, g5]; abel
  · rw [mulB, k5, g5]
  · rw [mulB, g0, k0]
  · rw [mulB, g5, map_sub, k0, k5]; abel
  · rw [mulB, mulB, g0, k0, map_sub, g0, g5]; abel
  · rw [mulB, mulB, g5, map_sub, k0, k5, map_sub, map_sub, g0, g5]; abel

end Six

section Num
variable (Q : CoxFactor) (ν : Q.B ≃ Fin 6) (h : IsE6 Q.M ν)

theorem grp_eq (w : Q.G) (x : Q.B →₀ ℝ) : grp Q w x = CoxeterSystem.geometricRepresentation Q.cs w x := rfl

include h in
theorem e6fixP : fixP Q (w6 Q.cs ν) = 2 := by
  have hk : LinearMap.ker (grp Q (w6 Q.cs ν) - LinearMap.id) = Submodule.span ℝ (Set.range ![TWM.fundW Q.M (ν.symm 0), TWM.fundW Q.M (ν.symm 5)]) := by
    ext x
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, grp_eq, w6fix' Q.cs ν h]
    exact ⟨fun ⟨t, u, h⟩ => ⟨t, u, h.symm⟩, fun ⟨t, u, h⟩ => ⟨t, u, h.symm⟩⟩
  have hp := fun k l => omP Q.cs ν k l
  simp only at hp
  have hl : LinearIndependent ℝ ![TWM.fundW Q.M (ν.symm 0), TWM.fundW Q.M (ν.symm 5)] := by
    rw [LinearIndependent.pair_iff]
    intro t u h1
    have h2 := congrArg (E1.formP Q.M (simpleRoot (ν.symm 0))) h1
    have h3 := congrArg (E1.formP Q.M (simpleRoot (ν.symm 5))) h1
    have h0 : ∀ z : Q.B →₀ ℝ, E1.formP Q.M z 0 = 0 := fun z => by unfold E1.formP; rw [map_zero, mul_zero]
    rw [gaddr, gsmulr, gsmulr, hp, hp, h0] at h2 h3
    simp at h2 h3
    exact ⟨h2, h3⟩
  unfold fixP
  rw [hk, finrank_span_eq_card hl]; rfl

include h in
theorem e6fixN : fixN Q (w6 Q.cs ν) = 0 := by
  have hk : LinearMap.ker (grp Q (w6 Q.cs ν) + LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.add_apply, LinearMap.id_apply] at hx
    exact w6neg Q.cs ν h x (eq_neg_of_add_eq_zero_left hx)
  unfold fixN
  rw [hk, finrank_bot]; rfl

theorem w6mem : w6 Q.cs ν ∈ parabolic Q.cs {i | ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4} := by
  have hm : ∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 → Q.cs.simple (ν.symm k) ∈ parabolic Q.cs {i | ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4} :=
    fun k hk => Subgroup.subset_closure ⟨ν.symm k, by simpa using hk, rfl⟩
  unfold w6
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hm 1 (by simp)) (hm 3 (by simp))) (hm 4 (by simp))) (hm 1 (by simp))) (hm 3 (by simp))) (hm 2 (by simp))

include h in
theorem e6lab : ∀ i j, Q.M i j = P4EBIT.eLabel (ν i) (ν j) := by
  have key : ∀ k l : Fin 6, (if k = l then 1 else if E6Adj (k + 1) (l + 1) then 3 else 2) = P4EBIT.eLabel k l := by decide
  intro i j
  rw [h, ← key]
  simp only [ν.injective.eq_iff]
  split_ifs <;> rfl

include h in
theorem e6bw : bw Q (w6 Q.cs ν) = 1 := by
  rw [HXP4SHAPE.bridge]
  obtain ⟨-, -, -, -, u, -, -, -, -, h1⟩ := P4E6EX.unitProof_P4E6EX Q.B Q.G Q.cs ν (e6lab Q ν h)
  have h2 := h1 (w6 Q.cs ν) (w6mem Q ν)
  have h3 : Submodule.span ℝ (simpleRoot '' P4E6EX.nodes ν) ≤ V6 ν := Submodule.span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    refine Submodule.subset_span ?_
    have hi' : ν i = 1 ∨ ν i = 2 ∨ ν i = 3 ∨ ν i = 4 := hi
    rcases hi' with h | h | h | h <;> rw [← ν.symm_apply_apply i, h] <;> simp)
  have h4 := h2.2 (h2.1.2 fun y hy => by rw [pow_two]; exact w6sq Q.cs ν h y (h3 hy))
  exact h4.2.2.2.2.2.2.2.2.1

include h in
theorem e6col (k : Fin 6) : Q.chi.colour (ν.symm k) = Q.chi.colour (ν.symm 3) ↔ k = 0 ∨ k = 3 ∨ k = 5 := by
  have hd : ∀ k l : Fin 6, E6C k l = -1 → k ≠ l → Q.chi.colour (ν.symm k) ≠ Q.chi.colour (ν.symm l) := fun k l h1 h2 h3 => by
    have := cart ν h k l
    simp only at this
    rw [HXE1Aux.G_same (χ := Q.chi) (fun h => h2 (ν.symm.injective h)) h3, h1] at this
    norm_num at this
  have h1 := hd 0 2 (by simp [E6C]) (by decide)
  have h2 := hd 2 3 (by simp [E6C]) (by decide)
  have h3 := hd 3 4 (by simp [E6C]) (by decide)
  have h4 := hd 4 5 (by simp [E6C]) (by decide)
  have h5 := hd 1 3 (by simp [E6C]) (by decide)
  have hb : ∀ x0 x1 x2 x3 x4 x5 : Bool, x0 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x5 → x1 ≠ x3 → x0 = x3 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ x4 ≠ x3 ∧ x5 = x3 := by decide
  obtain ⟨c0, c1, c2, c4, c5⟩ := hb _ _ _ _ _ _ h1 h2 h3 h4 h5
  fin_cases k
  · exact iff_of_true c0 (by decide)
  · exact iff_of_false c1 (by decide)
  · exact iff_of_false c2 (by decide)
  · exact iff_of_true rfl (by decide)
  · exact iff_of_false c4 (by decide)
  · exact iff_of_true c5 (by decide)

theorem cardnu (P : Q.B → Prop) : (Finset.univ.filter P).card = (Finset.univ.filter fun k : Fin 6 => P (ν.symm k)).card :=
  Finset.card_equiv ν fun i => by simp

include h in
theorem e6J (F : F16.Refl) : sizeJ Q F = 3 ∧ sizeJ' Q F = 3 ∧ (InJ Q F (ν.symm 3) → ∀ k, InJ Q F (ν.symm k) ↔ k = 0 ∨ k = 3 ∨ k = 5) ∧
    (¬ InJ Q F (ν.symm 3) → ∀ k, InJ Q F (ν.symm k) ↔ k = 1 ∨ k = 2 ∨ k = 4) := by
  have hb : ∀ x y z : Bool, y = z → (x = z ↔ x = y) := by decide
  have hb' : ∀ x y z : Bool, y ≠ z → (x = z ↔ ¬ x = y) := by decide
  have A : InJ Q F (ν.symm 3) → ∀ k, InJ Q F (ν.symm k) ↔ k = 0 ∨ k = 3 ∨ k = 5 := fun h1 k => (hb _ _ _ h1).trans (e6col Q ν h k)
  have B : ¬ InJ Q F (ν.symm 3) → ∀ k, InJ Q F (ν.symm k) ↔ k = 1 ∨ k = 2 ∨ k = 4 := fun h1 k => by
    refine (hb' _ _ _ h1).trans ((not_congr (e6col Q ν h k)).trans ?_)
    revert k; decide
  have c1 : (Finset.univ.filter fun k : Fin 6 => k = 0 ∨ k = 3 ∨ k = 5).card = 3 := by decide
  have c2 : (Finset.univ.filter fun k : Fin 6 => k = 1 ∨ k = 2 ∨ k = 4).card = 3 := by decide
  have c3 : (Finset.univ.filter fun k : Fin 6 => ¬ (k = 0 ∨ k = 3 ∨ k = 5)).card = 3 := by decide
  have c4 : (Finset.univ.filter fun k : Fin 6 => ¬ (k = 1 ∨ k = 2 ∨ k = 4)).card = 3 := by decide
  refine ⟨?_, ?_, A, B⟩
  · unfold sizeJ; rw [cardnu Q ν]
    by_cases h1 : InJ Q F (ν.symm 3)
    · simp only [A h1]; rw [show (Finset.univ.filter fun k : Fin 6 => k = 0 ∨ k = 3 ∨ k = 5).card = 3 by convert c1]; rfl
    · simp only [B h1]; rw [show (Finset.univ.filter fun k : Fin 6 => k = 1 ∨ k = 2 ∨ k = 4).card = 3 by convert c2]; rfl
  · unfold sizeJ'
    refine (congrArg (Nat.cast (R := ℤ)) (?_ : _ = 3)).trans rfl
    trans (Finset.univ.filter fun k : Fin 6 => ¬ InJ Q F (ν.symm k)).card
    · convert cardnu Q ν (fun j => ¬ InJ Q F j)
    by_cases h1 : InJ Q F (ν.symm 3)
    · simp only [A h1]; rw [show (Finset.univ.filter fun k : Fin 6 => ¬ (k = 0 ∨ k = 3 ∨ k = 5)).card = 3 by convert c3]
    · simp only [B h1]; rw [show (Finset.univ.filter fun k : Fin 6 => ¬ (k = 1 ∨ k = 2 ∨ k = 4)).card = 3 by convert c4]

include h in
theorem e6br (i : Fin 6) : DIMC.Br Q (ν.symm i) ↔ i = 3 := by
  unfold DIMC.Br
  have key : ∀ i : Fin 6, (Finset.univ.filter fun j : Fin 6 => j ≠ i ∧ E6Adj (i + 1) (j + 1)).card = 3 ↔ i = 3 := by decide
  rw [← key i]
  have hs : {j | j ≠ ν.symm i ∧ bf Q (simpleRoot (ν.symm i)) (simpleRoot j) ≠ 0} = ν.symm '' ((Finset.univ.filter fun j : Fin 6 => j ≠ i ∧ E6Adj (i + 1) (j + 1) : Finset (Fin 6)) : Set (Fin 6)) := by
    ext j
    obtain ⟨k, rfl⟩ := ν.symm.surjective j
    rw [ν.symm.injective.mem_set_image, Finset.mem_coe, Finset.mem_filter]
    change (ν.symm k ≠ ν.symm i ∧ bf Q (simpleRoot (ν.symm i)) (simpleRoot (ν.symm k)) ≠ 0) ↔ _
    rw [ν.symm.injective.ne_iff]
    simp only [Finset.mem_univ, true_and]
    refine and_congr_right fun hk => ?_
    have h1 : bf Q (simpleRoot (ν.symm i)) (simpleRoot (ν.symm k)) = -Real.cos (Real.pi / Q.M (ν.symm i) (ν.symm k)) := F16.Glue.geometricForm_simpleRoot_simpleRoot _ _
    rw [h1, h, ite_eq_right (fun h => hk (ν.symm.injective h).symm), ν.apply_symm_apply, ν.apply_symm_apply]
    by_cases h2 : E6Adj (i + 1) (k + 1)
    · rw [ite_eq_left h2]; simp only [h2, iff_true]; push_cast; rw [Real.cos_pi_div_three]; norm_num
    · rw [ite_eq_right h2]; simp only [h2, iff_false]; push_cast; rw [Real.cos_pi_div_two]; norm_num
  rw [hs, Set.ncard_image_of_injective _ ν.symm.injective, Set.ncard_coe_finset]

include h in
theorem e6corr (F : F16.Refl) : corrJ Q F (w6 Q.cs ν) = if InJ Q F (ν.symm 3) then -2 else 2 := by
  have hbr : (∃ b, DIMC.Br Q b ∧ InJ Q F b) ↔ InJ Q F (ν.symm 3) := by
    constructor
    · rintro ⟨b, hb, hj⟩
      obtain ⟨i, rfl⟩ := ν.symm.surjective b
      rw [e6br Q ν h] at hb
      rwa [hb] at hj
    · intro h1; exact ⟨_, (e6br Q ν h 3).2 rfl, h1⟩
  unfold corrJ
  rw [e6bw Q ν h]
  by_cases h1 : InJ Q F (ν.symm 3)
  · rw [ite_eq_left (hbr.2 h1), ite_eq_left h1]; norm_num
  · rw [ite_eq_right (fun h => h1 (hbr.1 h)), ite_eq_right h1]; norm_num

include h in
theorem e6num (F : F16.Refl) : SG2.rJ Q F (w6 Q.cs ν) = (if InJ Q F (ν.symm 3) then 2 else 0) ∧ dim (Kfw Q.cs Q.chi F (w6 Q.cs ν)) = (if InJ Q F (ν.symm 3) then 2 else 0) - 1 ∧
    nonreal Q (w6 Q.cs ν) = 2 * 2 := by
  have hr := two_rJ Q F (w6 Q.cs ν)
  have hc := unitProof_CORR Q F (w6 Q.cs ν)
  obtain ⟨p, k, h1, h2, h3⟩ := hc.2.2.2.2.2.1
  have h4 := hc.2.2.2.2.1
  unfold twoR at hr
  rw [e6fixP Q ν h, e6fixN Q ν h, (e6J Q ν h F).1, (e6J Q ν h F).2.1, e6corr Q ν h] at hr
  rw [e6corr Q ν h] at h2
  rw [(e6J Q ν h F).1] at h3
  by_cases h5 : InJ Q F (ν.symm 3)
  · simp only [ite_eq_left h5] at hr h2 ⊢; refine ⟨by omega, by omega, by omega⟩
  · simp only [ite_eq_right h5] at hr h2 ⊢; refine ⟨by omega, by omega, by omega⟩

end Num

section Hexa
variable (Q : CoxFactor) (ν : Q.B ≃ Fin 6) (h : IsE6 Q.M ν)

theorem inj_col (F : F16.Refl) (k : Q.B) : InJ Q F k ↔ Q.chi.colour k = JB F := by cases F <;> exact Iff.rfl

theorem vne {B : Type} {x y : CPFVtx B} (h : x.root ≠ y.root) : x ≠ y := fun h' => h (congrArg CPFVtx.root h')

include h in
theorem kept6 (F : F16.Refl) (S : Finset (Q.B →₀ ℝ)) (hS : S ∈ gammaC Q.chi) (g : Q.G) (hk : Kept Q.chi (JB F) (w6 Q.cs ν) (PFace Q.chi (JB F) S g)) :
    (∀ b ∈ S, InJ Q F (ν.symm 3) ∧ (b = -simpleRoot (ν.symm 0) ∨ b = -simpleRoot (ν.symm 5))) ∧
    ∀ k, -simpleRoot (ν.symm k) ∈ S → CoxeterSystem.geometricRepresentation Q.cs (w6 Q.cs ν) (CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm k))) =
          CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm k)) := by
  obtain ⟨h1, h2⟩ := ((unitProof_NEGFIX Q.B Q.G Q.M Q.cs Q.chi (JB F) (w6 Q.cs ν) (w6neg Q.cs ν h) S hS g).1).1 hk
  refine ⟨fun b hb => ?_, fun k hk => h2 _ hk⟩
  obtain ⟨j, hj, rfl⟩ := h1 b hb
  obtain ⟨k, rfl⟩ := ν.symm.surjective j
  have h3 := plane_j Q.cs ν h k g (h2 _ hb)
  have h4 : InJ Q F (ν.symm k) := (inj_col Q F _).2 hj
  have h5 : InJ Q F (ν.symm 3) := by
    by_contra h6
    have := ((e6J Q ν h F).2.2.2 h6 k).1 h4
    rcases h3 with rfl | rfl <;> revert this <;> decide
  refine ⟨h5, ?_⟩
  rcases h3 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hexval {B : Type} [Fintype B] (M : CoxeterMatrix B) (ν : B ≃ Fin 6) :
    HexA M ν 0 = ⟨-simpleRoot (ν.symm 0), -TWM.fundW M (ν.symm 0)⟩ ∧ HexA M ν 1 = ⟨-simpleRoot (ν.symm 5), -TWM.fundW M (ν.symm 5)⟩ ∧
    HexA M ν 2 = ⟨-simpleRoot (ν.symm 0), TWM.fundW M (ν.symm 0) - TWM.fundW M (ν.symm 5)⟩ ∧ HexA M ν 3 = ⟨-simpleRoot (ν.symm 5), TWM.fundW M (ν.symm 0)⟩ ∧
    HexA M ν 4 = ⟨-simpleRoot (ν.symm 0), TWM.fundW M (ν.symm 5)⟩ ∧ HexA M ν 5 = ⟨-simpleRoot (ν.symm 5), TWM.fundW M (ν.symm 5) - TWM.fundW M (ν.symm 0)⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

include h in
theorem hexmain (F : F16.Refl) (hF : InJ Q F (ν.symm 3)) (X : Finset (CPFVtx Q.B)) :
    (∃ S ∈ gammaC Q.chi, ∃ g : Q.G, X = PFace Q.chi (JB F) S g ∧ Kept Q.chi (JB F) (w6 Q.cs ν) X) ↔
        X = ∅ ∨ (∃ t, X = {HexA Q.M ν t}) ∨ ∃ t, X = {HexA Q.M ν t, HexA Q.M ν (t + 1)} := by
  obtain ⟨A0, A1, A2, A3, A4, A5⟩ := hexval Q.M ν
  have c0 : Q.chi.colour (ν.symm 0) = JB F := (inj_col Q F _).1 (((e6J Q ν h F).2.2.1 hF 0).2 (by decide))
  have c5 : Q.chi.colour (ν.symm 5) = JB F := (inj_col Q F _).1 (((e6J Q ν h F).2.2.1 hF 5).2 (by decide))
  have L0 : E1.lamP Q.chi (JB F) (-simpleRoot (ν.symm 0)) = -TWM.fundW Q.M (ν.symm 0) := HXW3Aux.lam_negJ (cs := Q.cs) (χ := Q.chi) _ _ c0
  have L5 : E1.lamP Q.chi (JB F) (-simpleRoot (ν.symm 5)) = -TWM.fundW Q.M (ν.symm 5) := HXW3Aux.lam_negJ (cs := Q.cs) (χ := Q.chi) _ _ c5
  have n05 : (-simpleRoot (ν.symm 0) : Q.B →₀ ℝ) ≠ -simpleRoot (ν.symm 5) := fun h => by
    have := ν.symm.injective (HXW4DAux.sr_inj (neg_injective h)); revert this; decide
  obtain ⟨i00, i55, i05, i50⟩ := inn Q.cs ν h
  simp only at i00 i55 i05 i50
  constructor
  · rintro ⟨S, hS, g, rfl, hk⟩
    obtain ⟨h1, h2⟩ := kept6 Q ν h F S hS g hk
    have hinn : E1.formP Q.M (CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0))) (CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 5))) = 2 / 3 := by
      rw [finv]; exact i05
    by_cases m0 : (-simpleRoot (ν.symm 0) : Q.B →₀ ℝ) ∈ S <;> by_cases m5 : (-simpleRoot (ν.symm 5) : Q.B →₀ ℝ) ∈ S
    · have hSe : S = {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} := by
        ext b; rw [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hb => (h1 b hb).2, fun hb => by rcases hb with rfl | rfl <;> assumption⟩
      have hX : PFace Q.chi (JB F) S g = {⟨-simpleRoot (ν.symm 0), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0))⟩,
          ⟨-simpleRoot (ν.symm 5), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 5))⟩} := by
        unfold PFace; rw [hSe, Finset.image_insert, Finset.image_singleton, L0, L5, map_neg, map_neg]
      have p0 := plane0 Q.cs ν h g (h2 0 m0)
      have p5 := plane5 Q.cs ν h g (h2 5 m5)
      simp only at p0 p5
      rw [hX]
      right; right
      rcases p0 with q0 | q0 | q0 <;> rcases p5 with q5 | q5 | q5 <;> rw [q0, q5] at hinn ⊢
      · exact ⟨0, by rw [A0, show (0 : Fin 6) + 1 = 1 from rfl, A1]⟩
      · exfalso; rw [gnegr, i00] at hinn; norm_num at hinn
      · exact ⟨5, by rw [A5, show (5 : Fin 6) + 1 = 0 from rfl, A0, neg_sub, Finset.pair_comm]⟩
      · exfalso; rw [gcomm, gnegr, i55] at hinn; norm_num at hinn
      · exact ⟨3, by rw [A3, show (3 : Fin 6) + 1 = 4 from rfl, A4, neg_neg, neg_neg, Finset.pair_comm]⟩
      · exact ⟨4, by rw [A4, show (4 : Fin 6) + 1 = 5 from rfl, A5, neg_neg, neg_sub]⟩
      · exact ⟨1, by rw [A1, show (1 : Fin 6) + 1 = 2 from rfl, A2, neg_sub, Finset.pair_comm]⟩
      · exact ⟨2, by rw [A2, show (2 : Fin 6) + 1 = 3 from rfl, A3, neg_neg, neg_sub]⟩
      · exfalso; rw [gcomm, gsubr, gcomm, gsubr, gcomm (TWM.fundW Q.M (ν.symm 0) - _), gsubr, i00, i55, i05, i50] at hinn; norm_num at hinn
    · have hSe : S = {-simpleRoot (ν.symm 0)} := by
        ext b; rw [Finset.mem_singleton]
        exact ⟨fun hb => (h1 b hb).2.resolve_right fun h => m5 (h ▸ hb), fun hb => by rw [hb]; exact m0⟩
      have hX : PFace Q.chi (JB F) S g = {⟨-simpleRoot (ν.symm 0), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0))⟩} := by
        unfold PFace; rw [hSe, Finset.image_singleton, L0, map_neg]
      have p0 := plane0 Q.cs ν h g (h2 0 m0)
      simp only at p0
      rw [hX]
      right; left
      rcases p0 with q0 | q0 | q0 <;> rw [q0]
      · exact ⟨0, by rw [A0]⟩
      · exact ⟨4, by rw [A4, neg_neg]⟩
      · exact ⟨2, by rw [A2, neg_sub]⟩
    · have hSe : S = {-simpleRoot (ν.symm 5)} := by
        ext b; rw [Finset.mem_singleton]
        exact ⟨fun hb => (h1 b hb).2.resolve_left fun h => m0 (h ▸ hb), fun hb => by rw [hb]; exact m5⟩
      have hX : PFace Q.chi (JB F) S g = {⟨-simpleRoot (ν.symm 5), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 5))⟩} := by
        unfold PFace; rw [hSe, Finset.image_singleton, L5, map_neg]
      have p5 := plane5 Q.cs ν h g (h2 5 m5)
      simp only at p5
      rw [hX]
      right; left
      rcases p5 with q0 | q0 | q0 <;> rw [q0]
      · exact ⟨1, by rw [A1]⟩
      · exact ⟨3, by rw [A3, neg_neg]⟩
      · exact ⟨5, by rw [A5, neg_sub]⟩
    · left
      have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => by
        rcases (h1 b hb).2 with rfl | rfl
        · exact m0 hb
        · exact m5 hb
      unfold PFace; rw [hSe, Finset.image_empty]
  · -- every such set is a kept face
    have gm : ∀ i : Q.B, (-simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := fun i => (mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩)
    have g05 : ({-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi := by
      refine gam_mk Q.chi (fun b hb => ?_) fun x hx y hy hxy => ?_
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact gm _
        · rw [Finset.mem_singleton.1 hb]; exact gm _
      · rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
        · exact absurd rfl hxy
        · rw [Finset.mem_singleton.1 hy]; exact neg_compat Q.chi fun h => by have := ν.symm.injective h; revert this; decide
        · rw [Finset.mem_singleton.1 hx]; exact neg_compat Q.chi fun h => by have := ν.symm.injective h; revert this; decide
        · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
    have gsub : ∀ S : Finset (Q.B →₀ ℝ), S ⊆ {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} → S ∈ gammaC Q.chi := fun S hS => by
      obtain ⟨h1, h2⟩ := gam Q.chi g05
      exact gam_mk Q.chi (hS.trans h1) fun x hx y hy => h2 x (hS hx) y (hS hy)
    have hfixl : ∀ t u : ℝ, CoxeterSystem.geometricRepresentation Q.cs (w6 Q.cs ν) (t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5)) =
        t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5) := fun t u => (w6fix' Q.cs ν h _).2 ⟨t, u, rfl⟩
    have hkp : ∀ S : Finset (Q.B →₀ ℝ), S ⊆ {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} → ∀ g : Q.G,
        (∃ t u : ℝ, CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0)) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5)) →
        (∃ t u : ℝ, CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 5)) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5)) →
        Kept Q.chi (JB F) (w6 Q.cs ν) (PFace Q.chi (JB F) S g) := by
      rintro S hS g ⟨t, u, h1⟩ ⟨t', u', h2⟩
      refine ((unitProof_NEGFIX Q.B Q.G Q.M Q.cs Q.chi (JB F) (w6 Q.cs ν) (w6neg Q.cs ν h) S (gsub S hS) g).1).2 ⟨fun b hb => ?_, fun j hj => ?_⟩
      · rcases Finset.mem_insert.1 (hS hb) with rfl | hb
        · exact ⟨_, c0, rfl⟩
        · exact ⟨_, c5, Finset.mem_singleton.1 hb⟩
      · rcases Finset.mem_insert.1 (hS hj) with hb | hb
        · rw [HXW4DAux.sr_inj (neg_injective hb), h1, hfixl]
        · rw [HXW4DAux.sr_inj (neg_injective (Finset.mem_singleton.1 hb)), h2, hfixl]
    have two : ∀ g : Q.G, PFace Q.chi (JB F) {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} g = {⟨-simpleRoot (ν.symm 0), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0))⟩,
          ⟨-simpleRoot (ν.symm 5), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 5))⟩} := fun g => by
      unfold PFace; rw [Finset.image_insert, Finset.image_singleton, L0, L5, map_neg, map_neg]
    have on0 : ∀ g : Q.G, PFace Q.chi (JB F) {-simpleRoot (ν.symm 0)} g = {⟨-simpleRoot (ν.symm 0), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0))⟩} := fun g => by
      unfold PFace; rw [Finset.image_singleton, L0, map_neg]
    have on5 : ∀ g : Q.G, PFace Q.chi (JB F) {-simpleRoot (ν.symm 5)} g = {⟨-simpleRoot (ν.symm 5), -CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 5))⟩} := fun g => by
      unfold PFace; rw [Finset.image_singleton, L5, map_neg]
    have s0 : ({-simpleRoot (ν.symm 0)} : Finset (Q.B →₀ ℝ)) ⊆ {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} := by simp
    have s5 : ({-simpleRoot (ν.symm 5)} : Finset (Q.B →₀ ℝ)) ⊆ {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} := by simp
    obtain ⟨⟨g1, u1, v1⟩, ⟨g2, u2, v2⟩, ⟨g3, u3, v3⟩, ⟨g4, u4, v4⟩, ⟨g5, u5, v5⟩, ⟨g6, u6, v6⟩⟩ := prs Q.cs ν h
    simp only at u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6
    have o0 : ∃ t u : ℝ, TWM.fundW Q.M (ν.symm 0) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5) := ⟨1, 0, by module⟩
    have o5 : ∃ t u : ℝ, TWM.fundW Q.M (ν.symm 5) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5) := ⟨0, 1, by module⟩
    have m0 : ∃ t u : ℝ, -TWM.fundW Q.M (ν.symm 0) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5) := ⟨-1, 0, by module⟩
    have m5 : ∃ t u : ℝ, -TWM.fundW Q.M (ν.symm 5) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5) := ⟨0, -1, by module⟩
    have d05 : ∃ t u : ℝ, TWM.fundW Q.M (ν.symm 0) - TWM.fundW Q.M (ν.symm 5) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5) := ⟨1, -1, by module⟩
    have d50 : ∃ t u : ℝ, TWM.fundW Q.M (ν.symm 5) - TWM.fundW Q.M (ν.symm 0) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5) := ⟨-1, 1, by module⟩
    have fin : ∀ (S : Finset (Q.B →₀ ℝ)) (g : Q.G), S ⊆ {-simpleRoot (ν.symm 0), -simpleRoot (ν.symm 5)} →
        (∃ t u : ℝ, CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0)) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5)) →
        (∃ t u : ℝ, CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 5)) = t • TWM.fundW Q.M (ν.symm 0) + u • TWM.fundW Q.M (ν.symm 5)) →
        X = PFace Q.chi (JB F) S g → ∃ S ∈ gammaC Q.chi, ∃ g : Q.G, X = PFace Q.chi (JB F) S g ∧ Kept Q.chi (JB F) (w6 Q.cs ν) X := fun S g hS h1 h2 hX =>
      ⟨S, gsub S hS, g, hX, hX ▸ hkp S hS g h1 h2⟩
    have six : ∀ t : Fin 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
    rintro (hX | ⟨t, hX⟩ | ⟨t, hX⟩)
    · exact fin ∅ g1 (Finset.empty_subset _) (by rw [u1]; exact o0) (by rw [v1]; exact o5) (by rw [hX]; unfold PFace; rw [Finset.image_empty])
    · rcases six t with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fin _ g1 s0 (by rw [u1]; exact o0) (by rw [v1]; exact o5) (by rw [hX, on0, u1, A0])
      · exact fin _ g1 s5 (by rw [u1]; exact o0) (by rw [v1]; exact o5) (by rw [hX, on5, v1, A1])
      · exact fin _ g3 s0 (by rw [u3]; exact d50) (by rw [v3]; exact o5) (by rw [hX, on0, u3, A2, neg_sub])
      · exact fin _ g6 s5 (by rw [u6]; exact m5) (by rw [v6]; exact m0) (by rw [hX, on5, v6, A3, neg_neg])
      · exact fin _ g6 s0 (by rw [u6]; exact m5) (by rw [v6]; exact m0) (by rw [hX, on0, u6, A4, neg_neg])
      · exact fin _ g2 s5 (by rw [u2]; exact o0) (by rw [v2]; exact d05) (by rw [hX, on5, v2, A5, neg_sub])
    · rcases six t with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fin _ g1 subset_rfl (by rw [u1]; exact o0) (by rw [v1]; exact o5) (by rw [hX, two, u1, v1, A0, show (0 : Fin 6) + 1 = 1 from rfl, A1])
      · exact fin _ g3 subset_rfl (by rw [u3]; exact d50) (by rw [v3]; exact o5) (by rw [hX, two, u3, v3, A1, show (1 : Fin 6) + 1 = 2 from rfl, A2, neg_sub, Finset.pair_comm])
      · exact fin _ g5 subset_rfl (by rw [u5]; exact d50) (by rw [v5]; exact m0) (by rw [hX, two, u5, v5, A2, show (2 : Fin 6) + 1 = 3 from rfl, A3, neg_sub, neg_neg])
      · exact fin _ g6 subset_rfl (by rw [u6]; exact m5) (by rw [v6]; exact m0) (by rw [hX, two, u6, v6, A3, show (3 : Fin 6) + 1 = 4 from rfl, A4, neg_neg, neg_neg, Finset.pair_comm])
      · exact fin _ g4 subset_rfl (by rw [u4]; exact m5) (by rw [v4]; exact d05) (by rw [hX, two, u4, v4, A4, show (4 : Fin 6) + 1 = 5 from rfl, A5, neg_sub, neg_neg])
      · exact fin _ g2 subset_rfl (by rw [u2]; exact o0) (by rw [v2]; exact d05) (by rw [hX, two, u2, v2, A5, show (5 : Fin 6) + 1 = 0 from rfl, A0, neg_sub, Finset.pair_comm])

theorem unitProof_E6 : UNIT_E6 := by
  intro Q ν h a s ω ρ V' w
  have hw : w = w6 Q.cs ν := rfl
  have hV : V' = V6 ν := rfl
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := w6a Q.cs ν h
  have hp := fun k l => omP Q.cs ν k l
  obtain ⟨i00, i55, i05, i50⟩ := inn Q.cs ν h
  refine ⟨⟨v0, v1, v2, v3, v4, v5, fun x hx => w6sq Q.cs ν h x hx⟩,
    ⟨fun x => w6fix' Q.cs ν h x, fun x => w6neg Q.cs ν h x, e6fixP Q ν h, e6fixN Q ν h, (e6num Q ν h .S).2.2, fun x hx => ?_, fun x => ?_, fun γ hγ => ?_, w6mem Q ν, e6bw Q ν h⟩,
    fun F => ⟨(e6J Q ν h F).1, (e6J Q ν h F).2.1, fun hF => ?_, fun hF => ?_⟩, fun F hF => ?_⟩
  · obtain ⟨h0, h5⟩ := (mV ν x).1 hx
    exact ⟨by rw [gcomm]; exact (omw Q.cs ν 0 x).trans h0, by rw [gcomm]; exact (omw Q.cs ν 5 x).trans h5⟩
  · -- the orthogonal sum
    have hd : ∃ t u : ℝ, t * (4 / 3) + u * (2 / 3) = x (ν.symm 0) ∧ t * (2 / 3) + u * (4 / 3) = x (ν.symm 5) :=
      ⟨x (ν.symm 0) - x (ν.symm 5) / 2, x (ν.symm 5) - x (ν.symm 0) / 2, by ring, by ring⟩
    obtain ⟨t, u, h1, h2⟩ := hd
    refine ⟨x - (t • ω 0 + u • ω 5), (mV ν _).2 ⟨?_, ?_⟩, t, u, by abel⟩
    · rw [Finsupp.sub_apply, omlin Q.cs ν h t u 0]; simp; linarith
    · rw [Finsupp.sub_apply, omlin Q.cs ν h t u 5]; simp; linarith
  · constructor
    · intro h1
      refine (mV ν γ).2 ⟨?_, ?_⟩
      · rw [← omw Q.cs ν 0 γ, gcomm]; exact h1 _ (Or.inl ((w6fix' Q.cs ν h _).2 ⟨1, 0, by simp⟩))
      · rw [← omw Q.cs ν 5 γ, gcomm]; exact h1 _ (Or.inl ((w6fix' Q.cs ν h _).2 ⟨0, 1, by simp⟩))
    · intro h1 x hx
      obtain ⟨h0, h5⟩ := (mV ν γ).1 h1
      rcases hx with hx | hx
      · obtain ⟨t, u, rfl⟩ := (w6fix' Q.cs ν h x).1 hx
        rw [gaddr, gsmulr, gsmulr, gcomm, omw Q.cs ν 0, h0, gcomm, omw Q.cs ν 5, h5]; ring
      · rw [w6neg Q.cs ν h x hx]; unfold E1.formP; rw [map_zero, mul_zero]
  · obtain ⟨h1, h2, -⟩ := e6num Q ν h F
    rw [ite_eq_left hF] at h1 h2
    refine ⟨(e6J Q ν h F).2.2.1 hF, by rw [hw, e6corr Q ν h, ite_eq_left hF], h1, by rw [hw, h2]; norm_num, ?_⟩
    rw [hw, e6fixP Q ν h, e6fixN Q ν h, (e6J Q ν h F).1, (e6J Q ν h F).2.1]; norm_num
  · obtain ⟨h1, h2, -⟩ := e6num Q ν h F
    rw [ite_eq_right hF] at h1 h2
    refine ⟨(e6J Q ν h F).2.2.2 hF, by rw [hw, e6corr Q ν h, ite_eq_right hF], h1, kfw_triv Q F w (by rw [hw, h2]; norm_num), ?_, fun S hS g hk => ?_⟩
    · rw [hw, e6fixP Q ν h, e6fixN Q ν h, (e6J Q ν h F).1, (e6J Q ν h F).2.1]; norm_num
    · exact Finset.eq_empty_of_forall_notMem fun b hb => hF ((kept6 Q ν h F S hS g hk).1 b hb).1
  · intro A
    obtain ⟨A0, A1, A2, A3, A4, A5⟩ := hexval Q.M ν
    have c0 : Q.chi.colour (ν.symm 0) = JB F := (inj_col Q F _).1 (((e6J Q ν h F).2.2.1 hF 0).2 (by decide))
    have c5 : Q.chi.colour (ν.symm 5) = JB F := (inj_col Q F _).1 (((e6J Q ν h F).2.2.1 hF 5).2 (by decide))
    have hall : ∀ P : Fin 6 → Prop, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → ∀ t, P t := fun P h0 h1 h2 h3 h4 h5 t => by
      fin_cases t <;> assumption
    have hpt : ∀ t, ∃ p q : ℝ, (A t).pt = p • ω 0 + q • ω 5 := by
      refine hall _ ⟨-1, 0, ?_⟩ ⟨0, -1, ?_⟩ ⟨1, -1, ?_⟩ ⟨1, 0, ?_⟩ ⟨0, 1, ?_⟩ ⟨-1, 1, ?_⟩
      · change -ω 0 = _; module
      · change -ω 5 = _; module
      · change ω 0 - ω 5 = _; module
      · change ω 0 = _; module
      · change ω 5 = _; module
      · change ω 5 - ω 0 = _; module
    have hfx : ∀ t, ρ w (A t).pt = (A t).pt := fun t => (w6fix' Q.cs ν h _).2 (hpt t)
    have hrt : ∀ t, ∃ j, Q.chi.colour j = JB F ∧ (A t).root = -simpleRoot j :=
      hall _ ⟨_, c0, rfl⟩ ⟨_, c5, rfl⟩ ⟨_, c0, rfl⟩ ⟨_, c5, rfl⟩ ⟨_, c0, rfl⟩ ⟨_, c5, rfl⟩
    refine ⟨fun t u htu => ?_, fun t => ?_, fun X => hexmain Q ν h F hF X, ⟨i00, i55, i05⟩, fun t => ⟨hfx t, ?_, ?_⟩⟩
    · have h1 : (A t).root = (A u).root := congrArg CPFVtx.root htu
      have h2 : ∀ k, E1.formP Q.M (a k) (A t).pt = E1.formP Q.M (a k) (A u).pt := fun k => by rw [htu]
      have tb : ∀ t, E1.formP Q.M (a 0) (A t).pt = (![-1, 0, 1, 1, 0, -1] : Fin 6 → ℝ) t ∧ E1.formP Q.M (a 5) (A t).pt = (![0, -1, -1, 0, 1, 1] : Fin 6 → ℝ) t := by
        have e00 : E1.formP Q.M (a 0) (ω 0) = 1 := (hp 0 0).trans (by simp)
        have e05 : E1.formP Q.M (a 0) (ω 5) = 0 := (hp 0 5).trans (by simp)
        have e50 : E1.formP Q.M (a 5) (ω 0) = 0 := (hp 5 0).trans (by simp)
        have e55 : E1.formP Q.M (a 5) (ω 5) = 1 := (hp 5 5).trans (by simp)
        refine hall _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · change E1.formP Q.M _ (-ω 0) = -1; rw [gnegr, e00]
        · change E1.formP Q.M _ (-ω 0) = 0; rw [gnegr, e50, neg_zero]
        · change E1.formP Q.M _ (-ω 5) = 0; rw [gnegr, e05, neg_zero]
        · change E1.formP Q.M _ (-ω 5) = -1; rw [gnegr, e55]
        · change E1.formP Q.M _ (ω 0 - ω 5) = 1; rw [gsubr, e00, e05, sub_zero]
        · change E1.formP Q.M _ (ω 0 - ω 5) = -1; rw [gsubr, e50, e55, zero_sub]
        · exact e00
        · exact e50
        · exact e05
        · exact e55
        · change E1.formP Q.M _ (ω 5 - ω 0) = -1; rw [gsubr, e00, e05, zero_sub]
        · change E1.formP Q.M _ (ω 5 - ω 0) = 1; rw [gsubr, e50, e55, sub_zero]
      have h3 := h2 0; have h4 := h2 5
      rw [(tb t).1, (tb u).1] at h3; rw [(tb t).2, (tb u).2] at h4
      revert h3 h4
      fin_cases t <;> fin_cases u <;> simp <;> norm_num
    · rw [pt_fix Q.chi (JB F) _ (hrt t)]
      exact vtx_ext rfl (hfx t)
    · revert t
      refine hall _ ?_ ?_ ?_ ?_ ?_ ?_
      · change E1.formP Q.M (-ω 0) (-ω 0) = _; rw [gnegr, gcomm, gnegr, i00]; norm_num
      · change E1.formP Q.M (-ω 5) (-ω 5) = _; rw [gnegr, gcomm, gnegr, i55]; norm_num
      · change E1.formP Q.M (ω 0 - ω 5) (ω 0 - ω 5) = _; rw [gsubr, gcomm, gsubr, gcomm (ω 0 - ω 5), gsubr, i00, i05, i55, i50]; norm_num
      · exact i00
      · exact i55
      · change E1.formP Q.M (ω 5 - ω 0) (ω 5 - ω 0) = _; rw [gsubr, gcomm, gsubr, gcomm (ω 5 - ω 0), gsubr, i00, i05, i55, i50]; norm_num
    · revert t
      refine hall _ ?_ ?_ ?_ ?_ ?_ ?_
      · change E1.formP Q.M (-ω 0) (-ω 5) = _; rw [gnegr, gcomm, gnegr, i50]; norm_num
      · change E1.formP Q.M (-ω 5) (ω 0 - ω 5) = _; rw [gcomm, gnegr, gcomm, gsubr, i50, i55]; norm_num
      · change E1.formP Q.M (ω 0 - ω 5) (ω 0) = _; rw [gcomm, gsubr, i00, i05]; norm_num
      · exact i05
      · change E1.formP Q.M (ω 5) (ω 5 - ω 0) = _; rw [gsubr, i55, i50]; norm_num
      · change E1.formP Q.M (ω 5 - ω 0) (-ω 0) = _; rw [gnegr, gcomm, gsubr, i05, i00]; norm_num

end Hexa

end REM3

namespace REM3

open F1 F16 F18 HXRF RHOP
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The faces `[S, g]` kept by `F ∘ w`, for the class `J` of the colour `e`. -/
def KeptF {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (w : W) :
    Set (Finset (CPFVtx B)) := {X | ∃ S ∈ gammaC χ, ∃ g : W, X = PFace χ e S g ∧ Kept χ e w X}

/-- The poset of the faces kept by `F ∘ w` is the face poset of `K(F, w)` (`J` the class of the colour `true`). -/
def UNIT_BRIDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (w : W),
    ∃ Θ : Finset (CPFVtx B) → Finset (AtomOf (CPFVtx B)), Set.BijOn Θ (KeptF χ true w) (↑(Kfw cs χ Refl.SR w) : Set (Finset (AtomOf (CPFVtx B)))) ∧
      ∀ X ∈ KeptF χ true w, ∀ Y ∈ KeptF χ true w, (X ⊆ Y ↔ Θ X ⊆ Θ Y)

theorem labpt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (h : ∀ (b : B →₀ ℝ) (i : B), 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (Printed.labelPoint χ b) = if χ.colour i = true then b i else -b i) (b : B →₀ ℝ) :
    Printed.labelPoint χ b = E1.lamP χ true b := by
  have h1 : ∀ k, E1.formP M (E1.lamP χ true b) (simpleRoot k) = if χ.colour k = true then b k else -b k := fun k => by
    rw [HXE1Aux.lamPair, Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  have h2 : ∀ x : B →₀ ℝ, (∀ k, E1.formP M (simpleRoot k) x = 0) → x = 0 := fun x hx => by
    ext k
    have h3 := HXE1Aux.weight_pair cs k x
    have h4 : ∀ y : B →₀ ℝ, E1.formP M y x = 0 := fun y => by
      have h1 : y = ∑ i : B, y i • (simpleRoot i : B →₀ ℝ) := by
        ext k
        rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
        · simp [simpleRoot]
        · intro j _ hj; simp [simpleRoot, Finsupp.single_eq_of_ne hj.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hx' : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) x = 0 := fun k => by have := hx k; unfold E1.formP at this; linarith
      unfold E1.formP
      rw [h1, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, mul_zero]
      intro i _
      rw [map_smul, LinearMap.smul_apply, hx', smul_zero]
    rw [← h3, h4]; rfl
  refine sub_eq_zero.1 (h2 _ fun k => ?_)
  rw [gsubr, gcomm (simpleRoot k) (E1.lamP χ true b), h1]
  have := h b k
  change E1.formP M (simpleRoot k) (Printed.labelPoint χ b) = _ at this
  rw [this, sub_self]

theorem unitProof_BRIDGE : UNIT_BRIDGE := by
  intro B W _ _ M _ _ cs hirr χ w
  obtain ⟨hlab, hgam, Φ, ⟨hval, hbij, hord, hact⟩, hSR, -, hK⟩ := P3P214N.unitProof_P3P214N B W M cs hirr χ
  obtain ⟨Θ, hΘ, hΘo⟩ := (hK w).1
  have hpf : ∀ S g, PFace χ true S g = Printed.pointsFace χ S g := fun S g => by
    unfold PFace Printed.pointsFace
    ext z
    refine (@Finset.mem_image _ _ (_) _ _ _).trans (Iff.trans ?_ (@Finset.mem_image _ _ (_) _ _ _).symm)
    simp only [labpt χ hlab]
  have hFp : ∀ z, P1C.Fpt χ z = PF χ true z := fun z => by
    unfold P1C.Fpt PF
    by_cases h : ∃ j, χ.colour j = true ∧ z.root = -simpleRoot j
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      unfold E3A.Flab; rw [ite_eq_right h]; rfl
  have hrep : ∀ S ∈ gammaC χ, ∀ g : W, ∃ x ∈ P1B.cpfJV cs χ, Φ x = PFace χ true S g := fun S hS g => by
    refine ⟨(S, PRINTBR.coset (g * (χ.prod false)⁻¹) (P3P214N.Wbar cs χ S)), ⟨S, hgam ▸ hS, _, rfl⟩, ?_⟩
    rw [hval S (hgam ▸ hS), hpf, inv_mul_cancel_right]
  have hrep' : ∀ x ∈ P1B.cpfJV cs χ, ∃ S ∈ gammaC χ, ∃ g : W, Φ x = PFace χ true S g := by
    rintro _ ⟨S, hS, v, rfl⟩
    exact ⟨S, hgam ▸ hS, v * χ.prod false, by rw [hpf]; exact hval S hS v⟩
  have hfix : ∀ x ∈ P1B.cpfJV cs χ, (P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x ↔ Kept χ true w (Φ x)) := fun x hx => by
    obtain ⟨h1, h2⟩ := hact w x hx
    obtain ⟨h3, h4⟩ := hSR _ h1
    have h5 : Φ (P1C.srJV χ (x.1, PRINTBR.coset w x.2)) = (Φ x).image (PFw χ true w) := by
      rw [h4, h2, Finset.image_image]
      exact Finset.image_congr fun z _ => hFp _
    unfold Kept
    rw [← h5]
    exact ⟨fun h => by rw [h], fun h => hbij.injOn h3 hx h⟩
  have hinv : ∀ X ∈ KeptF χ true w, ∃ x, (x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ (x.1, PRINTBR.coset w x.2) = x) ∧ Φ x = X := by
    rintro X ⟨S, hS, g, rfl, hk⟩
    obtain ⟨x, hx, hxe⟩ := hrep S hS g
    exact ⟨x, ⟨hx, (hfix x hx).2 (hxe ▸ hk)⟩, hxe⟩
  choose! Ψ hΨ1 hΨ2 using hinv
  refine ⟨fun X => Θ (Ψ X), ⟨fun X hX => hΘ.mapsTo (hΨ1 X hX), fun X hX Y hY h => ?_, fun A hA => ?_⟩, fun X hX Y hY => ?_⟩
  · have := hΘ.injOn (hΨ1 X hX) (hΨ1 Y hY) h
    rw [← hΨ2 X hX, ← hΨ2 Y hY, this]
  · obtain ⟨x, hx, rfl⟩ := hΘ.surjOn hA
    obtain ⟨S, hS, g, hSg⟩ := hrep' x hx.1
    have hX : Φ x ∈ KeptF χ true w := ⟨S, hS, g, hSg, (hfix x hx.1).1 hx.2⟩
    refine ⟨Φ x, hX, ?_⟩
    have := hbij.injOn (hΨ1 _ hX).1 hx.1 (hΨ2 _ hX)
    simp only [this]
  · rw [← hΘo _ (hΨ1 X hX) _ (hΨ1 Y hY), ← hord _ (hΨ1 X hX).1 _ (hΨ1 Y hY).1, hΨ2 X hX, hΨ2 Y hY]

/-- The number of atoms of a kept face, from the number of the kept faces in it. -/
theorem atcard {V V' : Type} [DecidableEq V] [DecidableEq V'] {K : Finset (Finset V)} {L : Finset (Finset V')} {Θ : Finset V → Finset V'}
    (h : Set.BijOn Θ (K : Set (Finset V)) (L : Set (Finset V'))) (ho : ∀ X ∈ K, ∀ Y ∈ K, (X ⊆ Y ↔ Θ X ⊆ Θ Y)) (hL : ∀ s ∈ L, ∀ t ⊆ s, t ∈ L) {X : Finset V} (hX : X ∈ K) :
    2 ^ (Θ X).card = (K.filter fun Y => Y ⊆ X).card := by
  rw [← Finset.card_powerset]
  symm
  refine Finset.card_bij (fun Y _ => Θ Y) (fun Y hY => ?_) (fun Y hY Z hZ hYZ => ?_) fun t ht => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hY
    exact Finset.mem_powerset.2 ((ho Y h1 X hX).1 h2)
  · exact h.injOn (Finset.mem_filter.1 hY).1 (Finset.mem_filter.1 hZ).1 hYZ
  · have h1 := Finset.mem_powerset.1 ht
    obtain ⟨Y, hY, rfl⟩ := h.surjOn (hL _ (h.mapsTo hX) t h1)
    exact ⟨Y, Finset.mem_filter.2 ⟨hY, (ho Y hY X hX).2 h1⟩, rfl⟩

/-- The faces of a cycle with six vertices. -/
def Hex0 : Finset (Finset (Fin 6)) := {∅} ∪ (Finset.univ.image fun t => {t}) ∪ Finset.univ.image fun t : Fin 6 => {t, t + 1}

/-- `K(F, w)` is a hexagon, `f = (1, 6, 6)`, `N_F(w) = 1` (`J ∋ 4` the class of the colour `true`). -/
def UNIT_E6N : Prop :=
  ∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 6), IsE6 Q.M ν → Q.chi.colour (ν.symm 3) = true →
    let s := fun k : Fin 6 => Q.cs.simple (ν.symm k)
    let K := Kfw Q.cs Q.chi F16.Refl.SR (s 1 * s 3 * s 4 * s 1 * s 3 * s 2)
    (∃ Ψ : Finset (Fin 6) → Finset (AtomOf (CPFVtx Q.B)), Set.BijOn Ψ (Hex0 : Set (Finset (Fin 6))) (K : Set (Finset (AtomOf (CPFVtx Q.B)))) ∧
      (∀ X ∈ Hex0, (Ψ X).card = X.card) ∧ ∀ X ∈ Hex0, ∀ Y ∈ Hex0, (X ⊆ Y ↔ Ψ X ⊆ Ψ Y)) ∧
    (K.filter fun A => A.card = 0).card = 1 ∧ (K.filter fun A => A.card = 1).card = 6 ∧ (K.filter fun A => A.card = 2).card = 6 ∧ (∀ A ∈ K, A.card ≤ 2) ∧
    SG2.NF Q F16.Refl.SR (s 1 * s 3 * s 4 * s 1 * s 3 * s 2) = 1

theorem kfw_down (Q : CoxFactor) (F : F16.Refl) (w : Q.G) : ∀ s ∈ Kfw Q.cs Q.chi F w, ∀ t ⊆ s, t ∈ Kfw Q.cs Q.chi F w :=
  fun s hs t ht => (F16.OrbitApi.orbitC_isComplex _ _ (F16.CpfApi.cpf_isComplex Q.cs Q.chi)).2 s hs t ht

theorem unitProof_E6N : UNIT_E6N := by
  intro Q ν h h3 s K
  obtain ⟨Θ, hΘ, hΘo⟩ := unitProof_BRIDGE Q.B Q.G Q.M Q.cs Q.irr Q.chi (w6 Q.cs ν)
  have hF : InJ Q F16.Refl.SR (ν.symm 3) := h3
  obtain ⟨hinj, -, hX, -, -⟩ := (unitProof_E6 Q ν h).2.2.2 F16.Refl.SR hF
  have himg : Function.Injective (fun X : Finset (Fin 6) => X.image (HexA Q.M ν)) := Finset.image_injective hinj
  have hset : ∀ X, X ∈ KeptF Q.chi true (w6 Q.cs ν) ↔ ∃ T ∈ Hex0, X = T.image (HexA Q.M ν) := fun X => by
    refine (hX X).trans ?_
    unfold Hex0
    constructor
    · rintro (rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨∅, by simp, by simp⟩
      · exact ⟨{t}, by simp, by simp⟩
      · exact ⟨{t, t + 1}, by simp, by rw [Finset.image_insert, Finset.image_singleton]⟩
    · rintro ⟨T, hT, rfl⟩
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hT
      rcases hT with (rfl | ⟨t, rfl⟩) | ⟨t, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl ⟨t, by simp⟩)
      · exact Or.inr (Or.inr ⟨t, by rw [Finset.image_insert, Finset.image_singleton]⟩)
  let Ψ : Finset (Fin 6) → Finset (AtomOf (CPFVtx Q.B)) := fun T => Θ (T.image (HexA Q.M ν))
  have hΨ : Set.BijOn Ψ (Hex0 : Set (Finset (Fin 6))) (K : Set (Finset (AtomOf (CPFVtx Q.B)))) := by
    refine ⟨fun T hT => hΘ.mapsTo ((hset _).2 ⟨T, hT, rfl⟩), fun T hT U hU hTU => himg (hΘ.injOn ((hset _).2 ⟨T, hT, rfl⟩) ((hset _).2 ⟨U, hU, rfl⟩) hTU), fun A hA => ?_⟩
    obtain ⟨X, hX, rfl⟩ := hΘ.surjOn hA
    obtain ⟨T, hT, rfl⟩ := (hset _).1 hX
    exact ⟨T, hT, rfl⟩
  have hΨo : ∀ X ∈ Hex0, ∀ Y ∈ Hex0, (X ⊆ Y ↔ Ψ X ⊆ Ψ Y) := fun X hX Y hY => by
    rw [← hΘo _ ((hset _).2 ⟨X, hX, rfl⟩) _ ((hset _).2 ⟨Y, hY, rfl⟩)]
    exact (Finset.image_subset_image_iff hinj).symm
  have hcard : ∀ X ∈ Hex0, (Ψ X).card = X.card := fun X hX => by
    have h1 := atcard hΨ hΨo (kfw_down Q F16.Refl.SR _) hX
    have h2 : ∀ X ∈ Hex0, (Hex0.filter fun Y => Y ⊆ X).card = 2 ^ X.card := by decide
    have h3 : (Hex0.filter fun Y => Y ⊆ X).card = 2 ^ X.card := by rw [← h2 X hX]
    rw [h3] at h1
    exact Nat.pow_right_injective le_rfl h1
  have hK : K = Hex0.image Ψ := by
    ext A; rw [Finset.mem_image]
    exact ⟨fun hA => by obtain ⟨T, hT, rfl⟩ := hΨ.surjOn hA; exact ⟨T, hT, rfl⟩, fun ⟨T, hT, h⟩ => h ▸ hΨ.mapsTo hT⟩
  have hcnt : ∀ k : ℕ, (K.filter fun A => A.card = k).card = (Hex0.filter fun T => T.card = k).card := fun k => by
    symm
    refine Finset.card_bij (fun T _ => Ψ T) (fun T hT => ?_) (fun T hT U hU hTU => ?_) fun A hA => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
      exact Finset.mem_filter.2 ⟨hΨ.mapsTo h1, by rw [hcard T h1, h2]⟩
    · exact hΨ.injOn (Finset.mem_filter.1 hT).1 (Finset.mem_filter.1 hU).1 hTU
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
      obtain ⟨T, hT, rfl⟩ := hΨ.surjOn h1
      exact ⟨T, Finset.mem_filter.2 ⟨hT, by rw [← hcard T hT, h2]⟩, rfl⟩
  have hr : LCTRE.rchi K = -1 := by
    unfold LCTRE.rchi
    rw [hK, Finset.sum_image fun T hT U hU hTU => hΨ.injOn hT hU hTU, Finset.sum_congr rfl fun T hT => by rw [hcard T hT]]
    decide
  refine ⟨⟨Ψ, hΨ, hcard, hΨo⟩, (hcnt 0).trans (by decide), (hcnt 1).trans (by decide), (hcnt 2).trans (by decide), fun A hA => ?_, ?_⟩
  · obtain ⟨T, hT, rfl⟩ := hΨ.surjOn hA
    rw [hcard T hT]
    have h2 : ∀ T ∈ Hex0, T.card ≤ 2 := by decide
    exact h2 T hT
  · have h1 : SG2.rJ Q F16.Refl.SR (w6 Q.cs ν) = 2 := by rw [(e6num Q ν h _).1, ite_eq_left hF]
    change LTJ.sg (SG2.rJ Q F16.Refl.SR (w6 Q.cs ν) - 1) * ((LCTRE.rchi K : ℤ) : ℚ) = 1
    rw [h1, hr]
    unfold LTJ.sg; norm_num

end REM3

namespace REM3

open F1 F16 F18 HXRF RHOP
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Three facets of one atom, `r_J = 1`, `N_F = 2`. -/
def UNIT_A2N : Prop :=
  ∀ (Q : CoxFactor) (i j : Q.B), (∀ k, k = i ∨ k = j) → i ≠ j → Q.M i j = 3 → Q.chi.colour i = true →
    let K := Kfw Q.cs Q.chi F16.Refl.SR (Q.cs.simple i)
    SG2.rJ Q F16.Refl.SR (Q.cs.simple i) = 1 ∧ (K.filter fun A => A.card = 0).card = 1 ∧ (K.filter fun A => A.card = 1).card = 3 ∧ (∀ A ∈ K, A.card ≤ 1) ∧
    SG2.NF Q F16.Refl.SR (Q.cs.simple i) = 2

theorem pface_card {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (g : W) :
    (PFace χ e S g).card = S.card := by
  unfold PFace
  exact Finset.card_image_of_injective _ fun a b h => congrArg CPFVtx.root h

/-- The kept faces of the `A₂` example, for any decidable equality of `B`. -/
theorem a2gen {B W : Type} [Fintype B] [inst : DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : B)
    (hU : ∀ k, k = i ∨ k = j) (hij : i ≠ j) (hm : M i j = 3) (hc : χ.colour i = true) :
    (∀ S ∈ gammaC χ, S.Nonempty → ∀ g : W, Kept χ true (cs.simple i) (PFace χ true S g) ↔
      (S = {simpleRoot i, simpleRoot i + simpleRoot j} ∧ CoxeterSystem.geometricRepresentation cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j) ∨
      (S = {-simpleRoot i} ∧ CoxeterSystem.geometricRepresentation cs g⁻¹ (TWM.fundW M j) = CoxeterSystem.geometricRepresentation cs (cs.simple i * cs.simple j) (TWM.fundW M j))) ∧
    {x : Finset (CPFVtx B) | ∃ g : W, x = PFace χ true {simpleRoot i, simpleRoot i + simpleRoot j} g ∧ CoxeterSystem.geometricRepresentation cs g⁻¹ (TWM.fundW M j) = TWM.fundW M j}.ncard = 2 ∧
    {x : Finset (CPFVtx B) | ∃ g : W, x = PFace χ true {-simpleRoot i} g ∧ CoxeterSystem.geometricRepresentation cs g⁻¹ (TWM.fundW M j) =
      CoxeterSystem.geometricRepresentation cs (cs.simple i * cs.simple j) (TWM.fundW M j)}.ncard = 1 ∧
    ({simpleRoot i, simpleRoot i + simpleRoot j} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
  have h0 : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst h0
  have h := unitProof_A2 B W M cs ⟨χ.colour, χ.comm⟩ true i j hU hij hm hc
  exact ⟨h.2.2.1.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.1, h.2.1.2.1 1⟩

theorem unitProof_A2N : UNIT_A2N := by
  intro Q i j hU hij hm hc K
  obtain ⟨hk, hP, hR, g1⟩ := a2gen Q.cs Q.chi i j hU hij hm hc
  obtain ⟨Θ, hΘ, hΘo⟩ := unitProof_BRIDGE Q.B Q.G Q.M Q.cs Q.irr Q.chi (Q.cs.simple i)
  have hsi : (simpleRoot i : Q.B →₀ ℝ) i = 1 := Finsupp.single_eq_same
  have hsj : (simpleRoot j : Q.B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne hij
  let P : Set (Finset (CPFVtx Q.B)) := {x | ∃ g : Q.G, x = PFace Q.chi true {simpleRoot i, simpleRoot i + simpleRoot j} g ∧ CoxeterSystem.geometricRepresentation Q.cs g⁻¹ (TWM.fundW Q.M j) = TWM.fundW Q.M j}
  let R : Set (Finset (CPFVtx Q.B)) := {x | ∃ g : Q.G, x = PFace Q.chi true {-simpleRoot i} g ∧ CoxeterSystem.geometricRepresentation Q.cs g⁻¹ (TWM.fundW Q.M j) =
    CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i * Q.cs.simple j) (TWM.fundW Q.M j)}
  have hP' : P.ncard = 2 := hP
  have hR' : R.ncard = 1 := hR
  have hPf : P.Finite := Set.finite_of_ncard_pos (by rw [hP']; norm_num)
  have hRf : R.Finite := Set.finite_of_ncard_pos (by rw [hR']; norm_num)
  have hdis : ∀ X ∈ P, ∀ Y ∈ R, ¬ X ⊆ Y ∧ ¬ Y ⊆ X := by
    rintro _ ⟨g, rfl, -⟩ _ ⟨g', rfl, -⟩
    constructor
    · intro h
      have h1 := ((mem_pface Q.chi true).1 (h ((mem_pface Q.chi true).2 ⟨Finset.mem_insert_self _ _, rfl⟩ : (⟨simpleRoot i, CoxeterSystem.geometricRepresentation Q.cs g (E1.lamP Q.chi true (simpleRoot i))⟩ : CPFVtx Q.B) ∈ _))).1
      have h2 := DFunLike.congr_fun (Finset.mem_singleton.1 h1) i
      change (simpleRoot i : Q.B →₀ ℝ) i = -(simpleRoot i : Q.B →₀ ℝ) i at h2
      rw [hsi] at h2; norm_num at h2
    · intro h
      have h1 := ((mem_pface Q.chi true).1 (h ((mem_pface Q.chi true).2 ⟨Finset.mem_singleton_self _, rfl⟩ : (⟨-simpleRoot i, CoxeterSystem.geometricRepresentation Q.cs g' (E1.lamP Q.chi true (-simpleRoot i))⟩ : CPFVtx Q.B) ∈ _))).1
      rcases Finset.mem_insert.1 h1 with h2 | h2
      · have h2 := DFunLike.congr_fun h2 i
        change -(simpleRoot i : Q.B →₀ ℝ) i = (simpleRoot i : Q.B →₀ ℝ) i at h2
        rw [hsi] at h2; norm_num at h2
      · have h2 := DFunLike.congr_fun (Finset.mem_singleton.1 h2) i
        change -(simpleRoot i : Q.B →₀ ℝ) i = (simpleRoot i : Q.B →₀ ℝ) i + (simpleRoot j : Q.B →₀ ℝ) i at h2
        rw [hsi, hsj] at h2; norm_num at h2
  have hset : ∀ X, X ∈ KeptF Q.chi true (Q.cs.simple i) ↔ X = ∅ ∨ X ∈ P ∨ X ∈ R := fun X => by
    constructor
    · rintro ⟨S, hS, g, rfl, hkk⟩
      by_cases hSn : S.Nonempty
      · rcases (hk S hS hSn g).1 hkk with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inr (Or.inl ⟨g, rfl, h⟩)
        · exact Or.inr (Or.inr ⟨g, rfl, h⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hSn
        left; unfold PFace; rw [hSn, Finset.image_empty]
    · have g2 : ({-simpleRoot i} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi := gam_mk Q.chi (fun b hb => by
        rw [Finset.mem_singleton.1 hb]; exact (mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩)) fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
      rintro (rfl | ⟨g, rfl, h⟩ | ⟨g, rfl, h⟩)
      · refine ⟨∅, gam_mk Q.chi (by simp) (by simp), 1, by unfold PFace; rw [Finset.image_empty], ?_⟩
        unfold Kept; rw [Finset.image_empty]
      · exact ⟨_, g1, g, rfl, (hk _ g1 ⟨_, Finset.mem_insert_self _ _⟩ g).2 (Or.inl ⟨rfl, h⟩)⟩
      · exact ⟨_, g2, g, rfl, (hk _ g2 ⟨_, Finset.mem_singleton_self _⟩ g).2 (Or.inr ⟨rfl, h⟩)⟩
  let N : Finset (Finset (CPFVtx Q.B)) := hPf.toFinset ∪ hRf.toFinset
  have hN : N.card = 3 := by
    rw [Finset.card_union_of_disjoint, ← Set.ncard_eq_toFinset_card P hPf, ← Set.ncard_eq_toFinset_card R hRf, hP', hR']
    rw [Finset.disjoint_left]
    intro X hX hX'
    exact (hdis X (hPf.mem_toFinset.1 hX) X (hRf.mem_toFinset.1 hX')).1 subset_rfl
  have hmN : ∀ X, X ∈ N ↔ X ∈ P ∨ X ∈ R := fun X => by rw [Finset.mem_union, hPf.mem_toFinset, hRf.mem_toFinset]
  have hNne : ∅ ∉ N := fun h => by
    rcases (hmN _).1 h with ⟨g, h1, -⟩ | ⟨g, h1, -⟩
    · have := pface_card Q.chi true {simpleRoot i, simpleRoot i + simpleRoot j} g
      rw [← h1, Finset.card_empty] at this
      exact absurd (Finset.card_eq_zero.1 this.symm) (Finset.insert_ne_empty _ _)
    · have := pface_card Q.chi true {-simpleRoot i} g
      rw [← h1, Finset.card_empty, Finset.card_singleton] at this; exact absurd this (by norm_num)
  let L : Finset (Finset (CPFVtx Q.B)) := insert ∅ N
  have hL : ∀ X, X ∈ L ↔ X ∈ KeptF Q.chi true (Q.cs.simple i) := fun X => by rw [hset, Finset.mem_insert, hmN]
  have hanti : ∀ X ∈ N, ∀ Y ∈ N, Y ⊆ X → Y = X := fun X hX Y hY hYX => by
    rcases (hmN X).1 hX with hX' | hX' <;> rcases (hmN Y).1 hY with hY' | hY'
    · obtain ⟨g, rfl, -⟩ := hX'; obtain ⟨g', rfl, -⟩ := hY'
      exact Finset.eq_of_subset_of_card_le hYX (by rw [pface_card, pface_card])
    · exact absurd hYX (hdis X hX' Y hY').2
    · exact absurd hYX (hdis Y hY' X hX').1
    · obtain ⟨g, rfl, -⟩ := hX'; obtain ⟨g', rfl, -⟩ := hY'
      exact Finset.eq_of_subset_of_card_le hYX (by rw [pface_card, pface_card])
  have hΘL : Set.BijOn Θ (L : Set (Finset (CPFVtx Q.B))) (K : Set (Finset (AtomOf (CPFVtx Q.B)))) := by
    have : (L : Set (Finset (CPFVtx Q.B))) = KeptF Q.chi true (Q.cs.simple i) := by ext X; exact hL X
    rw [this]; exact hΘ
  have hΘo' : ∀ X ∈ L, ∀ Y ∈ L, (X ⊆ Y ↔ Θ X ⊆ Θ Y) := fun X hX Y hY => hΘo X ((hL X).1 hX) Y ((hL Y).1 hY)
  have c0 : (Θ ∅).card = 0 := by
    have h1 := atcard hΘL hΘo' (kfw_down Q F16.Refl.SR _) (Finset.mem_insert_self _ _)
    have h2 : (L.filter fun Y => Y ⊆ ∅) = {∅} := by
      ext Y; rw [Finset.mem_filter, Finset.mem_singleton, Finset.subset_empty]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_insert_self _ _, h⟩⟩
    rw [h2, Finset.card_singleton] at h1
    exact Nat.pow_right_injective le_rfl (h1.trans (pow_zero 2).symm)
  have c1 : ∀ X ∈ N, (Θ X).card = 1 := fun X hX => by
    have h1 := atcard hΘL hΘo' (kfw_down Q F16.Refl.SR _) (Finset.mem_insert_of_mem hX)
    have h2 : (L.filter fun Y => Y ⊆ X) = {∅, X} := by
      ext Y; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | h3, h4⟩
        · exact Or.inl rfl
        · exact Or.inr (hanti X hX Y h3 h4)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Finset.empty_subset _⟩
        · exact ⟨Or.inr hX, subset_rfl⟩
    rw [h2, Finset.card_pair fun h : ∅ = X => hNne (by rw [h]; exact hX)] at h1
    exact Nat.pow_right_injective le_rfl (h1.trans (pow_one 2).symm)
  have hK : K = insert (Θ ∅) (N.image Θ) := by
    ext A; rw [← Finset.image_insert, Finset.mem_image]
    exact ⟨fun hA => by obtain ⟨T, hT, rfl⟩ := hΘL.surjOn hA; exact ⟨T, hT, rfl⟩, fun ⟨T, hT, h⟩ => h ▸ hΘL.mapsTo hT⟩
  have hNi : Set.InjOn Θ N := hΘL.injOn.mono fun X hX => Finset.mem_insert_of_mem hX
  have hcN : (N.image Θ).card = 3 := by rw [Finset.card_image_of_injOn hNi, hN]
  have m1 : ∀ A ∈ N.image Θ, A.card = 1 := fun A hA => by obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hA; exact c1 X hX
  have hn : Θ ∅ ∉ N.image Θ := fun h => by have := m1 _ h; rw [c0] at this; norm_num at this
  have f0 : (K.filter fun A => A.card = 0) = {Θ ∅} := by
    rw [hK]; ext A; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => by rw [m1 A h] at h2; norm_num at h2, fun h => ⟨Or.inl h, h ▸ c0⟩⟩
  have f1 : (K.filter fun A => A.card = 1) = N.image Θ := by
    rw [hK]; ext A; rw [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => by rw [h, c0] at h2; norm_num at h2, fun h => ⟨Or.inr h, m1 A h⟩⟩
  have hle : ∀ A ∈ K, A.card ≤ 1 := fun A hA => by
    rw [hK, Finset.mem_insert] at hA
    rcases hA with rfl | hA
    · rw [c0]; norm_num
    · rw [m1 A hA]
  have hrchi : LCTRE.rchi K = 2 := by
    unfold LCTRE.rchi
    rw [hK, Finset.sum_insert hn, c0, Finset.sum_congr rfl fun A hA => by rw [m1 A hA], Finset.sum_const, hcN]; norm_num
  have hsup : K.sup Finset.card = 1 := by
    refine le_antisymm (Finset.sup_le hle) ?_
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (by rw [hcN]; norm_num : 0 < (N.image Θ).card)
    have h1 := Finset.le_sup (f := Finset.card) (show A ∈ K by rw [hK]; exact Finset.mem_insert_of_mem hA)
    rwa [m1 A hA] at h1
  have hrJ : SG2.rJ Q F16.Refl.SR (Q.cs.simple i) = 1 := by
    have h1 := (unitProof_CORR Q F16.Refl.SR (Q.cs.simple i)).2.2.2.2.1
    unfold dim at h1
    have h2 : (((Kfw Q.cs Q.chi F16.Refl.SR (Q.cs.simple i)).sup Finset.card : ℕ) : ℤ) = 1 := by exact_mod_cast hsup
    omega
  refine ⟨hrJ, by rw [f0, Finset.card_singleton], by rw [f1, hcN], hle, ?_⟩
  change LTJ.sg (SG2.rJ Q F16.Refl.SR (Q.cs.simple i) - 1) * ((LCTRE.rchi K : ℤ) : ℚ) = 2
  rw [hrJ, hrchi]; unfold LTJ.sg; norm_num

end REM3

namespace REM3

open F26 F26.Glue
open scoped Classical

/-- An irreducible finite Coxeter system has exactly two colourings, and the two are swapped. -/
def UNIT_COLOUR : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    {c : B → Bool | ∀ i j, (coxeterGraph M).Adj i j → c i ≠ c j}.ncard = 2 ∧
    (∀ c : B → Bool, (∀ i j, (coxeterGraph M).Adj i j → c i ≠ c j) → ∃ χ : Bicolouring cs, χ.colour = c) ∧
    (∀ (χ : Bicolouring cs) (i j : B), (coxeterGraph M).Adj i j → χ.colour i ≠ χ.colour j) ∧
    ∀ χ χ' : Bicolouring cs, χ'.colour = χ.colour ∨ χ'.colour = fun i => !χ.colour i

/-- The support of a root is connected. -/
def UNIT_SUPP : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), ∀ β ∈ roots cs,
    ((coxeterGraph M).induce (β.support : Set B)).Connected

/-- The generic points of `Fix(w)` are all points outside finitely many proper subspaces, and there is one. -/
def UNIT_GEN : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
    ∃ L : Finset (Submodule ℝ (B →₀ ℝ)), (∀ H ∈ L, H < LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)) ∧
      (∀ p ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1), (∀ H ∈ L, p ∉ H) →
        ∀ β ∈ roots cs, E1.formP M β p = 0 → ∀ x : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w x = x → E1.formP M β x = 0) ∧
      ∃ p ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1), ∀ H ∈ L, p ∉ H

/-- A simple label `-α_j` in the carrier of `y` makes every root whose wall contains `y` orthogonal to `ω_j`. -/
def UNIT_HADD : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)), G4.IsCarrier χ e y S → ∀ k : B, -simpleRoot k ∈ S → ∀ γ ∈ G5.Ro χ e y, E1.formP M γ (TWM.fundW M k) = 0 ∧ γ k = 0

/-- The chart cone of a new face, and the representative of a cell. -/
def UNIT_BS : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ (χ : Bicolouring cs) (e : Bool) (u g g' : W) (S : Finset (B →₀ ℝ)), (∀ b ∈ S, E3A.Flab (Glue.toF16 χ) e b ∈ S) → R0B.IsRealised χ e u g S →
      (∀ b ∈ S, CoxeterSystem.geometricRepresentation cs (g⁻¹ * g') (E1.lamP (Glue.toF16 χ) e b) = E1.lamP (Glue.toF16 χ) e b) → R0B.IsRealised χ e u g' S) ∧
    (IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ), R0.IsBlockVec χ e q →
      ∀ u : W, R0B.IsElliptic cs q u → ∀ S : Finset (B →₀ ℝ), R0.IsFree χ e S → ∀ g ∈ R0B.Stab cs q, R0B.IsRealised χ e u g S →
      ∃ C : Set (B →₀ ℝ), R6.IsChartCone χ e q u C ∧ R6.Cell χ e g S ⊆ C ∧ (∀ y ∈ R6.CellInt χ e g S, R6.FaceAt cs q y = C) ∧
        ∀ C' : Set (B →₀ ℝ), ∀ z ∈ R0.VQ cs q, R6.FaceAt cs q z = C' → z ∈ R6.CellInt χ e g S → C' = C)

theorem adj_iff {B : Type} (M : CoxeterMatrix B) (i j : B) : (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  unfold coxeterGraph
  rw [SimpleGraph.fromRel_adj, M.symmetric j i, or_self]

theorem col_adj {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j := fun hc => by
  obtain ⟨h1, h2⟩ := (adj_iff M i j).1 h
  have h3 := χ.comm i j hc
  have h4 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [pow_two, mul_assoc, ← mul_assoc (cs.simple j), ← h3.eq, mul_assoc (cs.simple i) (cs.simple j), cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
  have h5 : orderOf (cs.simple i * cs.simple j) = M i j := F16.Glue.orderOf_simple_mul_simple cs i j
  have h6 := h5 ▸ orderOf_dvd_of_pow_eq_one h4
  rcases (Nat.dvd_prime Nat.prime_two).1 h6 with h | h
  · exact h1 (M.off_diagonal i j |>.mtr h)
  · exact h2 h

theorem col_two {B : Type} {G : SimpleGraph B} (hG : G.Connected) {c d : B → Bool} (hc : ∀ i j, G.Adj i j → c i ≠ c j) (hd : ∀ i j, G.Adj i j → d i ≠ d j) :
    d = c ∨ d = fun i => !c i := by
  obtain ⟨r⟩ := hG.nonempty
  have key : ∀ i j, G.Adj i j → (d i = c i ↔ d j = c j) := fun i j h => by
    have h1 := hc i j h; have h2 := hd i j h
    revert h1 h2; cases c i <;> cases c j <;> cases d i <;> cases d j <;> simp
  have h : ∀ i, (d r = c r ↔ d i = c i) := fun i => by
    obtain ⟨p⟩ := hG.preconnected r i
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (key _ _ h).trans ih
  by_cases h0 : d r = c r
  · exact Or.inl (funext fun i => (h i).1 h0)
  · refine Or.inr (funext fun i => ?_)
    have h1 := fun h' => h0 ((h i).2 h')
    revert h1; cases c i <;> cases d i <;> simp

theorem unitProof_COLOUR : UNIT_COLOUR := by
  intro B W _ M _ _ cs hirr
  have hG : (coxeterGraph M).Connected := hirr.2
  have hac : (coxeterGraph M).IsAcyclic := F16.Glue.coxeterGraph_isAcyclic cs
  obtain ⟨C⟩ := hac.colorable_two
  let c : B → Bool := fun i => decide (C i = 0)
  have hc : ∀ i j, (coxeterGraph M).Adj i j → c i ≠ c j := fun i j h => by
    have h1 := C.valid h
    have h2 : ∀ a b : Fin 2, a ≠ b → decide (a = 0) ≠ decide (b = 0) := by decide
    exact h2 _ _ h1
  obtain ⟨r⟩ := hG.nonempty
  refine ⟨?_, fun d hd => ⟨⟨d, fun i j hij => ?_⟩, rfl⟩, fun χ i j h => col_adj χ h, fun χ χ' => col_two hG (fun i j h => col_adj χ h) fun i j h => col_adj χ' h⟩
  · have : {c : B → Bool | ∀ i j, (coxeterGraph M).Adj i j → c i ≠ c j} = {c, fun i => !c i} := by
      ext d
      refine ⟨fun hd => col_two hG hc hd, ?_⟩
      rintro (rfl | h)
      · exact hc
      · rw [Set.mem_singleton_iff.1 h]
        intro i j hij h'
        exact hc i j hij (Bool.not_inj h')
    rw [this, Set.ncard_pair]
    intro h
    have := congrFun h r
    revert this; cases c r <;> simp
  · by_cases h : i = j
    · rw [h]
    · have h2 : M i j = 2 := by
        by_contra h2
        exact hd i j ((adj_iff M i j).2 ⟨h, h2⟩) hij
      have h3 := cs.simple_mul_simple_pow i j
      rw [h2, pow_two] at h3
      have h4 := eq_inv_of_mul_eq_one_left h3
      rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h4
      exact h4

theorem unitProof_SUPP : UNIT_SUPP := by
  intro B W _ M _ _ cs β hβ
  obtain ⟨w, i, rfl⟩ := hβ
  exact F29.Glue.supp_connected cs w i

theorem unitProof_GEN : UNIT_GEN := by
  intro B W _ M _ _ cs w
  let K := LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)
  let P : (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) := fun β => LinearMap.ker (CoxeterMatrix.geometricForm M β)
  have hP : ∀ β x, x ∈ P β ↔ E1.formP M β x = 0 := fun β x => by
    change CoxeterMatrix.geometricForm M β x = 0 ↔ 2 * CoxeterMatrix.geometricForm M β x = 0
    constructor <;> intro h <;> linarith
  have hKm : ∀ x, x ∈ K ↔ CoxeterSystem.geometricRepresentation cs w x = x := fun x => by
    change (CoxeterSystem.geometricRepresentation cs w - 1) x = 0 ↔ _
    rw [LinearMap.sub_apply, sub_eq_zero]; rfl
  have hfin : (roots cs).Finite := by
    have : roots cs = Set.range fun x : W × B => CoxeterSystem.geometricRepresentation cs x.1 (simpleRoot x.2) := by
      ext β; constructor
      · rintro ⟨w, i, h⟩; exact ⟨(w, i), h⟩
      · rintro ⟨⟨w, i⟩, h⟩; exact ⟨w, i, h⟩
    rw [this]; exact Set.finite_range _
  let R : Finset (B →₀ ℝ) := hfin.toFinset.filter fun β => ¬ K ≤ P β
  have hlt : ∀ β ∈ R, K ⊓ P β < K := fun β hβ => lt_of_le_of_ne inf_le_left fun h => (Finset.mem_filter.1 hβ).2 (inf_eq_left.1 h)
  refine ⟨R.image fun β => K ⊓ P β, fun H hH => ?_, fun p hp hpL β hβ h0 x hx => ?_, ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hH; exact hlt β hβ
  · by_contra h
    refine hpL (K ⊓ P β) (Finset.mem_image.2 ⟨β, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hβ, fun hle => h ((hP β x).1 (hle ((hKm x).2 hx)))⟩, rfl⟩) ⟨hp, (hP β p).2 h0⟩
  · have h1 := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := K) (s := R.image fun β => (P β).comap K.subtype) fun h => by
      obtain ⟨β, hβ, h2⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hβ).2 fun x hx => by
        have h3 : (⟨x, hx⟩ : K) ∈ (P β).comap K.subtype := by rw [h2]; trivial
        exact h3
    obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).1 h1
    refine ⟨p, p.2, fun H hH hpH => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hH
    refine hp (Set.mem_iUnion₂.2 ⟨(P β).comap K.subtype, Finset.mem_image.2 ⟨β, hβ, rfl⟩, hpH.2⟩)

theorem unitProof_HADD : UNIT_HADD := by
  intro B W _ M _ _ cs χ e y S hS k hk γ hγ
  rw [(unitProof_WALLS B W M cs χ e).2.2.2.2.1 y S hS] at hγ
  have h1 := hγ.2 _ hk
  rw [HXE1Aux.fsymm, HXE1Aux.lamPair, Finset.sum_eq_single k] at h1
  · have h2 : (simpleRoot k : B →₀ ℝ) k = 1 := Finsupp.single_eq_same
    have h3 : γ k = 0 := by
      rw [Finsupp.neg_apply, show (simpleRoot k : B →₀ ℝ) k = 1 from h2] at h1
      split_ifs at h1 <;> linarith
    exact ⟨by rw [HXE1Aux.fsymm, HXE1Aux.weight_pair cs]; exact h3, h3⟩
  · intro j _ hj
    have h2 : (simpleRoot k : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hj
    rw [Finsupp.neg_apply, show (simpleRoot k : B →₀ ℝ) j = 0 from h2]; simp
  · intro h; exact absurd (Finset.mem_univ k) h

theorem faceAt_mem {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (q y z : B →₀ ℝ) :
    z ∈ R6.FaceAt cs q y ↔ z ∈ R0.VQ cs q ∧ ∀ γ ∈ R0.PhiQ cs q, (E1.formP M γ y = 0 → E1.formP M γ z = 0) ∧ (0 < E1.formP M γ y → 0 ≤ E1.formP M γ z) ∧ (E1.formP M γ y < 0 → E1.formP M γ z ≤ 0) := by
  unfold R6.FaceAt R5.FanFaceOf
  simp only [Set.mem_setOf_eq, sign_eq_zero_iff, sign_eq_one_iff, sign_eq_neg_one_iff]

theorem faceAt_eq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) {q y z : B →₀ ℝ}
    (h1 : z ∈ R6.FaceAt cs q y) (h2 : y ∈ R6.FaceAt cs q z) : R6.FaceAt cs q y = R6.FaceAt cs q z := by
  have h1 := ((faceAt_mem cs q y z).1 h1).2
  have h2 := ((faceAt_mem cs q z y).1 h2).2
  ext x
  rw [faceAt_mem, faceAt_mem]
  refine and_congr Iff.rfl (forall₂_congr fun γ hγ => ?_)
  obtain ⟨a1, a2, a3⟩ := h1 γ hγ
  obtain ⟨b1, b2, b3⟩ := h2 γ hγ
  rcases lt_trichotomy (E1.formP M γ y) 0 with h | h | h
  · have hz : E1.formP M γ z < 0 := lt_of_le_of_ne (a3 h) fun h' => h.ne (b1 h')
    simp [h, hz, h.ne, hz.ne, h.le.not_gt, hz.le.not_gt]
  · simp [h, a1 h]
  · have hz : 0 < E1.formP M γ z := lt_of_le_of_ne (a2 h) fun h' => h.ne' (b1 h'.symm)
    simp [h, hz, h.ne', hz.ne', h.le.not_gt, hz.le.not_gt]

theorem unitProof_BS : UNIT_BS := by
  intro B W _ M _ _ cs
  refine ⟨fun χ e u g g' S hF hr hfix b hb => ?_, fun hirr hB χ e q hq u hu S hS g hg hr => ?_⟩
  · have h1 := hr b hb
    have hinv : ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs (g⁻¹ * g')⁻¹ (E1.lamP (Glue.toF16 χ) e b) = E1.lamP (Glue.toF16 χ) e b := fun b hb => by
      conv_lhs => rw [← hfix b hb]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have h2 : R0B.conj u g' = (g⁻¹ * g')⁻¹ * R0B.conj u g * (g⁻¹ * g') := by unfold R0B.conj; group
    rw [h2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have h3 := hfix b hb
    rw [h3, h1, map_neg, hinv _ (hF b hb)]
  · have R := fun y hy => R6.unitProof_R6 B W M cs hirr hB χ e q hq u hu S hS g hg hr y hy
    let y₀ : B →₀ ℝ := ∑ o ∈ R3.atoms χ e S, (1 : ℝ) • CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e o)
    have h0 : y₀ ∈ R6.CellInt χ e g S := ⟨fun _ => 1, fun _ _ => one_pos, rfl⟩
    have hsub : R6.CellInt χ e g S ⊆ R6.Cell χ e g S := fun y ⟨k, hk, h⟩ => ⟨k, fun o ho => (hk o ho).le, h⟩
    have hall : ∀ y ∈ R6.CellInt χ e g S, R6.FaceAt cs q y = R6.FaceAt cs q y₀ := fun y hy =>
      faceAt_eq cs ((R y hy).2.2.2.2.1 (hsub h0)) ((R y₀ h0).2.2.2.2.1 (hsub hy))
    exact ⟨R6.FaceAt cs q y₀, (R y₀ h0).2.2.2.1, (R y₀ h0).2.2.2.2.1, hall, fun C' z _ hz hzc => by rw [← hz, hall z hzc]⟩

end REM3

namespace REM3

open F26
open scoped Classical

/-- The numbers `a + b√2` with whole `a`, `b`: a ring in which the coordinates of the roots of `B₂`, `A₃`, `B₃` and `D₄` lie. -/
abbrev Z2 : Type := Zsqrtd 2

/-- The real number of `a + b√2`. -/
noncomputable def ev : Z2 →+* ℝ := Zsqrtd.lift ⟨√2, by push_cast; exact Real.mul_self_sqrt (by norm_num)⟩

/-- The vector with the coordinates `x` in the simple roots, the nodes numbered by `ν`. -/
noncomputable def vec {B : Type} [Fintype B] {n : ℕ} (ν : B ≃ Fin n) (x : Fin n → Z2) : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun b => ev (x (ν b))

/-- The inner products of the simple roots are the entries of `C`. -/
def IsCart {B : Type} [Fintype B] (M : CoxeterMatrix B) {n : ℕ} (ν : B ≃ Fin n) (C : Fin n → Fin n → Z2) : Prop :=
  ∀ k l, E1.formP M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm l)) = ev (C k l)

theorem ev_val (x : Z2) : ev x = x.re + x.im * √2 := by
  unfold ev; rw [Zsqrtd.lift_apply_apply]

theorem ev_inj : Function.Injective ev := Zsqrtd.lift_injective _ (by
  intro n h
  have h1 : (n.natAbs * n.natAbs : ℕ) = 2 := by zify; rw [← abs_mul_abs_self n] at h; simpa [Int.natCast_natAbs] using h.symm
  have h2 : n.natAbs ≤ 1 := by by_contra h; push Not at h; nlinarith
  interval_cases h3 : n.natAbs <;> omega)

theorem ev_zero {x : Z2} : ev x = 0 ↔ x = 0 := ⟨fun h => ev_inj (h.trans (map_zero ev).symm), fun h => by rw [h, map_zero]⟩

/-- A simple test for a number to be at least `0`. -/
def nn (x : Z2) : Prop := 0 ≤ x.re ∧ 0 ≤ x.im
instance (x : Z2) : Decidable (nn x) := by unfold nn; infer_instance

theorem ev_nn {x : Z2} (h : nn x) : 0 ≤ ev x := by
  rw [ev_val]
  have h1 : (0 : ℝ) ≤ x.re := by exact_mod_cast h.1
  have h2 : (0 : ℝ) ≤ x.im := by exact_mod_cast h.2
  positivity

section Frame
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}

theorem vec_at (x : Fin n → Z2) (k : Fin n) : vec ν x (ν.symm k) = ev (x k) := by
  change ev (x (ν (ν.symm k))) = _; rw [ν.apply_symm_apply]

theorem vec_inj : Function.Injective (vec ν) := fun x y h => funext fun k => ev_inj (by rw [← vec_at (ν := ν), h, vec_at])

theorem vext {x y : B →₀ ℝ} (h : ∀ k, x (ν.symm k) = y (ν.symm k)) : x = y := by
  ext b; have := h (ν b); rwa [ν.symm_apply_apply] at this

/-- The coordinates of the simple root of the node `k`. -/
def sr (k : Fin n) : Fin n → Z2 := fun m => if m = k then 1 else 0

theorem sr_at (k m : Fin n) : (simpleRoot (ν.symm k) : B →₀ ℝ) (ν.symm m) = if m = k then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact Finsupp.single_eq_same
  · exact Finsupp.single_eq_of_ne fun h' => h (ν.symm.injective h')

theorem vec_sr (k : Fin n) : vec ν (sr k) = simpleRoot (ν.symm k) := vext (ν := ν) fun m => by
  rw [vec_at, sr_at]; unfold sr; split_ifs <;> simp

theorem vec_neg (x : Fin n → Z2) : vec ν (-x) = -vec ν x := vext (ν := ν) fun m => by
  rw [vec_at, Finsupp.neg_apply, vec_at, Pi.neg_apply, map_neg]

theorem vec_zero : vec ν 0 = 0 := vext (ν := ν) fun m => by rw [vec_at]; simp

theorem vec_eq (x : Fin n → Z2) : vec ν x = ∑ k, ev (x k) • (simpleRoot (ν.symm k) : B →₀ ℝ) := vext (ν := ν) fun m => by
  rw [vec_at, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
  · rw [Finsupp.smul_apply, sr_at]; simp
  · intro k _ hk; rw [Finsupp.smul_apply, sr_at]; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- The pairing of two vectors in coordinates. -/
def dt (C : Fin n → Fin n → Z2) (x y : Fin n → Z2) : Z2 := ∑ k, x k * ∑ l, C k l * y l

theorem fsum {ι : Type} (s : Finset ι) (f : ι → B →₀ ℝ) (y : B →₀ ℝ) : E1.formP M (∑ k ∈ s, f k) y = ∑ k ∈ s, E1.formP M (f k) y := by
  unfold E1.formP; rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]

theorem fsumR {ι : Type} (s : Finset ι) (f : ι → B →₀ ℝ) (y : B →₀ ℝ) : E1.formP M y (∑ k ∈ s, f k) = ∑ k ∈ s, E1.formP M y (f k) := by
  unfold E1.formP; rw [map_sum, Finset.mul_sum]

theorem f_vec (x : Fin n → Z2) (y : B →₀ ℝ) : E1.formP M (vec ν x) y = ∑ k, ev (x k) * E1.formP M (simpleRoot (ν.symm k)) y := by
  rw [vec_eq, fsum]; exact Finset.sum_congr rfl fun k _ => fsmul _ _ _

theorem f_sv {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) (k : Fin n) (x : Fin n → Z2) : E1.formP M (simpleRoot (ν.symm k)) (vec ν x) = ev (∑ l, C k l * x l) := by
  rw [vec_eq, fsumR, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fsmulr, hC, map_mul, mul_comm]

theorem f_vv {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) (x y : Fin n → Z2) : E1.formP M (vec ν x) (vec ν y) = ev (dt C x y) := by
  rw [f_vec]; unfold dt; rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [f_sv hC, map_mul]

/-- The reflection of the node `k` in coordinates. -/
def rf (C : Fin n → Fin n → Z2) (k : Fin n) (x : Fin n → Z2) : Fin n → Z2 := fun m => if m = k then x m - ∑ l, C k l * x l else x m

theorem rep_vec {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) (k : Fin n) (x : Fin n → Z2) :
    CoxeterSystem.geometricRepresentation cs (cs.simple (ν.symm k)) (vec ν x) = vec ν (rf C k x) := by
  rw [refl_s, f_sv hC]
  refine vext (ν := ν) fun m => ?_
  rw [Finsupp.sub_apply, Finsupp.smul_apply, vec_at, vec_at, sr_at]; unfold rf
  split_ifs with h
  · rw [map_sub, smul_eq_mul, mul_one]
  · rw [smul_eq_mul, mul_zero, sub_zero]

/-- The list `P` holds the positive roots in coordinates: a test by finitely many exact computations. -/
def IsList (C : Fin n → Fin n → Z2) {N : ℕ} (P : Fin N → Fin n → Z2) : Prop :=
  (∀ k, ∃ i, P i = sr k) ∧ (∀ i, (∃ k, P i = sr k) ∨ ∃ j, j < i ∧ ∃ k, P i = rf C k (P j)) ∧ (∀ i k, (∃ j, rf C k (P i) = P j) ∨ P i = sr k) ∧ ∀ i k, nn (P i k)

instance (C : Fin n → Fin n → Z2) {N : ℕ} (P : Fin N → Fin n → Z2) : Decidable (IsList C P) := by unfold IsList; infer_instance

theorem rf_sr {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) (k : Fin n) : rf C k (sr k) = -sr k := by
  have h : ∑ l, C k l * sr k l = 2 := ev_inj (by rw [← f_sv hC k (sr k), vec_sr, f_self]; exact (map_ofNat ev 2).symm)
  funext m; unfold rf; rw [h, Pi.neg_apply]; unfold sr
  split_ifs <;> ring

theorem rf_neg (C : Fin n → Fin n → Z2) (k : Fin n) (x : Fin n → Z2) : rf C k (-x) = -rf C k x := by
  funext m; unfold rf; simp only [Pi.neg_apply]
  have : ∑ l, C k l * -x l = -∑ l, C k l * x l := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]; split_ifs <;> ring

theorem root_iff {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {N : ℕ} {P : Fin N → Fin n → Z2} (hP : IsList C P) (γ : B →₀ ℝ) :
    γ ∈ roots cs ↔ ∃ i, γ = vec ν (P i) ∨ γ = -vec ν (P i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have hr : ∀ m : ℕ, ∀ i : Fin N, i.val = m → vec ν (P i) ∈ roots cs := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      rcases h2 i with ⟨k, hk⟩ | ⟨j, hj, k, hk⟩
      · rw [hk, vec_sr]; exact ⟨1, _, by rw [map_one]; rfl⟩
      · obtain ⟨w, l, hw⟩ := ih j.val (hi ▸ hj) j rfl
        rw [hk, ← rep_vec (cs := cs) hC, ← hw]
        exact ⟨cs.simple (ν.symm k) * w, l, by rw [map_mul]; rfl⟩
  constructor
  · rintro ⟨w, l, rfl⟩
    induction w using cs.simple_induction_left with
    | one =>
      obtain ⟨i, hi⟩ := h1 (ν l)
      refine ⟨i, Or.inl ?_⟩
      rw [hi, vec_sr, ν.symm_apply_apply, map_one]; rfl
    | mul_simple_left w k ih =>
      obtain ⟨k, rfl⟩ := ν.symm.surjective k
      obtain ⟨i, hi⟩ := ih
      have h5 : ∀ z, CoxeterSystem.geometricRepresentation cs (cs.simple (ν.symm k) * w) z = CoxeterSystem.geometricRepresentation cs (cs.simple (ν.symm k)) (CoxeterSystem.geometricRepresentation cs w z) := fun z => by rw [map_mul]; rfl
      rw [h5]
      rcases h3 i k with ⟨j, hj⟩ | hj
      · refine ⟨j, ?_⟩
        rcases hi with hi | hi <;> rw [hi]
        · left; rw [rep_vec hC, hj]
        · right; rw [map_neg, rep_vec hC, hj]
      · refine ⟨i, ?_⟩
        rcases hi with hi | hi <;> rw [hi]
        · right; rw [rep_vec hC, hj, rf_sr hC, vec_neg]
        · left; rw [map_neg, rep_vec hC, hj, rf_sr hC, vec_neg, neg_neg]
  · rintro ⟨i, rfl | rfl⟩
    · exact hr _ i rfl
    · exact (Glue.neg_mem_roots_iff cs _).2 (hr _ i rfl)

theorem pos_iff {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {N : ℕ} {P : Fin N → Fin n → Z2} (hP : IsList C P) (γ : B →₀ ℝ) :
    γ ∈ positiveRoots cs ↔ ∃ i, γ = vec ν (P i) := by
  have h0 : ∀ i, vec ν (P i) ∈ positiveRoots cs := fun i => ⟨(root_iff hC hP _).2 ⟨i, Or.inl rfl⟩, fun b => ev_nn (hP.2.2.2 i (ν b))⟩
  constructor
  · intro h
    obtain ⟨i, h1 | h1⟩ := (root_iff hC hP γ).1 h.1
    · exact ⟨i, h1⟩
    · exact absurd (by rw [h1, neg_neg]; exact h0 i) (not_pos_neg h)
  · rintro ⟨i, rfl⟩; exact h0 i

/-- The product of the reflections of one class in coordinates. -/
def pf (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (b : Bool) (x : Fin n → Z2) : Fin n → Z2 := fun m => if c m = b then x m - ∑ l, C m l * x l else x m

/-- The map `F` for the class `e` in coordinates. -/
def fR (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (e : Bool) (x : Fin n → Z2) : Fin n → Z2 := if ∃ k, c k = e ∧ x = -sr k then x else pf C c (!e) x

/-- The colours of the nodes are given by `c`. -/
def IsCol (χ : Bicolouring cs) (ν : B ≃ Fin n) (c : Fin n → Bool) : Prop := ∀ k, χ.colour (ν.symm k) = c k

theorem prod_vec {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {χ : Bicolouring cs} {c : Fin n → Bool} (hc : IsCol χ ν c) (b : Bool) (x : Fin n → Z2) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) (vec ν x) = vec ν (pf C c b x) := by
  rw [Glue.prod_apply]
  refine vext (ν := ν) fun m => ?_
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, vec_at, vec_at]; unfold pf
  split_ifs with h
  · rw [Finset.sum_eq_single (ν.symm m)]
    · have h1 : 2 * CoxeterMatrix.geometricForm M (simpleRoot (ν.symm m)) (vec ν x) = ev (∑ l, C m l * x l) := f_sv hC m x
      rw [Finsupp.smul_apply, h1, sr_at, map_sub]; simp
    · intro k _ hk
      have : (simpleRoot k : B →₀ ℝ) (ν.symm m) = 0 := Finsupp.single_eq_of_ne (Ne.symm hk)
      rw [Finsupp.smul_apply, this, smul_zero]
    · intro h'; exact absurd ((Finset.mem_filter (p := fun i => χ.colour i = b)).2 ⟨Finset.mem_univ (ν.symm m), (hc m).trans h⟩) h'
  · rw [Finset.sum_eq_zero, sub_zero]
    intro k hk
    have : (simpleRoot k : B →₀ ℝ) (ν.symm m) = 0 := Finsupp.single_eq_of_ne fun h' => h (by rw [← hc m, h']; exact (Finset.mem_filter.1 hk).2)
    rw [Finsupp.smul_apply, this, smul_zero]

theorem vneg_iff (x : Fin n → Z2) (k : Fin n) : vec ν x = -simpleRoot (ν.symm k) ↔ x = -sr k := by
  rw [← vec_sr, ← vec_neg]; exact vec_inj.eq_iff

theorem flab_vec {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {χ : Bicolouring cs} {c : Fin n → Bool} (hc : IsCol χ ν c) (e : Bool) (x : Fin n → Z2) :
    E3A.Flab (Glue.toF16 χ) e (vec ν x) = vec ν (fR C c e x) := by
  have key : (∃ j : B, (Glue.toF16 χ).colour j = e ∧ vec ν x = -F16.simpleRoot j) ↔ ∃ k, c k = e ∧ x = -sr k := by
    constructor
    · rintro ⟨j, h1, h2⟩
      obtain ⟨k, rfl⟩ := ν.symm.surjective j
      exact ⟨k, (hc k).symm.trans h1, (vneg_iff x k).1 h2⟩
    · rintro ⟨k, h1, h2⟩; exact ⟨ν.symm k, (hc k).trans h1, (vneg_iff x k).2 h2⟩
  unfold E3A.Flab fR
  by_cases h : ∃ k, c k = e ∧ x = -sr k
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt key.1 h), ite_eq_right h]; exact prod_vec hC hc (!e) x

/-- The labels in coordinates: the list `P` and the negative simple roots. -/
def IsLb {N : ℕ} (P : Fin N → Fin n → Z2) (x : Fin n → Z2) : Prop := (∃ i, x = P i) ∨ ∃ k, x = -sr k

theorem lb_iff {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {N : ℕ} {P : Fin N → Fin n → Z2} (hP : IsList C P) (b : B →₀ ℝ) :
    b ∈ F16.aPos cs ↔ ∃ x, IsLb P x ∧ b = vec ν x := by
  rw [show b ∈ F16.aPos cs ↔ b ∈ positiveRoots cs ∨ ∃ i, b = -F16.simpleRoot i from F16.CpfApi.mem_aPos cs b, pos_iff hC hP]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
    · obtain ⟨k, rfl⟩ := ν.symm.surjective j
      exact ⟨-sr k, Or.inr ⟨k, rfl⟩, ((vneg_iff _ k).2 rfl).symm⟩
  · rintro ⟨x, ⟨i, rfl⟩ | ⟨k, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨ν.symm k, (vneg_iff _ k).2 rfl⟩

/-- Compatibility by turning: apply `F` and `F'` in turn until one of the two labels is a negative simple root. -/
def cp (C : Fin n → Fin n → Z2) (c : Fin n → Bool) : ℕ → Bool → (Fin n → Z2) → (Fin n → Z2) → Option Bool
  | 0, _, _, _ => none
  | m + 1, e, x, y => match (List.finRange n).find? (fun k => decide (x = -sr k)) with
    | some k => some (decide (y k = 0))
    | none => match (List.finRange n).find? (fun k => decide (y = -sr k)) with
      | some k => some (decide (x k = 0))
      | none => cp C c m (!e) (fR C c e x) (fR C c e y)

theorem cp_spec {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {χ : Bicolouring cs} {c : Fin n → Bool} (hc : IsCol χ ν c) (m : ℕ) :
    ∀ (e : Bool) (x y : Fin n → Z2), vec ν x ∈ F16.aPos cs → vec ν y ∈ F16.aPos cs → x ≠ y → ∀ b, cp C c m e x y = some b →
      (F16.Compat (Glue.toF16 χ) (vec ν x) (vec ν y) ↔ b = true) := by
  induction m with
  | zero => intro e x y _ _ _ b h; exact absurd h (by unfold cp; simp)
  | succ m ih =>
    intro e x y hx hy hxy b h
    obtain ⟨⟨hsy, hF1, hF2, hng⟩, -⟩ := E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e
    have hne : vec ν x ≠ vec ν y := fun h => hxy (vec_inj h)
    unfold cp at h
    split at h
    · rename_i k hk
      have hk : x = -sr k := by simpa using List.find?_some hk
      have ex : vec ν x = -F16.simpleRoot (ν.symm k) := (vneg_iff (ν := ν) x k).2 hk
      have h1 := hng (ν.symm k) (vec ν y) hy (by rw [← ex]; exact hne.symm)
      rw [← ex, vec_at, ev_zero] at h1
      refine h1.trans ?_; rw [← Option.some.inj h]; simp
    · split at h
      · rename_i k hk
        have hk : y = -sr k := by simpa using List.find?_some hk
        have ey : vec ν y = -F16.simpleRoot (ν.symm k) := (vneg_iff (ν := ν) y k).2 hk
        have h1 := hng (ν.symm k) (vec ν x) hx (by rw [← ey]; exact hne)
        rw [← ey, vec_at, ev_zero] at h1
        refine (hsy _ hx _ hy hne).trans (h1.trans ?_); rw [← Option.some.inj h]; simp
      · have h2 := fun x hx => (HXR3Aux.F_mem_inv χ e (b := vec ν x) hx).1
        have h3 := fun x hx => (HXR3Aux.F_mem_inv χ e (b := vec ν x) hx).2
        have h4 := ih (!e) _ _ (by rw [← flab_vec hC hc]; exact h2 x hx) (by rw [← flab_vec hC hc]; exact h2 y hy) (fun h5 => hne (by
          have h6 : E3A.Flab (Glue.toF16 χ) e (vec ν x) = E3A.Flab (Glue.toF16 χ) e (vec ν y) := by rw [flab_vec hC hc, flab_vec hC hc, h5]
          rw [← h3 x hx, h6]; exact h3 y hy)) b h
        rw [← h4, ← flab_vec hC hc, ← flab_vec hC hc]
        exact (hF1 _ hx _ hy hne).symm

/-- The entry of the matrix of inner products for the Coxeter number `m`. -/
def ct : ℕ → Z2 := fun m => if m = 1 then 2 else if m = 3 then -1 else if m = 4 then ⟨0, -1⟩ else 0

omit [Finite W] [Group W] in
theorem cart_of {m : Fin n → Fin n → ℕ} (h : ∀ k l, M (ν.symm k) (ν.symm l) = m k l) (h4 : ∀ k l, m k l ∈ [1, 2, 3, 4]) : IsCart M ν fun k l => ct (m k l) := by
  intro k l
  have h1 : E1.formP M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm l)) = 2 * -Real.cos (Real.pi / M (ν.symm k) (ν.symm l)) := by
    unfold E1.formP
    exact congrArg (2 * ·) (Glue.geometricForm_simpleRoot_simpleRoot (ν.symm k) (ν.symm l))
  rw [h1, h]
  have h5 := h4 k l
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
  change _ = ev (ct (m k l))
  rcases h5 with h5 | h5 | h5 | h5 <;> rw [h5]
  · rw [show ct 1 = 2 by decide, map_ofNat]; norm_num
  · rw [show ct 2 = 0 by decide]; norm_num
  · rw [show ct 3 = -1 by decide]; push_cast; rw [Real.cos_pi_div_three]; norm_num
  · rw [show ct 4 = ⟨0, -1⟩ by decide, ev_val]; push_cast; rw [Real.cos_pi_div_four]; ring

end Frame

/-- The Coxeter matrix of `B₂`, `A₃`, `B₃`, `D₄` (branch node `1`), nodes from `0`. -/
def mB2 : Fin 2 → Fin 2 → ℕ := ![![1, 4], ![4, 1]]
def mA3 : Fin 3 → Fin 3 → ℕ := ![![1, 3, 2], ![3, 1, 3], ![2, 3, 1]]
def mB3 : Fin 3 → Fin 3 → ℕ := ![![1, 3, 2], ![3, 1, 4], ![2, 4, 1]]
def mD4 : Fin 4 → Fin 4 → ℕ := ![![1, 3, 2, 2], ![3, 1, 3, 3], ![2, 3, 1, 2], ![2, 3, 2, 1]]

def r2 : Z2 := ⟨0, 1⟩

/-- The positive roots of `B₂`, `A₃`, `B₃`, `D₄` in the coordinates of the simple roots. -/
def pB2 : Fin 4 → Fin 2 → Z2 := ![![1, 0], ![0, 1], ![1, r2], ![r2, 1]]
def pA3 : Fin 6 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1]]
def pB3 : Fin 9 → Fin 3 → Z2 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, r2], ![0, r2, 1], ![1, 1, r2], ![r2, r2, 1], ![1, 2, r2]]
def pD4 : Fin 12 → Fin 4 → Z2 := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 0, 1],
  ![0, 1, 1, 1], ![1, 1, 1, 1], ![1, 2, 1, 1]]

theorem lB2 : IsList (fun k l => ct (mB2 k l)) pB2 := by decide +kernel
theorem lA3 : IsList (fun k l => ct (mA3 k l)) pA3 := by decide +kernel
theorem lB3 : IsList (fun k l => ct (mB3 k l)) pB3 := by decide +kernel
theorem lD4 : IsList (fun k l => ct (mD4 k l)) pD4 := by decide +kernel

/-- All pairs of different labels get a value within ten turns. -/
def CpAll {n N : ℕ} (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (P : Fin N → Fin n → Z2) : Prop :=
  ∀ i j : Fin N, i ≠ j → (cp C c 10 true (P i) (P j)).isSome = true
instance {n N : ℕ} (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (P : Fin N → Fin n → Z2) : Decidable (CpAll C c P) := by unfold CpAll; infer_instance

theorem cB2 : CpAll (fun k l => ct (mB2 k l)) ![true, false] pB2 := by decide +kernel
theorem cA3 : CpAll (fun k l => ct (mA3 k l)) ![true, false, true] pA3 := by decide +kernel
theorem cB3 : CpAll (fun k l => ct (mB3 k l)) ![true, false, true] pB3 := by decide +kernel
theorem cD4 : CpAll (fun k l => ct (mD4 k l)) ![true, false, true, true] pD4 := by decide +kernel

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

section Fr2
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}

theorem nondeg (cs : CoxeterSystem M W) {x y : B →₀ ℝ} (h : ∀ z, E1.formP M z x = E1.formP M z y) : x = y := by
  ext k; have := h (TWM.fundW M k); rwa [HXE1Aux.weight_pair cs, HXE1Aux.weight_pair cs] at this

/-- Two vectors with the same pairings with the simple roots are equal. -/
theorem nondeg' (cs : CoxeterSystem M W) {x y : B →₀ ℝ} (h : ∀ k : Fin n, E1.formP M (simpleRoot (ν.symm k)) x = E1.formP M (simpleRoot (ν.symm k)) y) : x = y := by
  refine nondeg cs fun z => ?_
  have h1 : z = ∑ k, z (ν.symm k) • (simpleRoot (ν.symm k) : B →₀ ℝ) := vext (ν := ν) fun m => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · rw [Finsupp.smul_apply, sr_at]; simp
    · intro k _ hk; rw [Finsupp.smul_apply, sr_at]; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ m) h
  rw [h1, fsum, fsum]; exact Finset.sum_congr rfl fun k _ => by rw [fsmul, fsmul, h k]

theorem lamP_s (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : Fin n → Bool} (hc : IsCol χ ν c) (e : Bool) (b : B →₀ ℝ) (k : Fin n) :
    E1.formP M (simpleRoot (ν.symm k)) (E1.lamP (Glue.toF16 χ) e b) = if c k = e then b (ν.symm k) else -b (ν.symm k) := by
  rw [HXE1Aux.fsymm, HXE1Aux.lamPair, Finset.sum_eq_single (ν.symm k)]
  · have h1 : (simpleRoot (ν.symm k) : B →₀ ℝ) (ν.symm k) = 1 := Finsupp.single_eq_same
    have h2 : (Glue.toF16 χ).colour (ν.symm k) = c k := hc k
    rw [h2, h1, mul_one]
  · intro j _ hj
    have h1 : (simpleRoot (ν.symm k) : B →₀ ℝ) j = 0 := Finsupp.single_eq_of_ne hj
    rw [h1]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rep_inj (cs : CoxeterSystem M W) {g h : W} (hgh : ∀ k : Fin n, σ cs g (simpleRoot (ν.symm k)) = σ cs h (simpleRoot (ν.symm k))) : g = h := by
  refine F16.Glue.geometricRepresentation_injective cs ?_
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  have := hgh (ν b); rwa [ν.symm_apply_apply] at this

/-- The word `l` (first letter last applied) in coordinates. -/
def rfw (C : Fin n → Fin n → Z2) (l : List (Fin n)) (x : Fin n → Z2) : Fin n → Z2 := l.foldr (rf C) x

theorem word_vec {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) (l : List (Fin n)) (x : Fin n → Z2) :
    σ cs (cs.wordProd (l.map ν.symm)) (vec ν x) = vec ν (rfw C l x) := by
  induction l with
  | nil => rw [List.map_nil, cs.wordProd_nil, map_one]; rfl
  | cons k l ih => rw [List.map_cons, cs.wordProd_cons, map_mul, Module.End.mul_apply, ih, rep_vec hC]; rfl

/-- The product of the two class products `m` times in coordinates. -/
def stp2 (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (x : Fin n → Z2) : Fin n → Z2 := pf C c true (pf C c false x)

theorem ord_of {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {χ : Bicolouring cs} {c : Fin n → Bool} (hc : IsCol χ ν c) {h : ℕ} (h0 : 0 < h)
    (h1 : ∀ k, (stp2 C c)^[h] (sr k) = sr k) (h2 : ∀ m : Fin h, 0 < m.val → ∃ k, (stp2 C c)^[m] (sr k) ≠ sr k) : χ.order = h := by
  have key : ∀ m x, σ cs ((χ.prod true * χ.prod false) ^ m) (vec ν x) = vec ν ((stp2 C c)^[m] x) := fun m => by
    induction m with
    | zero => intro x; rw [pow_zero, map_one]; rfl
    | succ m ih => intro x; rw [pow_succ, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, prod_vec hC hc, prod_vec hC hc, ih]; rfl
  unfold Bicolouring.order
  refine (orderOf_eq_iff h0).2 ⟨rep_inj (ν := ν) cs fun k => ?_, fun m hm hm0 h3 => ?_⟩
  · rw [← vec_sr, key, h1, map_one]; rfl
  · obtain ⟨k, hk⟩ := h2 ⟨m, hm⟩ hm0
    refine hk (vec_inj (ν := ν) ?_)
    rw [← key]; change σ cs ((χ.prod true * χ.prod false) ^ m) _ = _; rw [h3, map_one]; rfl

/-- The inverse of an alternating word in coordinates. -/
def al (C : Fin n → Fin n → Z2) (c : Fin n → Bool) : ℕ → Bool → (Fin n → Z2) → Fin n → Z2
  | 0, _, x => x
  | k + 1, b, x => al C c k (!b) (pf C c b x)

theorem al_vec {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {χ : Bicolouring cs} {c : Fin n → Bool} (hc : IsCol χ ν c) (k : ℕ) :
    ∀ (b : Bool) (x : Fin n → Z2), σ cs (F9.altProd (χ.prod b) (χ.prod (!b)) k)⁻¹ (vec ν x) = vec ν (al C c k b x) := by
  induction k with
  | zero => intro b x; unfold F9.altProd; rw [inv_one, map_one]; rfl
  | succ k ih =>
    intro b x
    have h1 : (χ.prod b)⁻¹ = χ.prod b := inv_eq_of_mul_eq_one_left (Glue.prod_mul_self cs χ b)
    have h2 := ih (!b) (pf C c b x)
    rw [Bool.not_not] at h2
    change σ cs (χ.prod b * F9.altProd (χ.prod (!b)) (χ.prod b) k)⁻¹ _ = _
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, h1, prod_vec hC hc, h2]; rfl

theorem nonneg_iff {x : Fin n → Z2} (hx : ∀ k, nn (x k) ∨ nn (-x k)) : IsNonneg (-vec ν x) ↔ ∀ k, nn (-x k) := by
  constructor
  · intro h k
    rcases hx k with h1 | h1
    · have h2 := h (ν.symm k); rw [Finsupp.neg_apply, vec_at] at h2
      have h3 : x k = 0 := ev_zero.1 (le_antisymm (by linarith) (ev_nn h1))
      rw [h3]; decide
    · exact h1
  · intro h b; have h1 := ev_nn (h (ν b)); rw [map_neg] at h1; exact h1

/-- The root with the coordinates `x` is in the layer `s`, by coordinates. -/
def ly (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (e : Bool) (h : ℕ) (x : Fin n → Z2) (s : ℕ) : Prop :=
  1 ≤ s ∧ s ≤ h ∧ (∀ k, nn (-(al C c s (!e) x k))) ∧ ¬ ∀ k, nn (-(al C c (s - 1) (!e) x k))
instance (C : Fin n → Fin n → Z2) (c : Fin n → Bool) (e : Bool) (h : ℕ) (x : Fin n → Z2) (s : ℕ) : Decidable (ly C c e h x s) := by unfold ly; infer_instance

theorem ly_iff {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {χ : Bicolouring cs} {c : Fin n → Bool} (hc : IsCol χ ν c) (e : Bool) {h : ℕ} (ho : χ.order = h) {x : Fin n → Z2}
    (hx : vec ν x ∈ positiveRoots cs) (hs : ∀ s, s ≤ h → ∀ k, nn (al C c s (!e) x k) ∨ nn (-(al C c s (!e) x k))) (s : ℕ) : W4B.IsLayer χ e (vec ν x) s ↔ ly C c e h x s := by
  have key : ∀ s, s ≤ h → (vec ν x ∈ W4B.invSet cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) ↔ ∀ k, nn (-(al C c s (!e) x k))) := fun s hs' => by
    have h1 := al_vec (cs := cs) hC hc s (!e) x
    rw [Bool.not_not] at h1
    rw [← nonneg_iff (ν := ν) (hs s hs'), ← h1]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  unfold W4B.IsLayer ly
  rw [ho]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (key s h2).1 h3, fun h => h4 ((key (s - 1) (by omega)).2 h)⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (key s h2).2 h3, fun h => h4 ((key (s - 1) (by omega)).1 h)⟩

/-- In the plane of two adjacent nodes `a ∈ J`, `b ∈ J'` the wall of a further positive root lies on the side `(α_b, ·) ≤ 0`. -/
theorem wall_le {χ : Bicolouring cs} {e : Bool} {a b : B} (ha : χ.colour a = e) (hb : χ.colour b = !e) (hab : E1.formP M (simpleRoot a) (simpleRoot b) < 0)
    {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : γ = s • simpleRoot a + t • simpleRoot b) {y : B →₀ ℝ} (hy : y ∈ G2.Wall χ e γ) :
    E1.formP M (simpleRoot b) y ≤ 0 := by
  have hne : a ≠ b := fun h => by rw [h, hb] at ha; revert ha; cases e <;> simp
  have eaa : (simpleRoot a : B →₀ ℝ) a = 1 := Finsupp.single_eq_same
  have ebb : (simpleRoot b : B →₀ ℝ) b = 1 := Finsupp.single_eq_same
  have eab : (simpleRoot a : B →₀ ℝ) b = 0 := Finsupp.single_eq_of_ne hne.symm
  have eba : (simpleRoot b : B →₀ ℝ) a = 0 := Finsupp.single_eq_of_ne hne
  have hlin : LinearIndependent ℝ ![(simpleRoot a : B →₀ ℝ), simpleRoot b] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := DFunLike.congr_fun h a
    have h2 := DFunLike.congr_fun h b
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eaa, eba] at h1
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eab, ebb] at h2
    simp at h1 h2; exact ⟨h1, h2⟩
  let U : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ (Set.range ![(simpleRoot a : B →₀ ℝ), simpleRoot b])
  have ua : (simpleRoot a : B →₀ ℝ) ∈ U := Submodule.subset_span ⟨0, rfl⟩
  have ub : (simpleRoot b : B →₀ ℝ) ∈ U := Submodule.subset_span ⟨1, rfl⟩
  have pa := Glue.simpleRoot_mem_positiveRoots cs a
  have pb := Glue.simpleRoot_mem_positiveRoots cs b
  have hPl : G1.IsPlane (cs := cs) {γ | γ ∈ roots cs ∧ γ ∈ U} := ⟨U, by rw [finrank_span_eq_card hlin]; rfl, ⟨_, pa.1, _, pb.1, ua, ub, hlin⟩, rfl⟩
  have ba : G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} (simpleRoot a) := by by_contra h; exact simple_not_nb cs a _ (show G1.IsNonBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} (simpleRoot a) from ⟨⟨pa.1, ua⟩, pa, h⟩)
  have bb : G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} (simpleRoot b) := by by_contra h; exact simple_not_nb cs b _ (show G1.IsNonBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} (simpleRoot b) from ⟨⟨pb.1, ub⟩, pb, h⟩)
  have hab' : (simpleRoot a : B →₀ ℝ) ≠ simpleRoot b := fun h => by have := DFunLike.congr_fun h a; rw [eaa, eba] at this; exact one_ne_zero this
  have hga : (simpleRoot a : B →₀ ℝ) ≠ γ := fun h' => by have := DFunLike.congr_fun h' b; rw [h, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eab, ebb] at this; simp at this; linarith
  have hgb : (simpleRoot b : B →₀ ℝ) ≠ γ := fun h' => by have := DFunLike.congr_fun h' a; rw [h, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, eaa, eba] at this; simp at this; linarith
  have hnb : G1.IsNonBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} γ := by
    refine ⟨⟨hγ.1, by rw [h]; exact U.add_mem (U.smul_mem _ ua) (U.smul_mem _ ub)⟩, hγ, fun h' => h'.2.2 ⟨{simpleRoot a, simpleRoot b}, fun x => if x = simpleRoot a then s else t, ?_, ?_⟩⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨⟨pa.1, ua⟩, pa, hga, by dsimp only; rw [ite_eq_left rfl]; exact hs.le⟩
      · rw [Finset.mem_singleton.1 hx]; exact ⟨⟨pb.1, ub⟩, pb, hgb, by dsimp only; rw [ite_eq_right hab'.symm]; exact ht.le⟩
    · rw [Finset.sum_pair hab']; dsimp only; rw [ite_eq_left rfl, ite_eq_right hab'.symm]; exact h
  refine hy.2 _ hPl hnb _ ⟨bb, _, ba, hab', ?_⟩
  obtain ⟨-, -, h3, -, -, -, -, h8, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have h4 := h3 (simpleRoot b) (simpleRoot a)
  have h5 : E1.Eform (Glue.toF16 χ) e (simpleRoot b) (simpleRoot a) = 0 := (h8 a (simpleRoot b) ha).trans eba
  rw [h5, zero_add, HXE1Aux.fsymm] at h4
  rw [h4]; exact hab

end Fr2

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The point with the coordinates `(x, y)`: `x e₁ + y e₂`, where `α₁ = e₁ - e₂` (node `0`) and `α₂ = √2 e₂` (node `1`). -/
noncomputable def pB {B : Type} (ν : B ≃ Fin 2) (x y : ℝ) : B →₀ ℝ := x • simpleRoot (ν.symm 0) + ((x + y) / √2) • simpleRoot (ν.symm 1)

/-- The ray through `(a, b)`. -/
def ryB {B : Type} (ν : B ≃ Fin 2) (a b : ℝ) : Set (B →₀ ℝ) := {v | ∃ t : ℝ, 0 ≤ t ∧ v = pB ν (t * a) (t * b)}

/-- The six labels of `B₂` in cyclic order: `-α₂, α₁, √2 α₁ + α₂, α₁ + √2 α₂, α₂, -α₁`. -/
noncomputable def B2L {B : Type} (ν : B ≃ Fin 2) : Fin 6 → (B →₀ ℝ) :=
  ![-simpleRoot (ν.symm 1), simpleRoot (ν.symm 0), √2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1), simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1), simpleRoot (ν.symm 1),
    -simpleRoot (ν.symm 0)]

/-- Type `B₂` with `J = {1}` in coordinates (`J` the class of the colour `true`). -/
def UNIT_B2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ν : B ≃ Fin 2),
    (∀ k l, M (ν.symm k) (ν.symm l) = mB2 k l) → χ.colour (ν.symm 0) = true → χ.colour (ν.symm 1) = false →
    let a₁ : B →₀ ℝ := simpleRoot (ν.symm 0)
    let a₂ : B →₀ ℝ := simpleRoot (ν.symm 1)
    let p := pB ν
    let E := E1.Eform (Glue.toF16 χ) true
    -- the coordinates, the positive roots, the form, the walls
    ((∀ v, ∃! c : ℝ × ℝ, v = p c.1 c.2) ∧ (∀ x y x' y', E1.formP M (p x y) (p x' y') = x * x' + y * y') ∧ a₁ = p 1 (-1) ∧ a₂ = p 0 √2 ∧
      a₁ + √2 • a₂ = p 1 1 ∧ √2 • a₁ + a₂ = p √2 0 ∧ (positiveRoots cs = {a₁, a₂, a₁ + √2 • a₂, √2 • a₁ + a₂}) ∧
      E1.formP M a₁ a₂ = -√2 ∧ E a₁ a₂ = -√2 ∧ E a₂ a₁ = 0 ∧
      G2.Wall χ true a₁ = {v | ∃ x y, v = p x y ∧ x = y} ∧ G2.Wall χ true a₂ = {v | ∃ x y, v = p x y ∧ y = 0} ∧
      G2.Wall χ true (a₁ + √2 • a₂) = ryB ν 1 (-1) ∧ G2.Wall χ true (√2 • a₁ + a₂) = ryB ν 0 (-1) ∧
      Chb cs 1 = {v | ∃ x y, v = p x y ∧ 0 < y ∧ y < x}) ∧
    -- the six rays and the six cones of the cluster fan
    ((∀ b, b ∈ F16.aPos cs ↔ ∃ s, b = B2L ν s) ∧ Function.Injective (B2L ν) ∧
      (∀ s, E1.lamP (Glue.toF16 χ) true (B2L ν s) = ![p (√2 / 2) (√2 / 2), p 1 0, p (√2 / 2) (-(√2 / 2)), p 0 (-1), p (-(√2 / 2)) (-(√2 / 2)), p (-1) 0] s) ∧
      ∀ s t, s ≠ t → (F16.Compat (Glue.toF16 χ) (B2L ν s) (B2L ν t) ↔ t = s + 1 ∨ s = t + 1)) ∧
    -- the layers, and the block `q = 0`, `u = -1`
    (χ.order = 4 ∧ (∀ s, W4B.IsLayer χ true a₂ s ↔ s = 1) ∧ (∀ s, W4B.IsLayer χ true (a₁ + √2 • a₂) s ↔ s = 2) ∧ (∀ s, W4B.IsLayer χ true (√2 • a₁ + a₂) s ↔ s = 3) ∧
      (∀ s, W4B.IsLayer χ true a₁ s ↔ s = 4) ∧ R2.Dq χ true 0 = {v | ∃ x y, v = p x y ∧ 0 ≤ x ∧ x + y ≤ 0} ∧ R0.C0 χ true = ryB ν 1 (-1)) ∧
    ∃ z : W, (∀ v, σ cs z v = -v) ∧ R0.IsBlockVec χ true 0 ∧ R0B.IsElliptic cs 0 z ∧
      (∀ R, R6.IsChartCone χ true 0 z R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 ↔ R = ryB ν 1 1 ∨ R = ryB ν 1 (-1) ∨ R = ryB ν (-1) 1 ∨ R = ryB ν (-1) (-1)) ∧
      let Db : Set (B →₀ ℝ) := {v | ∃ x y, v = p x y ∧ 0 ≤ y ∧ y ≤ x}
      let D : Set (B →₀ ℝ) := {v | ∃ x y, v = p x y ∧ x ≤ y ∧ y ≤ 0}
      (∀ w : W, (D3.chartRays χ true 0 z (σ cs w '' Db)).ncard = 1) ∧
      D3.IsLChamber cs 0 z Db ∧ D3.IsLChamber cs 0 z D ∧ D = {v | -v ∈ Db} ∧
      D3.chartRays χ true 0 z D = {ryB ν (-1) (-1)} ∧ T3R.T2AB2.IsRayOf cs 0 z D (ryB ν (-1) (-1)) ∧ T3R.T2AB2.IsRayOf cs 0 z D (ryB ν (-1) 0) ∧
      ryB ν (-1) 0 ∉ D3.chartRays χ true 0 z D ∧
      T3R.T2AB2.IsDescentAt cs 0 z Db D (p (-1) (-1)) ∧ T3R.T2AB2.IsDescentAt cs 0 z Db D (p (-1) 0) ∧
      ∀ v ∈ ryB ν (-1) (-1), E1.formP M a₁ v = 0

section B2p
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {ν : B ≃ Fin 2}
variable (hm : ∀ k l, M (ν.symm k) (ν.symm l) = mB2 k l)

set_option linter.unusedSectionVars false

theorem s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem s2p : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
theorem s2d (x : ℝ) : √2 * (x / √2) = x := mul_div_cancel₀ x s2p.ne'

theorem ev2 : ev r2 = √2 := by rw [ev_val]; unfold r2; push_cast; ring

theorem pB0 (x y : ℝ) : pB ν x y (ν.symm 0) = x := by
  unfold pB; rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, sr_at, sr_at]; simp

theorem pB1 (x y : ℝ) : pB ν x y (ν.symm 1) = (x + y) / √2 := by
  unfold pB; rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, sr_at, sr_at]; simp

theorem pBinj {x y x' y' : ℝ} (h : pB ν x y = pB ν x' y') : x = x' ∧ y = y' := by
  have h0 := DFunLike.congr_fun h (ν.symm 0); have h1 := DFunLike.congr_fun h (ν.symm 1)
  rw [pB0, pB0] at h0; rw [pB1, pB1] at h1
  have h2 := congrArg (√2 * ·) h1; simp only [s2d] at h2
  exact ⟨h0, by linarith⟩

theorem pBex (v : B →₀ ℝ) : v = pB ν (v (ν.symm 0)) (√2 * v (ν.symm 1) - v (ν.symm 0)) := vext (ν := ν) fun k => by
  fin_cases k
  · exact (pB0 _ _).symm
  · refine Eq.trans ?_ (pB1 _ _).symm
    rw [add_sub_cancel, mul_div_cancel_left₀ _ s2p.ne']; rfl

theorem pBsm (t x y : ℝ) : t • pB ν x y = pB ν (t * x) (t * y) := by unfold pB; rw [smul_add, smul_smul, smul_smul]; congr 2; ring
theorem pBad (x y x' y' : ℝ) : pB ν x y + pB ν x' y' = pB ν (x + x') (y + y') := by unfold pB; rw [show (x + x' + (y + y')) / √2 = (x + y) / √2 + (x' + y') / √2 by ring]; module
theorem pBng (x y : ℝ) : -pB ν x y = pB ν (-x) (-y) := by have := pBsm (ν := ν) (-1) x y; rw [neg_one_smul] at this; rw [this]; congr 1 <;> ring

theorem pBvec (x : Fin 2 → Z2) : vec ν x = pB ν (ev (x 0)) (√2 * ev (x 1) - ev (x 0)) := by
  have := pBex (ν := ν) (vec ν x); rwa [vec_at, vec_at] at this

include hm
theorem cB : IsCart M ν fun k l => ct (mB2 k l) := cart_of hm (by decide)

theorem fB0 (x y : ℝ) : E1.formP M (simpleRoot (ν.symm 0)) (pB ν x y) = x - y := by
  unfold pB; rw [faddr, fsmulr, fsmulr, cB hm, cB hm]
  change x * ev (ct (mB2 0 0)) + (x + y) / √2 * ev (ct (mB2 0 1)) = _
  rw [show ct (mB2 0 0) = 2 by decide, show ct (mB2 0 1) = ⟨0, -1⟩ by decide, ev_val ⟨0, -1⟩, map_ofNat]; push_cast
  have := s2d (x + y); linear_combination -this

theorem fB1 (x y : ℝ) : E1.formP M (simpleRoot (ν.symm 1)) (pB ν x y) = √2 * y := by
  unfold pB; rw [faddr, fsmulr, fsmulr, cB hm, cB hm]
  change x * ev (ct (mB2 1 0)) + (x + y) / √2 * ev (ct (mB2 1 1)) = _
  rw [show ct (mB2 1 1) = 2 by decide, show ct (mB2 1 0) = ⟨0, -1⟩ by decide, ev_val ⟨0, -1⟩, map_ofNat]; push_cast
  have h1 : (x + y) / √2 * 2 = √2 * (x + y) := by rw [div_mul_eq_mul_div, div_eq_iff s2p.ne', mul_right_comm, s2]; ring
  rw [h1]; ring

theorem fBp (x y x' y' : ℝ) : E1.formP M (pB ν x y) (pB ν x' y') = x * x' + y * y' := by
  conv_lhs => unfold pB
  rw [fadd, fsmul, fsmul]
  change x * E1.formP M (simpleRoot (ν.symm 0)) (pB ν x' y') + (x + y) / √2 * E1.formP M (simpleRoot (ν.symm 1)) (pB ν x' y') = _
  rw [fB0 hm, fB1 hm]
  have := s2d (x + y); linear_combination y' * this

theorem lamB (cs : CoxeterSystem M W) {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false]) {b : B →₀ ℝ} {x y : ℝ} (h0 : b (ν.symm 0) = x - y) (h1 : -b (ν.symm 1) = √2 * y) :
    E1.lamP (Glue.toF16 χ) true b = pB ν x y := nondeg' (ν := ν) cs fun k => by
  rw [lamP_s cs χ hc]
  fin_cases k
  · exact h0.trans (fB0 hm x y).symm
  · exact h1.trans (fB1 hm x y).symm

theorem rB0 (cs : CoxeterSystem M W) (x y : ℝ) : σ cs (cs.simple (ν.symm 0)) (pB ν x y) = pB ν y x := by
  rw [refl_s, fB0 hm, sub_eq_iff_eq_add]
  have : (simpleRoot (ν.symm 0) : B →₀ ℝ) = pB ν 1 (-1) := by unfold pB; rw [add_neg_cancel, zero_div]; module
  rw [this, pBsm, pBad]; congr 1 <;> ring

theorem rB1 (cs : CoxeterSystem M W) (x y : ℝ) : σ cs (cs.simple (ν.symm 1)) (pB ν x y) = pB ν x (-y) := by
  rw [refl_s, fB1 hm, sub_eq_iff_eq_add]
  have : (simpleRoot (ν.symm 1) : B →₀ ℝ) = pB ν 0 √2 := by unfold pB; rw [zero_add, div_self s2p.ne']; module
  rw [this, pBsm, pBad]; congr 1
  · ring
  · linear_combination -y * s2

/-- The orbit of `(1, -1)`: the four points `(±1, ±1)`. -/
theorem orbB (cs : CoxeterSystem M W) (g : W) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ a' b' : ℝ, (a' = 1 ∨ a' = -1) ∧ (b' = 1 ∨ b' = -1) ∧ ∀ t : ℝ, σ cs g (pB ν (t * a) (t * b)) = pB ν (t * a') (t * b') := by
  induction g using cs.simple_induction_left with
  | one => exact ⟨a, b, ha, hb, fun t => by rw [map_one]; rfl⟩
  | mul_simple_left g i ih =>
    obtain ⟨k, rfl⟩ := ν.symm.surjective i
    obtain ⟨a', b', h1, h2, h3⟩ := ih
    fin_cases k
    · exact ⟨b', a', h2, h1, fun t => by rw [map_mul, Module.End.mul_apply, h3]; exact rB0 hm cs _ _⟩
    · refine ⟨a', -b', h1, by rcases h2 with h | h <;> rw [h] <;> simp, fun t => ?_⟩
      rw [map_mul, Module.End.mul_apply, h3]; refine (rB1 hm cs _ _).trans ?_; congr 1; ring

theorem reachB (cs : CoxeterSystem M W) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : ∃ g : W, ∀ t : ℝ, σ cs g (pB ν (t * 1) (t * (-1))) = pB ν (t * a) (t * b) := by
  have h1 := rB0 hm cs; have h2 := rB1 hm cs
  have hm' : ∀ g h : W, ∀ v, σ cs (g * h) v = σ cs g (σ cs h v) := fun g h v => by rw [map_mul]; rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨cs.simple (ν.symm 1), fun t => by rw [h2]; congr 1; ring⟩
  · exact ⟨1, fun t => by rw [map_one]; rfl⟩
  · exact ⟨cs.simple (ν.symm 0), fun t => by rw [h1]⟩
  · exact ⟨cs.simple (ν.symm 0) * cs.simple (ν.symm 1) * cs.simple (ν.symm 0), fun t => by rw [hm', hm', h1, h2, h1]; congr 1; ring⟩

theorem negB (cs : CoxeterSystem M W) : ∃ z : W, ∀ v, σ cs z v = -v := by
  have h1 := rB0 hm cs; have h2 := rB1 hm cs
  have hm' : ∀ g h : W, ∀ v, σ cs (g * h) v = σ cs g (σ cs h v) := fun g h v => by rw [map_mul]; rfl
  refine ⟨cs.simple (ν.symm 0) * cs.simple (ν.symm 1) * (cs.simple (ν.symm 0) * cs.simple (ν.symm 1)), fun v => ?_⟩
  rw [pBex (ν := ν) v, hm', hm', hm', h2, h1, h2, h1, pBng]

theorem posB (cs : CoxeterSystem M W) : positiveRoots cs = {simpleRoot (ν.symm 0), simpleRoot (ν.symm 1), simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1), √2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1)} := by
  ext γ
  rw [pos_iff (cB hm) lB2]
  have h : ∀ i, vec ν (pB2 i) = ![simpleRoot (ν.symm 0), simpleRoot (ν.symm 1), simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1), √2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1)] i := fun i => by
    rw [vec_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [pB2, ev2]
  constructor
  · rintro ⟨i, rfl⟩; rw [h]; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, (h 0).symm⟩
    · exact ⟨1, (h 1).symm⟩
    · exact ⟨2, (h 2).symm⟩
    · exact ⟨3, (h 3).symm⟩

theorem eaB : (simpleRoot (ν.symm 0) : B →₀ ℝ) = pB ν 1 (-1) ∧ (simpleRoot (ν.symm 1) : B →₀ ℝ) = pB ν 0 √2 ∧
    (simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1) : B →₀ ℝ) = pB ν 1 1 ∧ (√2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1) : B →₀ ℝ) = pB ν √2 0 := by
  have h1 : (simpleRoot (ν.symm 0) : B →₀ ℝ) = pB ν 1 (-1) := by unfold pB; rw [add_neg_cancel, zero_div]; module
  have h2 : (simpleRoot (ν.symm 1) : B →₀ ℝ) = pB ν 0 √2 := by unfold pB; rw [zero_add, div_self s2p.ne']; module
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, h2, pBsm, pBad]; congr 1
    · ring
    · rw [s2]; ring
  · rw [h1, h2, pBsm, pBad]; congr 1 <;> ring

/-- A sign condition for all positive roots, in coordinates. -/
theorem allB (cs : CoxeterSystem M W) (P : (B →₀ ℝ) → Prop) : (∀ γ ∈ positiveRoots cs, P γ) ↔ P (pB ν 1 (-1)) ∧ P (pB ν 0 √2) ∧ P (pB ν 1 1) ∧ P (pB ν √2 0) := by
  obtain ⟨e1, e2, e3, e4⟩ := eaB hm
  rw [posB hm cs, e3, e4, e1, e2]; simp

theorem vqB (cs : CoxeterSystem M W) (v : B →₀ ℝ) : v ∈ R0.VQ cs 0 := by
  have h0 : ∀ γ ∈ roots cs, γ ∈ R0.VQ cs 0 := fun γ h => Submodule.subset_span ⟨h, by unfold E1.formP; simp⟩
  rw [pBex (ν := ν) v]; unfold pB
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h0 _ (Glue.simpleRoot_mem_positiveRoots cs _).1)) (Submodule.smul_mem _ _ (h0 _ (Glue.simpleRoot_mem_positiveRoots cs _).1))

omit hm in
theorem phq0 (cs : CoxeterSystem M W) (γ : B →₀ ℝ) : γ ∈ R0.PhiQ cs 0 ↔ γ ∈ roots cs := ⟨fun h => h.1, fun h => ⟨h, by unfold E1.formP; simp⟩⟩

theorem layB {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false]) : χ.order = 4 ∧ (∀ s, W4B.IsLayer χ true (simpleRoot (ν.symm 1)) s ↔ s = 1) ∧
    (∀ s, W4B.IsLayer χ true (simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1)) s ↔ s = 2) ∧ (∀ s, W4B.IsLayer χ true (√2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1)) s ↔ s = 3) ∧
    ∀ s, W4B.IsLayer χ true (simpleRoot (ν.symm 0)) s ↔ s = 4 := by
  have ho : χ.order = 4 := ord_of (cB hm) hc (by norm_num) (by decide +kernel) (by decide +kernel)
  have h : ∀ i, vec ν (pB2 i) = ![simpleRoot (ν.symm 0), simpleRoot (ν.symm 1), simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1), √2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1)] i := fun i => by
    rw [vec_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [pB2, ev2]
  have hs : ∀ i : Fin 4, ∀ s, s ≤ 4 → ∀ k, nn (al (fun k l => ct (mB2 k l)) ![true, false] s (!true) (pB2 i) k) ∨ nn (-(al (fun k l => ct (mB2 k l)) ![true, false] s (!true) (pB2 i) k)) := by
    decide +kernel
  have hl : ∀ i : Fin 4, ∀ s : Fin 5, ly (fun k l => ct (mB2 k l)) ![true, false] true 4 (pB2 i) s ↔ s.val = ![4, 1, 2, 3] i := by decide +kernel
  have hk : ∀ i : Fin 4, ∀ s, W4B.IsLayer χ true (vec ν (pB2 i)) s ↔ s = ![4, 1, 2, 3] i := fun i s => by
    rw [ly_iff (cB hm) hc true ho ((pos_iff (cB hm) lB2 _).2 ⟨i, rfl⟩) (hs i)]
    by_cases h5 : s < 5
    · exact hl i ⟨s, h5⟩
    · constructor
      · intro h; have := h.2.1; omega
      · intro h; exfalso; have : ∀ i : Fin 4, (![4, 1, 2, 3] : Fin 4 → ℕ) i < 5 := by decide
        exact h5 (h ▸ this i)
  exact ⟨ho, fun s => by have := hk 1 s; rw [h 1] at this; exact this, fun s => by have := hk 2 s; rw [h 2] at this; exact this,
    fun s => by have := hk 3 s; rw [h 3] at this; exact this, fun s => by have := hk 0 s; rw [h 0] at this; exact this⟩

theorem dqB {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false]) : R2.Dq χ true 0 = {v | ∃ x y, v = pB ν x y ∧ 0 ≤ x ∧ x + y ≤ 0} := by
  obtain ⟨ho, h1, h2, h3, h4⟩ := layB hm hc
  obtain ⟨e1, e2, e3, e4⟩ := eaB hm
  rw [e2] at h1; rw [e3] at h2; rw [e4] at h3; rw [e1] at h4
  have hpq : ∀ γ, γ ∈ R0.PhiQpos cs 0 ↔ γ ∈ positiveRoots cs := fun γ => ⟨fun h => h.1, fun h => ⟨h, by unfold E1.formP; simp⟩⟩
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = pB ν x y := ⟨_, _, pBex v⟩
  unfold R2.Dq
  simp only [Set.mem_ofPred_eq, vqB hm cs, true_and, hpq, ho]
  rw [allB hm cs fun γ => ∀ s : ℕ, W4B.IsLayer χ true γ s → (s ≤ 4 / 2 → E1.formP M γ (pB ν x y) ≤ 0) ∧ (4 / 2 < s → 0 ≤ E1.formP M γ (pB ν x y))]
  simp only [h1, h2, h3, h4, forall_eq, fBp hm]
  have hp := s2p
  constructor
  · rintro ⟨-, -, ⟨a, -⟩, -, b⟩
    refine ⟨x, y, rfl, ?_, by have := a (by norm_num); linarith⟩
    have := b (by norm_num); rw [zero_mul, add_zero] at this; exact nonneg_of_mul_nonneg_right this hp
  · rintro ⟨x', y', h, h5, h6⟩
    obtain ⟨rfl, rfl⟩ := pBinj h
    refine ⟨⟨fun h => absurd h (by norm_num), fun _ => by linarith⟩, ⟨fun _ => by rw [zero_mul, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith), fun h => absurd h (by norm_num)⟩,
      ⟨fun _ => by linarith, fun h => absurd h (by norm_num)⟩, ⟨fun h => absurd h (by norm_num), fun _ => by rw [zero_mul, add_zero]; exact mul_nonneg hp.le h5⟩⟩

theorem c0B {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false]) : R0.C0 χ true = ryB ν 1 (-1) := by
  have h : (Finset.univ.filter fun j => χ.colour j = true) = {ν.symm 0} := by
    ext j; obtain ⟨k, rfl⟩ := ν.symm.surjective j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ν.symm.injective.eq_iff, hc k]
    revert k; decide
  obtain ⟨e1, -⟩ := eaB hm
  ext v; unfold R0.C0 ryB; simp only [h, Finset.sum_singleton, Set.mem_ofPred_eq, e1, pBsm]
  exact ⟨fun ⟨t, h1, h2⟩ => ⟨_, h1 _, h2⟩, fun ⟨t, h1, h2⟩ => ⟨fun _ => t, fun _ => h1, h2⟩⟩

theorem facB (cs : CoxeterSystem M W) (y v : B →₀ ℝ) : v ∈ R6.FaceAt cs 0 y ↔ ∀ γ ∈ positiveRoots cs,
    (E1.formP M γ y = 0 → E1.formP M γ v = 0) ∧ (0 < E1.formP M γ y → 0 ≤ E1.formP M γ v) ∧ (E1.formP M γ y < 0 → E1.formP M γ v ≤ 0) := by
  rw [faceAt_mem]
  constructor
  · rintro ⟨-, h⟩ γ hγ; exact h γ ((phq0 cs γ).2 hγ.1)
  · intro h; refine ⟨vqB hm cs v, fun γ hγ => ?_⟩
    rcases root_cases hγ.1 with h1 | h1
    · exact h γ h1
    · obtain ⟨a, b, c⟩ := h _ h1
      simp only [fnegl] at a b c
      exact ⟨fun h => by have := a (by linarith); linarith, fun h => by have := c (by linarith); linarith, fun h => by have := b (by linarith); linarith⟩

theorem rayB (cs : CoxeterSystem M W) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : R6.FaceAt cs 0 (pB ν a b) = ryB ν a b := by
  have hp := s2p
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = pB ν x y := ⟨_, _, pBex v⟩
  rw [facB hm, allB hm cs fun γ => (E1.formP M γ (pB ν a b) = 0 → E1.formP M γ (pB ν x y) = 0) ∧ (0 < E1.formP M γ (pB ν a b) → 0 ≤ E1.formP M γ (pB ν x y)) ∧ (E1.formP M γ (pB ν a b) < 0 → E1.formP M γ (pB ν x y) ≤ 0)]
  simp only [fBp hm]
  constructor
  · intro h
    suffices h' : ∃ t : ℝ, 0 ≤ t ∧ x = t * a ∧ y = t * b by obtain ⟨t, h1, h2, h3⟩ := h'; exact ⟨t, h1, by rw [h2, h3]⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have h1 := h.1.1 (by norm_num); have h2 := h.2.2.1.2.1 (by norm_num); exact ⟨x, by linarith, by ring, by linarith⟩
    · have h1 := h.2.2.1.1 (by norm_num); have h2 := h.1.2.1 (by norm_num); exact ⟨x, by linarith, by ring, by linarith⟩
    · have h1 := h.2.2.1.1 (by norm_num); have h2 := h.1.2.2 (by norm_num); exact ⟨y, by linarith, by linarith, by ring⟩
    · have h1 := h.1.1 (by norm_num); have h2 := h.2.2.1.2.2 (by norm_num); exact ⟨-x, by linarith, by ring, by linarith⟩
  · rintro ⟨t, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := pBinj h2
    have key : ∀ X Y : ℝ, (X * a + Y * b = 0 → X * (t * a) + Y * (t * b) = 0) ∧ (0 < X * a + Y * b → 0 ≤ X * (t * a) + Y * (t * b)) ∧ (X * a + Y * b < 0 → X * (t * a) + Y * (t * b) ≤ 0) := fun X Y => by
      have e : X * (t * a) + Y * (t * b) = t * (X * a + Y * b) := by ring
      rw [e]; exact ⟨fun h => by rw [h, mul_zero], fun h => mul_nonneg h1 h.le, fun h => mul_nonpos_of_nonneg_of_nonpos h1 h.le⟩
    exact ⟨key _ _, key _ _, key _ _, key _ _⟩

omit hm in
theorem ryn {a b : ℝ} (ha : a = 1 ∨ a = -1) : pB ν a b ≠ 0 := fun h => by
  have := DFunLike.congr_fun h (ν.symm 0); rw [pB0] at this
  rcases ha with rfl | rfl <;> simp at this

omit hm in
theorem ryr {a b : ℝ} (ha : a = 1 ∨ a = -1) : Module.finrank ℝ (Submodule.span ℝ (ryB ν a b)) = 1 := by
  have : Submodule.span ℝ (ryB ν a b) = Submodule.span ℝ {pB ν a b} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro v ⟨t, -, rfl⟩; rw [← pBsm]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rintro v h; rw [Set.mem_singleton_iff.1 h]; exact ⟨1, by norm_num, by rw [one_mul, one_mul]⟩
  rw [this]; exact finrank_span_singleton (ryn ha)

omit hm in
theorem fan_sc (cs : CoxeterSystem M W) {q : B →₀ ℝ} {R : Set (B →₀ ℝ)} (h : R5.IsFanFace cs q R) {v : B →₀ ℝ} (hv : v ∈ R) {t : ℝ} (ht : 0 ≤ t) : t • v ∈ R := by
  obtain ⟨τ, -, rfl⟩ := h
  refine ⟨Submodule.smul_mem _ _ hv.1, fun γ hγ => ?_⟩
  obtain ⟨a, b, c⟩ := hv.2 γ hγ
  rw [fsmulr]
  exact ⟨fun h => by rw [a h, mul_zero], fun h => mul_nonneg ht (b h), fun h => mul_nonpos_of_nonneg_of_nonpos ht (c h)⟩

omit hm in
theorem rk1 {R : Set (B →₀ ℝ)} (h : Module.finrank ℝ (Submodule.span ℝ R) = 1) : ∃ v ∈ R, v ≠ 0 := by
  by_contra h'; push Not at h'
  have : Submodule.span ℝ R = ⊥ := Submodule.span_eq_bot.2 h'
  rw [this, finrank_bot] at h; norm_num at h

theorem chartB {χ : Bicolouring cs} (hc : IsCol χ ν ![true, false]) {z : W} (hz : ∀ v, σ cs z v = -v) (R : Set (B →₀ ℝ)) :
    R6.IsChartCone χ true 0 z R ∧ Module.finrank ℝ (Submodule.span ℝ R) = 1 ↔ ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ R = ryB ν a b := by
  have hinv : ∀ (h : W) v, σ cs h (σ cs h⁻¹ v) = v := fun h v => by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hinv' : ∀ (h : W) v, σ cs h⁻¹ (σ cs h v) = v := fun h v => by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  constructor
  · rintro ⟨⟨hf, -, h, -, -, h2⟩, h1⟩
    rw [c0B hm hc] at h2
    obtain ⟨a, b, ha, hb, hab⟩ := orbB hm cs h (Or.inl rfl) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
    have hsub : ∀ v ∈ R, ∃ t : ℝ, 0 ≤ t ∧ v = pB ν (t * a) (t * b) := fun v hv => by
      obtain ⟨t, ht, h3⟩ := h2 ⟨v, hv, rfl⟩
      exact ⟨t, ht, by rw [← hab, ← h3, hinv]⟩
    refine ⟨a, b, ha, hb, Set.Subset.antisymm hsub ?_⟩
    obtain ⟨v, hv, hv0⟩ := rk1 h1
    obtain ⟨t, ht, rfl⟩ := hsub v hv
    have ht' : 0 < t := lt_of_le_of_ne ht fun h => hv0 (by rw [← h, ← pBsm, zero_smul])
    rintro _ ⟨r, hr, rfl⟩
    have := fan_sc cs hf hv (t := r / t) (by positivity)
    rw [pBsm] at this; convert this using 2 <;> field_simp
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨h, hh⟩ := reachB hm cs ha hb
    have h3 : ∀ v ∈ (σ cs h⁻¹) '' ryB ν a b, v ∈ ryB ν 1 (-1) := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by rw [← hh, hinv']⟩
    refine ⟨⟨⟨fun γ => SignType.sign (E1.formP M γ (pB ν a b)), ⟨_, vqB hm cs _, fun _ _ => rfl⟩, (rayB hm cs ha hb).symm⟩, fun v _ => hz v, h, by change σ cs h 0 = 0; exact map_zero _, ?_, ?_⟩, ryr ha⟩
    · intro v hv; obtain ⟨t, ht, rfl⟩ := h3 v hv
      rw [dqB hm hc]; exact ⟨_, _, rfl, by linarith, by linarith⟩
    · rw [c0B hm hc]; exact h3

/-- The face of `L = V` at a point: the closed set with the signs of the point. -/
theorem lfaB (cs : CoxeterSystem M W) {z : W} (hz : ∀ v, σ cs z v = -v) (R : Set (B →₀ ℝ)) : R5.IsLFace cs 0 z R ↔ ∃ y, R = R6.FaceAt cs 0 y := by
  have hnv : ∀ γ ∈ R0.PhiQ cs 0, ¬ ∀ v ∈ R0B.Lfix cs z, E1.formP M γ v = 0 := fun γ hγ h => by
    have h1 := h γ (hz γ); have h2 : E1.formP M γ γ = 2 := HXG2Aux.form_root cs hγ.1
    rw [h2] at h1; norm_num at h1
  have hs : ∀ (τ : (B →₀ ℝ) → SignType) y, (∀ γ ∈ R0.PhiQ cs 0, SignType.sign (E1.formP M γ y) = τ γ) → R5.LFaceOf cs 0 z τ = R6.FaceAt cs 0 y := fun τ y h => by
    ext v
    unfold R5.LFaceOf R6.FaceAt R5.FanFaceOf
    constructor
    · rintro ⟨-, h1⟩; exact ⟨vqB hm cs v, fun γ hγ => by simp only [h γ hγ]; exact h1 γ hγ (hnv γ hγ)⟩
    · rintro ⟨-, h1⟩; exact ⟨hz v, fun γ hγ _ => by have := h1 γ hγ; simp only [h γ hγ] at this; exact this⟩
  constructor
  · rintro ⟨τ, ⟨y, -, h1⟩, rfl⟩; exact ⟨y, hs τ y fun γ hγ => h1 γ hγ (hnv γ hγ)⟩
  · rintro ⟨y, rfl⟩; exact ⟨fun γ => SignType.sign (E1.formP M γ y), ⟨y, hz y, fun _ _ _ => rfl⟩, (hs _ y fun _ _ => rfl).symm⟩

theorem dbB (cs : CoxeterSystem M W) : R6.FaceAt cs 0 (pB ν 2 1) = {v | ∃ x y, v = pB ν x y ∧ 0 ≤ y ∧ y ≤ x} ∧ R6.FaceAt cs 0 (pB ν (-2) (-1)) = {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0} := by
  have hp := s2p
  constructor <;> ext v <;> obtain ⟨x, y, rfl⟩ : ∃ x y, v = pB ν x y := ⟨_, _, pBex v⟩
  · rw [facB hm, allB hm cs fun γ => (E1.formP M γ (pB ν 2 1) = 0 → E1.formP M γ (pB ν x y) = 0) ∧ (0 < E1.formP M γ (pB ν 2 1) → 0 ≤ E1.formP M γ (pB ν x y)) ∧ (E1.formP M γ (pB ν 2 1) < 0 → E1.formP M γ (pB ν x y) ≤ 0)]
    simp only [fBp hm]
    constructor
    · intro h
      have h1 := h.1.2.1 (by norm_num); have h2 := h.2.1.2.1 (by rw [zero_mul, zero_add, mul_one]; exact hp)
      rw [zero_mul, zero_add] at h2
      exact ⟨x, y, rfl, nonneg_of_mul_nonneg_right h2 hp, by linarith⟩
    · rintro ⟨x', y', h, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := pBinj h
      have key : ∀ X Y : ℝ, 0 < X * 2 + Y * 1 → 0 ≤ X * x + Y * y → (X * 2 + Y * 1 = 0 → X * x + Y * y = 0) ∧ (0 < X * 2 + Y * 1 → 0 ≤ X * x + Y * y) ∧ (X * 2 + Y * 1 < 0 → X * x + Y * y ≤ 0) := fun X Y a b =>
        ⟨fun h => absurd h a.ne', fun _ => b, fun h => absurd h a.le.not_gt⟩
      exact ⟨key _ _ (by norm_num) (by linarith), key _ _ (by linarith) (by rw [zero_mul, zero_add]; exact mul_nonneg hp.le h1), key _ _ (by norm_num) (by linarith), key _ _ (by linarith) (by rw [zero_mul, add_zero]; exact mul_nonneg hp.le (by linarith))⟩
  · rw [facB hm, allB hm cs fun γ => (E1.formP M γ (pB ν (-2) (-1)) = 0 → E1.formP M γ (pB ν x y) = 0) ∧ (0 < E1.formP M γ (pB ν (-2) (-1)) → 0 ≤ E1.formP M γ (pB ν x y)) ∧ (E1.formP M γ (pB ν (-2) (-1)) < 0 → E1.formP M γ (pB ν x y) ≤ 0)]
    simp only [fBp hm]
    constructor
    · intro h
      have h1 := h.1.2.2 (by norm_num); have h2 := h.2.1.2.2 (by rw [zero_mul, zero_add, mul_neg, mul_one]; linarith)
      rw [zero_mul, zero_add] at h2
      exact ⟨x, y, rfl, by linarith, nonpos_of_mul_nonpos_right h2 hp⟩
    · rintro ⟨x', y', h, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := pBinj h
      have key : ∀ X Y : ℝ, X * (-2) + Y * (-1) < 0 → X * x + Y * y ≤ 0 → (X * (-2) + Y * (-1) = 0 → X * x + Y * y = 0) ∧ (0 < X * (-2) + Y * (-1) → 0 ≤ X * x + Y * y) ∧ (X * (-2) + Y * (-1) < 0 → X * x + Y * y ≤ 0) := fun X Y a b =>
        ⟨fun h => absurd h a.ne, fun h => absurd h a.le.not_gt, fun _ => b⟩
      exact ⟨key _ _ (by norm_num) (by linarith), key _ _ (by linarith) (by rw [zero_mul, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hp.le h2), key _ _ (by norm_num) (by linarith), key _ _ (by linarith) (by rw [zero_mul, add_zero]; exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith))⟩

omit hm in
theorem topB {D : Set (B →₀ ℝ)} (a b c d : ℝ) (h1 : pB ν a b ∈ D) (h2 : pB ν c d ∈ D) (hdet : a * d - b * c ≠ 0) : Submodule.span ℝ D = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = pB ν x y := ⟨_, _, pBex v⟩
  have : pB ν x y = ((x * d - y * c) / (a * d - b * c)) • pB ν a b + ((a * y - b * x) / (a * d - b * c)) • pB ν c d := by
    rw [pBsm, pBsm, pBad]; congr 1 <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet] <;> ring
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1)) (Submodule.smul_mem _ _ (Submodule.subset_span h2))

omit hm in
theorem rk2 (ν : B ≃ Fin 2) : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = 2 := by
  rw [finrank_top, Module.finrank_finsupp_self, Fintype.card_congr ν, Fintype.card_fin]

theorem selfB (cs : CoxeterSystem M W) (y : B →₀ ℝ) : y ∈ R6.FaceAt cs 0 y := (facB hm cs y y).2 fun _ _ => ⟨id, le_of_lt, le_of_lt⟩

theorem ray0B (cs : CoxeterSystem M W) : R6.FaceAt cs 0 (pB ν (-1) 0) = ryB ν (-1) 0 := by
  have hp := s2p
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = pB ν x y := ⟨_, _, pBex v⟩
  rw [facB hm, allB hm cs fun γ => (E1.formP M γ (pB ν (-1) 0) = 0 → E1.formP M γ (pB ν x y) = 0) ∧ (0 < E1.formP M γ (pB ν (-1) 0) → 0 ≤ E1.formP M γ (pB ν x y)) ∧ (E1.formP M γ (pB ν (-1) 0) < 0 → E1.formP M γ (pB ν x y) ≤ 0)]
  simp only [fBp hm]
  constructor
  · intro h
    have h1 := h.2.1.1 (by norm_num); have h2 := h.2.2.1.2.2 (by norm_num)
    rw [zero_mul, zero_add] at h1
    have hy : y = 0 := (mul_eq_zero.1 h1).resolve_left hp.ne'
    exact ⟨-x, by linarith, by rw [hy]; congr 1 <;> ring⟩
  · rintro ⟨t, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := pBinj h2
    have key : ∀ X Y : ℝ, (X * (-1) + Y * 0 = 0 → X * (t * (-1)) + Y * (t * 0) = 0) ∧ (0 < X * (-1) + Y * 0 → 0 ≤ X * (t * (-1)) + Y * (t * 0)) ∧ (X * (-1) + Y * 0 < 0 → X * (t * (-1)) + Y * (t * 0) ≤ 0) := fun X Y => by
      have e : X * (t * (-1)) + Y * (t * 0) = t * (X * (-1) + Y * 0) := by ring
      rw [e]; exact ⟨fun h => by rw [h, mul_zero], fun h => mul_nonneg h1 h.le, fun h => mul_nonpos_of_nonneg_of_nonpos h1 h.le⟩
    exact ⟨key _ _, key _ _, key _ _, key _ _⟩

/-- A ray of the chamber `-C̄` lies in one of the two rays through `(-1, -1)` and `(-1, 0)`. -/
theorem drayB (cs : CoxeterSystem M W) {z : W} (hz : ∀ v, σ cs z v = -v) {R : Set (B →₀ ℝ)} (hR : T3R.T2AB2.IsRayOf cs 0 z {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0} R) :
    R ⊆ ryB ν (-1) (-1) ∨ R ⊆ ryB ν (-1) 0 := by
  have hp := s2p
  obtain ⟨hD, hf, h1⟩ := hR
  obtain ⟨y0, rfl⟩ := (lfaB hm cs hz R).1 hf
  obtain ⟨x, y, rfl, hxy, hy⟩ := hD (selfB hm cs y0)
  obtain ⟨e1, e2, -, -⟩ := eaB hm
  have p1 := Glue.simpleRoot_mem_positiveRoots cs (ν.symm 0); have p2 := Glue.simpleRoot_mem_positiveRoots cs (ν.symm 1)
  by_cases hxy' : x = y
  · left; intro v hv
    obtain ⟨x', y', rfl, h2, h3⟩ := hD hv
    have h4 := ((facB hm cs _ _).1 hv _ p1).1 (by rw [fB0 hm, hxy', sub_self])
    rw [fB0 hm] at h4
    exact ⟨-x', by linarith, by congr 1 <;> linarith⟩
  by_cases hy' : y = 0
  · right; intro v hv
    obtain ⟨x', y', rfl, h2, h3⟩ := hD hv
    have h4 := ((facB hm cs _ _).1 hv _ p2).1 (by rw [fB1 hm, hy', mul_zero])
    rw [fB1 hm] at h4
    have h5 : y' = 0 := (mul_eq_zero.1 h4).resolve_left hp.ne'
    exact ⟨-x', by linarith, by rw [h5]; congr 1 <;> ring⟩
  exfalso
  have hl : x < y := lt_of_le_of_ne hxy hxy'
  have hl2 : y < 0 := lt_of_le_of_ne hy hy'
  have h2 : R6.FaceAt cs 0 (pB ν x y) = R6.FaceAt cs 0 (pB ν (-2) (-1)) := by
    refine faceAt_eq cs ?_ ?_
    · rw [facB hm, allB hm cs fun γ => (E1.formP M γ (pB ν x y) = 0 → E1.formP M γ (pB ν (-2) (-1)) = 0) ∧ (0 < E1.formP M γ (pB ν x y) → 0 ≤ E1.formP M γ (pB ν (-2) (-1))) ∧ (E1.formP M γ (pB ν x y) < 0 → E1.formP M γ (pB ν (-2) (-1)) ≤ 0)]
      simp only [fBp hm]
      have key : ∀ X Y : ℝ, X * x + Y * y < 0 → X * (-2) + Y * (-1) ≤ 0 → (X * x + Y * y = 0 → X * (-2) + Y * (-1) = 0) ∧ (0 < X * x + Y * y → 0 ≤ X * (-2) + Y * (-1)) ∧ (X * x + Y * y < 0 → X * (-2) + Y * (-1) ≤ 0) := fun X Y a b =>
        ⟨fun h => absurd h a.ne, fun h => absurd h a.le.not_gt, fun _ => b⟩
      exact ⟨key _ _ (by linarith) (by norm_num), key _ _ (by rw [zero_mul, zero_add]; exact mul_neg_of_pos_of_neg hp hl2) (by linarith), key _ _ (by linarith) (by norm_num),
        key _ _ (by rw [zero_mul, add_zero]; exact mul_neg_of_pos_of_neg hp (by linarith)) (by linarith)⟩
    · rw [(dbB hm cs).2]; exact ⟨x, y, rfl, hxy, hy⟩
  rw [h2, (dbB hm cs).2, topB (ν := ν) (D := {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0}) (-1) 0 (-1) (-1) ⟨_, _, rfl, by norm_num, by norm_num⟩ ⟨_, _, rfl, by norm_num, by norm_num⟩ (by norm_num), rk2 ν] at h1
  norm_num at h1

omit hm in
theorem ryE {a b a' b' : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (ha' : a' = 1 ∨ a' = -1) (hb' : b' = 1 ∨ b' = -1) (h : pB ν a b ∈ ryB ν a' b') : a = a' ∧ b = b' := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨h1, h2⟩ := pBinj h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> constructor <;> linarith

omit hm in
theorem ryS (a b : ℝ) : pB ν a b ∈ ryB ν a b := ⟨1, by norm_num, by rw [one_mul, one_mul]⟩

end B2p

theorem unitProof_B2 : UNIT_B2 := by
  intro B W _ M _ _ cs χ ν hm hc0 hc1 a₁ a₂ p E
  have hc : IsCol χ ν ![true, false] := fun k => by fin_cases k <;> assumption
  have hp := s2p
  obtain ⟨e1, e2, e3, e4⟩ := eaB hm
  have hU : ∀ k, k = ν.symm 0 ∨ k = ν.symm 1 := fun k => by
    obtain ⟨m, rfl⟩ := ν.symm.surjective k
    fin_cases m
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h01 : ν.symm 0 ≠ ν.symm 1 := fun h => absurd (ν.symm.injective h) (by decide)
  have hM : M (ν.symm 0) (ν.symm 1) = 4 := hm 0 1
  obtain ⟨-, hs, hE, hw1, hw2, hw3, -⟩ := unitProof_LATT B W M cs χ true (ν.symm 0) (ν.symm 1) hU h01 (by rw [hM]; norm_num) hc0
  have hs' := hs hM
  rw [hs'] at hE hw3
  have c00 := sr_at (ν := ν) 0 0; have c01 := sr_at (ν := ν) 0 1; have c10 := sr_at (ν := ν) 1 0; have c11 := sr_at (ν := ν) 1 1
  rw [ite_eq_left rfl] at c00 c11; rw [ite_eq_right (by decide)] at c01 c10
  have hv : ∀ v : B →₀ ℝ, ∃ x y, v = pB ν x y := fun v => ⟨_, _, pBex v⟩
  obtain ⟨ho, l1, l2, l3, l4⟩ := layB hm hc
  have hl : ∀ s : Fin 6, B2L ν s = vec ν (![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] s) := fun s => by
    fin_cases s
    · exact ((vec_neg _).trans (congrArg _ (vec_sr 1))).symm
    · exact (vec_sr 0).symm
    · change _ = vec ν ![r2, 1]; rw [vec_eq, Fin.sum_univ_two]; simp [ev2, B2L]
    · change _ = vec ν ![1, r2]; rw [vec_eq, Fin.sum_univ_two]; simp [ev2, B2L]
    · exact (vec_sr 1).symm
    · exact ((vec_neg _).trans (congrArg _ (vec_sr 0))).symm
  have hlb : ∀ s : Fin 6, IsLb pB2 ((![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) s) := by unfold IsLb; decide +kernel
  have hbl : (∀ i : Fin 4, ∃ s : Fin 6, pB2 i = (![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) s) ∧ ∀ k : Fin 2, ∃ s : Fin 6, -sr k = (![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) s := by decide +kernel
  have hbi : Function.Injective (![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) := by decide +kernel
  have hap : ∀ b, b ∈ F16.aPos cs ↔ ∃ s, b = B2L ν s := fun b => by
    rw [lb_iff (cB hm) lB2]
    constructor
    · rintro ⟨x, ⟨i, rfl⟩ | ⟨k, rfl⟩, rfl⟩
      · obtain ⟨s, h⟩ := hbl.1 i; exact ⟨s, by rw [hl, h]⟩
      · obtain ⟨s, h⟩ := hbl.2 k; exact ⟨s, by rw [hl, h]⟩
    · rintro ⟨s, rfl⟩; exact ⟨_, hlb s, hl s⟩
  have hBi : Function.Injective (B2L ν) := fun s t h => hbi (vec_inj (ν := ν) (by rw [← hl, ← hl, h]))
  have h22 : √2 * (√2 / 2) = 1 := by have := s2; linear_combination this / 2
  have hlam : ∀ s, E1.lamP (Glue.toF16 χ) true (B2L ν s) = ![pB ν (√2 / 2) (√2 / 2), pB ν 1 0, pB ν (√2 / 2) (-(√2 / 2)), pB ν 0 (-1), pB ν (-(√2 / 2)) (-(√2 / 2)), pB ν (-1) 0] s := fun s => by
    have q0 : ∀ v : B →₀ ℝ, (-v) (ν.symm 0) = -v (ν.symm 0) := fun v => rfl
    have q1 : ∀ v : B →₀ ℝ, (-v) (ν.symm 1) = -v (ν.symm 1) := fun v => rfl
    fin_cases s
    · refine lamB hm cs hc ?_ ?_
      · refine (q0 _).trans ?_; rw [c10]; ring
      · refine (congrArg Neg.neg (q1 _)).trans ?_; rw [c11, h22]; ring
    · refine lamB hm cs hc ?_ ?_
      · refine c00.trans ?_; ring
      · refine (congrArg Neg.neg c01).trans ?_; ring
    · refine lamB hm cs hc ?_ ?_
      · change (√2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1) : B →₀ ℝ) (ν.symm 0) = _
        rw [Finsupp.add_apply, Finsupp.smul_apply, c00, c10]; simp only [smul_eq_mul]; ring
      · change -(√2 • simpleRoot (ν.symm 0) + simpleRoot (ν.symm 1) : B →₀ ℝ) (ν.symm 1) = _
        rw [Finsupp.add_apply, Finsupp.smul_apply, c01, c11]; simp only [smul_eq_mul]; linear_combination h22
    · refine lamB hm cs hc ?_ ?_
      · change (simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1) : B →₀ ℝ) (ν.symm 0) = _
        rw [Finsupp.add_apply, Finsupp.smul_apply, c00, c10]; simp
      · change -(simpleRoot (ν.symm 0) + √2 • simpleRoot (ν.symm 1) : B →₀ ℝ) (ν.symm 1) = _
        rw [Finsupp.add_apply, Finsupp.smul_apply, c01, c11]; simp
    · refine lamB hm cs hc ?_ ?_
      · refine c10.trans ?_; ring
      · refine (congrArg Neg.neg c11).trans ?_; linear_combination h22
    · refine lamB hm cs hc ?_ ?_
      · refine (q0 _).trans ?_; rw [c00]; ring
      · refine (congrArg Neg.neg (q1 _)).trans ?_; rw [c01]; ring
  refine ⟨⟨fun v => ?_, fBp hm, e1, e2, e3, e4, posB hm cs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hap, hBi, hlam, fun s t hst => ?_⟩, ⟨ho, l1, l2, l3, l4, dqB hm hc, c0B hm hc⟩, ?_⟩
  · obtain ⟨x, y, rfl⟩ := hv v
    exact ⟨(x, y), rfl, fun c hc => by obtain ⟨h1, h2⟩ := pBinj hc; exact Prod.ext h1.symm h2.symm⟩
  · change E1.formP M (simpleRoot (ν.symm 0)) (simpleRoot (ν.symm 1)) = _; rw [e2, fB0 hm]; ring
  · change E1.Eform (Glue.toF16 χ) true (simpleRoot (ν.symm 0)) (simpleRoot (ν.symm 1)) = _; rw [hE, c00, c01, c10, c11]; ring
  · change E1.Eform (Glue.toF16 χ) true (simpleRoot (ν.symm 1)) (simpleRoot (ν.symm 0)) = _; rw [hE, c00, c01, c10, c11]; ring
  · rw [show G2.Wall χ true a₁ = _ from hw1]; ext v; obtain ⟨x, y, rfl⟩ := hv v
    change E1.formP M _ _ = 0 ↔ _; rw [fB0 hm]
    exact ⟨fun h => ⟨x, y, rfl, by linarith⟩, fun ⟨x', y', h, h1⟩ => by obtain ⟨rfl, rfl⟩ := pBinj h; linarith⟩
  · rw [show G2.Wall χ true a₂ = _ from hw2]; ext v; obtain ⟨x, y, rfl⟩ := hv v
    change E1.formP M _ _ = 0 ↔ _; rw [fB1 hm]
    exact ⟨fun h => ⟨x, y, rfl, (mul_eq_zero.1 h).resolve_left hp.ne'⟩, fun ⟨x', y', h, h1⟩ => by obtain ⟨rfl, rfl⟩ := pBinj h; rw [h1, mul_zero]⟩
  · rw [show G2.Wall χ true (a₁ + √2 • a₂) = _ from hw3]; ext v; obtain ⟨x, y, rfl⟩ := hv v
    change E1.formP M _ _ = 0 ∧ E1.formP M _ _ ≤ 0 ↔ _; rw [fB1 hm, e3, fBp hm]
    constructor
    · rintro ⟨h1, h2⟩; have h3 := nonpos_of_mul_nonpos_right h2 hp
      exact ⟨x, by linarith, by congr 1 <;> linarith⟩
    · rintro ⟨t, h1, h2⟩; obtain ⟨rfl, rfl⟩ := pBinj h2
      exact ⟨by ring, mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)⟩
  · have hγ : (√2 • a₁ + a₂ : B →₀ ℝ) ∈ positiveRoots cs := by rw [posB hm cs]; exact Or.inr (Or.inr (Or.inr rfl))
    ext v; obtain ⟨x, y, rfl⟩ := hv v
    constructor
    · intro h
      have h1 := h.1; rw [show (√2 • a₁ + a₂ : B →₀ ℝ) = pB ν √2 0 from e4, fBp hm] at h1
      have h2 := wall_le (χ := χ) (e := true) hc0 hc1 (by rw [e2, fB0 hm]; linarith) hγ hp one_pos (by rw [one_smul]) h
      rw [fB1 hm] at h2
      have h3 := nonpos_of_mul_nonpos_right h2 hp
      have h4 : x = 0 := by rw [zero_mul, add_zero] at h1; exact (mul_eq_zero.1 h1).resolve_left hp.ne'
      exact ⟨-y, by linarith, by rw [h4]; congr 1 <;> ring⟩
    · rintro ⟨t, ht, h⟩
      refine ((G4.unitProof_G4 B W M cs χ true _ hγ).2.1 _).2 ⟨{B2L ν 3}, gam_mk (Glue.toF16 χ) (by rw [Finset.singleton_subset_iff]; exact (hap _).2 ⟨3, rfl⟩) (fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab),
        ⟨hγ.1, fun b hb => ?_⟩, fun _ => t, fun _ _ => ht, ?_⟩
      · rw [Finset.mem_singleton.1 hb, hlam 3, show (√2 • a₁ + a₂ : B →₀ ℝ) = pB ν √2 0 from e4]
        refine (fBp hm _ _ _ _).trans ?_; ring
      · rw [Finset.sum_singleton, hlam 3, h]; exact (pBsm _ _ _).symm
  · ext v; obtain ⟨x, y, rfl⟩ := hv v
    have hd : ∀ v : B →₀ ℝ, (∀ k, 0 < E1.formP M (simpleRoot k) v) ↔ 0 < E1.formP M (simpleRoot (ν.symm 0)) v ∧ 0 < E1.formP M (simpleRoot (ν.symm 1)) v := fun v =>
      ⟨fun h => ⟨h _, h _⟩, fun h k => by rcases hU k with rfl | rfl; exacts [h.1, h.2]⟩
    constructor
    · rintro ⟨v, h1, h2⟩
      rw [map_one] at h2; change pB ν x y = v at h2; subst h2
      rw [hd, fB0 hm, fB1 hm] at h1
      exact ⟨x, y, rfl, (mul_pos_iff_of_pos_left hp).1 h1.2, by linarith⟩
    · rintro ⟨x', y', h, h1, h2⟩; obtain ⟨rfl, rfl⟩ := pBinj h
      exact ⟨_, (hd _).2 (by rw [fB0 hm, fB1 hm]; exact ⟨by linarith, mul_pos hp h1⟩), by rw [map_one]; rfl⟩
  · have hd : ∀ s t : Fin 6, s ≠ t → cp (fun k l => ct (mB2 k l)) ![true, false] 10 true ((![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) s) ((![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) t) =
        some (decide (t = s + 1 ∨ s = t + 1)) := by decide +kernel
    have hm' : ∀ s, vec ν ((![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) s) ∈ F16.aPos cs := fun s => (hap _).2 ⟨s, (hl s).symm⟩
    rw [hl, hl, cp_spec (cB hm) hc 10 true _ _ (hm' s) (hm' t) (fun h => hst (hbi h)) _ (hd s t hst), decide_eq_true_iff]
  · obtain ⟨z, hz⟩ := negB hm cs
    have hch := chartB hm hc hz
    have hcr : ∀ D R, R ∈ D3.chartRays χ true 0 z D ↔ R ⊆ D ∧ ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ R = ryB ν a b := fun D R => and_congr Iff.rfl (hch R)
    have hD := dbB hm cs
    have hcD : D3.chartRays χ true 0 z {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0} = {ryB ν (-1) (-1)} := by
      ext R; rw [hcr]
      constructor
      · rintro ⟨h1, a, b, ha, hb, rfl⟩
        obtain ⟨x, y, h2, h3, h4⟩ := h1 (ryS a b)
        obtain ⟨rfl, rfl⟩ := pBinj h2
        have hb' : b = -1 := by rcases hb with rfl | rfl <;> linarith
        have ha' : a = -1 := by rcases ha with rfl | rfl <;> linarith
        rw [ha', hb']; rfl
      · intro h; rw [Set.mem_singleton_iff.1 h]
        exact ⟨by rintro _ ⟨t, ht, rfl⟩; exact ⟨_, _, rfl, by linarith, by linarith⟩, -1, -1, Or.inr rfl, Or.inr rfl, rfl⟩
    have hLu : Submodule.span ℝ (R0B.Lfix cs z) = ⊤ := by
      rw [show R0B.Lfix cs z = Set.univ from Set.eq_univ_of_forall hz]; exact Submodule.span_univ
    have r1 : T3R.T2AB2.IsRayOf cs 0 z {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0} (ryB ν (-1) (-1)) :=
      ⟨by rintro _ ⟨t, ht, rfl⟩; exact ⟨_, _, rfl, by linarith, by linarith⟩, (lfaB hm cs hz _).2 ⟨_, (rayB hm cs (Or.inr rfl) (Or.inr rfl)).symm⟩, ryr (Or.inr rfl)⟩
    have r2' : T3R.T2AB2.IsRayOf cs 0 z {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0} (ryB ν (-1) 0) :=
      ⟨by rintro _ ⟨t, ht, rfl⟩; exact ⟨_, _, rfl, by linarith, by linarith⟩, (lfaB hm cs hz _).2 ⟨_, (ray0B hm cs).symm⟩, ryr (Or.inr rfl)⟩
    have hmR : ∀ {R} {a b : ℝ}, (a = 1 ∨ a = -1) → T3R.T2AB2.IsRayOf cs 0 z {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0} R → R ⊆ ryB ν a b → pB ν a b ∈ R := fun {R a b} ha h hs => by
      obtain ⟨v, hv, hv0⟩ := rk1 h.2.2
      obtain ⟨t, ht, rfl⟩ := hs hv
      have ht' : 0 < t := lt_of_le_of_ne ht fun h => hv0 (by rw [← h, ← pBsm, zero_smul])
      obtain ⟨y, hy⟩ := (lfaB hm cs hz R).1 h.2.1
      have h5 : R5.IsFanFace cs 0 R := ⟨fun γ => SignType.sign (E1.formP M γ y), ⟨y, vqB hm cs y, fun _ _ => rfl⟩, hy⟩
      have := fan_sc cs h5 hv (t := 1 / t) (by positivity)
      rw [pBsm] at this; convert this using 2 <;> field_simp
    refine ⟨z, hz, fun j _ => by unfold E1.formP; simp, ⟨by change σ cs z 0 = 0; exact map_zero _, fun y => ?_⟩, fun R => ?_, fun w => ?_, ?_, ?_, ?_, hcD, r1, r2', ?_, ?_, ?_, ?_⟩
    · rw [hz]
      constructor
      · intro h γ _
        have : y = 0 := by have h1 : (2 : ℝ) • y = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel y
                           exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
        rw [this]; unfold E1.formP; simp
      · intro h
        have : y = 0 := nondeg' (ν := ν) cs fun k => by
          rw [h _ ((phq0 cs _).2 (Glue.simpleRoot_mem_positiveRoots cs _).1)]; unfold E1.formP; simp
        rw [this, neg_zero]
    · rw [hch]
      constructor
      · rintro ⟨a, b, rfl | rfl, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        exacts [⟨1, 1, Or.inl rfl, Or.inl rfl, rfl⟩, ⟨1, -1, Or.inl rfl, Or.inr rfl, rfl⟩, ⟨-1, 1, Or.inr rfl, Or.inl rfl, rfl⟩, ⟨-1, -1, Or.inr rfl, Or.inr rfl, rfl⟩]
    · have hinv : ∀ (h : W) v, σ cs h (σ cs h⁻¹ v) = v := fun h v => by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      have hinv' : ∀ (h : W) v, σ cs h⁻¹ (σ cs h v) = v := fun h v => by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      obtain ⟨a, b, ha, hb, hab⟩ := orbB hm cs w (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
      rw [Set.ncard_eq_one]
      refine ⟨ryB ν a b, ?_⟩
      ext R; rw [hcr, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, a', b', ha', hb', rfl⟩
        obtain ⟨_, ⟨x, y, rfl, h3, h4⟩, h5⟩ := h1 (ryS a' b')
        obtain ⟨a₂, b₂, ha2, hb2, hab2⟩ := orbB hm cs w⁻¹ ha' hb'
        have h6 := hab2 1
        rw [one_mul, one_mul, one_mul, one_mul, ← h5, hinv'] at h6
        obtain ⟨rfl, rfl⟩ := pBinj h6
        have hb3 : y = 1 := by rcases hb2 with rfl | rfl <;> linarith
        have ha3 : x = 1 := by rcases ha2 with rfl | rfl <;> linarith
        have h7 := hab 1
        rw [one_mul, one_mul, one_mul] at h7
        rw [ha3, hb3, h7] at h5
        obtain ⟨rfl, rfl⟩ := pBinj h5; rfl
      · rintro rfl
        refine ⟨?_, a, b, ha, hb, rfl⟩
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨_, ⟨_, _, rfl, by linarith, le_rfl⟩, hab t⟩
    · refine ⟨(lfaB hm cs hz _).2 ⟨_, (hD.1).symm⟩, ?_⟩
      rw [hLu, topB (ν := ν) (D := {v | ∃ x y, v = pB ν x y ∧ 0 ≤ y ∧ y ≤ x}) 1 0 1 1 ⟨_, _, rfl, by norm_num, by norm_num⟩ ⟨_, _, rfl, by norm_num, by norm_num⟩ (by norm_num)]
    · refine ⟨(lfaB hm cs hz _).2 ⟨_, (hD.2).symm⟩, ?_⟩
      rw [hLu, topB (ν := ν) (D := {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0}) (-1) 0 (-1) (-1) ⟨_, _, rfl, by norm_num, by norm_num⟩ ⟨_, _, rfl, by norm_num, by norm_num⟩ (by norm_num)]
    · ext v; obtain ⟨x, y, rfl⟩ := hv v
      constructor
      · rintro ⟨x', y', h, h1, h2⟩; obtain ⟨rfl, rfl⟩ := pBinj h
        exact ⟨_, _, pBng _ _, by linarith, by linarith⟩
      · rintro ⟨x', y', h, h1, h2⟩; rw [pBng] at h; obtain ⟨rfl, rfl⟩ := pBinj h
        exact ⟨_, _, rfl, by linarith, by linarith⟩
    · change ryB ν (-1) 0 ∉ D3.chartRays χ true 0 z {v | ∃ x y, v = pB ν x y ∧ x ≤ y ∧ y ≤ 0}
      rw [hcD, Set.mem_singleton_iff]; intro h
      have h1 := ryS (ν := ν) (-1) (-1); rw [← h] at h1
      obtain ⟨t, -, h2⟩ := h1; have := (pBinj h2).2; rw [mul_zero] at this; norm_num at this
    · refine ⟨simpleRoot (ν.symm 1), (phq0 cs _).2 (Glue.simpleRoot_mem_positiveRoots cs _).1, fun R hR hv v hvR => ?_, pB ν 2 1, ⟨_, _, rfl, by norm_num, by norm_num⟩, ?_⟩
      · rcases drayB hm cs hz hR with h | h
        · exact absurd (hmR (Or.inr rfl) hR h) hv
        · obtain ⟨t, -, rfl⟩ := h hvR; rw [fB1 hm]; ring
      · change E1.formP M _ (pB ν (-1) (-1)) * _ < 0; rw [fB1 hm, fB1 hm]; have := s2; nlinarith
    · refine ⟨simpleRoot (ν.symm 0), (phq0 cs _).2 (Glue.simpleRoot_mem_positiveRoots cs _).1, fun R hR hv v hvR => ?_, pB ν 2 1, ⟨_, _, rfl, by norm_num, by norm_num⟩, ?_⟩
      · rcases drayB hm cs hz hR with h | h
        · obtain ⟨t, -, rfl⟩ := h hvR; rw [fB0 hm]; ring
        · exact absurd (hmR (Or.inr rfl) hR h) hv
      · change E1.formP M _ (pB ν (-1) 0) * _ < 0; rw [fB0 hm, fB0 hm]; norm_num
    · rintro _ ⟨t, -, rfl⟩; change E1.formP M (simpleRoot (ν.symm 0)) _ = 0; rw [fB0 hm]; ring

end REM3

namespace REM3

open F1 F16 F18 HXRF RHOP
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- If the non-empty kept faces are pairwise not contained in each other, `K(F, w)` is a set of points. -/
theorem flat_count (Q : CoxFactor) (w : Q.G) (N : Finset (Finset (CPFVtx Q.B))) (hNne : ∅ ∉ N) (hN : N.Nonempty)
    (hset : ∀ X, X ∈ KeptF Q.chi true w ↔ X = ∅ ∨ X ∈ N) (hanti : ∀ X ∈ N, ∀ Y ∈ N, Y ⊆ X → Y = X) :
    ((Kfw Q.cs Q.chi F16.Refl.SR w).filter fun A => A.card = 0).card = 1 ∧ ((Kfw Q.cs Q.chi F16.Refl.SR w).filter fun A => A.card = 1).card = N.card ∧
      (∀ A ∈ Kfw Q.cs Q.chi F16.Refl.SR w, A.card ≤ 1) ∧ SG2.rJ Q F16.Refl.SR w = 1 ∧ SG2.NF Q F16.Refl.SR w = N.card - 1 := by
  obtain ⟨Θ, hΘ, hΘo⟩ := unitProof_BRIDGE Q.B Q.G Q.M Q.cs Q.irr Q.chi w
  let K := Kfw Q.cs Q.chi F16.Refl.SR w
  let L : Finset (Finset (CPFVtx Q.B)) := insert ∅ N
  have hL : ∀ X, X ∈ L ↔ X ∈ KeptF Q.chi true w := fun X => by rw [hset, Finset.mem_insert]
  have hΘL : Set.BijOn Θ (L : Set (Finset (CPFVtx Q.B))) (K : Set (Finset (AtomOf (CPFVtx Q.B)))) := by
    have : (L : Set (Finset (CPFVtx Q.B))) = KeptF Q.chi true w := by ext X; exact hL X
    rw [this]; exact hΘ
  have hΘo' : ∀ X ∈ L, ∀ Y ∈ L, (X ⊆ Y ↔ Θ X ⊆ Θ Y) := fun X hX Y hY => hΘo X ((hL X).1 hX) Y ((hL Y).1 hY)
  have c0 : (Θ ∅).card = 0 := by
    have h1 := atcard hΘL hΘo' (kfw_down Q F16.Refl.SR _) (Finset.mem_insert_self _ _)
    have h2 : (L.filter fun Y => Y ⊆ ∅) = {∅} := by
      ext Y; rw [Finset.mem_filter, Finset.mem_singleton, Finset.subset_empty]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.mem_insert_self _ _, h⟩⟩
    rw [h2, Finset.card_singleton] at h1
    exact Nat.pow_right_injective le_rfl (h1.trans (pow_zero 2).symm)
  have c1 : ∀ X ∈ N, (Θ X).card = 1 := fun X hX => by
    have h1 := atcard hΘL hΘo' (kfw_down Q F16.Refl.SR _) (Finset.mem_insert_of_mem hX)
    have h2 : (L.filter fun Y => Y ⊆ X) = {∅, X} := by
      ext Y; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | h3, h4⟩
        · exact Or.inl rfl
        · exact Or.inr (hanti X hX Y h3 h4)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Finset.empty_subset _⟩
        · exact ⟨Or.inr hX, subset_rfl⟩
    rw [h2, Finset.card_pair fun h : ∅ = X => hNne (by rw [h]; exact hX)] at h1
    exact Nat.pow_right_injective le_rfl (h1.trans (pow_one 2).symm)
  have hK : K = insert (Θ ∅) (N.image Θ) := by
    ext A; rw [← Finset.image_insert, Finset.mem_image]
    exact ⟨fun hA => by obtain ⟨T, hT, rfl⟩ := hΘL.surjOn hA; exact ⟨T, hT, rfl⟩, fun ⟨T, hT, h⟩ => h ▸ hΘL.mapsTo hT⟩
  have hNi : Set.InjOn Θ N := hΘL.injOn.mono fun X hX => Finset.mem_insert_of_mem hX
  have hcN : (N.image Θ).card = N.card := Finset.card_image_of_injOn hNi
  have m1 : ∀ A ∈ N.image Θ, A.card = 1 := fun A hA => by obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hA; exact c1 X hX
  have hn : Θ ∅ ∉ N.image Θ := fun h => by have := m1 _ h; rw [c0] at this; norm_num at this
  have f0 : (K.filter fun A => A.card = 0) = {Θ ∅} := by
    rw [hK]; ext A; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => by rw [m1 A h] at h2; norm_num at h2, fun h => ⟨Or.inl h, h ▸ c0⟩⟩
  have f1 : (K.filter fun A => A.card = 1) = N.image Θ := by
    rw [hK]; ext A; rw [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => by rw [h, c0] at h2; norm_num at h2, fun h => ⟨Or.inr h, m1 A h⟩⟩
  have hle : ∀ A ∈ K, A.card ≤ 1 := fun A hA => by
    rw [hK, Finset.mem_insert] at hA
    rcases hA with rfl | hA
    · rw [c0]; norm_num
    · rw [m1 A hA]
  have hrchi : LCTRE.rchi K = N.card - 1 := by
    unfold LCTRE.rchi
    rw [hK, Finset.sum_insert hn, c0, Finset.sum_congr rfl fun A hA => by rw [m1 A hA], Finset.sum_const, hcN]; norm_num; ring
  have hsup : K.sup Finset.card = 1 := by
    refine le_antisymm (Finset.sup_le hle) ?_
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (by rw [hcN]; exact hN.card_pos : 0 < (N.image Θ).card)
    have h1 := Finset.le_sup (f := Finset.card) (show A ∈ K by rw [hK]; exact Finset.mem_insert_of_mem hA)
    rwa [m1 A hA] at h1
  have hrJ : SG2.rJ Q F16.Refl.SR w = 1 := by
    have h1 := (unitProof_CORR Q F16.Refl.SR w).2.2.2.2.1
    unfold dim at h1
    have h2 : (((Kfw Q.cs Q.chi F16.Refl.SR w).sup Finset.card : ℕ) : ℤ) = 1 := by exact_mod_cast hsup
    omega
  refine ⟨by rw [f0, Finset.card_singleton], by rw [f1, hcN], hle, hrJ, ?_⟩
  change LTJ.sg (SG2.rJ Q F16.Refl.SR w - 1) * ((LCTRE.rchi K : ℤ) : ℚ) = N.card - 1
  rw [hrJ, hrchi]; unfold LTJ.sg; norm_num

/-- For `w = -1` in type `B₂`, `|J| = 1`, `K(F, -1)` has four atoms and no edge, `r_J(-1) = 1` and `N_F(-1) = 3`. -/
def UNIT_B2N : Prop :=
  ∀ (Q : CoxFactor) (ν : Q.B ≃ Fin 2), (∀ k l, Q.M (ν.symm k) (ν.symm l) = mB2 k l) → Q.chi.colour (ν.symm 0) = true → Q.chi.colour (ν.symm 1) = false →
    ∀ z : Q.G, (∀ v, CoxeterSystem.geometricRepresentation Q.cs z v = -v) →
      let K := Kfw Q.cs Q.chi F16.Refl.SR z
      (K.filter fun A => A.card = 0).card = 1 ∧ (K.filter fun A => A.card = 1).card = 4 ∧ (∀ A ∈ K, A.card ≤ 1) ∧ SG2.rJ Q F16.Refl.SR z = 1 ∧ SG2.NF Q F16.Refl.SR z = 3

theorem unitProof_B2N : UNIT_B2N := by
  intro Q ν hm hc0 hc1 z hz K
  let χ' : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hc : IsCol χ' ν ![true, false] := fun k => by fin_cases k <;> assumption
  obtain ⟨-, ⟨hap, hBi, hlam, -⟩, -⟩ := unitProof_B2 Q.B Q.G Q.M Q.cs χ' ν hm hc0 hc1
  let b₀ : Q.B →₀ ℝ := B2L ν 2
  have hC := cB (M := Q.M) hm
  have hl : ∀ s : Fin 6, B2L ν s = vec ν (![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] s) := fun s => by
    fin_cases s
    · exact ((vec_neg _).trans (congrArg _ (vec_sr 1))).symm
    · exact (vec_sr 0).symm
    · change _ = vec ν ![r2, 1]; rw [vec_eq, Fin.sum_univ_two]; simp [ev2, B2L]
    · change _ = vec ν ![1, r2]; rw [vec_eq, Fin.sum_univ_two]; simp [ev2, B2L]
    · exact (vec_sr 1).symm
    · exact ((vec_neg _).trans (congrArg _ (vec_sr 0))).symm
  have hF : ∀ s : Fin 6, E3A.Flab Q.chi true (B2L ν s) = B2L ν s ↔ s = 2 ∨ s = 5 := fun s => by
    have h1 : ∀ s : Fin 6, fR (fun k l => ct (mB2 k l)) ![true, false] true ((![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) s) =
        (![-sr 1, sr 0, ![r2, 1], ![1, r2], sr 1, -sr 0] : Fin 6 → Fin 2 → Z2) s ↔ s = 2 ∨ s = 5 := by decide +kernel
    rw [← h1, hl]
    exact (Eq.congr_left (flab_vec (χ := χ') hC hc true _)).trans vec_inj.eq_iff
  have hlab : ∀ {b}, b ∈ aPos Q.cs → ∃ s, b = B2L ν s := fun {b} h => (hap b).1 h
  have hg0 : ({b₀} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi := gam_mk Q.chi (by rw [Finset.singleton_subset_iff]; exact (hap _).2 ⟨2, rfl⟩) fun a ha b hb hab =>
    absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
  have hzm : ∀ g : Q.G, ∀ v, CoxeterSystem.geometricRepresentation Q.cs (z * g) v = -CoxeterSystem.geometricRepresentation Q.cs g v := fun g v => by rw [map_mul]; exact hz _
  have hnj : ∀ k, Q.chi.colour k = true → k = ν.symm 0 := fun k hk => by
    obtain ⟨m, rfl⟩ := ν.symm.surjective k
    fin_cases m
    · rfl
    · exact absurd (hk.symm.trans hc1) (by simp)
  have hn2 : b₀ ≠ -simpleRoot (ν.symm 0) := fun h => absurd (hBi (show B2L ν 2 = B2L ν 5 from h)) (by decide)
  have hker : ∀ S ∈ gammaC Q.chi, ∀ g : Q.G, Kept Q.chi true z (PFace Q.chi true S g) ↔ S ⊆ {b₀} := fun S hS g => by
    rw [(unitProof_KEEP Q.B Q.G Q.M Q.cs Q.chi true S hS g z).1]
    have hSa : ∀ b ∈ S, b ∈ aPos Q.cs := fun b hb => Finset.mem_powerset.1 ((@Finset.mem_filter _ _ (_) _ _).1 hS).1 hb
    constructor
    · rintro ⟨h1, h2, h3⟩ b hb
      obtain ⟨s, rfl⟩ := hlab (hSa b hb)
      have hs5 : s ≠ 5 := by
        rintro rfl
        have h4 := h3 (ν.symm 0) hc0 hb
        rw [hzm] at h4
        have h5 : CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0)) = 0 := by
          have h1 : (2 : ℝ) • CoxeterSystem.geometricRepresentation Q.cs g (TWM.fundW Q.M (ν.symm 0)) = 0 := by rw [two_smul]; nth_rewrite 1 [← h4]; exact neg_add_cancel _
          exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
        have h6 := F16.Glue.geometricRepresentation_apply_injective Q.cs g (h5.trans (map_zero _).symm)
        have h7 := HXE1Aux.weight_pair Q.cs (ν.symm 0) (simpleRoot (ν.symm 0))
        rw [h6] at h7; unfold E1.formP at h7; rw [map_zero] at h7
        have h8 : (simpleRoot (ν.symm 0) : Q.B →₀ ℝ) (ν.symm 0) = 1 := Finsupp.single_eq_same
        rw [h8] at h7; simp at h7
      have h4 := h2 _ hb fun j hj h => hs5 (hBi (h.trans (by rw [hnj j hj]; rfl)))
      rw [hzm, neg_inj] at h4
      have h5 := lam_inj Q.chi true (F16.Glue.geometricRepresentation_apply_injective Q.cs g h4)
      rcases (hF s).1 h5.symm with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd rfl hs5
    · intro h
      have hfb : ∀ b ∈ S, E3A.Flab Q.chi true b = b := fun b hb => by rw [Finset.mem_singleton.1 (h hb)]; exact (hF 2).2 (Or.inl rfl)
      refine ⟨by ext b; exact (@Finset.mem_image _ _ (_) _ _ _).trans ⟨fun ⟨c, h1, h2⟩ => by rw [← h2, hfb c h1]; exact h1, fun h1 => ⟨b, h1, hfb b h1⟩⟩, fun b hb _ => by rw [hzm, hfb b hb], fun j hj hb => ?_⟩
      rw [hnj j hj] at hb; exact absurd (Finset.mem_singleton.1 (h hb)).symm hn2
  let Y : Bool × Bool → Finset (CPFVtx Q.B) := fun t => {⟨b₀, pB ν (√2 / 2 * bif t.1 then 1 else -1) (√2 / 2 * bif t.2 then 1 else -1)⟩}
  have hq : 0 < √2 / 2 := by have := s2p; positivity
  have hY : Function.Injective Y := fun s t h => by
    have h1 := congrArg CPFVtx.pt (Finset.singleton_injective h)
    obtain ⟨h2, h3⟩ := pBinj (h1 : pB ν _ _ = pB ν _ _)
    have h4 := mul_left_cancel₀ hq.ne' h2; have h5 := mul_left_cancel₀ hq.ne' h3
    obtain ⟨s1, s2'⟩ := s; obtain ⟨t1, t2⟩ := t
    revert h4 h5; cases s1 <;> cases s2' <;> cases t1 <;> cases t2 <;> norm_num
  have hl2 : E1.lamP Q.chi true b₀ = pB ν (√2 / 2 * 1) (√2 / 2 * (-1)) := (hlam 2).trans (by rw [mul_one, mul_neg, mul_one]; rfl)
  have hpf : ∀ g : Q.G, PFace Q.chi true {b₀} g = {⟨b₀, CoxeterSystem.geometricRepresentation Q.cs g (pB ν (√2 / 2 * 1) (√2 / 2 * (-1)))⟩} := fun g => by
    unfold PFace; rw [Finset.image_singleton, hl2]
  have hsg : ∀ a : ℝ, a = 1 ∨ a = -1 → ∃ t : Bool, a = bif t then 1 else -1 := fun a h => by rcases h with rfl | rfl; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have hsg' : ∀ t : Bool, (bif t then (1 : ℝ) else -1) = 1 ∨ (bif t then (1 : ℝ) else -1) = -1 := fun t => by cases t <;> simp
  have key := flat_count Q z (Finset.univ.image Y) ?_ ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (true, true))⟩ ?_ ?_
  · rw [Finset.card_image_of_injective _ hY] at key
    obtain ⟨h1, h2, h3, h4, h5⟩ := key
    refine ⟨h1, h2.trans (by decide), h3, h4, h5.trans ?_⟩
    rw [show (Finset.univ : Finset (Bool × Bool)).card = 4 by decide]; norm_num
  · intro h; obtain ⟨t, -, ht⟩ := Finset.mem_image.1 h; exact Finset.singleton_ne_empty _ ht
  · intro X
    constructor
    · rintro ⟨S, hS, g, rfl, hk⟩
      rcases Finset.subset_singleton_iff.1 ((hker S hS g).1 hk) with rfl | rfl
      · left; unfold PFace; rw [Finset.image_empty]
      · right
        obtain ⟨a, b, ha, hb, hab⟩ := orbB hm Q.cs g (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
        obtain ⟨s, rfl⟩ := hsg a ha; obtain ⟨t, rfl⟩ := hsg b hb
        refine Finset.mem_image.2 ⟨(s, t), Finset.mem_univ _, ?_⟩
        rw [hpf]; exact congrArg (fun p => ({⟨b₀, p⟩} : Finset (CPFVtx Q.B))) (hab _).symm
    · rintro (rfl | h)
      · have h0 : (∅ : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi := gam_mk Q.chi (by simp) (by simp)
        refine ⟨∅, h0, 1, by unfold PFace; rw [Finset.image_empty], ?_⟩
        unfold Kept; rw [Finset.image_empty]
      · obtain ⟨⟨s, t⟩, -, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨g, hg⟩ := reachB hm Q.cs (hsg' s) (hsg' t)
        have h1 : Y (s, t) = PFace Q.chi true {b₀} g := by
          rw [hpf]; exact congrArg (fun p => ({⟨b₀, p⟩} : Finset (CPFVtx Q.B))) (hg _).symm
        rw [h1]; exact ⟨_, hg0, g, rfl, (hker _ hg0 g).2 subset_rfl⟩
  · intro X hX X' hX' h
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hX; obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hX'
    exact Finset.eq_of_subset_of_card_le h (by rw [Finset.card_singleton, Finset.card_singleton])

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- The new faces of the block of `q` for the elliptic element `u`: a free face that is new at `q` with an element of the stabiliser at which it is realised. -/
def NewF {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (u : W) :
    Set (Finset (F16.CPFVtx B)) :=
  {X | ∃ S, R0.IsFree χ e S ∧ R7.IsNew χ e q S ∧ ∃ ζ ∈ R0B.Stab cs q, R0B.IsRealised χ e u ζ S ∧ X = PFace (Glue.toF16 χ) e S ζ}

section Star
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
set_option linter.unusedSectionVars false

/-- The product of the simple reflections of the nodes in `A`. -/
noncomputable def sA (cs : CoxeterSystem M W) (ν : B ≃ Fin n) (A : Finset (Fin n)) : W := cs.wordProd (A.toList.map ν.symm)

theorem repm (cs : CoxeterSystem M W) (g h : W) (v : B →₀ ℝ) : σ cs (g * h) v = σ cs g (σ cs h v) := by rw [map_mul]; rfl
theorem rep1 (cs : CoxeterSystem M W) (v : B →₀ ℝ) : σ cs 1 v = v := by rw [map_one]; rfl

theorem sa_word {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {c₀ : Fin n} (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (l : List (Fin n)) (hl : l.Nodup) (h0 : ∀ k ∈ l, k ≠ c₀) (v : B →₀ ℝ) :
    σ cs (cs.wordProd (l.map ν.symm)) v = v - ∑ k ∈ l.toFinset, E1.formP M (simpleRoot (ν.symm k)) v • (simpleRoot (ν.symm k) : B →₀ ℝ) := by
  induction l with
  | nil => rw [List.map_nil, cs.wordProd_nil, rep1]; simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have h3 : E1.formP M (simpleRoot (ν.symm a)) (∑ k ∈ l.toFinset, E1.formP M (simpleRoot (ν.symm k)) v • (simpleRoot (ν.symm k) : B →₀ ℝ)) = 0 := by
      rw [fsumR]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := List.mem_toFinset.1 hk
      rw [fsmulr, hC, hJ a k (h0 a List.mem_cons_self) (h0 k (List.mem_cons_of_mem _ hk')) (fun h => h1 (h ▸ hk')), map_zero, mul_zero]
    rw [List.map_cons, cs.wordProd_cons, repm, ih h2 fun k hk => h0 k (List.mem_cons_of_mem _ hk), refl_s, List.toFinset_cons, Finset.sum_insert fun h => h1 (List.mem_toFinset.1 h), gsubr, h3, sub_zero]
    abel

theorem sa_act {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {c₀ : Fin n} (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) {A : Finset (Fin n)} (hA : c₀ ∉ A) (v : B →₀ ℝ) :
    σ cs (sA cs ν A) v = v - ∑ k ∈ A, E1.formP M (simpleRoot (ν.symm k)) v • (simpleRoot (ν.symm k) : B →₀ ℝ) := by
  unfold sA
  rw [sa_word hC hJ A.toList A.nodup_toList (fun k hk h => hA (h ▸ Finset.mem_toList.1 hk)), Finset.toList_toFinset]

theorem sa_simple {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {c₀ : Fin n} (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) {A : Finset (Fin n)} (hA : c₀ ∉ A) {k : Fin n} (hk : k ≠ c₀) :
    σ cs (sA cs ν A) (simpleRoot (ν.symm k)) = if k ∈ A then -simpleRoot (ν.symm k) else simpleRoot (ν.symm k) := by
  rw [sa_act hC hJ hA]
  have h1 : ∀ m ∈ A, m ≠ k → E1.formP M (simpleRoot (ν.symm m)) (simpleRoot (ν.symm k)) • (simpleRoot (ν.symm m) : B →₀ ℝ) = 0 := fun m hm hmk => by
    rw [hC, hJ m k (fun h => hA (h ▸ hm)) hk hmk, map_zero, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem k h h1, f_self]; module
  · rw [Finset.sum_eq_zero fun m hm => h1 m hm fun h' => h (h' ▸ hm), sub_zero]

theorem omq (cs : CoxeterSystem M W) (k m : Fin n) : E1.formP M (simpleRoot (ν.symm k)) (TWM.fundW M (ν.symm m)) = if m = k then 1 else 0 := by
  rw [HXE1Aux.fsymm, HXE1Aux.weight_pair cs, sr_at]

theorem sa_om {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {c₀ : Fin n} (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) {A : Finset (Fin n)} (hA : c₀ ∉ A) :
    σ cs (sA cs ν A) (TWM.fundW M (ν.symm c₀)) = TWM.fundW M (ν.symm c₀) := by
  rw [sa_act hC hJ hA, Finset.sum_eq_zero, sub_zero]
  intro k hk
  rw [omq cs, ite_eq_right fun h : c₀ = k => hA (h ▸ hk), zero_smul]

theorem sa_sq {C : Fin n → Fin n → Z2} (hC : IsCart M ν C) {c₀ : Fin n} (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) {A : Finset (Fin n)} (hA : c₀ ∉ A) : sA cs ν A * sA cs ν A = 1 := by
  refine rep_inj (ν := ν) cs fun m => ?_
  rw [repm, rep1]
  generalize (simpleRoot (ν.symm m) : B →₀ ℝ) = v
  rw [sa_act hC hJ hA v, map_sub, map_sum, sa_act hC hJ hA v]
  have : ∑ k ∈ A, σ cs (sA cs ν A) (E1.formP M (simpleRoot (ν.symm k)) v • (simpleRoot (ν.symm k) : B →₀ ℝ)) = -∑ k ∈ A, E1.formP M (simpleRoot (ν.symm k)) v • (simpleRoot (ν.symm k) : B →₀ ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_smul, sa_simple hC hJ hA fun h => hA (h ▸ hk), ite_eq_left hk, smul_neg]
  rw [this]; abel

/-- An element that maps every simple root to a positive root is `1`. -/
theorem one_of_pos (cs : CoxeterSystem M W) {g : W} (h : ∀ k : Fin n, σ cs g (simpleRoot (ν.symm k)) ∈ positiveRoots cs) : g = 1 := by
  let x : B →₀ ℝ := ∑ k : Fin n, TWM.fundW M (ν.symm k)
  have hx : ∀ k : Fin n, 0 < E1.formP M (simpleRoot (ν.symm k)) x := fun k => by
    rw [fsumR, Finset.sum_congr rfl fun m _ => omq cs k m]; simp
  have hx' : ∀ b, 0 < E1.formP M (simpleRoot b) x := fun b => by have := hx (ν b); rwa [ν.symm_apply_apply] at this
  have h2 : ∀ k : Fin n, 0 < E1.formP M (simpleRoot (ν.symm k)) (σ cs g⁻¹ x) := fun k => by
    have h3 := dom_pos hx' (h k)
    have h4 : x = σ cs g (σ cs g⁻¹ x) := by rw [← repm, mul_inv_cancel, rep1]
    rw [h4, HXR5.fP_rep cs g] at h3; exact h3
  have h2' : ∀ b, 0 < E1.formP M (simpleRoot b) (σ cs g⁻¹ x) := fun b => by have := h2 (ν b); rwa [ν.symm_apply_apply] at this
  have hh : ∀ a b : B →₀ ℝ, 0 < E1.formP M a b → 0 < CoxeterMatrix.geometricForm M a b := fun a b h => (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).1 h
  exact inv_eq_one.1 (Glue.eq_one_of_mem_openChamber cs (x := x) (w := g⁻¹) (fun i => hh _ _ (hx' i)) fun i => hh _ _ (h2' i))

/-- Two vectors of the closed chamber in one orbit are equal. -/
theorem dom_eq (cs : CoxeterSystem M W) {x : B →₀ ℝ} {g : W} (h : ∀ k : Fin n, 0 ≤ E1.formP M (simpleRoot (ν.symm k)) x) (h' : ∀ k : Fin n, 0 ≤ E1.formP M (simpleRoot (ν.symm k)) (σ cs g x)) : σ cs g x = x := by
  have hh : ∀ y : B →₀ ℝ, (∀ k : Fin n, 0 ≤ E1.formP M (simpleRoot (ν.symm k)) y) → ∀ b, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot b) y := fun y h b => by
    have := h (ν b); rw [ν.symm_apply_apply] at this; exact nonneg_of_mul_nonneg_right this (by norm_num : (0 : ℝ) < 2)
  exact F9.Glue.eq_of_mem_closedChamber cs (hh x h) (hh _ h')

/-- The coordinate at `k` is the pairing with the fundamental weight. -/
theorem w_at (cs : CoxeterSystem M W) (k : Fin n) (v : B →₀ ℝ) : E1.formP M v (TWM.fundW M (ν.symm k)) = v (ν.symm k) := by
  rw [HXE1Aux.fsymm, HXE1Aux.weight_pair cs]

variable {C : Fin n → Fin n → Z2} {c₀ : Fin n} {N : ℕ} {P : Fin N → Fin n → Z2}

/-- The roots whose coordinate at the central node is `0` are the simple roots of the other nodes and their negatives. -/
def Ctr (c₀ : Fin n) (P : Fin N → Fin n → Z2) : Prop := ∀ i, P i c₀ = 0 ∨ nn (P i c₀) ∧ P i c₀ ≠ 0
def Ctr0 (c₀ : Fin n) (P : Fin N → Fin n → Z2) : Prop := ∀ i, P i c₀ = 0 → ∃ k, k ≠ c₀ ∧ P i = sr k

theorem stab_star (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hP : IsList C P) (h1 : Ctr c₀ P) (h0 : Ctr0 c₀ P) {t : ℝ} (ht : t ≠ 0) (g : W) :
    g ∈ R0B.Stab cs (t • TWM.fundW M (ν.symm c₀)) ↔ ∃ A : Finset (Fin n), c₀ ∉ A ∧ g = sA cs ν A := by
  constructor
  · intro hg
    have hg' : σ cs g (TWM.fundW M (ν.symm c₀)) = TWM.fundW M (ν.symm c₀) := by
      have : σ cs g (t • TWM.fundW M (ν.symm c₀)) = t • TWM.fundW M (ν.symm c₀) := hg
      rw [map_smul] at this; exact smul_right_injective _ ht this
    have hcoef : ∀ (h : W), σ cs h (TWM.fundW M (ν.symm c₀)) = TWM.fundW M (ν.symm c₀) → ∀ v, (σ cs h v) (ν.symm c₀) = v (ν.symm c₀) := fun h hh v => by
      rw [← w_at cs, ← w_at cs]; nth_rewrite 1 [← hh]; exact HXR5.fP_rep cs h _ _
    let A : Finset (Fin n) := Finset.univ.filter fun k => k ≠ c₀ ∧ -σ cs g (simpleRoot (ν.symm k)) ∈ positiveRoots cs
    have hA : c₀ ∉ A := fun h => (Finset.mem_filter.1 h).2.1 rfl
    refine ⟨A, hA, ?_⟩
    have key : g * sA cs ν A = 1 := one_of_pos (ν := ν) cs fun k => by
      have hrt : ∀ (h : W) k, σ cs h (simpleRoot (ν.symm k)) ∈ roots cs := fun h k => ⟨h, _, rfl⟩
      rw [repm]
      by_cases hk : k = c₀
      · subst hk
        have h3 : σ cs (g * sA cs ν A) (TWM.fundW M (ν.symm k)) = TWM.fundW M (ν.symm k) := by rw [repm, sa_om hC hJ hA, hg']
        rw [← repm]
        rcases (root_iff hC hP _).1 (hrt (g * sA cs ν A) k) with ⟨i, h4 | h4⟩
        · rw [h4]; exact (pos_iff hC hP _).2 ⟨i, rfl⟩
        · exfalso
          have h5 := hcoef _ h3 (simpleRoot (ν.symm k))
          rw [h4, sr_at, ite_eq_left rfl, Finsupp.neg_apply, vec_at] at h5
          have h6 : 0 ≤ ev (P i k) := by
            rcases h1 i with h | h
            · rw [h, map_zero]
            · exact ev_nn h.1
          linarith
      · rw [sa_simple hC hJ hA hk]
        split_ifs with hkA
        · rw [map_neg]; exact (Finset.mem_filter.1 hkA).2.2
        · rcases (root_iff hC hP _).1 (hrt g k) with ⟨i, h4 | h4⟩
          · rw [h4]; exact (pos_iff hC hP _).2 ⟨i, rfl⟩
          · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, by rw [h4, neg_neg]; exact (pos_iff hC hP _).2 ⟨i, rfl⟩⟩) hkA
    calc g = g * sA cs ν A * sA cs ν A := by rw [mul_assoc, sa_sq hC hJ hA, mul_one]
      _ = sA cs ν A := by rw [key, one_mul]
  · rintro ⟨A, hA, rfl⟩
    change σ cs _ (t • _) = t • _
    rw [map_smul, sa_om hC hJ hA]

/-- The class product of the class of the nodes other than `c₀`. -/
theorem sa_J (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) :
    χ.prod true = sA cs ν (Finset.univ.erase c₀) := by
  refine rep_inj (ν := ν) cs fun k => vext (ν := ν) fun m => ?_
  rw [sa_act hC hJ (Finset.notMem_erase _ _)]
  have hs : ∀ v : B →₀ ℝ, (∑ k ∈ Finset.univ.erase c₀, E1.formP M (simpleRoot (ν.symm k)) v • (simpleRoot (ν.symm k) : B →₀ ℝ)) (ν.symm m) = if m = c₀ then 0 else E1.formP M (simpleRoot (ν.symm m)) v := fun v => by
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, sr_at, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  rw [Finsupp.sub_apply, hs]
  by_cases hm : m = c₀
  · rw [ite_eq_left hm, sub_zero]; exact cJo cs χ true _ _ ((hc m).trans (by simp [hm]))
  · rw [ite_eq_right hm]; exact cJs cs χ true _ _ ((hc m).trans (by simp [hm]))

theorem sa_comm (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hP : IsList C P) (h1 : Ctr c₀ P) (h0 : Ctr0 c₀ P) {A A' : Finset (Fin n)} (hA : c₀ ∉ A) (hA' : c₀ ∉ A') :
    sA cs ν A * sA cs ν A' = sA cs ν A' * sA cs ν A := by
  obtain ⟨A₂, h2, h3⟩ := (stab_star hC hJ hP h1 h0 one_ne_zero (sA cs ν A * sA cs ν A')).1 (by
    change σ cs _ ((1 : ℝ) • _) = _; rw [one_smul, repm, sa_om hC hJ hA', sa_om hC hJ hA])
  have h4 := sa_sq (cs := cs) hC hJ h2
  rw [← h3] at h4
  have h5 := eq_inv_of_mul_eq_one_left h4
  rw [mul_inv_rev, ← eq_inv_of_mul_eq_one_left (sa_sq (cs := cs) hC hJ hA), ← eq_inv_of_mul_eq_one_left (sa_sq (cs := cs) hC hJ hA')] at h5
  exact h5

/-- Every face without a fixed label that is stable under `F` is realised at every element of the stabiliser. -/
theorem real_star (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hP : IsList C P) (h1 : Ctr c₀ P) (h0 : Ctr0 c₀ P) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀))
    {A : Finset (Fin n)} (hA : c₀ ∉ A) {S : Finset (B →₀ ℝ)} (hS : R0.IsFree χ true S) : R0B.IsRealised χ true (sA cs ν (Finset.univ.erase c₀)) (sA cs ν A) S := by
  intro b hb
  have h2 : R0B.conj (sA cs ν (Finset.univ.erase c₀)) (sA cs ν A) = χ.prod true := by
    unfold R0B.conj
    rw [mul_assoc, sa_comm hC hJ hP h1 h0 (Finset.notMem_erase _ _) hA, inv_mul_cancel_left, sa_J hC hJ hc]
  rw [h2, HXW4DAux.flab_move cs χ true b fun j hj h => hS.2.2 j hj (h ▸ hb)]
  have := lam_cK cs χ true b
  exact (neg_eq_iff_eq_neg.2 this).symm

/-- The first simple facts on `λ_b` for the element `sA A`. -/
theorem sa_lam (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) {A : Finset (Fin n)} (hA : c₀ ∉ A) (b : B →₀ ℝ) :
    σ cs (sA cs ν A) (E1.lamP (Glue.toF16 χ) true b) = E1.lamP (Glue.toF16 χ) true b - ∑ k ∈ A, b (ν.symm k) • (simpleRoot (ν.symm k) : B →₀ ℝ) := by
  rw [sa_act hC hJ hA]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [lamP_s cs χ hc, ite_eq_left (by simpa using fun h : k = c₀ => hA (h ▸ hk))]

/-- Two elements of the stabiliser move `λ_b` to the same point if and only if they agree on the support of `b` in `J`. -/
theorem sa_lam_eq (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) {A A' : Finset (Fin n)} (hA : c₀ ∉ A) (hA' : c₀ ∉ A') (b : B →₀ ℝ) :
    σ cs (sA cs ν A) (E1.lamP (Glue.toF16 χ) true b) = σ cs (sA cs ν A') (E1.lamP (Glue.toF16 χ) true b) ↔ ∀ k, b (ν.symm k) ≠ 0 → (k ∈ A ↔ k ∈ A') := by
  rw [sa_lam hC hJ hc hA, sa_lam hC hJ hc hA', sub_right_inj]
  have hs : ∀ (A : Finset (Fin n)) m, (∑ k ∈ A, b (ν.symm k) • (simpleRoot (ν.symm k) : B →₀ ℝ)) (ν.symm m) = if m ∈ A then b (ν.symm m) else 0 := fun A m => by
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, sr_at, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  constructor
  · intro h k hk
    have h2 := DFunLike.congr_fun h (ν.symm k)
    rw [hs, hs] at h2
    by_cases h3 : k ∈ A <;> by_cases h4 : k ∈ A' <;> simp [h3, h4] at h2 ⊢ <;> exact hk (by first | exact h2 | exact h2.symm)
  · intro h
    refine vext (ν := ν) fun k => ?_
    rw [hs, hs]
    by_cases hk : b (ν.symm k) = 0
    · simp [hk]
    · simp only [h k hk]

/-- The pairing of the root with the coordinates `x` with `λ_b`, `b` with the coordinates `y`. -/
def dl (c₀ : Fin n) (x y : Fin n → Z2) : Z2 := ∑ k, x k * if k = c₀ then -y k else y k

theorem f_lam (cs : CoxeterSystem M W) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) (x y : Fin n → Z2) :
    E1.formP M (vec ν x) (E1.lamP (Glue.toF16 χ) true (vec ν y)) = ev (dl c₀ x y) := by
  unfold dl
  rw [f_vec, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lamP_s cs χ hc, map_mul, vec_at]
  by_cases h : k = c₀ <;> simp [h]

end Star

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- A table of the free faces: labels `lab`, compatibility `cmp`, the map `F` as `fl`, and the list `fs` of the free faces. All entries are tested by exact finite computations. -/
def Tab {n N L m : ℕ} (C : Fin n → Fin n → Z2) (c₀ : Fin n) (P : Fin N → Fin n → Z2) (lab : Fin L → Fin n → Z2) (cmp : Fin L → Fin L → Bool) (fl : Fin L → Fin L) (fs : Fin m → Finset (Fin L)) : Prop :=
  (∀ a, IsLb P (lab a) ∧ ∀ k, k ≠ c₀ → lab a ≠ -sr k) ∧ (∀ i, ∃ a, P i = lab a) ∧ (∃ a, -sr c₀ = lab a) ∧ Function.Injective lab ∧
    (∀ a b, a ≠ b → cp C (fun k => decide (k ≠ c₀)) 10 true (lab a) (lab b) = some (cmp a b)) ∧ (∀ a, fR C (fun k => decide (k ≠ c₀)) true (lab a) = lab (fl a) ∧ fl (fl a) = a) ∧
    (∀ T : Finset (Fin L), ((∀ a ∈ T, fl a ∈ T) ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → cmp a b = true) ↔ ∃ i, T = fs i) ∧ Function.Injective fs

/-- The set of labels number `i` of the table. -/
noncomputable def SS {B : Type} [Fintype B] {n L m : ℕ} (ν : B ≃ Fin n) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (i : Fin m) : Finset (B →₀ ℝ) := (fs i).image fun a => vec ν (lab a)

/-- The nodes of `J` in the support of the labels of the face number `i`. -/
def sp {n L m : ℕ} (c₀ : Fin n) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (i : Fin m) : Finset (Fin n) := Finset.univ.filter fun k => k ≠ c₀ ∧ ∃ a ∈ fs i, lab a k ≠ 0

/-- The face number `i` is new at `-ω`. -/
def nwT {n N L m : ℕ} (c₀ : Fin n) (P : Fin N → Fin n → Z2) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (i : Fin m) : Prop := ∀ p, P p c₀ ≠ 0 → ∃ a ∈ fs i, dl c₀ (P p) (lab a) ≠ 0
instance {n N L m : ℕ} (c₀ : Fin n) (P : Fin N → Fin n → Z2) (lab : Fin L → Fin n → Z2) (fs : Fin m → Finset (Fin L)) (i : Fin m) : Decidable (nwT c₀ P lab fs i) := by unfold nwT; infer_instance

section Blk
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
  {C : Fin n → Fin n → Z2} {c₀ : Fin n} {N L m : ℕ} {P : Fin N → Fin n → Z2} {lab : Fin L → Fin n → Z2} {cmp : Fin L → Fin L → Bool} {fl : Fin L → Fin L} {fs : Fin m → Finset (Fin L)}
set_option linter.unusedSectionVars false

theorem mem_SS (hT : Tab C c₀ P lab cmp fl fs) (i : Fin m) (a : Fin L) : vec ν (lab a) ∈ SS ν lab fs i ↔ a ∈ fs i := by
  unfold SS; rw [Finset.mem_image]
  exact ⟨fun ⟨b, hb, h⟩ => hT.2.2.2.1 (vec_inj h) ▸ hb, fun h => ⟨a, h, rfl⟩⟩

theorem lab_ex (hC : IsCart M ν C) (hP : IsList C P) (hT : Tab C c₀ P lab cmp fl fs) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) (hn : ∀ k, k ≠ c₀ → b ≠ -simpleRoot (ν.symm k)) : ∃ a, b = vec ν (lab a) := by
  obtain ⟨x, ⟨i, rfl⟩ | ⟨k, rfl⟩, rfl⟩ := (lb_iff hC hP b).1 hb
  · obtain ⟨a, h⟩ := hT.2.1 i; exact ⟨a, by rw [h]⟩
  · by_cases hk : k = c₀
    · obtain ⟨a, h⟩ := hT.2.2.1; exact ⟨a, by rw [hk, h]⟩
    · exact absurd (by rw [vec_neg, vec_sr]) (hn k hk)

theorem free_tab (hC : IsCart M ν C) (hP : IsList C P) (hT : Tab C c₀ P lab cmp fl fs) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) (S : Finset (B →₀ ℝ)) :
    R0.IsFree χ true S ↔ ∃ i, S = SS ν lab fs i := by
  have hlab : ∀ a, vec ν (lab a) ∈ F16.aPos cs := fun a => (lb_iff hC hP _).2 ⟨_, (hT.1 a).1, rfl⟩
  have hF : ∀ a, E3A.Flab (Glue.toF16 χ) true (vec ν (lab a)) = vec ν (lab (fl a)) := fun a => by rw [flab_vec hC hc, (hT.2.2.2.2.2.1 a).1]
  have hcm : ∀ a b, a ≠ b → (F16.Compat (Glue.toF16 χ) (vec ν (lab a)) (vec ν (lab b)) ↔ cmp a b = true) := fun a b hab =>
    cp_spec hC hc 10 true _ _ (hlab a) (hlab b) (fun h => hab (hT.2.2.2.1 h)) _ (hT.2.2.2.2.1 a b hab)
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hsub, hcom⟩ : S ⊆ F16.aPos cs ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat (Glue.toF16 χ) a b := by
      unfold F16.gammaC at h1; have h := (@Finset.mem_filter _ _ (_) _ _).1 h1; exact ⟨Finset.mem_powerset.1 h.1, h.2⟩
    let T : Finset (Fin L) := Finset.univ.filter fun a => vec ν (lab a) ∈ S
    have hmT : ∀ a, a ∈ T ↔ vec ν (lab a) ∈ S := fun a => by simp [T]
    obtain ⟨i, hi⟩ := (hT.2.2.2.2.2.2.1 T).1 ⟨fun a ha => (hmT _).2 (by
      rw [← hF]
      have : E3A.Flab (Glue.toF16 χ) true (vec ν (lab a)) ∈ (S : Set (B →₀ ℝ)) := h2 ▸ Set.mem_image_of_mem _ ((hmT a).1 ha)
      exact this), fun a ha b hb hab => (hcm a b hab).1 (hcom _ ((hmT a).1 ha) _ ((hmT b).1 hb) fun h => hab (hT.2.2.2.1 (vec_inj h)))⟩
    refine ⟨i, ?_⟩
    ext b
    constructor
    · intro hb
      obtain ⟨a, rfl⟩ := lab_ex hC hP hT (hsub hb) fun k hk h => h3 _ ((hc k).trans (by simpa using hk)) (h ▸ hb)
      rw [mem_SS hT, ← hi, hmT]; exact hb
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      rw [← hi] at ha; exact (hmT a).1 ha
  · rintro ⟨i, rfl⟩
    obtain ⟨h1, h2⟩ := (hT.2.2.2.2.2.2.1 (fs i)).2 ⟨i, rfl⟩
    refine ⟨gam_mk (Glue.toF16 χ) (fun b hb => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb; exact hlab a) fun b hb b' hb' hbb => ?_, ?_, fun j hj h => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb; obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
      have hne : a ≠ a' := fun h => hbb (by rw [h])
      exact (hcm a a' hne).2 (h2 a ha a' ha' hne)
    · ext b
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
        rw [hF]; exact Finset.mem_coe.2 ((mem_SS hT _ _).2 (h1 a ha))
      · intro hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        exact ⟨_, Finset.mem_coe.2 ((mem_SS hT i _).2 (h1 a ha)), by rw [hF, (hT.2.2.2.2.2.1 a).2]⟩
    · obtain ⟨k, rfl⟩ := ν.symm.surjective j
      obtain ⟨a, ha, h2⟩ := Finset.mem_image.1 h
      have hk : k ≠ c₀ := by have := (hc k).symm.trans hj; simpa using this
      exact (hT.1 a).2 k hk ((vneg_iff _ _).1 h2)

theorem nq_pos (cs : CoxeterSystem M W) (hC : IsCart M ν C) (hP : IsList C P) (h1 : Ctr c₀ P) : R0.NQ cs (TWM.fundW M (ν.symm c₀)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun γ ⟨h2, h3⟩ => ?_
  obtain ⟨i, rfl⟩ := (pos_iff hC hP γ).1 h2
  rw [w_at cs, vec_at] at h3
  rcases h1 i with h | h
  · rw [h, map_zero] at h3; exact lt_irrefl _ h3
  · exact absurd (ev_nn h.1) h3.not_ge

theorem nq_neg (cs : CoxeterSystem M W) (hC : IsCart M ν C) (hP : IsList C P) (h1 : Ctr c₀ P) (γ : B →₀ ℝ) : γ ∈ R0.NQ cs (-TWM.fundW M (ν.symm c₀)) ↔ ∃ i, P i c₀ ≠ 0 ∧ γ = vec ν (P i) := by
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨i, rfl⟩ := (pos_iff hC hP γ).1 h2
    rw [fneg, w_at cs, vec_at] at h3
    exact ⟨i, fun h => by rw [h, map_zero] at h3; norm_num at h3, rfl⟩
  · rintro ⟨i, h, rfl⟩
    refine ⟨(pos_iff hC hP _).2 ⟨i, rfl⟩, ?_⟩
    rw [fneg, w_at cs, vec_at]
    have h2 := ev_nn ((h1 i).resolve_left h).1
    have h3 : ev (P i c₀) ≠ 0 := fun h' => h (ev_zero.1 h')
    have := lt_of_le_of_ne h2 h3.symm
    linarith

theorem new_pos (hC : IsCart M ν C) (hP : IsList C P) (h1 : Ctr c₀ P) (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : R7.IsNew χ true (TWM.fundW M (ν.symm c₀)) S := fun γ hγ => by
  rw [nq_pos cs hC hP h1] at hγ; exact absurd hγ (Set.notMem_empty _)

theorem new_neg (hC : IsCart M ν C) (hP : IsList C P) (h1 : Ctr c₀ P) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) (i : Fin m) :
    R7.IsNew χ true (-TWM.fundW M (ν.symm c₀)) (SS ν lab fs i) ↔ nwT c₀ P lab fs i := by
  constructor
  · intro h p hp
    by_contra h2; push_neg at h2
    refine h _ ((nq_neg cs hC hP h1 _).2 ⟨p, hp, rfl⟩) ⟨((pos_iff hC hP _).2 ⟨p, rfl⟩).1, fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [f_lam cs hc, h2 a ha, map_zero]
  · rintro h γ hγ ⟨-, h2⟩
    obtain ⟨p, hp, rfl⟩ := (nq_neg cs hC hP h1 _).1 hγ
    obtain ⟨a, ha, h3⟩ := h p hp
    have := h2 _ (Finset.mem_image_of_mem _ ha)
    rw [f_lam cs hc] at this
    exact h3 (ev_zero.1 this)

theorem mem_pf (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) (g : W) (z : F16.CPFVtx B) : z ∈ PFace (Glue.toF16 χ) true S g ↔ ∃ b ∈ S, (⟨b, σ cs g (E1.lamP (Glue.toF16 χ) true b)⟩ : F16.CPFVtx B) = z := by
  unfold PFace; exact @Finset.mem_image _ _ (_) _ _ _

theorem pface_star (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hT : Tab C c₀ P lab cmp fl fs) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀))
    {A A' : Finset (Fin n)} (hA : c₀ ∉ A) (hA' : c₀ ∉ A') (i i' : Fin m) :
    PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A) = PFace (Glue.toF16 χ) true (SS ν lab fs i') (sA cs ν A') ↔ i = i' ∧ A ∩ sp c₀ lab fs i = A' ∩ sp c₀ lab fs i := by
  have hr : ∀ (S : Finset (B →₀ ℝ)) (g : W) (b : B →₀ ℝ), b ∈ S ↔ ∃ y, (⟨b, y⟩ : F16.CPFVtx B) ∈ PFace (Glue.toF16 χ) true S g := fun S g b => by
    constructor
    · intro h; exact ⟨_, (mem_pf χ S g _).2 ⟨b, h, rfl⟩⟩
    · rintro ⟨y, h⟩; obtain ⟨b', h1, h2⟩ := (mem_pf χ S g _).1 h; have h3 : b' = b := congrArg F16.CPFVtx.root h2; exact h3 ▸ h1
  constructor
  · intro h
    have h1 : i = i' := hT.2.2.2.2.2.2.2 (by
      ext a; rw [← mem_SS (ν := ν) hT, ← mem_SS (ν := ν) hT, hr _ (sA cs ν A), hr _ (sA cs ν A'), h])
    subst h1
    refine ⟨rfl, ?_⟩
    ext k
    rw [Finset.mem_inter, Finset.mem_inter]
    refine and_congr_left fun hk => ?_
    obtain ⟨hk1, a, ha, hak⟩ := (Finset.mem_filter.1 hk).2
    have h2 : (⟨vec ν (lab a), σ cs (sA cs ν A) (E1.lamP (Glue.toF16 χ) true (vec ν (lab a)))⟩ : F16.CPFVtx B) ∈ PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A') := by
      rw [← h]; exact (mem_pf χ _ _ _).2 ⟨_, (mem_SS hT _ _).2 ha, rfl⟩
    obtain ⟨b, hb, h3⟩ := (mem_pf χ _ _ _).1 h2
    have h4 : b = vec ν (lab a) := congrArg F16.CPFVtx.root h3
    have h5 := congrArg F16.CPFVtx.pt h3
    rw [h4] at h5
    exact ((sa_lam_eq hC hJ hc hA hA' _).1 h5.symm) k (by rw [vec_at]; exact fun h => hak (ev_zero.1 h))
  · rintro ⟨rfl, h⟩
    have key : ∀ b ∈ SS ν lab fs i, σ cs (sA cs ν A) (E1.lamP (Glue.toF16 χ) true b) = σ cs (sA cs ν A') (E1.lamP (Glue.toF16 χ) true b) := ?_
    · ext z; rw [mem_pf, mem_pf]
      exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, by rw [← key b h1]; exact h2⟩, fun ⟨b, h1, h2⟩ => ⟨b, h1, by rw [key b h1]; exact h2⟩⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    refine (sa_lam_eq hC hJ hc hA hA' _).2 fun k hk => ?_
    rw [vec_at] at hk
    by_cases hk0 : k = c₀
    · subst hk0; exact ⟨fun h => absurd h hA, fun h => absurd h hA'⟩
    have h2 : k ∈ sp c₀ lab fs i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0, a, ha, fun h => hk (by rw [h, map_zero])⟩
    have h3 := Finset.ext_iff.1 h k
    rw [Finset.mem_inter, Finset.mem_inter] at h3
    exact ⟨fun h' => (h3.1 ⟨h', h2⟩).1, fun h' => (h3.2 ⟨h', h2⟩).1⟩

/-- The number of the faces `[S, ζ]` with `S` in a part of the table. -/
theorem cnt_core (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hT : Tab C c₀ P lab cmp fl fs) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀)) (nw : Finset (Fin m)) :
    {X | ∃ i ∈ nw, ∃ A : Finset (Fin n), c₀ ∉ A ∧ X = PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A)}.ncard = ∑ i ∈ nw, 2 ^ (sp c₀ lab fs i).card := by
  let D : Finset (Σ _ : Fin m, Finset (Fin n)) := nw.sigma fun i => (sp c₀ lab fs i).powerset
  have hsp : ∀ i A, A ⊆ sp c₀ lab fs i → c₀ ∉ A := fun i A h h' => (Finset.mem_filter.1 (h h')).2.1 rfl
  have h3 : {X | ∃ i ∈ nw, ∃ A : Finset (Fin n), c₀ ∉ A ∧ X = PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A)} =
      (fun x : Σ _ : Fin m, Finset (Fin n) => PFace (Glue.toF16 χ) true (SS ν lab fs x.1) (sA cs ν x.2)) '' (D : Set _) := by
    ext X
    constructor
    · rintro ⟨i, hi, A, hA, rfl⟩
      refine ⟨⟨i, A ∩ sp c₀ lab fs i⟩, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hi, Finset.mem_powerset.2 Finset.inter_subset_right⟩), ?_⟩
      refine (pface_star hC hJ hT hc (fun h => hA (Finset.mem_inter.1 h).1) hA i i).2 ⟨rfl, ?_⟩
      rw [Finset.inter_assoc, Finset.inter_self]
    · rintro ⟨⟨i, A⟩, hx, rfl⟩
      obtain ⟨hi, hA⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
      exact ⟨i, hi, A, hsp i A (Finset.mem_powerset.1 hA), rfl⟩
  rw [h3, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_sigma]
  · exact Finset.sum_congr rfl fun i _ => Finset.card_powerset _
  · rintro ⟨i, A⟩ hx ⟨i', A'⟩ hx' h
    have hA := Finset.mem_powerset.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hx)).2
    have hA' := Finset.mem_powerset.1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hx')).2
    obtain ⟨h4, h5⟩ := (pface_star hC hJ hT hc (hsp i A hA) (hsp i' A' hA') i i').1 h
    subst h4
    rw [Finset.inter_eq_left.2 hA, Finset.inter_eq_left.2 hA'] at h5
    change A = A' at h5
    rw [h5]

/-- The labels of a face. -/
def rts {B : Type} [Fintype B] (X : Finset (F16.CPFVtx B)) : Set (B →₀ ℝ) := {b | ∃ y, (⟨b, y⟩ : F16.CPFVtx B) ∈ X}

theorem rts_pf (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) (g : W) : rts (PFace (Glue.toF16 χ) true S g) = (S : Set (B →₀ ℝ)) := by
  ext b
  constructor
  · rintro ⟨y, h⟩; obtain ⟨b', h1, h2⟩ := (mem_pf χ S g _).1 h; have h3 : b' = b := congrArg F16.CPFVtx.root h2; exact h3 ▸ h1
  · intro h; exact ⟨_, (mem_pf χ S g _).2 ⟨b, h, rfl⟩⟩

/-- The new faces of a block by the table, and their number. -/
theorem newf_card (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hP : IsList C P) (h1 : Ctr c₀ P) (h0 : Ctr0 c₀ P) (hT : Tab C c₀ P lab cmp fl fs) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀))
    {t : ℝ} (ht : t ≠ 0) (nw : Finset (Fin m)) (hnw : ∀ i, R7.IsNew χ true (t • TWM.fundW M (ν.symm c₀)) (SS ν lab fs i) ↔ i ∈ nw) :
    (∀ X, X ∈ NewF χ true (t • TWM.fundW M (ν.symm c₀)) (sA cs ν (Finset.univ.erase c₀)) ↔ ∃ i ∈ nw, ∃ A : Finset (Fin n), c₀ ∉ A ∧ X = PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A)) ∧
    (NewF χ true (t • TWM.fundW M (ν.symm c₀)) (sA cs ν (Finset.univ.erase c₀))).ncard = ∑ i ∈ nw, 2 ^ (sp c₀ lab fs i).card ∧
    ∀ (R : Set (B →₀ ℝ) → Prop) (rr : Finset (Fin m)), (∀ i, R (SS ν lab fs i) ↔ i ∈ rr) →
      {X ∈ NewF χ true (t • TWM.fundW M (ν.symm c₀)) (sA cs ν (Finset.univ.erase c₀)) | R (rts X)}.ncard = ∑ i ∈ nw ∩ rr, 2 ^ (sp c₀ lab fs i).card := by
  have h2 : ∀ X, X ∈ NewF χ true (t • TWM.fundW M (ν.symm c₀)) (sA cs ν (Finset.univ.erase c₀)) ↔ ∃ i ∈ nw, ∃ A : Finset (Fin n), c₀ ∉ A ∧ X = PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A) := fun X => by
    constructor
    · rintro ⟨S, hS, hN, ζ, hζ, -, rfl⟩
      obtain ⟨i, rfl⟩ := (free_tab hC hP hT hc S).1 hS
      obtain ⟨A, hA, rfl⟩ := (stab_star hC hJ hP h1 h0 ht ζ).1 hζ
      exact ⟨i, (hnw i).1 hN, A, hA, rfl⟩
    · rintro ⟨i, hi, A, hA, rfl⟩
      have hS := (free_tab hC hP hT hc _).2 ⟨i, rfl⟩
      exact ⟨_, hS, (hnw i).2 hi, _, (stab_star hC hJ hP h1 h0 ht _).2 ⟨A, hA, rfl⟩, real_star hC hJ hP h1 h0 hc hA hS, rfl⟩
  refine ⟨h2, ?_, fun R rr hrr => ?_⟩
  · rw [← cnt_core (cs := cs) hC hJ hT hc nw]; exact congrArg _ (Set.ext h2)
  · rw [← cnt_core (cs := cs) hC hJ hT hc (nw ∩ rr)]
    refine congrArg _ (Set.ext fun X => ?_)
    rw [Set.mem_ofPred_eq, h2]
    constructor
    · rintro ⟨⟨i, hi, A, hA, rfl⟩, h⟩
      rw [rts_pf, hrr] at h; exact ⟨i, Finset.mem_inter.2 ⟨hi, h⟩, A, hA, rfl⟩
    · rintro ⟨i, hi, A, hA, rfl⟩
      exact ⟨⟨i, (Finset.mem_inter.1 hi).1, A, hA, rfl⟩, by rw [rts_pf, hrr]; exact (Finset.mem_inter.1 hi).2⟩

/-- Containment of two faces of the table. -/
theorem pf_sub (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hT : Tab C c₀ P lab cmp fl fs) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀))
    {A A' : Finset (Fin n)} (hA : c₀ ∉ A) (hA' : c₀ ∉ A') (i i' : Fin m) :
    PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A) ⊆ PFace (Glue.toF16 χ) true (SS ν lab fs i') (sA cs ν A') ↔ fs i ⊆ fs i' ∧ A ∩ sp c₀ lab fs i = A' ∩ sp c₀ lab fs i := by
  constructor
  · intro h
    have h1 : fs i ⊆ fs i' := fun a ha => by
      obtain ⟨b, hb, h3⟩ := (mem_pf χ _ _ _).1 (h ((mem_pf χ _ _ _).2 ⟨_, (mem_SS (ν := ν) hT i a).2 ha, rfl⟩))
      have h4 : b = vec ν (lab a) := congrArg F16.CPFVtx.root h3
      rw [h4] at hb; exact (mem_SS hT _ _).1 hb
    have h2 : PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A) = PFace (Glue.toF16 χ) true (SS ν lab fs i) (sA cs ν A') := by
      have key : ∀ b ∈ SS ν lab fs i, σ cs (sA cs ν A) (E1.lamP (Glue.toF16 χ) true b) = σ cs (sA cs ν A') (E1.lamP (Glue.toF16 χ) true b) := fun b hb => by
        obtain ⟨b', hb', h3⟩ := (mem_pf χ _ _ _).1 (h ((mem_pf χ _ _ _).2 ⟨b, hb, rfl⟩))
        have h4 : b' = b := congrArg F16.CPFVtx.root h3
        have h5 := congrArg F16.CPFVtx.pt h3
        rw [h4] at h5; exact h5.symm
      ext z; rw [mem_pf, mem_pf]
      exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, by rw [← key b h1]; exact h2⟩, fun ⟨b, h1, h2⟩ => ⟨b, h1, by rw [key b h1]; exact h2⟩⟩
    exact ⟨h1, ((pface_star hC hJ hT hc hA hA' i i).1 h2).2⟩
  · rintro ⟨h1, h2⟩
    rw [(pface_star hC hJ hT hc hA hA' i i).2 ⟨rfl, h2⟩]
    intro z hz
    obtain ⟨b, hb, rfl⟩ := (mem_pf χ _ _ _).1 hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact (mem_pf χ _ _ _).2 ⟨_, (mem_SS hT _ _).2 (h1 ha), rfl⟩

end Blk

end REM3

namespace REM3

open F26
open scoped Classical

local notation "σ" => CoxeterSystem.geometricRepresentation

/-- Two pairs `(S, g)`, `(S', g')` give the same face if and only if `S = S'` and the points agree. -/
theorem pf_eq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {S S' : Finset (B →₀ ℝ)} {g g' : W} :
    PFace (Glue.toF16 χ) true S g = PFace (Glue.toF16 χ) true S' g' ↔ S = S' ∧ K2.SameFace χ true S g g' := by
  have hm : ∀ (S : Finset (B →₀ ℝ)) (g : W) (z : F16.CPFVtx B), z ∈ PFace (Glue.toF16 χ) true S g ↔ ∃ b ∈ S, (⟨b, σ cs g (E1.lamP (Glue.toF16 χ) true b)⟩ : F16.CPFVtx B) = z := fun S g z => by
    unfold PFace; exact @Finset.mem_image _ _ (_) _ _ _
  constructor
  · intro h
    have key : ∀ {S S' : Finset (B →₀ ℝ)} {g g' : W}, PFace (Glue.toF16 χ) true S g = PFace (Glue.toF16 χ) true S' g' → ∀ b ∈ S, b ∈ S' ∧ σ cs g' (E1.lamP (Glue.toF16 χ) true b) = σ cs g (E1.lamP (Glue.toF16 χ) true b) := fun {S S' g g'} h b hb => by
      have h1 := (hm S g _).2 ⟨b, hb, rfl⟩
      rw [h] at h1
      obtain ⟨b', h2, h3⟩ := (hm S' g' _).1 h1
      have h4 : b' = b := congrArg F16.CPFVtx.root h3
      have h5 := congrArg F16.CPFVtx.pt h3
      rw [h4] at h2 h5; exact ⟨h2, h5⟩
    exact ⟨Finset.Subset.antisymm (fun b hb => (key h b hb).1) fun b hb => (key h.symm b hb).1, fun b hb => (key h b hb).2⟩
  · rintro ⟨rfl, h⟩
    ext z; rw [hm, hm]
    exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, by rw [h b h1]; exact h2⟩, fun ⟨b, h1, h2⟩ => ⟨b, h1, by rw [← h b h1]; exact h2⟩⟩

theorem kept_st {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {S : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC (Glue.toF16 χ)) (g w : W) :
    Kept (Glue.toF16 χ) true w (PFace (Glue.toF16 χ) true S g) ↔ K2.IsStable χ true w g S := by
  rw [(unitProof_KEEP B W M cs (Glue.toF16 χ) true S hS g w).1]
  unfold K2.IsStable
  have hm : ∀ {g : W} {x : B →₀ ℝ}, σ cs (w * g) x = σ cs w (σ cs g x) := fun {g x} => by rw [map_mul]; rfl
  have h1 : S.image (E3A.Flab (Glue.toF16 χ) true) = S ↔ E3A.Flab (Glue.toF16 χ) true '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) := by
    rw [← Finset.coe_inj, Finset.coe_image]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨h1.1 a, fun x hx hj => hm.symm.trans (b x hx hj), fun j hj hx => hm.symm.trans (c j hj hx)⟩
  · rintro ⟨a, b, c⟩; exact ⟨h1.2 a, fun x hx hj => hm.trans (b x hx hj), fun j hj hx => hm.trans (c j hj hx)⟩

section Tot
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} {ν : B ≃ Fin n}
  {C : Fin n → Fin n → Z2} {c₀ : Fin n} {N : ℕ} {P : Fin N → Fin n → Z2}
set_option linter.unusedSectionVars false

/-- A vector orthogonal to `α_J` is a multiple of `ω`. -/
theorem line_om (cs : CoxeterSystem M W) {y : B →₀ ℝ} (h : ∀ k, k ≠ c₀ → E1.formP M (simpleRoot (ν.symm k)) y = 0) : y = E1.formP M (simpleRoot (ν.symm c₀)) y • TWM.fundW M (ν.symm c₀) :=
  nondeg' (ν := ν) cs fun k => by
    rw [fsmulr, omq cs]
    by_cases hk : k = c₀
    · subst hk; simp
    · rw [h k hk, ite_eq_right (Ne.symm hk), mul_zero]

theorem fix_J (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (y : B →₀ ℝ) :
    σ cs (sA cs ν (Finset.univ.erase c₀)) y = y ↔ ∀ k, k ≠ c₀ → E1.formP M (simpleRoot (ν.symm k)) y = 0 := by
  rw [sa_act hC hJ (Finset.notMem_erase _ _), sub_eq_self]
  constructor
  · intro h k hk
    have h2 := DFunLike.congr_fun h (ν.symm k)
    rw [Finsupp.finsetSum_apply] at h2
    simp only [Finsupp.smul_apply, sr_at, smul_eq_mul, mul_ite, mul_one, mul_zero] at h2
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)] at h2
    exact h2
  · intro h
    exact Finset.sum_eq_zero fun k hk => by rw [h k (Finset.mem_erase.1 hk).1, zero_smul]

/-- All faces kept by `F ∘ w`, `w` the product of the reflections of `J`, by the two blocks of `ω` and `-ω`. -/
theorem tot_star (hirr : IsIrreducible M) (hC : IsCart M ν C) (hJ : ∀ k l, k ≠ c₀ → l ≠ c₀ → k ≠ l → C k l = 0) (hP : IsList C P) (h1 : Ctr c₀ P) (h0 : Ctr0 c₀ P) {χ : Bicolouring cs} (hc : IsCol χ ν fun k => decide (k ≠ c₀))
    (hom : ∀ k, k ≠ c₀ → ∀ t : ℝ, TWM.fundW M (ν.symm k) ≠ t • TWM.fundW M (ν.symm c₀)) (g₀ : W) (hg₀ : σ cs g₀ (TWM.fundW M (ν.symm c₀)) = -TWM.fundW M (ν.symm c₀)) :
    let w := sA cs ν (Finset.univ.erase c₀)
    let ω := TWM.fundW M (ν.symm c₀)
    (∀ g : W, ∀ k, k ≠ c₀ → σ cs (R0B.conj w g) (TWM.fundW M (ν.symm k)) ≠ TWM.fundW M (ν.symm k)) ∧
    (∀ g : W, (∀ k, k ≠ c₀ → E1.formP M (simpleRoot (ν.symm k)) (σ cs g ω) = 0) → σ cs g ω = ω ∨ σ cs g ω = -ω) ∧
    R0B.conj w g₀ = w ∧
    (∀ X ∈ KeptF (Glue.toF16 χ) true w, ∃ S g, R0.IsFree χ true S ∧ X = PFace (Glue.toF16 χ) true S g ∧ K2.IsStable χ true w g S) ∧
    (KeptF (Glue.toF16 χ) true w).ncard = (NewF χ true ω w).ncard + (NewF χ true (-ω) w).ncard ∧
    ∀ R : Set (B →₀ ℝ) → Prop, {X ∈ KeptF (Glue.toF16 χ) true w | R (rts X)}.ncard = {X ∈ NewF χ true ω w | R (rts X)}.ncard + {X ∈ NewF χ true (-ω) w | R (rts X)}.ncard := by
  intro w ω
  have hω : ∀ k, 0 ≤ E1.formP M (simpleRoot (ν.symm k)) ω := fun k => by rw [omq cs]; split_ifs <;> norm_num
  have hωk : ∀ m k, 0 ≤ E1.formP M (simpleRoot (ν.symm k)) (TWM.fundW M (ν.symm m)) := fun m k => by rw [omq cs]; split_ifs <;> norm_num
  have hω1 : E1.formP M (simpleRoot (ν.symm c₀)) ω = 1 := by rw [omq cs, ite_eq_left rfl]
  have hω0 : ω ≠ 0 := fun h => by rw [h] at hω1; unfold E1.formP at hω1; simp at hω1
  have hωp : 0 < E1.formP M ω ω := by
    have := Glue.geometricForm_pos cs ω hω0
    exact mul_pos (by norm_num) this
  have ii : ∀ (g : W) v, σ cs g⁻¹ (σ cs g v) = v := fun g v => by rw [← repm, inv_mul_cancel, rep1]
  have ii' : ∀ (g : W) v, σ cs g (σ cs g⁻¹ v) = v := fun g v => by rw [← repm, mul_inv_cancel, rep1]
  have hne : ω ≠ -ω := fun h => hω0 (by
    have h2 : (2 : ℝ) • ω = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel ω
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num))
  have hw : σ cs w ω = ω := sa_om hC hJ (Finset.notMem_erase _ _)
  have r1 : ∀ g : W, ∀ k, k ≠ c₀ → σ cs (R0B.conj w g) (TWM.fundW M (ν.symm k)) ≠ TWM.fundW M (ν.symm k) := fun g k hk h => by
    have h2 : σ cs w (σ cs g (TWM.fundW M (ν.symm k))) = σ cs g (TWM.fundW M (ν.symm k)) := by
      unfold R0B.conj at h; rw [repm, repm] at h
      nth_rewrite 2 [← h]; rw [ii']
    have h3 := line_om cs ((fix_J hC hJ _).1 h2)
    set t := E1.formP M (simpleRoot (ν.symm c₀)) (σ cs g (TWM.fundW M (ν.symm k)))
    have h4 : ∀ (t : ℝ) (g : W), 0 ≤ t → TWM.fundW M (ν.symm k) = σ cs g (t • ω) → False := fun t g ht h => by
      refine hom k hk t ?_
      rw [h]
      refine dom_eq (ν := ν) cs (fun m => by rw [fsmulr]; exact mul_nonneg ht (hω m)) fun m => by rw [← h]; exact hωk k m
    have h5 : TWM.fundW M (ν.symm k) = σ cs g⁻¹ (t • ω) := by rw [← h3, ii]
    rcases le_total 0 t with ht | ht
    · exact h4 t _ ht h5
    · refine h4 (-t) (g⁻¹ * g₀) (by linarith) ?_
      rw [repm, map_smul, hg₀, smul_neg, neg_smul, neg_neg]; exact h5
  have r2 : ∀ g : W, (∀ k, k ≠ c₀ → E1.formP M (simpleRoot (ν.symm k)) (σ cs g ω) = 0) → σ cs g ω = ω ∨ σ cs g ω = -ω := fun g h => by
    have h2 := line_om cs h
    set t := E1.formP M (simpleRoot (ν.symm c₀)) (σ cs g ω)
    have h3 : E1.formP M (σ cs g ω) (σ cs g ω) = E1.formP M ω ω := HXR5.fP_rep cs g _ _
    rw [h2, fsmulr, HXE1Aux.fsymm, fsmulr] at h3
    have h4 : (t - 1) * (t + 1) = 0 := by
      have h5 : (t * t - 1) * E1.formP M ω ω = 0 := by linear_combination h3
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linear_combination h6
      · exact absurd h6 hωp.ne'
    rcases mul_eq_zero.1 h4 with h5 | h5
    · left; rw [h2, show t = 1 by linarith, one_smul]
    · right; rw [h2, show t = -1 by linarith, neg_one_smul]
  have hg₀' : σ cs g₀⁻¹ ω = -ω := by
    have := ii g₀ ω; rw [hg₀, map_neg] at this; exact neg_eq_iff_eq_neg.1 this
  have r3 : R0B.conj w g₀ = w := by
    obtain ⟨A, hA, h2⟩ := (stab_star hC hJ hP h1 h0 one_ne_zero (R0B.conj w g₀)).1 (by
      change σ cs _ ((1 : ℝ) • ω) = (1 : ℝ) • ω; rw [one_smul]; unfold R0B.conj; rw [repm, repm, hg₀, map_neg, hw, map_neg, hg₀', neg_neg])
    rw [h2]
    have : A = Finset.univ.erase c₀ := by
      ext k; rw [Finset.mem_erase]
      refine ⟨fun h => ⟨fun h' => hA (h' ▸ h), Finset.mem_univ _⟩, fun ⟨hk, _⟩ => ?_⟩
      by_contra hkA
      have h3 : σ cs (R0B.conj w g₀) (simpleRoot (ν.symm k)) = simpleRoot (ν.symm k) := by rw [h2, sa_simple hC hJ hA hk, ite_eq_right hkA]
      have h4 : σ cs w (σ cs g₀ (simpleRoot (ν.symm k))) = σ cs g₀ (simpleRoot (ν.symm k)) := by
        unfold R0B.conj at h3; rw [repm, repm] at h3
        nth_rewrite 2 [← h3]; rw [ii']
      have h5 := line_om cs ((fix_J hC hJ _).1 h4)
      set t := E1.formP M (simpleRoot (ν.symm c₀)) (σ cs g₀ (simpleRoot (ν.symm k)))
      have h6 : (simpleRoot (ν.symm k) : B →₀ ℝ) = -(t • ω) := by rw [← ii g₀ (simpleRoot (ν.symm k)), h5, map_smul, hg₀', smul_neg]
      have h7 : E1.formP M (simpleRoot (ν.symm k)) (simpleRoot (ν.symm k)) = 2 := f_self _
      nth_rewrite 2 [h6] at h7
      rw [fneg, fsmulr, omq cs, ite_eq_right (Ne.symm hk)] at h7
      norm_num at h7
    rw [this]
  refine ⟨r1, r2, r3, ?_⟩
  have hJc : ∀ j, χ.colour j = true → ∃ k, k ≠ c₀ ∧ j = ν.symm k := fun j hj => by
    obtain ⟨k, rfl⟩ := ν.symm.surjective j
    exact ⟨k, by have := (hc k).symm.trans hj; simpa using this, rfl⟩
  have hgen : ∀ γ ∈ roots cs, (∃ y : B →₀ ℝ, σ cs w y = y ∧ E1.formP M γ y ≠ 0) → E1.formP M γ ω ≠ 0 := fun γ _ ⟨y, hy, h⟩ h' => h (by
    rw [line_om cs ((fix_J hC hJ _).1 hy), fsmulr, h', mul_zero])
  have hcard : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨ν.symm c₀⟩
  have K2' := K2.unitProof_K2 B W M cs hirr hcard χ true w ω hw hgen
  have K4' := K4.unitProof_K4 B W M cs hirr hcard χ true w ω hw hgen
  -- stable faces that are new at `s • ω` are the new faces of the block
  have hfree : ∀ {S : Finset (B →₀ ℝ)} {g : W}, S ∈ F16.gammaC (Glue.toF16 χ) → K2.IsStable χ true w g S → R0.IsFree χ true S := fun {S g} hS h => by
    refine ⟨hS, h.1, fun j hj hjS => ?_⟩
    obtain ⟨k, hk, rfl⟩ := hJc j hj
    refine r1 g k hk ?_
    unfold R0B.conj; rw [repm, repm, h.2.2 _ hj hjS, ii]
  have hreal : ∀ {S : Finset (B →₀ ℝ)} {g : W}, R0.IsFree χ true S → R0B.IsRealised χ true w g S → K2.IsStable χ true w g S := fun {S g} hS h => by
    refine ⟨hS.2.1, fun b hb _ => ?_, fun j hj h' => absurd h' (hS.2.2 j hj)⟩
    have := h b hb
    unfold R0B.conj at this; rw [repm, repm] at this
    rw [← ii' g (σ cs w _), this, map_neg]
  have hreal' : ∀ {S : Finset (B →₀ ℝ)} {ζ : W}, R0.IsFree χ true S → R0B.IsRealised χ true w ζ S → K2.IsStable χ true w (g₀ * ζ) S := fun {S ζ} hS h => by
    refine hreal hS fun b hb => ?_
    have h2 : R0B.conj w (g₀ * ζ) = R0B.conj w ζ := by
      have h3 : R0B.conj w (g₀ * ζ) = R0B.conj (R0B.conj w g₀) ζ := by unfold R0B.conj; group
      rw [h3, r3]
    rw [h2]; exact h b hb
  let τ : Finset (F16.CPFVtx B) → Finset (F16.CPFVtx B) := fun X => X.map ⟨fun z => ⟨z.root, σ cs g₀ z.pt⟩, fun z z' h => by
    have h2 := congrArg F16.CPFVtx.root h; have h3 := congrArg F16.CPFVtx.pt h
    have h4 : z.pt = z'.pt := by rw [← ii g₀ z.pt, ← ii g₀ z'.pt]; exact congrArg _ h3
    cases z; cases z'; simp only at h2 h4; rw [h2, h4]⟩
  have hτi : Function.Injective τ := Finset.map_injective _
  have hτ : ∀ S ζ, τ (PFace (Glue.toF16 χ) true S ζ) = PFace (Glue.toF16 χ) true S (g₀ * ζ) := fun S ζ => by
    ext z
    rw [Finset.mem_map, mem_pf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (mem_pf χ S ζ y).1 hy
      exact ⟨b, hb, congrArg (F16.CPFVtx.mk b) (repm cs _ _ _)⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, (mem_pf χ S ζ _).2 ⟨b, hb, rfl⟩, congrArg (F16.CPFVtx.mk b) (repm cs _ _ _).symm⟩
  have hstab : ∀ {t : ℝ}, t ≠ 0 → ∀ {ζ : W}, ζ ∈ R0B.Stab cs (t • ω) → ∀ {S}, R0.IsFree χ true S → R0B.IsRealised χ true w ζ S := fun {t} ht {ζ} hζ {S} hS => by
    obtain ⟨A, hA, rfl⟩ := (stab_star hC hJ hP h1 h0 ht ζ).1 hζ
    exact real_star hC hJ hP h1 h0 hc hA hS
  have hset : KeptF (Glue.toF16 χ) true w = NewF χ true ω w ∪ τ '' NewF χ true (-ω) w := by
    ext X
    constructor
    · rintro ⟨S, hS, g, rfl, hk⟩
      have hst := (kept_st χ hS g w).1 hk
      obtain ⟨-, qA, ⟨g', hsf, hg'⟩, hnew, -⟩ := K2' S g hS hst
      have hX : PFace (Glue.toF16 χ) true S g = PFace (Glue.toF16 χ) true S g' := (pf_eq χ).2 ⟨rfl, hsf⟩
      have hst' : K2.IsStable χ true w g' S := (kept_st χ hS g' w).1 (hX ▸ hk)
      have hF := hfree hS hst'
      have hq : ∀ k, k ≠ c₀ → E1.formP M (simpleRoot (ν.symm k)) (σ cs g'⁻¹ ω) = 0 := fun k hk => by
        rw [hg']
        exact K4' qA ⟨g'⁻¹, hg'⟩ g' (by rw [← hg', ii']) ⟨S, g', hS, hst', hg', hnew⟩ _ ((hc k).trans (by simpa using hk)) (r1 g' k hk)
      rcases r2 _ hq with h | h
      · left
        have hs : g' ∈ R0B.Stab cs ω := by change σ cs g' ω = ω; nth_rewrite 1 [← h]; exact ii' _ _
        exact ⟨S, hF, fun γ hγ => hnew γ (by rw [← hg', h]; exact hγ), g', hs, hstab one_ne_zero (by rw [one_smul]; exact hs) hF, hX⟩
      · right
        have hs : g₀⁻¹ * g' ∈ R0B.Stab cs (-ω) := by change σ cs _ (-ω) = -ω; rw [repm, ← h, ii', hg₀', h]
        refine ⟨_, ⟨S, hF, fun γ hγ => hnew γ (by rw [← hg', h]; exact hγ), g₀⁻¹ * g', hs, hstab (neg_ne_zero.2 one_ne_zero) (by rw [neg_one_smul]; exact hs) hF, rfl⟩, ?_⟩
        rw [hτ, mul_inv_cancel_left, hX]
    · rintro (⟨S, hS, -, ζ, -, hr, rfl⟩ | ⟨_, ⟨S, hS, -, ζ, -, hr, rfl⟩, rfl⟩)
      · exact ⟨S, hS.1, ζ, rfl, (kept_st χ hS.1 ζ w).2 (hreal hS hr)⟩
      · rw [hτ]; exact ⟨S, hS.1, _, rfl, (kept_st χ hS.1 _ w).2 (hreal' hS hr)⟩
  have hfin : ∀ (t : W → W) (q : B →₀ ℝ), (NewF χ true q w).Finite := fun _ q => by
    have : (Set.range fun x : ↥(F16.gammaC (Glue.toF16 χ)) × W => PFace (Glue.toF16 χ) true x.1.1 x.2).Finite := Set.finite_range _
    refine this.subset ?_
    rintro X ⟨S, hS, -, ζ, -, -, rfl⟩; exact ⟨(⟨S, hS.1⟩, ζ), rfl⟩
  have hdis : Disjoint (NewF χ true ω w) (τ '' NewF χ true (-ω) w) := by
    rw [Set.disjoint_left]
    rintro X ⟨S, hS, hN, ζ, hζ, hr, rfl⟩ ⟨_, ⟨S', hS', hN', ζ', hζ', hr', rfl⟩, h⟩
    rw [hτ] at h
    obtain ⟨rfl, hsf⟩ := (pf_eq χ).1 h.symm
    obtain ⟨-, qA, -, -, huniq, -, -⟩ := K2' S ζ hS.1 (hreal hS hr)
    have a1 := huniq ω ⟨ζ, fun _ _ => rfl, by have : σ cs ζ ω = ω := hζ; nth_rewrite 1 [← this]; exact ii _ _⟩ hN
    have a2 := huniq (-ω) ⟨g₀ * ζ', hsf, by
      have h3 : σ cs ζ' (-ω) = -ω := hζ'
      rw [mul_inv_rev, repm, hg₀']; nth_rewrite 1 [← h3]; exact ii _ _⟩ hN'
    exact hne (a1.trans a2.symm)
  have hrt : ∀ X, rts (τ X) = rts X := fun X => by
    ext b
    constructor
    · rintro ⟨y, h⟩; obtain ⟨z, hz, h2⟩ := Finset.mem_map.1 h
      have h3 : z.root = b := congrArg F16.CPFVtx.root h2
      exact ⟨z.pt, by rw [← h3]; exact hz⟩
    · rintro ⟨y, h⟩; exact ⟨σ cs g₀ y, Finset.mem_map.2 ⟨_, h, rfl⟩⟩
  have gen : ∀ R : Set (B →₀ ℝ) → Prop, {X ∈ KeptF (Glue.toF16 χ) true w | R (rts X)}.ncard = {X ∈ NewF χ true ω w | R (rts X)}.ncard + {X ∈ NewF χ true (-ω) w | R (rts X)}.ncard := fun R => by
    have h1 : {X ∈ KeptF (Glue.toF16 χ) true w | R (rts X)} = {X ∈ NewF χ true ω w | R (rts X)} ∪ τ '' {X ∈ NewF χ true (-ω) w | R (rts X)} := by
      rw [hset]; ext X
      constructor
      · rintro ⟨h | ⟨Y, h, rfl⟩, h2⟩
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨Y, ⟨h, hrt Y ▸ h2⟩, rfl⟩
      · rintro (⟨h, h2⟩ | ⟨Y, ⟨h, h2⟩, rfl⟩)
        · exact ⟨Or.inl h, h2⟩
        · exact ⟨Or.inr ⟨Y, h, rfl⟩, (hrt Y).symm ▸ h2⟩
    rw [h1, Set.ncard_union_eq (hdis.mono (Set.sep_subset _ _) (Set.image_mono (Set.sep_subset _ _))) ((hfin id _).subset (Set.sep_subset _ _)) (((hfin id _).subset (Set.sep_subset _ _)).image _), Set.ncard_image_of_injective _ hτi]
  refine ⟨fun X hX => ?_, by have := gen fun _ => True; simpa using this, gen⟩
  obtain ⟨S, hS, g, rfl, hk⟩ := hX
  have hst := (kept_st χ hS g w).1 hk
  exact ⟨S, g, hfree hS hst, rfl, hst⟩

end Tot

end REM3

