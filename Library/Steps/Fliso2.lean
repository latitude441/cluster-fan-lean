/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Holall
public import Library.Steps.Viii10b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open FANCHAR (Lists mem_ap)
open HXT41 (levIdx)
/-! ## Part 1: the belt of clusters -/
section Comb
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- The colour of the nodes of `I_t`: `I_t = I_0` (colour `false`) for `t` even and `I_t = I_1` (colour `true`) for `t` odd. -/
def ct (t : ℤ) : Bool := decide (t % 2 = 1)

/-- The label `-α_j`. -/
noncomputable def nl (cs : CoxeterSystem M W) (j : B) : Lbl cs := ⟨-simpleRoot j, F44.Vert.neg_simpleRoot_mem_aPos cs j⟩

/-- The label of the place `(t, j)`, `j ∈ I_t`: the place `(0, i)` has the label `-α_i`, the place `(-1, k)` has the label `-α_k`, and the label of `(t + 2, j)` is the shift `x⁺` of the label `x` of `(t, j)`. -/
noncomputable def lb (χ : Bicolouring cs) (t : ℤ) (j : B) : Lbl cs := (upE χ ^ ((t + 1) / 2)) (nl cs j)

/-- The set `O_t`, as a list over the nodes: the labels of `(t, j)`, `j ∈ I_t`, and of `(t - 1, l)`, `l ∈ I_{t+1}`. -/
noncomputable def OO (χ : Bicolouring cs) (t : ℤ) (j : B) : B →₀ ℝ := if χ.colour j = ct t then (lb χ t j).1 else (lb χ (t - 1) j).1

/-- `O_t` after the flips at the labels of `(t - 1, l)`, `l ∈ J`: these labels are replaced by those of `(t + 1, l)`. -/
noncomputable def OJ (χ : Bicolouring cs) (t : ℤ) (J : Finset B) (j : B) : B →₀ ℝ := if j ∈ J then (lb χ (t + 1) j).1 else OO χ t j

/-- `Γ_{ij} = 2 cos(π / m_ij)` -/
noncomputable def gam (M : CoxeterMatrix B) (i j : B) : ℝ := 2 * Real.cos (Real.pi / M i j)

/-- the printed exchange matrix of `O_t` -/
noncomputable def BB (χ : Bicolouring cs) (t : ℤ) : Matrix B B ℝ := Matrix.of fun i j =>
  if χ.colour i ≠ ct t ∧ χ.colour j = ct t then -gam M i j else if χ.colour i = ct t ∧ χ.colour j ≠ ct t then gam M i j else 0

/-- the linear map `M_{t, K}`: `(M v)_l = -v_l` for `l ∈ I_{t+1}` and `(M v)_j = v_j + ∑_{l ∈ K} Γ_{jl} v_l` for `j ∈ I_t` -/
noncomputable def Mt (χ : Bicolouring cs) (t : ℤ) (K : Finset B) : Matrix B B ℝ := Matrix.of fun i l =>
  if χ.colour i = ct (t + 1) then (if l = i then -1 else 0) else (if l = i then 1 else 0) + if l ∈ K then gam M i l else 0

variable (cs χ) in
theorem zp (m : ℤ) : ∃ n : ℕ, upE χ ^ m = upE χ ^ n := by
  refine ⟨(m % (orderOf (upE χ) : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (orderOf_pos (upE χ)).ne')), zpow_mod_orderOf]

theorem ct_add_one (t : ℤ) : ct (t + 1) = !ct t := by
  unfold ct
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; rfl
  · rw [show (t + 1) % 2 = 0 by omega, h]; rfl
theorem ct_ne {t : ℤ} {b : Bool} : b ≠ ct t ↔ b = ct (t + 1) := by rw [ct_add_one]; cases b <;> cases ct t <;> decide
theorem ct_even (m : ℤ) : ct (2 * m) = false := by unfold ct; rw [show 2 * m % 2 = 0 by omega]; rfl
theorem ct_odd (m : ℤ) : ct (2 * m - 1) = true := by unfold ct; rw [show (2 * m - 1) % 2 = 1 by omega]; rfl
theorem ct_odd' (m : ℤ) : ct (2 * m + 1) = true := by unfold ct; rw [show (2 * m + 1) % 2 = 1 by omega]; rfl

variable (hM : IsIrreducible M)

/-- the list `(±α_j)` with `+` on `S` -/
noncomputable def sg (cs : CoxeterSystem M W) (S : Finset B) (j : B) : Lbl cs := if j ∈ S then ⟨simpleRoot j, F44.Vert.simpleRoot_mem_aPos cs j⟩ else nl cs j

theorem lb_even (m : ℤ) (j : B) : lb χ (2 * m) j = (upE χ ^ m) (nl cs j) := by unfold lb; rw [show (2 * m + 1) / 2 = m by omega]
theorem lb_odd (m : ℤ) (j : B) : lb χ (2 * m - 1) j = (upE χ ^ m) (nl cs j) := by unfold lb; rw [show (2 * m - 1 + 1) / 2 = m by omega]

theorem up_black {j : B} (h : χ.colour j = true) : upE χ (nl cs j) = ⟨simpleRoot j, F44.Vert.simpleRoot_mem_aPos cs j⟩ := by
  have h1 : bt cs χ j = simpleRoot j := by unfold bt; rw [ite_eq_right (by simp [h])]
  have h2 : tl cs χ j = -simpleRoot j := by unfold tl; rw [ite_eq_left h]
  have h3 := congrFun (RR_tl (χ := χ)) j
  unfold RR at h3; rw [h2, h1] at h3
  exact Subtype.ext h3
theorem up_white {j : B} (h : χ.colour j = false) : upE χ ⟨simpleRoot j, F44.Vert.simpleRoot_mem_aPos cs j⟩ = nl cs j := by
  have h1 : bt cs χ j = -simpleRoot j := by unfold bt; rw [ite_eq_left h]
  have h2 : tl cs χ j = simpleRoot j := by unfold tl; rw [ite_eq_right (by simp [h])]
  have h3 := congrFun (RR_tl (χ := χ)) j
  unfold RR at h3; rw [h2, h1] at h3
  exact Subtype.ext h3
theorem OJ_even (m : ℤ) {S : Finset B} (hS : ∀ j ∈ S, χ.colour j = true) (j : B) : OJ χ (2 * m) S j = ((upE χ ^ m) (sg cs S j)).1 := by
  unfold OJ sg
  split_ifs with h
  · rw [show 2 * m + 1 = 2 * (m + 1) - 1 by ring, lb_odd, zpow_add_one, Equiv.Perm.mul_apply, up_black (hS j h)]
  · unfold OO; rw [ct_even]
    split_ifs with h2
    · rw [lb_even]
    · rw [lb_odd]

/-- the white nodes outside `S` -/
def wc (χ : Bicolouring cs) (S : Finset B) : Finset B := Finset.univ.filter fun j => χ.colour j = false ∧ j ∉ S

theorem OJ_odd (m : ℤ) {S : Finset B} (j : B) : OJ χ (2 * m - 1) S j = ((upE χ ^ m) (sg cs (wc χ S) j)).1 := by
  unfold OJ sg wc
  by_cases h : j ∈ S
  · rw [ite_eq_left h, ite_eq_right (by simp [h]), show 2 * m - 1 + 1 = 2 * m by ring, lb_even]
  · rw [ite_eq_right h]; unfold OO; rw [ct_odd]
    cases h2 : χ.colour j
    · rw [ite_eq_right (by simp), ite_eq_left (by simp [h, h2]), show 2 * m - 1 - 1 = 2 * (m - 1) by ring, lb_even, ← up_white h2, ← Equiv.Perm.mul_apply, ← zpow_add_one, sub_add_cancel]
    · rw [ite_eq_left rfl, ite_eq_right (by simp [h2]), lb_odd]

include hM in
theorem cp_of {a : B → B →₀ ℝ} (ha : Lists χ a) {i j : B} (h : i ≠ j) : Compat χ (a i) (a j) := by
  have h1 := ((F76.OneSheet.isCluster_iff cs χ _).1 ha.2).1
  rw [F44.Bridge.mem_gammaC_iff] at h1
  exact h1.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) fun e => h (ha.1 e)

include hM in
theorem sg_list {S : Finset B} {c : Bool} (hS : ∀ j ∈ S, χ.colour j = c) : Lists χ fun j => (sg cs S j).1 := by
  have hv : ∀ j, (sg cs S j).1 = if j ∈ S then simpleRoot j else -simpleRoot j := fun j => by unfold sg nl; split_ifs <;> rfl
  have hsr : ∀ i j : B, i ≠ j → (simpleRoot j : B →₀ ℝ) i = 0 := fun i j h => by simp [simpleRoot, Finsupp.single_apply, h.symm]
  have hs1 : ∀ i : B, (simpleRoot i : B →₀ ℝ) i = 1 := fun i => by simp [simpleRoot]
  have hz : ∀ i j, i ≠ j → (sg cs S j).1 i = 0 := fun i j h => by rw [hv]; split_ifs <;> simp [hsr i j h]
  have hinj : Function.Injective fun j => (sg cs S j).1 := fun i j h => by
    by_contra hij
    have h1 := DFunLike.congr_fun h i
    simp only [hz i j hij] at h1
    rw [hv] at h1; split_ifs at h1 <;> simp [hs1] at h1
  have hn : ∀ i j, i ≠ j → i ∉ S → Compat χ (sg cs S i).1 (sg cs S j).1 := fun i j hij hi => by
    rw [hv i, ite_eq_right hi]
    exact (F49.C1Api.compat_neg_simple cs χ i _ (sg cs S j).2).2 (hz i j hij)
  refine lists_of cs χ hinj (fun j => (sg cs S j).2) fun i j hij => ?_
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [hv i, hv j, ite_eq_left hi, ite_eq_left hj]
      cases c
      · have := cp_of hM (lists_tl cs χ hM) hij
        unfold tl at this
        rwa [ite_eq_right (by simp [hS i hi]), ite_eq_right (by simp [hS j hj])] at this
      · have := cp_of hM (lists_bt cs χ hM) hij
        unfold bt at this
        rwa [ite_eq_right (by simp [hS i hi]), ite_eq_right (by simp [hS j hj])] at this
    · exact (F44.Bridge.compat_symm cs hM χ (sg cs S i).2 (sg cs S j).2 fun h => hij (hinj h)).2 (hn j i hij.symm hj)
  · exact hn i j hij hi

include hM in
theorem sh_list {a : B → Lbl cs} (ha : Lists χ fun j => (a j).1) (n : ℕ) : Lists χ fun j => ((upE χ ^ n) (a j)).1 := iter_list hM ha n

include hM in
theorem zsh_list {a : B → Lbl cs} (ha : Lists χ fun j => (a j).1) (m : ℤ) : Lists χ fun j => ((upE χ ^ m) (a j)).1 := by
  obtain ⟨n, hn⟩ := zp cs χ m; rw [hn]; exact sh_list hM ha n

theorem par (t : ℤ) : (∃ m, t = 2 * m) ∨ ∃ m, t = 2 * m - 1 := by
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · exact Or.inl ⟨t / 2, by omega⟩
  · exact Or.inr ⟨(t + 1) / 2, by omega⟩

include hM in
theorem OJ_list {t : ℤ} {J : Finset B} (hJ : ∀ j ∈ J, χ.colour j = ct (t + 1)) : Lists χ (OJ χ t J) := by
  rcases par t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ct_odd'] at hJ
    rw [funext (OJ_even m hJ)]; exact zsh_list hM (sg_list hM hJ) m
  · rw [sub_add_cancel, ct_even] at hJ
    rw [funext (OJ_odd m)]
    exact zsh_list hM (sg_list hM (c := false) fun j hj => by unfold wc at hj; simp at hj; exact hj.1) m

theorem OJ_empty (t : ℤ) : OJ χ t ∅ = OO χ t := funext fun j => by unfold OJ; rw [ite_eq_right (by simp)]

theorem OJ_full (t : ℤ) {J : Finset B} (hJ : ∀ j, j ∈ J ↔ χ.colour j = ct (t + 1)) : OJ χ t J = OO χ (t + 1) := funext fun j => by
  unfold OJ
  split_ifs with h
  · unfold OO; rw [ite_eq_left ((hJ j).1 h)]
  · have h1 : χ.colour j ≠ ct (t + 1) := fun e => h ((hJ j).2 e)
    have h2 : χ.colour j = ct t := by by_contra h3; exact h1 (ct_ne.1 h3)
    unfold OO; rw [ite_eq_left h2, ite_eq_right h1, add_sub_cancel_right]

include hM in
theorem OO_list (t : ℤ) : Lists χ (OO χ t) := by rw [← OJ_empty]; exact OJ_list hM (by simp)

theorem lb_add_two (t : ℤ) (j : B) : lb χ (t + 2) j = upE χ (lb χ t j) := by
  unfold lb; rw [show (t + 2 + 1) / 2 = 1 + (t + 1) / 2 by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]

theorem ct_add_two (t : ℤ) : ct (t + 2) = ct t := by rw [show t + 2 = t + 1 + 1 by ring, ct_add_one, ct_add_one, Bool.not_not]

theorem OO_add_two (t : ℤ) : OO χ (t + 2) = RR χ (OO χ t) := funext fun j => by
  unfold RR OO; rw [ct_add_two]
  split_ifs
  · rw [lb_add_two]; rfl
  · rw [show t + 2 - 1 = t - 1 + 2 by ring, lb_add_two]; rfl

theorem OO_zero : OO χ 0 = O := funext fun j => by
  rw [← OJ_empty, show (0:ℤ) = 2 * 0 by ring, OJ_even 0 (by simp), zpow_zero]; unfold sg nl O; simp

theorem lb_ne (t : ℤ) (j : B) : lb χ (t + 2) j ≠ lb χ t j := fun h => by
  rw [lb_add_two] at h
  have h2 : (upE χ) (nl cs j) = nl cs j := by
    unfold lb at h
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm, zpow_add_one, Equiv.Perm.mul_apply] at h
    exact (upE χ ^ ((t + 1) / 2)).injective h
  have h3 : ∀ j : B, (simpleRoot j : B →₀ ℝ) ≠ -simpleRoot j := fun j h => by
    have := DFunLike.congr_fun h j; simp [simpleRoot] at this; linarith
  cases hc : χ.colour j
  · have h4 := up_white hc
    rw [← h2] at h4
    exact h3 j (Subtype.ext_iff.1 ((upE χ).injective h4))
  · rw [up_black hc] at h2
    exact h3 j (Subtype.ext_iff.1 h2)

include hM in
theorem OJ_flip {t : ℤ} {J : Finset B} (hJ : ∀ j ∈ J, χ.colour j = ct (t + 1)) {l : B} (hl : χ.colour l = ct (t + 1)) (hlJ : l ∉ J) : IsFlipAt χ (OJ χ t J) (OJ χ t (insert l J)) l := by
  refine ⟨OJ_list hM hJ, OJ_list hM fun j hj => ?_, fun i hi => ?_, fun h => ?_⟩
  · rcases Finset.mem_insert.1 hj with rfl | h
    · exact hl
    · exact hJ j h
  · unfold OJ; simp [hi]
  · unfold OJ at h
    rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right hlJ] at h
    unfold OO at h
    rw [ite_eq_right (ct_ne.2 hl)] at h
    exact lb_ne (t - 1) l (by rw [show t - 1 + 2 = t + 1 by ring]; exact Subtype.ext h)
end Comb
end FLISO2
end

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open FANCHAR (Lists mem_ap)
open HXT41 (levIdx)
section Comb2
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (hM : IsIrreducible M)

include hM in
theorem lev_up (b : Lbl cs) : (levIdx χ (upE χ b).1 : ℤ) ≡ levIdx χ b.1 + 2 [ZMOD (χ.order : ℤ) + 2] := by
  obtain ⟨h1, ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩⟩ := FANDET.lev_R cs χ hM b.2
  · rw [upE_apply, up_val, h3]; push_cast; rfl
  · rw [upE_apply, up_val, h3, Int.modEq_iff_dvd]; exact ⟨1, by omega⟩

include hM in
theorem lev_pow (n : ℕ) (b : Lbl cs) : (levIdx χ ((upE χ ^ n) b).1 : ℤ) ≡ levIdx χ b.1 + 2 * n [ZMOD (χ.order : ℤ) + 2] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine (lev_up hM _).trans ((ih.add_right 2).trans ?_)
    rw [show (levIdx χ b.1 : ℤ) + 2 * n + 2 = levIdx χ b.1 + 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring]

include hM in
theorem lev_zpow (m : ℤ) (b : Lbl cs) : (levIdx χ ((upE χ ^ m) b).1 : ℤ) ≡ levIdx χ b.1 + 2 * m [ZMOD (χ.order : ℤ) + 2] := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast]; exact lev_pow hM n b
  · have h := lev_pow (χ := χ) hM n ((upE χ ^ (-(n : ℤ))) b)
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at h
    have h2 := (h.symm.add_right (-(2 * (n : ℤ))))
    rw [add_neg_cancel_right] at h2
    rw [show 2 * -(n : ℤ) = -(2 * (n : ℤ)) by ring]; exact h2

include hM in
theorem lev_nl (j : B) : (levIdx χ (nl cs j).1 : ℤ) = if χ.colour j = false then 0 else (χ.order : ℤ) + 1 := by
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have htop := F44.top_levels cs χ hL
  show (levIdx χ (-simpleRoot j) : ℤ) = _
  split_ifs with h
  · rw [HXT41.levIdx_eq cs hM χ (p := 0) (by omega) ((F44.Bridge.mem_lev_zero χ _).2 ⟨j, h, rfl⟩)]; rfl
  · rw [HXT41.levIdx_eq cs hM χ (p := χ.order + 1) le_rfl (by rw [htop.2]; exact ⟨j, by simpa using h, rfl⟩)]; push_cast; rfl

include hM in
/-- the label of the place `(t, j)` has the position `t` -/
theorem lev_lb {t : ℤ} {j : B} (h : χ.colour j = ct t) : (levIdx χ (lb χ t j).1 : ℤ) ≡ t [ZMOD (χ.order : ℤ) + 2] := by
  refine (lev_zpow hM _ _).trans ?_
  rw [lev_nl hM, h]
  rcases par t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ct_even, ite_eq_left rfl, show (2 * m + 1) / 2 = m by omega, zero_add]
  · rw [ct_odd, ite_eq_right (by simp), show (2 * m - 1 + 1) / 2 = m by omega, Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩

include hM in
/-- the places of the time `t` carry each label of this position once -/
theorem lb_surj (t : ℤ) (b : Lbl cs) (h : (levIdx χ b.1 : ℤ) ≡ t [ZMOD (χ.order : ℤ) + 2]) : ∃! j, χ.colour j = ct t ∧ lb χ t j = b := by
  have hsr : ∀ {i j : B}, nl cs i = nl cs j → i = j := fun {i j} h => simple_inj (neg_injective (Subtype.ext_iff.1 h))
  refine existsUnique_of_exists_of_unique ?_ fun i j hi hj => hsr ((upE χ ^ ((t + 1) / 2)).injective (hi.2.trans hj.2.symm))
  set y := (upE χ ^ (-((t + 1) / 2))) b with hy
  have hb : (upE χ ^ ((t + 1) / 2)) y = b := by rw [hy, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
  have h1 := lev_zpow (χ := χ) hM (-((t + 1) / 2)) b
  rw [← hy] at h1
  have h2 := h1.trans (h.add_right _)
  obtain ⟨h3, h4⟩ := HXT41.levIdx_spec cs hM χ y.2
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have htop := F44.top_levels cs χ hL
  obtain ⟨z, hz⟩ := (Int.modEq_iff_dvd.1 h2)
  have hr : 2 ≤ χ.order + 2 := by omega
  rcases par t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (2 * m + 1) / 2 = m by omega] at hz hb
    have h5 : levIdx χ y.1 = 0 := by
      have hz' : -(levIdx χ y.1 : ℤ) = ((χ.order : ℤ) + 2) * z := by linarith
      have : z = 0 := by
        have h6 : -1 < z := by by_contra h6; nlinarith
        have h7 : z < 1 := by by_contra h7; nlinarith
        omega
      rw [this] at hz'; omega
    rw [h5] at h4
    obtain ⟨i, hi, hi'⟩ := (F44.Bridge.mem_lev_zero χ _).1 h4
    refine ⟨i, by rw [hi, ct_even], ?_⟩
    rw [lb_even, ← hb]; congr 1; exact Subtype.ext hi'.symm
  · rw [show (2 * m - 1 + 1) / 2 = m by omega] at hz hb
    have h5 : levIdx χ y.1 = χ.order + 1 := by
      have hz' : -1 - (levIdx χ y.1 : ℤ) = ((χ.order : ℤ) + 2) * z := by linarith
      have : z = -1 := by
        have h6 : -2 < z := by by_contra h6; nlinarith
        have h7 : z < 0 := by by_contra h7; nlinarith
        omega
      rw [this] at hz'; omega
    rw [h5, htop.2] at h4
    obtain ⟨i, hi, hi'⟩ := h4
    refine ⟨i, by rw [hi, ct_odd], ?_⟩
    rw [lb_odd, ← hb]; congr 1; exact Subtype.ext hi'.symm

include hM in
/-- each label is in one of any `h + 1` consecutive clusters of the belt -/
theorem OO_cover (t₀ : ℤ) (b : Lbl cs) : ∃ t, t₀ ≤ t ∧ t ≤ t₀ + χ.order ∧ ∃ j, OO χ t j = b.1 := by
  have h0 : (0 : ℤ) < (χ.order : ℤ) + 2 := by omega
  set r := ((levIdx χ b.1 : ℤ) - (t₀ - 1)) % ((χ.order : ℤ) + 2) with hr
  have h1 : 0 ≤ r := Int.emod_nonneg _ h0.ne'
  have h2 : r < (χ.order : ℤ) + 2 := Int.emod_lt_of_pos _ h0
  have h3 : (levIdx χ b.1 : ℤ) ≡ t₀ - 1 + r [ZMOD (χ.order : ℤ) + 2] := by
    have h4 : (levIdx χ b.1 : ℤ) - (t₀ - 1) ≡ r [ZMOD (χ.order : ℤ) + 2] := (Int.mod_modEq _ _).symm
    simpa using h4.add_left (t₀ - 1)
  obtain ⟨j, ⟨h5, h6⟩, -⟩ := lb_surj hM _ b h3
  rcases h1.eq_or_lt with h | h
  · refine ⟨t₀, le_rfl, by omega, j, ?_⟩
    rw [← h, add_zero] at h5 h6
    have h7 : χ.colour j ≠ ct t₀ := by rw [ct_ne, show t₀ + 1 = t₀ - 1 + 2 by ring, ct_add_two]; exact h5
    unfold OO; rw [ite_eq_right h7, h6]
  · refine ⟨t₀ - 1 + r, by omega, by omega, j, ?_⟩
    unfold OO; rw [ite_eq_left h5, h6]

/-! the exchange matrix -/
omit [Fintype B] [DecidableEq B] in
theorem gam_nonneg {i j : B} (h : i ≠ j) : 0 ≤ gam M i j := by
  unfold gam
  refine mul_nonneg two_pos.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have : 0 ≤ Real.pi / (M i j : ℝ) := by positivity
    linarith [Real.pi_pos]
  · have h1 := M.off_diagonal i j h
    rcases Nat.eq_zero_or_pos (M i j) with h2 | h2
    · rw [h2]; simp; positivity
    · have h3 : (2 : ℝ) ≤ M i j := by exact_mod_cast (show 2 ≤ M i j by omega)
      exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos h3

include hM in
theorem clExch_RR {a : B → B →₀ ℝ} (ha : Lists χ a) : L73W.clExch cs χ (RR χ a) = L73W.clExch cs χ a := by
  rcases Nat.eq_zero_or_pos χ.order with ho | ho
  · have h : ∀ j, RR χ a j = -a j := fun j => by
      obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := FANDET.lev_R cs χ hM (mem_ap cs χ ha j)
      · omega
      · exact h4
    have h5 : L73EF.gram (L73W.eul cs χ) (RR χ a) = L73EF.gram (L73W.eul cs χ) a := by
      ext i j; unfold L73EF.gram; rw [Matrix.of_apply, Matrix.of_apply, h, h, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    unfold L73W.clExch L73EF.exch; rw [h5]
  rw [← L73W.exch_window cs χ hM (χ.order - 1) (isEnum cs χ ha)]
  have h : ∀ j, RR χ a j = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (1 : ℤ)) (F79.winLift χ (χ.order - 1) (a j)) := fun j => by
    unfold RR F79.winLift
    obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := FANDET.lev_R cs χ hM (mem_ap cs χ ha j)
    · rw [ite_eq_left (by omega), zpow_one, h4]
    · rw [ite_eq_right (by omega), zpow_one, h4]
      simp only [map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  unfold L73W.clExch L73EF.exch
  have h5 : L73EF.gram (L73W.eul cs χ) (RR χ a) = L73EF.gram (L73W.eul cs χ) fun i => F79.winLift χ (χ.order - 1) (a i) := by
    ext i j; unfold L73EF.gram; rw [Matrix.of_apply, Matrix.of_apply, h, h, L73W.eul_cox_zpow]
  rw [h5]

include hM in
theorem clExch_pow {a : B → Lbl cs} (ha : Lists χ fun j => (a j).1) (n : ℕ) : L73W.clExch cs χ (fun j => ((upE χ ^ n) (a j)).1) = L73W.clExch cs χ fun j => (a j).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, ← clExch_RR hM (sh_list hM ha n)]
    congr 1; funext j; rw [pow_succ', Equiv.Perm.mul_apply]; rfl

/-- the exchange matrix of the mixed list, transposed: the entries at the nodes of `S` change the sign -/
theorem sg_val (S : Finset B) (j : B) : (sg cs S j).1 = if j ∈ S then simpleRoot j else -simpleRoot j := by unfold sg nl; split_ifs <;> rfl

include hM in
theorem clExch_sg {S : Finset B} (hS : ∀ j ∈ S, χ.colour j = true) (i j : B) : L73W.clExch cs χ (fun j => (sg cs S j).1) i j =
    if χ.colour i = false ∧ χ.colour j = true then (if j ∈ S then gam M i j else -gam M i j) else if χ.colour i = true ∧ χ.colour j = false then (if i ∈ S then -gam M i j else gam M i j) else 0 := by
  have hg : ∀ i j : B, χ.colour i ≠ χ.colour j → 0 ≤ gam M i j := fun i j h => gam_nonneg fun e => h (by rw [e])
  induction S using Finset.induction_on generalizing i j with
  | empty =>
    have : (fun j => (sg cs ∅ j).1) = fun j => -simpleRoot j := by funext j; rw [sg_val]; simp
    rw [this, L73W.init_exch]
    simp only [F16.Glue.geometricForm_simpleRoot_simpleRoot, gam]
    simp only [Finset.notMem_empty, ite_false, mul_neg, neg_neg]
  | insert k S hk ih =>
    have hS' : ∀ j ∈ S, χ.colour j = true := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    have hkc := hS k (Finset.mem_insert_self _ _)
    have h1 := (L73W.cluster_flip cs χ hM (isEnum cs χ (sg_list hM hS')) (isEnum cs χ (sg_list hM hS)) k (fun i hi => by simp only [sg_val, Finset.mem_insert, hi, false_or]) (by simp only [sg_val, Finset.mem_insert_self, ite_true, hk, ite_false]; exact simple_ne_neg _ _)).1 i j
    rw [h1, ih hS', ih hS', ih hS']
    by_cases hi : i = k
    · subst hi; cases hjc : χ.colour j <;> simp [hkc, hk, hjc]
    · by_cases hj : j = k
      · subst hj; cases hic : χ.colour i <;> simp [hkc, hk, hic, hi]
      · rw [ite_eq_right (by tauto)]
        simp only [Finset.mem_insert, hi, hj, false_or, hkc, hk, ite_false, and_true]
        cases hic : χ.colour i <;> cases hjc : χ.colour j <;> simp
        have g1 := hg i k (by simp [hic, hkc])
        have g2 := hg k j (by simp [hjc, hkc])
        rw [negPart_eq_zero.2 g1, negPart_eq_zero.2 g2]; simp

include hM in
theorem OO_val (t : ℤ) : (∃ n : ℕ, OO χ t = (fun j => ((upE χ ^ n) (sg cs ∅ j)).1) ∧ OO χ (t + 1) = fun j => ((upE χ ^ n) (sg cs (Finset.univ.filter fun j => χ.colour j = true) j)).1) ∧ ct t = false ∨
    (∃ n : ℕ, OO χ t = (fun j => ((upE χ ^ n) (sg cs (Finset.univ.filter fun j => χ.colour j = false) j)).1) ∧ OO χ (t + 1) = fun j => ((upE χ ^ n) (sg cs ∅ j)).1) ∧ ct t = true := by
  rcases par t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨n, hn⟩ := zp cs χ m
    refine Or.inl ⟨⟨n, ?_, ?_⟩, ct_even m⟩
    · rw [← hn, ← OJ_empty]; exact funext (OJ_even m (by simp))
    · rw [← hn, ← OJ_full (2 * m) (J := Finset.univ.filter fun j => χ.colour j = true) (by simp [ct_odd'])]; exact funext (OJ_even m (by simp))
  · obtain ⟨n, hn⟩ := zp cs χ m
    refine Or.inr ⟨⟨n, ?_, ?_⟩, ct_odd m⟩
    · rw [← hn, ← OJ_empty]; refine funext fun j => ?_
      rw [OJ_odd]; unfold wc; simp
    · rw [← hn, sub_add_cancel, ← OJ_empty]; exact funext (OJ_even m (by simp))

include hM in
theorem clExch_sgw (i j : B) : L73W.clExch cs χ (fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = false) j).1) i j = L73W.clExch cs χ (fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = true) j).1) i j := by
  have h1 : (fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = true) j).1) = RR χ fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = false) j).1 := by
    have h2 := RR_tl (cs := cs) (χ := χ)
    have h3 : (fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = true) j).1) = bt cs χ := by
      funext j; rw [sg_val]; unfold bt; cases hj : χ.colour j <;> simp [hj]
    have h4 : (fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = false) j).1) = tl cs χ := by
      funext j; rw [sg_val]; unfold tl; cases hj : χ.colour j <;> simp [hj]
    rw [h3, h4, h2]
  rw [h1, clExch_RR hM (sg_list hM (c := false) (by simp))]

include hM in
/-- the exchange matrix of `O_t` -/
theorem OO_exch (t : ℤ) : VIII10B.IsExMat χ (OO χ t) (BB χ t) := by
  rw [VIII10B.exMat_iff cs χ hM (OO_list hM t)]
  funext i j
  unfold BB; rw [Matrix.of_apply]
  have hs : ∀ i j, gam M i j = gam M j i := fun i j => by unfold gam; rw [M.symmetric i j]
  rcases OO_val (χ := χ) hM t with ⟨⟨n, h, -⟩, hc⟩ | ⟨⟨n, h, -⟩, hc⟩
  · rw [h, clExch_pow hM (sg_list hM (c := true) (by simp)), clExch_sg hM (by simp), hc, hs i j]
    cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp
  · rw [h, clExch_pow hM (sg_list hM (c := false) (by simp)), clExch_sgw hM, clExch_sg hM (by simp), hc, hs i j]
    cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp [hi, hj]

/-! the chart change of two neighbours -/
include hM in
theorem q_sh (n : ℕ) : ∀ φ : TT χ, ∃ ψ : TT χ, ∀ b : B → Lbl cs, (Lists χ fun j => (b j).1) → q χ (fun j => ((upE χ ^ n) (b j)).1) φ.1 = q χ (fun j => (b j).1) ψ.1 := by
  induction n with
  | zero => exact fun φ => ⟨φ, fun b _ => rfl⟩
  | succ n ih =>
    intro φ
    obtain ⟨ψ, h⟩ := ih (TH cs χ hM φ)
    refine ⟨ψ, fun b hb => ?_⟩
    rw [← h b hb, ← q_RR hM (sh_list hM hb n)]
    congr 1; funext j; rw [pow_succ', Equiv.Perm.mul_apply]; rfl

include hM in
theorem OO_chg (t : ℤ) (φ : TT χ) : q χ (OO χ (t + 1)) φ.1 = chg χ (ct (t + 1)) (q χ (OO χ t) φ.1) := by
  have h0 : (fun j => (sg cs ∅ j).1) = O := by funext j; rw [sg_val]; unfold O; simp
  have h1 : (fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = true) j).1) = bt cs χ := by
    funext j; rw [sg_val]; unfold bt; cases hj : χ.colour j <;> simp [hj]
  have h2 : (fun j => (sg cs (Finset.univ.filter fun j => χ.colour j = false) j).1) = tl cs χ := by
    funext j; rw [sg_val]; unfold tl; cases hj : χ.colour j <;> simp [hj]
  have hO := sg_list (cs := cs) hM (χ := χ) (S := ∅) (c := true) (by simp)
  rw [ct_add_one]
  rcases OO_val (χ := χ) hM t with ⟨⟨n, h, h'⟩, hc⟩ | ⟨⟨n, h, h'⟩, hc⟩ <;> obtain ⟨ψ, hψ⟩ := q_sh hM n φ
  · rw [h, h', hψ _ hO, hψ _ (sg_list hM (c := true) (by simp)), h0, h1, hc]; exact q_bt hM ψ
  · rw [h, h', hψ _ hO, hψ _ (sg_list hM (c := false) (by simp)), h0, h2, hc]; exact q_tl hM ψ

include hM in
/-- the coordinates `-(G^{C O_t})⁻¹ r` of the belt -/
theorem OO_inv {c : B → B →₀ ℝ} (hc : Lists χ c) (t : ℤ) {v : B → ℝ} (hv : ∀ i, 0 ≤ v i) :
    -(Gm cs χ c (OO χ (t + 1)))⁻¹.mulVec v = chg χ (ct (t + 1)) (-(Gm cs χ c (OO χ t))⁻¹.mulVec v) := by
  obtain ⟨φ, h1, rfl⟩ := pt_cone cs χ hM hc hv
  rw [← q_shift' hM hc (OO_list hM _) h1, ← q_shift' hM hc (OO_list hM _) h1, OO_chg hM]

theorem Mt_mul (t : ℤ) (K : Finset B) (v : B → ℝ) (i : B) : (Mt χ t K).mulVec v i = if χ.colour i = ct (t + 1) then -v i else v i + ∑ l ∈ K, gam M i l * v l := by
  unfold Mt Matrix.mulVec dotProduct
  simp only [Matrix.of_apply]
  split_ifs with h
  · simp [ite_mul, Finset.sum_ite_eq']
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_mem, Finset.univ_inter]

include hM in
theorem Kex {c : B → B →₀ ℝ} (hc : Lists χ c) (t : ℤ) : ∃ K : Finset B, (∀ l ∈ K, χ.colour l = ct (t + 1)) ∧
    (∀ r : B → ℝ, (∀ i, 0 < r i) → ∀ l, χ.colour l = ct (t + 1) → (l ∈ K → 0 < (Gm cs χ c (OO χ t))⁻¹.mulVec r l) ∧ (l ∉ K → (Gm cs χ c (OO χ t))⁻¹.mulVec r l < 0)) := by
  classical
  refine ⟨Finset.univ.filter fun l => χ.colour l = ct (t + 1) ∧ ∀ v : B → ℝ, (∀ i, 0 < v i) → 0 < (Gm cs χ c (OO χ t))⁻¹.mulVec v l, fun l hl => (Finset.mem_filter.1 hl).2.1, fun r hr l hl => ⟨fun h => (Finset.mem_filter.1 h).2.2 r hr, fun h => ?_⟩⟩
  rcases row_const hM hc (OO_list hM t) l with h1 | h1
  · exact h1 r hr
  · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, h1⟩) h

include hM in
theorem K_inv {c : B → B →₀ ℝ} (hc : Lists χ c) (t : ℤ) {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1))
    (hs : ∀ r : B → ℝ, (∀ i, 0 < r i) → ∀ l, χ.colour l = ct (t + 1) → (l ∈ K → 0 < (Gm cs χ c (OO χ t))⁻¹.mulVec r l) ∧ (l ∉ K → (Gm cs χ c (OO χ t))⁻¹.mulVec r l < 0)) :
    (Gm cs χ c (OO χ (t + 1)))⁻¹ = Mt χ t K * (Gm cs χ c (OO χ t))⁻¹ := by
  refine CLMAXI.mat_ext (r := fun _ => 1) ?_
  filter_upwards [(eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds one_pos) : ∀ᶠ r : B → ℝ in 𝓝 fun _ => 1, ∀ i, 0 < r i)] with r hr
  have h1 := OO_inv hM hc t fun i => (hr i).le
  rw [← Matrix.mulVec_mulVec]
  set u := (Gm cs χ c (OO χ t))⁻¹.mulVec r with hu
  rw [← neg_neg ((Gm cs χ c (OO χ (t + 1)))⁻¹.mulVec r), h1]
  funext i
  rw [Mt_mul, Pi.neg_apply]
  split_ifs with hi
  · rw [chg_eq _ hi, Pi.neg_apply, neg_neg]
  · rw [chg_ne _ hi, Pi.neg_apply, neg_add, neg_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ K)]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [ite_eq_left (hK l hl), Pi.neg_apply, min_eq_right (by have := (hs r hr l (hK l hl)).1 hl; rw [← hu] at this; linarith)]; unfold gam; ring
    · intro l _ hl
      split_ifs with h
      · rw [Pi.neg_apply, min_eq_left (by have := (hs r hr l h).2 hl; rw [← hu] at this; linarith), mul_zero, neg_zero]
      · rw [neg_zero]

include hM in
theorem K_mat {c : B → B →₀ ℝ} (hc : Lists χ c) (t : ℤ) {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1))
    (hs : ∀ r : B → ℝ, (∀ i, 0 < r i) → ∀ l, χ.colour l = ct (t + 1) → (l ∈ K → 0 < (Gm cs χ c (OO χ t))⁻¹.mulVec r l) ∧ (l ∉ K → (Gm cs χ c (OO χ t))⁻¹.mulVec r l < 0)) :
    Gm cs χ c (OO χ t) = Gm cs χ c (OO χ (t + 1)) * Mt χ t K := by
  have h1 := K_inv hM hc t hK hs
  have h2 := Gm_r (cs := cs) hM hc (OO_list (χ := χ) hM (t + 1))
  have h3 := Gm_l (cs := cs) hM hc (OO_list (χ := χ) hM t)
  rw [h1, ← Matrix.mul_assoc] at h2
  rw [← Matrix.one_mul (Gm cs χ c (OO χ t)), ← h2, Matrix.mul_assoc _ _ (Gm cs χ c (OO χ t)), h3, Matrix.mul_one]

include hM in
/-- a linear form that is `≥ 0` on the cones of `h + 1` consecutive clusters of the belt is `0` -/
theorem form_zero {c : B → B →₀ ℝ} (hc : Lists χ c) (t₀ : ℤ) (F : (B → ℝ) →ₗ[ℝ] ℝ)
    (hF : ∀ t, t₀ ≤ t → t ≤ t₀ + χ.order → ∀ y : B → ℝ, (∀ i, 0 < y i) → 0 ≤ F ((Gm cs χ c (OO χ t)).mulVec y)) : F = 0 := by
  have h1 : ∀ b : Lbl cs, 0 ≤ F fun i => CLSTAB.col cs χ c b.1 i := fun b => by
    obtain ⟨t, h1, h2, j, h3⟩ := OO_cover hM t₀ b
    have h4 : (fun i => CLSTAB.col cs χ c b.1 i) = (Gm cs χ c (OO χ t)).mulVec (Pi.single j 1) := by
      rw [Matrix.mulVec_single_one, ← h3]; rfl
    rw [h4]
    have h5 : ∀ ε : ℝ, 0 < ε → 0 ≤ F ((Gm cs χ c (OO χ t)).mulVec (Pi.single j 1)) + ε * F ((Gm cs χ c (OO χ t)).mulVec fun _ => 1) := fun ε hε => by
      have := hF t h1 h2 (Pi.single j 1 + ε • fun _ => 1) fun i => by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        have : 0 ≤ (Pi.single j 1 : B → ℝ) i := by rw [Pi.single_apply]; split_ifs <;> norm_num
        linarith
      rwa [Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul, smul_eq_mul] at this
    have h6 : ContinuousWithinAt (fun ε : ℝ => F ((Gm cs χ c (OO χ t)).mulVec (Pi.single j 1)) + ε * F ((Gm cs χ c (OO χ t)).mulVec fun _ => 1)) (Set.Ioi 0) 0 := by
      refine Continuous.continuousWithinAt ?_; fun_prop
    have h7 := ge_of_tendsto h6 (eventually_mem_nhdsWithin.mono fun ε hε => h5 ε hε)
    simpa using h7
  obtain ⟨c', hc', hcc⟩ := pre_list hM hc
  have h2 : Gm cs χ c c' = -1 := by
    rw [Gm_sh hM hc' hc, hcc, Gm_self cs χ hM hc, inv_one]
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.coe_single]
  refine le_antisymm ?_ ?_
  · have h3 := h1 ⟨c' i, mem_ap cs χ hc' i⟩
    have h4 : (fun k => CLSTAB.col cs χ c (c' i) k) = -Pi.single i 1 := by
      funext k
      have := congrFun (congrFun h2 k) i
      rw [show Gm cs χ c c' k i = CLSTAB.col cs χ c (c' i) k from rfl] at this
      rw [this, Matrix.neg_apply, Matrix.one_apply, Pi.neg_apply, Pi.single_apply]
    rw [h4, map_neg] at h3; linarith
  · have h3 := h1 ⟨c i, mem_ap cs χ hc i⟩
    have h4 : (fun k => CLSTAB.col cs χ c (c i) k) = Pi.single i 1 := by
      funext k; rw [CLSTAB.col_self cs χ hM hc, Pi.single_apply]
    rwa [h4] at h3

end Comb2
end FLISO2
end

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)
open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an)
/-! ## Part 2: framed points and flat maps -/
section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The pairs `(x, f)` and `(gx, f ∘ g⁻¹)`, `g ∈ W`, are related: `f' (g y) = f (y)` for all `y` near `x`. -/
def FRel (cs : CoxeterSystem M W) (q r : Reg cs × ((B → ℂ) → B → ℂ)) : Prop := ∃ g : W, g • q.1 = r.1 ∧ ∀ᶠ y in 𝓝 q.1, r.2 (vc cs (g • y).1) = q.2 (vc cs y.1)

theorem frel_eqv (cs : CoxeterSystem M W) : Equivalence (FRel cs) where
  refl q := ⟨1, one_smul _ _, Eventually.of_forall fun y => by rw [one_smul]⟩
  symm {q r} := by
    rintro ⟨g, h1, h2⟩
    refine ⟨g⁻¹, by rw [← h1, inv_smul_smul], ?_⟩
    have h3 : Tendsto (fun y : Reg cs => g⁻¹ • y) (𝓝 r.1) (𝓝 q.1) := by
      have := (continuous_const_smul g⁻¹).tendsto r.1
      rwa [← h1, inv_smul_smul, h1] at this
    filter_upwards [h3.eventually h2] with y hy
    rw [smul_inv_smul] at hy; exact hy.symm
  trans {q r s} := by
    rintro ⟨g, h1, h2⟩ ⟨g', h3, h4⟩
    refine ⟨g' * g, by rw [mul_smul, h1, h3], ?_⟩
    have h5 : Tendsto (fun y : Reg cs => g • y) (𝓝 q.1) (𝓝 r.1) := by
      have := (continuous_const_smul g).tendsto q.1
      rwa [h1] at this
    filter_upwards [h2, h5.eventually h4] with y h6 h7
    rw [mul_smul, h7, h6]

/-- The set of the classes `[x, f]` of pairs of a regular point `x` and a family of `n` functions `f`, as germs at `x`, modulo `W`. The set `𝒰_A` of the text consists of the classes with a frame `f` at `x`. -/
def FP (cs : CoxeterSystem M W) : Type := Quotient (⟨FRel cs, frel_eqv cs⟩ : Setoid (Reg cs × ((B → ℂ) → B → ℂ)))

/-- the class `[x, f]` -/
def fp (cs : CoxeterSystem M W) (x : Reg cs) (f : (B → ℂ) → B → ℂ) : FP cs := Quotient.mk _ (x, f)

/-- the place `[x]` of `[x, f]` -/
noncomputable def FP.place {cs : CoxeterSystem M W} : FP cs → Orb cs := Quotient.lift (fun q => oc cs q.1) fun q r h => by
  obtain ⟨g, h1, -⟩ := h
  exact ((oc_eq cs).2 ⟨g, congrArg Subtype.val h1⟩).symm

/-- the value `f(x)` of `[x, f]` -/
noncomputable def FP.value {cs : CoxeterSystem M W} : FP cs → B → ℂ := Quotient.lift (fun q => q.2 (vc cs q.1.1)) fun q r h => by
  obtain ⟨g, h1, h2⟩ := h
  have := h2.self_of_nhds
  rw [h1] at this; exact this.symm

/-- **A flat map** on the open set `N`: each `F w`, `w ∈ N`, is a class `[x, f]` with a frame `f` at `x` and has the value `w`, and `F` is continuous: if `F w = [x, f]` then for `w'` near `w` the point `F w'` is `[x', f]` with `x'` near `x`. -/
def IsFlat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : (B → ℂ) → FP cs) (N : Set (B → ℂ)) : Prop :=
  ∀ w ∈ N, (∃ x f, F w = fp cs x f ∧ IsFrame cs χ f x) ∧ (F w).value = w ∧ ∀ x f, F w = fp cs x f → ∀ U ∈ 𝓝 x, ∀ᶠ w' in 𝓝[N] w, ∃ x' ∈ U, F w' = fp cs x' f

/-- `T · [x, f] = [x, T f]` for a map `T` of the values -/
def act {cs : CoxeterSystem M W} (T : (B → ℂ) → B → ℂ) : FP cs → FP cs := Quotient.map (fun q => (q.1, fun z => T (q.2 z))) fun q r h => by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, h1, h2.mono fun y hy => congrArg T hy⟩

/-- the point `e^(2iς/L) x`, `L = h + 2` -/
noncomputable def tx {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) (x : Reg cs) : Reg cs := ⟨mv cs (REDUCE.lam χ * ((ς : ℂ) * Complex.I)) x.1, reg_mv cs x.2⟩

/-- the continuation of the family `f` of period functions near `x` along `r ↦ e^(2irς/L) x`, `0 ≤ r ≤ 1`: near `e^(2iς/L) x` it is `z ↦ e^(iς) f(e^(-2iς/L) z)` -/
noncomputable def cont {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) (f : (B → ℂ) → B → ℂ) (z : B → ℂ) : B → ℂ :=
  Complex.exp ((ς : ℂ) * Complex.I) • f (Complex.exp (-(REDUCE.lam χ * ((ς : ℂ) * Complex.I))) • z)

theorem vc_tx {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) (x : Reg cs) : vc cs (tx χ ς x).1 = Complex.exp (REDUCE.lam χ * ((ς : ℂ) * Complex.I)) • vc cs x.1 := vc_mv cs _ _

theorem tx_smul {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) (g : W) (x : Reg cs) : tx χ ς (g • x) = g • tx χ ς x := Subtype.ext (mv_smul cs g _ x.1).symm

theorem tx_cont {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) : Continuous (tx (cs := cs) χ ς) := by
  refine rv_emb.isInducing.continuous_iff.2 ?_
  have : rv cs ∘ tx χ ς = fun x => Complex.exp (REDUCE.lam χ * ((ς : ℂ) * Complex.I)) • rv cs x := funext fun x => vc_tx χ ς x
  rw [this]; exact (rv_emb (cs := cs)).continuous.const_smul (Complex.exp (REDUCE.lam χ * ((ς : ℂ) * Complex.I)))

theorem tx_add {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s t : ℝ) (x : Reg cs) : tx χ (s + t) x = tx χ s (tx χ t x) := by
  refine Subtype.ext ?_
  show mv cs _ x.1 = mv cs _ (mv cs _ x.1)
  rw [← mv_add]; congr 1; push_cast; ring

theorem tx_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : Reg cs) : tx χ 0 x = x := by
  refine Subtype.ext ?_
  show mv cs _ x.1 = x.1
  rw [show REDUCE.lam χ * (((0 : ℝ) : ℂ) * Complex.I) = 0 by simp, mv_zero]

theorem cont_add {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s t : ℝ) (f : (B → ℂ) → B → ℂ) : cont χ (s + t) f = cont χ s (cont χ t f) := by
  funext z; unfold cont
  rw [smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add,
    show ((s + t : ℝ) : ℂ) * Complex.I = (s : ℂ) * Complex.I + (t : ℂ) * Complex.I by push_cast; ring,
    show -(REDUCE.lam χ * ((s : ℂ) * Complex.I + (t : ℂ) * Complex.I)) = -(REDUCE.lam χ * ((t : ℂ) * Complex.I)) + -(REDUCE.lam χ * ((s : ℂ) * Complex.I)) by ring]

theorem cont_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : (B → ℂ) → B → ℂ) : cont χ 0 f = f := by
  funext z; unfold cont; simp

theorem cont_tx {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) (f : (B → ℂ) → B → ℂ) (x : Reg cs) : cont χ ς f (vc cs (tx χ ς x).1) = Complex.exp ((ς : ℂ) * Complex.I) • f (vc cs x.1) := by
  unfold cont; rw [vc_tx, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

/-- `rot_ς [x, f] = [e^(2iς/L) x, f]`, with `f` continued along `r ↦ e^(2irς/L) x` -/
noncomputable def rot {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) : FP cs → FP cs := Quotient.map (fun q => (tx χ ς q.1, cont χ ς q.2)) fun q r h => by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨g, by rw [← h1]; exact (tx_smul χ ς g q.1).symm, ?_⟩
  have h3 : Tendsto (tx χ (-ς)) (𝓝 (tx χ ς q.1)) (𝓝 q.1) := by
    have := (tx_cont (cs := cs) χ (-ς)).tendsto (tx χ ς q.1)
    rwa [← tx_add, neg_add_cancel, tx_zero] at this
  filter_upwards [h3.eventually h2] with y hy
  have h4 : ∀ y : Reg cs, y = tx χ ς (tx χ (-ς) y) := fun y => by rw [← tx_add, add_neg_cancel, tx_zero]
  show cont χ ς r.2 (vc cs (g • y).1) = cont χ ς q.2 (vc cs y.1)
  have h5 : ∀ (k : (B → ℂ) → B → ℂ) (y : Reg cs), cont χ ς k (vc cs y.1) = Complex.exp ((ς : ℂ) * Complex.I) • k (vc cs (tx χ (-ς) y).1) := fun k y => by
    conv_lhs => rw [h4 y]
    exact cont_tx χ ς k _
  rw [h5, h5, tx_smul, hy]

theorem act_fp {cs : CoxeterSystem M W} (T : (B → ℂ) → B → ℂ) (x : Reg cs) (f) : act T (fp cs x f) = fp cs x fun z => T (f z) := rfl
theorem rot_fp {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ς : ℝ) (x : Reg cs) (f) : rot χ ς (fp cs x f) = fp cs (tx χ ς x) (cont χ ς f) := rfl
theorem value_fp {cs : CoxeterSystem M W} (x : Reg cs) (f) : (fp cs x f).value = f (vc cs x.1) := rfl
theorem place_fp {cs : CoxeterSystem M W} (x : Reg cs) (f) : (fp cs x f).place = oc cs x := rfl
theorem fp_surj {cs : CoxeterSystem M W} (m : FP cs) : ∃ x f, m = fp cs x f := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep m; exact ⟨q.1, q.2, rfl⟩
theorem fp_eq {cs : CoxeterSystem M W} {x x' : Reg cs} {f f'} : fp cs x f = fp cs x' f' ↔ FRel cs (x, f) (x', f') :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
end Def

section Fl
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {F F' : (B → ℂ) → FP cs} {Γ Γ' : (B → ℂ) → Orb cs} {N : Set (B → ℂ)} {w : B → ℂ} {x x' : Reg cs} {f f' : (B → ℂ) → B → ℂ}

theorem sol_congr {u v : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSol cs χ u z) (he : u =ᶠ[𝓝 z] v) : IsSol cs χ v z := by
  refine ⟨h.1.congr he, ?_⟩
  filter_upwards [h.2, he.eventually_nhds] with y h1 h2
  have h3 : ∀ᶠ y' in 𝓝 y, fderiv ℂ u y' = fderiv ℂ v y' := h2.eventually_nhds.mono fun y' (h : u =ᶠ[𝓝 y'] v) => h.fderiv_eq
  rw [← h3.self_of_nhds, ← h2.self_of_nhds]
  refine ⟨fun ξ η => ?_, h1.2⟩
  rw [← h1.1 ξ η]
  have h4 : (fun w => fderiv ℂ v w η) =ᶠ[𝓝 y] fun w => fderiv ℂ u w η := h3.mono fun y' h => by simp only [h]
  rw [h4.fderiv_eq]

theorem frame_congr (h : IsFrame cs χ f x) (he : f =ᶠ[𝓝 (vc cs x.1)] f') : IsFrame cs χ f' x :=
  ⟨fun i => sol_congr (h.1 i) (he.mono fun z hz => congrFun hz i), by rw [← he.fderiv_eq]; exact h.2⟩

theorem frame_rel (h : FRel cs (x, f) (x', f')) (hf : IsFrame cs χ f x) : IsFrame cs χ f' x' := by
  obtain ⟨g, h1, h2⟩ := (frel_eqv cs).symm h
  have h1' : g • x' = x := h1
  have hv : LINEZ.gC cs g (vc cs x'.1) = vc cs x.1 := by rw [LINEZ.gC_vc, ← h1']; rfl
  have h3 : IsFrame cs χ (fun z => f (LINEZ.gC cs g z)) x' := by
    obtain ⟨h4, E, hE⟩ := hf
    refine ⟨fun i => sol_gC cs g (f := fun z => f z i) (by rw [hv]; exact h4 i), (gE cs g).trans E, ?_⟩
    have h5 : HasFDerivAt f (E : (B → ℂ) →L[ℂ] (B → ℂ)) (LINEZ.gC cs g (vc cs x'.1)) := by
      rw [hv, hE]; exact (differentiableAt_pi.2 fun i => (h4 i).1.differentiableAt).hasFDerivAt
    exact (h5.comp (vc cs x'.1) (LINEZ.gC cs g).hasFDerivAt).fderiv.symm
  refine frame_congr h3 (ev_iff.1 (h2.mono fun y hy => ?_))
  show f (LINEZ.gC cs g (vc cs y.1)) = f' (vc cs y.1)
  rw [LINEZ.gC_vc]; exact hy

/-- the class of a frame of the place map does not depend on the lift -/
theorem fp_of (h : TFrame cs χ Γ w x f) (h' : TFrame cs χ Γ w x' f') (hc : ContinuousAt Γ w) : fp cs x f = fp cs x' f' := by
  obtain ⟨a, ha⟩ := (oc_eq cs).1 (h.1.symm.trans h'.1)
  have hwe : a • x' = x := Subtype.ext ha
  exact (fp_eq.2 ⟨a, hwe, (tframe_act h h' hc hwe).mono fun y hy => hy.symm⟩).symm

/-- a place map that is flat gives a flat map into the framed points -/
theorem of_flat (hN : IsOpen N) (h : FlatOn cs χ Γ N) : ∃ F, IsFlat cs χ F N ∧ ∀ w ∈ N, ∀ x f, TFrame cs χ Γ w x f → F w = fp cs x f := by
  classical
  have h1 : ∀ w, w ∈ N → ∃ q : Reg cs × ((B → ℂ) → B → ℂ), TFrame cs χ Γ w q.1 q.2 := fun w hw => by
    obtain ⟨e, he⟩ := oc_surj cs (Γ w)
    obtain ⟨g, hg⟩ := h.2 w hw e he.symm
    exact ⟨(e, g), hg⟩
  choose! Q hQ using h1
  have h2 : ∀ w ∈ N, ∀ x f, TFrame cs χ Γ w x f → fp cs (Q w).1 (Q w).2 = fp cs x f := fun w hw x f hT => fp_of (hQ w hw) hT (h.at hN hw)
  refine ⟨fun w => fp cs (Q w).1 (Q w).2, fun w hw => ⟨⟨_, _, rfl, (hQ w hw).2.1⟩, (near_right (hQ w hw) (h.at hN hw)).1, fun x f hx U hU => ?_⟩, h2⟩
  -- the frame `f` at `x` is a frame of the place map
  obtain ⟨g, h3, h4⟩ := fp_eq.1 hx
  dsimp only at h3 h4
  have h5 : Tendsto (fun y : Reg cs => g • y) (𝓝 (Q w).1) (𝓝 x) := by
    have := (continuous_const_smul g).tendsto (Q w).1; rwa [h3] at this
  have h6 : ∀ᶠ y in 𝓝 (Q w).1, g • y ∈ U ∧ ∀ᶠ y' in 𝓝 y, f (vc cs (g • y').1) = (Q w).2 (vc cs y'.1) := (h5.eventually hU).and h4.eventually_nhds
  refine ((tframe_near (hQ w hw) (h.at hN hw) h6).filter_mono nhdsWithin_le_nhds).mp (eventually_mem_nhdsWithin.mono fun v hv => ?_)
  rintro ⟨y, ⟨h7, h8⟩, h9⟩
  exact ⟨g • y, h7, (h2 v hv _ _ h9).trans (fp_eq.2 ⟨g, rfl, h8⟩)⟩

/-- the place map of a flat map is flat, and the frames are the same -/
theorem pl_flat (hM : IsIrreducible M) (hN : IsOpen N) (h : IsFlat cs χ F N) : (∀ w ∈ N, ∀ x f, F w = fp cs x f → TFrame cs χ (fun w => (F w).place) w x f) ∧ FlatOn cs χ (fun w => (F w).place) N := by
  have key : ∀ w ∈ N, ∀ x f, F w = fp cs x f → TFrame cs χ (fun w => (F w).place) w x f := fun w hw x f hx => by
    obtain ⟨⟨x₁, f₁, h1, h2⟩, h3, h4⟩ := h w hw
    obtain ⟨U, hU, hinj⟩ := CLCOVER.oc_inj (cs := cs) hM χ x
    refine ⟨congrArg FP.place hx, frame_rel (fp_eq.1 (h1.symm.trans hx)) h2, ?_⟩
    have h5 := h4 x f hx U hU
    rw [hN.nhdsWithin_eq hw] at h5
    rw [nhds_prod_eq]
    filter_upwards [((h5.and (hN.mem_nhds hw)).prod_mk hU)] with q ⟨⟨⟨x', h6, h7⟩, h8⟩, h9⟩ h10
    have h11 : oc cs x' = oc cs q.2 := by rw [← h10, h7]; rfl
    have h12 := hinj h6 h9 h11
    rw [← h12, ← value_fp x' f, ← h7]; exact (h q.1 h8).2.1
  refine ⟨key, fun w hw => ?_, fun w hw e he => ?_⟩
  · obtain ⟨x, f, hx⟩ := fp_surj (F w)
    show Tendsto _ _ (𝓝 (F w).place)
    rw [hx]
    intro V hV
    have h1 := (oc_quot cs).continuous.continuousAt (x := x) hV
    refine Filter.mem_map.2 (((h w hw).2.2 x f hx _ h1).mono fun w' => ?_)
    rintro ⟨x', h2, h3⟩
    show (F w').place ∈ V
    rw [h3]; exact h2
  · obtain ⟨x, f, hx⟩ := fp_surj (F w)
    exact frame_lift cs (key w hw x f hx) ((congrArg FP.place hx).symm.trans he)

/-- flat maps with the same place map are equal -/
theorem flat_ext (hM : IsIrreducible M) (hN : IsOpen N) (h : IsFlat cs χ F N) (h' : IsFlat cs χ F' N) (he : ∀ w ∈ N, (F w).place = (F' w).place) : Set.EqOn F F' N := fun w hw => by
  obtain ⟨x, f, hx⟩ := fp_surj (F w)
  obtain ⟨x', f', hx'⟩ := fp_surj (F' w)
  rw [hx, hx']
  obtain ⟨h1, h2⟩ := pl_flat hM hN h
  refine fp_of (h1 w hw x f hx) (TFrame.congr' ((pl_flat hM hN h').1 w hw x' f' hx') ?_) (h2.at hN hw)
  filter_upwards [hN.mem_nhds hw] with v hv using (he v hv).symm

/-- **uniqueness**: flat maps on a connected open set that agree at one point are equal -/
theorem flat_uniq (hM : IsIrreducible M) (hN : IsOpen N) (hc : IsPreconnected N) (h : IsFlat cs χ F N) (h' : IsFlat cs χ F' N) (hw : w ∈ N) (he : F w = F' w) : Set.EqOn F F' N := by
  obtain ⟨x, f, hx⟩ := fp_surj (F w)
  obtain ⟨h1, h2⟩ := pl_flat hM hN h
  obtain ⟨h1', h2'⟩ := pl_flat hM hN h'
  have t1 := h1 w hw x f hx
  have t2 := h1' w hw x f (he ▸ hx)
  refine flat_ext hM hN h h' (FlatOn.uniq hM hN hc h2 h2' hw ?_)
  filter_upwards [near_lift t1 (h2.at hN hw) (near_right t2 (h2'.at hN hw)).2] with v ⟨e, h3, h4, h5⟩
  rw [h5] at h3; exact h4.symm.trans h3.symm

theorem flat_mono {N' : Set (B → ℂ)} (h : IsFlat cs χ F N) (hN : N' ⊆ N) : IsFlat cs χ F N' := fun w hw =>
  ⟨(h w (hN hw)).1, (h w (hN hw)).2.1, fun x f hx U hU => ((h w (hN hw)).2.2 x f hx U hU).filter_mono (nhdsWithin_mono w hN)⟩

/-- a linear map of the values -/
theorem flat_act (T : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (h : IsFlat cs χ F N) : IsFlat cs χ (fun w => act T (F (T.symm w))) (T.symm ⁻¹' N) := fun w hw => by
  obtain ⟨⟨x, f, h1, h2⟩, h3, h4⟩ := h _ hw
  have h0 : IsFrame cs χ (fun z => T (f z)) x := by
    have := frame_scale (e := x) (e₁ := x) (s := 0) (by rw [Complex.exp_zero, one_smul]) h2 T
    simpa only [Complex.exp_zero, one_smul] using this
  refine ⟨⟨x, _, congrArg (act T) h1, h0⟩, ?_, fun x' f' hx' U hU => ?_⟩
  · show (act T (F (T.symm w))).value = w
    rw [h1] at h3 ⊢
    rw [act_fp, value_fp, ← value_fp x f, h3, LinearEquiv.apply_symm_apply]
  · have hx2 : fp cs x (fun z => T (f z)) = fp cs x' f' := (congrArg (act T) h1).symm.trans hx'
    obtain ⟨g, h5, h6⟩ := fp_eq.1 hx2
    dsimp only at h5 h6
    have h7 : F (T.symm w) = fp cs x' fun z => T.symm (f' z) := by
      rw [h1]; exact fp_eq.2 ⟨g, h5, h6.mono fun y hy => by dsimp only; rw [hy, LinearEquiv.symm_apply_apply]⟩
    have h8 : Tendsto T.symm (𝓝[T.symm ⁻¹' N] w) (𝓝[N] (T.symm w)) := ((lin_cont T.symm).continuousWithinAt).tendsto_nhdsWithin fun v hv => hv
    filter_upwards [h8.eventually (h4 x' _ h7 U hU)] with v ⟨y, h9, h10⟩
    refine ⟨y, h9, ?_⟩
    rw [h10, act_fp]; congr 1; funext z; exact T.apply_symm_apply _

theorem frame_cont (hf : IsFrame cs χ f x) (ς : ℝ) : IsFrame cs χ (cont χ ς f) (tx χ ς x) := by
  refine frame_scale (e := tx χ ς x) (e₁ := x) (s := -(REDUCE.lam χ * ((ς : ℂ) * Complex.I))) ?_ hf (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp ((ς : ℂ) * Complex.I)) (Complex.exp_ne_zero _))
  rw [vc_tx, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

theorem act_rot (T : (B → ℂ) → B → ℂ) (hT : ∀ (c : ℂ) v, T (c • v) = c • T v) (ς : ℝ) (m : FP cs) : act T (rot χ ς m) = rot χ ς (act T m) := by
  obtain ⟨x, f, rfl⟩ := fp_surj m
  rw [rot_fp, act_fp, act_fp, rot_fp]; congr 1; funext z; exact hT _ _

theorem rot_add (s t : ℝ) (m : FP cs) : rot χ (s + t) m = rot χ s (rot χ t m) := by
  obtain ⟨x, f, rfl⟩ := fp_surj m
  rw [rot_fp, rot_fp, rot_fp, tx_add, cont_add]

theorem rot_zero (m : FP cs) : rot χ 0 m = m := by
  obtain ⟨x, f, rfl⟩ := fp_surj m
  rw [rot_fp, tx_zero, cont_zero]

theorem rot_place (ς : ℝ) (m : FP cs) : (rot χ ς m).place = tn cs χ ς m.place := by
  obtain ⟨x, f, rfl⟩ := fp_surj m
  rw [rot_fp, place_fp, place_fp]; unfold tn; rw [mo_oc]; rfl

theorem act_place (T : (B → ℂ) → B → ℂ) (m : FP cs) : (act T m).place = m.place := by
  obtain ⟨x, f, rfl⟩ := fp_surj m; rfl

theorem act_act (T T' : (B → ℂ) → B → ℂ) (m : FP cs) : act T (act T' m) = act (fun v => T (T' v)) m := by
  obtain ⟨x, f, rfl⟩ := fp_surj m; rfl

theorem rot_value (ς : ℝ) (m : FP cs) : (rot χ ς m).value = Complex.exp ((ς : ℂ) * Complex.I) • m.value := by
  obtain ⟨x, f, rfl⟩ := fp_surj m
  rw [rot_fp, value_fp, value_fp, cont_tx]

/-- a turn of a flat map -/
theorem flat_rot (ς : ℝ) (h : IsFlat cs χ F N) : IsFlat cs χ (fun w => rot χ ς (F (Complex.exp (-((ς : ℂ) * Complex.I)) • w))) {w | Complex.exp (-((ς : ℂ) * Complex.I)) • w ∈ N} := fun w hw => by
  obtain ⟨⟨x, f, h1, h2⟩, h3, h4⟩ := h _ hw
  refine ⟨⟨_, _, congrArg (rot χ ς) h1, frame_cont h2 ς⟩, ?_, fun x' f' hx' U hU => ?_⟩
  · show (rot χ ς _).value = w
    rw [rot_value, h3, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  · have h5 : F (Complex.exp (-((ς : ℂ) * Complex.I)) • w) = fp cs (tx χ (-ς) x') (cont χ (-ς) f') := by
      rw [← rot_fp, ← hx']; show _ = rot χ (-ς) (rot χ ς _)
      rw [← rot_add, neg_add_cancel, rot_zero]
    have h6 : Tendsto (fun v : B → ℂ => Complex.exp (-((ς : ℂ) * Complex.I)) • v) (𝓝[{w | Complex.exp (-((ς : ℂ) * Complex.I)) • w ∈ N}] w) (𝓝[N] (Complex.exp (-((ς : ℂ) * Complex.I)) • w)) :=
      ((continuous_const_smul _).continuousWithinAt).tendsto_nhdsWithin fun v hv => hv
    have h7 : ∀ᶠ y in 𝓝 (tx χ (-ς) x'), tx χ ς y ∈ U := by
      have := (tx_cont (cs := cs) χ ς).tendsto (tx χ (-ς) x')
      rw [← tx_add, add_neg_cancel, tx_zero] at this
      exact this.eventually hU
    filter_upwards [h6.eventually (h4 _ _ h5 _ h7)] with v ⟨y, h8, h9⟩
    refine ⟨tx χ ς y, h8, ?_⟩
    show rot χ ς _ = _
    rw [h9, rot_fp, ← cont_add, add_neg_cancel, cont_zero]

/-- the Euler equation, locally uniform -/
theorem euler_loc {z : B → ℂ} {δ : ℝ} (hδ : 0 < δ) (hb : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ i, IsSol cs χ (fun z => f z i) (Complex.exp (REDUCE.lam χ * ((t : ℂ) * Complex.I)) • z)) {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) δ) :
    f (Complex.exp (REDUCE.lam χ * ((t : ℂ) * Complex.I)) • z) = Complex.exp ((t : ℂ) * Complex.I) • f z := by
  let γ : ℝ → B → ℂ := fun t => Complex.exp (REDUCE.lam χ * ((t : ℂ) * Complex.I)) • z
  have hγ0 : γ 0 = z := by show Complex.exp (REDUCE.lam χ * (((0 : ℝ) : ℂ) * Complex.I)) • z = _; simp
  have hd : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I)) • f (γ t)) 0 t := by
    intro t ht
    have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa using this
    have a2 : HasDerivAt γ ((REDUCE.lam χ * Complex.I) • γ t) t := by
      have := (a1.const_mul (REDUCE.lam χ)).cexp.smul_const z
      convert this using 1
      show _ • (_ • _) = _
      rw [smul_smul, mul_comm]
    have a3 : DifferentiableAt ℂ f (γ t) := differentiableAt_pi.2 fun i => (hb t ht i).1.differentiableAt
    have a4 : HasDerivAt (fun t => f (γ t)) (Complex.I • f (γ t)) t := by
      have b1 : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f (γ t)).restrictScalars ℝ) (γ t) := a3.hasFDerivAt.restrictScalars ℝ
      have b2 : HasDerivAt (fun t => f (γ t)) _ t := b1.comp_hasDerivAt t a2
      convert b2 using 1
      show _ = fderiv ℂ f (γ t) ((REDUCE.lam χ * Complex.I) • γ t)
      funext i
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, CLFOLDOPP.fd_coord (fun i => (hb t ht i).1.differentiableAt), (hb t ht i).2.self_of_nhds.2, smul_eq_mul, smul_eq_mul]
      have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (show χ.order + 2 ≠ 0 by omega)
      show Complex.I * f (γ t) i = REDUCE.lam χ * Complex.I * (((χ.order : ℂ) + 2) / 2 * f (γ t) i)
      generalize f (γ t) i = v
      unfold REDUCE.lam
      field_simp
    have a5 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I))) (Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I) t := a1.neg.cexp
    have a6 := a5.smul a4
    convert a6 using 1
    rw [smul_smul, ← add_smul]
    have : Complex.exp (-((t : ℂ) * Complex.I)) * Complex.I + Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I = 0 := by ring
    rw [this, zero_smul]
  have h5 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) ht (Metric.mem_ball_self hδ)
  simp only [hγ0, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul] at h5
  rw [← h5, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- **the continuation is locally constant**: near `e^(2iς₀/L) x` the germs for `ς` near `ς₀` agree with the germ for `ς₀`. So `cont ς f` is the analytic continuation of `f` along the arc. -/
theorem cont_loc (hf : IsFrame cs χ f x) (ς₀ : ℝ) : ∀ᶠ ς in 𝓝 ς₀, cont χ ς f =ᶠ[𝓝 (vc cs (tx χ ς x).1)] cont χ ς₀ f := by
  have h1 : ∀ᶠ z in 𝓝 (vc cs x.1), ∀ i, IsSol cs χ (fun z => f z i) z := eventually_all.2 fun i => CLMAXI.sol_ev (hf.1 i)
  have h2 : Continuous fun q : ℝ × (B → ℂ) => Complex.exp (REDUCE.lam χ * ((q.1 : ℂ) * Complex.I)) • q.2 := by fun_prop
  have h3 : ∀ᶠ q : ℝ × (B → ℂ) in 𝓝 ((0 : ℝ), vc cs x.1), ∀ i, IsSol cs χ (fun z => f z i) (Complex.exp (REDUCE.lam χ * ((q.1 : ℂ) * Complex.I)) • q.2) := by
    have := h2.tendsto ((0 : ℝ), vc cs x.1)
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, one_smul] at this
    exact this.eventually h1
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨p1, hp1, p2, hp2, hpp⟩ := h3
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hp1
  have h4 : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ z, p2 z → cont χ t f z = f z := fun t ht z hz => by
    have ht' : -t ∈ Metric.ball (0 : ℝ) δ := by simpa using ht
    have := euler_loc (χ := χ) hδ (fun s hs => hpp (hball s hs) hz) ht'
    unfold cont
    rw [show -(REDUCE.lam χ * ((t : ℂ) * Complex.I)) = REDUCE.lam χ * (((-t : ℝ) : ℂ) * Complex.I) by push_cast; ring, this, smul_smul, ← Complex.exp_add,
      show (t : ℂ) * Complex.I + ((-t : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul]
  have h5 : Continuous fun q : ℝ × (B → ℂ) => Complex.exp (-(REDUCE.lam χ * ((ς₀ : ℂ) * Complex.I))) • q.2 := by fun_prop
  -- the point `e^(2i(ς - ς₀)/L) x`
  have h6 : ∀ᶠ ς in 𝓝 ς₀, ∀ᶠ z in 𝓝 (Complex.exp (REDUCE.lam χ * (((ς - ς₀ : ℝ) : ℂ) * Complex.I)) • vc cs x.1), p2 z := by
    have h7 : Continuous fun ς : ℝ => Complex.exp (REDUCE.lam χ * (((ς - ς₀ : ℝ) : ℂ) * Complex.I)) • vc cs x.1 := by fun_prop
    have h8 := h7.tendsto ς₀
    simp only [sub_self, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, one_smul] at h8
    exact h8.eventually hp2.eventually_nhds
  have h9 : ∀ᶠ ς in 𝓝 ς₀, ς - ς₀ ∈ Metric.ball (0 : ℝ) δ := by
    filter_upwards [Metric.ball_mem_nhds ς₀ hδ] with ς h
    rw [Metric.mem_ball, Real.dist_eq] at h ⊢; rwa [sub_zero]
  filter_upwards [h6, h9] with ς h10 h11
  have h12 : Continuous fun z : B → ℂ => Complex.exp (-(REDUCE.lam χ * ((ς₀ : ℂ) * Complex.I))) • z := continuous_const_smul _
  have h13 := h12.tendsto (vc cs (tx χ ς x).1)
  have h14 : Complex.exp (-(REDUCE.lam χ * ((ς₀ : ℂ) * Complex.I))) • vc cs (tx χ ς x).1 = Complex.exp (REDUCE.lam χ * (((ς - ς₀ : ℝ) : ℂ) * Complex.I)) • vc cs x.1 := by
    rw [vc_tx, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h14] at h13
  filter_upwards [h13.eventually h10] with z hz
  rw [show ς = ς₀ + (ς - ς₀) by ring, cont_add]
  show _ • cont χ _ f _ = _ • f _
  rw [h4 _ h11 _ hz]

/-- the real form is kept by the continuation along the arc -/
theorem cont_real {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) (hf : IsFrame cs χ f x) (hr : ∀ i, (fun z => f z i) ∈ R x) (ς : ℝ) : ∀ i, (fun z => cont χ ς f z i) ∈ R (tx χ ς x) := by
  let S : Set ℝ := {ς | ∀ i, (fun z => cont χ ς f z i) ∈ R (tx χ ς x)}
  have hc : Continuous fun ς : ℝ => tx χ ς x := by
    refine rv_emb.isInducing.continuous_iff.2 ?_
    have : (rv cs ∘ fun ς : ℝ => tx χ ς x) = fun ς : ℝ => Complex.exp (REDUCE.lam χ * ((ς : ℂ) * Complex.I)) • rv cs x := funext fun ς => vc_tx χ ς x
    rw [this]; fun_prop
  have key : ∀ ς₀ : ℝ, ∀ᶠ ς in 𝓝 ς₀, ς ∈ S ↔ ς₀ ∈ S := fun ς₀ => by
    obtain ⟨q, hq⟩ := CLMAXI.rf_near hR (tx χ ς₀ x)
    have hf0 := frame_cont hf ς₀
    have h2 : ∀ i, ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs (tx χ ς₀ x).1), cont χ ς₀ f z i = ∑ j, c j * q z j := fun i =>
      sol_span cs χ (CLMAXI.reg_ne _) (hf0.1 i) hq.self_of_nhds.1.1 hq.self_of_nhds.1.2
    choose D hD using h2
    have h3 : ∀ᶠ e' in 𝓝 (tx χ ς₀ x), CLMAXI.RF cs χ R q e' ∧ ∀ᶠ z in 𝓝 (rv cs e'), ∀ i, cont χ ς₀ f z i = ∑ j, D i j * q z j := hq.and (ev_iff.2 (eventually_all.2 hD).eventually_nhds)
    have h4 : ∀ (g : (B → ℂ) → B → ℂ) (e' : Reg cs), CLMAXI.RF cs χ R q e' → (∀ᶠ z in 𝓝 (vc cs e'.1), ∀ i, g z i = ∑ j, D i j * q z j) → ((∀ i, (fun z => g z i) ∈ R e') ↔ ∀ i, ∃ c : B → ℝ, (fun j => (c j : ℂ)) = D i) := fun g e' h5 h6 => by
      refine forall_congr' fun i => (h5.2 _).trans (exists_congr fun c => ⟨fun h7 => CLMAXI.frame_uniq h5.1 ?_, fun h7 => ?_⟩)
      · filter_upwards [h6, h7] with z h8 h9
        rw [← h9, h8]
      · filter_upwards [h6] with z h8
        rw [h8, ← h7]
    filter_upwards [(hc.tendsto ς₀).eventually h3, cont_loc hf ς₀] with ς h5 h6
    refine (h4 _ _ h5.1 ?_).trans (h4 _ _ hq.self_of_nhds (eventually_all.2 hD)).symm
    filter_upwards [h5.2, h6] with z h7 h8 i
    rw [h8, h7]
  have h1 : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; exact fun ς h => (key ς).mono fun s hs h' => h (hs.1 h')
    · rw [isOpen_iff_mem_nhds]; exact fun ς h => (key ς).mono fun s hs => hs.2 h
  have h2 : S = Set.univ := h1.eq_univ ⟨0, fun i => by rw [cont_zero, tx_zero]; exact hr i⟩
  have : ς ∈ S := by rw [h2]; trivial
  exact this

end Fl
end FLISO2
end

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)
open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an)
open FANCHAR (Lists mem_ap)
/-! ## Part 3: the maps of the belt -/

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The functions `p_j` of the text: `p_j` spans the period functions on `V_+ + iV` that vanish on the edge condition of the node `j` (`p_j` is a positive multiple of the edge basis `p⁰` with `p⁰_j(ω_i) = δ_ij`), and the positive factors are chosen such that the half turns are
`t_k p_j = p_j + i Γ_kj p_k` (`Γ_kk = 0`). -/
def IsP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (P : B → (B → ℂ) → ℂ) : Prop :=
  (∃ (p : B → (B → ℂ) → ℂ) (s : B → ℝ), IsEdgeBasis cs χ ω p ∧ (∀ j, 0 < s j) ∧ ∀ j z, P j z = s j * p j z) ∧
  ∀ k j, CLHREAL.IsTurn cs χ 1 k (P j) fun z => P j z + Complex.I * ((if k = j then 0 else gam M k j : ℝ) : ℂ) * P k z

/-- the time `s` of the place `(s, j)` of `O_t`: `s = t` for `j ∈ I_t` and `s = t - 1` for the other nodes -/
def pt {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) (j : B) : ℤ := if χ.colour j = ct t then t else t - 1

/-- the point `v` with `v_(s,j) = e^(i(ς - sπ/2)) p_j(x)` -/
noncomputable def bv {cs : CoxeterSystem M W} (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (t : ℤ) (ς : ℝ) (x : B → ℝ) : B → ℂ := fun j =>
  Complex.exp (((ς - pt χ t j * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * P j (re2c x)

/-- the family `f_(s,j) = e^(-isπ/2) p_j` -/
noncomputable def bf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (t : ℤ) (z : B → ℂ) : B → ℂ := fun j =>
  Complex.exp (((-(pt χ t j * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) * P j z

/-- the values of `𝓑_t`: for `x ∈ V_+` and `tπ/2 < ς < (t+1)π/2`, `F(v) = [e^(2iς/L) x, f]` at `v_(s,j) = e^(i(ς - sπ/2)) p_j(x)`, with `f_(s,j) = e^(-isπ/2) p_j` continued along the arc from `x` -/
def BeltVal {cs : CoxeterSystem M W} (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (t : ℤ) (F : (B → ℂ) → FP cs) : Prop :=
  ∀ (y : Reg cs) (x : B → ℝ), x ∈ oCh M → vc cs y.1 = re2c x → ∀ ς : ℝ, t * (Real.pi / 2) < ς → ς < (t + 1) * (Real.pi / 2) →
    F (bv χ P t ς x) = fp cs (tx χ ς y) (cont χ ς (bf χ P t))

/-- `p^O`: `p_i` for `i ∈ I_0` and `i p_k` for `k ∈ I_1` -/
noncomputable def pO {cs : CoxeterSystem M W} (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j => if χ.colour j = false then P j z else Complex.I * P j z

/-- `ℂ^A_→`: all real parts are positive -/
def RP (B : Type) : Set (B → ℂ) := {w | ∀ j, 0 < (w j).re}

/-- the values of `𝒢_O` in the theorem on the first tube: `F(w) = [e^(-iε) x, p^O]` at `w = p^O(e^(-iε) x)`, for `x ∈ V_+` and `0 < ε < π/L` -/
def BaseVal {cs : CoxeterSystem M W} (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (F : (B → ℂ) → FP cs) : Prop :=
  ∀ (e : Reg cs) (x : B → ℝ) (ε : ℝ), x ∈ oCh M → 0 < ε → ε < Real.pi / (χ.order + 2) → vc cs e.1 = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) • re2c x → F (pO χ P (vc cs e.1)) = fp cs e (pO χ P)

/-- the real spaces `ℳ_ℝ(x)` of the colouring `I = I_0 ⊔ I_1`: -/
def RM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) : Reg cs → Set ((B → ℂ) → ℂ) := CLHREAL.RF cs (QGFan.op χ) P

/-- a flat map is real: at each point its frame consists of functions of `ℳ_ℝ` -/
def RealOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (F : (B → ℂ) → FP cs) (N : Set (B → ℂ)) : Prop :=
  ∀ w ∈ N, ∀ x f, F w = fp cs x f → ∀ i, (fun z => f z i) ∈ RM cs χ P x
end Def

section Maps
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {P : B → (B → ℂ) → ℂ} {f f' : (B → ℂ) → B → ℂ} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {s : B → ℝ}

theorem cont_congr {x : Reg cs} (h : f =ᶠ[𝓝 (vc cs x.1)] f') (ς : ℝ) : cont χ ς f =ᶠ[𝓝 (vc cs (tx χ ς x).1)] cont χ ς f' := by
  have h1 : Continuous fun z : B → ℂ => Complex.exp (-(REDUCE.lam χ * ((ς : ℂ) * Complex.I))) • z := continuous_const_smul _
  have h2 := h1.tendsto (vc cs (tx χ ς x).1)
  rw [vc_tx, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h2
  rw [vc_tx]
  filter_upwards [h2.eventually h] with z hz
  unfold cont; rw [hz]

theorem fp_congr {x : Reg cs} (h : f =ᶠ[𝓝 (vc cs x.1)] f') : fp cs x f = fp cs x f' :=
  fp_eq.2 ⟨1, one_smul _ _, (ev_iff.2 h).mono fun y hy => by dsimp only; rw [one_smul]; exact hy.symm⟩

theorem tube_op : IsOpen (OBEDGE.tube M) := by
  have : OBEDGE.tube M = ⋂ j, {z : B → ℂ | 0 < (pr M (simpleRoot j) z).re} := by ext z; simp [OBEDGE.tube]
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp ?_)
  exact (pr M (simpleRoot j)).continuous

theorem tp_eq (ς : ℝ) {y : Reg cs} {x : B → ℝ} (h : vc cs y.1 = re2c x) : vc cs (tx χ ς y).1 = tp cs χ ς x := by rw [vc_tx, h]; rfl

/-- inside `V_+ + iV` the continuation along the arc of a family of period functions on `V_+ + iV` is the family itself -/
theorem cont_tube (hM : IsIrreducible M) (hf : ∀ z ∈ OBEDGE.tube M, ∀ i, IsSol cs χ (fun z => f z i) z) {y : Reg cs} {x : B → ℝ} (hx : x ∈ oCh M) (hy : vc cs y.1 = re2c x) {r : ℝ} (hr : |r| < Real.pi) :
    cont χ r f =ᶠ[𝓝 (vc cs (tx χ r y).1)] f := by
  set δ := (|r| + Real.pi) / 2 with hδ
  have h0 := abs_nonneg r
  have h1 : 0 < δ := by rw [hδ]; linarith [Real.pi_pos]
  have h2 : δ < Real.pi := by rw [hδ]; linarith
  have h3 : ∀ᶠ z in 𝓝 (vc cs y.1), ∀ t ∈ Set.Icc (-δ) δ, Complex.exp (REDUCE.lam χ * ((t : ℂ) * Complex.I)) • z ∈ OBEDGE.tube M := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h4 : Continuous fun q : (B → ℂ) × ℝ => Complex.exp (REDUCE.lam χ * ((q.2 : ℂ) * Complex.I)) • q.1 := by fun_prop
    refine h4.continuousAt.eventually (tube_op.mem_nhds ?_)
    show Complex.exp (REDUCE.lam χ * ((t : ℂ) * Complex.I)) • vc cs y.1 ∈ _
    rw [hy]; exact tp_tube cs hM ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx
  have h5 : Continuous fun z : B → ℂ => Complex.exp (-(REDUCE.lam χ * ((r : ℂ) * Complex.I))) • z := continuous_const_smul _
  have h6 := h5.tendsto (vc cs (tx χ r y).1)
  rw [vc_tx, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h6
  rw [vc_tx]
  filter_upwards [h6.eventually h3] with z hz
  have h7 := euler_loc (χ := χ) (f := f) h1 (fun t ht i => hf _ (hz t (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht; exact ⟨ht.1.le, ht.2.le⟩)) i) (t := r)
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hδ]; linarith)
  unfold cont
  rw [← h7, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- the base map is known at all points of the turned chamber -/
theorem base_all (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) {Γ₀ : (B → ℂ) → Orb cs} (h : Base cs χ p s Γ₀) {x : B → ℝ} (hx : x ∈ oCh M) {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2))
    {e : Reg cs} (he : vc cs e.1 = tp cs χ t x) : TFrame cs χ Γ₀ (QQ χ s p (vc cs e.1)) e (QQ χ s p) := by
  obtain ⟨hF, t₁, ht₁, x₁, hx₁, e₁, he₁, hT⟩ := h
  have pi0 := Real.pi_pos
  have hd : ∃ d : Orb cs, True := ⟨oc cs e, trivial⟩
  obtain ⟨d, -⟩ := hd
  have m1 : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), t ∈ Set.Ioo (-Real.pi) Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have s0 : ∀ᶠ z in 𝓝 (tp cs χ t₁ x₁), Γ₀ (QQ χ s p z) = oz cs d z := by
    have he' : vc cs e₁.1 = tp cs χ t₁ x₁ := he₁
    have hw : QQ χ s p (vc cs e₁.1) ∈ HP B := by rw [he']; exact QQ_ray hM hω hp hs hx₁ ht₁
    have h1 := (near_right hT (hF.at HP_open hw)).2
    have h2 : ∀ᶠ z in 𝓝 (rv cs e₁), Γ₀ (QQ χ s p z) = oz cs d z := ev_iff.1 (h1.mono fun e' he' => by rw [oz_rv]; exact he')
    rwa [show rv cs e₁ = tp cs χ t₁ x₁ from he'] at h2
  have hreg : ∀ x ∈ oCh M, ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), tp cs χ t x ∈ OBEDGE.tube M := fun x hx t ht => tp_tube cs hM (m1 t ht) hx
  have s1 : ∀ᶠ z in 𝓝 (tp cs χ t x), Γ₀ (QQ χ s p z) = oz cs d z := by
    refine cont_z hM HP_open hF (K := (fun y : ℝ × (B → ℝ) => tp cs χ y.1 y.2) '' (Set.Ioo 0 (Real.pi / 2) ×ˢ oCh M))
      (((convex_Ioo _ _).prod oCh_convex).isPreconnected.image _ tp_cont.continuousOn) ?_ ?_ ?_ ⟨(t₁, x₁), ⟨ht₁, hx₁⟩, rfl⟩ s0 _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact QQ_an hM hω hp hs (hreg _ hy t ht)
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact QQ_ray hM hω hp hs hy ht
    · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact regZ_of (tube_reg cs hM χ (hreg _ hy t ht))
  have hw : QQ χ s p (vc cs e.1) ∈ HP B := by rw [he]; exact QQ_ray hM hω hp hs hx ht
  have s2 : ∀ᶠ e' in 𝓝 e, Γ₀ (QQ χ s p (vc cs e'.1)) = oc cs e' := by
    have h3 : ∀ᶠ z in 𝓝 (vc cs e.1), Γ₀ (QQ χ s p z) = oz cs d z := by rw [he]; exact s1
    refine (ev_iff.2 h3).mono fun e' h => ?_
    rw [oz_rv] at h; exact h
  obtain ⟨g, hg⟩ := hF.2 _ hw e s2.self_of_nhds
  refine ⟨s2.self_of_nhds, QQ_frame cs hM hω hp hs (by rw [he]; exact hreg _ hx t ht), ?_⟩
  have hc : ContinuousAt (QQ χ s p) (vc cs e.1) := (QQ_an hM hω hp hs (by rw [he]; exact hreg _ hx t ht)).continuousAt
  have hc2 : Tendsto (fun q : (B → ℂ) × Reg cs => (QQ χ s p (vc cs q.2.1), q.2)) (𝓝 (QQ χ s p (vc cs e.1), e)) (𝓝 (QQ χ s p (vc cs e.1), e)) := by
    have h4 : ContinuousAt (fun e' : Reg cs => QQ χ s p (rv cs e')) e := ContinuousAt.comp (g := QQ χ s p) (f := rv cs) hc rv_emb.continuous.continuousAt
    exact Tendsto.prodMk_nhds (h4.tendsto.comp (continuous_snd.tendsto (QQ χ s p (vc cs e.1), e))) (continuous_snd.tendsto _)
  filter_upwards [hg.2.2, hc2.eventually hg.2.2, (continuous_snd.tendsto (QQ χ s p (vc cs e.1), e)).eventually s2] with q h5 h6 h7 h8
  rw [← h5 h8]; exact (h6 h7).symm

theorem oCh_ne (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) : ∃ x : B → ℝ, x ∈ oCh M := by
  obtain ⟨x, h1, h2⟩ := PP_onto cs hM hω hp (y := fun _ => 1) fun _ => zero_le_one
  exact ⟨x, (PP_open cs hM hω hp h1).2 fun j => by rw [h2]; exact one_pos⟩

/-- a multiple of a half turn -/
theorem turn_smul (c : ℂ) {σ : ℝ} {j : B} {f g : (B → ℂ) → ℂ} (h : CLHREAL.IsTurn cs χ σ j f g) : CLHREAL.IsTurn cs χ σ j (fun z => c * f z) fun z => c * g z := by
  obtain ⟨F, h1, h3, h4⟩ := h
  refine ⟨fun z => c * F z, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · have := CLHREAL.sol_sum cs χ (Finset.univ : Finset Unit) (G := fun _ => F) (fun _ => h1 z hz) fun _ => c
    simpa using this
  · dsimp only; rw [h3 z hz hz']
  · dsimp only; rw [← h4 z hz hz']

/-- the data behind the functions `p_j` -/
theorem data (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) : ∃ (p : B → (B → ℂ) → ℂ) (s : B → ℝ) (d : B → B → ℝ) (Γ : Bool → (B → ℂ) → Orb cs),
    IsEdgeBasis cs χ ω p ∧ (∀ j, 0 < s j) ∧ (∀ j z, P j z = s j * p j z) ∧ (∀ c, Base cs (ch χ c) p s (Γ c)) ∧ Joint cs χ p d ∧ ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j := by
  obtain ⟨⟨p, s, hp, hs, hPp⟩, ht⟩ := hP
  have hsn : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  obtain ⟨d, hd⟩ := halfNum_ex hM h2 χ hω hp
  have hds : ∀ j k, j ≠ k → s k * d j k = gam M j k * s j := fun j k hjk => by
    obtain ⟨x, hx⟩ := oCh_ne hM hω hp
    have hsol : ∀ (a b : ℂ) (z : B → ℂ), z ∈ OBEDGE.tube M → IsSol cs χ (fun z => a * p k z + b * p j z) z := fun a b z hz => by
      have := CLHREAL.sol_sum cs χ (Finset.univ : Finset Bool) (G := fun i => if i then p k else p j) (z₀ := z) (fun i => by cases i; exacts [(hp.1 j).1 z hz, (hp.1 k).1 z hz]) fun i => if i then a else b
      simpa using this
    have h3 := turn_smul (s k : ℂ) (hd.2 1 (Or.inl rfl) j k)
    have h4 : CLHREAL.IsTurn cs χ 1 j (fun z => (s k : ℂ) * p k z) fun z => P k z + Complex.I * ((if j = k then 0 else gam M j k : ℝ) : ℂ) * P j z := by
      rw [show (fun z => (s k : ℂ) * p k z) = P k from funext fun z => (hPp k z).symm]; exact ht j k
    have h5 := CLHREAL.turn_uniq' cs χ (Or.inl rfl) (fun z hz => ?_) (fun z hz => ?_) h3 h4 (re2c x) (re2c_tube.2 hx)
    · have h6 := (PP_open cs hM hω hp fun i => (hx i).le).1 hx j
      have h7 : p j (re2c x) ≠ 0 := by rw [edge_real cs hM hω hp (fun i => (hx i).le) j]; exact Complex.ofReal_ne_zero.2 h6.ne'
      rw [hPp, hPp, ite_eq_right hjk] at h5
      have h8 : (s k : ℂ) * (d j k : ℂ) = (gam M j k : ℂ) * s j := by
        refine mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero h7) ?_
        push_cast at h5
        linear_combination h5
      exact_mod_cast h8
    · have := hsol (s k) ((s k : ℂ) * (Complex.I * d j k)) z hz
      refine (congrArg (fun g => IsSol cs χ g z) (funext fun z => ?_)).mp this
      push_cast; ring
    · have := hsol (s k) (Complex.I * gam M j k * s j) z hz
      refine (congrArg (fun g => IsSol cs χ g z) (funext fun z => ?_)).mp this
      rw [hPp, hPp, ite_eq_right hjk]; ring
  refine ⟨p, s, d, ?_⟩
  obtain ⟨Γ₁, h5⟩ := CLBASE.base hM h2 χ hω hp hs
  obtain ⟨Γ₂, h6⟩ := CLBASE.base hM h2 (QGFan.op χ) hω (CLBASE.eb_op hp) hs
  refine ⟨fun c => if c then Γ₁ else Γ₂, hp, hs, hPp, fun c => by cases c; exacts [h6, h5], ((CLENDS.unitProof_CLENDS B W M cs hM h2 χ ω hω p hp).2.2.2 d hd).1, fun j k hjk => ?_⟩
  exact hds j k hjk

/-- functions `p_j` with these half turns exist -/
theorem isP_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) : ∃ P, IsP cs χ ω P := by
  obtain ⟨p, hp⟩ := ((CLORTH.unitProof_CLORTH B W M cs hM χ).2 ω hω).1
  obtain ⟨d, hd⟩ := halfNum_ex hM h2 χ hω hp
  obtain ⟨s, hs, hsd⟩ := CLNUM.num_all hM h2 hω hp hd
  refine ⟨fun j z => s j * p j z, ⟨p, s, hp, hs, fun _ _ => rfl⟩, fun k j => ?_⟩
  obtain ⟨F, h1, h3, h4⟩ := hd.2 1 (Or.inl rfl) k j
  refine ⟨fun z => (s j : ℂ) * F z, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · have := CLHREAL.sol_sum cs χ (Finset.univ : Finset Unit) (G := fun _ => F) (fun _ => h1 z hz) fun _ => (s j : ℂ)
    simpa using this
  · dsimp only; rw [h3 z hz hz']
  · dsimp only; rw [← h4 z hz hz']
    have h5 : (s j : ℂ) * (d k j : ℂ) = ((if k = j then 0 else gam M k j : ℝ) : ℂ) * s k := by
      by_cases hkj : k = j
      · subst hkj; rw [hd.1]; simp
      · have := hsd k j hkj
        rw [ite_eq_right hkj]; unfold gam; exact_mod_cast this
    push_cast; linear_combination (-Complex.I) * p k z * h5

theorem tp_ch (c : Bool) (t : ℝ) (x : B → ℝ) : tp cs (ch χ c) t x = tp cs χ t x := by
  cases c
  · show tp cs (QGFan.op χ) t x = _
    unfold tp; rw [QGFan.op_order]
  · rfl

theorem tframe_ch (c : Bool) : TFrame cs (ch χ c) = TFrame cs χ := by cases c; exacts [tframe_op, rfl]
theorem sol_ch (c : Bool) {u : (B → ℂ) → ℂ} {z : B → ℂ} : IsSol cs (ch χ c) u z ↔ IsSol cs χ u z := by cases c; exacts [CLBASE.isSol_op, Iff.rfl]

theorem bf_QQ (hPp : ∀ j z, P j z = s j * p j z) (t : ℤ) (z : B → ℂ) : bf χ P t z = Complex.exp (((-(t * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) • QQ (ch χ (ct t)) s p z := by
  funext j
  rw [Pi.smul_apply, smul_eq_mul, QQ_ch]
  unfold bf pt ks
  split_ifs with h
  · rw [hPp]
  · have h1 : Complex.exp (((-(((t - 1 : ℤ) : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) = Complex.exp (((-(t * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) * Complex.I := by
      rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_add]; congr 1; push_cast; rw [Complex.exp_pi_div_two_mul_I]; ring
    rw [h1, hPp]; ring

theorem bf_frame (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) (hPp : ∀ j z, P j z = s j * p j z) (t : ℤ) {y : Reg cs} (hy : vc cs y.1 ∈ OBEDGE.tube M) : IsFrame cs χ (bf χ P t) y := by
  have h1 := QQ_frame cs hM hω ((ch_edge (ct t)).2 hp) hs hy
  have h2 : IsFrame cs χ (QQ (ch χ (ct t)) s p) y := ⟨fun i => (sol_ch _).1 (h1.1 i), h1.2⟩
  have h3 := frame_smulL (Complex.exp_ne_zero (((-(t * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I)) h2
  rwa [← funext (bf_QQ (χ := χ) hPp t)] at h3

theorem reg_at (hM : IsIrreducible M) (χ : Bicolouring cs) {x : B → ℝ} (hx : x ∈ oCh M) : ∃ y : Reg cs, vc cs y.1 = re2c x := regZ_ex (regZ_of (tube_reg cs hM χ (re2c_tube.2 hx)))

/-- the value of the family `f` at `e^(2iς/L) x` is the point `v` of the text -/
theorem bv_val (t : ℤ) (ς : ℝ) {y : Reg cs} {x : B → ℝ} (hy : vc cs y.1 = re2c x) : cont χ ς (bf χ P t) (vc cs (tx χ ς y).1) = bv χ P t ς x := by
  rw [cont_tx, hy]; funext j
  rw [Pi.smul_apply, smul_eq_mul]; unfold bf bv
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem bv_HP (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) (hPp : ∀ j z, P j z = s j * p j z) (t : ℤ) {ς : ℝ} (h1 : t * (Real.pi / 2) < ς) (h2 : ς < (t + 1) * (Real.pi / 2)) {x : B → ℝ} (hx : x ∈ oCh M) :
    bv χ P t ς x = QQ (ch χ (ct t)) s p (tp cs χ (ς - t * (Real.pi / 2)) x) ∧ bv χ P t ς x ∈ HP B := by
  have hr : ς - t * (Real.pi / 2) ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h3 : bv χ P t ς x = QQ (ch χ (ct t)) s p (tp cs χ (ς - t * (Real.pi / 2)) x) := by
    obtain ⟨y, hy⟩ := reg_at hM χ hx
    have pi0 := Real.pi_pos
    have h4 := (cont_tube (f := QQ (ch χ (ct t)) s p) hM (fun z hz i => (sol_ch _).1 ((QQ_frame cs hM hω ((ch_edge (ct t)).2 hp) hs hz).1 i)) hx hy (r := ς - t * (Real.pi / 2)) (by rw [abs_of_pos hr.1]; linarith [hr.2])).self_of_nhds
    rw [← tp_eq _ hy, ← h4, ← bv_val t ς hy, cont_tx, cont_tx, bf_QQ hPp, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  refine ⟨h3, ?_⟩
  rw [h3, ← tp_ch (ct t)]; exact QQ_ray hM hω ((ch_edge (ct t)).2 hp) hs hx hr

theorem act_smul_flat {F : (B → ℂ) → FP cs} {N : Set (B → ℂ)} (θ : ℝ) (h : IsFlat cs χ F N) : IsFlat cs χ (fun v => act (fun u => Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • u) (rot χ θ (F v))) N := by
  have h1 := flat_act (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _)) (flat_rot θ h)
  have h2 : ∀ v : B → ℂ, Complex.exp (-((θ : ℂ) * Complex.I)) • (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _)).symm v = v := fun v => by
    obtain ⟨u, rfl⟩ := (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _)).surjective v
    rw [LinearEquiv.symm_apply_apply]
    show _ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • u
    congr 2; push_cast; ring
  have h3 : ((LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) (Complex.exp_ne_zero _)).symm ⁻¹' {w | Complex.exp (-((θ : ℂ) * Complex.I)) • w ∈ N}) = N := by
    ext v; show Complex.exp (-((θ : ℂ) * Complex.I)) • _ ∈ N ↔ _; rw [h2]
  rw [h3] at h1
  simp only [h2] at h1
  exact h1

/-- **the maps of the belt**, with their places -/
theorem belt_ex (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) (hPp : ∀ j z, P j z = s j * p j z) {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) (t : ℤ) :
    ∃ F, IsFlat cs χ F (HP B) ∧ BeltVal χ P t F ∧ ∀ v, (F v).place = tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v) ∨ v ∉ HP B := by
  have hΓ : FlatOn cs χ (Γ (ct t)) (HP B) := by have := (hB (ct t)).1; rwa [ch_flat] at this
  obtain ⟨F, h1, h2⟩ := of_flat HP_open hΓ
  refine ⟨_, act_smul_flat (t * (Real.pi / 2)) h1, fun y x hx hy ς h3 h4 => ?_, fun v => ?_⟩
  · obtain ⟨h5, h6⟩ := bv_HP hM hω hp hs hPp t h3 h4 hx
    set θ : ℝ := t * (Real.pi / 2) with hθ
    have hr : ς - θ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have h7 := base_all hM hω ((ch_edge (ct t)).2 hp) hs (hB (ct t)) hx hr (e := tx χ (ς - θ) y) (by rw [tp_ch]; exact tp_eq _ hy)
    rw [tframe_ch, tp_eq _ hy, ← h5] at h7
    have h8 := h2 _ h6 _ _ h7
    dsimp only
    rw [h8, rot_fp, act_fp, ← tx_add, add_sub_cancel]
    refine fp_congr ?_
    have pi0 := Real.pi_pos
    have h9 := cont_tube (f := bf χ P t) hM (fun z hz i => by
      obtain ⟨e, he⟩ := regZ_ex (regZ_of (tube_reg cs hM χ hz))
      have := (bf_frame hM hω hp hs hPp t (y := e) (by rw [show vc cs e.1 = z from he]; exact hz)).1 i
      rwa [show vc cs e.1 = z from he] at this) hx hy (r := ς - θ) (by rw [abs_of_pos hr.1]; linarith [hr.2])
    have h10 := cont_congr (χ := χ) h9 θ
    rw [← tx_add, add_sub_cancel, ← cont_add, add_sub_cancel] at h10
    refine Filter.EventuallyEq.trans (Eventually.of_forall fun z => ?_) h10.symm
    unfold cont
    rw [bf_QQ hPp, smul_comm]
  · by_cases hv : v ∈ HP B
    · refine Or.inl ?_
      rw [act_place, rot_place]; congr 1
      obtain ⟨e, he⟩ := oc_surj cs (Γ (ct t) v)
      obtain ⟨g, hg⟩ := hΓ.2 v hv e he.symm
      rw [h2 v hv e g hg]; exact he
    · exact Or.inr hv

/-- uniqueness of the maps of the belt -/
theorem belt_uniq (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (t : ℤ) {F F' : (B → ℂ) → FP cs} (h : IsFlat cs χ F (HP B)) (h' : IsFlat cs χ F' (HP B)) (hv : BeltVal χ P t F) (hv' : BeltVal χ P t F') : Set.EqOn F F' (HP B) := by
  obtain ⟨⟨p, s, hp, hs, hPp⟩, -⟩ := hP
  obtain ⟨x, hx⟩ := oCh_ne hM hω hp
  obtain ⟨y, hy⟩ := reg_at hM χ hx
  have pi0 := Real.pi_pos
  have h1 : (t : ℝ) * (Real.pi / 2) < t * (Real.pi / 2) + Real.pi / 4 := by linarith
  have h2 : (t : ℝ) * (Real.pi / 2) + Real.pi / 4 < (t + 1) * (Real.pi / 2) := by linarith
  exact flat_uniq hM HP_open HP_convex.isPreconnected h h' (bv_HP hM hω hp hs hPp t h1 h2 hx).2 ((hv y x hx hy _ h1 h2).trans (hv' y x hx hy _ h1 h2).symm)

theorem RM_scale (hs : ∀ j, 0 < s j) (hPp : ∀ j z, P j z = s j * p j z) : RM cs χ P = RM cs χ p := by
  have hsn : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  have h1 : ∀ (c : B → ℝ) z, CLHREAL.rc (QGFan.op χ) P c z = CLHREAL.rc (QGFan.op χ) p (fun i => c i * s i) z := fun c z => by
    unfold CLHREAL.rc CLHREAL.qq
    exact Finset.sum_congr rfl fun i _ => by rw [hPp]; push_cast; ring
  funext e; ext u
  unfold RM CLHREAL.RF
  refine and_congr Iff.rfl (exists_congr fun g => and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨c, hc⟩
    exact ⟨_, hc.mono fun z hz hz' => (hz hz').trans (h1 c _)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i / s i, hc.mono fun z hz hz' => (hz hz').trans ?_⟩
    rw [h1]; congr 1; funext i; rw [div_mul_cancel₀ _ (hs i).ne']

/-- the spaces `ℳ_ℝ(x)` are a real form, and at the points of `V_+ + iV` they are the real span of the `p^O_j` -/
theorem RM_form (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) : IsRealForm cs χ (RM cs χ P) ∧
    ∀ x : Reg cs, vc cs x.1 ∈ OBEDGE.tube M → ∀ u : (B → ℂ) → ℂ, u ∈ RM cs χ P x ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs x.1), u z = ∑ j, (c j : ℂ) * pO χ P z j := by
  obtain ⟨⟨p, s, hp, hs, hPp⟩, -⟩ := hP
  have hp' := CLBASE.eb_op hp
  obtain ⟨q, E⟩ := eb_of hM hω hp'
  choose dd d1 d2 d3 using CLHREAL.numbers cs hM h2 hω E
  have D : CLHREAL.TD cs (QGFan.op χ) p dd := ⟨fun s hs j k => d3 j s hs k, d1, (CLHREAL.half_bc cs hM h2 hω E d1 (fun j k => d2 j k) fun s hs j k => d3 j s hs k).1⟩
  obtain ⟨hR, hRe⟩ := CLHREAL.real_form cs hM hω E D
  have hsn : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  have hq : ∀ j z, pO χ P z j = s j * CLHREAL.qq (QGFan.op χ) p j z := fun j z => by
    unfold pO CLHREAL.qq
    show _ = (s j : ℂ) * ((if (!χ.colour j) = true then 1 else Complex.I) * p j z)
    rw [hPp]; cases χ.colour j <;> simp <;> ring
  rw [RM_scale hs hPp]
  refine ⟨⟨fun e => ?_, hR.2⟩, fun x hx u => (hRe x hx u).trans ⟨?_, ?_⟩⟩
  · obtain ⟨q, h1, h2⟩ := hR.1 e
    exact ⟨q, by rwa [frame_op] at h1, h2⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i / s i, hc.mono fun z hz => hz.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [hq]; have := hsn i; push_cast; field_simp
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i * s i, hc.mono fun z hz => hz.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [hq]; push_cast; ring

/-- the family `f` is, up to the sign, the family `p^O` -/
theorem bf_real (t : ℤ) (j : B) : ∃ r : ℝ, ∀ z, bf χ P t z j = r * pO χ P z j := by
  unfold bf pO
  have h0 : ∀ m : ℤ, Complex.exp (((-(((2 * m : ℤ) : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := fun m => by
    rw [show (((-(((2 * m : ℤ) : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) = ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast; rw [zpow_neg]; rw [← inv_zpow]; norm_num
  have h1 : (χ.colour j = false ∧ ∃ m : ℤ, pt χ t j = 2 * m) ∨ (χ.colour j = true ∧ ∃ m : ℤ, pt χ t j = 2 * m - 1) := by
    unfold pt
    rcases par t with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [ct_even]; cases hj : χ.colour j
      · exact Or.inl ⟨rfl, m, by simp⟩
      · exact Or.inr ⟨rfl, m, by simp⟩
    · rw [ct_odd]; cases hj : χ.colour j
      · exact Or.inl ⟨rfl, m - 1, by simp; ring⟩
      · exact Or.inr ⟨rfl, m, by simp⟩
  rcases h1 with ⟨h1, m, h2⟩ | ⟨h1, m, h2⟩
  · exact ⟨(-1 : ℝ) ^ m, fun z => by rw [h2, h0, ite_eq_left h1]⟩
  · refine ⟨(-1 : ℝ) ^ m, fun z => ?_⟩
    rw [h2, ite_eq_right (by simp [h1]), ← h0 m, ← mul_assoc]; congr 1
    rw [show (((-(((2 * m - 1 : ℤ) : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) = (((-(((2 * m : ℤ) : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]

/-- the frames of a flat map on a connected open set are real if one of them is real -/
theorem real_of_one (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) {N : Set (B → ℂ)} (hN : IsOpen N) (hc : IsPreconnected N) {F : (B → ℂ) → FP cs} (h : IsFlat cs χ F N) {w : B → ℂ} (hw : w ∈ N) {x : Reg cs} {f} (hx : F w = fp cs x f)
    (hr : ∀ i, (fun z => f z i) ∈ R x) : ∀ w ∈ N, ∀ x f, F w = fp cs x f → ∀ i, (fun z => f z i) ∈ R x := fun w' hw' x' f' hx' => by
  obtain ⟨h1, h2⟩ := pl_flat hM hN h
  exact (FR.of_one hR hN hc h2 ⟨w, hw, x, f, h1 w hw x f hx, hr⟩).2 w' hw' x' f' (h1 w' hw' x' f' hx')

theorem belt_real (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (t : ℤ) {F : (B → ℂ) → FP cs} (h : IsFlat cs χ F (HP B)) (hv : BeltVal χ P t F) : RealOn cs χ P F (HP B) := by
  obtain ⟨hR, hRe⟩ := RM_form hM h2 hω hP
  obtain ⟨⟨p, s, hp, hs, hPp⟩, -⟩ := hP
  obtain ⟨x, hx⟩ := oCh_ne hM hω hp
  obtain ⟨y, hy⟩ := reg_at hM χ hx
  have hy' : vc cs y.1 ∈ OBEDGE.tube M := by rw [hy]; exact re2c_tube.2 hx
  have pi0 := Real.pi_pos
  have h1 : (t : ℝ) * (Real.pi / 2) < t * (Real.pi / 2) + Real.pi / 4 := by linarith
  have h2 : (t : ℝ) * (Real.pi / 2) + Real.pi / 4 < (t + 1) * (Real.pi / 2) := by linarith
  refine real_of_one hM hR HP_open HP_convex.isPreconnected h (bv_HP hM hω hp hs hPp t h1 h2 hx).2 (hv y x hx hy _ h1 h2) (cont_real hR (bf_frame hM hω hp hs hPp t hy') (fun i => (hRe y hy' _).2 ?_) _)
  obtain ⟨r, hr⟩ := bf_real (χ := χ) (P := P) t i
  refine ⟨Pi.single i r, Eventually.of_forall fun z => ?_⟩
  rw [hr, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

/-! the first tube and `𝓑_0 = rot_(π/2) 𝒢_O(-i v)` -/
theorem RP_open : IsOpen (RP B) := by
  have : RP B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext w; simp [RP]
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
theorem RP_convex : Convex ℝ (RP B) := fun w hw w' hw' a b ha hb hab j => by
  have := convex_Ioi (0 : ℝ) (hw j) (hw' j) ha hb hab
  show 0 < ((a • w + b • w') j).re
  simpa using this

/-- the base point `e^(-iε) x` as a turned point -/
theorem eps_tx {ε : ℝ} {e y : Reg cs} {x : B → ℝ} (hy : vc cs y.1 = re2c x) (he : vc cs e.1 = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) • re2c x) : e = tx χ (-(ε * ((χ.order : ℝ) + 2) / 2)) y := by
  refine rv_emb.injective ?_
  show vc cs e.1 = vc cs (tx χ _ y).1
  rw [he, vc_tx, hy]; congr 2
  have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (show χ.order + 2 ≠ 0 by omega)
  unfold REDUCE.lam; push_cast; field_simp

theorem bf_zero : bf χ P 0 = pO χ P := by
  funext z j
  unfold bf pt pO
  have h0 : ct 0 = false := by decide
  rw [h0]
  split_ifs with h
  · simp
  · congr 1
    rw [← Complex.exp_pi_div_two_mul_I]; congr 1; push_cast; rw [Complex.exp_pi_div_two_mul_I]; ring

/-- from a map with the values `BaseVal` on `ℂ_→` to `𝓑_0`, by a quarter turn -/
theorem base_belt (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) {G : (B → ℂ) → FP cs} (hv : BaseVal χ P G) : BeltVal χ P 0 fun v => rot χ (Real.pi / 2) (G (-Complex.I • v)) := fun y x hx hy ς h1 h2 => by
  obtain ⟨⟨p, s, hp, hs, hPp⟩, -⟩ := hP
  have pi0 := Real.pi_pos
  rw [Int.cast_zero, zero_mul] at h1
  rw [Int.cast_zero, zero_add, one_mul] at h2
  have hL : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  set ε := (Real.pi - 2 * ς) / ((χ.order : ℝ) + 2) with hε
  have e1 : -(ε * ((χ.order : ℝ) + 2) / 2) = ς - Real.pi / 2 := by rw [hε, div_mul_cancel₀ _ hL.ne']; ring
  set e := tx χ (ς - Real.pi / 2) y with he
  have h3 : vc cs e.1 = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) • re2c x := by
    rw [he, vc_tx, hy]; congr 2
    have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (show χ.order + 2 ≠ 0 by omega)
    unfold REDUCE.lam; rw [hε]; push_cast; field_simp; ring
  have h4 := hv e x ε hx (div_pos (by linarith) hL) (div_lt_div_of_pos_right (by linarith) hL) h3
  have hsol : ∀ z ∈ OBEDGE.tube M, ∀ i, IsSol cs χ (fun z => bf χ P 0 z i) z := fun z hz i => by
    obtain ⟨e, he⟩ := regZ_ex (regZ_of (tube_reg cs hM χ hz))
    have := (bf_frame hM hω hp hs hPp 0 (y := e) (by rw [show vc cs e.1 = z from he]; exact hz)).1 i
    rwa [show vc cs e.1 = z from he] at this
  have h5 := cont_tube (f := bf χ P 0) hM hsol hx hy (r := ς - Real.pi / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h6 : -Complex.I • bv χ P 0 ς x = pO χ P (vc cs e.1) := by
    rw [← bf_zero, ← h5.self_of_nhds, cont_tx, ← bv_val 0 ς hy, cont_tx, smul_smul]; congr 1
    rw [show ((ς - Real.pi / 2 : ℝ) : ℂ) * Complex.I = (ς : ℂ) * Complex.I - (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]; ring
  dsimp only
  rw [h6, h4, rot_fp, he, ← tx_add, add_sub_cancel, ← bf_zero]
  refine fp_congr ?_
  have h7 := cont_congr (χ := χ) h5 (Real.pi / 2)
  rw [← tx_add, add_sub_cancel, ← cont_add, add_sub_cancel] at h7
  exact h7.symm

/-- the converse: `𝒢_O(w) = rot_(-π/2) 𝓑_0(i w)` has the values of the theorem on the first tube -/
theorem belt_base (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) {F : (B → ℂ) → FP cs} (hv : BeltVal χ P 0 F) : BaseVal χ P fun w => rot χ (-(Real.pi / 2)) (F (Complex.I • w)) := fun e x ε hx h1 h2 he => by
  obtain ⟨⟨p, s, hp, hs, hPp⟩, -⟩ := hP
  obtain ⟨y, hy⟩ := reg_at hM χ hx
  have pi0 := Real.pi_pos
  have hL : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  set r := -(ε * ((χ.order : ℝ) + 2) / 2) with hr
  have e1 : e = tx χ r y := eps_tx hy he
  have h3 : ε * ((χ.order : ℝ) + 2) < Real.pi := by rwa [lt_div_iff₀ hL] at h2
  have h3' : 0 < ε * ((χ.order : ℝ) + 2) := mul_pos h1 hL
  have h4 := hv y x hx hy (r + Real.pi / 2) (by rw [hr]; push_cast; linarith) (by rw [hr]; push_cast; linarith)
  have hsol : ∀ z ∈ OBEDGE.tube M, ∀ i, IsSol cs χ (fun z => bf χ P 0 z i) z := fun z hz i => by
    obtain ⟨e, he⟩ := regZ_ex (regZ_of (tube_reg cs hM χ hz))
    have := (bf_frame hM hω hp hs hPp 0 (y := e) (by rw [show vc cs e.1 = z from he]; exact hz)).1 i
    rwa [show vc cs e.1 = z from he] at this
  have h5 := cont_tube (f := bf χ P 0) hM hsol hx hy (r := r) (by rw [abs_lt]; constructor <;> linarith)
  have h6 : Complex.I • pO χ P (vc cs e.1) = bv χ P 0 (r + Real.pi / 2) x := by
    rw [e1, ← bf_zero, ← h5.self_of_nhds, cont_tx, ← bv_val 0 _ hy, cont_tx, smul_smul]; congr 1
    rw [show ((r + Real.pi / 2 : ℝ) : ℂ) * Complex.I = (r : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
  dsimp only
  rw [h6, h4, rot_fp, ← tx_add, ← cont_add, show -(Real.pi / 2) + (r + Real.pi / 2) = r by ring, e1, ← bf_zero]
  exact fp_congr h5

theorem HP_I (w : B → ℂ) : Complex.I • w ∈ HP B ↔ w ∈ RP B := forall_congr' fun j => by rw [Pi.smul_apply, smul_eq_mul, Complex.I_mul_im]

theorem HP_I' (v : B → ℂ) : -Complex.I • v ∈ RP B ↔ v ∈ HP B := forall_congr' fun j => by rw [Pi.smul_apply, smul_eq_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

theorem flat_quarter {F : (B → ℂ) → FP cs} {N : Set (B → ℂ)} (h : IsFlat cs χ F N) : IsFlat cs χ (fun v => rot χ (Real.pi / 2) (F (-Complex.I • v))) {v | -Complex.I • v ∈ N} := by
  have h1 := flat_rot (Real.pi / 2) h
  have h2 : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [h2] at h1; exact h1

theorem flat_quarter' {F : (B → ℂ) → FP cs} {N : Set (B → ℂ)} (h : IsFlat cs χ F N) : IsFlat cs χ (fun v => rot χ (-(Real.pi / 2)) (F (Complex.I • v))) {v | Complex.I • v ∈ N} := by
  have h1 := flat_rot (-(Real.pi / 2)) h
  have h2 : Complex.exp (-(((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) = Complex.I := by
    rw [show -(((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [h2] at h1; exact h1

/-- the values of the theorem on the first tube are in the first tube -/
theorem pO_RP (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) {e : Reg cs} {x : B → ℝ} {ε : ℝ} (hx : x ∈ oCh M) (h1 : 0 < ε) (h2 : ε < Real.pi / (χ.order + 2)) (he : vc cs e.1 = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) • re2c x) :
    pO χ P (vc cs e.1) ∈ RP B := by
  obtain ⟨⟨p, s, hp, hs, hPp⟩, -⟩ := hP
  obtain ⟨y, hy⟩ := reg_at hM χ hx
  have pi0 := Real.pi_pos
  have hL : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  set r := -(ε * ((χ.order : ℝ) + 2) / 2) with hr
  have e1 : e = tx χ r y := eps_tx hy he
  have h3 : ε * ((χ.order : ℝ) + 2) < Real.pi := by rwa [lt_div_iff₀ hL] at h2
  have h3' : 0 < ε * ((χ.order : ℝ) + 2) := mul_pos h1 hL
  have hsol : ∀ z ∈ OBEDGE.tube M, ∀ i, IsSol cs χ (fun z => bf χ P 0 z i) z := fun z hz i => by
    obtain ⟨e, he⟩ := regZ_ex (regZ_of (tube_reg cs hM χ hz))
    have := (bf_frame hM hω hp hs hPp 0 (y := e) (by rw [show vc cs e.1 = z from he]; exact hz)).1 i
    rwa [show vc cs e.1 = z from he] at this
  have h5 := cont_tube (f := bf χ P 0) hM hsol hx hy (r := r) (by rw [abs_lt]; constructor <;> linarith)
  have h6 : Complex.I • pO χ P (vc cs e.1) = bv χ P 0 (r + Real.pi / 2) x := by
    rw [e1, ← bf_zero, ← h5.self_of_nhds, cont_tx, ← bv_val 0 _ hy, cont_tx, smul_smul]; congr 1
    rw [show ((r + Real.pi / 2 : ℝ) : ℂ) * Complex.I = (r : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
  rw [← HP_I, h6]
  exact (bv_HP hM hω hp hs hPp 0 (by rw [hr]; push_cast; linarith) (by rw [hr]; push_cast; linarith) hx).2

end Maps
end FLISO2
end

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)
open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an)
open FANCHAR (Lists mem_ap)
/-! ## Part 4: the tubes of all clusters -/
section Tubes
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {P : B → (B → ℂ) → ℂ} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {s : B → ℝ} {C : B → B →₀ ℝ}

/-- the matrix `-(G^(C O_t))⁻¹` -/
noncomputable def LL {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : B → B →₀ ℝ) (t : ℤ) : Matrix B B ℝ := -(Gm cs χ C (OO χ t))⁻¹

theorem chg_flip {c : Bool} {a b : B → ℝ} (h : -a = chg χ c (-b)) : b = chg χ c a := by
  have h1 : ∀ l, χ.colour l = c → b l = -a l := fun l hl => by
    have := congrFun h l
    rw [chg_eq _ hl, Pi.neg_apply, Pi.neg_apply, neg_neg] at this; exact this.symm
  funext j
  by_cases hj : χ.colour j = c
  · rw [chg_eq _ hj, h1 j hj]
  · have h2 := congrFun h j
    rw [chg_ne _ hj, Pi.neg_apply, Pi.neg_apply] at h2
    rw [chg_ne _ hj]
    have h3 : ∑ l, (if χ.colour l = c then 2 * Real.cos (Real.pi / M j l) * min 0 ((-b) l) else 0) = ∑ l, if χ.colour l = c then 2 * Real.cos (Real.pi / M j l) * min 0 (a l) else 0 :=
      Finset.sum_congr rfl fun l _ => by
        by_cases hl : χ.colour l = c
        · rw [ite_eq_left hl, ite_eq_left hl, Pi.neg_apply, h1 l hl, neg_neg]
        · rw [ite_eq_right hl, ite_eq_right hl]
    rw [h3] at h2; linarith

theorem LL_l (hM : IsIrreducible M) (hC : Lists χ C) (t : ℤ) : LL χ C t * -Gm cs χ C (OO χ t) = 1 := by unfold LL; rw [neg_mul_neg]; exact Gm_l hM hC (OO_list hM t)
theorem LL_r (hM : IsIrreducible M) (hC : Lists χ C) (t : ℤ) : -Gm cs χ C (OO χ t) * LL χ C t = 1 := by unfold LL; rw [neg_mul_neg]; exact Gm_r hM hC (OO_list hM t)

theorem LL_hull (hM : IsIrreducible M) (hC : Lists χ C) (T : ℤ) {n : ℕ} (hn : χ.order ≤ n) : (0 : B → ℝ) ∈ convexHull ℝ (⋃ m ∈ Set.Iic n, {y | -y ∈ Pc (LL χ C (T - (m : ℕ)))}) := by
  by_contra h
  have hop : IsOpen (convexHull ℝ (⋃ m ∈ Set.Iic n, {y | -y ∈ Pc (LL χ C (T - (m : ℕ)))})) := (isOpen_biUnion fun m _ => (Pc_open _).preimage continuous_neg).convexHull
  obtain ⟨F, hF⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _) hop h
  have h1 : ∀ m : ℕ, m ≤ n → ∀ x : B → ℝ, (∀ i, 0 < x i) → F ((Gm cs χ C (OO χ (T - m))).mulVec x) < 0 := fun m hm x hx => by
    have := hF ((Gm cs χ C (OO χ (T - m))).mulVec x) (subset_convexHull ℝ _ (Set.mem_biUnion (Set.mem_Iic.2 hm) fun i => by
      unfold LL
      rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Gm_l hM hC (OO_list hM _), Matrix.one_mulVec]; exact hx i))
    rwa [map_zero] at this
  have h2 := form_zero hM hC (T - χ.order) (-(F : (B → ℝ) →ₗ[ℝ] ℝ)) fun t ht ht' y hy => by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ T - t by linarith)
    have h3 := h1 m (by omega) y hy
    rw [show T - (m : ℤ) = t by omega] at h3
    show 0 ≤ -F _
    linarith
  have h3 := h1 0 (Nat.zero_le _) (fun _ => 1) fun _ => one_pos
  have h4 := LinearMap.congr_fun h2 ((Gm cs χ C (OO χ (T - (0 : ℕ)))).mulVec fun _ => 1)
  have h5 : -F ((Gm cs χ C (OO χ (T - (0 : ℕ)))).mulVec fun _ => 1) = 0 := h4
  linarith

/-- the place of `𝒢_C` in the coordinate `i w`, as given by `𝓑_t` -/
noncomputable def FF {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Γ : Bool → (B → ℂ) → Orb cs) (C : B → B →₀ ℝ) (t : ℤ) : (B → ℂ) → Orb cs := Fm cs χ (Γ (ct t)) (t * (Real.pi / 2)) (LL χ C t)

theorem tube_pair (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) {d : B → B → ℝ} (hJ : Joint cs χ p d) (hN : ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j)
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) (hr : ∀ t : ℤ, FR cs χ R (fun v => tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v)) (HP B)) (hC : Lists χ C) (t₁ t₂ : ℤ) :
    ∃ Δ, FlatOn cs χ Δ (HP B) ∧ (∀ w ∈ HP B, rp w ∈ Pc (LL χ C t₁) → Δ w = FF χ Γ C t₁ w) ∧ ∀ w ∈ HP B, rp w ∈ Pc (LL χ C t₂) → Δ w = FF χ Γ C t₂ w := by
  have hFl : Flow1 cs χ := CLFLOW.flow1 cs χ hM h2
  have hR' : IsRealForm cs χ (iRf R) := iR_form hR
  have hreal : ∀ t, FR cs χ (iRf R) (FF χ Γ C t) {w | rp w ∈ Pc (LL χ C t)} := fun t => by
    have h3 := ((hr t).smulL (R' := iRf R) (ζ := -Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) fun e f hf => hf).mat hR' (K := -LL χ C t) (K' := Gm cs χ C (OO χ t)) (by have := LL_l hM hC t; rwa [mul_neg, ← neg_mul] at this) (by have := LL_r hM hC t; rwa [neg_mul, ← mul_neg] at this)
    have h4 : ∀ w : B → ℂ, -Complex.I • rm (-LL χ C t) w = Complex.I • rm (LL χ C t) w := fun w => by rw [rm_neg, smul_neg, neg_smul, neg_neg]
    have h5 : {w | rm (-LL χ C t) w ∈ {w : B → ℂ | -Complex.I • w ∈ HP B}} = {w | rp w ∈ Pc (LL χ C t)} := by
      ext w
      show -Complex.I • rm (-LL χ C t) w ∈ HP B ↔ _
      rw [h4]; exact forall_congr' fun i => by rw [Irm_im]
    rw [h5] at h3
    simp only [h4] at h3
    exact h3
  have step : ∀ t : ℤ, ∃ ϱ > 0, LinkP cs χ ϱ (LL χ C t) (LL χ C (t - 1)) (FF χ Γ C t) (FF χ Γ C (t - 1)) := fun t => by
    have hLL : ∀ v : B → ℝ, (∀ i, 0 ≤ v i) → -(LL χ C (t - 1)).mulVec v = chg χ (ct t) (-(LL χ C t).mulVec v) := fun v hv => by
      have h3 := OO_inv hM hC (t - 1) hv
      rw [sub_add_cancel] at h3
      unfold LL
      rw [Matrix.neg_mulVec, Matrix.neg_mulVec, neg_neg, neg_neg]
      exact chg_flip h3
    obtain ⟨ϱ, h3, h4, -⟩ := link_ex hM hω hp hs hB hJ hN hFl hR' (ct t) (LL_l hM hC t) (LL_r hM hC t) (LL_l hM hC (t - 1)) (LL_r hM hC (t - 1)) (fun k _ => by
      unfold LL
      refine (row_const hM hC (OO_list hM t) k).symm.imp (fun h v hv => ?_) fun h v hv => ?_
      · rw [Matrix.neg_mulVec, Pi.neg_apply]; linarith [h v hv]
      · rw [Matrix.neg_mulVec, Pi.neg_apply]; linarith [h v hv]) hLL (t * (Real.pi / 2)) (hreal t)
    refine ⟨ϱ, h3, ?_⟩
    have e1 : (!ct t) = ct (t - 1) := by have := ct_add_one (t - 1); rw [sub_add_cancel] at this; rw [this, Bool.not_not]
    have e2 : (t : ℝ) * (Real.pi / 2) - Real.pi / 2 = ((t - 1 : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; ring
    rw [e1, e2] at h4; exact h4
  choose ϱ b1 b2 using step
  let T := max t₁ t₂
  let n : ℕ := (T - t₁).toNat + (T - t₂).toNat + χ.order
  have m1 : ((T - t₁).toNat : ℤ) = T - t₁ := Int.toNat_of_nonneg (sub_nonneg.2 (le_max_left _ _))
  have m2 : ((T - t₂).toNat : ℤ) = T - t₂ := Int.toNat_of_nonneg (sub_nonneg.2 (le_max_right _ _))
  obtain ⟨r, hr0, hrm⟩ := min_bound (f := fun m : ℕ => ϱ (T - m)) (fun m => b1 _) n
  have chain := part_chain B W M cs hM χ (CLDISC.disc_all hM χ) n r (fun m : ℕ => LL χ C (T - m)) (fun m : ℕ => FF χ Γ C (T - m)) hr0 (fun m _ => (hreal _).1)
    (fun m hm => by
      have := (b2 (T - m)).mono (hrm m hm)
      rwa [show T - (m : ℤ) - 1 = T - ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this) (LL_hull hM hC T (by omega))
  have ne : ∀ t, (Pc (LL χ C t)).Nonempty := fun t => ⟨(-Gm cs χ C (OO χ t)).mulVec fun _ => 1, fun i => by rw [Matrix.mulVec_mulVec, LL_l hM hC, Matrix.one_mulVec]; exact one_pos⟩
  refine part_full B W M cs hM χ hFl _ hR' r (LL χ C t₁) (LL χ C t₂) (FF χ Γ C t₁) (FF χ Γ C t₂) hr0 (ne _) (ne _) (hreal _) (hreal _).1 fun r₀ hr₀ => ?_
  obtain ⟨N, Δ, h3, h4, h5, h6⟩ := chain r₀ hr₀
  have h7 := h6 (T - t₁).toNat (by omega)
  have h8 := h6 (T - t₂).toNat (by omega)
  rw [m1, sub_sub_cancel] at h7
  rw [m2, sub_sub_cancel] at h8
  exact ⟨N, Δ, h3, h4, h5, h7, h8⟩

/-- **the place of the map `𝒢_C`** on the tube, for all `t` at once -/
theorem tube_place (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) {d : B → B → ℝ} (hJ : Joint cs χ p d) (hN : ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j)
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) (hr : ∀ t : ℤ, FR cs χ R (fun v => tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v)) (HP B)) (hC : Lists χ C) :
    ∃ Δ, FlatOn cs χ Δ (HP B) ∧ ∀ t, ∀ w ∈ HP B, rp w ∈ Pc (LL χ C t) → Δ w = FF χ Γ C t w := by
  choose Δ h3 h4 h5 using tube_pair hM h2 hω hp hs hB hJ hN hR hr hC 0
  refine ⟨Δ 0, h3 0, fun t w hw hwt => ?_⟩
  rw [← h5 t w hw hwt]
  let w₀ : B → ℂ := cx ((-Gm cs χ C (OO χ 0)).mulVec fun _ => 1) fun _ => 1
  have a1 : w₀ ∈ HP B := fun i => by rw [cx_im]; exact one_pos
  have a2 : rp w₀ ∈ Pc (LL χ C 0) := fun i => by rw [cx_rp, Matrix.mulVec_mulVec, LL_l hM hC, Matrix.one_mulVec]; exact one_pos
  refine (h3 0).uniq hM HP_open HP_convex.isPreconnected (h3 t) a1 ?_ hw
  filter_upwards [HP_open.mem_nhds a1, (dom_open _).mem_nhds a2] with w h6 h7
  rw [h4 0 w h6 h7, h4 t w h6 h7]

/-- a real matrix with its inverse, as a linear bijection of `ℂ^B` -/
noncomputable def rE {L A : Matrix B B ℝ} (h1 : L * A = 1) (h2 : A * L = 1) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) where
  toFun := rm L
  invFun := rm A
  map_add' := fun v w => Matrix.mulVec_add _ _ _
  map_smul' := fun c v => Matrix.mulVec_smul _ _ _
  left_inv := fun v => by rw [← rm_mul, h2, rm_one]
  right_inv := fun v => by rw [← rm_mul, h1, rm_one]

theorem flat_mat {F : (B → ℂ) → FP cs} {N : Set (B → ℂ)} (h : IsFlat cs χ F N) {G A : Matrix B B ℝ} (h1 : G * A = 1) (h2 : A * G = 1) : IsFlat cs χ (fun w => act (rm G) (F (rm A w))) {w | rm A w ∈ N} := flat_act (rE h1 h2) h

/-- the law of the maps `𝒢_C`: `𝒢_C(w) = G^(C O_t) · 𝓑_t((G^(C O_t))⁻¹ w)` for each `t` and each `w` of the tube with `(G^(C O_t))⁻¹ w` in the domain of `𝓑_t` -/
def TubeLaw {cs : CoxeterSystem M W} (χ : Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FP cs) (C : B → B →₀ ℝ) (F : (B → ℂ) → FP cs) : Prop :=
  ∀ (t : ℤ), ∀ w ∈ RP B, rm (Gm cs χ C (OO χ t))⁻¹ w ∈ HP B → F w = act (rm (Gm cs χ C (OO χ t))) (𝓑 t (rm (Gm cs χ C (OO χ t))⁻¹ w))

theorem tube_pt (hM : IsIrreducible M) (hC : Lists χ C) (t : ℤ) : ∃ w ∈ RP B, rm (Gm cs χ C (OO χ t))⁻¹ w ∈ HP B := by
  refine ⟨cx (fun _ => 1) ((Gm cs χ C (OO χ t)).mulVec fun _ => 1), fun i => by rw [cx_re]; exact one_pos, fun i => ?_⟩
  rw [rm_im, show (fun j => (cx (fun _ => 1) ((Gm cs χ C (OO χ t)).mulVec fun _ => 1) j).im) = (Gm cs χ C (OO χ t)).mulVec fun _ => 1 from funext fun j => cx_im _ _ j, Matrix.mulVec_mulVec, Gm_l hM hC (OO_list hM t), Matrix.one_mulVec]
  exact one_pos

theorem tube_uniq (hM : IsIrreducible M) (hC : Lists χ C) {𝓑 : ℤ → (B → ℂ) → FP cs} {F F' : (B → ℂ) → FP cs} (h : IsFlat cs χ F (RP B)) (h' : IsFlat cs χ F' (RP B)) (hF : TubeLaw χ 𝓑 C F) (hF' : TubeLaw χ 𝓑 C F') : Set.EqOn F F' (RP B) := by
  obtain ⟨w, h1, h2⟩ := tube_pt hM hC 0
  exact flat_uniq hM RP_open RP_convex.isPreconnected h h' h1 ((hF 0 w h1 h2).trans (hF' 0 w h1 h2).symm)

theorem tube_real (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (hC : Lists χ C) {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B) ∧ BeltVal χ P t (𝓑 t))
    {F : (B → ℂ) → FP cs} (h : IsFlat cs χ F (RP B)) (hF : TubeLaw χ 𝓑 C F) : RealOn cs χ P F (RP B) := by
  obtain ⟨hR, -⟩ := RM_form hM h2 hω hP
  obtain ⟨w, h1, h3⟩ := tube_pt hM hC 0
  obtain ⟨x, f, hx⟩ := fp_surj (𝓑 0 (rm (Gm cs χ C (OO χ 0))⁻¹ w))
  have h4 := belt_real hM h2 hω hP 0 (hb 0).1 (hb 0).2 _ h3 x f hx
  have h5 := hF 0 w h1 h3
  rw [hx, act_fp] at h5
  exact real_of_one hM hR RP_open RP_convex.isPreconnected h h1 h5 fun i => CLMAXI.rf_comb hR h4 _ i

theorem belt_pl (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) (hPp : ∀ j z, P j z = s j * p j z) {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c))
    {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B) ∧ BeltVal χ P t (𝓑 t)) (t : ℤ) : ∀ v ∈ HP B, (𝓑 t v).place = tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v) := fun v hv => by
  obtain ⟨F, h3, h4, h5⟩ := belt_ex hM hω hp hs hPp hB t
  rw [belt_uniq hM hω hP t (hb t).1 h3 (hb t).2 h4 hv]
  exact (h5 v).resolve_right fun h => h hv

theorem belt_FR (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) (hPp : ∀ j z, P j z = s j * p j z) {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c))
    {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B) ∧ BeltVal χ P t (𝓑 t)) (t : ℤ) : FR cs χ (RM cs χ P) (fun v => tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v)) (HP B) := by
  obtain ⟨hR, -⟩ := RM_form hM h2 hω hP
  have hpl := belt_pl hM hω hP hp hs hPp hB hb
  have h3 := belt_real hM h2 hω hP t (hb t).1 (hb t).2
  obtain ⟨h4, h5⟩ := pl_flat hM HP_open (hb t).1
  have h6 : FR cs χ (RM cs χ P) (fun v => (𝓑 t v).place) (HP B) := by
    have hne : (HP B).Nonempty := ⟨fun _ => Complex.I, fun i => by simp⟩
    obtain ⟨v, hv⟩ := hne
    obtain ⟨x, f, h7⟩ := fp_surj (𝓑 t v)
    exact FR.of_one hR HP_open HP_convex.isPreconnected h5 ⟨v, hv, x, f, h4 v hv x f h7, h3 v hv x f h7⟩
  exact FR.local fun w hw => ⟨HP B, _, HP_open, hw, h6, fun v hv => (hpl t v hv).symm⟩

/-- existence of the maps `𝒢_C` -/
theorem tube_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (hC : Lists χ C) {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B) ∧ BeltVal χ P t (𝓑 t)) :
    ∃ F, IsFlat cs χ F (RP B) ∧ TubeLaw χ 𝓑 C F := by
  obtain ⟨hR, -⟩ := RM_form hM h2 hω hP
  obtain ⟨p, s, d, Γ, hp, hs, hPp, hB, hJ, hN⟩ := data hM h2 hω hP
  have hpl := belt_pl hM hω hP hp hs hPp hB hb
  have hr := belt_FR hM h2 hω hP hp hs hPp hB hb
  obtain ⟨Δ, h3, h4⟩ := tube_place hM h2 hω hp hs hB hJ hN hR hr hC
  have h5 : FlatOn cs χ (fun w => Δ (Complex.I • w)) (RP B) := by
    have h6 := lin_flat h3 (LinearEquiv.smulOfNeZero ℂ (B → ℂ) Complex.I Complex.I_ne_zero)
    refine h6.mono fun w hw => (HP_I w).2 hw
  obtain ⟨F, h6, h7⟩ := of_flat RP_open h5
  refine ⟨F, h6, fun t => ?_⟩
  have g1 := Gm_r hM hC (OO_list hM t)
  have g2 := Gm_l hM hC (OO_list hM t)
  have h8 := flat_mat (hb t).1 g1 g2
  have h9 : IsOpen {w : B → ℂ | rm (Gm cs χ C (OO χ t))⁻¹ w ∈ HP B} := HP_open.preimage (rm_cont _)
  have h10 := flat_ext hM (RP_open.inter h9) (flat_mono h6 Set.inter_subset_left) (flat_mono h8 Set.inter_subset_right) fun w hw => ?_
  · exact fun w h11 h12 => h10 ⟨h11, h12⟩
  · have e1 : Complex.I • rm (LL χ C t) (Complex.I • w) = rm (Gm cs χ C (OO χ t))⁻¹ w := by
      unfold LL
      rw [rm_neg, show rm (Gm cs χ C (OO χ t))⁻¹ (Complex.I • w) = Complex.I • rm (Gm cs χ C (OO χ t))⁻¹ w from Matrix.mulVec_smul _ _ _, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have e2 : (F w).place = Δ (Complex.I • w) := by
      obtain ⟨x, hx⟩ := oc_surj cs (Δ (Complex.I • w))
      obtain ⟨g, hg⟩ := h5.2 w hw.1 x hx.symm
      rw [h7 w hw.1 x g hg]; exact hx
    rw [e2, act_place, hpl t _ hw.2, h4 t _ ((HP_I w).2 hw.1) (fun i => by rw [← Irm_im, e1]; exact hw.2 i)]
    unfold FF Fm
    rw [e1]

/-- for `C = O` the map `𝒢_C` is the map of the theorem on the first tube -/
theorem tube_base (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B) ∧ BeltVal χ P t (𝓑 t))
    {F : (B → ℂ) → FP cs} (h : IsFlat cs χ F (RP B)) (hF : TubeLaw χ 𝓑 O F) : BaseVal χ P F ∧ ∀ w ∈ RP B, F w = rot χ (-(Real.pi / 2)) (𝓑 0 (Complex.I • w)) := by
  have h1 : IsFlat cs χ (fun w => rot χ (-(Real.pi / 2)) (𝓑 0 (Complex.I • w))) (RP B) := by
    have := flat_quarter' (hb 0).1
    exact flat_mono this fun w hw => (HP_I w).2 hw
  have hG : Gm cs χ O (OO χ 0) = 1 := by rw [OO_zero]; exact Gm_self cs χ hM (lists_O cs χ)
  have h2 : ∀ w ∈ RP B, w ∈ HP B → F w = 𝓑 0 w := fun w h3 h4 => by
    have h5 := hF 0 w h3 (by rw [hG, inv_one, rm_one]; exact h4)
    rw [hG, inv_one, rm_one] at h5
    rw [h5]
    obtain ⟨x, f, hx⟩ := fp_surj (𝓑 0 w)
    rw [hx, act_fp]; congr 1; funext z; exact rm_one _
  have h6 := pl_flat hM HP_open (hb 0).1
  have h7 : Set.EqOn (𝓑 0) (fun w => rot χ (-(Real.pi / 2)) (𝓑 0 (Complex.I • w))) (RP B ∩ HP B) := flat_ext hM (RP_open.inter HP_open) (flat_mono (hb 0).1 Set.inter_subset_right) (flat_mono h1 Set.inter_subset_left) fun w hw => by
    have pi0 := Real.pi_pos
    have h8 := h6.2.rot hM hw.2 (θ := Real.pi / 2) (by rw [abs_of_pos (by linarith)]; linarith) (by
      rw [show Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by push_cast; exact Complex.exp_pi_div_two_mul_I]; exact (HP_I w).2 hw.1)
    rw [show Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by push_cast; exact Complex.exp_pi_div_two_mul_I] at h8
    rw [rot_place, h8, ← rot_place, ← rot_place, ← rot_add, neg_add_cancel, rot_zero]
  let w₀ : B → ℂ := cx (fun _ => 1) fun _ => 1
  have a1 : w₀ ∈ RP B := fun i => by rw [cx_re]; exact one_pos
  have a2 : w₀ ∈ HP B := fun i => by rw [cx_im]; exact one_pos
  have h9 := flat_uniq hM RP_open RP_convex.isPreconnected h h1 a1 ((h2 _ a1 a2).trans (h7 ⟨a1, a2⟩))
  refine ⟨fun e x ε hx h3 h4 he => ?_, h9⟩
  have h10 := belt_base hM hω hP (hb 0).2 e x ε hx h3 h4 he
  rw [← h10]
  exact h9 (pO_RP hM hω hP hx h3 h4 he)
end Tubes
end FLISO2
end

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)
open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an)
open FANCHAR (Lists mem_ap)
/-! ## Part 5: the joint of two neighbours, at each point of the common face -/
section Region
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {c : Bool} {s a b v : B → ℝ} {m δ δ' : ℝ} {X : (B → ℂ) → Reg cs} {p : B → (B → ℂ) → ℂ} {d : B → B → ℝ} {U : B → ℂ}

omit [DecidableEq B] in
/-- one positive bound below finitely many positive numbers -/
theorem low_bound {f : B → ℝ} (h : ∀ j, 0 < f j) : ∃ μ > 0, ∀ j, μ ≤ f j := by
  rcases isEmpty_or_nonempty B with h0 | h0
  · exact ⟨1, one_pos, fun j => h0.elim j⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min f
    exact ⟨f j, h j, hj⟩

/-- the region near the face: `U_k` small at the colour `c`, `U_i / (i s_i)` near 1 at the other colour -/
def Rg' (χ : Bicolouring cs) (c : Bool) (s v : B → ℝ) (m δ : ℝ) : Set (B → ℂ) := {U | ∀ j, if χ.colour j = c then ‖U j‖ < s j * Real.exp m else ‖U j / (Complex.I * s j) - v j‖ < δ}

theorem Rg_open' : IsOpen (Rg' χ c s v m δ) := by
  have : Rg' χ c s v m δ = ⋂ j, {U | if χ.colour j = c then ‖U j‖ < s j * Real.exp m else ‖U j / (Complex.I * s j) - v j‖ < δ} := by ext U; simp [Rg']
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]; exact isOpen_lt (by fun_prop) continuous_const
  · simp only [hj, ite_false]; exact isOpen_lt (by fun_prop) continuous_const

theorem Rg_convex' : Convex ℝ (Rg' χ c s v m δ) := fun U hU V hV x y hx hy hxy j => by
  have h1 := hU j
  have h2 := hV j
  have key : ∀ {A C r : ℝ}, A < r → C < r → x * A + y * C < r := fun {A C r} h3 h4 => by
    rcases hx.eq_or_lt with rfl | hx
    · have : y = 1 := by linarith
      subst this; linarith
    · have h5 := mul_lt_mul_of_pos_left h3 hx
      have h6 := mul_le_mul_of_nonneg_left h4.le hy
      calc x * A + y * C < x * r + y * r := by linarith
        _ = r := by rw [← add_mul, hxy, one_mul]
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj] at h1 h2 ⊢
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    show ‖(x : ℝ) • U j‖ + ‖(y : ℝ) • V j‖ < _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hx, Real.norm_of_nonneg hy]
    exact key h1 h2
  · rw [ite_eq_right hj] at h1 h2 ⊢
    have h3 : (x • U + y • V) j / (Complex.I * s j) - v j = (x : ℂ) * (U j / (Complex.I * s j) - v j) + (y : ℂ) * (V j / (Complex.I * s j) - v j) := by
      have h4 : (x : ℂ) + y = 1 := by exact_mod_cast hxy
      show ((x : ℝ) • U j + (y : ℝ) • V j) / _ - v j = _
      rw [Complex.real_smul, Complex.real_smul]
      linear_combination (v j : ℂ) * h4
    rw [h3]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx, Real.norm_of_nonneg hy]
    exact key h1 h2

theorem tt_re' (hs : ∀ j, 0 < s j) {U : B → ℂ} (h : U ∈ Hf χ c s a) (hU : U ∈ Rg' χ c s v m δ) {j : B} (hj : χ.colour j = c) : (tt χ c s a U j).re < m := by
  have h1 := hU j
  rw [ite_eq_left hj] at h1
  have h0 := Hf_ne h j hj
  have e1 : ‖Complex.exp (-(a j : ℂ) * Complex.I)‖ = 1 := by rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖U j / s j * Complex.exp (-(a j : ℂ) * Complex.I)‖ = ‖U j‖ / s j := by
    rw [norm_mul, e1, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (hs j).le]
  unfold tt
  rw [ite_eq_left hj, Complex.add_re, Complex.log_re, h2]
  have h3 : ((a j : ℂ) * Complex.I).re = 0 := by simp
  rw [h3, add_zero, Real.log_lt_iff_lt_exp (div_pos (norm_pos_iff.2 h0) (hs j)), div_lt_iff₀ (hs j), mul_comm]
  exact h1

theorem tt_mem' (hs : ∀ j, 0 < s j) (ha : ∀ j, |a j| ≤ Real.pi) {U : B → ℂ} (h : U ∈ Hf χ c s a) (hU : U ∈ Rg' χ c s v m δ) : tt χ c s a U ∈ JDom χ c v m (2 * Real.pi) δ := fun j => by
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj]
    refine ⟨tt_re' hs h hU hj, ?_⟩
    have h1 := tt_arg h hj
    have h2 := ha j
    have := Real.pi_pos
    rw [abs_lt] at h1 ⊢; rw [abs_le] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := hU j
    rw [ite_eq_right hj] at h1 ⊢
    unfold tt
    rw [ite_eq_right hj]; exact h1

theorem flatX' (hM : IsIrreducible M) (hs : ∀ j, 0 < s j) (ha : ∀ j, |a j| ≤ Real.pi) (hX : ContinuousOn X (JDom χ c v m (2 * Real.pi) δ))
    (hg : ∀ t ∈ JDom χ c v m (2 * Real.pi) δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t') :
    FlatOn cs χ (fun U => oc cs (X (tt χ c s a U))) (Rg' χ c s v m δ ∩ Hf χ c s a) := by
  have hc : ∀ U ∈ Rg' χ c s v m δ ∩ Hf χ c s a, ContinuousAt (tt χ c s a) U := fun U hU => tt_contAt fun j hj => Or.inl (hU.2 j hj)
  refine flat_of_lift hM (Rg_open'.inter Hf_open) (fun U hU => ?_) fun U hU => ?_
  · exact (ContinuousAt.comp (g := X) (f := tt χ c s a) (hX.continuousAt ((JDom_open _ _).mem_nhds (tt_mem' hs ha hU.2 hU.1))) (hc U hU)).continuousWithinAt
  · obtain ⟨g, h1, h2⟩ := hg _ (tt_mem' hs ha hU.2 hU.1)
    refine ⟨fun z => dgE (ks χ c s) (ks_ne hs) (g z), ?_, ?_⟩
    · have := frame_scale (e := X (tt χ c s a U)) (e₁ := X (tt χ c s a U)) (s := 0) (by rw [Complex.exp_zero, one_smul]) h1 (dgE (ks χ c s) (ks_ne hs))
      simpa only [Complex.exp_zero, one_smul] using this
    · filter_upwards [(hc U hU).eventually h2, (Rg_open'.inter Hf_open).mem_nhds hU] with V h3 h4
      funext j
      rw [dgE_apply, h3]
      exact ks_tt hs (Hf_ne h4.2) j

/-- **the shift does not change the point of the orbit space** -/
theorem shift_eq' (hs : ∀ j, 0 < s j) {S : Finset B} (hS : ∀ k ∈ S, χ.colour k = c)
    (hX : ∀ t ∈ JDom χ c v m (2 * Real.pi) δ, ∀ k, χ.colour k = c →
      (fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) ∈ JDom χ c v m (2 * Real.pi) δ →
      oc cs (X fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) = oc cs (X t))
    {U : B → ℂ} (hU : U ∈ Rg' χ c s v m δ) (hH : U ∈ Hf χ c s fun j => if j ∈ S then Real.pi else 0)
    (hsm : ∀ j, χ.colour j ≠ c → ‖U j / (Complex.I * s j) - v j‖ + ∑ k ∈ S, |d k j| * (‖U k‖ / s k) < δ) :
    oc cs (X (tt χ c s (fun j => if j ∈ S then Real.pi else 0) U)) = oc cs (X (tt χ c s (fun j => if j ∈ S then -Real.pi else 0) (ES χ c s d S U))) := by
  have pi0 := Real.pi_pos
  set a₁ : B → ℝ := fun j => if j ∈ S then Real.pi else 0 with ha₁
  have ha : ∀ j, |a₁ j| ≤ Real.pi := fun j => by
    rw [ha₁]; dsimp only; split_ifs
    · rw [abs_of_pos pi0]
    · rw [abs_zero]; exact pi0.le
  set t := tt χ c s a₁ U with ht
  have h0 := tt_mem' hs ha hH hU
  have hex : ∀ k ∈ S, Complex.exp (t k) = U k / s k := fun k hk => exp_tt hs (hS k hk) (Hf_ne hH k (hS k hk))
  -- the intermediate points are in the domain
  have hmem : ∀ S' ⊆ S, CLBELT.sh χ c d S' t ∈ JDom χ c v m (2 * Real.pi) δ := fun S' hS' j => by
    unfold CLBELT.sh
    have h1 := h0 j
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj] at h1
      rw [ite_eq_left hj, ite_eq_left hj]
      by_cases hk : j ∈ S'
      · rw [ite_eq_left hk]
        have h2 := tt_arg hH hj
        have h3 : a₁ j = Real.pi := by rw [ha₁]; exact ite_eq_left (hS' hk)
        rw [h3, abs_lt] at h2
        have e1 : (t j - 2 * Real.pi * Complex.I).re = (t j).re := by simp
        have e2 : (t j - 2 * Real.pi * Complex.I).im = (t j).im - 2 * Real.pi := by simp
        rw [e1, e2]
        refine ⟨h1.1, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [h2.1, h2.2]
      · rw [ite_eq_right hk]; exact h1
    · rw [ite_eq_right hj, ite_eq_right hj]
      have h2 := hsm j hj
      have h3 : t j = U j / (Complex.I * s j) := by rw [ht]; unfold tt; rw [ite_eq_right hj]
      rw [h3, show U j / (Complex.I * s j) - Complex.I * ∑ k ∈ S', (d k j : ℂ) * Complex.exp (t k) - v j = (U j / (Complex.I * s j) - v j) - Complex.I * ∑ k ∈ S', (d k j : ℂ) * Complex.exp (t k) by ring]
      refine lt_of_le_of_lt (norm_sub_le _ _) (lt_of_le_of_lt (add_le_add_right ?_ _) h2)
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hS' fun k _ _ => mul_nonneg (abs_nonneg _) (div_nonneg (norm_nonneg _) (hs k).le)))
      rw [hex k (hS' hk), norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hs k).le, Real.norm_eq_abs]
  -- one node after the other
  have hind : ∀ S' ⊆ S, oc cs (X (CLBELT.sh χ c d S' t)) = oc cs (X t) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      intro _
      congr 2; funext j; unfold CLBELT.sh; simp
    | insert k S' hk ih =>
      intro hS'
      have hkS : k ∈ S := hS' (Finset.mem_insert_self _ _)
      have hsub : S' ⊆ S := fun x hx => hS' (Finset.mem_insert_of_mem hx)
      have h2 : (fun j => if j = k then CLBELT.sh χ c d (insert k S') t k + 2 * Real.pi * Complex.I else if χ.colour j = c then CLBELT.sh χ c d (insert k S') t j else CLBELT.sh χ c d (insert k S') t j + Complex.I * d k j * Complex.exp (CLBELT.sh χ c d (insert k S') t k)) = CLBELT.sh χ c d S' t := by
        funext j
        have h3 : CLBELT.sh χ c d (insert k S') t k = t k - 2 * Real.pi * Complex.I := by
          unfold CLBELT.sh; rw [ite_eq_left (hS k hkS), ite_eq_left (Finset.mem_insert_self _ _)]
        have h4 : Complex.exp (t k - 2 * Real.pi * Complex.I) = Complex.exp (t k) := by rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [h3, h4]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, sub_add_cancel]
          unfold CLBELT.sh; rw [ite_eq_left (hS j hkS), ite_eq_right hk]
        · rw [ite_eq_right hjk]
          unfold CLBELT.sh
          by_cases hj : χ.colour j = c
          · simp only [hj, ite_true, Finset.mem_insert, hjk, false_or]
          · simp only [hj, ite_false, Finset.sum_insert hk]; ring
      have h5 := hX _ (hmem _ hS') k (hS k hkS) (by rw [h2]; exact hmem _ hsub)
      rw [h2] at h5
      rw [← h5, ih hsub]
  rw [← hind S subset_rfl]
  congr 2
  funext j
  unfold CLBELT.sh
  by_cases hj : χ.colour j = c
  · rw [ite_eq_left hj, ht]; unfold tt
    rw [ite_eq_left hj, ite_eq_left hj, ES_eq _ hj]
    dsimp only
    by_cases hk : j ∈ S
    · have h3 : a₁ j = Real.pi := by rw [ha₁]; exact ite_eq_left hk
      rw [ite_eq_left hk, h3]
      simp only [hk, ite_true]
      have h4 : Complex.exp (-(Real.pi : ℂ) * Complex.I) = Complex.exp (-((-Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_neg, neg_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [h4]; push_cast; ring
    · have h3 : a₁ j = 0 := by rw [ha₁]; exact ite_eq_right hk
      rw [ite_eq_right hk, h3]
      simp only [hk, ite_false]
  · rw [ite_eq_right hj, ht]
    have h6 : ∑ k ∈ S, (d k j : ℂ) * Complex.exp (tt χ c s a₁ U k) = ∑ k ∈ S, (d k j : ℂ) * (U k / s k) := Finset.sum_congr rfl fun k hk => by rw [← hex k hk]
    rw [h6]; unfold tt
    rw [ite_eq_right hj, ite_eq_right hj, ES_ne _ hj]
    have hsj : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs j).ne'
    have hI := Complex.I_ne_zero
    rw [add_div, Finset.sum_div, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsk : (s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs k).ne'
    push_cast
    field_simp
    linear_combination (-(d k j : ℂ) * U k) * Complex.I_sq

/-- a number near `i r v` is in the upper half plane -/
theorem im_near' {z : ℂ} {r y : ℝ} (hr : 0 < r) (h : ‖z / (Complex.I * r) - y‖ < y) : 0 < z.im := by
  have h1 : z = Complex.I * r * (y + (z / (Complex.I * r) - y)) := by
    have := Complex.I_ne_zero
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    field_simp; ring
  have h2 := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) h)).1
  have h3 : z.im = r * (y + (z / (Complex.I * r) - y).re) := by
    conv_lhs => rw [h1]
    generalize z / (Complex.I * r) - y = e
    simp [Complex.mul_im, Complex.mul_re]
  rw [h3]; exact mul_pos hr (by linarith)

/-- **the two tube maps near the open face of the colour `c`**, for the full regions of the coordinates `U` -/
theorem full_loc' (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) (hv : ∀ j, 0 < v j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) (hδ : 0 < δ)
    (hX : ContinuousOn X (JDom χ c v m (2 * Real.pi) δ))
    (hg : ∀ t ∈ JDom χ c v m (2 * Real.pi) δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t')
    (hr : ∀ t ∈ JDom χ c v m (2 * Real.pi) δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ c t' j) :
    (∀ U ∈ HP B ∩ Rg' χ c s v m δ, Γ c U = oc cs (X (tt χ c s (fun _ => Real.pi / 2) U))) ∧
    ∀ U ∈ {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg' χ c s v m δ,
      tn cs χ (-(Real.pi / 2)) (Γ (!c) fun j => if χ.colour j = c then -U j else U j) = oc cs (X (tt χ c s (fun _ => -(Real.pi / 2)) U)) := by
  have pi0 := Real.pi_pos
  have hI := Complex.I_ne_zero
  have hsc : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  have hF : ∀ c', FlatOn cs χ (Γ c') (HP B) := fun c' => by have := (hB c').1; rwa [ch_flat] at this
  -- the start point
  let U₀ : B → ℂ := fun j => if χ.colour j = c then ((s j * Real.exp (m - 1) : ℝ) : ℂ) else Complex.I * s j * v j
  let t₀ : B → ℂ := fun j => if χ.colour j = c then ((m - 1 : ℝ) : ℂ) else v j
  have u1 : ∀ j, χ.colour j = c → U₀ j = ((s j * Real.exp (m - 1) : ℝ) : ℂ) := fun j hj => ite_eq_left hj
  have u2 : ∀ j, χ.colour j ≠ c → U₀ j = Complex.I * s j * v j := fun j hj => ite_eq_right hj
  have hU₀ : U₀ ∈ Rg' χ c s v m δ := fun j => by
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj, u1 j hj, Complex.norm_real, Real.norm_of_nonneg (mul_pos (hs j) (Real.exp_pos _)).le]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (hs j)
    · rw [ite_eq_right hj, u2 j hj, mul_div_cancel_left₀ _ (mul_ne_zero hI (hsc j)), sub_self, norm_zero]; exact hδ
  have ht₀ : t₀ ∈ JDom χ c v m (2 * Real.pi) δ := fun j => by
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj, show t₀ j = ((m - 1 : ℝ) : ℂ) from ite_eq_left hj, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hj, show t₀ j = v j from ite_eq_right hj, sub_self, norm_zero]; exact hδ
  have him : ∀ j, (t₀ j).im = 0 := fun j => by
    by_cases hj : χ.colour j = c
    · rw [show t₀ j = ((m - 1 : ℝ) : ℂ) from ite_eq_left hj, Complex.ofReal_im]
    · rw [show t₀ j = v j from ite_eq_right hj, Complex.ofReal_im]
  obtain ⟨⟨x, hx, hxv⟩, hpx⟩ := hr t₀ ht₀ him
  -- both branches at the start point
  have loc : ∀ r : ℝ, r = Real.pi / 2 ∨ r = -(Real.pi / 2) → ContinuousAt (fun U => X (tt χ c s (fun _ => r) U)) U₀ ∧ tt χ c s (fun _ => r) U₀ = t₀ ∧
      ∀ᶠ U in 𝓝 U₀, ∀ j, ks χ c s j * p j (vc cs (X (tt χ c s (fun _ => r) U)).1) = U j := fun r hr' => by
    have hsr : Real.sin r ≠ 0 := by rcases hr' with rfl | rfl <;> simp
    have hrpi : |r| ≤ Real.pi / 2 := by
      rcases hr' with rfl | rfl
      · rw [abs_of_pos (by linarith)]
      · rw [abs_neg, abs_of_pos (by linarith)]
    have e0 : ∀ j, χ.colour j = c → U₀ j / s j = ((Real.exp (m - 1) : ℝ) : ℂ) := fun j hj => by
      rw [u1 j hj]; push_cast; field_simp [hsc j]
    have h1 : ContinuousAt (tt χ c s fun _ => r) U₀ := tt_contAt fun j hj => by
      right
      rw [e0 j hj, Complex.im_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      exact mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.2 hsr)
    have h2 : tt χ c s (fun _ => r) U₀ = t₀ := funext fun j => by
      unfold tt
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, e0 j hj, show t₀ j = ((m - 1 : ℝ) : ℂ) from ite_eq_left hj]
        have e1 : ((Real.exp (m - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * Complex.I) = Complex.exp (((m - 1 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg]
        have e2 : (((m - 1 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I).im = -r := by simp
        rw [abs_le] at hrpi
        rw [e1, Complex.log_exp (by rw [e2]; linarith [hrpi.2]) (by rw [e2]; linarith [hrpi.1])]
        push_cast; ring
      · rw [ite_eq_right hj, u2 j hj, show t₀ j = v j from ite_eq_right hj, mul_div_cancel_left₀ _ (mul_ne_zero hI (hsc j))]
    have h3 : Tendsto (tt χ c s fun _ => r) (𝓝 U₀) (𝓝 t₀) := by have := h1.tendsto; rwa [h2] at this
    refine ⟨ContinuousAt.comp (g := X) (f := tt χ c s fun _ => r) (by rw [h2]; exact hX.continuousAt ((JDom_open _ _).mem_nhds ht₀)) h1, h2, ?_⟩
    have h4 : ∀ᶠ U in 𝓝 U₀, ∀ j, χ.colour j = c → U j ≠ 0 := eventually_all.2 fun j => by
      by_cases hj : χ.colour j = c
      · have := (continuous_apply j).tendsto U₀
        filter_upwards [this.eventually (isOpen_ne.mem_nhds (show U₀ j ≠ 0 by rw [u1 j hj]; exact Complex.ofReal_ne_zero.2 (mul_pos (hs j) (Real.exp_pos _)).ne'))] with U h _ using h
      · exact Eventually.of_forall fun U h => absurd h hj
    filter_upwards [h3.eventually hpx, h4] with U h5 h6 j
    rw [h5 j]; exact ks_tt hs h6 j
  have v1 : ∀ j, χ.colour j = c → (U₀ j).im = 0 ∧ 0 < (U₀ j).re := fun j hj => by
    rw [u1 j hj, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, mul_pos (hs j) (Real.exp_pos _)⟩
  have v2 : ∀ j, χ.colour j ≠ c → 0 < (U₀ j).im ∧ (U₀ j).re = 0 := fun j hj => by
    rw [u2 j hj]; simp [hs j, hv j]
  -- a point near the start point on each side
  have side : ∀ (σ : ℝ), σ ≠ 0 → ∀ P : (B → ℂ) → Prop, (∀ᶠ U in 𝓝 U₀, P U) → ∃ U₁ : B → ℂ, P U₁ ∧ U₁ ∈ Rg' χ c s v m δ ∧ ∃ ε > 0, ∀ j, (U₁ j).im = if χ.colour j = c then σ * ε else s j * v j := fun σ hσ P hP => by
    let L : ℝ → B → ℂ := fun ε j => U₀ j + if χ.colour j = c then ((σ * ε : ℝ) : ℂ) * Complex.I else 0
    have hL : Continuous L := continuous_pi fun j => by
      by_cases hj : χ.colour j = c
      · simp only [L, hj, ite_true]; fun_prop
      · simp only [L, hj, ite_false]; fun_prop
    have hL0 : L 0 = U₀ := funext fun j => by simp [L]
    have h1 : Tendsto L (𝓝[>] 0) (𝓝 U₀) := by have := hL.tendsto 0; rw [hL0] at this; exact this.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
    obtain ⟨ε, h3, h4, h5⟩ := ((h1.eventually hP).and ((h1.eventually (Rg_open'.mem_nhds hU₀)).and h2)).exists
    refine ⟨L ε, h3, h4, ε, h5, fun j => ?_⟩
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj]; simp [L, hj, (v1 j hj).1]
    · rw [ite_eq_right hj]; simp [L, hj, u2 j hj]
  constructor
  · obtain ⟨l1, l2, l3⟩ := loc _ (Or.inl rfl)
    have h1 := (start_loc hM hω hp hs hB c l1 hx (by rw [l2]; exact hxv) l3 v1 v2).1
    have hopen : IsOpen (HP B ∩ Rg' χ c s v m δ) := HP_open.inter Rg_open'
    have hsub : HP B ∩ Rg' χ c s v m δ ⊆ Rg' χ c s v m δ ∩ Hf χ c s fun _ => Real.pi / 2 := fun U hU => ⟨hU.2, Hf_iff.2 fun j _ => by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul]; exact div_pos (hU.1 j) (hs j)⟩
    obtain ⟨U₁, h2, h3, ε, h4, h5⟩ := side 1 one_ne_zero _ h1.eventually_nhds
    have h6 : U₁ ∈ HP B := fun j => by
      rw [h5 j]; split_ifs
      · rw [one_mul]; exact h4
      · exact mul_pos (hs j) (hv j)
    refine FlatOn.uniq hM hopen (HP_convex.inter Rg_convex').isPreconnected ((hF c).mono Set.inter_subset_left)
      ((flatX' hM hs (fun j => by rw [abs_of_pos (by linarith)]; linarith) hX hg).mono hsub) ⟨h6, h3⟩ ?_
    filter_upwards [h2, HP_open.mem_nhds h6] with U h7 h8 using h7 h8
  · obtain ⟨l1, l2, l3⟩ := loc _ (Or.inr rfl)
    have h1 := (start_loc hM hω hp hs hB c l1 hx (by rw [l2]; exact hxv) l3 v1 v2).2
    have hσ : ∀ j, (if χ.colour j = c then (-1 : ℂ) else 1) ≠ 0 := fun j => by split_ifs <;> simp
    let L := dgE (fun j => if χ.colour j = c then (-1 : ℂ) else 1) hσ
    have hL : ∀ U : B → ℂ, L U = fun j => if χ.colour j = c then -U j else U j := fun U => funext fun j => by
      show (if χ.colour j = c then (-1 : ℂ) else 1) * U j = _
      split_ifs <;> ring
    have hset : {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} = L ⁻¹' HP B := by
      ext U
      rw [Set.mem_preimage, hL]
      refine forall_congr' fun j => ?_
      dsimp only
      split_ifs
      · rw [Complex.neg_im, neg_pos]
      · exact Iff.rfl
    have hflat := (hF (!c)).lin (-(Real.pi / 2)) L
    rw [← hset] at hflat
    simp only [hL] at hflat
    have hopen : IsOpen ({U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg' χ c s v m δ) := by
      rw [hset]; exact (pre_open HP_open L).inter Rg_open'
    have hconv : Convex ℝ ({U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg' χ c s v m δ) := by
      rw [hset]; exact (pre_convex HP_convex L).inter Rg_convex'
    have hsub : {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} ∩ Rg' χ c s v m δ ⊆ Rg' χ c s v m δ ∩ Hf χ c s fun _ => -(Real.pi / 2) := fun U hU => ⟨hU.2, Hf_iff.2 fun j hj => by
      have h9 := hU.1 j
      rw [ite_eq_left hj] at h9
      rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, neg_one_mul]; exact div_pos (neg_pos.2 h9) (hs j)⟩
    obtain ⟨U₁, h2, h3, ε, h4, h5⟩ := side (-1) (by norm_num) _ h1.eventually_nhds
    have h6 : U₁ ∈ {U : B → ℂ | ∀ j, if χ.colour j = c then (U j).im < 0 else 0 < (U j).im} := fun j => by
      rw [h5 j]; split_ifs
      · linarith
      · exact mul_pos (hs j) (hv j)
    refine FlatOn.uniq hM hopen hconv.isPreconnected (hflat.mono Set.inter_subset_left)
      ((flatX' hM hs (fun j => by rw [abs_neg, abs_of_pos (by linarith)]; linarith) hX hg).mono hsub) ⟨h6, h3⟩ ?_
    filter_upwards [h2, hopen.mem_nhds ⟨h6, h3⟩] with U h7 h8
    exact h7 fun j hj => by have := h8.1 j; rwa [ite_eq_left hj] at this

theorem joint_U' (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) (hv : ∀ j, 0 < v j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) (hJ : Joint cs χ p d) (hN : ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j)
    (c : Bool) {S : Finset B} (hS : ∀ k ∈ S, χ.colour k = c) :
    ∃ η > 0, ∃ f : (B → ℂ) → Orb cs,
      FlatOn cs χ f (Metric.ball (fun j => if χ.colour j = c then 0 else Complex.I * s j * v j) η ∩ {U | ∀ j, χ.colour j = c → if j ∈ S then (U j).re < 0 else 0 < (U j).re}) ∧
      ∀ U ∈ Metric.ball (fun j => if χ.colour j = c then 0 else Complex.I * s j * v j) η ∩ {U : B → ℂ | ∀ j, χ.colour j = c → if j ∈ S then (U j).re < 0 else 0 < (U j).re},
        ((∀ j, χ.colour j = c → 0 < (U j).im) → f U = Γ c U) ∧ ((∀ j, χ.colour j = c → (U j).im < 0) → f U = tn cs χ (-(Real.pi / 2)) (Γ (!c) (nb χ c S U))) := by
  have pi0 := Real.pi_pos
  have hI := Complex.I_ne_zero
  have hsc : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  obtain ⟨m, δ₀, X, hδ₀, hX₀, hg₀, hr₀, hd₀⟩ := hJ c v hv (2 * Real.pi) (by positivity)
  obtain ⟨μ, hμ, hμv⟩ := low_bound hv
  set δ := min δ₀ μ with hδd
  have hδ : 0 < δ := lt_min hδ₀ hμ
  have hsub : JDom χ c v m (2 * Real.pi) δ ⊆ JDom χ c v m (2 * Real.pi) δ₀ := JDom_mono (min_le_left _ _)
  have hX := hX₀.mono hsub
  have hg := fun t ht => hg₀ t (hsub ht)
  obtain ⟨g1, g2⟩ := full_loc' hM hω hp hs hv hB hδ hX hg fun t ht => hr₀ t (hsub ht)
  -- the small ball
  set Us : B → ℂ := fun j => if χ.colour j = c then 0 else Complex.I * s j * v j with hUs
  let Q : Set (B → ℂ) := {U | ∀ j, χ.colour j ≠ c → ‖U j / (Complex.I * s j) - v j‖ + ∑ k ∈ S, |d k j| * (‖U k‖ / s k) < δ}
  have hQ : ∀ᶠ U in 𝓝 Us, U ∈ Rg' χ c s v m δ ∧ U ∈ Q := by
    have hUsR : Us ∈ Rg' χ c s v m δ := fun j => by
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, show Us j = 0 from ite_eq_left hj, norm_zero]; exact mul_pos (hs j) (Real.exp_pos _)
      · rw [ite_eq_right hj, show Us j = Complex.I * s j * v j from ite_eq_right hj, mul_div_cancel_left₀ _ (mul_ne_zero hI (hsc j)), sub_self, norm_zero]; exact hδ
    refine (show ∀ᶠ U in 𝓝 Us, U ∈ Rg' χ c s v m δ from Rg_open'.mem_nhds hUsR).and (eventually_all.2 fun j => ?_)
    · by_cases hj : χ.colour j = c
      · exact Eventually.of_forall fun U h => absurd hj h
      · have hc : Continuous fun U : B → ℂ => ‖U j / (Complex.I * s j) - v j‖ + ∑ k ∈ S, |d k j| * (‖U k‖ / s k) := by
          refine (((continuous_apply j).div_const _).sub continuous_const).norm.add (continuous_finsetSum _ fun k _ => ?_)
          exact continuous_const.mul ((continuous_apply k).norm.div_const _)
        have h0 : ‖Us j / (Complex.I * s j) - v j‖ + ∑ k ∈ S, |d k j| * (‖Us k‖ / s k) < δ := by
          rw [show Us j = Complex.I * s j * v j from ite_eq_right hj, mul_div_cancel_left₀ _ (mul_ne_zero hI (hsc j)), sub_self, norm_zero, zero_add, Finset.sum_eq_zero]
          · exact hδ
          · intro k hk; rw [show Us k = 0 from ite_eq_left (hS k hk), norm_zero, zero_div, mul_zero]
        filter_upwards [(hc.tendsto Us).eventually (gt_mem_nhds h0)] with U h _ using h
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  set a₁ : B → ℝ := fun j => if j ∈ S then Real.pi else 0 with ha₁
  have ha : ∀ j, |a₁ j| ≤ Real.pi := fun j => by
    rw [ha₁]; dsimp only; split_ifs
    · rw [abs_of_pos pi0]
    · rw [abs_zero]; exact pi0.le
  have hH : ∀ {U : B → ℂ}, (∀ j, χ.colour j = c → if j ∈ S then (U j).re < 0 else 0 < (U j).re) → U ∈ Hf χ c s a₁ := fun {U} hU => Hf_iff.2 fun j hj => by
    have h1 := hU j hj
    by_cases hk : j ∈ S
    · rw [ite_eq_left hk] at h1
      rw [show a₁ j = Real.pi from ite_eq_left hk, Real.cos_pi, Real.sin_pi, zero_mul, add_zero, neg_one_mul]; exact div_pos (neg_pos.2 h1) (hs j)
    · rw [ite_eq_right hk] at h1
      rw [show a₁ j = 0 from ite_eq_right hk, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul]; exact div_pos h1 (hs j)
  refine ⟨η, hη, fun U => oc cs (X (tt χ c s a₁ U)), (flatX' hM hs ha hX hg).mono fun U hU => ⟨(hball U hU.1).1, hH hU.2⟩, fun U hU => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hball U hU.1
    have h3 : U ∈ HP B := fun j => by
      by_cases hj : χ.colour j = c
      · exact h j hj
      · have h4 := h1 j
        rw [ite_eq_right hj] at h4
        exact im_near' (y := v j) (hs j) (h4.trans_le ((min_le_right _ _).trans (hμv j)))
    rw [g1 U ⟨h3, h1⟩]
    refine congrArg (fun t => oc cs (X t)) (tt_congr (hH hU.2) (Hf_iff.2 fun j hj => ?_) fun j => ?_)
    · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul]; exact div_pos (h3 j) (hs j)
    · rw [ha₁]; dsimp only; split_ifs
      · rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, abs_of_pos (by linarith)]; linarith
      · rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
  · obtain ⟨h1, h2⟩ := hball U hU.1
    have h3 := shift_eq' (X := X) (d := d) hs hS (fun t ht k hk h' => hd₀ t (hsub ht) k hk (hsub h')) h1 (hH hU.2) h2
    have h4 : ES χ c s d S U ∈ Rg' χ c s v m δ := fun j => by
      by_cases hj : χ.colour j = c
      · have := h1 j; rw [ite_eq_left hj] at this ⊢; rwa [ES_eq _ hj]
      · rw [ite_eq_right hj, ES_ne _ hj, add_div, add_sub_right_comm]
        refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt (add_le_add_right ?_ _) (h2 j hj))
        rw [Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => le_of_eq ?_)
        rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hs j).le, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hs j), abs_of_pos (hs k)]
        have := (hs j).ne'; have := (hs k).ne'
        field_simp
    have h5 : ∀ j, if χ.colour j = c then (ES χ c s d S U j).im < 0 else 0 < (ES χ c s d S U j).im := fun j => by
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, ES_eq _ hj]; exact h j hj
      · rw [ite_eq_right hj]
        have h6 := h4 j
        rw [ite_eq_right hj] at h6
        exact im_near' (y := v j) (hs j) (h6.trans_le ((min_le_right _ _).trans (hμv j)))
    show oc cs (X (tt χ c s a₁ U)) = _
    rw [h3]
    have h7 : (fun j => if χ.colour j = c then -ES χ c s d S U j else ES χ c s d S U j) = nb χ c S U := funext fun j => by
      unfold nb
      by_cases hj : χ.colour j = c
      · rw [ite_eq_left hj, ite_eq_left hj, ES_eq _ hj]
      · rw [ite_eq_right hj, ite_eq_right hj, ES_ne _ hj]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := fun e => hj (e ▸ hS k hk)
        rw [hN k j hkj, mul_div_assoc, div_self (hs k).ne', mul_one]
    rw [← h7, g2 _ ⟨h5, h4⟩]
    refine congrArg (fun t => oc cs (X t)) (tt_congr (Hf_iff.2 fun j hj => ?_) (Hf_iff.2 fun j hj => ?_) fun j => ?_)
    · rw [ES_eq _ hj]
      have h8 := hU.2 j hj
      by_cases hk : j ∈ S
      · rw [ite_eq_left hk] at h8
        rw [ite_eq_left hk, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi, neg_zero, zero_mul, add_zero, neg_one_mul]; exact div_pos (neg_pos.2 h8) (hs j)
      · rw [ite_eq_right hk] at h8
        rw [ite_eq_right hk, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul]; exact div_pos h8 (hs j)
    · rw [ES_eq _ hj, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, neg_one_mul]; exact div_pos (neg_pos.2 (h j hj)) (hs j)
    · split_ifs
      · rw [show -Real.pi - -(Real.pi / 2) = -(Real.pi / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
      · rw [zero_sub, neg_neg, abs_of_pos (by linarith)]; linarith
end Region
end FLISO2
end

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)
open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an)
open FANCHAR (Lists mem_ap)
/-! ## Part 6: the map between two neighbours of the belt -/
section Neighbours
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {P : B → (B → ℂ) → ℂ} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {s : B → ℝ} {C : B → B →₀ ℝ}

/-- the points with the real part in `C` and the imaginary part in `D` -/
def Tp (C D : Set (B → ℝ)) : Set (B → ℂ) := {v | (fun i => (v i).re) ∈ C ∧ (fun i => (v i).im) ∈ D}

omit [Fintype B] [DecidableEq B] in
theorem Tp_open {C D : Set (B → ℝ)} (hC : IsOpen C) (hD : IsOpen D) : IsOpen (Tp C D) :=
  (hC.preimage (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i))).inter (hD.preimage (continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i)))

omit [Fintype B] [DecidableEq B] in
theorem Tp_convex {C D : Set (B → ℝ)} (hC : Convex ℝ C) (hD : Convex ℝ D) : Convex ℝ (Tp C D) := fun v hv w hw a b ha hb hab => by
  refine ⟨?_, ?_⟩
  · have := hC hv.1 hw.1 ha hb hab
    refine (congrArg (· ∈ C) (funext fun i => ?_)).mp this
    simp
  · have := hD hv.2 hw.2 ha hb hab
    refine (congrArg (· ∈ D) (funext fun i => ?_)).mp this
    simp

omit [Fintype B] [DecidableEq B] in
theorem exp_conn {C : Set (B → ℝ)} (hC : Convex ℝ C) (x : B → ℝ) : IsPreconnected {t : ℝ | (fun i => Real.exp (-t) * x i) ∈ C} := by
  have h2 : Convex ℝ ((fun a : ℝ => a • x) ⁻¹' C) := hC.linear_preimage (LinearMap.toSpanSingleton ℝ (B → ℝ) x)
  exact (h2.ordConnected.preimage_anti fun a b hab => Real.exp_le_exp.2 (neg_le_neg hab)).isPreconnected

theorem Tp_Srl {C D : Set (B → ℝ)} (hC : Convex ℝ C) (w : B → ℂ) : IsPreconnected {t : ℝ | Srl t w ∈ Tp C D} := by
  have h1 : ∀ t, Srl t w ∈ Tp C D ↔ (fun i => Real.exp (-t) * (w i).re) ∈ C ∧ (fun i => (w i).im) ∈ D := fun t => by
    unfold Tp; simp only [Set.mem_setOf_eq, Srl_re, Srl_im]
  simp only [h1]
  by_cases h : (fun i => (w i).im) ∈ D
  · simp only [h, and_true]; exact exp_conn hC _
  · simp only [h, and_false, Set.setOf_false]; exact isPreconnected_empty

theorem Tp_Sc {C D : Set (B → ℝ)} (hD : Convex ℝ D) (w : B → ℂ) : IsPreconnected {t : ℝ | Sc t w ∈ Tp C D} := by
  have h1 : ∀ t, Sc t w ∈ Tp C D ↔ (fun i => (w i).re) ∈ C ∧ (fun i => Real.exp (-t) * (w i).im) ∈ D := fun t => by
    unfold Tp; simp only [Set.mem_setOf_eq, Sc_re, Sc_im]
  simp only [h1]
  by_cases h : (fun i => (w i).re) ∈ C
  · simp only [h, true_and]; exact exp_conn hD _
  · simp only [h, false_and, Set.setOf_false]; exact isPreconnected_empty

theorem Mt_c (t : ℤ) (K : Finset B) (v : B → ℂ) (i : B) : rm (Mt χ t K) v i = if χ.colour i = ct (t + 1) then -v i else v i + ∑ l ∈ K, (gam M i l : ℂ) * v l := by
  apply Complex.ext
  · rw [rm_re, Mt_mul]; split_ifs
    · rfl
    · rw [Complex.add_re, Complex.re_sum]; congr 1; exact Finset.sum_congr rfl fun l _ => by rw [Complex.re_ofReal_mul]
  · rw [rm_im, Mt_mul]; split_ifs
    · rfl
    · rw [Complex.add_im, Complex.im_sum]; congr 1; exact Finset.sum_congr rfl fun l _ => by rw [Complex.im_ofReal_mul]

theorem Mt_sq (t : ℤ) {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) : Mt χ t K * Mt χ t K = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => funext fun i => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Mt_mul]
  split_ifs with h
  · rw [Mt_mul, ite_eq_left h, neg_neg]
  · rw [Mt_mul, ite_eq_right h, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro l hl
    rw [Mt_mul, ite_eq_left (hK l hl)]; ring

theorem nb_Mt (t : ℤ) {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) (v : B → ℂ) : nb χ (ct (t + 1)) K (rm (Mt χ t K) v) = v := funext fun j => by
  unfold nb
  split_ifs with h
  · rw [Mt_c, ite_eq_left h, neg_neg]
  · rw [Mt_c, ite_eq_right h, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro l hl
    rw [Mt_c, ite_eq_left (hK l hl), M.symmetric l j]; unfold gam; ring

/-- the box of the imaginary parts near `(0, c_j)`: the size is `ε` -/
def Bx {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) (ce : B → ℝ) (σ ε : ℝ) : Set (B → ℝ) := {y | ∀ i, |y i - σ * (if χ.colour i = ct (t + 1) then 0 else ce i)| < σ * ε}

/-- the signs of the real parts at the nodes of `I_(t+1)` -/
def Sg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) (K : Finset B) : Set (B → ℝ) := {x | ∀ l, χ.colour l = ct (t + 1) → if l ∈ K then 0 < x l else x l < 0}

/-- the cone `P_t` -/
def Cone {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) (ce : B → ℝ) (ε : ℝ) : Set (B → ℝ) :=
  {y | ∃ σ : ℝ, 0 < σ ∧ (∀ l, χ.colour l = ct (t + 1) → |y l| < σ * ε) ∧ ∀ j, χ.colour j = ct t → |y j - σ * ce j| < σ * ε}

/-- the set `N` -/
def NN {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) (K : Finset B) (ce : B → ℝ) (ε : ℝ) : Set (B → ℂ) :=
  {v | (fun i => (v i).im) ∈ Cone χ t ce ε ∧ (∀ l ∈ K, 0 < (v l).re) ∧ ∀ l, χ.colour l = ct (t + 1) → l ∉ K → (v l).re < 0}

theorem Cone_iff {t : ℤ} {ce : B → ℝ} {ε : ℝ} {y : B → ℝ} : y ∈ Cone χ t ce ε ↔ ∃ σ : ℝ, 0 < σ ∧ y ∈ Bx χ t ce σ ε := by
  refine exists_congr fun σ => and_congr Iff.rfl ⟨fun h i => ?_, fun h => ⟨fun l hl => ?_, fun j hj => ?_⟩⟩
  · by_cases hi : χ.colour i = ct (t + 1)
    · rw [ite_eq_left hi, mul_zero, sub_zero]; exact h.1 i hi
    · rw [ite_eq_right hi]; exact h.2 i (by by_contra h'; exact hi (ct_ne.1 h'))
  · have := h l; rwa [ite_eq_left hl, mul_zero, sub_zero] at this
  · have := h j; rwa [ite_eq_right (by rw [hj, ct_add_one]; cases ct t <;> simp)] at this

theorem Cone_open {t : ℤ} {ce : B → ℝ} {ε : ℝ} : IsOpen (Cone χ t ce ε) := by
  have h1 : Cone χ t ce ε = ⋃ σ ∈ Set.Ioi (0 : ℝ), Bx χ t ce σ ε := by ext y; rw [Cone_iff]; simp
  rw [h1]
  refine isOpen_biUnion fun σ _ => ?_
  have h2 : Bx χ t ce σ ε = ⋂ i, {y | |y i - σ * (if χ.colour i = ct (t + 1) then 0 else ce i)| < σ * ε} := by ext y; simp [Bx]
  rw [h2]
  exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem Bx_comb {t : ℤ} {ce : B → ℝ} {ε σ σ' a b : ℝ} {y y' : B → ℝ} (hy : y ∈ Bx χ t ce σ ε) (hy' : y' ∈ Bx χ t ce σ' ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a • y + b • y' ∈ Bx χ t ce (a * σ + b * σ') ε := fun i => by
  have h1 := hy i
  have h2 := hy' i
  set r := (if χ.colour i = ct (t + 1) then 0 else ce i)
  rw [abs_lt] at h1 h2 ⊢
  show -((a * σ + b * σ') * ε) < a * y i + b * y' i - _ ∧ a * y i + b * y' i - _ < _
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this; constructor <;> linarith [h2.1, h2.2]
  · have k1 := mul_lt_mul_of_pos_left h1.1 ha
    have k2 := mul_lt_mul_of_pos_left h1.2 ha
    have k3 := mul_le_mul_of_nonneg_left h2.1.le hb
    have k4 := mul_le_mul_of_nonneg_left h2.2.le hb
    constructor <;> nlinarith

theorem Cone_convex {t : ℤ} {ce : B → ℝ} {ε : ℝ} : Convex ℝ (Cone χ t ce ε) := fun y hy y' hy' a b ha hb hab => by
  obtain ⟨σ, h1, h2⟩ := Cone_iff.1 hy
  obtain ⟨σ', h3, h4⟩ := Cone_iff.1 hy'
  refine Cone_iff.2 ⟨a * σ + b * σ', ?_, Bx_comb h2 h4 ha hb hab⟩
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h3.le)

theorem Bx_convex {t : ℤ} {ce : B → ℝ} {ε : ℝ} : Convex ℝ (Bx χ t ce 1 ε) := fun y hy y' hy' a b ha hb hab => by
  have := Bx_comb hy hy' ha hb hab
  rwa [mul_one, mul_one, hab] at this

theorem Bx_open {t : ℤ} {ce : B → ℝ} {σ ε : ℝ} : IsOpen (Bx χ t ce σ ε) := by
  have h2 : Bx χ t ce σ ε = ⋂ i, {y | |y i - σ * (if χ.colour i = ct (t + 1) then 0 else ce i)| < σ * ε} := by ext y; simp [Bx]
  rw [h2]
  exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

theorem Sg_open {t : ℤ} {K : Finset B} : IsOpen (Sg χ t K) := by
  have h2 : Sg χ t K = ⋂ l, {x | χ.colour l = ct (t + 1) → if l ∈ K then 0 < x l else x l < 0} := by ext y; simp [Sg]
  rw [h2]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : χ.colour i = ct (t + 1)
  · by_cases hk : i ∈ K
    · simp only [h, hk, forall_true_left, ite_true]; exact isOpen_lt continuous_const (continuous_apply i)
    · simp only [h, hk, forall_true_left, ite_false]; exact isOpen_lt (continuous_apply i) continuous_const
  · simp only [h, false_imp_iff, Set.setOf_true]; exact isOpen_univ

theorem Sg_convex {t : ℤ} {K : Finset B} : Convex ℝ (Sg χ t K) := fun x hx y hy a b ha hb hab l hl => by
  have h1 := hx l hl
  have h2 := hy l hl
  show if l ∈ K then 0 < a * x l + b * y l else a * x l + b * y l < 0
  by_cases hk : l ∈ K
  · rw [ite_eq_left hk] at h1 h2 ⊢
    have := convex_Ioi (0 : ℝ) h1 h2 ha hb hab; simpa using this
  · rw [ite_eq_right hk] at h1 h2 ⊢
    have := convex_Iio (0 : ℝ) h1 h2 ha hb hab; simpa using this

theorem NN_eq {t : ℤ} {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) (ce : B → ℝ) (ε : ℝ) : NN χ t K ce ε = Tp (Sg χ t K) (Cone χ t ce ε) := by
  ext v
  refine ⟨fun h => ⟨fun l hl => ?_, h.1⟩, fun h => ⟨h.2, fun l hl => ?_, fun l hl hk => ?_⟩⟩
  · by_cases hk : l ∈ K
    · rw [ite_eq_left hk]; exact h.2.1 l hk
    · rw [ite_eq_right hk]; exact h.2.2 l hl hk
  · have := h.1 l (hK l hl); rwa [ite_eq_left hl] at this
  · have := h.1 l hl; rwa [ite_eq_right hk] at this

theorem NN_open {t : ℤ} {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) (ce : B → ℝ) (ε : ℝ) : IsOpen (NN χ t K ce ε) := by rw [NN_eq hK]; exact Tp_open Sg_open Cone_open
theorem NN_convex {t : ℤ} {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) (ce : B → ℝ) (ε : ℝ) : Convex ℝ (NN χ t K ce ε) := by rw [NN_eq hK]; exact Tp_convex Sg_convex Cone_convex

/-- the half spaces `Im v_l > 0` and `Im v_l < 0`, `l ∈ I_(t+1)` -/
def Hs {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) (τ : ℝ) : Set (B → ℂ) := {v | ∀ l, χ.colour l = ct (t + 1) → 0 < τ * (v l).im}

theorem Hs_open {t : ℤ} {τ : ℝ} : IsOpen (Hs χ t τ) := by
  have h2 : Hs χ t τ = ⋂ l, {v | χ.colour l = ct (t + 1) → 0 < τ * (v l).im} := by ext y; simp [Hs]
  rw [h2]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : χ.colour i = ct (t + 1)
  · simp only [h, forall_true_left]; exact isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.comp (continuous_apply i)))
  · simp only [h, false_imp_iff, Set.setOf_true]; exact isOpen_univ

theorem Hs_convex {t : ℤ} {τ : ℝ} : Convex ℝ (Hs χ t τ) := fun x hx y hy a b ha hb hab l hl => by
  have := convex_Ioi (0 : ℝ) (hx l hl) (hy l hl) ha hb hab
  have h3 : ((a • x + b • y) l).im = a * (x l).im + b * (y l).im := by simp
  rw [h3]
  have h4 : 0 < a * (τ * (x l).im) + b * (τ * (y l).im) := this
  linarith

/-- if `ε` is small, then the point is in the domain of `𝓑_t` or `𝓑_(t+1)` -/
theorem small {t : ℤ} {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) {ce : B → ℝ} (hc : ∀ j, χ.colour j = ct t → 0 < ce j) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ v ∈ NN χ t K ce ε,
    (v ∈ Hs χ t 1 → v ∈ HP B) ∧ (v ∈ Hs χ t (-1) → rm (Mt χ t K) v ∈ HP B) := by
  obtain ⟨μ, hμ, hμc⟩ := low_bound (f := fun j => if χ.colour j = ct t then ce j else 1) fun j => by split_ifs with h; exacts [hc j h, one_pos]
  set κ : ℝ := 1 + ∑ i, ∑ l ∈ K, |gam M i l| with hκ
  have hS : ∀ i, 0 ≤ ∑ l ∈ K, |gam M i l| := fun i => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hκi : ∀ i, 1 + ∑ l ∈ K, |gam M i l| ≤ κ := fun i => by
    have := Finset.single_le_sum (f := fun i => ∑ l ∈ K, |gam M i l|) (fun i _ => hS i) (Finset.mem_univ i)
    rw [hκ]; linarith
  have hκ0 : 0 < κ := by rw [hκ]; exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hS i)
  refine ⟨μ / κ, div_pos hμ hκ0, fun ε h0 h1 v hv => ?_⟩
  rw [lt_div_iff₀ hκ0] at h1
  obtain ⟨⟨σ, h2, h3, h4⟩, -⟩ := hv
  dsimp only at h3 h4
  have h5 : ∀ j, χ.colour j = ct t → σ * ε * (1 + ∑ l ∈ K, |gam M j l|) < σ * ce j := fun j hj => by
    have h6 := hμc j
    rw [ite_eq_left hj] at h6
    rw [mul_assoc]
    refine mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left (hκi j) h0.le).trans_lt (h1.trans_le h6)) h2
  have hne : ∀ j, χ.colour j ≠ ct (t + 1) → χ.colour j = ct t := fun j hj => by by_contra h'; exact hj (ct_ne.1 h')
  have hσ : 0 < σ * ε := mul_pos h2 h0
  refine ⟨fun h j => ?_, fun h j => ?_⟩
  · by_cases hj : χ.colour j = ct (t + 1)
    · have := h j hj; linarith
    · have h6 := h5 j (hne j hj)
      have h7 := (abs_lt.1 (h4 j (hne j hj))).1
      have h8 := mul_nonneg hσ.le (hS j)
      nlinarith
  · rw [rm_im, Mt_mul]
    by_cases hj : χ.colour j = ct (t + 1)
    · rw [ite_eq_left hj]; have := h j hj; linarith
    · rw [ite_eq_right hj]
      have h6 := h5 j (hne j hj)
      have h7 := (abs_lt.1 (h4 j (hne j hj))).1
      have h8 : |∑ l ∈ K, gam M j l * (v l).im| ≤ σ * ε * ∑ l ∈ K, |gam M j l| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h3 l (hK l hl)).le (abs_nonneg _)
      have h9 := (abs_le.1 h8).1
      nlinarith

/-- **the place of the map `𝓑_(t,K')`** for each positive centre -/
theorem joint_place (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j)
    {Γ : Bool → (B → ℂ) → Orb cs} (hB : ∀ c, Base cs (ch χ c) p s (Γ c)) {d : B → B → ℝ} (hJ : Joint cs χ p d) (hN : ∀ j k, j ≠ k → s k * d j k = 2 * Real.cos (Real.pi / M j k) * s j)
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealForm cs χ R) (t : ℤ) (hr : FR cs χ R (fun v => tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v)) (HP B))
    {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) {ce : B → ℝ} (hc : ∀ j, χ.colour j = ct t → 0 < ce j) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → (∀ v ∈ NN χ t K ce ε, (v ∈ Hs χ t 1 → v ∈ HP B) ∧ (v ∈ Hs χ t (-1) → rm (Mt χ t K) v ∈ HP B)) ∧
      ∃ G, FlatOn cs χ G (NN χ t K ce ε) ∧ (∀ v ∈ NN χ t K ce ε, v ∈ Hs χ t 1 → G v = tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v)) ∧
        ∀ v ∈ NN χ t K ce ε, v ∈ Hs χ t (-1) → G v = tn cs χ ((t + 1 : ℤ) * (Real.pi / 2)) (Γ (ct (t + 1)) (rm (Mt χ t K) v)) := by
  have hFl : Flow1 cs χ := CLFLOW.flow1 cs χ hM h2
  have hΓ : ∀ c', FlatOn cs χ (Γ c') (HP B) := fun c' => by have := (hB c').1; rwa [ch_flat] at this
  have hsc : ∀ j, (s j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hs j).ne'
  obtain ⟨ε₁, hε₁, hsmall⟩ := small hK hc
  -- the joint at the centre
  let vv : B → ℝ := fun j => if χ.colour j = ct (t + 1) then 1 else ce j / s j
  have hne : ∀ j, χ.colour j ≠ ct (t + 1) → χ.colour j = ct t := fun j hj => by by_contra h'; exact hj (ct_ne.1 h')
  have hvv : ∀ j, 0 < vv j := fun j => by
    show 0 < if χ.colour j = ct (t + 1) then 1 else ce j / s j
    split_ifs with h
    · exact one_pos
    · exact div_pos (hc j (hne j h)) (hs j)
  obtain ⟨η, hη, f, k1, k2⟩ := joint_U' hM hω hp hs hvv hB hJ hN (ct (t + 1)) hK
  let Z : B → ℂ := fun j => if χ.colour j = ct (t + 1) then 0 else Complex.I * ce j
  have hZ : (fun j => if χ.colour j = ct (t + 1) then 0 else Complex.I * s j * vv j) = Z := funext fun j => by
    show (if χ.colour j = ct (t + 1) then 0 else Complex.I * s j * vv j) = if χ.colour j = ct (t + 1) then 0 else Complex.I * ce j
    split_ifs with h
    · rfl
    · rw [show vv j = ce j / s j from ite_eq_right h]; push_cast; have := hsc j; field_simp
  rw [hZ] at k1 k2
  have hMZ : rm (Mt χ t K) Z = Z := funext fun j => by
    rw [Mt_c]
    split_ifs with h
    · rw [show Z j = 0 from ite_eq_left h, neg_zero]
    · rw [Finset.sum_eq_zero, add_zero]
      intro l hl; rw [show Z l = 0 from ite_eq_left (hK l hl), mul_zero]
  have hcont := (rm_cont (Mt χ t K)).tendsto Z
  rw [hMZ] at hcont
  obtain ⟨η', hη', hball⟩ := Metric.eventually_nhds_iff_ball.1 (hcont.eventually (Metric.ball_mem_nhds Z hη))
  refine ⟨min ε₁ (η' / 2), lt_min hε₁ (half_pos hη'), fun ε h0 h1 => ⟨hsmall ε h0 (h1.trans_le (min_le_left _ _)), ?_⟩⟩
  have hs1 := hsmall ε h0 (h1.trans_le (min_le_left _ _))
  have hε2 : ε < η' / 2 := h1.trans_le (min_le_right _ _)
  set θ : ℝ := ((t + 1 : ℤ) : ℝ) * (Real.pi / 2) with hθ
  let g : (B → ℂ) → Orb cs := fun v => tn cs χ θ (f (rm (Mt χ t K) v))
  -- the small set
  let Rr : Set (B → ℝ) := Sg χ t K ∩ Metric.ball 0 (η' / 2)
  have hRr : Convex ℝ Rr := Sg_convex.inter (convex_ball _ _)
  have hRro : IsOpen Rr := Sg_open.inter Metric.isOpen_ball
  let N₀ := Tp Rr (Bx χ t ce 1 ε)
  let N₁ := Tp (Sg χ t K) (Bx χ t ce 1 ε)
  have hN₀ : IsOpen N₀ := Tp_open hRro Bx_open
  have hN₀c : Convex ℝ N₀ := Tp_convex hRr Bx_convex
  have hin : ∀ v ∈ N₀, rm (Mt χ t K) v ∈ Metric.ball Z η ∩ {U : B → ℂ | ∀ j, χ.colour j = ct (t + 1) → if j ∈ K then (U j).re < 0 else 0 < (U j).re} := fun v hv => by
    refine ⟨hball v ?_, fun j hj => ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hη']
      intro j
      rw [dist_eq_norm]
      have e1 : |(v j - Z j).re| < η' / 2 := by
        have h3 := (dist_pi_lt_iff (half_pos hη')).1 (Metric.mem_ball.1 hv.1.2) j
        have h4 : (Z j).re = 0 := by show (if χ.colour j = ct (t + 1) then (0 : ℂ) else Complex.I * ce j).re = 0; split_ifs <;> simp
        rw [Complex.sub_re, h4, sub_zero]
        rwa [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] at h3
      have e2 : |(v j - Z j).im| < η' / 2 := by
        have h3 := hv.2 j
        have h4 : (Z j).im = if χ.colour j = ct (t + 1) then 0 else ce j := by show (if χ.colour j = ct (t + 1) then (0 : ℂ) else Complex.I * ce j).im = _; split_ifs <;> simp
        rw [Complex.sub_im, h4]
        rw [one_mul, one_mul] at h3; exact h3.trans hε2
      have := Complex.norm_le_abs_re_add_abs_im (v j - Z j)
      linarith
    · rw [Mt_c, ite_eq_left hj]
      have h3 := hv.1.1 j hj
      split_ifs with hk
      · rw [ite_eq_left hk] at h3; rw [Complex.neg_re]; linarith
      · rw [ite_eq_right hk] at h3; rw [Complex.neg_re]; linarith
  have hgf : FlatOn cs χ g N₀ := (k1.lin θ (rE (Mt_sq t hK) (Mt_sq t hK))).mono fun v hv => hin v hv
  have hsub : N₀ ⊆ NN χ t K ce ε := fun v hv => by
    rw [NN_eq hK]; exact ⟨hv.1.1, Cone_iff.2 ⟨1, one_pos, hv.2⟩⟩
  have g1 : ∀ v ∈ N₀, v ∈ Hs χ t 1 → g v = tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v) := fun v hv h => by
    have h3 := (k2 _ (hin v hv)).2 fun j hj => by
      rw [Mt_c, ite_eq_left hj, Complex.neg_im]; have := h j hj; linarith
    show tn cs χ θ (f _) = _
    rw [h3, nb_Mt t hK, ← tn_add, show (!ct (t + 1)) = ct t by rw [ct_add_one, Bool.not_not]]
    congr 1; rw [hθ]; push_cast; ring
  have g2 : ∀ v ∈ N₀, v ∈ Hs χ t (-1) → g v = tn cs χ θ (Γ (ct (t + 1)) (rm (Mt χ t K) v)) := fun v hv h => by
    have h3 := (k2 _ (hin v hv)).1 fun j hj => by
      rw [Mt_c, ite_eq_left hj, Complex.neg_im]; have := h j hj; linarith
    show tn cs χ θ (f _) = _
    rw [h3]
  -- a point of the small set on each side
  have side : ∀ τ : ℝ, |τ| = 1 → ∃ v ∈ N₀, v ∈ Hs χ t τ := fun τ hτ => by
    refine ⟨cx (fun i => if i ∈ K then η' / 4 else -(η' / 4)) fun i => if χ.colour i = ct (t + 1) then τ * (ε / 2) else ce i, ⟨⟨fun l hl => ?_, ?_⟩, fun i => ?_⟩, fun l hl => ?_⟩
    · dsimp only; rw [cx_re]; split_ifs <;> linarith
    · rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hη')]
      intro i
      rw [cx_re, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_neg, abs_of_pos (by linarith)]; linarith
    · dsimp only; rw [cx_im]
      split_ifs with h
      · rw [mul_zero, sub_zero, abs_mul, hτ, abs_of_pos (half_pos h0)]; linarith
      · rw [one_mul, sub_self, abs_zero, one_mul]; exact h0
    · rw [cx_im, ite_eq_left hl]
      have : τ * τ = 1 := by rw [← abs_mul_abs_self, hτ, one_mul]
      rw [← mul_assoc, this]; linarith
  obtain ⟨v₁, a1, a2⟩ := side 1 (by simp)
  obtain ⟨v₂, b1, b2⟩ := side (-1) (by simp)
  have a3 : v₁ ∈ HP B := (hs1 _ (hsub a1)).1 a2
  have near1 : g =ᶠ[𝓝 v₁] fun v => tn cs χ (t * (Real.pi / 2)) (Γ (ct t) v) := by
    filter_upwards [hN₀.mem_nhds a1, Hs_open.mem_nhds a2] with v h3 h4 using g1 v h3 h4
  have near2 : g =ᶠ[𝓝 v₂] fun v => tn cs χ θ (Γ (ct (t + 1)) (rm (Mt χ t K) v)) := by
    filter_upwards [hN₀.mem_nhds b1, Hs_open.mem_nhds b2] with v h3 h4 using g2 v h3 h4
  have hgr : FR cs χ R g N₀ := hr.pass hR hN₀ hN₀c.isPreconnected hgf a3 a1 near1.symm
  -- the spreading of the real part
  obtain ⟨G₁, c1, c2⟩ := spreadR hFl hR hN₀ hgr fun w => Tp_Srl hRr w
  have c3 : FR cs χ R G₁ N₁ := c1.mono fun w hw => by
    have h3 : Tendsto (fun r : ℝ => fun i => Real.exp (-r) * (w i).re) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const (w i).re
      rwa [zero_mul] at this
    obtain ⟨r, hr'⟩ := (h3.eventually (Metric.ball_mem_nhds _ (half_pos hη'))).exists
    refine ⟨r, ⟨⟨fun l hl => ?_, ?_⟩, ?_⟩⟩
    · dsimp only; rw [Srl_re]
      have h4 := hw.1 l hl
      have h5 := Real.exp_pos (-r)
      dsimp only at h4
      split_ifs with hk
      · rw [ite_eq_left hk] at h4; exact mul_pos h5 h4
      · rw [ite_eq_right hk] at h4; exact mul_neg_of_pos_of_neg h5 h4
    · simp only [Srl_re]; exact hr'
    · simp only [Srl_im]; exact hw.2
  have hN₁ : IsOpen N₁ := Tp_open Sg_open Bx_open
  -- the spreading of the imaginary part
  obtain ⟨G₂, d1, d2⟩ := spread hFl hR hN₁ c3 fun w => Tp_Sc Bx_convex w
  have d3 : FlatOn cs χ G₂ (NN χ t K ce ε) := d1.1.mono fun w hw => by
    rw [NN_eq hK] at hw
    obtain ⟨σ, h3, h4⟩ := Cone_iff.1 hw.2
    refine ⟨Real.log σ, ⟨?_, fun i => ?_⟩⟩
    · simp only [Sc_re]; exact hw.1
    · dsimp only
      rw [Sc_im, Real.exp_neg, Real.exp_log h3, one_mul, one_mul]
      have h5 := h4 i
      dsimp only at h5
      set r := (if χ.colour i = ct (t + 1) then 0 else ce i)
      rw [show σ⁻¹ * (w i).im - r = σ⁻¹ * ((w i).im - σ * r) by field_simp, abs_mul, abs_of_pos (inv_pos.2 h3), inv_mul_lt_iff₀ h3]
      exact h5
  have heq : ∀ v ∈ N₀, G₂ v = g v := fun v hv => (d2 ⟨hv.1.1, hv.2⟩).trans (c2 hv)
  have hNo := NN_open hK ce ε
  have hNc := NN_convex hK ce ε
  refine ⟨G₂, d3, fun v hv h => ?_, fun v hv h => ?_⟩
  · refine FlatOn.uniq hM (hNo.inter Hs_open) (hNc.inter Hs_convex).isPreconnected (d3.mono Set.inter_subset_left) (hr.1.mono fun v hv => (hs1 v hv.1).1 hv.2) ⟨hsub a1, a2⟩ ?_ ⟨hv, h⟩
    filter_upwards [hN₀.mem_nhds a1, near1] with v h3 h4
    rw [heq v h3, h4]
  · refine FlatOn.uniq hM (hNo.inter Hs_open) (hNc.inter Hs_convex).isPreconnected (d3.mono Set.inter_subset_left) (((hΓ (ct (t + 1))).lin θ (rE (Mt_sq t hK) (Mt_sq t hK))).mono fun v hv => (hs1 v hv.1).2 hv.2) ⟨hsub b1, b2⟩ ?_ ⟨hv, h⟩
    filter_upwards [hN₀.mem_nhds b1, near2] with v h3 h4
    rw [heq v h3, h4]; rfl

/-- the law of the map `𝓑_(t,K')`: on the side `Im v_l > 0` it is `𝓑_t`, on the side `Im v_l < 0` it is `𝓑_(t+1)` in the coordinates `M_(t,K') v` -/
def JointLaw {cs : CoxeterSystem M W} (χ : Bicolouring cs) (𝓑 : ℤ → (B → ℂ) → FP cs) (t : ℤ) (K : Finset B) (N : Set (B → ℂ)) (F : (B → ℂ) → FP cs) : Prop :=
  (∀ v ∈ N, (∀ l, χ.colour l = ct (t + 1) → 0 < (v l).im) → F v = 𝓑 t v) ∧
  ∀ v ∈ N, (∀ l, χ.colour l = ct (t + 1) → (v l).im < 0) → act (rm (Mt χ t K)) (F v) = 𝓑 (t + 1) (rm (Mt χ t K) v)

theorem joint_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : ∀ t, IsFlat cs χ (𝓑 t) (HP B) ∧ BeltVal χ P t (𝓑 t))
    (t : ℤ) {K : Finset B} (hK : ∀ l ∈ K, χ.colour l = ct (t + 1)) {ce : B → ℝ} (hc : ∀ j, χ.colour j = ct t → 0 < ce j) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → (∀ v ∈ NN χ t K ce ε, ((∀ l, χ.colour l = ct (t + 1) → 0 < (v l).im) → v ∈ HP B) ∧ ((∀ l, χ.colour l = ct (t + 1) → (v l).im < 0) → rm (Mt χ t K) v ∈ HP B)) ∧
      (∃ F, IsFlat cs χ F (NN χ t K ce ε) ∧ JointLaw χ 𝓑 t K (NN χ t K ce ε) F) ∧
      ∀ F F', IsFlat cs χ F (NN χ t K ce ε) → IsFlat cs χ F' (NN χ t K ce ε) → JointLaw χ 𝓑 t K (NN χ t K ce ε) F → JointLaw χ 𝓑 t K (NN χ t K ce ε) F' → Set.EqOn F F' (NN χ t K ce ε) := by
  obtain ⟨hR, -⟩ := RM_form hM h2 hω hP
  obtain ⟨p, s, d, Γ, hp, hs, hPp, hB, hJ, hN⟩ := data hM h2 hω hP
  have hpl := belt_pl hM hω hP hp hs hPp hB hb
  obtain ⟨ε₀, h0, h3⟩ := joint_place hM h2 hω hp hs hB hJ hN hR t (belt_FR hM h2 hω hP hp hs hPp hB hb t) hK hc
  refine ⟨ε₀, h0, fun ε h1 h4 => ?_⟩
  obtain ⟨h5, G, h6, h7, h8⟩ := h3 ε h1 h4
  have hNo := NN_open hK ce ε
  have hNc := NN_convex hK ce ε
  have e1 : ∀ v : B → ℂ, v ∈ Hs χ t 1 ↔ ∀ l, χ.colour l = ct (t + 1) → 0 < (v l).im := fun v => forall_congr' fun l => by rw [one_mul]
  have e2 : ∀ v : B → ℂ, v ∈ Hs χ t (-1) ↔ ∀ l, χ.colour l = ct (t + 1) → (v l).im < 0 := fun v => forall_congr' fun l => by rw [neg_one_mul, neg_pos]
  refine ⟨fun v hv => ⟨fun h => (h5 v hv).1 ((e1 v).2 h), fun h => (h5 v hv).2 ((e2 v).2 h)⟩, ?_, fun F F' f1 f2 f3 f4 => ?_⟩
  · obtain ⟨F, g1, g2⟩ := of_flat hNo h6
    have g3 : ∀ v ∈ NN χ t K ce ε, (F v).place = G v := fun v hv => by
      obtain ⟨x, hx⟩ := oc_surj cs (G v)
      obtain ⟨g, hg⟩ := h6.2 v hv x hx.symm
      rw [g2 v hv x g hg]; exact hx
    refine ⟨F, g1, fun v hv h => ?_, fun v hv h => ?_⟩
    · refine flat_ext hM (hNo.inter Hs_open) (flat_mono g1 Set.inter_subset_left) (flat_mono (hb t).1 fun w hw => (h5 w hw.1).1 hw.2) (fun w hw => ?_) ⟨hv, (e1 v).2 h⟩
      rw [g3 w hw.1, h7 w hw.1 hw.2, hpl t w ((h5 w hw.1).1 hw.2)]
    · have k1 := flat_mat (hb (t + 1)).1 (Mt_sq t hK) (Mt_sq t hK)
      have k2 := flat_ext hM (hNo.inter Hs_open) (flat_mono g1 Set.inter_subset_left) (flat_mono k1 fun w hw => (h5 w hw.1).2 hw.2) (fun w hw => by
        rw [g3 w hw.1, h8 w hw.1 hw.2, act_place, hpl (t + 1) _ ((h5 w hw.1).2 hw.2)]) ⟨hv, (e2 v).2 h⟩
      rw [k2, act_act]
      obtain ⟨x, f, hx⟩ := fp_surj (𝓑 (t + 1) (rm (Mt χ t K) v))
      rw [hx, act_fp]; congr 1; funext z
      show rm _ (rm _ _) = _
      rw [← rm_mul, Mt_sq t hK, rm_one]
  · let v₀ : B → ℂ := cx (fun i => if i ∈ K then 1 else -1) fun i => if χ.colour i = ct (t + 1) then ε / 2 else ce i
    have k1 : v₀ ∈ NN χ t K ce ε := by
      refine ⟨⟨1, one_pos, fun l hl => ?_, fun j hj => ?_⟩, fun l hl => ?_, fun l hl hk => ?_⟩
      · dsimp only [v₀]; rw [cx_im, ite_eq_left hl, abs_of_pos (half_pos h1)]; linarith
      · dsimp only [v₀]; rw [cx_im, ite_eq_right (by rw [hj, ct_add_one]; cases ct t <;> simp), one_mul, sub_self, abs_zero, one_mul]; exact h1
      · rw [cx_re, ite_eq_left hl]; exact one_pos
      · rw [cx_re, ite_eq_right hk]; norm_num
    have k2 : ∀ l, χ.colour l = ct (t + 1) → 0 < (v₀ l).im := fun l hl => by rw [cx_im, ite_eq_left hl]; exact half_pos h1
    exact flat_uniq hM hNo hNc.isPreconnected f1 f2 k1 ((f3.1 v₀ k1 k2).trans (f4.1 v₀ k1 k2).symm)

/-- the point `x_0 = ∑_(j ∈ I_t) ω_j` -/
noncomputable def x0 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (t : ℤ) : B → ℝ := fun i => ∑ j ∈ Finset.univ.filter fun j => χ.colour j = ct t, ω j i

/-- the numbers `c_j = p_j(x_0)`; they are real, and positive for `j ∈ I_t` -/
theorem cen_pos (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) (t : ℤ) (j : B) : P j (re2c (x0 χ ω t)) = (((P j (re2c (x0 χ ω t))).re : ℝ) : ℂ) ∧ (χ.colour j = ct t → 0 < (P j (re2c (x0 χ ω t))).re) := by
  obtain ⟨⟨p, s, hp, hs, hPp⟩, -⟩ := hP
  have h1 : ∀ i, prR M (simpleRoot i) (x0 χ ω t) = if χ.colour i = ct t then 1 else 0 := fun i => by
    have h0 : x0 χ ω t = ∑ k ∈ Finset.univ.filter (fun j => χ.colour j = ct t), (fun i => ω k i) := funext fun i => by rw [Finset.sum_apply]; rfl
    have h6 : ∀ k, prR M (simpleRoot i) (fun l => ω k l) = if i = k then 1 else 0 := fun k => (prR_coe _ _).trans (hω k i)
    rw [h0, map_sum, Finset.sum_congr rfl fun k _ => h6 k, Finset.sum_ite_eq]
    simp
  have hx : x0 χ ω t ∈ cCh M := fun i => by rw [h1]; split_ifs <;> norm_num
  have h2 := edge_real cs hM hω hp hx j
  obtain ⟨h3, h4⟩ := PP_sign cs hM hω hp hx j
  have h5 : P j (re2c (x0 χ ω t)) = ((s j * PP p (x0 χ ω t) j : ℝ) : ℂ) := by rw [hPp, h2]; push_cast; rfl
  rw [h5, Complex.ofReal_re]
  refine ⟨rfl, fun hj => mul_pos (hs j) (lt_of_le_of_ne h3 fun h => ?_)⟩
  have := h4.1 h.symm
  rw [h1, ite_eq_left hj] at this; exact one_ne_zero this
end Neighbours
end FLISO2
end

section
open Topology Filter
namespace FLISO2
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLORTH CLCROSS CLBELT
open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)
open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an)
open FANCHAR (Lists mem_ap)
open HXT41 (levIdx)
/-! ## Part 7: the statements -/
section Statements
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- **The belt** (Lemma VI.30).

(1) each `O_t` is a cluster; `O_0 = O`, and the place `(-1, k)`, `k ∈ I_1`, has the label `-α_k`; `(O_t)⁺ = O_(t+2)`; the places at the time `t` have exactly the labels whose level is `t` modulo `h + 2`, each for one `j ∈ I_t`; each label is in one of any `h + 1` consecutive clusters `O_(t₀), …, O_(t₀+h)`; the flips at the labels of `(t-1, l)`, `l ∈ I_(t+1)`, in any order, replace these labels by those of `(t+1, l)` and lead from `O_t` to `O_(t+1)`: `O_t^∅ = O_t`, `O_t^(I_(t+1)) = O_(t+1)`, and `O_t^J → O_t^(J ∪ {l})` is the flip at `l`, for each `J ⊆ I_(t+1)` and each `l ∈ I_(t+1)` that is not in `J`.

(2) the exchange matrix of `O_t`.

(3) the set `K'` and the matrix `M_(t,K')`; the matrix `G^(C O_t)` is invertible.

(4) the linear forms. -/
def S25 (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ((∀ t, Lists χ (OO χ t)) ∧ (∀ j, OO χ 0 j = -simpleRoot j) ∧ (∀ k, χ.colour k = true → (lb χ (-1) k).1 = -simpleRoot k) ∧ (∀ t j, OO χ (t + 2) j = Rphi χ (OO χ t j)) ∧
    (∀ (t : ℤ) (b : Lbl cs), (levIdx χ b.1 : ℤ) ≡ t [ZMOD (χ.order : ℤ) + 2] ↔ ∃! j, χ.colour j = ct t ∧ lb χ t j = b) ∧
    (∀ (t₀ : ℤ) (b : Lbl cs), ∃ t, t₀ ≤ t ∧ t ≤ t₀ + χ.order ∧ ∃ j, OO χ t j = b.1) ∧
    ∀ t : ℤ, OJ χ t ∅ = OO χ t ∧ OJ χ t (Finset.univ.filter fun l => χ.colour l = ct (t + 1)) = OO χ (t + 1) ∧
      ∀ (J : Finset B) (l : B), (∀ j ∈ J, χ.colour j = ct (t + 1)) → χ.colour l = ct (t + 1) → l ∉ J →
        Lists χ (OJ χ t J) ∧ OJ χ t J l = (lb χ (t - 1) l).1 ∧ OJ χ t (insert l J) l = (lb χ (t + 1) l).1 ∧ IsFlipAt χ (OJ χ t J) (OJ χ t (insert l J)) l) ∧
  (∀ (t : ℤ) (X : Matrix B B ℝ), VIII10B.IsExMat χ (OO χ t) X ↔ ∀ i j,
    X i j = if χ.colour i = ct (t + 1) ∧ χ.colour j = ct t then -gam M i j else if χ.colour i = ct t ∧ χ.colour j = ct (t + 1) then gam M j i else 0) ∧
  (∀ C : B → B →₀ ℝ, Lists χ C → ∀ t : ℤ, ∃ K : Finset B, (∀ l ∈ K, χ.colour l = ct (t + 1)) ∧
    (∀ r : B → ℝ, (∀ i, 0 < r i) → ∀ l, χ.colour l = ct (t + 1) → (l ∈ K → 0 < (Gm cs χ C (OO χ t))⁻¹.mulVec r l) ∧ (l ∉ K → (Gm cs χ C (OO χ t))⁻¹.mulVec r l < 0)) ∧
    Gm cs χ C (OO χ t) * (Gm cs χ C (OO χ t))⁻¹ = 1 ∧ Gm cs χ C (OO χ t) = Gm cs χ C (OO χ (t + 1)) * Mt χ t K ∧
    ∀ v i, (Mt χ t K).mulVec v i = if χ.colour i = ct (t + 1) then -v i else v i + ∑ l ∈ K, gam M i l * v l) ∧
  ∀ C : B → B →₀ ℝ, Lists χ C → ∀ (t₀ : ℤ) (Λ : (B → ℝ) →ₗ[ℝ] ℝ),
    (∀ t, t₀ ≤ t → t ≤ t₀ + χ.order → ∀ y : B → ℝ, (∀ i, 0 < y i) → 0 ≤ Λ ((Gm cs χ C (OO χ t)).mulVec y)) → Λ = 0

/-- `cont χ ς f` is the continuation of the frame `f` at `x` along the arc `ς ↦ e^(2iς/L) x`: it starts with `f`, it is a frame at each point of the arc, and near each point of the arc it does not change with `ς`; the points `e^(ir) x`, `x ∈ V_+`, are regular -/
def ContLaw (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ x ∈ oCh M, ∀ r : ℝ, ∃! y : Reg cs, vc cs y.1 = Complex.exp ((r : ℂ) * Complex.I) • re2c x) ∧
  ∀ (x : Reg cs) (f : (B → ℂ) → B → ℂ), IsFrame cs χ f x → cont χ 0 f = f ∧ ∀ ς₀ : ℝ,
    vc cs (tx χ ς₀ x).1 = Complex.exp (2 / ((χ.order : ℂ) + 2) * (ς₀ * Complex.I)) • vc cs x.1 ∧ IsFrame cs χ (cont χ ς₀ f) (tx χ ς₀ x) ∧
    ∀ᶠ ς in 𝓝 ς₀, cont χ ς f =ᶠ[𝓝 (vc cs (tx χ ς x).1)] cont χ ς₀ f

/-- the maps `𝓑_t` of the lemma VI.31 -/
def IsBelt {cs : CoxeterSystem M W} (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FP cs) : Prop := ∀ t, IsFlat cs χ (𝓑 t) (HP B) ∧ BeltVal χ P t (𝓑 t)

/-- **The maps of the belt** (Lemma VI.31): for each `t` there is exactly one flat map `𝓑_t` on `ℂ^(O_t)_↑` with the printed values (the points `v` are in `ℂ^(O_t)_↑`, and `v` is the value of the framed point); it is real for the colouring `I = I_0 ⊔ I_1`; and `𝓑_0(v) = rot_(π/2) 𝒢_O(-i v)`, where `𝒢_O` is the one flat map on `ℂ^O_→` with the values of Theorem VI.28 -/
def S26 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) : Prop :=
  (∀ t : ℤ, (∃ F, IsFlat cs χ F (HP B) ∧ BeltVal χ P t F) ∧
    (∀ F F', IsFlat cs χ F (HP B) → IsFlat cs χ F' (HP B) → BeltVal χ P t F → BeltVal χ P t F' → Set.EqOn F F' (HP B)) ∧
    (∀ F, IsFlat cs χ F (HP B) → BeltVal χ P t F → RealOn cs χ P F (HP B)) ∧
    ∀ (y : Reg cs) (x : B → ℝ), x ∈ oCh M → vc cs y.1 = re2c x → ∀ ς : ℝ, t * (Real.pi / 2) < ς → ς < (t + 1) * (Real.pi / 2) →
      bv χ P t ς x ∈ HP B ∧ IsFrame cs χ (bf χ P t) y ∧ (fp cs (tx χ ς y) (cont χ ς (bf χ P t))).value = bv χ P t ς x) ∧
  (∀ (e : Reg cs) (x : B → ℝ) (ε : ℝ), x ∈ oCh M → 0 < ε → ε < Real.pi / (χ.order + 2) → vc cs e.1 = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) • re2c x → pO χ P (vc cs e.1) ∈ RP B) ∧
  (∃ G, IsFlat cs χ G (RP B) ∧ BaseVal χ P G) ∧ (∀ G G', IsFlat cs χ G (RP B) → IsFlat cs χ G' (RP B) → BaseVal χ P G → BaseVal χ P G' → Set.EqOn G G' (RP B)) ∧
  ∀ F G, IsFlat cs χ F (HP B) → BeltVal χ P 0 F → IsFlat cs χ G (RP B) → BaseVal χ P G → ∀ v ∈ HP B, -Complex.I • v ∈ RP B ∧ F v = rot χ (Real.pi / 2) (G (-Complex.I • v))

/-- **Two neighbours on the belt** (Proposition VI.32): `x_0 = ∑_(j ∈ I_t) ω_j`, `c_j = p_j(x_0)`; for all small `ε` there is exactly one flat map `𝓑_(t,K')` on `N` that is `𝓑_t` on one side and `𝓑_(t+1)`, in the coordinates `M_(t,K') v`, on the other side -/
def S27 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FP cs) : Prop :=
  ∀ (t : ℤ) (K : Finset B), (∀ l ∈ K, χ.colour l = ct (t + 1)) → ∃ ce : B → ℝ, (∀ j, P j (re2c (x0 χ ω t)) = (ce j : ℂ)) ∧ (∀ j, χ.colour j = ct t → 0 < ce j) ∧
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (IsOpen (Cone χ t ce ε) ∧ Convex ℝ (Cone χ t ce ε) ∧ (∀ a : ℝ, 0 < a → ∀ y ∈ Cone χ t ce ε, a • y ∈ Cone χ t ce ε) ∧ IsOpen (NN χ t K ce ε) ∧ Convex ℝ (NN χ t K ce ε)) ∧
      (∀ v ∈ NN χ t K ce ε, ((∀ l, χ.colour l = ct (t + 1) → 0 < (v l).im) → v ∈ HP B) ∧ ((∀ l, χ.colour l = ct (t + 1) → (v l).im < 0) → rm (Mt χ t K) v ∈ HP B)) ∧
      (∃ F, IsFlat cs χ F (NN χ t K ce ε) ∧ JointLaw χ 𝓑 t K (NN χ t K ce ε) F) ∧
      ∀ F F', IsFlat cs χ F (NN χ t K ce ε) → IsFlat cs χ F' (NN χ t K ce ε) → JointLaw χ 𝓑 t K (NN χ t K ce ε) F → JointLaw χ 𝓑 t K (NN χ t K ce ε) F' → Set.EqOn F F' (NN χ t K ce ε)

/-- **The tubes of all clusters** (Theorem VI.34): for each cluster `C` there is exactly one flat map `𝒢_C` on `ℂ^C_→` with `𝒢_C(w) = G^(C O_t) · 𝓑_t((G^(C O_t))⁻¹ w)` for every `t`; it is real; for `C = O` it is the map of Theorem VI.28 -/
def S29 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (P : B → (B → ℂ) → ℂ) (𝓑 : ℤ → (B → ℂ) → FP cs) : Prop :=
  (∀ C : B → B →₀ ℝ, Lists χ C → (∃ F, IsFlat cs χ F (RP B) ∧ TubeLaw χ 𝓑 C F) ∧
    (∀ F F', IsFlat cs χ F (RP B) → IsFlat cs χ F' (RP B) → TubeLaw χ 𝓑 C F → TubeLaw χ 𝓑 C F' → Set.EqOn F F' (RP B)) ∧
    ∀ F, IsFlat cs χ F (RP B) → TubeLaw χ 𝓑 C F → RealOn cs χ P F (RP B)) ∧
  ∀ F, IsFlat cs χ F (RP B) → TubeLaw χ 𝓑 (fun j => -simpleRoot j) F → BaseVal χ P F

/-- Lemma VI.30, Lemma VI.31, Proposition VI.32 and Theorem VI.34 for each finite irreducible Coxeter group and each colouring: Lemma VI.30 in every rank, the others in rank `n ≥ 2`

Source: not printed in the present papers; numbered statements of an earlier version on the belt of clusters and on the maps attached to it. They are
steps towards the holomorphic structure on the cluster stability space in the geometry paper.

Hand proof: L = h+2, and O_t is the belt of clusters: the labels at the places (t, j) for the nodes j of one colour and (t-1, l) for the nodes l of
the other colour.

The belt. Each O_t is a cluster, and O_{t+1} comes from O_t by flips at the labels of the places (t-1, l), in any order. Each label lies in h+1
consecutive clusters of the belt. The coordinates of a positive vector with respect to O_t have a constant sign for each such l. If K is the set of
the l with one sign, the flip rule gives G^{C,O_t} = G^{C,O_{t+1}} M_{t,K}. A linear form that is not negative on the cones of h+1 consecutive
clusters of the belt is not negative on every ray. The rays contain a basis and its negative, so the form is 0.

Continuation. By the Euler equation, the continuation of a frame f along the arc e^{2is/L} x is z -> e^{is} f(e^{-2is/L} z).

The functions P_j. For rank at least 2 they are positive multiples of the edge basis, and the factors are chosen so that the continuation of P_j by
the half turn at the wall k is P_j + i Gamma_kj P_k, with Gamma_kk = 0 and Gamma_kj = 2 cos(pi/m_kj) for the other j. The real spans of their
continuations are a real form of the space of solutions.

The maps B_t. For each t there is exactly one flat map B_t on the product of the upper half-planes with the prescribed values on the turned rays. It
exists because the base map of the colour of t, turned by t pi/2, has these values. It is unique because two flat maps on a connected open set that
agree at one point are equal. It is real, and B_0(v) is the turn by pi/2 of the base map at -iv.

Two neighbours. Fix a centre with positive coordinates c_j on the nodes of the colour of O_t. For small eps there is exactly one flat map on the
convex open set N that equals B_t where the coordinates of the other colour have positive imaginary part, and equals B_{t+1}, in the coordinates
M_{t,K} v, where they have negative imaginary part. Near the centre both maps are given by one local lift at the common open face. The two flows that
scale the real and the imaginary parts then extend this local map to all of N. Uniqueness follows because N is convex.

The tubes of all clusters. For each cluster C there is exactly one flat map G_C on the product of the right half-planes with G_C(w) = G^{C,O_t}
B_t((G^{C,O_t})^{-1} w) for each t for which the right side is defined. For existence, consecutive maps B_t are joined as above, a finite chain of
these joins connects any two values of t, and the same two flows extend the joined map to the full tube; the chain is taken long enough for h+1
consecutive clusters, and then 0 lies in the convex hull of the negatives of their cones, because a linear form that separates 0 from this hull would
contradict the statement on linear forms. Uniqueness follows from the value at one point. The map is real, and for C = O it is the base map.

Fidelity: the statement on the belt holds in every rank, and the statements on the maps are for rank at least 2. The flat maps take values in the set
of the classes [x, f] of a regular point and a germ of a frame, modulo W. As these statements are not printed in the present papers, there is no
printed text to compare with. -/
def UNIT_FLISO2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    S25 cs χ ∧ ContLaw cs χ ∧ (2 ≤ Fintype.card B → ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∃ P, IsP cs χ ω P) ∧ ∀ P, IsP cs χ ω P →
      (IsRealForm cs χ (RM cs χ P) ∧ ∀ x : Reg cs, vc cs x.1 ∈ OBEDGE.tube M → ∀ u : (B → ℂ) → ℂ, u ∈ RM cs χ P x ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs x.1), u z = ∑ j, (c j : ℂ) * pO χ P z j) ∧
      S26 cs χ P ∧ (∃ 𝓑, IsBelt χ P 𝓑) ∧ ∀ 𝓑, IsBelt χ P 𝓑 → S27 cs χ ω P 𝓑 ∧ S29 cs χ P 𝓑)
end Statements

section Proofs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable {P : B → (B → ℂ) → ℂ} {ω : B → B →₀ ℝ}

theorem ct_ne' {t : ℤ} {j : B} : χ.colour j = ct (t + 1) ↔ χ.colour j ≠ ct t := ct_ne.symm

theorem s25 (hM : IsIrreducible M) : S25 cs χ := by
  refine ⟨⟨OO_list hM, fun j => ?_, fun k _ => ?_, fun t j => ?_, fun t b => ⟨lb_surj hM t b, ?_⟩, OO_cover hM, fun t => ⟨OJ_empty t, OJ_full t (by simp), fun J l hJ hl hlJ => ⟨OJ_list hM hJ, ?_, ?_, OJ_flip hM hJ hl hlJ⟩⟩⟩, fun t X => ?_, fun C hC t => ?_, fun C hC => form_zero hM hC⟩
  · rw [OO_zero]; rfl
  · have := lb_odd (χ := χ) 0 k
    rw [show (2 * 0 - 1 : ℤ) = -1 by norm_num] at this
    rw [this, zpow_zero]; rfl
  · rw [OO_add_two]; rfl
  · rintro ⟨j, ⟨h1, h2⟩, -⟩
    rw [← h2]; exact lev_lb hM h1
  · unfold OJ OO; rw [ite_eq_right hlJ, ite_eq_right (ct_ne'.1 hl)]
  · unfold OJ; rw [ite_eq_left (Finset.mem_insert_self _ _)]
  · have h1 : ∀ i j, BB χ t i j = if χ.colour i = ct (t + 1) ∧ χ.colour j = ct t then -gam M i j else if χ.colour i = ct t ∧ χ.colour j = ct (t + 1) then gam M j i else 0 := fun i j => by
      unfold BB
      rw [Matrix.of_apply, show gam M j i = gam M i j by unfold gam; rw [M.symmetric j i]]
      exact if_congr (and_congr ct_ne Iff.rfl) rfl (if_congr (and_congr Iff.rfl ct_ne) rfl rfl)
    have h2 := (VIII10B.exMat_iff cs χ hM (OO_list hM t) (BB χ t)).1 (OO_exch hM t)
    rw [VIII10B.exMat_iff cs χ hM (OO_list hM t) X, ← h2]
    exact ⟨fun h i j => by rw [h]; exact h1 i j, fun h => Matrix.ext fun i j => (h i j).trans (h1 i j).symm⟩
  · obtain ⟨K, h1, h2⟩ := Kex hM hC t
    exact ⟨K, h1, h2, Gm_r hM hC (OO_list hM t), K_mat hM hC t h1 h2, Mt_mul t K⟩

theorem contLaw (hM : IsIrreducible M) : ContLaw cs χ := ⟨fun x hx r => by
  obtain ⟨y, hy⟩ := reg_at hM χ hx
  refine ⟨tx χ (r * ((χ.order : ℝ) + 2) / 2) y, ?_, fun e he => ?_⟩
  · dsimp only
    rw [vc_tx, hy]; congr 2
    have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (show χ.order + 2 ≠ 0 by omega)
    unfold REDUCE.lam; push_cast; field_simp
  · have := eps_tx (χ := χ) (ε := -r) hy (by rw [neg_neg]; exact he)
    rw [this]; congr 1; ring, fun x f hf => ⟨cont_zero χ f, fun ς₀ => ⟨vc_tx χ ς₀ x, frame_cont hf ς₀, cont_loc hf ς₀⟩⟩⟩

theorem s26 (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) : S26 cs χ P := by
  obtain ⟨p, s, d, Γ, hp, hs, hPp, hB, -, -⟩ := data hM h2 hω hP
  have hv : ∀ {G : (B → ℂ) → FP cs}, IsFlat cs χ G (RP B) → IsFlat cs χ (fun v => rot χ (Real.pi / 2) (G (-Complex.I • v))) (HP B) := fun h => flat_mono (flat_quarter h) fun v hv => (HP_I' v).2 hv
  have key : ∀ F G, IsFlat cs χ F (HP B) → BeltVal χ P 0 F → IsFlat cs χ G (RP B) → BaseVal χ P G → ∀ v ∈ HP B, -Complex.I • v ∈ RP B ∧ F v = rot χ (Real.pi / 2) (G (-Complex.I • v)) := fun F G h3 h4 h5 h6 v h7 =>
    ⟨(HP_I' v).2 h7, belt_uniq hM hω hP 0 h3 (hv h5) h4 (base_belt hM hω hP h6) h7⟩
  obtain ⟨F₀, a1, a2, -⟩ := belt_ex hM hω hp hs hPp hB 0
  refine ⟨fun t => ⟨?_, fun F F' h3 h4 h5 h6 => belt_uniq hM hω hP t h3 h4 h5 h6, fun F h3 h4 => belt_real hM h2 hω hP t h3 h4, fun y x hx hy ς h3 h4 => ⟨(bv_HP hM hω hp hs hPp t h3 h4 hx).2, ?_, ?_⟩⟩, fun e x ε hx h3 h4 he => pO_RP hM hω hP hx h3 h4 he, ?_, ?_, key⟩
  · obtain ⟨F, h3, h4, -⟩ := belt_ex hM hω hp hs hPp hB t
    exact ⟨F, h3, h4⟩
  · exact bf_frame hM hω hp hs hPp t (by rw [hy]; exact re2c_tube.2 hx)
  · rw [value_fp]; exact bv_val t ς hy
  · exact ⟨_, flat_mono (flat_quarter' a1) fun w hw => (HP_I w).2 hw, belt_base hM hω hP a2⟩
  · intro G G' h3 h4 h5 h6 w hw
    have h7 := (key F₀ G a1 a2 h3 h5 (Complex.I • w) ((HP_I w).2 hw)).2
    have h8 := (key F₀ G' a1 a2 h4 h6 (Complex.I • w) ((HP_I w).2 hw)).2
    have e1 : -Complex.I • Complex.I • w = w := by rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [e1] at h7 h8
    have h9 := congrArg (rot χ (-(Real.pi / 2))) (h7.symm.trans h8)
    rwa [← rot_add, ← rot_add, neg_add_cancel, rot_zero, rot_zero] at h9

theorem s27 (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : IsBelt χ P 𝓑) : S27 cs χ ω P 𝓑 := fun t K hK => by
  refine ⟨fun j => (P j (re2c (x0 χ ω t))).re, fun j => (cen_pos hM hω hP t j).1, fun j => (cen_pos hM hω hP t j).2, ?_⟩
  obtain ⟨ε₀, h3, h4⟩ := joint_ex hM h2 hω hP hb t hK (ce := fun j => (P j (re2c (x0 χ ω t))).re) fun j => (cen_pos hM hω hP t j).2
  refine ⟨ε₀, h3, fun ε h5 h6 => ⟨⟨Cone_open, Cone_convex, fun a ha y hy => ?_, NN_open hK _ _, NN_convex hK _ _⟩, h4 ε h5 h6⟩⟩
  obtain ⟨σ, k1, k2, k3⟩ := hy
  refine ⟨a * σ, mul_pos ha k1, fun l hl => ?_, fun j hj => ?_⟩
  · show |a * y l| < _
    rw [abs_mul, abs_of_pos ha, mul_assoc]; exact mul_lt_mul_of_pos_left (k2 l hl) ha
  · show |a * y j - _| < _
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos ha, mul_assoc]; exact mul_lt_mul_of_pos_left (k3 j hj) ha

theorem s29 (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hP : IsP cs χ ω P) {𝓑 : ℤ → (B → ℂ) → FP cs} (hb : IsBelt χ P 𝓑) : S29 cs χ P 𝓑 :=
  ⟨fun C hC => ⟨tube_ex hM h2 hω hP hC hb, fun F F' h3 h4 h5 h6 => tube_uniq hM hC h3 h4 h5 h6, fun F h3 h4 => tube_real hM h2 hω hP hC hb h3 h4⟩, fun F h3 h4 => (tube_base hM hω hP hb h3 h4).1⟩

theorem unitProof_FLISO2 : UNIT_FLISO2 := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨s25 hM, contLaw hM, fun h2 ω hω => ⟨isP_ex hM h2 hω, fun P hP => ⟨RM_form hM h2 hω hP, s26 hM h2 hω hP, ?_, fun 𝓑 hb => ⟨s27 hM h2 hω hP hb, s29 hM h2 hω hP hb⟩⟩⟩⟩
  choose 𝓑 hb using fun t => ((s26 hM h2 hω hP).1 t).1
  exact ⟨𝓑, hb⟩
end Proofs
end FLISO2
end
