/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Library.Base044.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT87

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- `g_0 = t+ = c_w = χ.prod false` and `g_(k+1) = g_k ρ_k`, where `ρ_k = χ.prod (decide (k % 2 = 1))`
(`t+ = c_w` for even `k`, `t- = c_b` for odd `k`; `c = c_b c_w = t- t+`, `t+` acting first). -/
noncomputable def gLev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ → W
  | 0 => χ.prod false
  | k + 1 => gLev χ k * χ.prod (decide (k % 2 = 1))

/-- the root at the position `(k, t)` of the word `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)`. -/
noncomputable def posRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (gLev χ k) (simpleRoot t)

open Classical in
/-- the `t` of `blockLetters χ k` with
`posRoot cs χ k t ∉ C` (the positions of `Q` at level `k` that are not in `C`). -/
noncomputable def keptLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (k : ℕ) : List B :=
  (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∉ C))

/-- the kept letters of the levels `i, i + 1, …, j - 1`, level by level (`j - i` is natural
subtraction: the empty word when `j ≤ i`). -/
noncomputable def keptWord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : List B :=
  ((List.range' i (j - i)).map (keptLetters cs χ C)).flatten

noncomputable def keptProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  cs.wordProd (keptWord cs χ C i j)

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

/-- natural subtraction as in `keptWord`. -/
noncomputable def rhoProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) : W :=
  cs.wordProd (blockWord χ i (j - i))

end Pos

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  `x ≤ y` iff some reduced word
of `y` has a subword (a `List.Sublist`) whose product is `x`.
"Proposition 1.3.4 (Subword Property). Let v = s1 · · · sr be a reduced expression. Then u ≤ v if and only if there
exists a reduced expression si1 · · · sik of u such that 1 ≤ i1 ≤ · · · ≤ ik ≤ r." -/
def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- `z` has no right descent in `J`. -/
def NoRightDescent (cs : CoxeterSystem M W) (J : Set B) (z : W) : Prop :=
  ∀ s ∈ J, cs.length z < cs.length (z * cs.simple s)

/-- `z` has no left descent in `I`. -/
def NoLeftDescent (cs : CoxeterSystem M W) (I : Set B) (z : W) : Prop :=
  ∀ s ∈ I, cs.length z < cs.length (cs.simple s * z)

/-- an element of `x W_J` with no right descent in `J`, chosen by
`Classical.epsilon` (one exists: strip right descents in `J`; it is unique, Bjorner-Brenti Prop 2.4.4). -/
noncomputable def projR (cs : CoxeterSystem M W) (J : Set B) (x : W) : W :=
  Classical.epsilon (fun z : W => (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z)

/-- `y` lies in the parabolic double coset `W_I x W_J`. -/
def InDCoset (cs : CoxeterSystem M W) (I J : Set B) (x y : W) : Prop :=
  ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J, y = u * x * v

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every cluster `C` the kept letters of
`Q = ρ_0 ρ_1 ⋯ ρ_(h+1)` form a reduced word of `w₀` (the clusters are facets of the subword complex `Δ(Q, w₀)`). "Theorem 2.2. The subword complex ∆(cw◦(c), w◦) is
isomorphic to the c-cluster complex. The isomorphism is given by sending the letter ci of c to the negative root
−αci, and the letter wi of w◦(c) to the positive root w1 · · · wi−1(αwi)."  The fork's verdict: exact on 10 crystallographic groups, both bipartitions.  CLS's written proof covers
two-element faces only; clusters in facets: -/
def ClusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    cs.IsReduced (keptWord cs χ C 0 (χ.order + 2)) ∧
      cs.wordProd (keptWord cs χ C 0 (χ.order + 2)) = F16.longest cs Set.univ

/-- Bjorner-Brenti Cor 2.2.5: `x ≤ y ⇒ x⁻¹ ≤ y⁻¹` in the Bruhat order.
"Proposition 1.3.6. Let W be a finite Coxeter group with maximum element w0 . Then the following are equivalent:
(i) u ≤ v; (ii) u−1 ≤ v −1".  The fork's verdict: -/
def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

/-- Bjorner-Brenti Prop 2.3.4: `x ≤ y ⇔ w₀ y ≤ w₀ x`.  Source: -/
def BruhatW0 [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y ↔ bruhatLE cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x)

/-- Bjorner-Brenti Prop 2.5.1: `x ↦ x^J` is order-preserving. -/
def ProjMono (cs : CoxeterSystem M W) : Prop :=
  ∀ (J : Set B) (x y : W), bruhatLE cs x y → bruhatLE cs (projR cs J x) (projR cs J y)

/-- a double coset `W_I x W_J`
contains at most one element of `^I W ∩ W^J`. "Proposition 2.7. Let (W, S) be a Coxeter system, and fix I, J ⊆ S. (a) Every parabolic double
coset in WI \W/WJ has a unique minimal element with respect to Bruhat order. As Bruhat order is graded by length,
this element is also the unique element of minimal length. -/
def DCosetMinUnique (cs : CoxeterSystem M W) : Prop :=
  ∀ (I J : Set B) (z z' : W), NoLeftDescent cs I z → NoRightDescent cs J z → NoLeftDescent cs I z' →
    NoRightDescent cs J z' → InDCoset cs I J z z' → z = z'

/-- Steinberg, Bourbaki Lie V par. 6 Ex. not part of the fork's check: for
every `i` the `h` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+h-1)` form a reduced word of `w₀`. -/
def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

/-- Bourbaki Lie V par. 3.3 Prop. not part of the fork's check:
`Stab_W(ω_t) = W_(S - t)`. -/
def StabOmega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (t : B) (w : W), CoxeterSystem.geometricRepresentation cs w (ω t) = ω t ↔ w ∈ parabolic cs {t}ᶜ

end NamedInputs

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma colour_succ' (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
  simp only [he, decide_not]

lemma word_block' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
  classical
  let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
  have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro a ha b hb _
    have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
    have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
    exact χ.comm a b (ha'.trans hb'.symm)
  have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
  simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm

lemma blockWord_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (j n : ℕ) :
    blockWord χ j (n + 1 + 1) = blockLetters χ j ++ (blockLetters χ (j + 1) ++ blockWord χ (j + 2) n) := by
  rfl

lemma rho_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j k : ℕ} (h2 : j + 2 ≤ k) :
    rhoProd cs χ j k =
      χ.prod (decide (j % 2 = 1)) * χ.prod (decide ((j + 1) % 2 = 1)) * rhoProd cs χ (j + 2) k := by
  unfold rhoProd
  rw [show k - j = (k - (j + 2)) + 1 + 1 by omega, blockWord_two, CoxeterSystem.wordProd_append,
    CoxeterSystem.wordProd_append, word_block', word_block', mul_assoc]

lemma prod_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    ∃ e ∈ parabolic cs {t}ᶜ, χ.prod (χ.colour t) = cs.simple t * e := by
  classical
  let S : Finset B := Finset.univ.filter (fun i => χ.colour i = χ.colour t)
  have ht : t ∈ S := by simp [S]
  have hcomm : (S : Set B).Pairwise (Function.onFun Commute cs.simple) := fun a ha b hb _ =>
    χ.comm a b ((Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.symm)
  have hcomm' : ((S.erase t : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun a ha b hb hab => hcomm (Finset.mem_of_mem_erase (Finset.mem_coe.mp ha))
      (Finset.mem_of_mem_erase (Finset.mem_coe.mp hb)) hab
  refine ⟨(S.erase t).noncommProd cs.simple hcomm', ?_, ?_⟩
  · apply Subgroup.noncommProd_mem
    intro i hi
    exact Subgroup.subset_closure ⟨i, Set.mem_compl_singleton_iff.mpr (Finset.ne_of_mem_erase hi), rfl⟩
  · exact (Finset.mul_noncommProd_erase S ht cs.simple hcomm hcomm').symm

lemma prod_mem_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {t : B} {b : Bool}
    (hb : χ.colour t ≠ b) : χ.prod b ∈ parabolic cs {t}ᶜ := by
  unfold Bicolouring.prod
  apply Subgroup.noncommProd_mem
  intro i hi
  refine Subgroup.subset_closure ⟨i, Set.mem_compl_singleton_iff.mpr ?_, rfl⟩
  rintro rfl
  exact hb (Finset.mem_filter.mp hi).2

lemma colour_ne_succ {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : ℕ} {tp : B}
    (htp : χ.colour tp = decide (j % 2 = 1)) : χ.colour tp ≠ decide ((j + 1) % 2 = 1) := by
  rw [colour_succ', ← htp]
  cases χ.colour tp <;> decide

lemma form_swap_invol (cs : CoxeterSystem M W) (g : W) (hg : g * g = 1) (x y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M x (CoxeterSystem.geometricRepresentation cs g y) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g x) y := by
  rw [← Glue.geometricForm_geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs g x) y,
    ← Glue.geometricRepresentation_mul_apply, hg, Glue.geometricRepresentation_one_apply]

end Helpers

section Endpoints

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for `tp` of the colour of `j`, any `tq` and `j + 2 ≤ k`, with `M = ρ_j ⋯ ρ_(k-1)`, `L = ρ_(j+2) ⋯ ρ_(k-1)`:
`B(ω_tp, M ω_tq) = B(ω_tp, L ω_tq) + 2 B(α_tp, M ω_tq)`.  Hand proof: `M = ρ_j Y`, `Y = ρ_(j+1) L`
(`List.range'` splits).  `ρ_j = s_tp e` with `e` the other letters of colour `j` (they commute with `s_tp` and fix
`α_tp`, `ω_tp`); `ρ_(j+1)` has the other colour and fixes `ω_tp`.  `B(α_tp, M ω_tq) = B(ρ_j α_tp, Y ω_tq) =
-B(α_tp, Y ω_tq)` and `B(ω_tp, M ω_tq) = B(ρ_j ω_tp, Y ω_tq) = B(ω_tp - 2 α_tp, Y ω_tq) = B(ω_tp, L ω_tq) -
2 B(α_tp, Y ω_tq)` (σ an isometry, `ρ_j` an involution). -/
theorem endpoint_identity [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) {j k : ℕ} (h2 : j + 2 ≤ k) {tp : B}
    (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B) :
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) +
        2 * CoxeterMatrix.geometricForm M (simpleRoot tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) := by
  have hg : χ.prod (decide (j % 2 = 1)) * χ.prod (decide (j % 2 = 1)) = 1 := F44.Bridge.prod_mul_self cs χ _
  have hgω := F44.Orth.prod_weight_eq cs χ hω htp
  have hgα : CoxeterSystem.geometricRepresentation cs (χ.prod (decide (j % 2 = 1))) (simpleRoot tp) =
      -simpleRoot tp := by
    have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod (decide (j % 2 = 1)))
        (CoxeterSystem.geometricRepresentation cs (χ.prod (decide (j % 2 = 1))) (ω tp)) = ω tp := by
      rw [← Glue.geometricRepresentation_mul_apply, hg, Glue.geometricRepresentation_one_apply]
    rw [hgω, map_sub, map_smul, hgω, sub_sub, sub_eq_self, ← smul_add, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · norm_num at h1
    · exact (add_eq_zero_iff_neg_eq.mp h1).symm
  have h1fix := F44.Orth.prod_weight_ne cs χ hω (colour_ne_succ χ htp)
  have hL : CoxeterMatrix.geometricForm M (ω tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
        (CoxeterSystem.geometricRepresentation cs (χ.prod (decide ((j + 1) % 2 = 1)))
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq))) := by
    conv_rhs => rw [← h1fix]
    rw [Glue.geometricForm_geometricRepresentation]
  rw [rho_split cs χ h2, mul_assoc, Glue.geometricRepresentation_mul_apply,
    Glue.geometricRepresentation_mul_apply, form_swap_invol cs _ hg, form_swap_invol cs _ hg, hgω, hgα, hL]
  simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    smul_eq_mul]
  ring

/-- if `B(α_tp, M ω_tq) = 0` then
`M ∈ W_(S - tp) L W_(S - tq)`.  Hand proof: with `ρ_j = s_tp e` and `Y = ρ_(j+1) L` as in `endpoint_identity`,
`B(α_tp, Y ω_tq) = 0`, so `s_tp` fixes `Y ω_tq` and `M ω_tq = e ρ_(j+1) L ω_tq`;  So `M = (e ρ_(j+1)) L v` with `v ∈ W_(S - tq)`. no
`IsFundamentalWeights` hypothesis.) -/
theorem endpoints_dcoset [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hN4 : StabOmega cs ω) {j k : ℕ} (h2 : j + 2 ≤ k) {tp : B}
    (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B)
    (hE : CoxeterMatrix.geometricForm M (simpleRoot tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0) :
    InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k) (rhoProd cs χ j k) := by
  obtain ⟨e, he, hρ⟩ := prod_split cs χ tp
  rw [htp] at hρ
  have hg1 := prod_mem_ne cs χ (colour_ne_succ χ htp)
  set x := e * χ.prod (decide ((j + 1) % 2 = 1)) * rhoProd cs χ (j + 2) k with hx
  have hM : rhoProd cs χ j k = cs.simple tp * x := by
    rw [rho_split cs χ h2, hρ, hx]
    simp only [mul_assoc]
  set y := CoxeterSystem.geometricRepresentation cs x (ω tq) with hy
  have hB : CoxeterMatrix.geometricForm M (simpleRoot tp) y = 0 := by
    rw [hM, Glue.geometricRepresentation_mul_apply, ← hy, Glue.geometricRepresentation_simple_apply] at hE
    simp only [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_simpleRoot_self] at hE
    linarith
  have hsy : CoxeterSystem.geometricRepresentation cs (cs.simple tp) y = y := by
    rw [Glue.geometricRepresentation_simple_apply, hB]
    simp
  have hfix : CoxeterSystem.geometricRepresentation cs (x⁻¹ * cs.simple tp * x) (ω tq) = ω tq := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, ← hy, hsy, hy,
      Glue.geometricRepresentation_inv_apply_apply]
  refine ⟨e * χ.prod (decide ((j + 1) % 2 = 1)), Subgroup.mul_mem _ he hg1, x⁻¹ * cs.simple tp * x,
    (hN4 tq _).mp hfix, ?_⟩
  rw [hM, hx]
  group

end Endpoints

end HXT87
