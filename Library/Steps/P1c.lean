/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1a
public import Library.Base044.Main
public import Library.Base049.MainOpt
public import Library.Base047.OptApi
public import Library.Base048.EdgeAux
public import Library.Base048.Levels
public import Library.Base048.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C

open F1 F16 FUSS PRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The bicolouring with the two colours exchanged: its black class (colour `true`) is the white class of `χ`. With
`J` = the class of colour `true`, `χ` gives the pair `(J, J') = (black, white)` and `swapC χ` the pair `(white, black)`. -/
def swapC {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

/-- the pairs `(f, v W_f̄)`, `f` a face of JV's
complex, `f̄ = (∏ f)⁻¹ c`, `v ∈ W`. -/
def cpfJV [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set (Finset (B →₀ ℝ) × Set W) :=
  {x | ∃ f ∈ F48.gammaJV χ, ∃ v : W,
    x = (f, coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))))}

/-- The right translate `C g := {y g : y ∈ C}` of a set `C ⊆ W` by `g ∈ W`. -/
def rtr (C : Set W) (g : W) : Set W := {z | ∃ y ∈ C, z = y * g}

open Classical in
/-- [1]'s map `S` on simplices: -/
noncomputable def sJV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (x : Finset (B →₀ ℝ) × Set W) : Finset (B →₀ ℝ) × Set W :=
  (x.1.image (F49.tauC χ true), rtr x.2 (F48.levProd χ x.1 0 * χ.prod false))

open Classical in
/-- [1]'s map `S R` on simplices: -/
noncomputable def srJV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (x : Finset (B →₀ ℝ) × Set W) : Finset (B →₀ ℝ) × Set W :=
  (x.1.image (F49.tauC χ false),
    rtr x.2 (((List.range (χ.order + 1)).map (F48.levProd χ x.1)).prod * χ.prod false))

open Classical in
/-- The map `F` of the text on the points `(b, y)`, for the pair `(J, J')` with `J` the class of colour `true` of `χ`:
`F(b, y) = (b, y)` if `b = -α_j` with `j ∈ J`, and `F(b, y) = (c_{J'} b, -y)` otherwise. -/
noncomputable def Fpt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : CPFVtx B) : CPFVtx B :=
  if ∃ j, χ.colour j = true ∧ z.root = -simpleRoot j then z
  else ⟨CoxeterSystem.geometricRepresentation cs (χ.prod false) z.root, -z.pt⟩

/-- The map `(b, y) ↦ (b, -y)` on points. -/
noncomputable def negV (z : CPFVtx B) : CPFVtx B := ⟨z.root, -z.pt⟩

open Classical in
/-- the map `(b, y) ↦ (b, -y)` is an isomorphism of `CPF(W)` for `(black, white)` onto `CPF(W)` for
`(white, black)`, and with it `Φ` carries [1]'s `S` to the map `F` for `(white, black)`. -/
def CARRY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
    ∃ Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B),
      (∀ f ∈ F48.gammaJV χ, ∀ v : W,
        Φ (f, coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) =
          f.image fun b => (⟨b, CoxeterSystem.geometricRepresentation cs v (xv χ b)⟩ : CPFVtx B)) ∧
      (∀ x ∈ cpfJV cs χ, srJV χ x ∈ cpfJV cs χ ∧ Φ (srJV χ x) = (Φ x).image (Fpt χ)) ∧
      Set.BijOn (fun s : Finset (CPFVtx B) => s.image negV) (↑(cpf cs χ) : Set (Finset (CPFVtx B)))
        (↑(cpf cs (swapC χ)) : Set (Finset (CPFVtx B))) ∧
      (∀ x ∈ cpfJV cs χ, sJV χ x ∈ cpfJV cs χ ∧
        (Φ (sJV χ x)).image negV = ((Φ x).image negV).image (Fpt (swapC χ)))

/-- The maps `F` of the text are the library's maps of `K(F, w)` on the vertices of `CPF(W)`:

Source. The fan paper, Remark 5.15: the formulas for S_1 and S_2 on the pairs (b, y).

Hand proof. Let F fix (b, y) if b = -alpha_j with j of the colour true, and let F(b, y) = (c_0' b, -y) otherwise, where c_0' is the product of the simple reflections of the colour false. The map S R of the library is the composite of
the rotation and the reflection S. On the vertices of CPF(W) both are given by cases on the label b: b is a negative simple root of one colour, of the other colour, or a positive root. In each case the two factors c_0, c_1 that occur twice cancel, because each of them is an
involution, and the result is F. For the exchanged colouring, with the map (b, y) -> (b, -y), the same cases give S.

Fidelity. Only the formulas are here. That the maps of the cited paper on pairs (face, coset) go to S_1 and S_2 is `CARRY` in this file and `SRCMAPS` in another module. The colour true is the class I_1 of the print, so F is S_2. -/
def FLIB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      (∀ v ∈ verts (cpf cs χ), Fpt χ v = SRx χ v) ∧
      (∀ v ∈ verts (cpf cs χ), Fpt (swapC χ) (negV v) = negV (Sx χ v))

def UNIT_P1C : Prop := CARRY ∧ FLIB

end P1C

namespace HXP1CAux

open F1 F16 FUSS PRINTBR HXPRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

section A

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem gm (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (a * b) v =
      F16.CoxeterSystem.geometricRepresentation cs a (F16.CoxeterSystem.geometricRepresentation cs b v) :=
  F16.Glue.geometricRepresentation_mul_apply cs a b v

theorem g1 (cs : CoxeterSystem M W) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F16.Glue.geometricRepresentation_one_apply cs v

theorem ginv (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs a⁻¹ (F16.CoxeterSystem.geometricRepresentation cs a v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply cs a v

theorem simple_apply (cs : CoxeterSystem M W) (k : B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) v) • simpleRoot k := by
  rw [← F48.RootApi.rootRefl_simpleRoot cs k, F48.RootApi.rootRefl_apply cs (F16.Glue.simpleRoot_mem_roots cs k)]

theorem simple_fix (cs : CoxeterSystem M W) {k : B} {v : B →₀ ℝ}
    (h : F16.CoxeterMatrix.geometricForm M (simpleRoot k) v = 0) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) v = v := by
  rw [simple_apply, h]; simp

theorem list_fix (cs : CoxeterSystem M W) (l : List W) (v : B →₀ ℝ)
    (h : ∀ t ∈ l, F16.CoxeterSystem.geometricRepresentation cs t v = v) :
    F16.CoxeterSystem.geometricRepresentation cs l.prod v = v := by
  induction l with
  | nil => simpa using g1 cs v
  | cons t l ih =>
    rw [List.prod_cons, gm, ih (fun t' ht' => h t' (by simp [ht'])), h t (by simp)]

theorem split_act (cs : CoxeterSystem M W) (l : List (B →₀ ℝ)) {b : B →₀ ℝ} (hb : b ∈ l) (hnd : l.Nodup)
    (u v : B →₀ ℝ)
    (hfix : ∀ a ∈ l, a ≠ b → F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a) u = u ∧
      F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a) v = v)
    (hbv : F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs b) u = v) :
    F16.CoxeterSystem.geometricRepresentation cs ((l.map (rootRefl cs)).prod) u = v := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
  have hnd2 : (b :: (s ++ t)).Nodup := (List.perm_middle.nodup_iff).1 hnd
  have hbst : b ∉ s ++ t := (List.nodup_cons.1 hnd2).1
  rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, gm, gm]
  have ht : F16.CoxeterSystem.geometricRepresentation cs (t.map (rootRefl cs)).prod u = u := by
    apply list_fix
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    exact (hfix a (by simp [ha]) (fun h => hbst (by simp [← h, ha]))).1
  rw [ht, hbv]
  apply list_fix
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  exact (hfix a (by simp [ha]) (fun h => hbst (by simp [← h, ha]))).2

theorem prod_sq (l : List W) (h1 : ∀ t ∈ l, t * t = 1) (h2 : l.Pairwise Commute) : l.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.pairwise_cons] at h2
    have hc : Commute t l.prod := Commute.list_prod_right _ _ h2.1
    have ih' := ih (fun t' ht' => h1 t' (by simp [ht'])) h2.2
    have ht := h1 t (by simp)
    rw [List.prod_cons]
    calc t * l.prod * (t * l.prod) = t * (l.prod * t) * l.prod := by simp only [mul_assoc]
      _ = t * (t * l.prod) * l.prod := by rw [hc.eq]
      _ = (t * t) * (l.prod * l.prod) := by simp only [mul_assoc]
      _ = 1 := by rw [ht, ih', one_mul]

end A

section B

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem comm_class [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {k : B} {e : Bool}
    (hk : χ.colour k = e) : Commute (cs.simple k) (χ.prod e) := by
  unfold Bicolouring.prod
  exact Finset.noncommProd_commute _ _ _ _ (fun i hi => χ.comm k i (hk.trans (Finset.mem_filter.1 hi).2.symm))

theorem swap_prod [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    (P1C.swapC χ).prod e = χ.prod (!e) := by
  unfold Bicolouring.prod
  apply Finset.noncommProd_congr
  · ext i; cases e <;> cases h : χ.colour i <;> simp [P1C.swapC, h]
  · intro _ _; rfl

theorem neg_simple_apply (j k : B) (h : j ≠ k) : (-simpleRoot j : B →₀ ℝ) k = 0 := by
  simp [simpleRoot, Finsupp.single_apply, h]

theorem neg_simple_self (j : B) : (-simpleRoot j : B →₀ ℝ) j = -1 := by
  simp [simpleRoot]

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- `B(α_k, x_a) = a_k / 2` for white `k`. -/
theorem form_white (a : B →₀ ℝ) {k : B} (hk : χ.colour k = false) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot k) (xv χ a) = a k / 2 :=
  (F44.Orth.orth cs χ a).1 k hk

/-- `B(α_k, c_○ x_a) = a_k / 2` for black `k`. -/
theorem form_black (a : B →₀ ℝ) {k : B} (hk : χ.colour k = true) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot k)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) = a k / 2 := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) (simpleRoot k),
    F47.OptApi.prod_prod_apply]
  exact (F44.Orth.orth cs χ a).2 k hk

/-- `x_{c_○ a} = -c_○ c x_a`. -/
theorem xv_cw (a : B →₀ ℝ) :
    xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)) := by
  have e : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a) := by
    rw [gm, F47.OptApi.prod_prod_apply]
  rw [e, F47.OptApi.xv_cb, F47.OptApi.xv_cox]

/-- A compatible label: `b_k = 0` if `-α_k` and `b ≠ -α_k` lie in one cluster face. -/
theorem coeff_zero {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) {k : B} (hk : -simpleRoot k ∈ f) {b : B →₀ ℝ}
    (hb : b ∈ f) (hne : b ≠ -simpleRoot k) : b k = 0 := by
  have hf' := (F16.CpfApi.mem_gammaC_iff χ f).1 hf
  exact (F49.C1Api.compat_neg_simple cs χ k b (hf'.1 hb)).1 (hf'.2 _ hk b hb (Ne.symm hne))

/-- Two distinct labels of one slice `A_s`, `s ≤ h + 1`, are orthogonal. -/
theorem lev_orth (hirr : IsIrreducible M) {s : ℕ} (hs : s ≤ χ.order + 1) {a b : B →₀ ℝ}
    (ha : a ∈ lev χ s) (hb : b ∈ lev χ s) (hab : a ≠ b) : F16.CoxeterMatrix.geometricForm M a b = 0 := by
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  have hs2 : s % 2 + 2 * (s / 2) = s := Nat.mod_add_div s 2
  rw [← hs2] at ha hb
  obtain ⟨a0, ha0, rfl⟩ := F48.Levels.exists_pow_of_mem_lev cs χ hL (s / 2) (by omega) ha
  obtain ⟨b0, hb0, rfl⟩ := F48.Levels.exists_pow_of_mem_lev cs χ hL (s / 2) (by omega) hb
  rw [F16.Glue.geometricForm_geometricRepresentation]
  exact F48.Levels.orth_of_mem_lev_small χ (by omega) ha0 hb0 (fun h => hab (by rw [h]))

/-- `f_(s)` is an involution for `s ≤ h + 1`. -/
theorem lp_sq (hirr : IsIrreducible M) (f : Finset (B →₀ ℝ)) {s : ℕ} (hs : s ≤ χ.order + 1) :
    F48.levProd χ f s * F48.levProd χ f s = 1 := by
  classical
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  unfold F48.levProd
  have hmem : ∀ a ∈ (f.filter (fun a => a ∈ lev χ s)).toList, a ∈ roots cs := by
    intro a ha
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    exact F48.RootApi.mem_roots_of_mem_aPos cs (F48.Levels.mem_aPos_of_mem_lev cs χ hL hs ha.2)
  apply prod_sq
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    exact F48.RootApi.rootRefl_mul_self cs (hmem a ha)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
    intro a b ha hb hab
    have ha' := ha; have hb' := hb
    rw [Finset.mem_toList, Finset.mem_filter] at ha' hb'
    exact F48.RootApi.commute_rootRefl_of_orthogonal cs (hmem a ha) (hmem b hb)
      (lev_orth cs χ hirr hs ha'.2 hb'.2 hab)

/-- `f_(0) f_(1) ⋯ f_(h) = (∏ f)⁻¹ f_(h+1)`. -/
theorem levUp_eq (hirr : IsIrreducible M) (f : Finset (B →₀ ℝ)) :
    ((List.range (χ.order + 1)).map (F48.levProd χ f)).prod =
      (F48.jvProd χ f)⁻¹ * F48.levProd χ f (χ.order + 1) := by
  unfold F48.jvProd
  rw [show List.range (χ.order + 2) = List.range (χ.order + 1) ++ [χ.order + 1] from List.range_succ,
    List.reverse_append, List.map_append, List.prod_append]
  simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, List.prod_inv_reverse, List.map_map, List.map_reverse,
    List.reverse_reverse]
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  simp only [Function.comp_apply]
  exact (inv_eq_of_mul_eq_one_right (lp_sq cs χ hirr f (by omega))).symm

theorem fbar_fix (hirr : IsIrreducible M) [DecidableEq B] {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) {b : B →₀ ℝ}
    (hb : b ∈ f) :
    F16.CoxeterSystem.geometricRepresentation cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) (xv χ b) =
      xv χ b := by
  have hspan := P1A.unitProof_P1A.2.1 B W M cs hirr χ f hf
  have hx : xv χ b ∈ fixSp cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.2 hb))
  exact mem_fix.1 hx

open Classical in
/-- The labels of `f` in the slice `A_(h+1) = -Π_●`. -/
theorem mem_top (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} {a : B →₀ ℝ} :
    a ∈ (f.filter (fun a => a ∈ lev χ (χ.order + 1))).toList ↔
      a ∈ f ∧ ∃ k, χ.colour k = true ∧ a = -simpleRoot k := by
  classical
  rw [Finset.mem_toList, Finset.mem_filter,
    (F44.top_levels cs χ (F44.OptApi.levelsL1_at cs hirr χ)).2]
  rfl

open Classical in
/-- The labels of `f` in the slice `A_0 = -Π_○`. -/
theorem mem_zero {f : Finset (B →₀ ℝ)} {a : B →₀ ℝ} :
    a ∈ (f.filter (fun a => a ∈ lev χ 0)).toList ↔ a ∈ f ∧ ∃ k, χ.colour k = false ∧ a = -simpleRoot k := by
  classical
  rw [Finset.mem_toList, Finset.mem_filter, F48.Levels.mem_lev_zero_iff]

/-- with `g = f_(0) ⋯ f_(h) c_○`, `g x_{SR b} = x_b` if
`b = -α_j`, `j` black, and `g x_{SR b} = -x_b` otherwise. -/
theorem lab_sr (hirr : IsIrreducible M) [DecidableEq B] {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) {b : B →₀ ℝ}
    (hb : b ∈ f) :
    F16.CoxeterSystem.geometricRepresentation cs
        (((List.range (χ.order + 1)).map (F48.levProd χ f)).prod * χ.prod false) (xv χ (F49.tauC χ false b)) =
      (if ∃ j, χ.colour j = true ∧ b = -simpleRoot j then (1 : ℝ) else -1) • xv χ b := by
  classical
  have hg : ((List.range (χ.order + 1)).map (F48.levProd χ f)).prod * χ.prod false =
      ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) *
        ((χ.prod true * χ.prod false)⁻¹ * (F48.levProd χ f (χ.order + 1) * χ.prod false)) := by
    rw [levUp_eq cs χ hirr f]; group
  rw [hg, gm cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)), gm cs (χ.prod true * χ.prod false)⁻¹,
    gm cs (F48.levProd χ f (χ.order + 1))]
  have hfix := fbar_fix cs χ hirr hf hb
  by_cases hB : ∃ j, χ.colour j = true ∧ b = -simpleRoot j
  · obtain ⟨j, hj, rfl⟩ := hB
    have ht : F49.tauC χ false (-simpleRoot j) = -simpleRoot j := by
      unfold F49.tauC; rw [if_pos ⟨j, by simp [hj], rfl⟩]
    rw [ht, if_pos ⟨j, hj, rfl⟩, one_smul]
    -- `c_○ x_b = x_b`
    have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot j)) =
        xv χ (-simpleRoot j) := by
      rw [F48.EdgeAux.prod_apply16]
      have : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = false),
          (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (-simpleRoot j))) • simpleRoot i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := (Finset.mem_filter.1 hi).2
        have hij : j ≠ i := fun h => by rw [h, hi'] at hj; exact Bool.false_ne_true hj
        rw [form_white cs χ _ hi', neg_simple_apply j i hij]; simp
      rw [this, sub_zero]
    have hfb' : ∀ k, χ.colour k = true →
        F16.CoxeterMatrix.geometricForm M (simpleRoot k) (xv χ (-simpleRoot j)) = (-simpleRoot j : B →₀ ℝ) k / 2 := by
      intro k hk
      have := form_black cs χ (-simpleRoot j) hk
      rwa [hw] at this
    rw [hw]
    have hlev : F16.CoxeterSystem.geometricRepresentation cs (F48.levProd χ f (χ.order + 1))
        (xv χ (-simpleRoot j)) = xv χ (-simpleRoot j) - (-simpleRoot j) := by
      unfold F48.levProd
      apply split_act cs _ ((mem_top cs χ hirr).2 ⟨hb, j, hj, rfl⟩) (Finset.nodup_toList _)
      · intro a ha hne
        obtain ⟨-, k, hk, rfl⟩ := (mem_top cs χ hirr).1 ha
        have hkj : k ≠ j := fun h => hne (by rw [h])
        rw [F47.OptApi.rootRefl_negSimple]
        have h1 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) (xv χ (-simpleRoot j)) =
            xv χ (-simpleRoot j) := simple_fix cs (by rw [hfb' k hk, neg_simple_apply j k (Ne.symm hkj)]; simp)
        have h2 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) (simpleRoot j) = simpleRoot j :=
          simple_fix cs (F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkj (hk.trans hj.symm))
        refine ⟨h1, ?_⟩
        rw [map_sub, h1, map_neg, h2]
      · rw [F47.OptApi.rootRefl_negSimple, simple_apply, hfb' j hj, neg_simple_self]
        simp only [sub_neg_eq_add]
        congr 1
        norm_num
    rw [hlev, ← F47.OptApi.cox_xv, ginv, hfix]
  · have ht : F49.tauC χ false b = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) b := by
      unfold F49.tauC
      rw [if_neg]
      rintro ⟨i, hi, he⟩
      exact hB ⟨i, by simpa using hi, he⟩
    rw [ht, if_neg hB, xv_cw, map_neg, F47.OptApi.prod_prod_apply, map_neg]
    have hlev : F16.CoxeterSystem.geometricRepresentation cs (F48.levProd χ f (χ.order + 1))
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) =
          F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) := by
      unfold F48.levProd
      apply list_fix
      intro t ht'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht'
      obtain ⟨haf, k, hk, rfl⟩ := (mem_top cs χ hirr).1 ha
      rw [F47.OptApi.rootRefl_negSimple, gm cs (χ.prod true) (χ.prod false), ← gm cs (cs.simple k),
        (comm_class cs χ hk).eq, gm cs (χ.prod true) (cs.simple k)]
      congr 1
      apply simple_fix
      rw [form_black cs χ b hk, coeff_zero cs χ hf haf hb (fun h => hB ⟨k, hk, h⟩)]
      simp
    rw [hlev, map_neg, ginv, map_neg, hfix, neg_one_smul]

/-- with `g = f_(0) c_○`, `g x_{S b} = x_b` if `b = -α_j`, `j` white, and `-x_b` otherwise. -/
theorem lab_s [DecidableEq B] {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) {b : B →₀ ℝ} (hb : b ∈ f) :
    F16.CoxeterSystem.geometricRepresentation cs (F48.levProd χ f 0 * χ.prod false) (xv χ (F49.tauC χ true b)) =
      (if ∃ j, χ.colour j = false ∧ b = -simpleRoot j then (1 : ℝ) else -1) • xv χ b := by
  classical
  rw [gm]
  by_cases hB : ∃ j, χ.colour j = false ∧ b = -simpleRoot j
  · obtain ⟨j, hj, rfl⟩ := hB
    have ht : F49.tauC χ true (-simpleRoot j) = -simpleRoot j := by
      unfold F49.tauC; rw [if_pos ⟨j, by simp [hj], rfl⟩]
    rw [ht, if_pos ⟨j, hj, rfl⟩, one_smul, F47.OptApi.cw_xv_negWhite cs χ hj]
    unfold F48.levProd
    apply split_act cs _ ((mem_zero cs χ).2 ⟨hb, j, hj, rfl⟩) (Finset.nodup_toList _)
    · intro a ha hne
      obtain ⟨-, k, hk, rfl⟩ := (mem_zero cs χ).1 ha
      have hkj : k ≠ j := fun h => hne (by rw [h])
      rw [F47.OptApi.rootRefl_negSimple]
      have h1 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple k) (xv χ (-simpleRoot j)) =
          xv χ (-simpleRoot j) := simple_fix cs (by rw [form_white cs χ _ hk, neg_simple_apply j k (Ne.symm hkj)]; simp)
      refine ⟨?_, h1⟩
      rw [← gm, (χ.comm k j (hk.trans hj.symm)).eq, gm, h1]
    · rw [F47.OptApi.rootRefl_negSimple, ← gm, CoxeterSystem.simple_mul_simple_self, g1]
  · have ht : F49.tauC χ true b = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) b := by
      unfold F49.tauC
      rw [if_neg]
      rintro ⟨i, hi, he⟩
      exact hB ⟨i, by simpa using hi, he⟩
    rw [ht, if_neg hB, F47.OptApi.xv_cb, map_neg, F47.OptApi.prod_prod_apply, map_neg, neg_one_smul]
    congr 1
    unfold F48.levProd
    apply list_fix
    intro t ht'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht'
    obtain ⟨haf, k, hk, rfl⟩ := (mem_zero cs χ).1 ha
    rw [F47.OptApi.rootRefl_negSimple]
    apply simple_fix
    rw [form_white cs χ b hk, coeff_zero cs χ hf haf hb (fun h => hB ⟨k, hk, h⟩)]
    simp

/-- `x_a` for the exchanged colouring: `x'_a = -c x_a`. -/
theorem xv_swap (a : B →₀ ℝ) :
    xv (P1C.swapC χ) a = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  rw [F47.OptApi.xv_eq_iff', swap_prod, swap_prod]
  simp only [Bool.not_true, Bool.not_false]
  rw [map_neg, ← gm, show χ.prod false * χ.prod true * (χ.prod true * χ.prod false) = 1 by
    rw [mul_assoc, ← mul_assoc (χ.prod true), F47.OptApi.prod_mul_self', one_mul, F47.OptApi.prod_mul_self'], g1,
    sub_neg_eq_add, neg_add_eq_sub]
  exact F47.OptApi.xv_sub' cs χ a

/-- The cluster complex does not depend on the colouring's order. -/
theorem gamma_swap : gammaC (P1C.swapC χ) = gammaC χ := by
  classical
  unfold gammaC
  apply Finset.filter_congr
  intro f hf
  rw [Finset.mem_powerset] at hf
  constructor
  · intro h a ha b hb hab
    exact (F49.compat_swap cs χ (P1C.swapC χ) (fun i => rfl) a (hf ha) b (hf hb)).1 (h a ha b hb hab)
  · intro h a ha b hb hab
    exact (F49.compat_swap cs χ (P1C.swapC χ) (fun i => rfl) a (hf ha) b (hf hb)).2 (h a ha b hb hab)

open Classical in
theorem mem_sr (x : Finset (B →₀ ℝ) × Set W) (b' : B →₀ ℝ) :
    b' ∈ (P1C.srJV χ x).1 ↔ ∃ b ∈ x.1, F49.tauC χ false b = b' := by
  show b' ∈ x.1.image _ ↔ _
  exact Finset.mem_image

open Classical in
theorem mem_s (x : Finset (B →₀ ℝ) × Set W) (b' : B →₀ ℝ) :
    b' ∈ (P1C.sJV χ x).1 ↔ ∃ b ∈ x.1, F49.tauC χ true b = b' := by
  show b' ∈ x.1.image _ ↔ _
  exact Finset.mem_image

open Classical in
theorem sr_gamma (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (C : Set W) :
    (P1C.srJV χ (f, C)).1 ∈ gammaC χ := by
  have h := F44.JvSR.srphi_gammaC cs hirr χ f hf
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1
  convert h using 1
  show f.image (F49.tauC χ false) = _
  apply Finset.image_congr
  intro a ha
  exact ((F49.BaseApi.tau_eq16 cs χ).2.2.1 a (hsub (Finset.mem_coe.1 ha))).symm

open Classical in
theorem s_gamma (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (C : Set W) :
    (P1C.sJV χ (f, C)).1 ∈ gammaC χ := by
  have h := F44.JvS.sphi_gammaC cs hirr χ f hf
  convert h using 1
  show f.image (F49.tauC χ true) = _
  apply Finset.image_congr
  intro a _
  exact ((F49.BaseApi.tau_eq16 cs χ).1 a).symm

theorem negV_inj : Function.Injective (P1C.negV : CPFVtx B → CPFVtx B) := by
  intro z w h
  cases z; cases w
  simp only [P1C.negV, CPFVtx.mk.injEq, neg_inj] at h
  rw [h.1, h.2]

end B

open Classical in
theorem carry : P1C.CARRY := by
  intro B W _ _ M _ _ cs hirr χ
  classical
  have hfC : ∀ f ∈ F48.gammaJV χ, f ∈ gammaC χ := fun f hf => by
    rw [← P1A.unitProof_P1A.1 B W M cs hirr χ]; exact hf
  have hCf : ∀ f ∈ gammaC χ, f ∈ F48.gammaJV χ := fun f hf => by
    rw [P1A.unitProof_P1A.1 B W M cs hirr χ]; exact hf
  have hnc : ∀ f ∈ F48.gammaJV χ, ∀ u : W,
      u ∈ ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) ↔ ∀ b ∈ f, sg cs u (xv χ b) = xv χ b := by
    intro f hf u
    have hspan := P1A.unitProof_P1A.2.1 B W M cs hirr χ f (hfC f hf)
    show fixSp cs _ ≤ fixSp cs u ↔ _
    rw [hspan, Submodule.span_le]
    constructor
    · intro h b hb
      exact mem_fix.1 (SetLike.mem_coe.1 (h (Set.mem_image_of_mem (xv χ) (Finset.mem_coe.2 hb))))
    · rintro h _ ⟨b, hb, rfl⟩
      exact SetLike.mem_coe.2 (mem_fix.2 (h b (Finset.mem_coe.1 hb)))
  let Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B) := fun x =>
    x.1.image fun b => (⟨b, CoxeterSystem.geometricRepresentation cs (rep x.2) (xv χ b)⟩ : CPFVtx B)
  have hform : ∀ f ∈ F48.gammaJV χ, ∀ v : W,
      Φ (f, coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) =
        f.image fun b => (⟨b, CoxeterSystem.geometricRepresentation cs v (xv χ b)⟩ : CPFVtx B) := by
    intro f hf v
    have hrep : rep (coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) ∈
        coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))) :=
      @Classical.epsilon_spec W (· ∈ coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))))
        ⟨v, self_mem_coset v (one_mem_ncPar cs _)⟩
    obtain ⟨y, hy, hyw⟩ := hrep
    have hfix := (hnc f hf y).1 hy
    apply Finset.image_congr
    intro b hb
    show (⟨b, CoxeterSystem.geometricRepresentation cs
        (rep (coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))))) (xv χ b)⟩ : CPFVtx B) =
      ⟨b, CoxeterSystem.geometricRepresentation cs v (xv χ b)⟩
    rw [hyw, gm, hfix b hb]
  -- the coset step: `C g` is the coset of `v g` for the image face, when `g x_{τ b} = ± x_b`
  have hcos : ∀ f ∈ F48.gammaJV χ, ∀ f' ∈ F48.gammaJV χ, ∀ (τ : (B →₀ ℝ) → (B →₀ ℝ)),
      (∀ b', b' ∈ f' ↔ ∃ b ∈ f, τ b = b') →
      ∀ (g : W) (e : (B →₀ ℝ) → ℝ), (∀ b ∈ f, e b ≠ 0) →
      (∀ b ∈ f, CoxeterSystem.geometricRepresentation cs g (xv χ (τ b)) = e b • xv χ b) → ∀ v : W,
      P1C.rtr (coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) g =
        coset (v * g) (ncPar cs ((F48.jvProd χ f')⁻¹ * (χ.prod true * χ.prod false))) := by
    intro f hf f' hf' τ hmem g e he hlab v
    have hlin : ∀ (w : W) (y : B →₀ ℝ) (r : ℝ), r ≠ 0 →
        (CoxeterSystem.geometricRepresentation cs w (r • y) = r • y ↔
          CoxeterSystem.geometricRepresentation cs w y = y) := by
      intro w y r hr
      rw [map_smul]
      exact ⟨fun h => smul_right_injective (B →₀ ℝ) hr h, fun h => by rw [h]⟩
    have hconj : ∀ (u : W) (y : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (g * u * g⁻¹)
        (CoxeterSystem.geometricRepresentation cs g y) =
          CoxeterSystem.geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs u y) := by
      intro u y; rw [gm, gm, ginv]
    have hinj : ∀ y z : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs g y =
        CoxeterSystem.geometricRepresentation cs g z ↔ y = z := by
      intro y z
      exact ⟨fun h => by simpa [ginv] using congrArg (CoxeterSystem.geometricRepresentation cs g⁻¹) h,
        fun h => by rw [h]⟩
    have key : ∀ u : W, u ∈ ncPar cs ((F48.jvProd χ f')⁻¹ * (χ.prod true * χ.prod false)) ↔
        g * u * g⁻¹ ∈ ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) := by
      intro u
      rw [hnc f' hf', hnc f hf]
      constructor
      · intro h b hb
        have h1 := h (τ b) ((hmem _).2 ⟨b, hb, rfl⟩)
        rw [← hinj, ← hconj, hlab b hb] at h1
        exact (hlin _ _ _ (he b hb)).1 h1
      · intro h b' hb'
        obtain ⟨b, hb, rfl⟩ := (hmem b').1 hb'
        rw [← hinj, ← hconj, hlab b hb]
        exact (hlin _ _ _ (he b hb)).2 (h b hb)
    ext z
    constructor
    · rintro ⟨y, ⟨y', hy', rfl⟩, rfl⟩
      refine ⟨g⁻¹ * y' * g, (key _).2 ?_, by group⟩
      have : g * (g⁻¹ * y' * g) * g⁻¹ = y' := by group
      rw [this]; exact hy'
    · rintro ⟨u, hu, rfl⟩
      exact ⟨v * (g * u * g⁻¹), ⟨g * u * g⁻¹, (key u).1 hu, rfl⟩, by group⟩
  have himg : ∀ (f f' : Finset (B →₀ ℝ)) (τ : (B →₀ ℝ) → (B →₀ ℝ)), (∀ b', b' ∈ f' ↔ ∃ b ∈ f, τ b = b') →
      ∀ (P : (B →₀ ℝ) → (B →₀ ℝ)) (Q : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)),
      s = f.image (fun b => (⟨b, P b⟩ : CPFVtx B)) →
      ∀ (P' : (B →₀ ℝ) → (B →₀ ℝ)), (∀ b ∈ f, (⟨τ b, P' (τ b)⟩ : CPFVtx B) = Q ⟨b, P b⟩) →
      (f'.image fun b' => (⟨b', P' b'⟩ : CPFVtx B)) = s.image Q := by
    intro f f' τ hmem P Q s hs P' hpt
    subst hs
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨b, hb, rfl⟩ := (hmem b').1 hb'
      exact ⟨⟨b, P b⟩, ⟨b, hb, rfl⟩, (hpt b hb).symm⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨τ b, (hmem _).2 ⟨b, hb, rfl⟩, hpt b hb⟩
  have hsw : ∀ b : B →₀ ℝ, (∃ j, (P1C.swapC χ).colour j = true ∧ b = -simpleRoot j) ↔
      (∃ j, χ.colour j = false ∧ b = -simpleRoot j) := by
    intro b; simp [P1C.swapC]
  refine ⟨Φ, hform, ?_, ?_, ?_⟩
  · -- `S R`
    rintro _ ⟨f, hf, v, rfl⟩
    have hfC' := hfC f hf
    set C := coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))) with hC
    have hf' : (P1C.srJV χ (f, C)).1 ∈ F48.gammaJV χ := hCf _ (sr_gamma cs χ hirr hfC' C)
    have hmem := mem_sr cs χ (f, C)
    have hcs := hcos f hf _ hf' (F49.tauC χ false) hmem
      (((List.range (χ.order + 1)).map (F48.levProd χ f)).prod * χ.prod false)
      (fun b => if ∃ j, χ.colour j = true ∧ b = -simpleRoot j then (1 : ℝ) else -1)
      (fun b _ => by split_ifs <;> norm_num) (fun b hb => lab_sr cs χ hirr hfC' hb) v
    have hsr : P1C.srJV χ (f, C) = ((P1C.srJV χ (f, C)).1,
        coset (v * (((List.range (χ.order + 1)).map (F48.levProd χ f)).prod * χ.prod false))
          (ncPar cs ((F48.jvProd χ (P1C.srJV χ (f, C)).1)⁻¹ * (χ.prod true * χ.prod false)))) := by
      rw [← hcs]; rfl
    rw [hsr]
    refine ⟨⟨_, hf', _, rfl⟩, ?_⟩
    rw [hform _ hf']
    apply himg f _ (F49.tauC χ false) hmem _ _ _ (hform f hf v)
    intro b hb
    rw [gm, lab_sr cs χ hirr hfC' hb]
    unfold P1C.Fpt
    by_cases hB : ∃ j, χ.colour j = true ∧ b = -simpleRoot j
    · have ht : F49.tauC χ false b = b := by
        unfold F49.tauC; obtain ⟨j, hj, e⟩ := hB; rw [if_pos ⟨j, by simp [hj], e⟩]
      simp only [hB, if_true, one_smul, ht]
    · have ht : F49.tauC χ false b = CoxeterSystem.geometricRepresentation cs (χ.prod false) b := by
        unfold F49.tauC; rw [if_neg]; rintro ⟨i, hi, e⟩; exact hB ⟨i, by simpa using hi, e⟩
      simp only [hB, if_false, neg_one_smul, map_neg, ht]
  · -- `(b, y) ↦ (b, -y)` is an isomorphism of the two versions of `CPF(W)`
    refine ⟨?_, fun s _ t _ h => Finset.image_injective negV_inj h, ?_⟩
    · intro s hs
      rw [Finset.mem_coe] at hs ⊢
      unfold cpf at hs ⊢
      obtain ⟨⟨g, u⟩, hgu, rfl⟩ := Finset.mem_image.1 hs
      refine Finset.mem_image.2 ⟨(g, u * (χ.prod true * χ.prod false)⁻¹), Finset.mem_product.2
        ⟨by rw [gamma_swap cs χ]; exact (Finset.mem_product.1 hgu).1, @Finset.mem_univ W (Fintype.ofFinite W) _⟩, ?_⟩
      dsimp only
      rw [Finset.image_image]
      apply Finset.image_congr
      intro a _
      simp only [Function.comp_apply, P1C.negV]
      rw [xv_swap, map_neg, gm, ginv]
    · intro t ht
      rw [Finset.mem_coe] at ht
      unfold cpf at ht
      obtain ⟨⟨g, u⟩, hgu, rfl⟩ := Finset.mem_image.1 ht
      refine ⟨g.image fun a => (⟨a, CoxeterSystem.geometricRepresentation cs (u * (χ.prod true * χ.prod false))
        (xv χ a)⟩ : CPFVtx B), ?_, ?_⟩
      · rw [Finset.mem_coe]
        unfold cpf
        exact Finset.mem_image.2 ⟨(g, u * (χ.prod true * χ.prod false)), Finset.mem_product.2
          ⟨by rw [← gamma_swap cs χ]; exact (Finset.mem_product.1 hgu).1, @Finset.mem_univ W (Fintype.ofFinite W) _⟩, rfl⟩
      · dsimp only
        rw [Finset.image_image]
        apply Finset.image_congr
        intro a _
        simp only [Function.comp_apply, P1C.negV]
        rw [xv_swap, map_neg, gm]
  · -- `S`
    rintro _ ⟨f, hf, v, rfl⟩
    have hfC' := hfC f hf
    set C := coset v (ncPar cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))) with hC
    have hf' : (P1C.sJV χ (f, C)).1 ∈ F48.gammaJV χ := hCf _ (s_gamma cs χ hirr hfC' C)
    have hmem := mem_s cs χ (f, C)
    have hcs := hcos f hf _ hf' (F49.tauC χ true) hmem (F48.levProd χ f 0 * χ.prod false)
      (fun b => if ∃ j, χ.colour j = false ∧ b = -simpleRoot j then (1 : ℝ) else -1)
      (fun b _ => by split_ifs <;> norm_num) (fun b hb => lab_s cs χ hfC' hb) v
    have hs : P1C.sJV χ (f, C) = ((P1C.sJV χ (f, C)).1,
        coset (v * (F48.levProd χ f 0 * χ.prod false))
          (ncPar cs ((F48.jvProd χ (P1C.sJV χ (f, C)).1)⁻¹ * (χ.prod true * χ.prod false)))) := by
      rw [← hcs]; rfl
    rw [hs]
    refine ⟨⟨_, hf', _, rfl⟩, ?_⟩
    rw [hform _ hf', hform f hf v, Finset.image_image, Finset.image_image]
    apply himg f _ (F49.tauC χ true) hmem _ _ _ rfl
    intro b hb
    simp only [Function.comp_apply]
    rw [gm, lab_s cs χ hfC' hb]
    unfold P1C.Fpt P1C.negV
    by_cases hB : ∃ j, χ.colour j = false ∧ b = -simpleRoot j
    · have ht : F49.tauC χ true b = b := by
        unfold F49.tauC; obtain ⟨j, hj, e⟩ := hB; rw [if_pos ⟨j, by simp [hj], e⟩]
      simp only [hB, (hsw b).2 hB, if_true, one_smul, ht]
    · have ht : F49.tauC χ true b = CoxeterSystem.geometricRepresentation cs (χ.prod true) b := by
        unfold F49.tauC; rw [if_neg]; rintro ⟨i, hi, e⟩; exact hB ⟨i, by simpa using hi, e⟩
      have hB' : ¬∃ j, (P1C.swapC χ).colour j = true ∧ b = -simpleRoot j := fun h => hB ((hsw b).1 h)
      simp only [hB, hB', if_false, neg_one_smul, map_neg, neg_neg, ht, swap_prod, Bool.not_false]

theorem flib : P1C.FLIB := by
  intro B W _ _ M _ _ cs hirr χ
  classical
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have ha : v.root ∈ aPos cs := ((F47.OptApi.mem_verts_iff cs χ v).1 hv).1
    rw [(F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) v hv).2, (F49.BaseApi.tau_eq16 cs χ).2.2.1 _ ha]
    unfold P1C.Fpt F49.tauC
    by_cases hB : ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j
    · have hB2 : ∃ i, χ.colour i ≠ false ∧ v.root = -simpleRoot i := by
        obtain ⟨j, hj, e⟩ := hB; exact ⟨j, by simp [hj], e⟩
      simp only [hB, hB2, if_true]
    · have hB2 : ¬∃ i, χ.colour i ≠ false ∧ v.root = -simpleRoot i := by
        rintro ⟨i, hi, e⟩; exact hB ⟨i, by simpa using hi, e⟩
      simp only [hB, hB2, if_false]
  · rw [F44.sx_eq cs χ v hv, (F49.BaseApi.tau_eq16 cs χ).1]
    unfold P1C.Fpt P1C.negV F49.tauC
    have hsw : (∃ j, (P1C.swapC χ).colour j = true ∧ v.root = -simpleRoot j) ↔
        (∃ j, χ.colour j = false ∧ v.root = -simpleRoot j) := by simp [P1C.swapC]
    by_cases hB : ∃ j, χ.colour j = false ∧ v.root = -simpleRoot j
    · have hB2 : ∃ i, χ.colour i ≠ true ∧ v.root = -simpleRoot i := by
        obtain ⟨j, hj, e⟩ := hB; exact ⟨j, by simp [hj], e⟩
      simp only [hB, hsw.2 hB, hB2, if_true]
    · have hB2 : ¬∃ i, χ.colour i ≠ true ∧ v.root = -simpleRoot i := by
        rintro ⟨i, hi, e⟩; exact hB ⟨i, by simpa using hi, e⟩
      have hB' : ¬∃ j, (P1C.swapC χ).colour j = true ∧ v.root = -simpleRoot j := fun h => hB (hsw.1 h)
      simp only [hB, hB', hB2, if_false, neg_neg, swap_prod, Bool.not_false]

end HXP1CAux

theorem P1C.unitProof_P1C : P1C.UNIT_P1C := ⟨HXP1CAux.carry, HXP1CAux.flib⟩
