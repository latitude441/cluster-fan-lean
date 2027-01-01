/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Hxfussb
public import Library.Steps.Carter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSLIFT

open F16 FUSS PRINTBR

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the labels that `R` sends to `c(α)^1`, `c = c_• c_◦`. These are the labels in the blocks
`Π^(0), ..., Π^(h-1)`: not a positive root of a colour below `m`, not a root of `Π_◦` (colour `false`), not the negative of a root of `Π_•` (colour `true`). -/
def Turns {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : Prop :=
  ¬ (a.1 ∈ positiveRoots cs ∧ a.2 < m) ∧ ¬ (∃ i, χ.colour i = false ∧ a.1 = simpleRoot i) ∧ ¬ (∃ i, χ.colour i = true ∧ a.1 = -simpleRoot i)

open Classical in
/-- The factor `κ_f` of a face `f = {a}` with one label: the reflection `t_a` if `a` is in one of the blocks `Π^(0), ..., Π^(h-1)`, and `1` if not. -/
noncomputable def kap {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : W :=
  if Turns χ m a then rootRefl cs a.1 else 1

/-- The subgroup `W_f` for `f = {a}`: the elements that fix the fixed space of `(∏ f)⁻¹ c = t_a⁻¹ c`. -/
noncomputable def par [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ) : Set W :=
  ncPar cs ((rootRefl cs a.1)⁻¹ * coxC χ)

def verts [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : Set (((B →₀ ℝ) × ℕ) × Set W) :=
  {v | ∃ a ∈ labelsM cs m, ∃ w : W, v = (a, coset w (par χ a))}

/-- `(a, C) ↦ (R a, C κ_a)`. -/
noncomputable def Rhat [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : ((B →₀ ℝ) × ℕ) × Set W) : ((B →₀ ℝ) × ℕ) × Set W :=
  (rotM χ m v.1, {x | ∃ y ∈ v.2, x = y * kap χ m v.1})

/-- The action of `W`: left multiplication on the coset. -/
def act {B : Type} (u : W) (v : ((B →₀ ℝ) × ℕ) × Set W) : ((B →₀ ℝ) × ℕ) × Set W := (v.1, coset u v.2)

/-- The face `(f, w W_f)` of `CPF^(m)(W)` as its set of vertices `{(a, w W_a) : a ∈ f}`. -/
noncomputable def vface [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (w : W) : Set (((B →₀ ℝ) × ℕ) × Set W) :=
  (fun a => (a, coset w (par χ a))) '' (f : Set ((B →₀ ℝ) × ℕ))

/-- `q a = i` for `a ∈ Π^(i)`, `0 ≤ i ≤ mh + 1`. The blocks are described by `Π^(0) = -Π_◦`,
`Π^(mh+1) = -Π_•` and `R(Π^(i)) = Π^(i-h)`, the index modulo `mh + 2`. As a power of `R` carries every label to a negative simple root, this fixes `q` on the labels. -/
def IsBlock [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (q : (B →₀ ℝ) × ℕ → ℕ) : Prop :=
  (∀ i, χ.colour i = false → q (-simpleRoot i, 1) = 0) ∧ (∀ i, χ.colour i = true → q (-simpleRoot i, 1) = m * χ.order + 1) ∧
    ∀ a ∈ labelsM cs m, q a < m * χ.order + 2 ∧ q (rotM χ m a) + χ.order ≡ q a [MOD m * χ.order + 2]

end Defs

/-- **The order of the lift is `mh + 2`**, for every finite irreducible Coxeter system, every colouring and every `m ≥ 1`: (1) `R-hat` maps vertices to vertices and commutes with `W`;
(2) a power `R-hat^k` fixes a vertex if and only if `mh + 2` divides `k` (so every orbit on the vertices has `mh + 2` elements); (3) `R-hat^k` fixes every face with one label if and
only if `mh + 2` divides `k`. -/
def ORDER : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ v ∈ verts χ m, Rhat χ m v ∈ verts χ m ∧ ∀ u : W, Rhat χ m (act u v) = act u (Rhat χ m v)) ∧
      (∀ v ∈ verts χ m, ∀ k : ℕ, (Rhat χ m)^[k] v = v ↔ m * χ.order + 2 ∣ k) ∧
      (∀ k : ℕ, (∀ v ∈ verts χ m, (Rhat χ m)^[k] v = v) ↔ m * χ.order + 2 ∣ k)

/-- **`R-hat` is the map of formula (39) on all faces.** (1) The block number exists, and two block numbers agree on the labels. so `w W_f` and the set of vertices `{(a, w W_a) : a ∈ f}` determine each other.
(3) `R f` is a face, and `R-hat (f, w W_f) = (R f, w κ_f W_(R f))`, where `κ_f` is the product of the reflections of the labels of `f` in the blocks `0, ..., h - 1`, in increasing order of the
blocks (any order inside a block). So `R-hat` is a simplicial map. (4) `R-hat^k` fixes every face if and only if `mh + 2` divides `k`. -/
def FACE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ((∃ q, IsBlock χ m q) ∧ ∀ q q', IsBlock χ m q → IsBlock χ m q' → ∀ a ∈ labelsM cs m, q a = q' a) ∧
      (∀ f ∈ gammaM χ m, ∀ p ∈ prodF cs χ f, ncPar cs (p⁻¹ * coxC χ) = {w | ∀ a ∈ f, w ∈ par χ a}) ∧
      (∀ q, IsBlock χ m q → ∀ f ∈ gammaM χ m, ∃ g ∈ gammaM χ m, (∀ b, b ∈ g ↔ ∃ a ∈ f, b = rotM χ m a) ∧
        ∀ l : List ((B →₀ ℝ) × ℕ), l.Nodup → (∀ a, a ∈ l ↔ a ∈ f ∧ q a < χ.order) → l.Pairwise (fun a b => q a ≤ q b) →
          ∀ w : W, Rhat χ m '' vface χ f w = vface χ g (w * (l.map fun a => rootRefl cs a.1).prod)) ∧
      (∀ k : ℕ, (∀ f ∈ gammaM χ m, ∀ w : W, (Rhat χ m)^[k] '' vface χ f w = vface χ f w) ↔ m * χ.order + 2 ∣ k)

def UNIT_FUSSLIFT : Prop := ORDER ∧ FACE

end FUSSLIFT

namespace HXLIFT

open F1 F16 F18 HXRF DIMC F16.Glue FUSS PRINTBR HXFUSS
open FUSSLIFT (Turns par verts vface Rhat IsBlock)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

variable (Q : CoxFactor) (m : ℕ)

local notation "Lb" => ((Q.B →₀ ℝ) × ℕ)

/-- the vector of a root -/
noncomputable abbrev X (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := F16.xv Q.chi a
noncomputable abbrev cc : Q.G := coxC Q.chi

theorem x_eq (a : Q.B →₀ ℝ) : X Q a - grp Q (cc Q) (X Q a) = a := HXPRINTBR.xv_eq Q.cs Q.chi a

theorem x_uniq {a y : Q.B →₀ ℝ} (h : y - grp Q (cc Q) y = a) : y = X Q a := by
  apply (F16.one_sub_cox_bijective Q.cs Q.chi).1.1
  exact h.trans (x_eq Q a).symm

theorem x_smul (r : ℝ) (a : Q.B →₀ ℝ) : X Q (r • a) = r • X Q a := by
  refine (x_uniq Q ?_).symm
  rw [map_smul, ← smul_sub, x_eq]

theorem x_neg (a : Q.B →₀ ℝ) : X Q (-a) = -X Q a := by
  have := x_smul Q (-1) a; simpa using this

theorem x_c (a : Q.B →₀ ℝ) : X Q (grp Q (cc Q) a) = grp Q (cc Q) (X Q a) := by
  refine (x_uniq Q ?_).symm
  rw [← map_sub, x_eq]

theorem c_gam (a : Q.B →₀ ℝ) : grp Q (cc Q) a = gam Q true a := U09b2Aux.group_mul Q _ _ a

theorem root_self {a : Q.B →₀ ℝ} (ha : a ∈ roots Q.cs) : bf Q a a = 1 := by
  obtain ⟨w, i, rfl⟩ := ha
  exact (bf_grp Q w _ _).trans (geometricForm_simpleRoot_self _)

theorem two_bf {a : Q.B →₀ ℝ} (ha : a ∈ roots Q.cs) : 2 * bf Q a (X Q a) = 1 := by
  have h1 := bf_grp Q (cc Q) (X Q a) (X Q a)
  have h2 : grp Q (cc Q) (X Q a) = X Q a + -a := by
    have := x_eq Q a
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]; exact this.symm
  rw [h2, bf_add, bf_neg, bf_comm Q _ (X Q a), bf_add, bf_neg, bf_comm Q (_ + _) a, bf_add, bf_neg, root_self Q ha, bf_comm Q (X Q a) a] at h1
  linarith

theorem refl_x {a : Q.B →₀ ℝ} (ha : a ∈ roots Q.cs) : grp Q (rootRefl Q.cs a) (X Q a) = grp Q (cc Q) (X Q a) := by
  have h := F44.Vert.rootRefl_apply Q.cs ha (X Q a)
  have h2 : (2 * CoxeterMatrix.geometricForm Q.M a (X Q a)) = 1 := two_bf Q ha
  rw [h2, one_smul] at h
  refine h.trans ?_
  have := x_eq Q a
  exact sub_eq_iff_eq_add.2 (by rw [← sub_eq_iff_eq_add']; exact this)

theorem par_iff {a : Lb} (ha : a.1 ∈ roots Q.cs) (u : Q.G) : u ∈ par Q.chi a ↔ grp Q u (X Q a.1) = X Q a.1 := by
  have hfix : grp Q ((rootRefl Q.cs a.1)⁻¹ * coxC Q.chi) (X Q a.1) = X Q a.1 := by
    rw [HXFUSS.grp_mul, ← refl_x Q ha, ← HXFUSS.grp_mul, inv_mul_cancel]
    exact HXPRINTBR.sg_one Q.cs _
  constructor
  · intro h
    exact HXPRINTBR.mem_fix.1 (h (HXPRINTBR.mem_fix.2 hfix))
  · intro h v hv
    have hv' : grp Q ((rootRefl Q.cs a.1)⁻¹ * coxC Q.chi) v = v := HXPRINTBR.mem_fix.1 hv
    rw [HXFUSS.grp_mul] at hv'
    have h1 : grp Q (cc Q) v = grp Q (rootRefl Q.cs a.1) v := by
      conv_rhs => rw [← hv', ← HXFUSS.grp_mul, mul_inv_cancel]
      exact (HXPRINTBR.sg_one Q.cs _).symm
    have h2 := F44.Vert.rootRefl_apply Q.cs ha v
    have h3 : v = X Q ((2 * CoxeterMatrix.geometricForm Q.M a.1 v) • a.1) := by
      apply x_uniq
      rw [h1]
      refine (congrArg (v - ·) h2).trans ?_
      abel
    apply HXPRINTBR.mem_fix.2
    show grp Q u v = v
    rw [h3, x_smul, map_smul, h]

theorem coset_mem {a : Lb} (ha : a.1 ∈ roots Q.cs) (w u : Q.G) : u ∈ coset w (par Q.chi a) ↔ grp Q u (X Q a.1) = grp Q w (X Q a.1) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [HXFUSS.grp_mul, (par_iff Q ha y).1 hy]
  · intro h
    refine ⟨w⁻¹ * u, (par_iff Q ha _).2 ?_, by group⟩
    rw [HXFUSS.grp_mul, h, ← HXFUSS.grp_mul, inv_mul_cancel]
    exact HXPRINTBR.sg_one Q.cs _

theorem coset_eq {a : Lb} (ha : a.1 ∈ roots Q.cs) (w w' : Q.G) :
    coset w (par Q.chi a) = coset w' (par Q.chi a) ↔ grp Q w (X Q a.1) = grp Q w' (X Q a.1) := by
  constructor
  · intro h
    exact (coset_mem Q ha w' w).1 (h ▸ (coset_mem Q ha w w).2 rfl)
  · intro h
    ext u
    rw [coset_mem Q ha, coset_mem Q ha, h]

/-- the position of a label -/
noncomputable def P (a : Lb) : ℕ := pos Q true (code Q m a)
/-- the signed slice of a position -/
def S (h p : ℕ) : ℕ := if p = 0 then 0 else if p = m * h + 1 then h + 1 else (p - 1) % h + 1

theorem S_mid {h s c : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ h) (hc : 1 ≤ c) (hc2 : c ≤ m) : S m h (s + (c - 1) * h) = s := by
  unfold S
  have hle : (c - 1) * h + h ≤ m * h := by
    calc (c - 1) * h + h = (c - 1 + 1) * h := by ring
      _ ≤ m * h := Nat.mul_le_mul_right _ (by omega)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have : s + (c - 1) * h - 1 = (s - 1) + (c - 1) * h := by omega
  rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem lab_root {a : Lb} (ha : a ∈ labelsM Q.cs m) : a.1 ∈ roots Q.cs := by
  classical
  unfold labelsM at ha
  rw [Finset.mem_filter, Finset.mem_product, mem_aPos] at ha
  rcases ha.1.1 with h | ⟨i, hi⟩
  · exact h.1
  · rw [hi]
    refine ⟨rootRefl Q.cs (simpleRoot i), i, ?_⟩
    have h := F44.Vert.rootRefl_apply Q.cs (simple_pos Q i).1 (simpleRoot i)
    have h1 : CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i) = 1 := geometricForm_simpleRoot_self _
    refine h.trans ?_
    rw [h1, mul_one, two_smul]; abel

theorem P_pos {a : Lb} (hp : IsPosRoot Q a.1) (h1 : 1 ≤ a.2) (h2 : a.2 ≤ m) : P Q m a = slc Q true a.1 + (a.2 - 1) * hh Q := by
  unfold P
  rw [cod_code Q m (Or.inl ⟨hp, h1, h2, rfl⟩)]
  exact ite_eq_right (by omega)

theorem P_blk {i : Q.B} (hi : Q.chi.colour i = true) : P Q m (-simpleRoot i, 1) = 0 := by
  unfold P
  rw [cod_code Q m (Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩))]
  exact ite_eq_left rfl

theorem P_wht {j : Q.B} (hj : Q.chi.colour j ≠ true) : P Q m (-simpleRoot j, 1) = m * hh Q + 1 := by
  unfold P
  rw [cod_code Q m (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))]
  unfold pos
  rw [ite_eq_right (by simp), slc_fst Q hj]
  simp [add_comm]

theorem neg_simple_not {i : Q.B} : ¬ (-simpleRoot i : Q.B →₀ ℝ) ∈ positiveRoots Q.cs := neg_not_pos Q i

theorem refl_sq {a : Q.B →₀ ℝ} (ha : a ∈ roots Q.cs) : rootRefl Q.cs a * rootRefl Q.cs a = 1 := by
  obtain ⟨u, i, hi⟩ := ha
  have hex : ∃ t : Q.G, IsRootReflection Q.cs a t := ⟨_, u, i, hi, rfl⟩
  obtain ⟨w, j, -, h⟩ : IsRootReflection Q.cs a (rootRefl Q.cs a) := Classical.epsilon_spec hex
  rw [h]
  have := Q.cs.simple_mul_simple_self j
  calc w * Q.cs.simple j * w⁻¹ * (w * Q.cs.simple j * w⁻¹) = w * (Q.cs.simple j * Q.cs.simple j) * w⁻¹ := by group
    _ = 1 := by rw [this]; group

theorem in_lab {a : Lb} (hp : IsPosRoot Q a.1) (h1 : 1 ≤ a.2) (h2 : a.2 ≤ m) : a ∈ labelsM Q.cs m := by
  classical
  unfold labelsM
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_aPos]
  exact ⟨⟨Or.inl hp, h1, h2⟩, Or.inl hp⟩

theorem in_lab_neg (hm : 1 ≤ m) (i : Q.B) : ((-simpleRoot i, 1) : Lb) ∈ labelsM Q.cs m := by
  classical
  unfold labelsM
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_aPos]
  exact ⟨⟨Or.inr ⟨i, rfl⟩, le_rfl, hm⟩, Or.inr rfl⟩

/-- one step of the rotation -/
theorem step1 (hm : 1 ≤ m) {a : Lb} (ha : a ∈ labelsM Q.cs m) : ∃ wr fl : ℕ,
    rotM Q.chi m a ∈ labelsM Q.cs m ∧
    P Q m (rotM Q.chi m a) + (m * hh Q + 2) * wr = P Q m a + hh Q ∧
    S m (hh Q) (P Q m (rotM Q.chi m a)) + 2 * wr = S m (hh Q) (P Q m a) + hh Q * fl ∧
    (rotM Q.chi m a).1 = (-1 : ℝ) ^ fl • grp Q (cc Q ^ wr) a.1 ∧
    grp Q (FUSSLIFT.kap Q.chi m a) (X Q (rotM Q.chi m a).1) = (-1 : ℝ) ^ fl • X Q a.1 ∧
    ((Turns Q.chi m a ∧ wr = 1 ∧ fl = 0) ∨ (¬ Turns Q.chi m a ∧ wr = 0)) := by
  have hr := lab_root Q m ha
  have hone (v : Q.B →₀ ℝ) : grp Q 1 v = v := HXPRINTBR.sg_one Q.cs v
  have hS0 : S m (hh Q) 0 = 0 := ite_eq_left rfl
  have hSl : S m (hh Q) (m * hh Q + 1) = hh Q + 1 := by
    unfold S; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hhp := hh_pos Q
  have hmh : (m - 1) * hh Q + hh Q = m * hh Q := by
    calc (m - 1) * hh Q + hh Q = (m - 1 + 1) * hh Q := by ring
      _ = m * hh Q := by rw [Nat.sub_add_cancel hm]
  -- the third case
  have turnc (h1 : ¬ (a.1 ∈ positiveRoots Q.cs ∧ a.2 < m)) (h2 : ¬ ∃ i, Q.chi.colour i = false ∧ a.1 = simpleRoot i)
      (h3 : ¬ ∃ i, Q.chi.colour i = true ∧ a.1 = -simpleRoot i) :
      rotM Q.chi m a = (gam Q true a.1, 1) ∧ gam Q true a.1 = (-1 : ℝ) ^ 0 • grp Q (cc Q ^ 1) a.1 ∧
        grp Q (FUSSLIFT.kap Q.chi m a) (X Q (gam Q true a.1)) = (-1 : ℝ) ^ 0 • X Q a.1 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold rotM
      rw [ite_eq_right h1, rphi_gam Q a.1 h2 h3]
    · rw [pow_zero, one_smul, pow_one, c_gam]
    · unfold FUSSLIFT.kap
      rw [ite_eq_left (show Turns Q.chi m a from ⟨h1, h2, h3⟩), pow_zero, one_smul, ← c_gam, x_c, ← refl_x Q hr, ← HXFUSS.grp_mul,
        refl_sq Q hr]
      exact hone _
  have flipc (h1 : ¬ (a.1 ∈ positiveRoots Q.cs ∧ a.2 < m))
      (h2 : (∃ i, Q.chi.colour i = false ∧ a.1 = simpleRoot i) ∨ ∃ i, Q.chi.colour i = true ∧ a.1 = -simpleRoot i) :
      rotM Q.chi m a = (-a.1, 1) ∧ -a.1 = (-1 : ℝ) ^ 1 • grp Q (cc Q ^ 0) a.1 ∧
        grp Q (FUSSLIFT.kap Q.chi m a) (X Q (-a.1)) = (-1 : ℝ) ^ 1 • X Q a.1 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold rotM Rphi
      rw [ite_eq_right h1]
      by_cases h3 : ∃ i, Q.chi.colour i = false ∧ a.1 = simpleRoot i
      · rw [ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_left (h2.resolve_left h3)]
    · rw [pow_one, pow_zero, hone, neg_one_smul]
    · unfold FUSSLIFT.kap
      rw [ite_eq_right (fun h : Turns Q.chi m a => h2.elim h.2.1 h.2.2), hone, x_neg, pow_one, neg_one_smul]
  rcases (mem_labels Q m hm).1 ha with ⟨hp, h1, h2, -⟩ | ⟨i, hi, rfl, -⟩ | ⟨j, hj, rfl, -⟩
  · obtain ⟨s1, s2, -⟩ := slc_spec Q hp true
    have hPa := P_pos Q m hp h1 h2
    have hSa : S m (hh Q) (P Q m a) = slc Q true a.1 := by rw [hPa]; exact S_mid m s1 s2 h1 h2
    by_cases hlt : a.2 < m
    · -- the colour grows
      have hrot : rotM Q.chi m a = (a.1, a.2 + 1) := by unfold rotM; exact ite_eq_left ⟨hp, hlt⟩
      refine ⟨0, 0, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨fun h => h.1 ⟨hp, hlt⟩, rfl⟩⟩
      · rw [hrot]; exact in_lab Q m hp (by simp) (by exact hlt)
      · rw [hrot, P_pos Q m (a := (a.1, a.2 + 1)) hp (by simp) (by exact hlt), hPa]
        have : (a.2 - 1) * hh Q + hh Q = a.2 * hh Q := by
          calc (a.2 - 1) * hh Q + hh Q = (a.2 - 1 + 1) * hh Q := by ring
            _ = _ := by rw [Nat.sub_add_cancel h1]
        simp only [Nat.add_sub_cancel]
        omega
      · rw [hSa, hrot, P_pos Q m (a := (a.1, a.2 + 1)) hp (by simp) (by exact hlt), S_mid m s1 s2 (by simp) (by exact hlt)]
        simp
      · rw [hrot, pow_zero, pow_zero, one_smul, hone]
      · rw [hrot]
        unfold FUSSLIFT.kap
        rw [ite_eq_right (fun h : Turns Q.chi m a => h.1 ⟨hp, hlt⟩), hone, pow_zero, one_smul]
    · have ham : a.2 = m := by omega
      have h1' : ¬ (a.1 ∈ positiveRoots Q.cs ∧ a.2 < m) := fun h => hlt h.2
      by_cases hf : ∃ i, Q.chi.colour i = false ∧ a.1 = simpleRoot i
      · -- the root changes its sign
        obtain ⟨e1, e2, e3⟩ := flipc h1' (Or.inl hf)
        obtain ⟨j, hj, haj⟩ := hf
        have hj' : Q.chi.colour j ≠ true := by rw [hj]; decide
        have hs : slc Q true a.1 = 1 := by rw [haj]; exact slc_fst Q hj'
        have hP' : P Q m (-a.1, 1) = m * hh Q + 1 := by rw [haj]; exact P_wht Q m hj'
        refine ⟨0, 1, ?_, ?_, ?_, by rw [e1]; exact e2, by rw [e1]; exact e3, Or.inr ⟨fun h => h.2.1 ⟨j, hj, haj⟩, rfl⟩⟩
        · rw [e1, haj]; exact in_lab_neg Q m hm j
        · rw [e1, hP', hPa, hs, ham]; omega
        · rw [e1, hP', hSa, hSl, hs]; omega
      · have h3 : ¬ ∃ i, Q.chi.colour i = true ∧ a.1 = -simpleRoot i := by
          rintro ⟨i, _, h⟩; exact neg_not_pos Q i (h ▸ hp)
        obtain ⟨e1, e2, e3⟩ := turnc h1' hf h3
        have hF : ¬ Fst Q true a.1 := by
          rintro ⟨j, hj, h⟩; exact hf ⟨j, by simpa using hj, h⟩
        have o1 := slc_ord Q hp hF
        have hp' := ord_pos Q hp hF
        refine ⟨1, 0, ?_, ?_, ?_, by rw [e1]; exact e2, by rw [e1]; exact e3, Or.inl ⟨⟨h1', hf, h3⟩, rfl, rfl⟩⟩
        · rw [e1]
          rcases gam_ord Q hp hF with ⟨i, hi, h⟩ | h
          · rw [h]; exact in_lab_neg Q m hm i
          · exact in_lab Q m (a := (gam Q true a.1, 1)) h le_rfl hm
        all_goals
          have key : (P Q m (gam Q true a.1, 1) = 0 ∧ slc Q true a.1 = 2) ∨
              (P Q m (gam Q true a.1, 1) + 2 = slc Q true a.1 ∧ S m (hh Q) (P Q m (gam Q true a.1, 1)) + 2 = slc Q true a.1) := by
            rcases gam_ord Q hp hF with ⟨i, hi, h⟩ | h
            · left
              refine ⟨by rw [h]; exact P_blk Q m hi, ?_⟩
              have hc : col Q (!true) a.1 = simpleRoot i := by
                have h' : col Q true (col Q (!true) a.1) = -simpleRoot i := h
                rw [← col_col Q true (col Q (!true) a.1), h', map_neg, col_simple Q hi, neg_neg]
              rw [hc, slc_fst Q (d := !true) (by rw [hi]; decide)] at o1
              omega
            · right
              have hF' : ¬ Fst Q (!true) (col Q (!true) a.1) := by
                rintro ⟨i, hi, h'⟩
                have hi' : Q.chi.colour i = true := by simpa using hi
                have h2 : gam Q true a.1 = -simpleRoot i := by
                  unfold gam; rw [h', col_simple Q hi']
                exact neg_not_pos Q i (h2 ▸ h)
              have o2 : slc Q true (gam Q true a.1) + 1 = slc Q (!true) (col Q (!true) a.1) := slc_ord Q (d := !true) hp' hF'
              have hPb : P Q m (gam Q true a.1, 1) = slc Q true (gam Q true a.1) := by
                rw [P_pos Q m (a := (gam Q true a.1, 1)) h le_rfl hm]; simp
              obtain ⟨t1, t2, -⟩ := slc_spec Q h true
              have hSb : S m (hh Q) (P Q m (gam Q true a.1, 1)) = slc Q true (gam Q true a.1) := by
                rw [P_pos Q m (a := (gam Q true a.1, 1)) h le_rfl hm]; exact S_mid m t1 t2 le_rfl hm
              omega
        · rw [e1, hPa, ham]
          rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
        · rw [e1, hSa]
          rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · rw [k1, hS0, k2]; simp
          · omega
  · -- the negative of a black simple root
    obtain ⟨e1, e2, e3⟩ := flipc (fun h => neg_not_pos Q i h.1) (Or.inr ⟨i, hi, rfl⟩)
    have hp : IsPosRoot Q (simpleRoot i) := simple_pos Q i
    have hs : slc Q true (simpleRoot i) = hh Q := slc_snd Q hi
    have e1' : rotM Q.chi m (-simpleRoot i, 1) = (simpleRoot i, 1) := by rw [e1]; simp
    have hP' : P Q m (simpleRoot i, 1) = hh Q := by
      rw [P_pos Q m (a := (simpleRoot i, 1)) hp le_rfl hm]; simp [hs]
    have hS' : S m (hh Q) (P Q m (simpleRoot i, 1)) = hh Q := by
      rw [P_pos Q m (a := (simpleRoot i, 1)) hp le_rfl hm, S_mid m (by rw [hs]; exact hhp) (by rw [hs]) le_rfl hm]; exact hs
    refine ⟨0, 1, ?_, ?_, ?_, by rw [e1]; exact e2, by rw [e1]; exact e3, Or.inr ⟨fun h => h.2.2 ⟨i, hi, rfl⟩, rfl⟩⟩
    · rw [e1']; exact in_lab Q m (a := (simpleRoot i, 1)) hp le_rfl hm
    · rw [e1', hP', P_blk Q m hi]; omega
    · rw [e1', hS', P_blk Q m hi, hS0]; omega
  · -- the negative of a white simple root
    have hj' : Q.chi.colour j = !true := by simpa using hj
    have hT : Turns Q.chi m (-simpleRoot j, 1) := ⟨fun h => neg_not_pos Q j h.1,
      by rintro ⟨i, _, h⟩; have h' : (-simpleRoot j : Q.B →₀ ℝ) = simpleRoot i := h; exact neg_not_pos Q j (h' ▸ simple_pos Q i),
      by rintro ⟨i, hi, h⟩; exact hj (simple_inj Q (neg_injective h) ▸ hi)⟩
    obtain ⟨e1, e2, e3⟩ := turnc (fun h => neg_not_pos Q j h.1)
      (by rintro ⟨i, _, h⟩; have h' : (-simpleRoot j : Q.B →₀ ℝ) = simpleRoot i := h; exact neg_not_pos Q j (h' ▸ simple_pos Q i))
      (by rintro ⟨i, hi, h⟩; exact hj (simple_inj Q (neg_injective h) ▸ hi))
    have hg : gam Q true (-simpleRoot j) = col Q true (simpleRoot j) := by
      rw [← gam_fst Q hj]; unfold gam; simp
    have hp : IsPosRoot Q (gam Q true (-simpleRoot j)) := by rw [hg, ← gam_fst Q hj]; exact gam_fst_pos Q hj
    have hF : ¬ Fst Q (!true) (simpleRoot j) := by
      rintro ⟨i, hi, h⟩; exact hi (simple_inj Q h ▸ hj')
    have o := slc_ord Q (d := !true) (simple_pos Q j) hF
    have o' : slc Q true (gam Q true (-simpleRoot j)) + 1 = hh Q := by
      rw [hg, ← slc_snd Q hj']; exact o
    obtain ⟨t1, t2, -⟩ := slc_spec Q hp true
    have hPb : P Q m (gam Q true (-simpleRoot j), 1) = slc Q true (gam Q true (-simpleRoot j)) := by
      rw [P_pos Q m (a := (gam Q true (-simpleRoot j), 1)) hp le_rfl hm]; simp
    have hSb : S m (hh Q) (P Q m (gam Q true (-simpleRoot j), 1)) = slc Q true (gam Q true (-simpleRoot j)) := by
      rw [P_pos Q m (a := (gam Q true (-simpleRoot j), 1)) hp le_rfl hm]; exact S_mid m t1 t2 le_rfl hm
    refine ⟨1, 0, ?_, ?_, ?_, by rw [e1]; exact e2, by rw [e1]; exact e3, Or.inl ⟨hT, rfl, rfl⟩⟩
    · rw [e1]; exact in_lab Q m (a := (gam Q true (-simpleRoot j), 1)) hp le_rfl hm
    · rw [e1]; dsimp only; rw [hPb, P_wht Q m hj]; omega
    · rw [e1]; dsimp only; rw [hSb, P_wht Q m hj, hSl]; omega

/-- the vertex step -/
theorem rhat_vert (hm : 1 ≤ m) {a : Lb} (ha : a ∈ labelsM Q.cs m) (w : Q.G) :
    Rhat Q.chi m (a, coset w (par Q.chi a)) =
      (rotM Q.chi m a, coset (w * FUSSLIFT.kap Q.chi m a) (par Q.chi (rotM Q.chi m a))) := by
  obtain ⟨wr, fl, hb, -, -, -, hx, -⟩ := step1 Q m hm ha
  have hra := lab_root Q m ha
  have hrb := lab_root Q m hb
  have hsq : (-1 : ℝ) ^ fl * (-1 : ℝ) ^ fl = 1 := by rw [← mul_pow]; simp
  refine Prod.ext rfl ?_
  ext x
  rw [coset_mem Q hrb]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' := (coset_mem Q hra w y).1 hy
    dsimp only
    rw [HXFUSS.grp_mul, HXFUSS.grp_mul, hx, map_smul, map_smul, hy']
  · intro h
    refine ⟨x * (FUSSLIFT.kap Q.chi m a)⁻¹, (coset_mem Q hra w _).2 ?_, by simp⟩
    have hx' : X Q a.1 = (-1 : ℝ) ^ fl • grp Q (FUSSLIFT.kap Q.chi m a) (X Q (rotM Q.chi m a).1) := by
      rw [hx, smul_smul, hsq, one_smul]
    rw [hx', map_smul, map_smul, ← HXFUSS.grp_mul, ← HXFUSS.grp_mul, inv_mul_cancel_right, h]

/-- the state after `k` steps -/
theorem steps (hm : 1 ≤ m) {a : Lb} (ha : a ∈ labelsM Q.cs m) (w : Q.G) (k : ℕ) : ∃ (b : Lb) (w' : Q.G) (wr fl : ℕ),
    b ∈ labelsM Q.cs m ∧ (Rhat Q.chi m)^[k] (a, coset w (par Q.chi a)) = (b, coset w' (par Q.chi b)) ∧
    P Q m b + (m * hh Q + 2) * wr = P Q m a + hh Q * k ∧
    S m (hh Q) (P Q m b) + 2 * wr = S m (hh Q) (P Q m a) + hh Q * fl ∧
    b.1 = (-1 : ℝ) ^ fl • grp Q (cc Q ^ wr) a.1 ∧
    grp Q w' (X Q b.1) = (-1 : ℝ) ^ fl • grp Q w (X Q a.1) := by
  induction k with
  | zero =>
    refine ⟨a, w, 0, 0, ha, rfl, by simp, by simp, ?_, by simp⟩
    rw [pow_zero, pow_zero, one_smul]; exact (HXPRINTBR.sg_one Q.cs _).symm
  | succ k ih =>
    obtain ⟨b, w', wr, fl, hb, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨wr', fl', hb', g2, g3, g4, g5, -⟩ := step1 Q m hm hb
    refine ⟨rotM Q.chi m b, w' * FUSSLIFT.kap Q.chi m b, wr + wr', fl + fl', hb', ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', h1, rhat_vert Q m hm hb]
    · rw [mul_add, mul_add]; omega
    · rw [mul_add, mul_add]; omega
    · rw [g4, h4, map_smul, smul_smul, ← HXFUSS.grp_mul, ← pow_add, ← pow_add, add_comm wr', add_comm fl']
    · rw [HXFUSS.grp_mul, g5, map_smul, h5, smul_smul, ← pow_add, add_comm fl']

theorem P_le (hm : 1 ≤ m) {a : Lb} (ha : a ∈ labelsM Q.cs m) : P Q m a ≤ m * hh Q + 1 :=
  pos_le Q m (cod_lab Q m ((mem_labels Q m hm).1 ha))

theorem x_ne {a : Lb} (ha : a ∈ labelsM Q.cs m) : X Q a.1 ≠ 0 := by
  intro h
  have := two_bf Q (lab_root Q m ha)
  rw [h] at this
  simp [bf] at this

theorem sign_even {v : Q.B →₀ ℝ} (hv : v ≠ 0) {fl : ℕ} (h : v = (-1 : ℝ) ^ fl • v) : Even fl := by
  by_contra ho
  rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow, neg_one_smul] at h
  exact hv (self_eq_neg.1 h)

theorem main_iff (hm : 1 ≤ m) {a : Lb} (ha : a ∈ labelsM Q.cs m) (w : Q.G) (k : ℕ) :
    (Rhat Q.chi m)^[k] (a, coset w (par Q.chi a)) = (a, coset w (par Q.chi a)) ↔ m * hh Q + 2 ∣ k := by
  have hhp := hh_pos Q
  constructor
  · intro h
    obtain ⟨b, w', wr, fl, hb, h1, h2, h3, h4, h5⟩ := steps Q m hm ha w k
    rw [h1] at h
    obtain rfl : b = a := congrArg Prod.fst h
    have hc := (coset_eq Q (lab_root Q m hb) w' w).1 (congrArg Prod.snd h)
    rw [hc] at h5
    have hne : grp Q w (X Q b.1) ≠ 0 := by
      intro h0
      apply x_ne Q m hb
      rw [← HXPRINTBR.sg_inv_sg Q.cs w (X Q b.1)]
      exact (congrArg _ h0).trans (map_zero _)
    obtain ⟨t, ht⟩ := sign_even Q hne h5
    have e1 : (m * hh Q + 2) * wr = hh Q * k := by omega
    have e2 : 2 * wr = hh Q * fl := by omega
    have e3 : wr = hh Q * t := by
      have : 2 * wr = 2 * (hh Q * t) := by rw [e2, ht]; ring
      omega
    refine ⟨t, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hhp
    rw [← e1, e3]; ring
  · have hL : (Rhat Q.chi m)^[m * hh Q + 2] (a, coset w (par Q.chi a)) = (a, coset w (par Q.chi a)) := by
      obtain ⟨b, w', wr, fl, hb, h1, h2, h3, h4, h5⟩ := steps Q m hm ha w (m * hh Q + 2)
      have pa := P_le Q m hm ha
      have pb := P_le Q m hm hb
      have hw : wr = hh Q := by
        rw [mul_comm (hh Q)] at h2
        rcases lt_trichotomy wr (hh Q) with h | h | h
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
          have hd' := congrArg (fun z => (m * hh Q + 2) * z) hd
          have : (m * hh Q + 2) * (wr + d + 1) = (m * hh Q + 2) * wr + (m * hh Q + 2) * d + (m * hh Q + 2) := by ring
          omega
        · exact h
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
          have hd' := congrArg (fun z => (m * hh Q + 2) * z) hd
          have : (m * hh Q + 2) * (hh Q + d + 1) = (m * hh Q + 2) * hh Q + (m * hh Q + 2) * d + (m * hh Q + 2) := by ring
          omega
      have hPab : P Q m b = P Q m a := by rw [hw, mul_comm (hh Q)] at h2; omega
      have hfl : fl = 2 := by
        rw [hw, hPab] at h3
        apply Nat.eq_of_mul_eq_mul_left hhp; omega
      have hroot : b.1 = a.1 := by
        rw [h4, hfl, hw, show cc Q ^ hh Q = 1 from pow_orderOf_eq_one _]
        rw [show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_smul]
        exact HXPRINTBR.sg_one Q.cs _
      have hcol : b.2 = a.2 := by
        have ca := (mem_labels Q m hm).1 ha
        have cb := (mem_labels Q m hm).1 hb
        by_cases hp : IsPosRoot Q a.1
        · have hp' : IsPosRoot Q b.1 := by rw [hroot]; exact hp
          have ra : 1 ≤ a.2 ∧ a.2 ≤ m := by
            rcases ca with ⟨_, h1, h2, _⟩ | ⟨i, _, h, _⟩ | ⟨i, _, h, _⟩
            · exact ⟨h1, h2⟩
            all_goals exact (neg_not_pos Q i (by rw [h] at hp; exact hp)).elim
          have rb : 1 ≤ b.2 ∧ b.2 ≤ m := by
            rcases cb with ⟨_, h1, h2, _⟩ | ⟨i, _, h, _⟩ | ⟨i, _, h, _⟩
            · exact ⟨h1, h2⟩
            all_goals exact (neg_not_pos Q i (by rw [h] at hp'; exact hp')).elim
          rw [P_pos Q m hp ra.1 ra.2, P_pos Q m hp' rb.1 rb.2, hroot] at hPab
          have := Nat.eq_of_mul_eq_mul_right hhp (Nat.add_left_cancel hPab)
          omega
        · have hp' : ¬ IsPosRoot Q b.1 := by rw [hroot]; exact hp
          have ra : a.2 = 1 := by
            rcases ca with ⟨h, _⟩ | ⟨i, _, h, _⟩ | ⟨i, _, h, _⟩
            · exact (hp h).elim
            all_goals rw [h]
          have rb : b.2 = 1 := by
            rcases cb with ⟨h, _⟩ | ⟨i, _, h, _⟩ | ⟨i, _, h, _⟩
            · exact (hp' h).elim
            all_goals rw [h]
          rw [ra, rb]
      obtain rfl : b = a := Prod.ext hroot hcol
      rw [h1]
      refine Prod.ext rfl ?_
      refine (coset_eq Q (lab_root Q m hb) w' w).2 ?_
      rw [h5, hfl]; norm_num
    rintro ⟨t, rfl⟩
    exact (Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt (Rhat Q.chi m) (m * hh Q + 2) _ from hL) t)

/-! ## The face formula -/

/-- For positive roots `x ≠ y` with the slice of `x` not after the slice of `y`, `E x y ≤ 0`. -/
theorem E_nonpos (N : ℕ) : ∀ (d : Bool) (x y : Q.B →₀ ℝ), IsPosRoot Q x → IsPosRoot Q y → x ≠ y → slc Q d x = N → N ≤ slc Q d y → E Q d x y ≤ 0 := by
  induction N with
  | zero =>
    intro d x y hx _ _ h _
    have := (slc_spec Q hx d).1
    omega
  | succ N ih =>
    intro d x y hx hy hne h hle
    by_cases hf : Fst Q d x
    · obtain ⟨j, hj, rfl⟩ := hf
      rw [E_first' Q hj]
      by_cases hfy : Fst Q d y
      · obtain ⟨i, hi, rfl⟩ := hfy
        rw [col_simple Q (ne_iff.1 hi)]
        have : (simpleRoot i : Q.B →₀ ℝ) j = 0 := simple_ne Q fun he => hne (by rw [he])
        simp [this]
      · have := (ord_pos Q hy hfy).2 j
        linarith
    · have hfy : ¬ Fst Q d y := by
        rintro ⟨i, hi, rfl⟩
        rw [slc_fst Q hi] at hle
        have := slc_ord Q hx hf
        have := (slc_spec Q (ord_pos Q hx hf) (!d)).1
        omega
      rw [← E_col]
      have o1 := slc_ord Q hx hf
      have o2 := slc_ord Q hy hfy
      refine ih (!d) _ _ (ord_pos Q hx hf) (ord_pos Q hy hfy) (fun he => hne ?_) (by omega) (by omega)
      rw [← col_col Q (!d) x, he, col_col]

/-- compatible codes: the form vanishes in the direction of the positions -/
theorem E_zero {x y : Lb} (hx : Lab Q m true x) (hy : Lab Q m true y) (hne : x ≠ y) (hr : Rel Q true x y) (hp : pos Q true x ≤ pos Q true y) :
    E Q true x.1 y.1 = 0 := by
  have hh1 := hh_pos Q
  have sx := slc_spec Q (lab_pos Q m hx) true
  have sy := slc_spec Q (lab_pos Q m hy) true
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact hr.1 h
  · have hne1 : x.1 ≠ y.1 := fun he => hne (Prod.ext he h)
    refine le_antisymm (E_nonpos Q _ true x.1 y.1 (lab_pos Q m hx) (lab_pos Q m hy) hne1 rfl ?_) (hr.2.2 h).1
    by_cases h0 : x.2 = 0
    · rcases hx with ⟨_, h1, _⟩ | ⟨_, i, hi, he⟩ | ⟨h1, _⟩
      · omega
      · rcases hy with ⟨_, h1, _⟩ | ⟨_, j, hj, he'⟩ | ⟨h1, _⟩
        · omega
        · rw [he, he', slc_snd Q hi, slc_snd Q hj]
        · omega
      · omega
    · unfold pos at hp
      rw [ite_eq_right h0, ite_eq_right (by omega), h] at hp
      omega
  · exfalso
    unfold pos at hp
    rw [ite_eq_right (by omega)] at hp
    split at hp
    · omega
    · have : (y.2 - 1) * hh Q + hh Q ≤ (x.2 - 1) * hh Q := by
        calc (y.2 - 1) * hh Q + hh Q = (y.2 - 1 + 1) * hh Q := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      omega

theorem E_eq (x y : Q.B →₀ ℝ) : E Q true x y = -bf Q x (grp Q (cc Q) (X Q y)) := by
  unfold E L
  have h : lam Q y = col Q false (X Q y) := rfl
  rw [h, show grp Q (cc Q) (X Q y) = col Q true (col Q false (X Q y)) from HXFUSS.grp_mul Q _ _ _]
  simp [sg, bf_neg]

theorem E_eq' (x y : Q.B →₀ ℝ) : E Q true y x = bf Q x (X Q y) := by
  rw [E_eq]
  have hx := x_eq Q x
  have hy := x_eq Q y
  have h1 := bf_grp Q (cc Q) (X Q x) (X Q y)
  have e1 : bf Q x (X Q y) = bf Q (X Q x) (X Q y) - bf Q (grp Q (cc Q) (X Q x)) (X Q y) := by
    conv_lhs => rw [← hx]
    rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm Q (X Q y), bf_comm Q (X Q y)]; ring
  have e2 : bf Q y (grp Q (cc Q) (X Q x)) = bf Q (X Q y) (grp Q (cc Q) (X Q x)) - bf Q (grp Q (cc Q) (X Q y)) (grp Q (cc Q) (X Q x)) := by
    conv_lhs => rw [← hy]
    rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm Q (grp Q (cc Q) (X Q x)), bf_comm Q (grp Q (cc Q) (X Q x))]; ring
  rw [e1, e2, bf_comm Q (X Q y) (grp Q (cc Q) (X Q x)), bf_comm Q (grp Q (cc Q) (X Q y)), h1]; ring

theorem code_sgn (hm : 1 ≤ m) {a : Lb} (ha : a ∈ labelsM Q.cs m) : (code Q m a).1 = a.1 ∨ (code Q m a).1 = -a.1 := by
  rcases (mem_labels Q m hm).1 ha with ⟨_, _, _, h⟩ | ⟨i, _, h, h'⟩ | ⟨i, _, h, h'⟩
  · left; rw [h]
  all_goals right; rw [h', h]; simp

/-- the two orthogonality relations of compatible labels -/
theorem orth (hm : 1 ≤ m) {f : Finset Lb} (hf : f ∈ gammaM Q.chi m) {u b : Lb} (hu : u ∈ f) (hb : b ∈ f) (hne : u ≠ b) :
    (P Q m b ≤ P Q m u → bf Q u.1 (X Q b.1) = 0) ∧ (P Q m u ≤ P Q m b → bf Q u.1 (grp Q (cc Q) (X Q b.1)) = 0) := by
  obtain ⟨hl, hF⟩ := (mem_gamma Q m hm).1 hf
  have cu := (mem_labels Q m hm).1 (hl u hu)
  have cb := (mem_labels Q m hm).1 (hl b hb)
  have hne' : code Q m u ≠ code Q m b := fun h => hne (cod_inj Q m cu (h ▸ cb))
  have hr := hF.2 _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hb) hne'
  have su := code_sgn Q m hm (hl u hu)
  have sb := code_sgn Q m hm (hl b hb)
  constructor
  · intro h
    have h0 := E_zero Q m (cod_lab Q m cb) (cod_lab Q m cu) hne'.symm (rel_symm Q hr) h
    rw [E_eq'] at h0
    rcases su with e | e <;> rcases sb with e' | e' <;> rw [e, e'] at h0
    · exact h0
    · rw [x_neg, bf_neg] at h0; linarith
    · rw [neg_bf] at h0; linarith
    · rw [x_neg, bf_neg, neg_bf] at h0; linarith
  · intro h
    have h0 := E_zero Q m (cod_lab Q m cu) (cod_lab Q m cb) hne' hr h
    rw [E_eq] at h0
    rcases su with e | e <;> rcases sb with e' | e' <;> rw [e, e'] at h0
    · linarith
    · rw [x_neg, map_neg, bf_neg] at h0; linarith
    · rw [neg_bf] at h0; linarith
    · rw [x_neg, map_neg, bf_neg, neg_bf] at h0; linarith

theorem list_fix {l : List Lb} (hl : ∀ u ∈ l, u.1 ∈ roots Q.cs) {v : Q.B →₀ ℝ} (h : ∀ u ∈ l, bf Q u.1 v = 0) :
    grp Q (l.map fun a => rootRefl Q.cs a.1).prod v = v := by
  induction l with
  | nil => exact HXPRINTBR.sg_one Q.cs v
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, HXFUSS.grp_mul, ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    have e := F44.Vert.rootRefl_apply Q.cs (hl a List.mem_cons_self) v
    refine e.trans ?_
    have h0 : CoxeterMatrix.geometricForm Q.M a.1 v = 0 := h a List.mem_cons_self
    rw [h0]; simp

/-- the product `κ_f` acts on every label of the face as the one factor of the label -/
theorem kap_face (hm : 1 ≤ m) {f : Finset Lb} (hf : f ∈ gammaM Q.chi m) {l : List Lb} (hn : l.Nodup) (hl : ∀ a, a ∈ l ↔ a ∈ f ∧ Turns Q.chi m a)
    (hs : l.Pairwise fun a b => P Q m b ≤ P Q m a) {b : Lb} (hb : b ∈ f) :
    grp Q (l.map fun a => rootRefl Q.cs a.1).prod (X Q (rotM Q.chi m b).1) = grp Q (FUSSLIFT.kap Q.chi m b) (X Q (rotM Q.chi m b).1) := by
  have hlab := ((mem_gamma Q m hm).1 hf).1
  have hroot : ∀ u ∈ l, u.1 ∈ roots Q.cs := fun u hu => lab_root Q m (hlab u ((hl u).1 hu).1)
  obtain ⟨wr, fl, hrb, hP, -, hc, hx, ht⟩ := step1 Q m hm (hlab b hb)
  rw [hx]
  rcases ht with ⟨ht, rfl, rfl⟩ | ⟨ht, rfl⟩
  · have hbl := (hl b).2 ⟨hb, ht⟩
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hbl
    rw [List.pairwise_append] at hs
    obtain ⟨-, hs2, hs12⟩ := hs
    have hs2' := (List.pairwise_cons.1 hs2).1
    have hn' := List.nodup_append.1 hn
    have hX : X Q (rotM Q.chi m b).1 = grp Q (cc Q) (X Q b.1) := by
      rw [hc, pow_zero, one_smul, pow_one, x_c]
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, HXFUSS.grp_mul, HXFUSS.grp_mul, hX,
      list_fix Q (fun u hu => hroot u (by simp [hu])) (v := grp Q (cc Q) (X Q b.1)), ← refl_x Q (lab_root Q m (hlab b hb)), ← HXFUSS.grp_mul Q (rootRefl Q.cs b.1),
      refl_sq Q (lab_root Q m (hlab b hb))]
    · rw [show grp Q 1 (X Q b.1) = X Q b.1 from HXPRINTBR.sg_one Q.cs _, pow_zero, one_smul]
      refine list_fix Q (fun u hu => hroot u (by simp [hu])) fun u hu => ?_
      refine (orth Q m hm hf ((hl u).1 (by simp [hu])).1 hb ?_).1 (hs12 u hu b (by simp))
      exact hn'.2.2 u hu b (by simp)
    · intro u hu
      refine (orth Q m hm hf ((hl u).1 (by simp [hu])).1 hb ?_).2 (hs2' u hu)
      rintro rfl
      exact (List.nodup_cons.1 hn'.2.1).1 hu
  · have hfix : grp Q (l.map fun a => rootRefl Q.cs a.1).prod (X Q b.1) = X Q b.1 := by
      refine list_fix Q hroot fun u hu => ?_
      obtain ⟨huf, hut⟩ := (hl u).1 hu
      have hne : u ≠ b := fun h => ht (h ▸ hut)
      refine (orth Q m hm hf huf hb hne).1 ?_
      obtain ⟨wr', fl', -, hP', -, -, -, ht'⟩ := step1 Q m hm (hlab u huf)
      rcases ht' with ⟨_, rfl, _⟩ | ⟨h, _⟩
      · have := P_le Q m hm hrb
        omega
      · exact (h hut).elim
    have hX : X Q (rotM Q.chi m b).1 = (-1 : ℝ) ^ fl • X Q b.1 := by
      have hk : FUSSLIFT.kap Q.chi m b = 1 := ite_eq_right ht
      rw [hk] at hx
      exact (HXPRINTBR.sg_one Q.cs _).symm.trans hx
    rw [hX, map_smul, hfix]

theorem rot_face (hm : 1 ≤ m) {f : Finset Lb} (hf : f ∈ gammaM Q.chi m) : f.image (rotM Q.chi m) ∈ gammaM Q.chi m := by
  have hlab := ((mem_gamma Q m hm).1 hf).1
  rw [mem_gammaM] at hf ⊢
  constructor
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨_, _, h, -⟩ := step1 Q m hm (hlab a ha)
    exact h
  · intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    have ca := (mem_labels Q m hm).1 (hlab a ha)
    have cb := (mem_labels Q m hm).1 (hlab b hb)
    have hab' : code Q m a ≠ code Q m b := fun h => hab (cod_inj Q m ca (h ▸ cb))
    exact (compat_rel Q m hm (cod_rot Q m hm ca) (cod_rot Q m hm cb) hne).2
      ((rc_rel Q m hm (cod_lab Q m ca) (cod_lab Q m cb) hab').1 ((compat_rel Q m hm ca cb hab).1 (hf.2 a ha b hb hab)))

/-- the block number -/
noncomputable def qq (a : Lb) : ℕ := m * hh Q + 1 - P Q m a

theorem qq_block (hm : 1 ≤ m) : IsBlock Q.chi m (qq Q m) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · unfold qq; rw [P_wht Q m (by rw [hi]; decide)]; simp
  · unfold qq; rw [P_blk Q m hi]; rfl
  · have : qq Q m a ≤ m * hh Q + 1 := Nat.sub_le _ _
    exact Nat.lt_succ_of_le this
  · obtain ⟨wr, fl, hb, h, -, -, -, ht⟩ := step1 Q m hm ha
    have p1 := P_le Q m hm ha
    have p2 := P_le Q m hm hb
    show qq Q m (rotM Q.chi m a) + hh Q ≡ qq Q m a [MOD m * hh Q + 2]
    unfold qq
    rcases ht with ⟨_, rfl, _⟩ | ⟨_, rfl⟩
    · have e : m * hh Q + 1 - P Q m (rotM Q.chi m a) + hh Q = (m * hh Q + 1 - P Q m a) + (m * hh Q + 2) := by omega
      rw [e]; exact Nat.add_modEq_right
    · have e : m * hh Q + 1 - P Q m (rotM Q.chi m a) + hh Q = m * hh Q + 1 - P Q m a := by omega
      rw [e]

theorem block_uniq (hm : 1 ≤ m) {q q' : Lb → ℕ} (h : IsBlock Q.chi m q) (h' : IsBlock Q.chi m q') {a : Lb} (ha : a ∈ labelsM Q.cs m) : q a = q' a := by
  obtain ⟨n, i, hn⟩ := reach Q m hm ((mem_labels Q m hm).1 ha)
  have key : ∀ n (a : Lb), a ∈ labelsM Q.cs m → q ((rotM Q.chi m)^[n] a) = q' ((rotM Q.chi m)^[n] a) → q a ≡ q' a [MOD m * Q.chi.order + 2] := by
    intro n
    induction n with
    | zero => intro a _ e; exact congrArg (· % _) e
    | succ n ih =>
      intro a ha e
      obtain ⟨_, _, hb, -⟩ := step1 Q m hm ha
      rw [Function.iterate_succ_apply] at e
      exact ((h.2.2 a ha).2.symm.trans ((ih _ hb e).add_right _)).trans (h'.2.2 a ha).2
  have hq := key n a ha (by
    rw [hn]
    cases hi : Q.chi.colour i with
    | false => rw [h.1 i hi, h'.1 i hi]
    | true => rw [h.2.1 i hi, h'.2.1 i hi])
  exact Nat.ModEq.eq_of_lt_of_lt hq (h.2.2 a ha).1 (h'.2.2 a ha).1

theorem turn_iff (hm : 1 ≤ m) {a : Lb} (ha : a ∈ labelsM Q.cs m) : qq Q m a < hh Q ↔ Turns Q.chi m a := by
  obtain ⟨wr, fl, hb, h, -, -, -, ht⟩ := step1 Q m hm ha
  have p1 := P_le Q m hm ha
  have p2 := P_le Q m hm hb
  unfold qq
  rcases ht with ⟨ht, rfl, _⟩ | ⟨ht, rfl⟩
  · exact ⟨fun _ => ht, fun _ => by omega⟩
  · exact ⟨fun _ => by omega, fun h => (ht h).elim⟩

theorem face_formula (hm : 1 ≤ m) {q : Lb → ℕ} (hq : IsBlock Q.chi m q) {f : Finset Lb} (hf : f ∈ gammaM Q.chi m) {l : List Lb} (hn : l.Nodup)
    (hl : ∀ a, a ∈ l ↔ a ∈ f ∧ q a < hh Q) (hs : l.Pairwise fun a b => q a ≤ q b) (w : Q.G) :
    Rhat Q.chi m '' vface Q.chi f w = vface Q.chi (f.image (rotM Q.chi m)) (w * (l.map fun a => rootRefl Q.cs a.1).prod) := by
  have hlab := ((mem_gamma Q m hm).1 hf).1
  have hqq : ∀ a ∈ f, q a = qq Q m a := fun a ha => block_uniq Q m hm hq (qq_block Q m hm) (hlab a ha)
  have hl' : ∀ a, a ∈ l ↔ a ∈ f ∧ Turns Q.chi m a := fun a => by
    rw [hl]
    refine and_congr_right fun ha => ?_
    rw [hqq a ha, turn_iff Q m hm (hlab a ha)]
  have hs' : l.Pairwise fun a b => P Q m b ≤ P Q m a := by
    refine hs.imp_of_mem fun {a b} ha hb h => ?_
    have fa := ((hl a).1 ha).1
    have fb := ((hl b).1 hb).1
    rw [hqq a fa, hqq b fb] at h
    unfold qq at h
    have := P_le Q m hm (hlab a fa)
    have := P_le Q m hm (hlab b fb)
    omega
  have hv : ∀ a ∈ f, Rhat Q.chi m (a, coset w (par Q.chi a)) =
      (rotM Q.chi m a, coset (w * (l.map fun a => rootRefl Q.cs a.1).prod) (par Q.chi (rotM Q.chi m a))) := by
    intro a ha
    rw [rhat_vert Q m hm (hlab a ha)]
    obtain ⟨_, _, hb, -⟩ := step1 Q m hm (hlab a ha)
    refine Prod.ext rfl ((coset_eq Q (lab_root Q m hb) _ _).2 ?_)
    rw [HXFUSS.grp_mul, HXFUSS.grp_mul, kap_face Q m hm hf hn hl' hs' ha]
  unfold vface
  rw [Set.image_image, Finset.coe_image, Set.image_image]
  exact Set.image_congr fun a ha => hv a ha

theorem par_face {f : Finset Lb} (hf : ∀ a ∈ f, a ∈ labelsM Q.cs m) {p : Q.G} (hp : p ∈ prodF Q.cs Q.chi f) :
    ncPar Q.cs (p⁻¹ * coxC Q.chi) = {w | ∀ a ∈ f, w ∈ par Q.chi a} := by
  ext w
  have hk := HXPRINTBR.keyfix CARTER.unitProof_CARTER.1 Q.cs Q.chi hp
  constructor
  · intro h a ha
    rw [par_iff Q (lab_root Q m (hf a ha))]
    refine HXPRINTBR.mem_fix.1 (h ?_)
    rw [hk]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  · intro h
    show fixSp Q.cs (p⁻¹ * coxC Q.chi) ≤ fixSp Q.cs w
    rw [hk, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact HXPRINTBR.mem_fix.2 ((par_iff Q (lab_root Q m (hf a ha)) w).1 (h a ha))

end HXLIFT

theorem FUSSLIFT.unitProof_FACE : FUSSLIFT.FACE := by
  intro B W _ _ M _ _ cs hirr χ m hm
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  have hlab : ∀ f ∈ FUSS.gammaM χ m, ∀ a ∈ f, a ∈ FUSS.labelsM cs m := fun f hf => ((HXFUSS.mem_gamma Q m hm).1 hf).1
  refine ⟨⟨⟨_, HXLIFT.qq_block Q m hm⟩, fun q q' h h' a ha => HXLIFT.block_uniq Q m hm h h' ha⟩,
    fun f hf p hp => HXLIFT.par_face Q m (hlab f hf) hp, fun q hq f hf => ?_, fun k => ⟨fun h => ?_, fun h f hf w => ?_⟩⟩
  · refine ⟨f.image (FUSS.rotM χ m), HXLIFT.rot_face Q m hm hf, fun b => ?_, fun l hn hl hs w => HXLIFT.face_formula Q m hm hq hf hn hl hs w⟩
    rw [Finset.mem_image]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩⟩
  · obtain ⟨i⟩ := hirr.1
    have hi := HXLIFT.in_lab_neg Q m hm i
    have hf : ({(-F16.simpleRoot i, 1)} : Finset ((B →₀ ℝ) × ℕ)) ∈ FUSS.gammaM χ m := by
      rw [HXFUSS.mem_gammaM]
      refine ⟨by simpa using hi, fun a ha b hb hne => (hne ?_).elim⟩
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
    have h1 := h _ hf 1
    unfold FUSSLIFT.vface at h1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff] at h1
    exact (HXLIFT.main_iff Q m hm hi 1 k).1 h1
  · have : ∀ v ∈ FUSSLIFT.vface χ f w, (FUSSLIFT.Rhat χ m)^[k] v = v := by
      rintro _ ⟨a, ha, rfl⟩
      exact (HXLIFT.main_iff Q m hm (hlab f hf a ha) w k).2 h
    exact (Set.image_congr this).trans (Set.image_id' _)

theorem FUSSLIFT.unitProof_ORDER : FUSSLIFT.ORDER := by
  intro B W _ _ M _ _ cs hirr χ m hm
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  have h2 : ∀ v ∈ FUSSLIFT.verts χ m, ∀ k : ℕ, (FUSSLIFT.Rhat χ m)^[k] v = v ↔ m * χ.order + 2 ∣ k := by
    rintro v ⟨a, ha, w, rfl⟩ k
    exact HXLIFT.main_iff Q m hm ha w k
  refine ⟨?_, h2, fun k => ⟨fun h => ?_, fun h v hv => (h2 v hv k).2 h⟩⟩
  · rintro v ⟨a, ha, w, rfl⟩
    refine ⟨⟨_, ?_, _, HXLIFT.rhat_vert Q m hm ha w⟩, fun u => ?_⟩
    · obtain ⟨_, _, h, -⟩ := HXLIFT.step1 Q m hm ha
      exact h
    · refine Prod.ext rfl ?_
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y * FUSSLIFT.kap χ m a, ⟨y, hy, rfl⟩, mul_assoc _ _ _⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨u * y, ⟨y, hy, rfl⟩, (mul_assoc _ _ _).symm⟩
  · obtain ⟨i⟩ := hirr.1
    have hv : ((-F16.simpleRoot i, 1), PRINTBR.coset 1 (FUSSLIFT.par χ (-F16.simpleRoot i, 1))) ∈ FUSSLIFT.verts χ m :=
      ⟨_, HXLIFT.in_lab_neg Q m hm i, 1, rfl⟩
    exact (h2 _ hv k).1 (h _ hv)

theorem FUSSLIFT.unitProof_FUSSLIFT : FUSSLIFT.UNIT_FUSSLIFT := ⟨FUSSLIFT.unitProof_ORDER, FUSSLIFT.unitProof_FACE⟩

/-- The half power moves every vertex: a map with `2 k = mh + 2` never fixes a vertex. So the order is not `(mh + 2) / 2`, also when `-1 ∈ W`. -/
theorem FUSSLIFT.half_moves {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M)
    (χ : F16.Bicolouring cs) {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * k = m * χ.order + 2) {v : ((B →₀ ℝ) × ℕ) × Set W} (hv : v ∈ FUSSLIFT.verts χ m) :
    (FUSSLIFT.Rhat χ m)^[k] v ≠ v := fun h => by
  have := Nat.le_of_dvd (by omega) (((FUSSLIFT.unitProof_ORDER B W M cs hM χ m hm).2.1 v hv k).1 h)
  omega
