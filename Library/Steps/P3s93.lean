/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.S9fan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace S93

open F16

/-- `Φ_π⁺` (the earlier paper on the shellability of reflection-fixed complexes, Section 9): the positive roots in `Mov(π) = Fix(π)^⊥`, that is, the positive roots orthogonal to `Fix(π)`. -/
def posOf {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (π : W) : Set (B →₀ ℝ) :=
  {γ | γ ∈ positiveRoots cs ∧ ∀ v ∈ PRINTBR.fixSp cs π, CoxeterMatrix.geometricForm M γ v = 0}

/-- The simple roots of `Φ_π⁺`: the roots `γ` of `Φ_π⁺` that are not a combination `a β₁ + b β₂` with `a, b > 0` of two roots of `Φ_π⁺`, except
for `β₁ = β₂ = γ`. -/
def simpleOf {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (π : W) : Set (B →₀ ℝ) :=
  {γ | γ ∈ posOf cs π ∧ ∀ β₁ ∈ posOf cs π, ∀ β₂ ∈ posOf cs π, ∀ a b : ℝ, 0 < a → 0 < b → γ = a • β₁ + b • β₂ → β₁ = γ ∧ β₂ = γ}

/-- Amer. Math. Soc. 359 (2007), Remark 6.8; also Biane and
Josuat-Vergès, Noncrossing partitions, Bruhat order and the cluster complex, Ann. Inst. Fourier 69 (2019), Proposition 3.3: every noncrossing partition `π`
has a reduced word in reflections in which the reflection of each simple root of `Φ_π⁺` occurs exactly once and no other letter occurs. -/
def CITED_READING68 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), ∀ π ∈ PRINTBR.NC cs χ,
    ∃ (l : List (B →₀ ℝ)) (ts : List W), l.Nodup ∧ (∀ γ, γ ∈ l ↔ γ ∈ simpleOf cs π) ∧ List.Forall₂ (IsRootReflection cs) l ts ∧
      ts.prod = π ∧ PRINTBR.reflLen cs π = l.length

/-- Lemma 9.3 of the earlier paper on the shellability of reflection-fixed complexes, from the cited theorem that the printed proof uses. -/
def UNIT_S93 : Prop :=
  CITED_READING68 →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) (m : W),
    ∀ π ∈ PRINTBR.NC cs χ,
      (∀ v ∈ PRINTBR.fixSp cs π, ∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs m v) = 0) →
      (∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar cs π), cs.length m ≤ cs.length x) →
        ∃ ξ ∈ PRINTBR.NC cs χ, {x : W | ∃ u ∈ parabolic cs K, x = m⁻¹ * u * m} = PRINTBR.ncPar cs ξ

end S93

namespace S9NC

open F16 S93

theorem parabolic_fix {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {K : Set B} {v : B →₀ ℝ}
    (hv : ∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) v = 0) {u : W} (hu : u ∈ parabolic cs K) :
    CoxeterSystem.geometricRepresentation cs u v = v := by
  unfold parabolic at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [simple_apply, hv k hk]; simp
  | one => exact rho_one cs v
  | mul a b _ _ ha hb => rw [rho_mul, hb, ha]
  | inv a _ ha =>
    have := rho_inv cs a v
    rwa [ha] at this

/-- A point whose walls are the ones of `K`: an element that fixes it is in `W_K`. -/
theorem generic {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) :
    ∃ y : B →₀ ℝ, (∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) y = 0) ∧
      ∀ u : W, CoxeterSystem.geometricRepresentation cs u y = y → u ∈ parabolic cs K := by
  classical
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hω' : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  let y : B →₀ ℝ := ∑ i, if i ∈ K then 0 else ω i
  have hy : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) y = if j ∈ K then 0 else 1 := by
    intro j
    change CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, if i ∈ K then 0 else ω i) = _
    rw [map_sum, Finset.sum_eq_single j]
    · split_ifs with h
      · simp
      · rw [hω' j j, if_pos rfl]
    · intro i _ hi
      split_ifs with h
      · simp
      · rw [hω' i j, if_neg fun e => hi e.symm]
    · exact fun h => absurd (Finset.mem_univ j) h
  refine ⟨y, fun k hk => by rw [hy, if_pos hk], fun u hu => ?_⟩
  have h1 := (F9.Glue.fix_iff_mem_parabolic cs (x := y) (fun i => ?_) u).1 hu
  · have h2 : F9.wallIndices M y = K := by
      ext i
      change CoxeterMatrix.geometricForm M (simpleRoot i) y = 0 ↔ _
      rw [hy]
      by_cases h : i ∈ K <;> simp [h]
    rw [h2] at h1
    exact h1
  · change 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) y
    rw [hy]; split_ifs <;> norm_num

theorem unitProof_S93 : UNIT_S93 := by
  classical
  intro hR B W _ M _ _ cs χ K m π hπ hX hm
  -- (1) `m` maps the positive roots of `Φ_π` to positive roots
  have h1 : ∀ β ∈ posOf cs π, IsNonneg (CoxeterSystem.geometricRepresentation cs m β) := by
    intro β hβ
    obtain ⟨t, ht⟩ := exists_refl cs hβ.1.1
    refine pos_of_len cs hβ.1 ht m (hm _ ⟨t, fun v hv => ?_, rfl⟩)
    change v ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs t - LinearMap.id)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, refl_apply cs ht, hβ.2 v hv]
    simp
  -- (2) `γ_k = m⁻¹ α_k` is in `Φ_π⁺`
  have hort : ∀ k ∈ K, ∀ v ∈ PRINTBR.fixSp cs π,
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs m⁻¹ (simpleRoot k)) v = 0 := by
    intro k hk v hv
    rw [form_adj]
    exact hX v hv k hk
  have hroot : ∀ k, CoxeterSystem.geometricRepresentation cs m⁻¹ (simpleRoot k) ∈ roots cs := fun k => rho_roots cs _ (simple_roots cs k)
  have h2 : ∀ k ∈ K, CoxeterSystem.geometricRepresentation cs m⁻¹ (simpleRoot k) ∈ posOf cs π := by
    intro k hk
    refine ⟨⟨hroot k, ?_⟩, hort k hk⟩
    rcases (F9.Glue.root_nonneg_or_nonpos cs _ (hroot k)).1 with a | a
    · exact a
    · exfalso
      have hp : -(CoxeterSystem.geometricRepresentation cs m⁻¹ (simpleRoot k)) ∈ posOf cs π :=
        ⟨⟨(F16.Glue.neg_mem_roots_iff cs _).2 (hroot k), fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)⟩, fun v hv => by
          rw [map_neg, LinearMap.neg_apply, hort k hk v hv, neg_zero]⟩
      have h := h1 _ hp k
      rw [map_neg, rho_inv', Finsupp.neg_apply] at h
      simp only [simpleRoot, Finsupp.single_eq_same] at h
      linarith
  -- (3) `γ_k` is a simple root of `Φ_π⁺`
  have h3 : ∀ k ∈ K, CoxeterSystem.geometricRepresentation cs m⁻¹ (simpleRoot k) ∈ simpleOf cs π := by
    intro k hk
    refine ⟨h2 k hk, fun β₁ hβ₁ β₂ hβ₂ a b ha hb e => ?_⟩
    have e1 : simpleRoot k = a • CoxeterSystem.geometricRepresentation cs m β₁ + b • CoxeterSystem.geometricRepresentation cs m β₂ := by
      rw [← map_smul, ← map_smul, ← map_add, ← e, rho_inv']
    have hz : ∀ j, j ≠ k → CoxeterSystem.geometricRepresentation cs m β₁ j = 0 ∧ CoxeterSystem.geometricRepresentation cs m β₂ j = 0 := by
      intro j hj
      have h := DFunLike.congr_fun e1 j
      have hs : (simpleRoot k : B →₀ ℝ) j = 0 := by simp [simpleRoot, Finsupp.single_eq_of_ne hj]
      rw [hs, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at h
      have p1 := h1 β₁ hβ₁ j
      have p2 := h1 β₂ hβ₂ j
      have q1 := mul_nonneg ha.le p1
      have q2 := mul_nonneg hb.le p2
      constructor
      · rcases mul_eq_zero.1 (by linarith : a * CoxeterSystem.geometricRepresentation cs m β₁ j = 0) with h | h
        · exact absurd h ha.ne'
        · exact h
      · rcases mul_eq_zero.1 (by linarith : b * CoxeterSystem.geometricRepresentation cs m β₂ j = 0) with h | h
        · exact absurd h hb.ne'
        · exact h
    have r1 := single_root cs (rho_roots cs m hβ₁.1.1) (h1 _ hβ₁) k fun j hj => (hz j hj).1
    have r2 := single_root cs (rho_roots cs m hβ₂.1.1) (h1 _ hβ₂) k fun j hj => (hz j hj).2
    exact ⟨by rw [← r1, rho_inv], by rw [← r2, rho_inv]⟩
  -- (5) the subword of the letters `γ_k`
  obtain ⟨l, ts, -, hl, hlt, hprod, hlen⟩ := hR B W M cs χ π hπ
  obtain ⟨l', ts', rs, a1, a2, a3, a4, a5⟩ := subword cs (fun γ => ∃ k ∈ K, γ = CoxeterSystem.geometricRepresentation cs m⁻¹ (simpleRoot k)) hlt
  rw [hprod] at a5
  have hts' : ∀ (l : List (B →₀ ℝ)) (ts : List W), List.Forall₂ (IsRootReflection cs) l ts → (∀ t ∈ ts, cs.IsReflection t) ∧ ts.length = l.length := by
    intro l ts h
    induction h with
    | nil => simp
    | cons h _ ih =>
      refine ⟨fun x hx => ?_, by simp [ih.2]⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact isRefl h
      · exact ih.1 x hx
  have b1 : PRINTBR.reflLen cs ts'.prod ≤ l'.length := by
    rw [← (hts' _ _ a1).2]; exact len_le cs ts' (hts' _ _ a1).1 rfl
  have b2 : PRINTBR.reflLen cs rs.prod ≤ rs.length := len_le cs rs a3 rfl
  have b3 := len_mul cs ts'.prod rs.prod
  rw [← a5] at b3
  have b4 : PRINTBR.reflLen cs ts'.prod = l'.length := by omega
  have c1 : PRINTBR.reflLen cs π + PRINTBR.reflLen cs (π⁻¹ * PRINTBR.coxC χ) = PRINTBR.reflLen cs (PRINTBR.coxC χ) := hπ
  have c2 : ts'.prod⁻¹ * PRINTBR.coxC χ = rs.prod * (π⁻¹ * PRINTBR.coxC χ) := by rw [a5]; group
  have c3 := len_mul cs rs.prod (π⁻¹ * PRINTBR.coxC χ)
  have c4 := len_mul cs ts'.prod (ts'.prod⁻¹ * PRINTBR.coxC χ)
  rw [mul_inv_cancel_left] at c4
  rw [← c2] at c3
  have hfix : ∀ v, v ∈ PRINTBR.fixSp cs ts'.prod ↔
      ∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs m v) = 0 := by
    intro v
    rw [fix_eq cs a1 b4]
    constructor
    · intro h k hk
      rw [← form_adj]
      exact h _ ((a2 _).2 ⟨(hl _).2 (h3 k hk), k, hk, rfl⟩)
    · intro h γ hγ
      obtain ⟨-, k, hk, rfl⟩ := (a2 γ).1 hγ
      rw [form_adj]
      exact h k hk
  have mf : ∀ (w : W) v, v ∈ PRINTBR.fixSp cs w ↔ CoxeterSystem.geometricRepresentation cs w v = v := fun w v => HXPRINTBR.mem_fix
  refine ⟨ts'.prod, ?_, ?_⟩
  · change PRINTBR.reflLen cs ts'.prod + PRINTBR.reflLen cs (ts'.prod⁻¹ * PRINTBR.coxC χ) = PRINTBR.reflLen cs (PRINTBR.coxC χ)
    omega
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩ v hv
      rw [mf, rho_mul, rho_mul, parabolic_fix cs ((hfix v).1 hv) hu, rho_inv]
    · intro hx
      obtain ⟨y, hy1, hy2⟩ := generic cs K
      refine ⟨m * x * m⁻¹, hy2 _ ?_, by group⟩
      have h : CoxeterSystem.geometricRepresentation cs m⁻¹ y ∈ PRINTBR.fixSp cs ts'.prod := (hfix _).2 fun k hk => by rw [rho_inv']; exact hy1 k hk
      have h' := (mf x _).1 (hx h)
      rw [rho_mul, rho_mul, h', rho_inv']

end S9NC
