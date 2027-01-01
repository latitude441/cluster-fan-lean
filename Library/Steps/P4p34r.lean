/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P4p34

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4P34R

open Classical

/-- `Z(v)` and `Z(v')` have the same type: a bijection preserving all inner products. -/
def SameType {n : ℕ} (v v' : LCDNE.SPerm n) : Prop :=
  ∃ f : LCDNE.Zr v ≃ LCDNE.Zr v', ∀ a b : LCDNE.Zr v, LCDNE.dot (f a : LCDNE.Vec n) (f b) = LCDNE.dot (a : LCDNE.Vec n) b

/-- `b(w)`: the number of odd branch components. -/
noncomputable def bD {n : ℕ} (v : LCDNE.SPerm n) : ℕ := (LCDNE.OddComps v).ncard

/-- `p(w)`: half the number of eigenvalues other than `1` and `-1`, with multiplicity. -/
noncomputable def pD {n : ℕ} (v : LCDNE.SPerm n) : ℕ :=
  (n - (P4P34.matV v).charpoly.rootMultiplicity 1 - (P4P34.matV v).charpoly.rootMultiplicity (-1)) / 2

/-- `κ(w) = v₂(D(w))` modulo `2`. -/
noncomputable def kappa {n : ℕ} (v : LCDNE.SPerm n) : ℤ := (padicValInt 2 (P4P34.DdetW v) : ℤ) % 2

/-- Proposition 3.4, the determination sentences of (c) and (d). -/
def UNIT_P4P34R : Prop :=
  (∀ (n : ℕ) (v v' : LCDNE.SPerm n), 4 ≤ n → LCDNE.InD v → LCDNE.InD v' →
    (P4P34.matV v).charpoly = (P4P34.matV v').charpoly → SameType v v' → bD v = bD v') ∧
  (∀ (n : ℕ) (v v' : LCDNE.SPerm n), 4 ≤ n → LCDNE.InD v → LCDNE.InD v' → SameType v v' → pD v = pD v') ∧
  (∀ (n : ℕ) (v v' : LCDNE.SPerm n), 4 ≤ n → LCDNE.InD v → LCDNE.InD v' → SameType v v' → kappa v = kappa v' →
    bD v = bD v') ∧
  (∃ v v' : LCDNE.SPerm 5, LCDNE.InD v ∧ LCDNE.InD v' ∧ SameType v v' ∧ bD v ≠ bD v')

end P4P34R

namespace HXP4P34RAux

open LCDNE HXDNEAux P4P34 P4P34R
open scoped BigOperators InnerProductSpace

variable {n : ℕ}

private theorem gram_rank_le {C D : Set (Vec n)} (f : C → D)
    (hf : ∀ a b : C, dot (f a : Vec n) (f b) = dot (a : Vec n) b) : rk C ≤ rk D := by
  classical
  obtain ⟨a, ha, -, hla⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ C
  let b (i : Fin (rk C)) : Vec n := f ⟨a i, ha i⟩
  let e := (WithLp.linearEquiv 2 ℝ (Vec n)).symm
  have hla' : LinearIndependent ℝ (e ∘ a) :=
    hla.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hgram {ι : Type} (x : ι → Vec n) (i j : ι) :
      Matrix.gram ℝ (e ∘ x) i j = dot (x i) (x j) := by
    rw [Matrix.gram_apply, PiLp.inner_apply]
    simp only [Function.comp_apply, e, WithLp.coe_symm_linearEquiv, Real.inner_apply,
      PiLp.toLp_apply, dot]
  have hg : Matrix.gram ℝ (e ∘ b) = Matrix.gram ℝ (e ∘ a) := by
    apply Matrix.ext
    intro i j
    calc
      _ = dot (b i) (b j) := hgram b i j
      _ = dot (a i) (a j) := hf ⟨a i, ha i⟩ ⟨a j, ha j⟩
      _ = _ := (hgram a i j).symm
  have hlb' : LinearIndependent ℝ (e ∘ b) := by
    apply Matrix.posDef_gram_iff_linearIndependent.mp
    rw [hg]
    exact Matrix.posDef_gram_of_linearIndependent hla'
  have hlb : LinearIndependent ℝ b := by
    simpa only [Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Function.comp_def] using
      hlb'.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  have hle : Submodule.span ℝ (Set.range b) ≤ Submodule.span ℝ D :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact (f ⟨a i, ha i⟩).2)
  have h := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hlb, Fintype.card_fin] at h

private theorem gram_symm {C D : Set (Vec n)} (f : C ≃ D)
    (hf : ∀ a b : C, dot (f a : Vec n) (f b) = dot (a : Vec n) b)
    (x y : D) : dot (f.symm x : Vec n) (f.symm y) = dot (x : Vec n) y := by
  simpa only [Equiv.apply_symm_apply] using (hf (f.symm x) (f.symm y)).symm

private theorem gram_rank {C D : Set (Vec n)} (f : C ≃ D)
    (hf : ∀ a b : C, dot (f a : Vec n) (f b) = dot (a : Vec n) b) : rk C = rk D :=
  le_antisymm (gram_rank_le f hf) (gram_rank_le f.symm (gram_symm f hf))

private def imageRoots {Z Z' : Set (Vec n)} (f : Z ≃ Z') (C : Set (Vec n)) : Set (Vec n) :=
  {x | ∃ a : Z, (a : Vec n) ∈ C ∧ (f a : Vec n) = x}

private theorem image_subset {Z Z' C : Set (Vec n)} (f : Z ≃ Z') : imageRoots f C ⊆ Z' := by
  rintro _ ⟨a, -, rfl⟩
  exact (f a).2

private theorem mem_imageRoots {Z Z' C : Set (Vec n)} (f : Z ≃ Z') (a : Z) :
    (f a : Vec n) ∈ imageRoots f C ↔ (a : Vec n) ∈ C := by
  constructor
  · rintro ⟨b, hb, h⟩
    have hba : b = a := f.injective (Subtype.ext h)
    exact hba ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

private theorem image_symm_image {Z Z' C : Set (Vec n)} (f : Z ≃ Z') (hC : C ⊆ Z) :
    imageRoots f.symm (imageRoots f C) = C := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    apply (mem_imageRoots f (f.symm b)).mp
    simpa only [Equiv.apply_symm_apply] using hb
  · intro hx
    let a : Z := ⟨x, hC hx⟩
    exact ⟨f a, (mem_imageRoots f a).mpr hx, by simp [a]⟩

private theorem join_image {Z Z' : Set (Vec n)} (f : Z ≃ Z')
    (hf : ∀ a b : Z, dot (f a : Vec n) (f b) = dot (a : Vec n) b) (a b : Z) :
    Jn (f a : Vec n) (f b) ↔ Jn (a : Vec n) b := by
  unfold Jn
  rw [hf a b]
  constructor
  · rintro ⟨hne, hd⟩
    exact ⟨fun h => hne (congrArg (fun x : Z => (f x : Vec n)) (Subtype.ext h)), hd⟩
  · rintro ⟨hne, hd⟩
    exact ⟨fun h => hne (congrArg Subtype.val (f.injective (Subtype.ext h))), hd⟩

private theorem image_component {Z Z' C : Set (Vec n)} (f : Z ≃ Z')
    (hf : ∀ a b : Z, dot (f a : Vec n) (f b) = dot (a : Vec n) b)
    (hC : IsCompS Z C) : IsCompS Z' (imageRoots f C) := by
  refine ⟨image_subset f, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hC.2.1
    exact ⟨_, ⟨⟨x, hC.1 hx⟩, hx, rfl⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ y hy hxy
    let b : Z := f.symm ⟨y, hy⟩
    have hb : (f b : Vec n) = y := by simp [b]
    have hj := (join_image f hf a b).mp (by rwa [hb])
    exact ⟨b, hC.2.2.1 _ ha _ b.2 hj, hb⟩
  · intro D hD hn hclosed
    have hDz : D ⊆ Z' := hD.trans (image_subset f)
    have hE : imageRoots f.symm D = C := by
      apply hC.2.2.2
      · rintro _ ⟨x, hx, rfl⟩
        apply (mem_imageRoots f (f.symm x)).mp
        simpa only [Equiv.apply_symm_apply] using hD hx
      · obtain ⟨x, hx⟩ := hn
        exact ⟨_, ⟨⟨x, hDz hx⟩, hx, rfl⟩⟩
      · rintro _ ⟨x, hx, rfl⟩ y hy hxy
        let b : Z := ⟨y, hC.1 hy⟩
        have hj := (join_image f hf (f.symm x) b).mpr hxy
        have hy' := hclosed _ hx _ ((mem_imageRoots f b).mpr hy)
          (by simpa only [Equiv.apply_symm_apply] using hj)
        exact ⟨f b, hy', by simp [b]⟩
    rw [← hE]
    simpa only [Equiv.symm_symm] using (image_symm_image f.symm hDz).symm

private noncomputable def imageEquiv {Z Z' C : Set (Vec n)} (f : Z ≃ Z') (hC : C ⊆ Z) :
    C ≃ imageRoots f C :=
  Equiv.ofBijective
    (fun a => ⟨f ⟨a, hC a.2⟩, ⟨⟨a, hC a.2⟩, a.2, rfl⟩⟩) (by
      constructor
      · intro a b h
        have he : f ⟨a, hC a.2⟩ = f ⟨b, hC b.2⟩ :=
          Subtype.ext (congrArg (fun x : imageRoots f C => (x : Vec n)) h)
        exact Subtype.ext (congrArg (fun x : Z => (x : Vec n)) (f.injective he))
      · rintro ⟨x, a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩)

private theorem image_invariants {Z Z' C : Set (Vec n)} (f : Z ≃ Z')
    (hf : ∀ a b : Z, dot (f a : Vec n) (f b) = dot (a : Vec n) b) (hC : C ⊆ Z) :
    (imageRoots f C).ncard = C.ncard ∧ rk (imageRoots f C) = rk C := by
  let e := imageEquiv f hC
  refine ⟨(Set.ncard_congr' e).symm, (gram_rank e ?_).symm⟩
  intro a b
  exact hf ⟨a, hC a.2⟩ ⟨b, hC b.2⟩

private theorem hasD_image {v v' : SPerm n} (f : Zr v ≃ Zr v')
    (hf : ∀ a b : Zr v, dot (f a : Vec n) (f b) = dot (a : Vec n) b) :
    HasD v → HasD v' := by
  rintro ⟨C, hC, hr, hc⟩
  obtain ⟨hn, hrs⟩ := image_invariants f hf hC.1
  exact ⟨imageRoots f C, image_component f hf hC, hrs ▸ hr, by rw [hn, hrs, hc]⟩

private theorem asum_eq_of_type {v v' : SPerm n} (f : Zr v ≃ Zr v')
    (hf : ∀ a b : Zr v, dot (f a : Vec n) (f b) = dot (a : Vec n) b) :
    Asum v = Asum v' := by
  let P (w : SPerm n) (C : Set (Vec n)) :=
    IsCompS (Zr w) C ∧ C.ncard = rk C * (rk C + 1)
  let g {u w : SPerm n} (f : Zr u ≃ Zr w)
      (h : ∀ a b : Zr u, dot (f a : Vec n) (f b) = dot (a : Vec n) b)
      (C : Subtype (P u)) : Subtype (P w) := by
    obtain ⟨hn, hr⟩ := image_invariants f h C.2.1.1
    refine ⟨imageRoots f C, image_component f h C.2.1, ?_⟩
    rw [hn, hr]
    exact C.2.2
  let e : Subtype (P v) ≃ Subtype (P v') :=
    ⟨g f hf, g f.symm (gram_symm f hf),
      fun C => Subtype.ext (image_symm_image f C.2.1.1),
      fun C => Subtype.ext (image_symm_image f.symm C.2.1.1)⟩
  let weight (C : Set (Vec n)) := padicValNat 2 (rk C + 1)
  change (∑ᶠ (C : Set (Vec n)) (_ : P v C), weight C) =
    ∑ᶠ (C : Set (Vec n)) (_ : P v' C), weight C
  rw [← finsum_subtype_eq_finsum_cond (f := weight) (P v),
    ← finsum_subtype_eq_finsum_cond (f := weight) (P v')]
  calc
    (∑ᶠ C : Subtype (P v), weight C.val) =
        ∑ᶠ C : Subtype (P v), weight (e C).val := by
      congr 1
      funext C
      change padicValNat 2 (rk C.val + 1) = padicValNat 2 (rk (imageRoots f C) + 1)
      rw [(image_invariants f hf C.2.1.1).2]
    _ = _ := finsum_comp_equiv e (f := fun C : Subtype (P v') => weight C.val)

private theorem b_le_one (v : SPerm n) (hn : 4 ≤ n) (hv : InD v) : bD v ≤ 1 := by
  have hs := (LCDNE.unitProof_DNE n v hn hv).1
  exact (Set.ncard_le_one hs.finite).mpr fun _ ha _ hb => hs ha hb

theorem b_eq_of_type_bit {v v' : SPerm n} (hn : 4 ≤ n) (hv : InD v) (hv' : InD v')
    (ht : SameType v v') (hk : kappa v = kappa v') : bD v = bD v' := by
  obtain ⟨f, hf⟩ := ht
  have hD : HasD v ↔ HasD v' :=
    ⟨hasD_image f hf, hasD_image f.symm (gram_symm f hf)⟩
  have hA := asum_eq_of_type f hf
  obtain ⟨form, onebit⟩ := P4P34.unitProof_P4P34
  by_cases h : HasD v
  · have h₁ := onebit n v hn hv h
    have h₂ := onebit n v' hn hv' (hD.mp h)
    change (bD v = 1 ↔ kappa v = ((Asum v / 2 : ℕ) : ℤ) % 2) at h₁
    change (bD v' = 1 ↔ kappa v' = ((Asum v' / 2 : ℕ) : ℤ) % 2) at h₂
    rw [hk, hA] at h₁
    have he := h₁.trans h₂.symm
    have hb := b_le_one v hn hv
    have hb' := b_le_one v' hn hv'
    omega
  · exact ((form n v hn hv).2 h).trans ((form n v' hn hv').2 (mt hD.mpr h)).symm

theorem b_eq_of_type_charpoly {v v' : SPerm n} (hn : 4 ≤ n)
    (hv : InD v) (hv' : InD v') (hc : (matV v).charpoly = (matV v').charpoly)
    (ht : SameType v v') : bD v = bD v' := by
  apply b_eq_of_type_bit hn hv hv' ht
  simp only [kappa, DdetW, hc]

private theorem dot_comm (x y : Vec n) : dot x y = dot y x := by
  simp only [dot, mul_comm]

private theorem dot_sub_left (x y z : Vec n) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

private theorem dot_smul_right (x y : Vec n) (a : ℝ) : dot x (a • y) = a * dot x y := by
  rw [dot_comm x, dot_smul_left, dot_comm y]

private theorem dot_self_zero {x : Vec n} (h : dot x x = 0) : x = 0 :=
  dotProduct_self_eq_zero.mp h

private noncomputable def realAction (v : SPerm n) : Module.End ℝ (Vec n) :=
  ((matV v).map (Int.castRingHom ℝ)).toLin'

private theorem realAction_apply (v : SPerm n) (x : Vec n) : realAction v x = act v x := by
  funext i
  rw [realAction, Matrix.toLin'_apply]
  change (∑ j, ((matV v).map (Int.castRingHom ℝ)) i j * x j) = _
  rw [Finset.sum_eq_single (v.σ.symm i)]
  · simp [Matrix.map_apply, matV, act]
  · intro j _ hj
    have hij : v.σ j ≠ i := fun h => hj (v.σ.eq_symm_apply.mpr h)
    simp [Matrix.map_apply, matV, hij]
  · simp

private theorem square_fixed_of_sign {v : SPerm n} {x : Vec n}
    (h : act v x = x ∨ act v x = -x) : act v (act v x) = x := by
  rcases h with h | h
  · exact (congrArg (act v) h).trans h
  · calc
      act v (act v x) = act v (-x) := congrArg (act v) h
      _ = -(act v x) := by funext i; simp [act]
      _ = x := by rw [h, neg_neg]

private theorem move_orthogonal (v : SPerm n) (y x : Vec n)
    (hx : act v (act v x) = x) : dot (act v (act v y) - y) x = 0 := by
  have h := dot_act v (act v y) (act v x)
  rw [hx, dot_act] at h
  rw [dot_sub_left, h, sub_self]

private theorem move_axis_formula (v : SPerm n) (i : Fin n) :
    act v (act v (axis i)) - axis i =
      ((v.ε i : ℝ) * (v.ε (v.σ i) : ℝ)) • axis (v.σ (v.σ i)) - axis i := by
  rw [act_axis v i, act_smul, act_axis, smul_smul]

private theorem move_axis_in_span (v : SPerm n) (i : Fin n) :
    act v (act v (axis i)) - axis i ∈ Submodule.span ℝ (Zr v) := by
  have hs (k : Fin n) : Sign ((v.ε k : ℝ) * (v.ε (v.σ k) : ℝ)) := by
    rcases v.hε k with h | h <;> rcases v.hε (v.σ k) with h' | h' <;> norm_num [Sign, h, h']
  by_cases hi : v.σ (v.σ i) = i
  · rcases hs i with hp | hm
    · rw [move_axis_formula, hi, hp, one_smul, sub_self]
      exact Submodule.zero_mem _
    -- In the negative two-cycle, both axes are orthogonal to every sign eigenvector.
    · have hji : v.σ i ≠ i := by
        intro h
        rw [h] at hm
        rcases v.hε i with he | he <;> norm_num [he] at hm
      have hz (k : Fin n) (hk : v.σ (v.σ k) = k)
          (hneg : (v.ε k : ℝ) * (v.ε (v.σ k) : ℝ) = -1) (x : Vec n)
          (hx : act v x = x ∨ act v x = -x) : dot (axis k) x = 0 := by
        have h := move_orthogonal v (axis k) x (square_fixed_of_sign hx)
        rw [move_axis_formula, hk, hneg, dot_sub_left, dot_smul_left] at h
        linarith
      have hj : v.σ (v.σ (v.σ i)) = v.σ i := congrArg v.σ hi
      have hmj : (v.ε (v.σ i) : ℝ) * (v.ε (v.σ (v.σ i)) : ℝ) = -1 := by
        rw [hi, mul_comm, hm]
      have hr (b : ℝ) (hb : Sign b) : root i (v.σ i) 1 b ∈ Zr v := by
        refine ⟨⟨i, v.σ i, hji.symm, 1, b, Or.inl rfl, hb, rfl⟩, ?_⟩
        intro x hx
        rw [root, dot_add_left, dot_smul_left, dot_smul_left, hz i hi hm x hx,
          hz (v.σ i) hj hmj x hx]
        simp
      rw [move_axis_formula, hi, hm]
      have hr₁ : root i (v.σ i) 1 1 ∈ Submodule.span ℝ (Zr v) :=
        Submodule.subset_span (hr 1 (Or.inl rfl))
      have hr₂ : root i (v.σ i) 1 (-1) ∈ Submodule.span ℝ (Zr v) :=
        Submodule.subset_span (hr (-1) (Or.inr rfl))
      convert (Submodule.span ℝ (Zr v)).neg_mem
        ((Submodule.span ℝ (Zr v)).add_mem hr₁ hr₂) using 1
      simp only [root, one_smul, neg_smul]
      abel
  · have he : act v (act v (axis i)) - axis i =
        root (v.σ (v.σ i)) i ((v.ε i : ℝ) * (v.ε (v.σ i) : ℝ)) (-1) := by
      rw [move_axis_formula]
      simp [root, sub_eq_add_neg]
    apply Submodule.subset_span
    refine ⟨?_, fun x hx => move_orthogonal v _ x (square_fixed_of_sign hx)⟩
    rw [he]
    exact ⟨_, i, hi, _, -1, hs i, Or.inr rfl, rfl⟩

private theorem square_kernel (A : Module.End ℝ (Vec n)) :
    LinearMap.ker (A ^ 2 - 1) = A.eigenspace 1 ⊔ A.eigenspace (-1) := by
  have happ (x : Vec n) : (A ^ 2 - 1 : Module.End ℝ (Vec n)) x = A (A x) - x := by
    simp only [pow_two, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply]
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, happ, sub_eq_zero] at hx
    rw [Submodule.mem_sup]
    refine ⟨(2 : ℝ)⁻¹ • (x + A x), ?_, (2 : ℝ)⁻¹ • (x - A x), ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, map_smul, map_add, hx, one_smul, add_comm (A x) x]
    · rw [Module.End.mem_eigenspace_iff, map_smul, map_sub, hx, neg_one_smul, ← smul_neg, neg_sub]
    · funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · apply sup_le
    · intro x hx
      rw [Module.End.mem_eigenspace_iff, one_smul] at hx
      rw [LinearMap.mem_ker, happ, sub_eq_zero]
      exact (congrArg A hx).trans hx
    · intro x hx
      rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hx
      rw [LinearMap.mem_ker, happ, sub_eq_zero]
      calc
        A (A x) = A (-x) := congrArg A hx
        _ = x := by rw [map_neg, hx, neg_neg]

private theorem rank_residual (v : SPerm n) :
    rk (Zr v) = n - Module.finrank ℝ ((realAction v).eigenspace 1) -
      Module.finrank ℝ ((realAction v).eigenspace (-1)) := by
  let A := realAction v
  let T : Module.End ℝ (Vec n) := A ^ 2 - 1
  let B := Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) ℝ)
  have hB (x y : Vec n) : B x y = dot x y := by
    rw [Matrix.toBilin'_apply', Matrix.one_mulVec]
    rfl
  have hnd : B.Nondegenerate := by
    constructor <;> intro x hx <;> exact dot_self_zero (by simpa only [hB] using hx x)
  have hT (x : Vec n) : T x = act v (act v x) - x := by
    simp only [T, A, pow_two, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      realAction_apply]
  -- Rank-nullity gives the same dimension to the range and the orthogonal complement of the kernel.
  have hl : LinearMap.range T ≤ Submodule.span ℝ (Zr v) := by
    rw [LinearMap.range_le_iff_comap, ← top_le_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change T ((Pi.basisFun ℝ (Fin n)) i) ∈ Submodule.span ℝ (Zr v)
    rw [Pi.basisFun_apply, hT]
    exact move_axis_in_span v i
  have hu : Submodule.span ℝ (Zr v) ≤ B.orthogonal (LinearMap.ker T) := by
    apply Submodule.span_le.mpr
    intro r hr
    change r ∈ B.orthogonal (LinearMap.ker T)
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun x hx => ?_)
    have hx' : x ∈ A.eigenspace 1 ⊔ A.eigenspace (-1) := (square_kernel A) ▸ hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
    rw [Module.End.mem_eigenspace_iff, one_smul] at hy
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hz
    have hy' : act v y = y := by simpa only [A, realAction_apply] using hy
    have hz' : act v z = -z := by simpa only [A, realAction_apply] using hz
    rw [hB, dot_add_left,
      dot_comm y r, dot_comm z r, hr.2 y (Or.inl hy'), hr.2 z (Or.inr hz'), add_zero]
  have hdis : Disjoint (A.eigenspace 1) (A.eigenspace (-1)) :=
    A.disjoint_genEigenspace (by norm_num) 1 1
  have hker := Submodule.finrank_sup_add_finrank_inf_eq (A.eigenspace 1) (A.eigenspace (-1))
  rw [hdis.eq_bot, finrank_bot, add_zero, ← square_kernel A] at hker
  change Module.finrank ℝ (LinearMap.ker T) = _ at hker
  have hr := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fin_fun, hker] at hr
  have h₁ := Submodule.finrank_mono hl
  have h₂ := Submodule.finrank_mono hu
  rw [LinearMap.BilinForm.finrank_orthogonal hnd, Module.finrank_fin_fun, hker] at h₂
  change Module.finrank ℝ (Submodule.span ℝ (Zr v)) =
    n - Module.finrank ℝ (A.eigenspace 1) - Module.finrank ℝ (A.eigenspace (-1))
  omega

private theorem sign_maxGen (v : SPerm n) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (realAction v).maxGenEigenspace s = (realAction v).eigenspace s := by
  let A := realAction v
  let T : Module.End ℝ (Vec n) := A - s • (1 : Module.End ℝ (Vec n))
  have hT (x : Vec n) : T x = act v x - s • x := by
    simp only [T, A, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      realAction_apply]
  have hs₂ : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ho {x : Vec n} (hx : T x = 0) (y : Vec n) : dot (T y) x = 0 := by
    have he := sub_eq_zero.mp ((hT x).symm.trans hx)
    have h := dot_act v y x
    rw [he, dot_smul_right] at h
    have hh := congrArg (fun a : ℝ => s * a) h
    change s * (s * dot (act v y) x) = s * dot y x at hh
    rw [← mul_assoc, hs₂, one_mul] at hh
    rw [hT, dot_sub_left, dot_smul_left, hh, sub_self]
  have hstable (k : ℕ) (x : Vec n) (hx : (T ^ k) x = 0) : T x = 0 := by
    induction k generalizing x with
    | zero => simpa using congrArg T hx
    | succ k ih =>
        have h := ih (T x) (by simpa only [pow_succ, Module.End.mul_apply] using hx)
        exact dot_self_zero (ho h x)
  refine le_antisymm ?_ Module.End.eigenspace_le_maxGenEigenspace
  intro x hx
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A s x).mp hx
  rw [Module.End.mem_eigenspace_iff, realAction_apply]
  exact sub_eq_zero.mp ((hT x).symm.trans (hstable k x hk))

private theorem finrank_sign_eigenspace (v : SPerm n) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Module.finrank ℝ ((realAction v).eigenspace (s : ℝ)) = (matV v).charpoly.rootMultiplicity s := by
  have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  rw [← sign_maxGen v (s : ℝ) hs', LinearMap.finrank_maxGenEigenspace_eq, realAction,
    Matrix.charpoly_toLin', Matrix.charpoly_map]
  exact (Polynomial.eq_rootMultiplicity_map (f := Int.castRingHom ℝ) Int.cast_injective s).symm

theorem p_eq_of_type {v v' : SPerm n} (ht : SameType v v') : pD v = pD v' := by
  obtain ⟨f, hf⟩ := ht
  have h := gram_rank f hf
  have hpos (w : SPerm n) :
      Module.finrank ℝ ((realAction w).eigenspace 1) = (matV w).charpoly.rootMultiplicity 1 := by
    calc
      _ = Module.finrank ℝ ((realAction w).eigenspace ((1 : ℤ) : ℝ)) :=
        congrArg (fun a : ℝ => Module.finrank ℝ ((realAction w).eigenspace a))
          (Int.cast_one (R := ℝ)).symm
      _ = _ := finrank_sign_eigenspace w 1 (Or.inl rfl)
  have hneg (w : SPerm n) :
      Module.finrank ℝ ((realAction w).eigenspace (-1)) = (matV w).charpoly.rootMultiplicity (-1) := by
    have hc : ((-1 : ℤ) : ℝ) = -1 := by norm_num
    calc
      _ = Module.finrank ℝ ((realAction w).eigenspace ((-1 : ℤ) : ℝ)) :=
        congrArg (fun a : ℝ => Module.finrank ℝ ((realAction w).eigenspace a)) hc.symm
      _ = _ := finrank_sign_eigenspace w (-1) (Or.inr rfl)
  simp only [rank_residual, hpos, hneg] at h
  exact congrArg (fun k : ℕ => k / 2) h

private def negativeFourCycle : SPerm 5 where
  σ := ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩
  ε := ![1, 1, 1, -1, -1]
  hε := by decide

private def twoNegativePairs : SPerm 5 where
  σ := ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩
  ε := ![1, -1, 1, -1, 1]
  hε := by decide

private theorem executable_cycles (v : SPerm n) :
    cycles v = (Finset.univ : Finset (Fin n)).image
      (fun i => Finset.univ.filter (v.σ.SameCycle i)) := rfl

private theorem neg_cycles_one :
    negEvenCycles negativeFourCycle = ({{0, 1, 2, 3}} : Finset (Finset (Fin 5))) := by
  have hc : cycles negativeFourCycle = {{0, 1, 2, 3}, {4}} := by
    rw [executable_cycles]
    decide
  unfold negEvenCycles
  rw [hc]
  decide

private theorem neg_cycles_two :
    negEvenCycles twoNegativePairs = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 5))) := by
  have hc : cycles twoNegativePairs = {{0, 1}, {2, 3}, {4}} := by
    rw [executable_cycles]
    decide
  unfold negEvenCycles
  rw [hc]
  decide

private theorem witness_roots (v : SPerm 5)
    (hv : negEvenCoords v = ({0, 1, 2, 3} : Finset (Fin 5))) :
    Zr v = {r | ∃ i j : Fin 5, i ≠ j ∧ i ≠ 4 ∧ j ≠ 4 ∧
      ∃ a b : ℝ, Sign a ∧ Sign b ∧ r = root i j a b} := by
  have hmem (i : Fin 5) : i ∈ negEvenCoords v ↔ i ≠ 4 := by
    rw [hv]
    fin_cases i <;> decide
  ext r
  constructor
  · intro hr
    obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hr.1
    have h := (root_E_iff ha hb hr).trans (hmem j)
    rw [hmem i] at h
    have hi : i ≠ 4 := by
      intro h4
      have h4' : j = 4 := by
        by_contra hj
        exact h.mpr hj h4
      exact hij (h4.trans h4'.symm)
    exact ⟨i, j, hij, hi, h.mp hi, a, b, ha, hb, rfl⟩
  · rintro ⟨i, j, hij, hi, hj, a, b, ha, hb, rfl⟩
    exact root_mem_Zr_of_E ((hmem i).mpr hi) ((hmem j).mpr hj) hij ha hb

theorem type_alone_counterexample :
    ∃ v v' : SPerm 5, InD v ∧ InD v' ∧ SameType v v' ∧ bD v ≠ bD v' := by
  have h₁ : InD negativeFourCycle := by unfold InD; decide
  have h₂ : InD twoNegativePairs := by unfold InD; decide
  have he₁ : negEvenCoords negativeFourCycle = ({0, 1, 2, 3} : Finset (Fin 5)) := by
    rw [negEvenCoords, neg_cycles_one]
    decide
  have he₂ : negEvenCoords twoNegativePairs = ({0, 1, 2, 3} : Finset (Fin 5)) := by
    rw [negEvenCoords, neg_cycles_two]
    decide
  have hZ := (witness_roots negativeFourCycle he₁).trans (witness_roots twoNegativePairs he₂).symm
  have hq₁ : qneg negativeFourCycle = 1 := by
    change (negEvenCycles negativeFourCycle).card = 1
    rw [neg_cycles_one]
    decide
  have hq₂ : qneg twoNegativePairs = 2 := by
    change (negEvenCycles twoNegativePairs).card = 2
    rw [neg_cycles_two]
    decide
  refine ⟨negativeFourCycle, twoNegativePairs, h₁, h₂, ?_, ?_⟩
  · unfold SameType
    rw [hZ]
    exact ⟨Equiv.refl _, fun _ _ => rfl⟩
  · have hne : bD negativeFourCycle ≠ 1 := by
      intro hb
      have h := ((LCDNE.unitProof_DNE 5 negativeFourCycle (by decide) h₁).2.1.mp hb).2
      rw [hq₁] at h
      exact (by decide : ¬ Even (1 : ℕ)) h
    have hb₁ : bD negativeFourCycle = 0 := by
      have hle := b_le_one negativeFourCycle (by decide) h₁
      omega
    have hb₂ : bD twoNegativePairs = 1 :=
      (LCDNE.unitProof_DNE 5 twoNegativePairs (by decide) h₂).2.1.mpr (by rw [hq₂]; decide)
    rw [hb₁, hb₂]
    decide

end HXP4P34RAux

theorem P4P34R.unitProof_P4P34R : P4P34R.UNIT_P4P34R := by
  refine ⟨?_, ?_, ?_, HXP4P34RAux.type_alone_counterexample⟩
  · intro n v v' hn hv hv' hc ht
    exact HXP4P34RAux.b_eq_of_type_charpoly hn hv hv' hc ht
  · intro n v v' _ _ _ ht
    exact HXP4P34RAux.p_eq_of_type ht
  · intro n v v' hn hv hv' ht hk
    exact HXP4P34RAux.b_eq_of_type_bit hn hv hv' ht hk
