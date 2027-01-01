/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base016.Main
public import Library.Base060.Main
public import Library.Base072.Lev
public import Library.Steps.Brg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P47U

open F16 Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}

noncomputable def faceCount (χ : Bicolouring cs) (k : ℕ) : ℕ :=
  ((gammaC χ).filter fun T => T.card = k).card

/-- The final sentence of the earlier paper on fixed complexes and folded associahedra, Proposition 4.7. This statement includes
every bicolouring, with no irreducibility or external theorem as a hypothesis. -/
def UNIT_P5P47FULL : Prop :=
  ∀ (I G : Type) [Fintype I] [DecidableEq I] (N : CoxeterMatrix I) [Group G] [Finite G]
    (sys : CoxeterSystem N G), Fintype.card I = 4 → ∀ col : Bicolouring sys,
    ¬ (faceCount col 0 = 1 ∧ faceCount col 1 = 15 ∧ faceCount col 2 = 61 ∧
       faceCount col 3 = 92 ∧ faceCount col 4 = 46)

end P5P47U

namespace P5P47U

/-- The first four positive-degree coefficients of two normalized factors,
with respective degree bounds one and three or two and two. -/
def ProductRow (v e t q : ℕ) : Prop :=
  (∃ a b c d : ℕ, v = b + a ∧ e = c + a*b ∧ t = d + a*c ∧ q = a*d) ∨
  (∃ a b c d : ℕ, v = b + a ∧ e = d + a*b + c ∧ t = a*d + c*b ∧ q = c*d)

private def res (x : ℕ) : Fin 3 := ⟨x % 3, Nat.mod_lt x (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem no13 :
    ∀ a b c d : Fin 3,
      (b.val + a.val) % 3 = 0 →
      (c.val + (a.val * b.val) % 3) % 3 = 1 →
      (d.val + (a.val * c.val) % 3) % 3 = 2 →
      (a.val * d.val) % 3 = 1 → False := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem no22 :
    ∀ a b c d : Fin 3,
      (b.val + a.val) % 3 = 0 →
      ((a.val * d.val) % 3 + (c.val * b.val) % 3) % 3 = 2 →
      (c.val * d.val) % 3 = 1 → False := by
  decide

theorem no_product : ¬ ProductRow 15 61 92 46 := by
  rintro (⟨a,b,c,d,hv,he,ht,hq⟩ | ⟨a,b,c,d,hv,_,ht,hq⟩)
  · have h1 : (b + a) % 3 = 0 := congrArg (fun n : ℕ => n % 3) hv.symm
    have h2 : (c + a*b) % 3 = 1 := congrArg (fun n : ℕ => n % 3) he.symm
    have h3 : (d + a*c) % 3 = 2 := congrArg (fun n : ℕ => n % 3) ht.symm
    have h4 : (a*d) % 3 = 1 := congrArg (fun n : ℕ => n % 3) hq.symm
    rw [Nat.add_mod] at h1
    rw [Nat.add_mod, Nat.mul_mod] at h2 h3
    rw [Nat.mul_mod] at h4
    exact no13 (res a) (res b) (res c) (res d) h1 h2 h3 h4
  · have h1 : (b + a) % 3 = 0 := congrArg (fun n : ℕ => n % 3) hv.symm
    have h3 : (a*d + c*b) % 3 = 2 := congrArg (fun n : ℕ => n % 3) ht.symm
    have h4 : (c*d) % 3 = 1 := congrArg (fun n : ℕ => n % 3) hq.symm
    rw [Nat.add_mod] at h1
    rw [Nat.add_mod, Nat.mul_mod a d, Nat.mul_mod c b] at h3
    rw [Nat.mul_mod] at h4
    exact no22 (res a) (res b) (res c) (res d) h1 h3 h4

/-- A two-factor convolution with the smaller rank first. -/
def Factorization (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (r s : ℕ) (A B : ℕ → ℕ), 0 < r ∧ r ≤ s ∧ r + s = n ∧ A 0 = 1 ∧ B 0 = 1 ∧
    (∀ i, r < i → A i = 0) ∧ (∀ i, s < i → B i = 0) ∧
    ∀ k, f k = ∑ i ∈ Finset.range (k+1), A i * B (k-i)

theorem product_of_factorization (f : ℕ → ℕ) (h : Factorization 4 f) :
    ProductRow (f 1) (f 2) (f 3) (f 4) := by
  obtain ⟨r,s,A,B,hr,hrs,hn,hA,hB,ha,hb,hf⟩ := h
  have e1 := hf 1
  have e2 := hf 2
  have e3 := hf 3
  have e4 := hf 4
  have ha3 := ha 3 (by omega)
  have ha4 := ha 4 (by omega)
  have hb4 := hb 4 (by omega)
  rcases (show r = 1 ∨ r = 2 by omega) with h1 | h2
  · have ha2 := ha 2 (by omega)
    norm_num [Finset.sum_range_succ, hA, hB, ha2, ha3, ha4, hb4] at e1 e2 e3 e4
    exact Or.inl ⟨A 1, B 1, B 2, B 3, e1, e2, e3, e4⟩
  · have hb3 := hb 3 (by omega)
    norm_num [Finset.sum_range_succ, hA, hB, ha3, ha4, hb3, hb4] at e1 e2 e3 e4
    exact Or.inr ⟨A 1, B 1, A 2, B 2, e1, e2, e3, e4⟩

theorem exclude (f : ℕ → ℕ)
    (hf : (∃ h : ℕ, 2 * f 1 = 4 * (h + 2)) ∨ Factorization 4 f) :
    ¬ (f 0 = 1 ∧ f 1 = 15 ∧ f 2 = 61 ∧ f 3 = 92 ∧ f 4 = 46) := by
  rintro ⟨_,hv,he,ht,hq⟩
  rcases hf with ⟨h,hh⟩ | h
  · omega
  · have hrow := product_of_factorization f h
    rw [hv,he,ht,hq] at hrow
    exact no_product hrow

end P5P47U

namespace P5P47U

open F16 Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}

theorem count_one (χ : Bicolouring cs) : faceCount χ 1 = (aPos cs).card := by
  classical
  have eq : ((gammaC χ).filter fun T => T.card = 1) =
      (aPos cs).image (fun x => ({x} : Finset (B →₀ ℝ))) := by
    ext T
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ht,hc⟩
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
      refine ⟨x,?_,rfl⟩
      exact ((F16.CpfApi.mem_gammaC_iff χ _).mp ht).1 (by simp)
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(F16.CpfApi.mem_gammaC_iff χ _).mpr (by simp [hx]), by simp⟩
  have inj : Function.Injective (fun x : B →₀ ℝ => ({x} : Finset (B →₀ ℝ))) := by
    intro i j h
    simpa using h
  unfold faceCount
  rw [eq, Finset.card_image_of_injective _ inj]

end P5P47U

namespace P5P47U

open F16 Classical

private theorem sum_levels (h n : ℕ) (c : ℕ → ℕ)
    (ends : c 0 + c (h+1) = n)
    (shift : ∀ i, i ≤ h+1 → c ((i+2) % (h+2)) = c i) :
    2 * (∑ i ∈ Finset.range (h+2), c i) = n * (h+2) := by
  have e : (h+1+2) % (h+2) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), show h+1+2-(h+2) = 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have wrap := shift (h+1) le_rfl
  rw [e] at wrap
  have pairs : ∀ i : ℕ, i ≤ h → c i + c (i+1) = n := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [show 0+1 = 1 by rfl, wrap]
      exact ends
    | succ i ih =>
      intro hi
      have he := shift i (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at he
      have prev := ih (by omega)
      change c (i+1) + c (i+2) = n
      rw [he, Nat.add_comm]
      exact prev
  have prefixSum : ∀ j : ℕ, j ≤ h+1 →
      2 * (∑ i ∈ Finset.range (j+1), c i) = n*j + c 0 + c j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [two_mul]
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have hp := pairs j (by omega)
      change 2 * (∑ i ∈ Finset.range ((j+1)+1), c i) = n*(j+1) + c 0 + c (j+1)
      rw [Finset.sum_range_succ, Nat.mul_add, prev, Nat.mul_add n j 1, Nat.mul_one]
      omega
  change 2 * (∑ i ∈ Finset.range ((h+1)+1), c i) = n * ((h+1)+1)
  rw [prefixSum (h+1) le_rfl, Nat.mul_add n (h+1) 1, Nat.mul_one]
  omega

/-- Counting adjacent levels gives twice the number of labels, with all
finite irreducible systems and both bicolourings covered at once. -/
theorem label_count {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (irr : IsIrreducible M)
    (χ : Bicolouring cs) :
    2 * (aPos cs).card = Fintype.card B * (χ.order + 2) := by
  classical
  have hl := F72.Rot.levelsL1_of cs irr χ
  let L (i : ℕ) := (aPos cs).filter (fun x => x ∈ lev χ i)
  have coeL (i : ℕ) (hi : i ≤ χ.order+1) :
      (L i : Set (B →₀ ℝ)) = lev χ i := by
    ext x
    simp only [L, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hl.1 i hi h, h⟩⟩
  have apart : (↑(Finset.range (χ.order+2)) : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj hne
    have hi' : i < χ.order + 2 := Finset.mem_range.mp hi
    have hj' : j < χ.order + 2 := Finset.mem_range.mp hj
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hne (F72.Lev.lev_unique cs irr χ (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 (by omega) (by omega))
  have cover : (Finset.range (χ.order+2)).biUnion L = aPos cs := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i,_,hx⟩
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      obtain ⟨i,⟨hi,hi'⟩,_⟩ := hl.2.1 x hx
      exact ⟨i,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hx,hi'⟩⟩
  have hcard := Finset.card_biUnion apart
  rw [cover] at hcard
  rw [hcard]
  apply sum_levels χ.order (Fintype.card B) (fun i => (L i).card)
  · have h0 : lev χ 0 = {x | ∃ i, χ.colour i = false ∧ x = -simpleRoot i} := by
      simp [lev]
    have both : L 0 ∪ L (χ.order+1) =
        (Finset.univ : Finset B).image (fun i => -simpleRoot i) := by
      ext x
      rw [Finset.mem_union, Finset.mem_image]
      change (x ∈ (L 0 : Set (B →₀ ℝ)) ∨ x ∈ (L (χ.order+1) : Set (B →₀ ℝ))) ↔ _
      rw [coeL 0 (by omega), coeL (χ.order+1) le_rfl, h0, (F44.top_levels cs χ hl).2]
      constructor
      · rintro (⟨i,_,hi⟩ | ⟨i,_,hi⟩)
        · exact ⟨i,Finset.mem_univ _,hi.symm⟩
        · exact ⟨i,Finset.mem_univ _,hi.symm⟩
      · rintro ⟨i,_,rfl⟩
        cases h : χ.colour i with
        | false => exact Or.inl ⟨i,h,rfl⟩
        | true => exact Or.inr ⟨i,h,rfl⟩
    have hinj : Function.Injective (fun i : B => -simpleRoot i) := by
      intro i j h
      by_contra hne
      have he := congrArg (fun x : B →₀ ℝ => x i) h
      simp [simpleRoot, hne, Ne.symm hne] at he
    have hdis : Disjoint (L 0) (L (χ.order+1)) :=
      apart (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega)
    rw [← Finset.card_union_of_disjoint hdis, both, Finset.card_image_of_injective _ hinj,
      Finset.card_univ]
  · intro i hi
    have hk : (i+2) % (χ.order+2) ≤ χ.order+1 :=
      Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    have he : (L i).image (Rphi χ) = L ((i+2) % (χ.order+2)) := by
      apply Finset.coe_injective
      rw [Finset.coe_image, coeL i hi, coeL _ hk, hl.2.2 i hi]
    rw [← he]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact (F44.Bridge.rphi_bijOn cs χ).injOn (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 hxy

end P5P47U

namespace P5P47U

open Classical

section Coeff
variable {V : Type} [DecidableEq V]

def coeff (K : Finset (Finset V)) (k : ℕ) : ℕ := (K.filter fun t => t.card = k).card

private theorem subset_union_eq {a b x y : Finset V} (hd : Disjoint a y)
    (h : a ∪ b = x ∪ y) : a ⊆ x := by
  intro z hz
  have h' : z ∈ x ∪ y := h ▸ Finset.mem_union.mpr (Or.inl hz)
  exact (Finset.mem_union.mp h').resolve_right (Finset.disjoint_left.mp hd hz)

private theorem convolution (K L R : Finset (Finset V))
    (dis : ∀ x ∈ L, ∀ y ∈ R, Disjoint x y)
    (join : ∀ s, s ∈ K ↔ ∃ x ∈ L, ∃ y ∈ R, x ∪ y = s) (k : ℕ) :
    coeff K k = ∑ i ∈ Finset.range (k+1), coeff L i * coeff R (k-i) := by
  let S := (L ×ˢ R).filter (fun z => z.1.card + z.2.card = k)
  have decom : S.card = (K.filter fun s => s.card = k).card := by
    apply Finset.card_bij (fun z _ => z.1 ∪ z.2)
    · rintro ⟨x,y⟩ hz
      obtain ⟨hxy,hk⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      exact Finset.mem_filter.mpr ⟨(join _).mpr ⟨x,hx,y,hy,rfl⟩,
        (Finset.card_union_of_disjoint (dis x hx y hy)).trans hk⟩
    · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hz' he
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      obtain ⟨hx',hy'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz').1
      change x ∪ y = x' ∪ y' at he
      have he' : y ∪ x = y' ∪ x' := by
        rw [Finset.union_comm y x, Finset.union_comm y' x', he]
      exact Prod.ext
        (Finset.Subset.antisymm (subset_union_eq (dis x hx y' hy') he)
          (subset_union_eq (dis x' hx' y hy) he.symm))
        (Finset.Subset.antisymm (subset_union_eq (dis x' hx' y hy).symm he')
          (subset_union_eq (dis x hx y' hy').symm he'.symm))
    · intro s hs
      obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hs
      obtain ⟨x,hx,y,hy,rfl⟩ := (join s).mp hs
      rw [Finset.card_union_of_disjoint (dis x hx y hy)] at hk
      exact ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hk⟩, rfl⟩
  have hm : Set.MapsTo (fun z : Finset V × Finset V => z.1.card)
      (↑S : Set (Finset V × Finset V)) (↑(Finset.range (k+1)) : Set ℕ) := by
    intro z hz
    have hk : z.1.card + z.2.card = k := (Finset.mem_filter.mp hz).2
    exact Finset.mem_range.mpr (by show z.1.card < k+1; omega)
  unfold coeff
  rw [← decom, Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : i < k+1 := Finset.mem_range.mp hi
  rw [← Finset.card_product]
  congr 1
  ext ⟨x,y⟩
  simp only [S, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,hk⟩,he⟩
    exact ⟨⟨hx,he⟩,⟨hy,by omega⟩⟩
  · rintro ⟨⟨hx,he⟩,⟨hy,hh⟩⟩
    exact ⟨⟨⟨hx,hy⟩,by omega⟩,he⟩

private theorem coeff_zero (K : Finset (Finset V)) (he : ∅ ∈ K) : coeff K 0 = 1 := by
  have h : (K.filter fun s => s.card = 0) = {∅} := by
    ext s
    simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun v => v.2, fun hs => ⟨hs.symm ▸ he,hs⟩⟩
  unfold coeff
  rw [h, Finset.card_singleton]

private theorem coeff_high (K : Finset (Finset V)) (r : ℕ)
    (hb : ∀ s ∈ K, s.card ≤ r) : ∀ i, r < i → coeff K i = 0 := by
  intro i hi
  unfold coeff
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hs
  have := hb s hm
  omega

/-- Any nontrivial join has a normalized convolution. A largest face bounds
each factor by adjoining the opposite part of that face. -/
theorem factor_from_join (n : ℕ) (K L R : Finset (Finset V))
    (big : ∃ s ∈ K, s.card = n) (bound : ∀ s ∈ K, s.card ≤ n)
    (lemp : ∅ ∈ L) (remp : ∅ ∈ R)
    (lpos : ∃ x ∈ L, 0 < x.card) (rpos : ∃ y ∈ R, 0 < y.card)
    (dis : ∀ x ∈ L, ∀ y ∈ R, Disjoint x y)
    (join : ∀ s, s ∈ K ↔ ∃ x ∈ L, ∃ y ∈ R, x ∪ y = s) :
    Factorization n (coeff K) := by
  obtain ⟨s,hs,hn⟩ := big
  obtain ⟨a,ha,b,hb,rfl⟩ := (join s).mp hs
  rw [Finset.card_union_of_disjoint (dis a ha b hb)] at hn
  have hl : ∀ x ∈ L, x.card ≤ a.card := by
    intro x hx
    have h := bound _ ((join _).mpr ⟨x,hx,b,hb,rfl⟩)
    rw [Finset.card_union_of_disjoint (dis x hx b hb)] at h
    omega
  have hr : ∀ y ∈ R, y.card ≤ b.card := by
    intro y hy
    have h := bound _ ((join _).mpr ⟨a,ha,y,hy,rfl⟩)
    rw [Finset.card_union_of_disjoint (dis a ha y hy)] at h
    omega
  rcases le_total a.card b.card with h | h
  · obtain ⟨x,hx,hpos⟩ := lpos
    exact ⟨a.card,b.card,coeff L,coeff R,lt_of_lt_of_le hpos (hl x hx),h,hn,
      coeff_zero L lemp, coeff_zero R remp, coeff_high L _ hl, coeff_high R _ hr,
      convolution K L R dis join⟩
  · obtain ⟨y,hy,hpos⟩ := rpos
    refine ⟨b.card,a.card,coeff R,coeff L,lt_of_lt_of_le hpos (hr y hy),h,by omega,
      coeff_zero R remp, coeff_zero L lemp, coeff_high R _ hr, coeff_high L _ hl,?_⟩
    apply convolution K R L (fun x hx y hy => (dis y hy x hx).symm)
    intro t
    rw [join t]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨y,hy,x,hx,Finset.union_comm _ _⟩
    · rintro ⟨y,hy,x,hx,rfl⟩
      exact ⟨x,hx,y,hy,Finset.union_comm _ _⟩

end Coeff

end P5P47U

namespace P5P47U

open F16 Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}

/-- Take one side of an orthogonal splitting of the simple roots.
Only cross compatibility is needed, with no assertion about a common rotation period. -/
private theorem split_labels [DecidableEq B] (χ : Bicolouring cs)
    (hne : Nonempty B) (hir : ¬ IsIrreducible M) :
    ∃ P : (B →₀ ℝ) → Prop, (∃ a ∈ aPos cs, P a) ∧ (∃ b ∈ aPos cs, ¬ P b) ∧
      ∀ x ∈ aPos cs, ∀ y ∈ aPos cs, P x → ¬ P y → Compat χ x y ∧ Compat χ y x := by
  classical
  obtain ⟨p,hp,⟨i,hi⟩,⟨j,hj⟩⟩ := HXBRGAux.exists_split M hne hir
  haveI := HXBRGAux.finite_restr cs hp
  haveI := HXBRGAux.finite_restr cs hp.neg
  let P (x : B →₀ ℝ) :=
    ∃ a ∈ aPos (HXBRGAux.restr M p).toCoxeterSystem, x = HXBRGAux.emb p a
  have neg (k : B) : -simpleRoot k ∈ aPos cs :=
    (F16.mem_aPos cs _).mpr (Or.inr ⟨k,rfl⟩)
  refine ⟨P, ⟨-simpleRoot i,neg i,?_⟩, ⟨-simpleRoot j,neg j,?_⟩,?_⟩
  · let v : {b // p b} := ⟨i,hi⟩
    refine ⟨-simpleRoot v,(F16.mem_aPos _ _).mpr (Or.inr ⟨v,rfl⟩),?_⟩
    rw [map_neg, HXBRGAux.simpleRoot_emb]
  · rintro ⟨u,_,he⟩
    obtain ⟨hj',_⟩ := (HXBRGAux.emb_eq_neg_simple u j).mp he.symm
    exact hj hj'
  · intro x _ y hy hx hn
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := (HXBRGAux.aPos_cases cs hp hy).resolve_left hn
    exact ⟨HXBRGAux.compat_cross cs hp hp.neg (fun _ h nh => nh h) χ hu v,
      HXBRGAux.compat_cross cs hp.neg hp (fun _ h => h) χ hv u⟩

/-- A reducible cluster complex gives two positive-degree factors.
Use an induced complex on either side of the split. -/
theorem factor_reducible [DecidableEq B] (χ : Bicolouring cs)
    (hne : Nonempty B) (hir : ¬ IsIrreducible M) :
    Factorization (Fintype.card B) (faceCount χ) := by
  classical
  obtain ⟨P,⟨a,ha,pa⟩,⟨b,hb,pb⟩,cross⟩ := split_labels χ hne hir
  let K := gammaC χ
  let L := K.filter (fun T => ∀ x ∈ T, P x)
  let R := K.filter (fun T => ∀ y ∈ T, ¬ P y)
  have hK := F16.gammaC_isComplex cs χ
  have single (x) (hx : x ∈ aPos cs) : ({x} : Finset (B →₀ ℝ)) ∈ K :=
    (F16.CpfApi.mem_gammaC_iff χ _).mpr (by simp [hx])
  have empty : (∅ : Finset (B →₀ ℝ)) ∈ K := hK.1
  have big : ∃ t ∈ K, t.card = Fintype.card B := by
    obtain ⟨t,ht,_,he⟩ := (F60.gamma_pure cs χ ∅ empty).2
    exact ⟨t,ht,he⟩
  refine factor_from_join _ K L R big (fun s hs => (F60.gamma_pure cs χ s hs).1)
    (Finset.mem_filter.mpr ⟨empty,by simp⟩) (Finset.mem_filter.mpr ⟨empty,by simp⟩)
    ⟨{a},Finset.mem_filter.mpr ⟨single a ha,by simp [pa]⟩,by simp⟩
    ⟨{b},Finset.mem_filter.mpr ⟨single b hb,by simp [pb]⟩,by simp⟩ ?_ ?_
  · intro x hx y hy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_filter.mp hy).2 z hz' ((Finset.mem_filter.mp hx).2 z hz)
  · intro t
    constructor
    · intro ht
      refine ⟨t.filter P, ?_, t.filter (fun z => ¬ P z), ?_,
        Finset.filter_union_filter_not_eq P t⟩
      · exact Finset.mem_filter.mpr ⟨hK.2 t ht _ (Finset.filter_subset _ _),
          fun _ hz => (Finset.mem_filter.mp hz).2⟩
      · exact Finset.mem_filter.mpr ⟨hK.2 t ht _ (Finset.filter_subset _ _),
          fun _ hz => (Finset.mem_filter.mp hz).2⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨hx,px⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,py⟩ := Finset.mem_filter.mp hy
      obtain ⟨sx,cx⟩ := (F16.CpfApi.mem_gammaC_iff χ x).mp hx
      obtain ⟨sy,cy⟩ := (F16.CpfApi.mem_gammaC_iff χ y).mp hy
      refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨Finset.union_subset sx sy,?_⟩
      intro u hu v hv hne'
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact cx u hu v hv hne'
      · exact (cross u (sx hu) v (sy hv) (px u hu) (py v hv)).1
      · exact (cross v (sx hv) u (sy hu) (px v hv) (py u hu)).2
      · exact cy u hu v hv hne'

end P5P47U

theorem P5P47U.unitProof_P5P47FULL : P5P47U.UNIT_P5P47FULL := by
  intro I G _ _ N _ _ sys hr col
  apply P5P47U.exclude (P5P47U.faceCount col)
  by_cases hi : F16.IsIrreducible N
  · left
    refine ⟨col.order,?_⟩
    have h := P5P47U.label_count sys hi col
    rw [hr] at h
    rw [P5P47U.count_one]
    exact h
  · right
    have hne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have h := P5P47U.factor_reducible col hne hi
    rw [hr] at h
    exact h
