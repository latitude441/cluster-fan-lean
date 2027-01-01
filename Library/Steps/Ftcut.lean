/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanchar
public import Library.Steps.Fantrans
public import Library.Steps.Carter
public import Library.Steps.Fandet
public import Library.Steps.P4rlen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FTCUT

open F1 F16 F74 Module FANCHAR
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

section Defs0
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The map `q` from `H` to `V` that sends the basis vector of each lift of a label of `C` to the root of this lift. -/
noncomputable def rootMap (χ : Bicolouring cs) (a : B → B →₀ ℝ) : HH B →ₗ[ℝ] (B →₀ ℝ) :=
  (Finsupp.linearCombination ℝ fun p : B × ℤ => lft χ p.2 (a p.1) : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))

/-- `r` is a transition element `r_s(C, D)`. -/
def IsTrans (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (s : ℤ) (r : W) : Prop :=
  ∀ (j : B) (m' : ℤ) (m : B → ℤ) (g : B → ℝ), s ≤ time χ (a' j) m' → time χ (a' j) m' ≤ s + χ.order + 1 →
    (∀ i, time χ (a' j) m' - χ.order ≤ time χ (a i) (m i) ∧ time χ (a i) (m i) ≤ time χ (a' j) m' + 1) →
    lft χ m' (a' j) = ∑ i, g i • lft χ (m i) (a i) →
    F16.CoxeterSystem.geometricRepresentation cs r (lft χ m' (xv χ (a' j))) =
      ∑ i, g i • (if s ≤ time χ (a i) (m i) then lft χ (m i) (xv χ (a i))
        else F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (lft χ (m i) (xv χ (a i))))

/-- The matrix `([E_ab]_m G_ab)` with polynomial entries in `m`. -/
noncomputable def brP (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : Matrix B B (Polynomial ℝ) :=
  Matrix.of fun i j => Polynomial.Chebyshev.S ℝ (Eab χ a a' i j - 1) * Polynomial.C (G i j)

end Defs0

/-- Let `a`, `a'` list two clusters `C`, `D` of a finite irreducible Coxeter system and let `G` be their window matrix. (1) For each integer `s` there is exactly one
transition element `r = r_s(C, D)`; the cut space `V_s` has finite dimension, the map `e_a ↦ root of a` is injective on `V_s`, its image of `V_s` is the image of `r - 1`,
`dim V_s` is the reflection length of `r`, and `det r = (-1)^(dim V_s)`. (2) `dim V_(s+1) + #(D at the time s) = dim V_s + #(C at the time s)`. (3) `dim V` is the sum of the times
of `D` minus the sum of the times of `C` in the window `[s, s+h+1]`, plus `(h+2) dim V_s`. (4) `dim V` and the degree of `det([E_ab]_m G_ab)` in `m` are both the sum of the
reflection lengths of `r_0, ..., r_(h+1)`.

Source: the paper "Cluster parking functions and the doubled cluster fan", Proposition 4.13.

Hand proof: The space H has two bases that are graded by the time: the lifts of C, and the lifts of D. The cut space
V_s is the set of the vectors that are combinations of lifts of C with times less than s and also of lifts of D with
times at least s.

(1) The transition element r_s exists and is unique by the library theorem. The vectors of V_s are supported in one
window of lifts of C, and the roots of such lifts are linearly independent, so the map to V is injective on V_s. The
formula for r_s on the vectors l_b shows that the image of V_s is the image of r_s - 1. By Carter's theorem the
dimension of this image is the least number of reflections whose product is r_s. So the determinant is (-1)^dim(V_s).

(2) In the step from s to s+1 the lifts of C at the time s are added to the first condition, and the lifts of D at the
time s are removed from the second. This changes the dimension by the difference of the two numbers.

(3) The dimension of V_s has the period h+2 in s, and the dimension of the whole space V is the sum of dim(V_p) over
one period. Write each term as dim(V_s) plus the steps of (2) and sum by parts. A lift of C at the time t is counted
for the s+h+1-t later places of the period, and a lift of D at the time t is subtracted for the same number. As both
clusters have n elements, the constants cancel, and the times of D minus the times of C remain.

(4) The sum of dim(V_p) over one period is the sum of the reflection lengths by (1). By the formula for the
characteristic polynomial, det([E_ab]_m G_ab) = det(G_ab) det(m - M), with det(G_ab) not 0. So its degree is dim(V).

Fidelity: The printed image is that of 1-r_s, which is the same space. The equation in (2) is written without
subtraction. The degree of det(m - M) is stated for the determinant of the matrix ([E_ab]_m G_ab), which differs by a
nonzero factor. For r_s = 1 the length is 0 and the cut space is 0. -/
def UNIT_FTCUT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (a a' : B → B →₀ ℝ), Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      (∀ s : ℤ, (∃! r : W, IsTrans χ a a' s r) ∧ ∀ r : W, IsTrans χ a a' s r →
        Module.Finite ℝ (cut χ a a' G s) ∧ Set.InjOn (rootMap χ a) (cut χ a a' G s) ∧
        (cut χ a a' G s).map (rootMap χ a) = LinearMap.range (F16.CoxeterSystem.geometricRepresentation cs r - LinearMap.id) ∧
        finrank ℝ (cut χ a a' G s) = PRINTBR.reflLen cs r ∧
        LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs r) = (-1) ^ finrank ℝ (cut χ a a' G s)) ∧
      (∀ s : ℤ, finrank ℝ (cut χ a a' G (s + 1)) + {j | ∃ m : ℤ, time χ (a' j) m = s}.ncard =
        finrank ℝ (cut χ a a' G s) + {i | ∃ m : ℤ, time χ (a i) m = s}.ncard) ∧
      (∀ (s : ℤ) (m m' : B → ℤ), (∀ i, s ≤ time χ (a i) (m i) ∧ time χ (a i) (m i) ≤ s + χ.order + 1) →
        (∀ j, s ≤ time χ (a' j) (m' j) ∧ time χ (a' j) (m' j) ≤ s + χ.order + 1) →
        (finrank ℝ (cutSeq χ a a' G) : ℤ) = ∑ j, time χ (a' j) (m' j) - ∑ i, time χ (a i) (m i) + ((χ.order : ℤ) + 2) * finrank ℝ (cut χ a a' G s)) ∧
      ∀ r : ℤ → W, (∀ s, IsTrans χ a a' s (r s)) →
        finrank ℝ (cutSeq χ a a' G) = ∑ s ∈ Finset.range (χ.order + 2), PRINTBR.reflLen cs (r s) ∧
        (brP χ a a' G).det.natDegree = ∑ s ∈ Finset.range (χ.order + 2), PRINTBR.reflLen cs (r s)

end FTCUT

namespace FTCUT

open Module FANCHAR

set_option linter.unusedSectionVars false

section Abs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]

/-- the vectors with times in `S`, for a basis with times -/
def SV (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) (S : ℤ → Prop) : Submodule ℝ H where
  carrier := {w | Sup b τ S w}
  add_mem' := fun hv hw => Sup.add hv hw
  zero_mem' := Sup.zero
  smul_mem' := fun r _ hw => Sup.smul r hw

theorem mem_SV {b : Basis (ι × ℤ) ℝ H} {τ : ι × ℤ → ℤ} {S : ℤ → Prop} {w : H} : w ∈ SV b τ S ↔ Sup b τ S w := Iff.rfl

theorem sup_basis (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) {S : ℤ → Prop} {p : ι × ℤ} (h : S (τ p)) : Sup b τ S (b p) := by
  intro q hq
  rw [Basis.repr_self, Finsupp.single_apply] at hq
  split_ifs at hq with h'
  · rwa [← h']
  · exact absurd rfl hq

theorem SV_eq_span (b : Basis (ι × ℤ) ℝ H) (τ : ι × ℤ → ℤ) (S : ℤ → Prop) : SV b τ S = Submodule.span ℝ (b '' {p | S (τ p)}) := by
  ext w
  exact (mem_sp (S := {t | S t})).symm

theorem fin_window (b : Basis (ι × ℤ) ℝ H) (α : ι → ℤ) {L : ℤ} (hL : 0 < L) (lo hi : ℤ) : Module.Finite ℝ (SV b (tm α L) fun t => lo ≤ t ∧ t < hi) := by
  rw [SV_eq_span]
  refine FiniteDimensional.span_of_finite ℝ (Set.Finite.image _ ?_)
  have : {p : ι × ℤ | lo ≤ tm α L p ∧ tm α L p < hi} = (fun p : ι × ℤ => (p.1, tm α L p)) ⁻¹' (Set.univ ×ˢ Set.Ico lo hi) := by
    ext p; simp
  rw [this]
  refine Set.Finite.preimage (Function.Injective.injOn ?_) (Set.finite_univ.prod (Set.finite_Ico lo hi))
  rintro ⟨i, m⟩ ⟨i', m'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  dsimp only at h1; subst h1
  simp only [tm, add_right_inj] at h2
  rw [mul_right_cancel₀ hL.ne' h2]

theorem fin_of_le {X Y : Submodule ℝ H} (h : X ≤ Y) [Module.Finite ℝ Y] : Module.Finite ℝ X :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- removal of one level lowers the dimension by the number of labels on the level -/
theorem lvl (b : Basis (ι × ℤ) ℝ H) (γ : ι → ℤ) {L : ℤ} (hL : 0 < L) (s : ℤ) (X Y : Submodule ℝ H) [Module.Finite ℝ X]
    (hY : ∀ w, w ∈ Y ↔ w ∈ X ∧ ∀ p, tm γ L p = s → b.repr w p = 0) (hX : ∀ p, tm γ L p = s → b p ∈ X) :
    finrank ℝ X = finrank ℝ Y + {i | ∃ m : ℤ, γ i + m * L = s}.ncard := by
  classical
  let J := {i : ι // ∃ m : ℤ, γ i + m * L = s}
  let n : J → ℤ := fun i => i.2.choose
  have hn : ∀ i : J, tm γ L (i.1, n i) = s := fun i => i.2.choose_spec
  let φ : X →ₗ[ℝ] (J → ℝ) := LinearMap.pi fun i => Finsupp.lapply (i.1, n i) ∘ₗ b.repr.toLinearMap ∘ₗ X.subtype
  have hφ : ∀ (w : X) (i : J), φ w i = b.repr w.1 (i.1, n i) := fun w i => rfl
  have huni : ∀ (p : ι × ℤ) (hp : tm γ L p = s), p = (p.1, n ⟨p.1, p.2, hp⟩) := fun p hp => by
    have := (hn ⟨p.1, p.2, hp⟩).trans hp.symm
    simp only [tm, add_right_inj] at this
    exact Prod.ext rfl (mul_right_cancel₀ hL.ne' this).symm
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨⟨∑ i : J, y i • b (i.1, n i), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hX _ (hn i))⟩, funext fun i => ?_⟩
    rw [hφ]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (Subtype.ext (Prod.mk.inj h).1)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hker : (LinearMap.ker φ).map X.subtype = Y := by
    ext w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine (hY _).2 ⟨x.2, fun p hp => ?_⟩
      rw [huni p hp]
      exact congrFun (LinearMap.mem_ker.1 hx) ⟨p.1, p.2, hp⟩
    · intro hw
      obtain ⟨h1, h2⟩ := (hY w).1 hw
      exact ⟨⟨w, h1⟩, LinearMap.mem_ker.2 (funext fun i => h2 _ (hn i)), rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, ← Submodule.finrank_map_subtype_eq X (LinearMap.ker φ), hker] at h1
  rw [← h1, add_comm]
  congr 1
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rfl

variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

local notation "τA" => tm α ((h : ℤ) + 2)
local notation "τB" => tm β ((h : ℤ) + 2)

/-- the cut space at `s` -/
def VS (bA bB : Basis (ι × ℤ) ℝ H) (α β : ι → ℤ) (h : ℕ) (s : ℤ) : Submodule ℝ H := SV bA (tm α (h + 2)) (fun t => t < s) ⊓ SV bB (tm β (h + 2)) (fun t => s ≤ t)

theorem mem_VS {s : ℤ} {w : H} : w ∈ VS bA bB α β h s ↔ InV bA bB α β h s w := Iff.rfl

include hd in
theorem fin_VS (s : ℤ) : Module.Finite ℝ (VS bA bB α β h s) := by
  have := fin_window bA α (Lp h) (s - h) s
  exact fin_of_le (Y := SV bA τA fun t => s - h ≤ t ∧ t < s) fun w hw p hp => ⟨B_ge hd hw.2 p hp, hw.1 p hp⟩

include hd in

theorem step (s : ℤ) : finrank ℝ (VS bA bB α β h (s + 1)) + {j | ∃ m : ℤ, β j + m * ((h : ℤ) + 2) = s}.ncard =
    finrank ℝ (VS bA bB α β h s) + {i | ∃ m : ℤ, α i + m * ((h : ℤ) + 2) = s}.ncard := by
  let X : Submodule ℝ H := SV bA τA (fun t => t < s + 1) ⊓ SV bB τB (fun t => s ≤ t)
  have hf : Module.Finite ℝ X := by
    have := fin_window bA α (Lp h) (s - h) (s + 1)
    exact fin_of_le (Y := SV bA τA fun t => s - h ≤ t ∧ t < s + 1) fun w hw p hp => ⟨B_ge hd hw.2 p hp, hw.1 p hp⟩
  rw [← lvl bB β (Lp h) s X (VS bA bB α β h (s + 1)), ← lvl bA α (Lp h) s X (VS bA bB α β h s)]
  · intro w
    constructor
    · intro hw
      refine ⟨⟨fun p hp => lt_trans (hw.1 p hp) (lt_add_one s), hw.2⟩, fun p hp => ?_⟩
      by_contra hne; exact absurd (hw.1 p hne) (by rw [hp]; exact lt_irrefl s)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun p hp => lt_of_le_of_ne (Int.lt_add_one_iff.1 (h1 p hp)) fun he => hp (h3 p he), h2⟩
  · intro p hp
    exact ⟨mem_SV.2 (sup_basis bA τA (by rw [hp]; exact lt_add_one s)), mem_SV.2 (A_ge hd (sup_basis bA τA (S := fun t => s ≤ t) (by rw [hp])))⟩
  · intro w
    constructor
    · intro hw
      refine ⟨⟨hw.1, fun p hp => le_trans (by linarith) (hw.2 p hp)⟩, fun p hp => ?_⟩
      by_contra hne; exact absurd (hw.2 p hne) (by rw [hp]; simp)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun p hp => Int.add_one_le_iff.2 (lt_of_le_of_ne (h2 p hp) fun he => hp (h3 p he.symm))⟩
  · intro p hp
    exact ⟨mem_SV.2 (B_lt hd (sup_basis bB τB (S := fun t => t < s + 1) (by rw [hp]; exact lt_add_one s))), mem_SV.2 (sup_basis bB τB (by rw [hp]))⟩

/-! the periodic sequences are the product of the cut spaces of one period -/

/-- the shift by `k` periods -/
noncomputable def Sh (b : Basis (ι × ℤ) ℝ H) (k : ℤ) : H →ₗ[ℝ] H := b.constr ℝ fun p => b (p.1, p.2 + k)

theorem Sh_basis (b : Basis (ι × ℤ) ℝ H) (k : ℤ) (i : ι) (m : ℤ) : Sh b k (b (i, m)) = b (i, m + k) := Basis.constr_basis _ _ _ _

theorem Sh_zero (b : Basis (ι × ℤ) ℝ H) (w : H) : Sh b 0 w = w := by
  have : Sh b 0 = LinearMap.id := b.ext fun p => by rw [show p = (p.1, p.2) from rfl, Sh_basis]; simp
  rw [this]; rfl

theorem Sh_succ {b : Basis (ι × ℤ) ℝ H} (hs : ∀ i m, sh (b (i, m)) = b (i, m + 1)) (k : ℤ) (w : H) : Sh b (k + 1) w = sh (Sh b k w) := by
  have : Sh b (k + 1) = sh ∘ₗ Sh b k := b.ext fun p => by
    rw [show p = (p.1, p.2) from rfl, Sh_basis, LinearMap.comp_apply, Sh_basis, hs, add_assoc]
  rw [this]; rfl

include hd in
theorem Sh_B (k : ℤ) (j : ι) (m : ℤ) : Sh bA k (bB (j, m)) = bB (j, m + k) := by
  induction k using Int.induction_on with
  | zero => rw [Sh_zero, add_zero]
  | succ n ih => rw [Sh_succ hd.shA, ih, hd.shB, add_assoc]
  | pred n ih =>
    have e := Sh_succ hd.shA (-(n : ℤ) - 1) (bB (j, m))
    rw [sub_add_cancel, ih, show m + -(n : ℤ) = (m + (-(n : ℤ) - 1)) + 1 by ring, ← hd.shB] at e
    have : sh (Sh bA (-(n : ℤ) - 1) (bB (j, m)) - bB (j, m + (-(n : ℤ) - 1))) = 0 := by rw [map_sub, e, sub_self]
    exact sub_eq_zero.1 (sh_inj hd.shA this)

theorem sup_Sh {b : Basis (ι × ℤ) ℝ H} {L : ℤ} {γ : ι → ℤ} {f : H →ₗ[ℝ] H} {k : ℤ} (hf : ∀ i m, f (b (i, m)) = b (i, m + k)) {S S' : ℤ → Prop} {w : H}
    (hw : Sup b (tm γ L) S w) (hS : ∀ t, S t → S' (t + k * L)) : Sup b (tm γ L) S' (f w) := by
  have h1 : w ∈ Submodule.comap f (SV b (tm γ L) S') := by
    have h2 : SV b (tm γ L) S ≤ Submodule.comap f (SV b (tm γ L) S') := by
      rw [SV_eq_span, Submodule.span_le]
      rintro _ ⟨⟨i, m⟩, hp, rfl⟩
      change Sup b (tm γ L) S' (f (b (i, m)))
      rw [hf]
      refine sup_basis b _ ?_
      have := hS _ hp
      simp only [tm] at this ⊢
      rwa [show γ i + (m + k) * L = γ i + m * L + k * L by ring]
    exact h2 hw
  exact h1

include hd in
theorem dim_VV : finrank ℝ (VV bA bB α β h sh) = ∑ s ∈ Finset.range (h + 2), finrank ℝ (VS bA bB α β h s) := by
  have hfin := fin_VS hd
  let ev : VV bA bB α β h sh →ₗ[ℝ] ((s : Fin (h + 2)) → VS bA bB α β h ((s : ℕ) : ℤ)) :=
    LinearMap.pi fun s => LinearMap.codRestrict _ ((LinearMap.proj ((s : ℕ) : ℤ)) ∘ₗ Submodule.subtype _) fun w => mem_VS.2 (w.2.1 _)
  have hev : ∀ w s, (ev w s).1 = w.1 ((s : ℕ) : ℤ) := fun w s => rfl
  have hinj : Function.Injective ev := by
    refine (injective_iff_map_eq_zero ev).2 fun w hw => Subtype.ext (per_zero hd.shA w.2.2 fun s h0 h1 => ?_)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := congrArg Subtype.val (congrFun hw ⟨n, by omega⟩)
    rwa [hev] at this
  have hsurj : Function.Surjective ev := by
    intro v
    have hr : ∀ t : ℤ, (t % ((h : ℤ) + 2)).toNat < h + 2 := fun t => by
      have := Int.emod_lt_of_pos t (Lp h); have := Int.emod_nonneg t (Lp h).ne'; omega
    have hv : ∀ x y : Fin (h + 2), x = y → (v x).1 = (v y).1 := by rintro x _ rfl; rfl
    let w : ℤ → H := fun t => Sh bA (t / ((h : ℤ) + 2)) (v ⟨_, hr t⟩).1
    have hw : w ∈ VV bA bB α β h sh := by
      refine ⟨fun t => ?_, fun t => ?_⟩
      · have e := (v ⟨_, hr t⟩).2
        have h1 := Int.toNat_of_nonneg (Int.emod_nonneg t (Lp h).ne')
        have h2 := Int.mul_ediv_add_emod t ((h : ℤ) + 2)
        simp only [h1] at e
        exact ⟨sup_Sh (S := fun u => u < t % ((h : ℤ) + 2)) (Sh_basis bA _) (mem_VS.1 e).1 fun u hu => by linarith [mul_comm ((h : ℤ) + 2) (t / (h + 2))],
          sup_Sh (S := fun u => t % ((h : ℤ) + 2) ≤ u) (Sh_B hd _) (mem_VS.1 e).2 fun u hu => by linarith [mul_comm ((h : ℤ) + 2) (t / (h + 2))]⟩
      · have e1 : (t + ((h : ℤ) + 2)) / ((h : ℤ) + 2) = t / ((h : ℤ) + 2) + 1 := by rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (Lp h).ne']
        have e2 : (t + ((h : ℤ) + 2)) % ((h : ℤ) + 2) = t % ((h : ℤ) + 2) := Int.add_emod_right _ _
        simp only [w, e1, Sh_succ hd.shA]
        rw [hv _ ⟨_, hr t⟩ (Fin.ext (by simp only [e2]))]
    refine ⟨⟨w, hw⟩, funext fun s => Subtype.ext ?_⟩
    rw [hev]
    have h1 : ((s : ℕ) : ℤ) / ((h : ℤ) + 2) = 0 := Int.ediv_eq_zero_of_lt (by positivity) (by have := s.2; omega)
    have h2 : ((s : ℕ) : ℤ) % ((h : ℤ) + 2) = (s : ℕ) := Int.emod_eq_of_lt (by positivity) (by have := s.2; omega)
    simp only [w, h1, Sh_zero]
    exact hv _ _ (Fin.ext (by simp only [h2, Int.toNat_natCast]))
  rw [(LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi_fintype, Fin.sum_univ_eq_sum_range (fun s => finrank ℝ (VS bA bB α β h (s : ℤ))) (h + 2)]

end Abs

end FTCUT

namespace FTCUT

open F1 F16 F74 Module FANCHAR
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

end Defs

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem rootMap_eA (a : B → B →₀ ℝ) (p : B × ℤ) : rootMap χ a (eA p) = lft χ p.2 (a p.1) := by
  change (Finsupp.linearCombination ℝ fun p : B × ℤ => lft χ p.2 (a p.1)) (Finsupp.single p 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

include hM in
theorem bases {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    ∃ bA bB : Basis (B × ℤ) ℝ (HH B), (∀ p, bA p = eA p) ∧ (∀ p, bB p = eB χ a a' G p) ∧
      Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) ∧
      (∀ s, cut χ a a' G s = VS bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order s) ∧
      cutSeq χ a a' G = VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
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
  have hsA : ∀ S w, w ∈ spA χ a S ↔ Sup bA (tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spA
    rw [show (eA : B × ℤ → HH B) = bA from funext fun p => (hA p).symm]; rfl
  have hsB : ∀ S w, w ∈ spB χ a a' G S ↔ Sup bB (tm (fun j => (levIdx χ (a' j) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spB
    rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]; rfl
  have hc : ∀ s, cut χ a a' G s = VS bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order s := fun s => by
    ext w
    unfold cut; rw [Submodule.mem_inf, hsA, hsB]; rfl
  refine ⟨bA, bB, hA, hB, hd, hc, ?_⟩
  ext w
  refine and_congr (forall_congr' fun s => ?_) Iff.rfl
  rw [hc]; rfl

include hM in
/-- the roots of the lifts in a window of length `h + 2` are linearly independent -/
theorem win_lin {a : B → B →₀ ℝ} (ha : Lists χ a) (t0 : ℤ) (m : B → ℤ)
    (hm : ∀ i, t0 ≤ time χ (a i) (m i) ∧ time χ (a i) (m i) < t0 + (χ.order + 2)) : LinearIndependent ℝ fun i => lft χ (m i) (a i) := by
  classical
  have hB := SGINST.base_of_cluster cs χ hM ha.2
  have hC := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hB
  let Gg := SGINST.gal cs χ hM
  let ψ : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => Gg.B (Gg.X (lft χ (m i) (a i)))
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun v hv => hC.span t0 v fun s h1 h2 x hx => ?_
    obtain ⟨x0, hx0, k, h3, rfl⟩ := (SGAL.mem_CL hB.rng0 hB.rng1).1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx0
    have hk : k = m i := by
      obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a i)) t0 (by positivity)
      have h2' : s < t0 + ((χ.order : ℤ) + 2) := h2
      have h3' : s = (levIdx χ (a i) : ℤ) + k * ((χ.order : ℤ) + 2) := h3
      have := hm i
      unfold time at this
      exact (hu k ⟨by linarith, by linarith⟩).trans (hu (m i) ⟨this.1, by linarith [this.2]⟩).symm
    subst hk
    exact congrFun hv i
  have hdim : finrank ℝ (B →₀ ℝ) = finrank ℝ (B → ℝ) := by simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨v, hv⟩ := hsurj g
  have h0 : ∑ i, g i * g i = 0 := by
    have h1 : Gg.B (Gg.X (∑ i, g i • lft χ (m i) (a i))) v = 0 := by rw [hg]; simp
    rw [map_sum, map_sum, LinearMap.sum_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    exact (congrFun hv i).symm
  intro i
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (g i)).1 h0 i (Finset.mem_univ i))

theorem xv_lft (m : ℤ) (v : B →₀ ℝ) (hM : IsIrreducible M) : SGINST.Xl cs χ (lft χ m v) = lft χ m (xv χ v) := (SGINST.deck cs χ hM).X_comm m v

set_option maxHeartbeats 2000000 in
/-- the cut space at `s` is mapped one to one onto the moved space of the transition element -/
theorem cut_image (hM : IsIrreducible M) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (s : ℤ) {r : W} (hr : IsTrans χ a a' s r) :
    Module.Finite ℝ (cut χ a a' G s) ∧ Set.InjOn (rootMap χ a) (cut χ a a' G s) ∧ (cut χ a a' G s).map (rootMap χ a) = PRINTBR.movSp cs r := by
  classical
  obtain ⟨bA, bB, hA, hB, hd, hc, -⟩ := bases cs χ hM ha ha' hG
  obtain ⟨G0, hP, -, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  have hexp : ∀ (j : B) (u : ℤ), lft χ u (a' j) = ∑ i, G i j • lft χ (u + num χ (a i) (a' j)) (a i) := fun j u => hP.lift_exp j u
  have htime : ∀ i j, (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧
      (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := fun i j => hP.time i j
  have hXs : ∀ v : B →₀ ℝ, xv χ v - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ v) = v := fun v => (SGINST.gal cs χ hM).X_sub v
  clear hP hu
  let α : B → ℤ := fun i => (levIdx χ (a i) : ℤ)
  let β : B → ℤ := fun j => (levIdx χ (a' j) : ℤ)
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hwin : ∀ (γ : B → ℤ) (t0 : ℤ), ∃ m : B → ℤ, ∀ i, (t0 ≤ tm γ ((χ.order : ℤ) + 2) (i, m i) ∧ tm γ ((χ.order : ℤ) + 2) (i, m i) < t0 + (χ.order + 2)) ∧
      ∀ k, t0 ≤ tm γ ((χ.order : ℤ) + 2) (i, k) → tm γ ((χ.order : ℤ) + 2) (i, k) < t0 + (χ.order + 2) → k = m i := by
    intro γ t0
    choose m hm hu using fun i => FANTRANS.lift_unique ((χ.order : ℤ) + 2) (γ i) t0 hL
    exact ⟨m, fun i => ⟨⟨(hm i).1, by have := (hm i).2; simp only [tm]; linarith⟩, fun k h1 h2 => hu i k ⟨h1, by simp only [tm] at h2; linarith⟩⟩⟩
  let q := rootMap χ a
  have hqA : ∀ i m, q (bA (i, m)) = lft χ m (a i) := fun i m => by rw [hA]; exact rootMap_eA cs χ a (i, m)
  have hqB : ∀ j m, q (bB (j, m)) = lft χ m (a' j) := fun j m => by
    rw [hB, hexp j m]; unfold eB; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hA, hqA]
  let P := tr bA (tm α ((χ.order : ℤ) + 2)) (fun t => t < s)
  -- the key equation
  have hT : ∀ i u, lft χ u (xv χ (a i)) - (if s ≤ time χ (a i) u then lft χ u (xv χ (a i))
        else F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (lft χ u (xv χ (a i)))) = q (P (bA (i, u))) := by
    intro i u
    by_cases hs : s ≤ time χ (a i) u
    · rw [ite_eq_left hs, show P (bA (i, u)) = 0 from (tr_basis bA _ _ _).trans (ite_eq_right (not_lt.2 hs)), sub_self, map_zero]
    · rw [ite_eq_right hs, show P (bA (i, u)) = bA (i, u) from (tr_basis bA _ _ _).trans (ite_eq_left (not_le.1 hs)), hqA, ← xv_lft cs χ _ _ hM]
      exact hXs _
  have hBx : ∀ j m', bB (j, m') = ∑ i, G i j • bA (i, m' + num χ (a i) (a' j)) := fun j m' => by
    rw [hB]; unfold eB; exact Finset.sum_congr rfl fun i _ => by rw [hA]
  have hwx : ∀ j m', lft χ m' (xv χ (a' j)) = ∑ i, G i j • lft χ (m' + num χ (a i) (a' j)) (xv χ (a i)) := by
    intro j m'
    rw [← xv_lft cs χ m' _ hM, hexp j m', map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul (SGINST.Xl cs χ) (G i j) _).trans (congrArg (fun v => G i j • v) (xv_lft cs χ (m' + num χ (a i) (a' j)) (a i) hM))
  have key : ∀ j m', s ≤ tm β ((χ.order : ℤ) + 2) (j, m') → tm β ((χ.order : ℤ) + 2) (j, m') < s + (χ.order + 2) →
      lft χ m' (xv χ (a' j)) - F16.CoxeterSystem.geometricRepresentation cs r (lft χ m' (xv χ (a' j))) = q (P (bB (j, m'))) := by
    intro j m' h1 h2
    have e3 := hr j m' (fun i => m' + num χ (a i) (a' j)) (fun i => G i j) h1 (by simp only [tm] at h2; unfold time; linarith) (fun i => by
      have h3 := htime i j
      unfold time
      constructor <;> linarith [h3.1, h3.2]) (hexp j m')
    rw [e3, hBx j m', map_sum, map_sum]
    conv_lhs => rw [hwx j m']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub, hT, map_smul, map_smul]
  rw [hc]
  refine ⟨fin_VS hd s, ?_, le_antisymm ?_ ?_⟩
  · -- the map is injective on the cut space
    obtain ⟨m, hm⟩ := hwin α (s - χ.order)
    have hli := win_lin cs χ hM ha (s - χ.order) m fun i => (hm i).1
    rw [Fintype.linearIndependent_iff] at hli
    have h0 : ∀ w ∈ VS bA bB α β χ.order s, q w = 0 → w = 0 := by
      intro w hw hq
      have e : w = ∑ i, bA.repr w (i, m i) • bA (i, m i) := by
        apply bA.repr.injective; ext ⟨i, k⟩
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hk : m i = k
          · rw [ite_eq_left (by rw [hk]), hk]; simp
          · rw [ite_eq_right (fun h' => hk (Prod.mk.inj h').2), smul_zero]
            by_contra hne
            have h1 := (mem_VS.1 hw).1 _ hne
            have h2 := B_ge hd (mem_VS.1 hw).2 _ hne
            exact hk ((hm i).2 k h2 (by linarith)).symm
        · intro i' _ hne; rw [ite_eq_right (fun h' => hne (Prod.mk.inj h').1), smul_zero]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have hz := hli (fun i => bA.repr w (i, m i)) (by
        rw [e, map_sum] at hq
        rw [← hq]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hqA])
      rw [e]
      exact Finset.sum_eq_zero fun i _ => by rw [show bA.repr w (i, m i) = 0 from hz i, zero_smul]
    intro v hv w hw hvw
    exact sub_eq_zero.1 (h0 _ (Submodule.sub_mem _ hv hw) (by rw [map_sub]; exact sub_eq_zero.2 hvw))
  · -- the image is in the moved space
    rintro _ ⟨w, hw, rfl⟩
    have hle : SV bB (tm β ((χ.order : ℤ) + 2)) (fun t => s ≤ t) ≤ Submodule.comap (q ∘ₗ P) (PRINTBR.movSp cs r) := by
      rw [SV_eq_span, Submodule.span_le]
      rintro _ ⟨⟨j, m'⟩, h1, rfl⟩
      change q (P (bB (j, m'))) ∈ PRINTBR.movSp cs r
      by_cases h2 : tm β ((χ.order : ℤ) + 2) (j, m') < s + (χ.order + 2)
      · rw [← key j m' h1 h2]
        refine ⟨-lft χ m' (xv χ (a' j)), ?_⟩
        rw [LinearMap.sub_apply, map_neg, LinearMap.id_apply]; abel
      · have : P (bB (j, m')) = 0 := tr_eq_zero ((hd.BA (j, m')).mono fun t ht => by rw [not_lt] at h2 ⊢; linarith [ht.2])
        rw [this, map_zero]; exact Submodule.zero_mem _
    have h1 : q (P w) ∈ PRINTBR.movSp cs r := Submodule.mem_comap.1 (hle (mem_SV.2 (mem_VS.1 hw).2))
    have h2 : P w = w := tr_eq_self (mem_VS.1 hw).1
    rwa [h2] at h1
  · -- the moved space is in the image
    obtain ⟨m, hm⟩ := hwin β s
    have hli := win_lin cs χ hM ha' s m fun i => (hm i).1
    have hli2 : LinearIndependent ℝ fun j => lft χ (m j) (xv χ (a' j)) := by
      have hinj : LinearMap.ker (SGINST.Xl cs χ) = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
        rw [← hXs v, show xv χ v = 0 from hv]; simp
      have := hli.map' _ hinj
      convert this using 1
      funext j; exact (xv_lft cs χ _ _ hM).symm
    have hspan := hli2.span_eq_top_of_card_eq_finrank' (by simp)
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span ℝ (Set.range fun j => lft χ (m j) (xv χ (a' j))) := by rw [hspan]; trivial
    have hle : Submodule.span ℝ (Set.range fun j => lft χ (m j) (xv χ (a' j))) ≤
        Submodule.comap (F16.CoxeterSystem.geometricRepresentation cs r - LinearMap.id) ((VS bA bB α β χ.order s).map q) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e := key j (m j) (hm j).1.1 (hm j).1.2
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply]
      rw [← neg_sub, e]
      refine Submodule.neg_mem _ ⟨P (bB (j, m j)), mem_VS.2 ⟨sup_tr _ _ _ _, ?_⟩, rfl⟩
      have e2 := tr_true bA (tm α ((χ.order : ℤ) + 2)) (S := fun t => t < s) (bB (j, m j))
      rw [show P (bB (j, m j)) = bB (j, m j) - tr bA (tm α ((χ.order : ℤ) + 2)) (fun t => ¬ t < s) (bB (j, m j)) from eq_sub_of_add_eq e2.symm]
      exact (sup_basis bB _ (hm j).1.1).sub (A_ge hd ((sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht))
    exact hle hx

end Main

end FTCUT

namespace FTCUT

open F1 F16 F74 Module FANCHAR
open HXT41 (levIdx)

section Num

theorem count_lt (n : ℕ) (s x : ℤ) (h1 : s ≤ x) (h2 : x < s + n) : ∑ k ∈ Finset.range n, (if x < s + (k : ℤ) then (1 : ℤ) else 0) = s + n - 1 - x := by
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, x = s + c := ⟨(x - s).toNat, by rw [Int.toNat_of_nonneg (by linarith)]; ring⟩
  have hc : c < n := by omega
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun k : ℕ => s + (c : ℤ) < s + (k : ℤ)) = Finset.Ioo c n := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo]
  omega

/-- summation by parts for a step law -/
theorem sum_step {ι : Type} [Fintype ι] (n : ℕ) (s : ℤ) (d : ℕ → ℤ) (x y : ι → ℤ) (hx : ∀ i, s ≤ x i ∧ x i < s + n) (hy : ∀ i, s ≤ y i ∧ y i < s + n)
    (hd : ∀ k : ℕ, k < n → d (k + 1) + ∑ j, (if y j = s + (k : ℤ) then (1 : ℤ) else 0) = d k + ∑ i, (if x i = s + (k : ℤ) then (1 : ℤ) else 0)) :
    ∑ k ∈ Finset.range n, d k = ∑ j, y j - ∑ i, x i + n * d 0 := by
  have h1 : ∀ k : ℕ, k ≤ n → d k = d 0 + ∑ i, (if x i < s + (k : ℤ) then (1 : ℤ) else 0) - ∑ j, (if y j < s + (k : ℤ) then (1 : ℤ) else 0) := by
    have hz : ∀ (z : ι → ℤ) (k : ℕ), ∑ i, (if z i < s + ((k + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) =
        ∑ i, (if z i < s + (k : ℤ) then (1 : ℤ) else 0) + ∑ i, (if z i = s + (k : ℤ) then (1 : ℤ) else 0) := by
      intro z k
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      split_ifs <;> omega
    have h0 : ∀ z : ι → ℤ, (∀ i, s ≤ z i ∧ z i < s + n) → ∑ i, (if z i < s + ((0 : ℕ) : ℤ) then (1 : ℤ) else 0) = 0 := fun z hz0 =>
      Finset.sum_eq_zero fun i _ => ite_eq_right (by have := (hz0 i).1; push_cast; omega)
    intro k
    induction k with
    | zero => intro _; rw [h0 x hx, h0 y hy]; ring
    | succ k ih =>
      intro hk
      have e1 := hd k (by omega)
      have e2 := ih (by omega)
      rw [hz x k, hz y k]
      linarith
  rw [Finset.sum_congr rfl fun k hk => h1 k (Finset.mem_range.1 hk).le, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.range n) (t := Finset.univ) (f := fun k j => if y j < s + (k : ℤ) then (1 : ℤ) else 0)]
  rw [Finset.sum_congr rfl fun i _ => count_lt n s (x i) (hx i).1 (hx i).2, Finset.sum_congr rfl fun i _ => count_lt n s (y i) (hy i).1 (hy i).2]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem per_sum (f : ℤ → ℤ) (L : ℕ) (hf : ∀ s, f (s + L) = f s) (s : ℤ) : ∑ k ∈ Finset.range L, f (s + (k : ℤ)) = ∑ k ∈ Finset.range L, f (k : ℤ) := by
  have h1 : ∀ s : ℤ, ∑ k ∈ Finset.range L, f (s + 1 + (k : ℤ)) = ∑ k ∈ Finset.range L, f (s + (k : ℤ)) := by
    intro s
    have e1 := Finset.sum_range_succ (fun k : ℕ => f (s + (k : ℤ))) L
    have e2 := Finset.sum_range_succ' (fun k : ℕ => f (s + (k : ℤ))) L
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at e2
    rw [hf] at e1
    have e3 : ∑ k ∈ Finset.range L, f (s + 1 + (k : ℤ)) = ∑ k ∈ Finset.range L, f (s + ((k : ℤ) + 1)) := Finset.sum_congr rfl fun k _ => by congr 1; ring
    linarith
  induction s using Int.induction_on with
  | zero => simp
  | succ n ih => rw [h1, ih]
  | pred n ih => rw [← ih, ← h1 (-(n : ℤ) - 1), sub_add_cancel]

end Num

section Per
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]
variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

include hd in
theorem dim_per (s : ℤ) : finrank ℝ (VS bA bB α β h (s + ((h : ℤ) + 2))) = finrank ℝ (VS bA bB α β h s) := by
  have hfin := fin_VS hd
  have hinv : ∀ w, sh (Sh bA (-1) w) = w := fun w => by rw [← Sh_succ hd.shA, neg_add_cancel, Sh_zero]
  refine le_antisymm ?_ ?_
  · let f : VS bA bB α β h (s + ((h : ℤ) + 2)) →ₗ[ℝ] VS bA bB α β h s := (Sh bA (-1)).restrict fun w hw =>
      mem_VS.2 ⟨sup_Sh (S := fun t => t < s + ((h : ℤ) + 2)) (Sh_basis bA (-1)) (mem_VS.1 hw).1 fun t ht => by linarith, sup_Sh (S := fun t => s + ((h : ℤ) + 2) ≤ t) (Sh_B hd (-1)) (mem_VS.1 hw).2 fun t ht => by linarith⟩
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy => Subtype.ext ?_
    have := congrArg (fun z => sh z.1) hxy
    change sh (Sh bA (-1) x.1) = sh (Sh bA (-1) y.1) at this
    rwa [hinv, hinv] at this
  · let f : VS bA bB α β h s →ₗ[ℝ] VS bA bB α β h (s + ((h : ℤ) + 2)) := sh.restrict fun w hw =>
      mem_VS.2 ⟨sup_sh hd.shA (mem_VS.1 hw).1 fun t ht => by linarith, sup_sh hd.shB (mem_VS.1 hw).2 fun t ht => by linarith⟩
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy => Subtype.ext ?_
    have h1 := congrArg Subtype.val hxy
    change sh x.1 = sh y.1 at h1
    exact sub_eq_zero.1 (sh_inj hd.shA (by rw [map_sub, h1, sub_self]))

end Per

section Unit

theorem det_G {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
    {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) : G.det ≠ 0 := by
  have hD := FANDET.unitProof_FANDET B W M cs hM χ
  obtain ⟨G1, hG1, -⟩ := hD.2.1 a a' ha ha'
  have hP := FANDET.pair cs χ hM ha ha' hG1
  obtain ⟨G0, -, -, -, hu⟩ := pr cs χ hM ha ha'
  have h1 : G1 = G := (hu G1 fun j => hP.exp' j).trans (hu G hG).symm
  exact h1 ▸ (hD.2.2.1 a a' ha ha' G1 hG1).1

theorem unitProof_FTCUT : UNIT_FTCUT := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' G hG
  have hT : ∀ s : ℤ, ∃! r : W, IsTrans χ a a' s r := fun s => (FANTRANS.unitProof_FANTRANS B W M cs hM χ a a' ha ha' s).2.2.2
  have hcar : ∀ (s : ℤ) (r : W), IsTrans χ a a' s r → finrank ℝ (cut χ a a' G s) = PRINTBR.reflLen cs r := by
    intro s r hr
    obtain ⟨hf, hi, hm⟩ := cut_image cs χ hM ha ha' hG s hr
    rw [CARTER.unitProof_CARTER.1 B W M cs r, ← hm]
    have h1 : Function.Injective ((rootMap χ a).domRestrict (cut χ a a' G s)) := fun x y h => Subtype.ext (hi x.2 y.2 h)
    rw [← LinearMap.range_domRestrict]
    exact (LinearMap.finrank_range_of_inj h1).symm
  have hdet : ∀ r : W, LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs r) = (-1 : ℝ) ^ PRINTBR.reflLen cs r := fun r =>
    (PaperIV.reflectionLengthStatement B W M cs r).1
  obtain ⟨bA, bB, hA, hB, hd, hc, hcs⟩ := bases cs χ hM ha ha' hG
  have hdim : finrank ℝ (cutSeq χ a a' G) = ∑ s ∈ Finset.range (χ.order + 2), finrank ℝ (cut χ a a' G (s : ℤ)) := by
    rw [hcs, dim_VV hd]
    exact Finset.sum_congr rfl fun s _ => by rw [hc]
  have hstep : ∀ s : ℤ, finrank ℝ (cut χ a a' G (s + 1)) + {j | ∃ m : ℤ, time χ (a' j) m = s}.ncard =
        finrank ℝ (cut χ a a' G s) + {i | ∃ m : ℤ, time χ (a i) m = s}.ncard := fun s => by
    rw [hc, hc]; exact step hd s
  have hgen : ∀ r : ℤ → W, (∀ s, IsTrans χ a a' s (r s)) → finrank ℝ (cutSeq χ a a' G) = ∑ s ∈ Finset.range (χ.order + 2), PRINTBR.reflLen cs (r s) := fun r hr => by
    rw [hdim]; exact Finset.sum_congr rfl fun s _ => hcar s _ (hr s)
  refine ⟨fun s => ⟨hT s, fun r hr => ?_⟩, hstep, fun s m m' hm hm' => ?_, fun r hr => ⟨hgen r hr, ?_⟩⟩
  · obtain ⟨hf, hi, hm⟩ := cut_image cs χ hM ha ha' hG s hr
    exact ⟨hf, hi, hm, hcar s r hr, by rw [hcar s r hr]; exact hdet r⟩
  · -- the dimension formula
    have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
    have hcard : ∀ (b : B → B →₀ ℝ) (n : B → ℤ), (∀ i, s ≤ time χ (b i) (n i) ∧ time χ (b i) (n i) ≤ s + χ.order + 1) → ∀ k : ℕ, k < χ.order + 2 →
        (({i | ∃ m : ℤ, time χ (b i) m = s + k}.ncard : ℕ) : ℤ) = ∑ i, (if time χ (b i) (n i) = s + (k : ℤ) then (1 : ℤ) else 0) := by
      intro b n hn k hk
      have e : {i | ∃ m : ℤ, time χ (b i) m = s + k} = {i | time χ (b i) (n i) = s + k} := by
        ext i
        refine ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨_, h⟩⟩
        obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (b i)) s hL
        have h1 := hu m ⟨by unfold time at h; rw [h]; linarith, by unfold time at h; rw [h]; linarith [show (k : ℤ) ≤ χ.order + 1 by omega]⟩
        have h2 := hu (n i) ⟨(hn i).1, by have := (hn i).2; unfold time at this; linarith⟩
        change time χ (b i) (n i) = s + k
        rw [h2, ← h1]; exact h
      rw [e, Set.ncard_eq_toFinset_card', Finset.sum_boole]
      congr 2
      ext i; simp
    -- the sum over the period from `s`
    obtain ⟨dc, hdc⟩ : ∃ dc : ℤ → ℤ, ∀ t, (finrank ℝ (cut χ a a' G t) : ℤ) = dc t := ⟨fun t => finrank ℝ (cut χ a a' G t), fun t => rfl⟩
    have hdp : ∀ t, dc (t + ((χ.order + 2 : ℕ) : ℤ)) = dc t := fun t => by
      rw [← hdc, ← hdc, hc, hc]; push_cast; exact_mod_cast dim_per hd t
    have hper : (finrank ℝ (cutSeq χ a a' G) : ℤ) = ∑ k ∈ Finset.range (χ.order + 2), dc (s + (k : ℤ)) := by
      rw [per_sum dc _ hdp s, hdim]; push_cast; exact Finset.sum_congr rfl fun k _ => hdc k
    rw [hper, hdc, sum_step (χ.order + 2) s (fun k => dc (s + (k : ℤ))) (fun i => time χ (a i) (m i)) (fun j => time χ (a' j) (m' j))
      (fun i => ⟨(hm i).1, by have := (hm i).2; push_cast; linarith⟩) (fun j => ⟨(hm' j).1, by have := (hm' j).2; push_cast; linarith⟩) fun k hk => ?_]
    · push_cast; rw [add_zero]
    · rw [← hcard a m hm k hk, ← hcard a' m' hm' k hk]
      have h1 : ((finrank ℝ (cut χ a a' G (s + k + 1)) + {j | ∃ m : ℤ, time χ (a' j) m = s + k}.ncard : ℕ) : ℤ) =
        ((finrank ℝ (cut χ a a' G (s + k)) + {i | ∃ m : ℤ, time χ (a i) m = s + k}.ncard : ℕ) : ℤ) := congrArg _ (hstep (s + k))
      push_cast at h1
      rw [hdc, hdc] at h1
      push_cast
      rw [← add_assoc]
      exact h1
  · -- the degree of the polynomial
    rw [← hgen r hr]
    obtain ⟨-, ⟨hf, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, hmain⟩ := pair_main cs χ hM ha ha' hG
    have hpoly : (brP χ a a' G).det = Polynomial.C G.det * LinearMap.charpoly (U + D) := by
      refine Polynomial.funext fun m => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← det_gen, ← (hmain U D hU hD).1 m, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [brP, brM]
    rw [hpoly, Polynomial.natDegree_C_mul (det_G cs χ hM ha ha' hG), LinearMap.charpoly_natDegree]

end Unit

end FTCUT
