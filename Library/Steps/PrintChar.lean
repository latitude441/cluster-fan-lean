/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The second equation of Proposition 4.4 for all `m ≥ 1`

Source: "Cluster parking functions and the doubled cluster fan", Proposition 4.4 and the sentence after its proof, "The proof gives the second equation for m = 1 too".
The file `Viii11m` of this library has this for `m ≥ 2`. The proofs here are the same proofs for `m ≥ 1`; the only place where `m ≥ 2` was used is the pair of
identities `K_inv`, `G_inv` (the two expansions are inverse to each other, Proposition 3.11), which are hypotheses here. They are proved for `m = 1` in the file
`PrintOne`.
-/

namespace PRINTCHAR

open F1 F16 FUSSPL VIII11M
open Module
open FANCHAR hiding Lp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Cha
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D S : Set (ℤ × B)} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

/-- `a~ = ∑_b K_ba b~` -/
def KInv (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G K : ℤ × B → ℤ × B → ℝ) : Prop :=
  ∀ a ∈ C, (Finsupp.single a 1 : ℤ × B →₀ ℝ) = ∑ b ∈ Wn χ m D a.1, K b a • tb χ m C G b

/-- the same identity from the side of `D` -/
def GInv (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G K : ℤ × B → ℤ × B → ℝ) : Prop :=
  ∀ b ∈ D, (Finsupp.single b 1 : ℤ × B →₀ ℝ) = ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • ∑ b' ∈ Wn χ m D a.1, K b' a • Finsupp.single b' 1

/-- for `m ≥ 2` the two identities are in the file `Viii11m` -/
theorem inv_two (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hK : IsK χ m C D K) :
    KInv χ m C D G K ∧ GInv χ m C D G K :=
  ⟨fun _ ha => K_inv χ hM hm2 hC hD h1 hG hK ha, fun _ hb => G_inv χ hM hm2 hC hD h1 hG hK hb⟩

/-- Lemma 11.7 (3), second part: the `b̃` are a basis of the space with the basis `ã` -/
theorem tb_basis (hM : IsIrreducible M) (hm : 1 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (kI : KInv χ m C D G K) (gI : GInv χ m C D G K) (hG : IsG χ m C D G) (hK : IsK χ m C D K) :
    LinearIndependent ℝ (fun b : D => tb χ m C G b) ∧ Submodule.span ℝ (Set.range fun b : D => tb χ m C G b) = Finsupp.supported ℝ ℝ C := by
  constructor
  · let ψ : (ℤ × B →₀ ℝ) →ₗ[ℝ] (ℤ × B →₀ ℝ) := Finsupp.linearCombination ℝ fun a => ∑ b' ∈ Wn χ m D a.1, K b' a • Finsupp.single b' 1
    refine LinearIndependent.of_comp ψ ?_
    have : (ψ ∘ fun b : D => tb χ m C G b) = fun b : D => (Finsupp.single (b : ℤ × B) 1 : ℤ × B →₀ ℝ) := by
      funext b
      rw [gI _ b.2]
      simp only [Function.comp_apply, tb, map_sum, map_smul, ψ, Finsupp.linearCombination_single, one_smul]
    rw [this]
    exact (Finsupp.linearIndependent_single_one ℝ (ℤ × B)).comp _ Subtype.val_injective
  · refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨b, rfl⟩
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℝ _ ((mem_Wn χ).1 ha).1)
    · rw [Finsupp.supported_eq_span_single]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, kI _ ha]
      exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, ((mem_Wn χ).1 hb).1⟩, rfl⟩)

/-- `(K_ba)` is the inverse matrix of `(G_ab)` -/
theorem GK_one (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hm : 1 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (kI : KInv χ m C D G K) (gI : GInv χ m C D G K) (hG : IsG χ m C D G) (hK : IsK χ m C D K)
    (hx : Enu χ st m C x) (hz : Enu χ st m D z) : Gm χ st m G x z * Km χ st m K x z = 1 := by
  -- the index of a lift
  let ix : ℤ × B → B → ℝ := fun a i => if SL χ st m (x i) a then 1 else 0
  let φ : (ℤ × B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := Finsupp.linearCombination ℝ ix
  have hφ : ∀ a, φ (Finsupp.single a 1) = ix a := fun a => by simp [φ]
  have hix : ∀ i s, ix (lif χ st m s (x i)) = fun j => if j = i then 1 else 0 := by
    intro i s; funext j
    simp only [ix]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; exact lif_SL χ s (x i)⟩ rfl rfl
    obtain ⟨k, -, hk⟩ := hx.2 _ (hx.1 i)
    rw [hk j (SL_trans hM χ hst h (SL_symm hM χ hst (lif_SL χ s (x i)))), hk i (SL_refl χ _)]
  have htb : ∀ j i, ∀ s, φ (tb χ m C G (lif χ st m s (z j))) i = Gm χ st m G x z i j := by
    intro j i s
    unfold tb
    rw [sum_Wn hM χ hst hC hx, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, hφ, hix, Pi.smul_apply, if_pos rfl, smul_eq_mul, mul_one]
      unfold Gm
      rw [Matrix.of_apply]
      set k := -(((z j).1 - s) / LL) with hk
      have e1 : lif χ st m s (z j) = shk χ st m k (z j) := rfl
      rw [e1, sh_fst', show (z j).1 + k * LL - LL + 1 = ((z j).1 - LL + 1) + k * LL by ring]
      have e2 := lif_sh hM χ hst (m := m) k 0 ((z j).1 - LL + 1) (x i)
      rw [sh_zero'] at e2
      rw [e2, G_sh hM χ hm hst hC hD hG k (hz.1 j) (lif_mem hM χ hC _ (hx.1 i))]
    · intro i' _ hne
      rw [map_smul, hφ, hix, Pi.smul_apply, if_neg hne.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  ext i i'
  have h2 := congrFun (congrArg φ (kI _ (hx.1 i'))) i
  rw [hφ, sum_Wn hM χ hst hD hz, map_sum, Finset.sum_apply] at h2
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h3 := congrFun (hix i' (x i').1) i
  rw [lif_eq hM χ hst (SL_refl χ _) ⟨le_rfl, by have := L_pos hM χ (m := m); omega⟩] at h3
  rw [h3] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, htb, smul_eq_mul, mul_comm]; rfl

theorem tb_sh (hM : IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hm : 1 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (hG : IsG χ m C D G) (hx : Enu χ st m C x) {b : ℤ × B} (hb : b ∈ D) (k : ℤ) :
    tb χ m C G (shk χ st m k b) = ∑ i, G (lif χ st m (b.1 - LL + 1) (x i)) b • Finsupp.single (shk χ st m k (lif χ st m (b.1 - LL + 1) (x i))) 1 := by
  unfold tb
  rw [sum_Wn hM χ hst hC hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (shk χ st m k b).1 - LL + 1 = (b.1 - LL + 1) + k * LL := by rw [sh_fst']; ring
  have e2 := lif_sh hM χ hst (m := m) k 0 (b.1 - LL + 1) (x i)
  rw [sh_zero'] at e2
  rw [e, e2, G_sh hM χ hm hst hC hD hG k hb (lif_mem hM χ hC _ (hx.1 i))]

/-- Proposition 11.8 -/
theorem mchar (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (kI : KInv χ m C D G K) (gI : GInv χ m C D G K) (hG : IsG χ m C D G) (hK : IsK χ m C D K) (hx0 : Enu χ st m C x) (hz0 : Enu χ st m D z) :
    (∀ s, ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w, IsPr χ m C D G s u w) ∧ Module.Finite ℝ (CutQ χ st m C D G) ∧
    ∃ U D' : Module.End ℝ (CutQ χ st m C D G), IsUpp χ st m C D G U ∧ IsDnn χ st m C D G D' ∧
      ∀ q μ : ℝ, (Mq (Gm χ st m G x z) (fun i j => Eab χ st m (x i) (z j)) q μ).det =
        (Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (CutQ χ st m C D G)) - U - D' - q • (U * D')) := by
  have hLp := L_pos hM χ (m := m)
  rw [Gm_norm hM χ hm hst hC hD hG hx0 hz0]
  simp only [fun i j => Eab_norm hM χ hst (m := m) (x i) (z j)]
  have hx := enu_lif hM χ hst hC hx0 0
  have hz := enu_lif hM χ hst hD hz0 0
  have hxw : ∀ i, 0 ≤ (lif χ st m 0 (x i)).1 ∧ (lif χ st m 0 (x i)).1 ≤ 0 + LL - 1 := fun i => lif_win hM χ 0 _
  generalize hx' : (fun i => lif χ st m 0 (x i)) = x' at hx
  generalize hz' : (fun j => lif χ st m 0 (z j)) = z' at hz
  have ex : ∀ i, lif χ st m 0 (x i) = x' i := fun i => congrFun hx' i
  have ez : ∀ i, lif χ st m 0 (z i) = z' i := fun i => congrFun hz' i
  simp only [ex, ez] at hxw ⊢
  clear hx' hz' ex ez hx0 hz0
  obtain ⟨li, sp⟩ := tb_basis χ hM hm hC hD h1 kI gI hG hK
  obtain ⟨bA, hA⟩ := bas_ex (C := C) χ hM hst hC hx (fun a => Finsupp.single a 1) ((Finsupp.linearIndependent_single_one ℝ (ℤ × B)).comp _ Subtype.val_injective)
    (by rw [Finsupp.supported_eq_span_single]; congr 1; ext v; simp)
  obtain ⟨bB, hB⟩ := bas_ex (C := C) χ hM hst hD hz (tb χ m C G) li sp
  have hL : ((m * χ.order : ℕ) : ℤ) + 2 = LL := by unfold Lp; push_cast; ring
  have sA := fun T w => sup_sp χ hM hst hC hx (v := fun a => Finsupp.single a 1) hA hL T w
  have sB := fun T w => sup_sp χ hM hst hD hz hB hL T w
  let j : ↥(Finsupp.supported ℝ ℝ C) →ₗ[ℝ] (ℤ × B →₀ ℝ) := (Finsupp.supported ℝ ℝ C).subtype
  let p : (ℤ × B →₀ ℝ) →ₗ[ℝ] ↥(Finsupp.supported ℝ ℝ C) := Finsupp.restrictDom ℝ ℝ C
  have hp : p ∘ₗ j = LinearMap.id := Finsupp.restrictDom_comp_subtype C
  have hp' : ∀ w, p (j w) = w := fun w => LinearMap.congr_fun hp w
  have hle : ∀ T, Asp C T ≤ Finsupp.supported ℝ ℝ C := fun T => Submodule.span_le.2 (by
    rintro _ ⟨a, ha, -, rfl⟩; exact Finsupp.single_mem_supported ℝ _ ha)
  have hleB : ∀ T, Bsp χ m C D G T ≤ Finsupp.supported ℝ ℝ C := fun T => Submodule.span_le.2 (by
    rintro _ ⟨b, hb, -, rfl⟩; rw [← sp]; exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)
  have hback : ∀ k ∈ Finsupp.supported ℝ ℝ C, j (p k) = k := fun k hk => congrArg j (hp' ⟨k, hk⟩)
  -- the shift on `ℋ`
  have hShA : ∀ i k, shH χ st m (bA (i, k) : ℤ × B →₀ ℝ) = (bA (i, k + 1) : ℤ × B →₀ ℝ) := fun i k => by
    rw [hA, hA, shH_s, sh_sh' hM χ hst, add_comm 1 k]
  have hShB : ∀ i k, shH χ st m (bB (i, k) : ℤ × B →₀ ℝ) = (bB (i, k + 1) : ℤ × B →₀ ℝ) := fun i k => by
    rw [hB, hB, tb_sh χ hM hst hm hC hD hG hx (hz.1 i), tb_sh χ hM hst hm hC hD hG hx (hz.1 i), map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, shH_s, sh_sh' hM χ hst, add_comm 1 k]
  let sh : ↥(Finsupp.supported ℝ ℝ C) →ₗ[ℝ] ↥(Finsupp.supported ℝ ℝ C) := bA.constr ℝ fun q => bA (q.1, q.2 + 1)
  have hshb : ∀ i k, sh (bA (i, k)) = bA (i, k + 1) := fun i k => by simp only [sh]; rw [Basis.constr_basis]
  have hsh : ∀ w, shH χ st m (j w) = j (sh w) := by
    have : shH χ st m ∘ₗ j = j ∘ₗ sh := bA.ext fun q => by
      obtain ⟨i, k⟩ := q
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hshb]; exact hShA i k
    exact fun w => LinearMap.congr_fun this w
  let κ : B → B → ℤ := fun i l => -(((x' i).1 - ((z' l).1 - LL + 1)) / LL)
  have hlif : ∀ i l, lif χ st m ((z' l).1 - LL + 1) (x' i) = shk χ st m (κ i l) (x' i) := fun i l => rfl
  have hBA : ∀ l n, bB (l, n) = ∑ i, Gm χ st m G x' z' i l • bA (i, n + κ i l) := by
    intro l n
    apply Subtype.ext
    rw [hB, tb_sh χ hM hst hm hC hD hG hx (hz.1 l), Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, hA, hlif, sh_sh' hM χ hst]; rfl
  have hd : Dat (H := ↥(Finsupp.supported ℝ ℝ C)) bA bB (fun i => (x' i).1) (fun i => (z' i).1) (m * χ.order) sh := by
    refine ⟨hshb, fun i k => Subtype.ext ((hsh _).symm.trans (hShB i k)), fun i => (hxw i).1, fun i => ?_, ?_, ?_⟩
    · have := (hxw i).2; rw [hL]; omega
    · rintro ⟨l, n⟩
      have hb := hD.sh _ (hz.1 l) n
      refine (sA {t | t ≤ (shk χ st m n (z' l)).1 ∧ (shk χ st m n (z' l)).1 - (m * χ.order : ℕ) ≤ t} _).2 ?_ |>.mono fun t ht => ?_
      · rw [hB]
        refine Submodule.sum_mem _ fun a ha => ?_
        by_cases h0 : G a (shk χ st m n (z' l)) = 0
        · rw [h0, zero_smul]; exact zero_mem _
        · have h2 := G_rng hM χ hC h1 hD.pl hG hb ha h0
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ((mem_Wn χ).1 ha).1, ⟨by linarith [h2.1], ?_⟩, rfl⟩)
          have h3 : (χ.order : ℤ) ≤ ((m * χ.order : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hm
          linarith [h2.2]
      · rw [hL]; exact ht
    · rintro ⟨i, n⟩
      have ha := hC.sh _ (hx.1 i) n
      refine (sB {t | (shk χ st m n (x' i)).1 ≤ t ∧ t ≤ (shk χ st m n (x' i)).1 + (m * χ.order : ℕ)} _).2 ?_ |>.mono fun t ht => ?_
      · rw [hA, kI _ ha]
        refine Submodule.sum_mem _ fun b hb => ?_
        by_cases h0 : K b (shk χ st m n (x' i)) = 0
        · rw [h0, zero_smul]; exact zero_mem _
        · have h2 := K_rng hM χ hD h1 hK ha hb h0
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ((mem_Wn χ).1 hb).1, ⟨by linarith [h2.1], ?_⟩, rfl⟩)
          have h3 : (χ.order : ℤ) ≤ ((m * χ.order : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hm
          linarith [h2.2]
      · rw [hL]; exact ht
  have hGr : ∀ i l n n', bA.repr (bB (l, n)) (i, n') = if n' = n + κ i l then Gm χ st m G x' z' i l else 0 := by
    intro i l n n'
    rw [hBA, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : n' = n + κ i l
      · rw [if_pos (by rw [h]), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (Prod.mk.inj h').2.symm), if_neg h, mul_zero]
    · intro i' _ hne
      rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg (fun h' => hne (Prod.mk.inj h').1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨r1, r0, U, D', r2, r3, r4⟩ := abs_char hd (j := j) hp' (Cu := Cut χ m C D G) (BB := fun s => Bsp χ m C D G (Set.Iio s)) (AA := fun s => Asp C (Set.Ici s))
    (fun s w => ⟨fun h => ⟨(sA (Set.Iio s) w).2 h.1, (sB (Set.Ici s) w).2 h.2⟩, fun h => ⟨(sA (Set.Iio s) w).1 h.1, (sB (Set.Ici s) w).1 h.2⟩⟩)
    (fun s k hk => hback k (hle _ hk.1)) (Sh := shH χ st m) hsh
    (fun s k => ⟨fun h => ⟨⟨k, hleB _ h⟩, (sB (Set.Iio s) _).2 h, rfl⟩, by rintro ⟨b, hb, rfl⟩; exact (sB (Set.Iio s) _).1 hb⟩)
    (fun s k => ⟨fun h => ⟨⟨k, hle _ h⟩, (sA (Set.Ici s) _).2 h, rfl⟩, by rintro ⟨b, hb, rfl⟩; exact (sA (Set.Ici s) _).1 hb⟩)
    hL.symm hGr
  refine ⟨fun s u hu => r1 s ⟨u, hu⟩, r0, U, D', fun s w w' h => r2 s w w' h.2, fun s w w' h => r3 s w w' h.2, fun q μ => ?_⟩
  rw [← r4 q μ]
  rfl

theorem K_loc (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (kI : KInv χ m C D G K) (gI : GInv χ m C D G K) (hG : IsG χ m C D G) (hK : IsK χ m C D K) (hx : Enu χ st m C x) (hz : Enu χ st m D z) :
    (∃! U, IsUpp χ st m C D G U) ∧ (∃! D', IsDnn χ st m C D G D') ∧
    ∀ U D', IsUpp χ st m C D G U → IsDnn χ st m C D G D' → ∀ q μ : ℝ,
      (Mq (Gm χ st m G x z) (fun i j => Eab χ st m (x i) (z j)) q μ).det =
        (Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (CutQ χ st m C D G)) - U - D' - q • (U * D')) := by
  obtain ⟨r1, -, U, D', r2, r3, r4⟩ := mchar χ hM hm hst hC hD h1 kI gI hG hK hx hz
  have hle : ∀ s, ∀ w : Cut χ m C D G s, (w : ℤ × B →₀ ℝ) ∈ Finsupp.supported ℝ ℝ C := fun s w => by
    have h : Asp C (Set.Iio s) ≤ Finsupp.supported ℝ ℝ C := Submodule.span_le.2 (by rintro _ ⟨a, ha, -, rfl⟩; exact Finsupp.single_mem_supported ℝ _ ha)
    exact h w.2.1
  have u1 : ∀ U', IsUpp χ st m C D G U' → U' = U := fun U' h => qo_ext fun s w => by
    obtain ⟨w', hw', -⟩ := r1 (s + 1) w (hle s w)
    exact (h s w ⟨w', hw'.1⟩ hw').trans (r2 s w ⟨w', hw'.1⟩ hw').symm
  have u2 : ∀ U', IsDnn χ st m C D G U' → U' = D' := fun U' h => qo_ext fun s w => by
    obtain ⟨w', hw', -⟩ := r1 (s - 1) w (hle s w)
    exact (h s w ⟨w', hw'.1⟩ hw').trans (r3 s w ⟨w', hw'.1⟩ hw').symm
  refine ⟨⟨U, r2, u1⟩, ⟨D', r3, u2⟩, fun U1 D1 h1 h2 => ?_⟩
  rw [u1 U1 h1, u2 D1 h2]; exact r4

end Cha

end PRINTCHAR
