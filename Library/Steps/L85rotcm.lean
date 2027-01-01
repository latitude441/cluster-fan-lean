/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotcm
public import Library.Base074.Main
public import Library.Base074.Act
public import Library.Base001.Main
public import Library.Base001.Glue
public import Library.Base010.Stellar
public import Library.Base011.Main
public import Library.Base011.Iso
public import Library.Base044.Main
public import Library.Base044.OptApi
public import Library.Base078.Main
public import Library.Base031.PureGlue
public import Library.Base009.Glue
public import Library.Base052.Shared
public import Library.Base009.Main
public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L85XR

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-! ## Lemma W -/

theorem altProd_succ_right {G : Type*} [Monoid G] (n : ℕ) : ∀ x y : G,
    altProd x y (n + 1) = altProd x y n * (if Even n then x else y) := by
  induction n with
  | zero => intro x y; simp [altProd]
  | succ n ih =>
    intro x y
    show x * altProd y x (n + 1) = x * altProd y x n * _
    rw [ih y x, mul_assoc]
    congr 2
    by_cases hn : Even n
    · have : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.2 hn
      simp [hn, this]
    · have : Even (n + 1) := by rw [Nat.even_add_one]; exact hn
      simp [hn, this]

/-- **Lemma W.** With `x² = y² = 1` and both alternating words of length `h` equal to `w₀`:
`w₀ · altProd x y m = altProd z z' (h - m)`, `z = x, z' = y` if `h` is odd and `z = y, z' = x` if `h` is even. -/
theorem lemmaW {G : Type*} [Group G] (x y w0 : G) (hx : x * x = 1) (hy : y * y = 1) (h : ℕ)
    (hxy : altProd x y h = w0) (hyx : altProd y x h = w0) :
    ∀ m : ℕ, m ≤ h → w0 * altProd x y m =
      altProd (if Odd h then x else y) (if Odd h then y else x) (h - m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [altProd, mul_one, Nat.sub_zero]
    by_cases ho : Odd h
    · simp [ho, hxy]
    · simp [ho, hyx]
  | succ m ih =>
    intro hm
    have hm' : m ≤ h := by omega
    rw [altProd_succ_right, ← mul_assoc, ih hm']
    have hk : h - m = (h - (m + 1)) + 1 := by omega
    rw [hk, altProd_succ_right, mul_assoc]
    have hlet : (if Even (h - (m + 1)) then (if Odd h then x else y) else (if Odd h then y else x)) =
        (if Even m then x else y) := by
      rcases Nat.even_or_odd h with he | ho
      · have hno : ¬ Odd h := Nat.not_odd_iff_even.2 he
        by_cases hme : Even m
        · have : ¬ Even (h - (m + 1)) := by
            intro h3
            have : Even (h - (m + 1) + (m + 1)) := by
              rw [Nat.sub_add_cancel hm]; exact he
            rw [Nat.even_add] at this
            have h4 := this.1 h3
            rw [Nat.even_add_one] at h4
            exact h4 hme
          simp [hno, hme, this]
        · have : Even (h - (m + 1)) := by
            have h5 : Even (h - (m + 1) + (m + 1)) := by rw [Nat.sub_add_cancel hm]; exact he
            rw [Nat.even_add] at h5
            exact h5.2 (by rw [Nat.even_add_one]; exact hme)
          simp [hno, hme, this]
      · by_cases hme : Even m
        · have : Even (h - (m + 1)) := by
            have h5 : Odd (h - (m + 1) + (m + 1)) := by rw [Nat.sub_add_cancel hm]; exact ho
            rcases Nat.even_or_odd (h - (m + 1)) with h6 | h6
            · exact h6
            · exfalso
              have h7 : Odd (m + 1) := by rw [Nat.odd_add_one]; exact Nat.not_odd_iff_even.2 hme
              have := Odd.add_odd h6 h7
              exact (Nat.not_even_iff_odd.2 h5) this
          simp [ho, hme, this]
        · have : ¬ Even (h - (m + 1)) := by
            intro h6
            have h5 : Odd (h - (m + 1) + (m + 1)) := by rw [Nat.sub_add_cancel hm]; exact ho
            have h7 : Even (m + 1) := by rw [Nat.even_add_one]; exact hme
            exact (Nat.not_even_iff_odd.2 h5) (Even.add h6 h7)
          simp [ho, hme, this]
    rw [hlet]
    by_cases hme : Even m
    · simp [hme, hx]
    · simp [hme, hy]

/-! ## The decoration and the gap under `R` -/

section Shift

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The exceptional labels: white simple roots and negative black simple roots. -/
def Exc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop :=
  (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ a = -simpleRoot i

open Classical in
/-- **The k shift.** `k(R a) = k a + 2`, plus `h + 2` on an exceptional label. -/
theorem kshift (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    k (Rphi χ a) = k a + 2 + (if Exc χ a then ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) else 0) := by
  classical
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have hbase : (⟨a, xv χ a⟩ : CPFVtx B) ∈ verts (cpf cs χ) :=
    (F44.Vert.mem_verts_cpf cs χ _).2 ⟨ha, 1, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
  have hrx0 := (F44.rx_eq cs χ hL _ hbase).1
  have htw := hk.2.2.1 a ha
  rw [hrx0] at htw
  have hx0 : xv χ a ≠ 0 := by
    intro h0
    have := F44.Bridge.xv_sub cs χ a
    rw [h0, map_zero, sub_zero] at this
    exact F16.Glue.root_ne_zero cs (F44.Vert.mem_roots_of_mem_aPos cs ha) this.symm
  have hneg : -xv χ a ≠ xv χ a := fun h => by
    apply hx0
    have : (2 : ℝ) • xv χ a = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  by_cases hexc : Exc χ a
  · have hexc' : (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ a = -simpleRoot i := hexc
    simp only [hexc', if_true] at htw
    rw [if_pos hexc]
    rcases htw with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 hneg
    · rw [h2]
  · have hexc' : ¬((∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ a = -simpleRoot i) := hexc
    simp only [hexc', if_false] at htw
    rw [if_neg hexc, add_zero]
    rcases htw with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact absurd h1.symm hneg

open Classical in
/-- **The gap shift.** Under `R` on both vertices, `|dk|` stays when both labels are of one kind, and becomes
`(h + 2) - |dk|` otherwise. -/
theorem absDk_shift (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {a b : B →₀ ℝ}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (y y' : B →₀ ℝ) :
    absDk χ k ⟨Rphi χ a, y⟩ ⟨Rphi χ b, y'⟩ =
      if (Exc χ a ↔ Exc χ b) then absDk χ k ⟨a, y⟩ ⟨b, y'⟩ else (χ.order + 2) - absDk χ k ⟨a, y⟩ ⟨b, y'⟩ := by
  classical
  haveI : NeZero (2 * (χ.order + 2)) := ⟨by omega⟩
  have hka := kshift cs hirr χ k hk ha
  have hkb := kshift cs hirr χ k hk hb
  unfold absDk
  simp only []
  rw [hka, hkb]
  set z := k b + 1 - k a with hz
  have hLval : ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))).val = χ.order + 2 := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have hzlt : z.val < 2 * (χ.order + 2) := ZMod.val_lt z
  by_cases hab : (Exc χ a ↔ Exc χ b)
  · rw [if_pos hab]
    have e : k b + 2 + (if Exc χ b then ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) else 0) + 1 -
        (k a + 2 + (if Exc χ a then ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) else 0)) = z := by
      by_cases h1 : Exc χ a
      · rw [if_pos h1, if_pos (hab.1 h1), hz]; ring
      · rw [if_neg h1, if_neg (fun h => h1 (hab.2 h)), hz]; ring
    rw [e]
  · rw [if_neg hab]
    have e : k b + 2 + (if Exc χ b then ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) else 0) + 1 -
        (k a + 2 + (if Exc χ a then ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) else 0)) = z + ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) := by
      by_cases h1 : Exc χ a
      · have h2 : ¬ Exc χ b := fun h => hab ⟨fun _ => h, fun _ => h1⟩
        rw [if_pos h1, if_neg h2, hz]
        have h2L : ((2 * (χ.order + 2) : ℕ) : ZMod (2 * (χ.order + 2))) = 0 := ZMod.natCast_self _
        have : ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) + ((χ.order + 2 : ℕ) : ZMod (2 * (χ.order + 2))) = 0 := by
          rw [← Nat.cast_add, ← two_mul]; exact h2L
        linear_combination (-1 : ZMod (2 * (χ.order + 2))) * this
      · have h2 : Exc χ b := by
          by_contra h2
          exact hab ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        rw [if_neg h1, if_pos h2, hz]; ring
    rw [e, ZMod.val_add, hLval]
    rcases Nat.lt_or_ge z.val (χ.order + 2) with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega : z.val + (χ.order + 2) < 2 * (χ.order + 2))]
      omega
    · have : (z.val + (χ.order + 2)) % (2 * (χ.order + 2)) = z.val - (χ.order + 2) := by
        rw [show z.val + (χ.order + 2) = (z.val - (χ.order + 2)) + 2 * (χ.order + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      omega

end Shift

/-! ## The pair lemma for `R` -/

section Pair

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

open HXT41 (levIdx)

open Classical in

theorem mixedAdj_rx (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ)) (hadj : mixedAdj cs χ ω k v w) :
    mixedAdj cs χ ω k (Rx χ v) (Rx χ w) := by
  classical
  obtain ⟨g, i, j, t, s, ht, hs, hgy, hgz⟩ := hadj
  let σ := CoxeterSystem.geometricRepresentation cs
  let U := fun e L => altProd (χ.prod e) (χ.prod (!e)) L
  let w0 := longest cs Set.univ
  let I := opp cs Set.univ
  let d := absDk χ k v w
  let L := d - 2
  have hmul (a b : W) (x : B →₀ ℝ) : σ (a * b) x = σ a (σ b x) :=
    F16.Glue.geometricRepresentation_mul_apply cs a b x
  have hsq : w0 * w0 = 1 := HXT71.longest_mul_longest cs
  have hneg (i : B) : σ w0 (ω i) = -ω (I i) := HXT71.longest_omega cs hω i
  have hII (i : B) : I (I i) = i := (F9.opp_univ_involutive cs).1 i
  have hva := ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1
  have hwa := ((F44.Vert.mem_verts_cpf cs χ w).mp hw).1
  have hci : χ.colour (I i) = if χ.order % 2 = 0 then χ.colour i else !χ.colour i :=
    F44.OptApi.l1_colour_opp cs hirr χ i
  have hcj : χ.colour (I j) = if χ.order % 2 = 0 then χ.colour j else !χ.colour j :=
    F44.OptApi.l1_colour_opp cs hirr χ j
  change σ g v.pt = t • ω i at hgy
  change σ g w.pt = s • σ (U (χ.colour i) L) (ω j) at hgz

  have hDEC := HXT41.eq_kDec_of_isDecoration cs hirr χ hk
  have hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) :=
    HXT41.levIdx_spec cs hirr χ
  have hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs :=
    HXT43.absDk_eq cs χ k hDEC hSPEC
  have hCOL : ∀ {v : CPFVtx B}, v ∈ verts (cpf cs χ) → ∀ (g : W) {i : B} {t : ℝ}, 0 < t →
      CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i → (χ.colour i = false ↔ Even (levIdx χ v.root)) :=
    fun {v} hv g {i} {t} ht h => HXT70.colour_label cs χ hω hSPEC (HXT42.lev_even cs hirr χ hω) (HXT42.lev_odd cs hirr χ hω) hv g ht h
  have hgw : σ ((U (χ.colour i) L)⁻¹ * g) w.pt = s • ω j := by
    rw [hmul, hgz, map_smul]
    exact congrArg (s • ·) (F16.Glue.geometricRepresentation_inv_apply_apply cs _ _)
  have hc1 := hCOL hv g ht hgy
  have hc2 := hCOL hw ((U (χ.colour i) L)⁻¹ * g) hs hgw
  have hpar : Even d ↔ χ.colour i ≠ χ.colour j := by
    have h70 : Even (absDk χ k v w) ↔ ¬(Even (levIdx χ v.root) ↔ Even (levIdx χ w.root)) :=
      HXT70.absDk_even_iff cs χ hABS hva hwa
    rw [show d = absDk χ k v w from rfl, h70, ← hc1, ← hc2]
    cases χ.colour i <;> cases χ.colour j <;> simp
  have hpflip (hd : d ≤ χ.order) :
      (Even (χ.order - d) ↔ χ.colour (I j) ≠ χ.colour i) ∧
      (Even (χ.order - d) ↔ χ.colour j ≠ χ.colour (I i)) := by
    rw [hci, hcj]
    exact HXT72.complement_parity χ.order d (χ.colour i) (χ.colour j) hd hpar
  have hfixi : σ (χ.prod (!χ.colour i)) (ω i) = ω i :=
    HXT71.prod_omega cs χ hω _ (by cases χ.colour i <;> decide)
  have hfixI : σ (χ.prod (!χ.colour (I i))) (ω (I i)) = ω (I i) :=
    HXT71.prod_omega cs χ hω _ (by cases χ.colour (I i) <;> decide)
  have hAW : ∀ e : Bool, U e χ.order = w0 := by
    have h : χ.AWWord := (F16.Glue.awWord_iff_F9 χ).mpr
      (F9.lemmaAW_word cs ((F16.Glue.isIrreducible_iff_F9 M).mp hirr) (F16.Glue.toF9 χ))
    intro e
    cases e
    · exact h.2
    · exact h.1
  have hdle : d ≤ χ.order + 2 := by
    show absDk χ k v w ≤ χ.order + 2
    unfold absDk
    omega
  have hRED := HXT71.altProd_succ_omega cs χ hω
  -- `R` on the two vertices
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have hRv := (F44.rx_eq cs χ hL v hv).1
  have hRw := (F44.rx_eq cs χ hL w hw).1
  have hDK := absDk_shift cs hirr χ k hk hva hwa
  have hDK' : absDk χ k (Rx χ v) (Rx χ w) =
      if (Exc χ v.root ↔ Exc χ w.root) then d else χ.order + 2 - d := by
    rw [hRv, hRw]
    exact hDK _ _
  by_cases hP : Exc χ v.root
  · by_cases hQ : Exc χ w.root
    · -- both points negated, the gap kept
      have hc : w0 * U (χ.colour i) L * w0 = U (χ.colour (I i)) L := by
        simpa only [hci] using HXT71.longest_conj_altProd cs hirr χ (χ.colour i) L
      have heq : w0 * U (χ.colour i) L = U (χ.colour (I i)) L * w0 := by
        calc
          _ = (w0 * U (χ.colour i) L * w0) * w0 := by simp only [mul_assoc, hsq, mul_one]
          _ = _ := by rw [hc]
      have hz : σ w0 (σ (U (χ.colour i) L) (ω j)) = -σ (U (χ.colour (I i)) L) (ω (I j)) := by
        rw [← hmul, heq, hmul, hneg, map_neg]
      have hd1 : absDk χ k (Rx χ v) (Rx χ w) = d := by rw [hDK', if_pos (iff_of_true hP hQ)]
      unfold mixedAdj
      rw [hd1, hRv, hRw]
      simp only [show ((∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i) from hP,
        show ((∃ i, χ.colour i = false ∧ w.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i) from hQ, if_true]
      refine ⟨w0 * g, I i, I j, t, s, ht, hs, ?_, ?_⟩
      · change σ (w0 * g) (-v.pt) = t • ω (I i)
        rw [hmul, map_neg, hgy, map_neg, map_smul, hneg, smul_neg, neg_neg]
      · change σ (w0 * g) (-w.pt) = s • σ (U (χ.colour (I i)) L) (ω (I j))
        rw [hmul, map_neg, hgz, map_neg, map_smul, hz, smul_neg, neg_neg]
    · -- the X+ point negated, the gap d becomes h + 2 - d
      have hd1 : absDk χ k (Rx χ v) (Rx χ w) = χ.order + 2 - d := by
        rw [hDK', if_neg (fun h => hQ (h.1 hP))]
      unfold mixedAdj
      rw [hd1, hRv, hRw]
      simp only [show ((∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i) from hP,
        show ¬((∃ i, χ.colour i = false ∧ w.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i) from hQ,
        if_true, if_false]
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · -- d = 0: the word of length h is w0
        have hL0 : L = 0 := by rw [show L = d - 2 from rfl, hd0]
        have hgz0 : σ g w.pt = s • ω j := by
          rw [hgz, hL0]; simp [U, altProd]
        refine ⟨w0 * g, I i, j, t, s, ht, hs, ?_, ?_⟩
        · change σ (w0 * g) (-v.pt) = t • ω (I i)
          rw [hmul, map_neg, hgy, map_neg, map_smul, hneg, smul_neg, neg_neg]
        · change σ (w0 * g) w.pt = s • σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j)
          rw [show χ.order + 2 - d - 2 = χ.order by omega, hAW, hmul, hgz0, map_smul]
      rcases Nat.lt_or_ge d (χ.order + 2) with hdlt | hdge
      · -- 1 <= d <= h + 1: as in the pair lemma for S
        have hd : 1 ≤ d ∧ d ≤ χ.order + 1 := ⟨hdpos, by omega⟩
        have hbound : L + 1 ≤ χ.order := by
          have h2 : d ≤ χ.order + 1 := hd.2
          have h3 : d - 2 + 1 ≤ χ.order := by
            rcases Nat.lt_or_ge d 2 with h4 | h4
            · rw [Nat.sub_eq_zero_of_le h4.le]
              exact Nat.one_le_iff_ne_zero.2 (fun h0 => by
                have := HXT71.longest_mul_longest cs
                exact absurd (orderOf_pos (χ.prod true * χ.prod false)) (by unfold Bicolouring.order at h0; omega))
            · calc d - 2 + 1 ≤ χ.order + 1 - 2 + 1 := Nat.add_le_add_right (Nat.sub_le_sub_right h2 2) 1
                _ ≤ χ.order := by omega
          exact h3
        have hleft : w0 * U (χ.colour i) L =
            χ.prod (!χ.colour (I i)) * U (χ.colour (I i)) (χ.order - L - 1) := by
          simpa only [hci] using HXT71.longest_mul_altProd cs hirr χ (χ.colour i) hbound
        have hprod : (χ.prod (!χ.colour (I i)) * w0) * U (χ.colour i) L =
            U (χ.colour (I i)) (χ.order - L - 1) := by
          rw [mul_assoc, hleft, ← mul_assoc, F44.Bridge.prod_mul_self cs χ, one_mul]
        have hshort : σ (U (χ.colour (I i)) (χ.order - L - 1)) (ω j) =
            σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j) :=
          HXT72.trim_word cs χ ω hRED _ _ d hd (fun hm => (hpflip hm).2)
        have hz : σ (χ.prod (!χ.colour (I i)) * w0) (σ (U (χ.colour i) L) (ω j)) =
            σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j) := by
          rw [← hmul, hprod, hshort]
        refine ⟨(χ.prod (!χ.colour (I i)) * w0) * g, I i, j, t, s, ht, hs, ?_, ?_⟩
        · change σ ((χ.prod (!χ.colour (I i)) * w0) * g) (-v.pt) = t • ω (I i)
          rw [hmul, map_neg, hgy, hmul, map_neg, map_smul, hneg, smul_neg, neg_neg, map_smul, hfixI]
        · change σ ((χ.prod (!χ.colour (I i)) * w0) * g) w.pt =
            s • σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j)
          rw [hmul, hgz, map_smul, hz]
      · -- d = h + 2: the word of length h is w0, and the new gap is 0
        have hdL : d = χ.order + 2 := le_antisymm hdle hdge
        have hLh : L = χ.order := by show d - 2 = χ.order; omega
        have hgzL : σ g w.pt = s • σ w0 (ω j) := by rw [hgz, hLh, hAW]
        refine ⟨w0 * g, I i, j, t, s, ht, hs, ?_, ?_⟩
        · change σ (w0 * g) (-v.pt) = t • ω (I i)
          rw [hmul, map_neg, hgy, map_neg, map_smul, hneg, smul_neg, neg_neg]
        · change σ (w0 * g) w.pt = s • σ (U (χ.colour (I i)) (χ.order + 2 - d - 2)) (ω j)
          rw [show χ.order + 2 - d - 2 = 0 by omega, hmul, hgzL, map_smul, ← hmul, hsq]
          simp [U, altProd, F16.Glue.geometricRepresentation_one_apply]
  · by_cases hQ : Exc χ w.root
    · -- the X- point negated, the gap d becomes h + 2 - d
      have hd1 : absDk χ k (Rx χ v) (Rx χ w) = χ.order + 2 - d := by
        rw [hDK', if_neg (fun h => hP (h.2 hQ))]
      unfold mixedAdj
      rw [hd1, hRv, hRw]
      simp only [show ¬((∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i) from hP,
        show ((∃ i, χ.colour i = false ∧ w.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i) from hQ,
        if_true, if_false]
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · have hL0 : L = 0 := by rw [show L = d - 2 from rfl, hd0]
        have hgz0 : σ g w.pt = s • ω j := by
          rw [hgz, hL0]; simp [U, altProd]
        refine ⟨g, i, I j, t, s, ht, hs, hgy, ?_⟩
        change σ g (-w.pt) = s • σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j))
        rw [show χ.order + 2 - d - 2 = χ.order by omega, hAW, map_neg, hgz0, hneg, hII, smul_neg]
      rcases Nat.lt_or_ge d (χ.order + 2) with hdlt | hdge
      · have hd : 1 ≤ d ∧ d ≤ χ.order + 1 := ⟨hdpos, by omega⟩
        have hbound : L + 1 ≤ χ.order := by
          have h2 : d ≤ χ.order + 1 := hd.2
          have h3 : d - 2 + 1 ≤ χ.order := by
            rcases Nat.lt_or_ge d 2 with h4 | h4
            · rw [Nat.sub_eq_zero_of_le h4.le]
              exact Nat.one_le_iff_ne_zero.2 (fun h0 => by
                have := HXT71.longest_mul_longest cs
                exact absurd (orderOf_pos (χ.prod true * χ.prod false)) (by unfold Bicolouring.order at h0; omega))
            · calc d - 2 + 1 ≤ χ.order + 1 - 2 + 1 := Nat.add_le_add_right (Nat.sub_le_sub_right h2 2) 1
                _ ≤ χ.order := by omega
          exact h3
        have hright : U (χ.colour i) L * w0 = χ.prod (!χ.colour i) * U (χ.colour i) (χ.order - L - 1) :=
          HXT71.altProd_mul_longest cs hirr χ _ hbound
        have hprod : χ.prod (!χ.colour i) * U (χ.colour i) L = U (χ.colour i) (χ.order - L - 1) * w0 := by
          calc
            _ = χ.prod (!χ.colour i) * (U (χ.colour i) L * w0) * w0 := by simp only [mul_assoc, hsq, mul_one]
            _ = χ.prod (!χ.colour i) * (χ.prod (!χ.colour i) * U (χ.colour i) (χ.order - L - 1)) * w0 := by
              rw [hright]
            _ = _ := by rw [← mul_assoc, F44.Bridge.prod_mul_self cs χ, one_mul]
        have hshort : σ (U (χ.colour i) (χ.order - L - 1)) (ω (I j)) =
            σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j)) :=
          HXT72.trim_word cs χ ω hRED _ _ d hd (fun hm => (hpflip hm).1)
        have hz : σ (χ.prod (!χ.colour i)) (σ (U (χ.colour i) L) (ω j)) =
            -σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j)) := by
          rw [← hmul, hprod, hmul, hneg, map_neg, hshort]
        refine ⟨χ.prod (!χ.colour i) * g, i, I j, t, s, ht, hs, ?_, ?_⟩
        · change σ (χ.prod (!χ.colour i) * g) v.pt = t • ω i
          rw [hmul, hgy, map_smul, hfixi]
        · change σ (χ.prod (!χ.colour i) * g) (-w.pt) = s • σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j))
          rw [hmul, map_neg, hgz, map_neg, map_smul, hz, smul_neg, neg_neg]
      · have hdL : d = χ.order + 2 := le_antisymm hdle hdge
        have hLh : L = χ.order := by show d - 2 = χ.order; omega
        have hgzL : σ g w.pt = s • σ w0 (ω j) := by rw [hgz, hLh, hAW]
        refine ⟨g, i, I j, t, s, ht, hs, hgy, ?_⟩
        change σ g (-w.pt) = s • σ (U (χ.colour i) (χ.order + 2 - d - 2)) (ω (I j))
        rw [show χ.order + 2 - d - 2 = 0 by omega, map_neg, hgzL, hneg, smul_neg, neg_neg]
        simp [U, altProd, F16.Glue.geometricRepresentation_one_apply]
    · -- no point negated, the gap kept
      have hd1 : absDk χ k (Rx χ v) (Rx χ w) = d := by rw [hDK', if_pos (iff_of_false hP hQ)]
      unfold mixedAdj
      rw [hd1, hRv, hRw]
      simp only [show ¬((∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i) from hP,
        show ¬((∃ i, χ.colour i = false ∧ w.root = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ w.root = -simpleRoot i) from hQ, if_false]
      exact ⟨g, i, j, t, s, ht, hs, hgy, hgz⟩

end Pair

/-! ## The face symmetry -/

open F18 (IsSimpAut CoxFactor)

section Face

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- A simplicial automorphism maps facets to facets. -/
theorem facet_image_of_aut {V : Type} [LinearOrder V] {X : Finset (Finset V)} (hX : IsComplex X) {T : V → V}
    (hT : IsSimpAut X T) {s : Finset V} (hs : s ∈ F1.facets X) : s.image T ∈ F1.facets X := by
  classical
  obtain ⟨hsX, hmax⟩ := Finset.mem_filter.mp hs
  have hsv : s ⊆ verts X := fun v hv => by
    unfold verts
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hsX, hv⟩, hX.2 s hsX {v} (Finset.singleton_subset_iff.2 hv)⟩
  refine Finset.mem_filter.2 ⟨(hT.2 s hsv).1 hsX, fun t ht hst => ?_⟩
  have htv : t ⊆ verts X := fun v hv => by
    unfold verts
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, hv⟩, hX.2 t ht {v} (Finset.singleton_subset_iff.2 hv)⟩
  set t' := (verts X).filter (fun v => T v ∈ t) with ht'
  have himg : t'.image T = t := by
    ext y
    constructor
    · rintro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hv).2
    · intro hy
      obtain ⟨v, hv, hvy⟩ := hT.1.2.2 (Finset.mem_coe.2 (htv hy))
      exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, hvy ▸ hy⟩, hvy⟩
  have ht'v : t' ⊆ verts X := Finset.filter_subset _ _
  have ht'X : t' ∈ X := (hT.2 t' ht'v).2 (himg ▸ ht)
  have hst' : s ⊆ t' := fun v hv => Finset.mem_filter.2 ⟨hsv hv, hst (Finset.mem_image_of_mem T hv)⟩
  rw [hmax t' ht'X hst', himg]

/-- `R` keeps the facets of `CPF(W)`. -/
theorem rx_facet (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) {s : Finset (CPFVtx B)}
    (hs : s ∈ F1.facets (cpf cs χ)) : s.image (Rx χ) ∈ F1.facets (cpf cs χ) := by
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  have hA : IsSimpAut (cpf cs χ) (Rx χ) := F52.Shared.rx_isSimpAut Q
  exact facet_image_of_aut (cpf_isComplex cs χ) hA hs

/-- `R` is injective on the vertices of `CPF(W)`. -/
theorem rx_injOn (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    Set.InjOn (Rx χ) (verts (cpf cs χ) : Set (CPFVtx B)) := by
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  exact (F52.Shared.rx_isSimpAut Q).1.2.1

/-- `R` on a vertex of the doubled complex. -/
noncomputable def piR' {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : XiVtx B) : XiVtx B := ⟨v.half, Rx χ v.vtx⟩

theorem xiRot (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    (Xi cs χ ω k).image (fun c => c.image (piR' χ)) = Xi cs χ ω k := by
  classical
  have hvert : ∀ {s : Finset (CPFVtx B)}, s ∈ cpf cs χ → ∀ v ∈ s, v ∈ verts (cpf cs χ) := fun hs v hv => by
    unfold verts
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, hs, hv⟩,
      (cpf_isComplex cs χ).2 _ hs {v} (Finset.singleton_subset_iff.2 hv)⟩
  have hfacet {P : Finset (XiVtx B)} (hP : P ∈ xiFacets cs χ ω k) : P.image (piR' χ) ∈ xiFacets cs χ ω k := by
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hfac, hadj⟩ := Finset.mem_filter.mp hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hfac
    apply Finset.mem_image.mpr
    refine ⟨(s.image (Rx χ), t.image (Rx χ)), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨rx_facet cs hirr χ hs, rx_facet cs hirr χ ht⟩, ?_⟩
      intro v hv w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      exact mixedAdj_rx cs hirr χ hω k hk (hvert (Finset.mem_filter.mp hs).1 a ha)
        (hvert (Finset.mem_filter.mp ht).1 b hb) (hadj a ha b hb)
    · simp only [Finset.image_union, Finset.image_image, Function.comp_def, piR']
  have hface {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : c.image (piR' χ) ∈ Xi cs χ ω k := by
    obtain ⟨P, hP, hcP⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨P.image (piR' χ), hfacet hP,
      Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hcP))⟩
  have hsub : (Xi cs χ ω k).image (fun c => c.image (piR' χ)) ⊆ Xi cs χ ω k := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact hface hd
  -- the face map is injective on `Ξ`
  have hinj : Set.InjOn (fun c : Finset (XiVtx B) => c.image (piR' χ)) (Xi cs χ ω k : Set (Finset (XiVtx B))) := by
    intro c hc c' hc' heq
    have hpinj : ∀ x ∈ c ∪ c', ∀ y ∈ c ∪ c', piR' χ x = piR' χ y → x = y := by
      intro x hx y hy hxy
      have hxv : x.vtx ∈ verts (cpf cs χ) := by
        rcases Finset.mem_union.1 hx with h | h
        · exact F74.Def.mem_verts_of_mem_Xi cs χ ω k hc h
        · exact F74.Def.mem_verts_of_mem_Xi cs χ ω k hc' h
      have hyv : y.vtx ∈ verts (cpf cs χ) := by
        rcases Finset.mem_union.1 hy with h | h
        · exact F74.Def.mem_verts_of_mem_Xi cs χ ω k hc h
        · exact F74.Def.mem_verts_of_mem_Xi cs χ ω k hc' h
      have h1 : x.half = y.half := by
        have := congrArg XiVtx.half hxy
        simpa only [piR'] using this
      have h2 : Rx χ x.vtx = Rx χ y.vtx := by
        have := congrArg XiVtx.vtx hxy
        simpa only [piR'] using this
      have h3 := rx_injOn cs hirr χ (Finset.mem_coe.2 hxv) (Finset.mem_coe.2 hyv) h2
      cases x; cases y
      simp only at h1 h3
      rw [h1, h3]
    simp only at heq
    ext x
    constructor
    · intro hx
      have : piR' χ x ∈ c'.image (piR' χ) := heq ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rw [hpinj x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) hxy.symm]
      exact hy
    · intro hx
      have : piR' χ x ∈ c.image (piR' χ) := heq.symm ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
      rw [hpinj x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy) hxy.symm]
      exact hy
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])

end Face

end L85XR

namespace L85ROT

open F1 F16 F74
open ROTCM (liftXi rho_mul Xi_act)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `R` on a vertex of the doubled complex: `R` on the vertex of `CPF(W)`, the copy kept. -/
noncomputable def piR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : XiVtx B) : XiVtx B :=
  ⟨v.half, Rx χ v.vtx⟩

/-- The rotation row `Rot(j, u)`: the orbit complex of `R^j ∘ u` on `CPF(W)`. -/
noncomputable def rotRow [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : ℕ) (u : W) :
    Finset (Finset (AtomOf (CPFVtx B))) :=
  orbitC (cpf cs χ) fun v => (Rx χ)^[j] (act cs u v)

/-- Multiplication by `i` on `V ⊗ ℂ = V × V`: `(p, q) ↦ (-q, p)`. -/
noncomputable def cJ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prod (-(LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ))) (LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ))

/-- Multiplication by `exp(iφ)` on `V × V`. -/
noncomputable def rotC (φ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  Real.cos φ • LinearMap.id + Real.sin φ • cJ

/-- `g` on `V × V` (on both parts). -/
noncomputable def cAct (cs : CoxeterSystem M W) (g : W) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prodMap (ρ cs g) (ρ cs g)

/-- The angle `2π/(h+2)`. -/
noncomputable def phiR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℝ :=
  2 * Real.pi / ((χ.order : ℝ) + 2)

/-- `σ = exp(2πij/(h+2)) u` on `V × V`. -/
noncomputable def sigR [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : ℕ) (u : W) :
    Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
  (rotC (phiR χ)) ^ j * cAct cs u

/-- `R` on both copies maps the faces of `Ξ` onto the faces of `Ξ`. -/
def XiRotAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (Xi cs χ ω k).image (fun c => c.image (piR χ)) = Xi cs χ ω k

/-- on the vertices of the faces of `Ξ`, `R` multiplies the ray by `exp(2πi/(h+2))`. -/
def RayRotAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, xiRay χ k (piR χ v) = rotC (phiR χ) (xiRay χ k v)

end Defs

section Proofs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem liftXi_act_inv (cs : CoxeterSystem M W) (g : W) (v : XiVtx B) : liftXi (act cs g⁻¹) (liftXi (act cs g) v) = v := by
  rcases v with ⟨h, ⟨a, y⟩⟩
  simp only [liftXi, act, ← rho_mul, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]

theorem Xi_act_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W) :
    (Xi cs χ ω k).image (fun c => c.image (liftXi (act cs g))) = Xi cs χ ω k := by
  ext c
  rw [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact Xi_act cs χ ω k g hd
  · intro hc
    refine ⟨c.image (liftXi (act cs g⁻¹)), Xi_act cs χ ω k g⁻¹ hc, ?_⟩
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := c)]
    refine Finset.image_congr fun v _ => ?_
    have := liftXi_act_inv cs g⁻¹ v
    rwa [inv_inv] at this

theorem xiRay_liftXi (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (g : W) (v : XiVtx B) :
    xiRay χ k (liftXi (act cs g) v) = cAct cs g (xiRay χ k v) := by
  have ha : xiAngle χ k (liftXi (act cs g) v) = xiAngle χ k v := rfl
  unfold xiRay cAct
  rw [ha, LinearMap.prodMap_apply, map_smul, map_smul]
  rfl

theorem piR_iter {cs : CoxeterSystem M W} (χ : Bicolouring cs) (n : ℕ) (v : XiVtx B) : (piR χ)^[n] v = ⟨v.half, (Rx χ)^[n] v.vtx⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

/-- Images of a face set under a composite. -/
theorem image_comp_eq {V : Type} [DecidableEq V] (Y : Finset (Finset V)) (f g : V → V)
    (hf : Y.image (fun c => c.image f) = Y) (hg : Y.image (fun c => c.image g) = Y) :
    Y.image (fun c => c.image (f ∘ g)) = Y := by
  have : (fun c : Finset V => c.image (f ∘ g)) = (fun c => c.image f) ∘ (fun c => c.image g) := by
    funext c
    simp [Finset.image_image]
  rw [this, ← Finset.image_image, hg, hf]

theorem image_iter_eq {V : Type} [DecidableEq V] (Y : Finset (Finset V)) (f : V → V)
    (hf : Y.image (fun c => c.image f) = Y) (n : ℕ) : Y.image (fun c => c.image (f^[n])) = Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ']
    exact image_comp_eq Y f (f^[n]) hf ih

theorem mem_of_image_eq {V : Type} [DecidableEq V] {Y : Finset (Finset V)} {f : V → V}
    (hf : Y.image (fun c => c.image f) = Y) {c : Finset V} (hc : c ∈ Y) : c.image f ∈ Y := by
  rw [← hf]
  exact Finset.mem_image_of_mem _ hc

/-- The two classes of a trace by a map that keeps the copies and is `τ` on each copy. -/
theorem image_pi_half' (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (τ : CPFVtx B → CPFVtx B) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = ⟨v.half, τ v.vtx⟩) (b : Bool) {t : Finset (CPFVtx B)}
    (ht : t.image (XiVtx.mk b) ∈ Xi cs χ ω k) :
    (t.image (XiVtx.mk b)).image π = (t.image τ).image (XiVtx.mk b) := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact hπ _ ht (XiVtx.mk b x) (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))

theorem atoms_xi_half' (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r)
    (τ : CPFVtx B → CPFVtx B) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = ⟨v.half, τ v.vtx⟩) (b : Bool) :
    (atoms (Xi cs χ ω k) π).filter (fun s => ∀ v ∈ s, v.half = b) =
      (atoms (cpf cs χ) τ).image (fun s => s.image (XiVtx.mk b)) := by
  have hinj : Function.Injective (Finset.image (XiVtx.mk (B := B) b)) :=
    Finset.image_injective (F74.RowFaces.mk_injective b)
  have hface : ∀ t : Finset (CPFVtx B), t.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ t ∈ cpf cs χ :=
    F74.RowFaces.xi_half_faces cs χ ω k hU1 b
  have hinv : ∀ t : Finset (CPFVtx B), t.image (XiVtx.mk b) ∈ Xi cs χ ω k →
      ((t.image (XiVtx.mk b)).image π = t.image (XiVtx.mk b) ↔ t.image τ = t) := by
    intro t ht
    rw [image_pi_half' cs χ ω k τ π hπ b ht]
    exact hinj.eq_iff
  ext S
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hSa, hSb⟩
    obtain ⟨hSX, hSne, hSπ, hSmin⟩ := OrbitApi.mem_atoms_iff.1 hSa
    have hSt : S = (S.image XiVtx.vtx).image (XiVtx.mk b) := F74.RowAtoms.eq_image_vtx hSb
    have htX : (S.image XiVtx.vtx).image (XiVtx.mk b) ∈ Xi cs χ ω k := by
      rw [← hSt]
      exact hSX
    refine ⟨S.image XiVtx.vtx, ?_, hSt.symm⟩
    rw [OrbitApi.mem_atoms_iff]
    refine ⟨(hface _).1 htX, hSne.image _, ?_, ?_⟩
    · rw [← hinv _ htX, ← hSt]
      exact hSπ
    · intro t' ht'c ht't ht'ne ht'T
      have h1 : t'.image (XiVtx.mk b) ∈ Xi cs χ ω k := (hface t').2 ht'c
      have h2 : t'.image (XiVtx.mk b) ⊆ S := by
        rw [hSt]
        exact Finset.image_subset_image ht't
      have h4 : (t'.image (XiVtx.mk b)).image π = t'.image (XiVtx.mk b) := (hinv t' h1).2 ht'T
      have h5 : t'.image (XiVtx.mk b) = S := hSmin _ h1 h2 (ht'ne.image _) h4
      apply hinj
      exact h5.trans hSt
  · rintro ⟨t, hta, rfl⟩
    obtain ⟨htc, htne, htT, htmin⟩ := OrbitApi.mem_atoms_iff.1 hta
    have h1 : t.image (XiVtx.mk b) ∈ Xi cs χ ω k := (hface t).2 htc
    refine ⟨?_, fun v hv => F74.RowAtoms.half_of_mem_image hv⟩
    rw [OrbitApi.mem_atoms_iff]
    refine ⟨h1, htne.image _, (hinv t h1).2 htT, ?_⟩
    intro S' hS'X hS't hS'ne hS'π
    have hS'b : ∀ v ∈ S', v.half = b := fun v hv => F74.RowAtoms.half_of_mem_image (hS't hv)
    have hS't' : S' = (S'.image XiVtx.vtx).image (XiVtx.mk b) := F74.RowAtoms.eq_image_vtx hS'b
    have h1' : (S'.image XiVtx.vtx).image (XiVtx.mk b) ∈ Xi cs χ ω k := by
      rw [← hS't']
      exact hS'X
    have ht'c : S'.image XiVtx.vtx ∈ cpf cs χ := (hface _).1 h1'
    have ht't : S'.image XiVtx.vtx ⊆ t := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hS't hv)
      exact hy
    have ht'T : (S'.image XiVtx.vtx).image τ = S'.image XiVtx.vtx := by
      rw [← hinv _ h1', ← hS't']
      exact hS'π
    have := htmin _ ht'c ht't (hS'ne.image _) ht'T
    rw [hS't', this]

theorem mem_halfAtoms_iff' (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r)
    (τ : CPFVtx B → CPFVtx B) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = ⟨v.half, τ v.vtx⟩) (b : Bool) (x : AtomOf (XiVtx B)) :
    x ∈ halfAtoms (orbitC (Xi cs χ ω k) π) b ↔
      ∃ t ∈ atoms (cpf cs χ) τ, F74.RowIso.atomEmb b ⟨t⟩ = x := by
  have hA := atoms_xi_half' cs χ ω k hU1 τ π hπ b
  unfold halfAtoms
  rw [Finset.mem_filter, verts_orbitC, Finset.mem_map]
  constructor
  · rintro ⟨⟨S, hS, hSx⟩, hb⟩
    subst hSx
    have hS' : S ∈ (atoms (Xi cs χ ω k) π).filter (fun s => ∀ v ∈ s, v.half = b) :=
      Finset.mem_filter.2 ⟨hS, hb⟩
    rw [hA, Finset.mem_image] at hS'
    obtain ⟨t, ht, htS⟩ := hS'
    exact ⟨t, ht, congrArg (AtomOf.emb (XiVtx B)) htS⟩
  · rintro ⟨t, ht, htx⟩
    subst htx
    have hS' : t.image (XiVtx.mk b) ∈ (atoms (Xi cs χ ω k) π).filter (fun s => ∀ v ∈ s, v.half = b) := by
      rw [hA]
      exact Finset.mem_image_of_mem _ ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS'
    exact ⟨⟨_, h1, rfl⟩, h2⟩

theorem induced_half_eq' (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r)
    (τ : CPFVtx B → CPFVtx B) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = ⟨v.half, τ v.vtx⟩) (b : Bool) :
    induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) b) =
      (orbitC (cpf cs χ) τ).image (Finset.map (F74.RowIso.atomEmb b)) := by
  have hH := mem_halfAtoms_iff' cs χ ω k hU1 τ π hπ b
  have hface := F74.RowFaces.xi_half_faces cs χ ω k hU1 b
  have hHsub : halfAtoms (orbitC (Xi cs χ ω k) π) b ⊆ (atoms (Xi cs χ ω k) π).map (AtomOf.emb (XiVtx B)) := by
    rw [← verts_orbitC]
    exact Finset.filter_subset _ _
  ext A
  unfold induced
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hAΦ, hAH⟩
    have hA'A : (((atoms (cpf cs χ) τ).map (AtomOf.emb (CPFVtx B))).filter
        (fun a => F74.RowIso.atomEmb b a ∈ A)).map (F74.RowIso.atomEmb b) = A := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := (hH x).1 (hAH hx)
        exact ⟨⟨t⟩, Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ ht, hx⟩, rfl⟩
    refine ⟨_, ?_, hA'A⟩
    rw [OrbitApi.mem_orbitC_iff]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← hface, ← F74.RowIso.biUnion_map_atomEmb, hA'A]
    exact (OrbitApi.mem_orbitC_iff.1 hAΦ).2
  · rintro ⟨A', hA'O, rfl⟩
    obtain ⟨hA'sub, hA'cpf⟩ := OrbitApi.mem_orbitC_iff.1 hA'O
    have hsubH : A'.map (F74.RowIso.atomEmb b) ⊆ halfAtoms (orbitC (Xi cs χ ω k) π) b := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (hA'sub ha)
      exact (hH _).2 ⟨t, ht, rfl⟩
    refine ⟨?_, hsubH⟩
    rw [OrbitApi.mem_orbitC_iff]
    refine ⟨hsubH.trans hHsub, ?_⟩
    rw [F74.RowIso.biUnion_map_atomEmb, hface]
    exact hA'cpf

theorem trace_rot (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hXI : XIAt cs χ ω k)
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r)
    (hR : XiRotAt cs χ ω k) (hRay : RayRotAt cs χ ω k) (j : ℕ) (u : W) :
    ∃ π : XiVtx B ≃ XiVtx B,
      (∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = ⟨v.half, (Rx χ)^[j] (act cs u v.vtx)⟩) ∧
      IsCompleteFan (fixIn ⊤ (sigR cs χ j u)) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) ∧
      IsHomologySphere (orbitC (Xi cs χ ω k) π) (Module.finrank ℝ (fixIn ⊤ (sigR cs χ j u)) - 1) ∧
      ∀ b : Bool, induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) b) =
        (rotRow cs χ j u).image (Finset.map (F74.RowIso.atomEmb b)) := by
  classical
  set T : XiVtx B → XiVtx B := fun v => (piR χ)^[j] (liftXi (act cs u) v) with hTdef
  have hTv : ∀ v, T v = ⟨v.half, (Rx χ)^[j] (act cs u v.vtx)⟩ := fun v => by
    rw [hTdef]
    exact piR_iter χ j (liftXi (act cs u) v)
  have hRj := image_iter_eq (Xi cs χ ω k) (piR χ) hR j
  have hT : (Xi cs χ ω k).image (fun c => c.image T) = Xi cs χ ω k :=
    image_comp_eq _ _ _ hRj (Xi_act_eq cs χ ω k u)
  obtain ⟨π, hπ⟩ := F74.SphPerm.exists_perm_of_image_eq (Xi cs χ ω k) T
    (fun s hs t hts => F74.SphPerm.mem_Xi_of_subset cs χ ω k hs hts) hT
  -- rays
  have hRayIt : ∀ n : ℕ, ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c,
      xiRay χ k ((piR χ)^[n] v) = ((rotC (phiR χ)) ^ n) (xiRay χ k v) := by
    intro n
    induction n with
    | zero => intro c _ v _; simp
    | succ n ih =>
      intro c hc v hv
      have hcn : c.image ((piR χ)^[n]) ∈ Xi cs χ ω k := mem_of_image_eq (image_iter_eq _ _ hR n) hc
      rw [Function.iterate_succ_apply', hRay _ hcn _ (Finset.mem_image_of_mem _ hv), ih c hc v hv, pow_succ',
        Module.End.mul_apply]
  have hρ : ∀ c ∈ Xi cs χ ω k, ∀ a ∈ c, xiRay χ k (π a) = sigR cs χ j u (xiRay χ k a) := by
    intro c hc a ha
    rw [hπ c hc a ha]
    have hcu : c.image (liftXi (act cs u)) ∈ Xi cs χ ω k := Xi_act cs χ ω k u hc
    show xiRay χ k ((piR χ)^[j] (liftXi (act cs u) a)) = _
    rw [hRayIt j _ hcu _ (Finset.mem_image_of_mem _ ha), xiRay_liftXi]
    rfl
  have hΦ : ∀ c ∈ Xi cs χ ω k, c.image π ∈ Xi cs χ ω k := by
    intro c hc
    have himg : c.image π = c.image T := Finset.image_congr (fun a ha => hπ c hc a ha)
    rw [himg]
    exact mem_of_image_eq hT hc
  have hFan : IsCompleteFan (fixIn ⊤ (sigR cs χ j u)) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) :=
    F74.traceFan ((B →₀ ℝ) × (B →₀ ℝ)) (XiVtx B) ⊤ (xiRay χ k) (Xi cs χ ω k) hXI (sigR cs χ j u) π hρ hΦ
  have hH := F74.fanSphere _ _ (fixIn ⊤ (sigR cs χ j u)) _ _ hFan
  have hπ' : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = ⟨v.half, (fun x => (Rx χ)^[j] (act cs u x)) v.vtx⟩ :=
    fun c hc v hv => (hπ c hc v hv).trans (hTv v)
  refine ⟨π, hπ', hFan, hH, fun b => ?_⟩
  exact induced_half_eq' cs χ ω k hU1 _ π hπ' b

/-! ## The split of a homology sphere into two classes -/

section Split

attribute [local instance high] Finset.decidableDforallFinset

theorem cm_split_fin {U : Type} [LinearOrder U] [Fintype U] (K : Finset (Finset U)) (d : ℤ) (X : Finset U)
    (hK : IsHomologySphere K d) (hX : ∀ c ∈ K, 2 * ((c ∩ X).card : ℤ) ≤ d + 1)
    (hY : ∀ c ∈ K, 2 * ((c ∩ Xᶜ).card : ℤ) ≤ d + 1) :
    (∀ F ∈ facets K, 2 * ((F ∩ X).card : ℤ) = d + 1 ∧ 2 * ((F ∩ Xᶜ).card : ℤ) = d + 1) ∧
      IsCM (induced K X) ∧ IsCM (induced K Xᶜ) := by
  have hfac : ∀ F ∈ facets K, (F.card : ℤ) = d + 1 := by
    intro F hF
    have hFK := (Finset.mem_filter.1 hF).1
    have hmax := (Finset.mem_filter.1 hF).2
    obtain ⟨G, hG, hFG, hGc⟩ := Sphere.sphereFacts.sphere_facet K d hK F hFK
    rw [hmax G hG hFG]
    exact hGc
  have hsplit : ∀ F ∈ facets K, 2 * ((F ∩ X).card : ℤ) = d + 1 ∧ 2 * ((F ∩ Xᶜ).card : ℤ) = d + 1 := by
    intro F hF
    have hFK := (Finset.mem_filter.1 hF).1
    have hc := hfac F hF
    have e : (F ∩ X).card + (F ∩ Xᶜ).card = F.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun x h1 h2 =>
        (Finset.mem_compl.1 (Finset.mem_inter.1 h2).2) (Finset.mem_inter.1 h1).2))]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    have h1 := hX F hFK
    have h2 := hY F hFK
    constructor <;> omega
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 ∈ facets K := by
    obtain ⟨G, hG, -, hGc⟩ := Sphere.sphereFacts.sphere_facet K d hK ∅ hK.1.1
    refine ⟨G, Finset.mem_filter.2 ⟨hG, fun H hH hGH => ?_⟩⟩
    have hle := Sphere.sphereFacts.sphere_card_le K d hK H hH
    have hcc := Finset.card_le_card hGH
    exact Finset.eq_of_subset_of_card_le hGH (by omega)
  have hrsj := Glue.rsjProp_of (V := U) Sphere.sphereFacts (fun Δ d h A i => alexander_duality Δ d h A i)
  refine ⟨hsplit, hrsj K d X (F0 ∩ X).card hK (fun F hF => ?_), hrsj K d Xᶜ (F0 ∩ Xᶜ).card hK (fun F hF => ?_)⟩
  · have a := (hsplit F hF).1
    have b := (hsplit F0 hF0).1
    omega
  · have a := (hsplit F hF).2
    have b := (hsplit F0 hF0).2
    omega

set_option maxHeartbeats 1000000 in
/-- both induced subcomplexes are Cohen-Macaulay over `ℤ`. -/
theorem cm_split {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (d : ℤ) (X Y : Finset V)
    (hΔ : IsHomologySphere Δ d) (hcov : ∀ s ∈ Δ, s ⊆ X ∪ Y) (hXY : Disjoint X Y)
    (hX : ∀ c ∈ Δ, 2 * ((c ∩ X).card : ℤ) ≤ d + 1) (hY : ∀ c ∈ Δ, 2 * ((c ∩ Y).card : ℤ) ≤ d + 1) :
    IsCM (induced Δ X) ∧ IsCM (induced Δ Y) := by
  obtain ⟨K, hK⟩ := F10.Stellar.exists_pull_aux Δ (X ∪ Y) hcov
  letI : DecidableEq {x // x ∈ X ∪ Y} := fun a b => LinearOrder.toDecidableEq a b
  let f : {x // x ∈ X ∪ Y} ↪o V := OrderEmbedding.subtype (fun x => x ∈ X ∪ Y)
  have hKs : IsHomologySphere K d :=
    (F10.Stellar.push_isHomologySphere_iff f K d).1 (by rw [hK]; exact hΔ)
  let X' : Finset {x // x ∈ X ∪ Y} := X.subtype (· ∈ X ∪ Y)
  have memX' : ∀ x : {x // x ∈ X ∪ Y}, x ∈ X' ↔ x.1 ∈ X := fun x => Finset.mem_subtype
  have memY' : ∀ x : {x // x ∈ X ∪ Y}, x ∈ X'ᶜ ↔ x.1 ∈ Y := fun x => by
    rw [Finset.mem_compl, memX']
    rcases Finset.mem_union.1 x.2 with h | h
    · exact ⟨fun hn => absurd h hn, fun hy => absurd hy (Finset.disjoint_left.1 hXY h)⟩
    · exact ⟨fun _ => h, fun _ hx => Finset.disjoint_left.1 hXY hx h⟩
  have key : ∀ (Z : Finset {x // x ∈ X ∪ Y}) (Z0 : Finset V), (∀ x, x ∈ Z ↔ x.1 ∈ Z0) →
      ∀ s : Finset {x // x ∈ X ∪ Y}, (s ∩ Z).map f.toEmbedding = s.map f.toEmbedding ∩ Z0 := by
    intro Z Z0 hZ s
    ext y
    simp only [Finset.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨x, ⟨hxs, hxZ⟩, rfl⟩
      exact ⟨⟨x, hxs, rfl⟩, (hZ x).1 hxZ⟩
    · rintro ⟨⟨x, hxs, rfl⟩, hy⟩
      exact ⟨x, ⟨hxs, (hZ x).2 hy⟩, rfl⟩
  have hmemK : ∀ c ∈ K, c.map f.toEmbedding ∈ Δ := fun c hc => by
    rw [← hK]
    exact (F10.Stellar.map_mem_push_iff f K c).2 hc
  have hX'b : ∀ c ∈ K, 2 * ((c ∩ X').card : ℤ) ≤ d + 1 := by
    intro c hc
    have := hX _ (hmemK c hc)
    rwa [← key X' X memX' c, Finset.card_map] at this
  have hY'b : ∀ c ∈ K, 2 * ((c ∩ X'ᶜ).card : ℤ) ≤ d + 1 := by
    intro c hc
    have := hY _ (hmemK c hc)
    rwa [← key X'ᶜ Y memY' c, Finset.card_map] at this
  obtain ⟨-, hcmX, hcmY⟩ := cm_split_fin K d X' hKs hX'b hY'b
  have ind : ∀ (Z : Finset {x // x ∈ X ∪ Y}) (Z0 : Finset V), (∀ x, x ∈ Z ↔ x.1 ∈ Z0) →
      induced Δ Z0 = F10.push f (induced K Z) := by
    intro Z Z0 hZ
    ext t
    rw [F10.Stellar.mem_push_iff]
    unfold induced
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨htΔ, htZ⟩
      rw [← hK, F10.Stellar.mem_push_iff] at htΔ
      obtain ⟨s, hs, rfl⟩ := htΔ
      refine ⟨s, Finset.mem_filter.2 ⟨hs, fun x hx => (hZ x).2 (htZ (Finset.mem_map_of_mem _ hx))⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsK, hsZ⟩ := Finset.mem_filter.1 hs
      refine ⟨hmemK s hsK, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact (hZ x).1 (hsZ hx)
  rw [ind X' X memX', ind X'ᶜ Y memY', F10.Stellar.push_isCM_iff, F10.Stellar.push_isCM_iff]
  exact ⟨hcmX, hcmY⟩

end Split

/-! ## The ray rule of `R` -/

theorem rotC_apply (φ θ : ℝ) (y : B →₀ ℝ) :
    rotC φ (Real.cos θ • y, Real.sin θ • y) = (Real.cos (θ + φ) • y, Real.sin (θ + φ) • y) := by
  unfold rotC
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have hJ : cJ (Real.cos θ • y, Real.sin θ • y) = (-(Real.sin θ • y), Real.cos θ • y) := by simp [cJ]
  rw [hJ, Real.cos_add, Real.sin_add]
  ext1
  · show Real.cos φ • (Real.cos θ • y) + Real.sin φ • (-(Real.sin θ • y)) = _
    module
  · show Real.cos φ • (Real.sin θ • y) + Real.sin φ • (Real.cos θ • y) = _
    module

theorem val_shift (n : ℕ) [NeZero n] (K : ZMod n) (c : ℕ) :
    ∃ q : ℕ, (((K + (c : ZMod n)).val : ℕ) : ℝ) = (K.val : ℝ) + c - n * q := by
  have h1 := Nat.mod_add_div (K.val + c % n) n
  have h2 := Nat.mod_add_div c n
  refine ⟨(K.val + c % n) / n + c / n, ?_⟩
  rw [ZMod.val_add, ZMod.val_natCast]
  have e1 : (((K.val + c % n) % n : ℕ) : ℝ) = ((K.val + c % n : ℕ) : ℝ) - n * (((K.val + c % n) / n : ℕ) : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h1
    push_cast at this ⊢
    linarith
  have e2 : ((c % n : ℕ) : ℝ) = (c : ℝ) - n * ((c / n : ℕ) : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h2
    push_cast at this ⊢
    linarith
  rw [e1]
  push_cast at e2 ⊢
  rw [e2]
  ring

theorem angle_shift (L : ℕ) (hL : 0 < L) (K : ZMod (2 * L)) (c : ℕ) (hb : ℝ) :
    ∃ q : ℕ, Real.pi * ((((K + (c : ZMod (2 * L))).val : ℕ) : ℝ) + hb) / (L : ℝ) =
      Real.pi * ((K.val : ℝ) + hb) / L + Real.pi * c / L - q * (2 * Real.pi) := by
  haveI : NeZero (2 * L) := ⟨by omega⟩
  obtain ⟨q, hq⟩ := val_shift (2 * L) K c
  refine ⟨q, ?_⟩
  rw [hq]
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  push_cast
  ring

/-- **The ray rule.** On the vertices of the faces of `Ξ`, `R` multiplies the ray by `exp(2πi/(h+2))`. -/
theorem rayRot (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) : RayRotAt cs χ ω k := by
  intro c hc v hv
  have hvv := F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hv
  obtain ⟨ha, -⟩ := (F44.Vert.mem_verts_cpf cs χ v.vtx).1 hvv
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have hrx := (F44.rx_eq cs χ hL v.vtx hvv).1
  have hbase : (⟨v.vtx.root, xv χ v.vtx.root⟩ : CPFVtx B) ∈ verts (cpf cs χ) :=
    (F44.Vert.mem_verts_cpf cs χ _).2 ⟨ha, 1, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
  have hrx0 := (F44.rx_eq cs χ hL _ hbase).1
  have htw := hk.2.2.1 v.vtx.root ha
  rw [hrx0] at htw
  have hx0 : xv χ v.vtx.root ≠ 0 := by
    intro h0
    have := F44.Bridge.xv_sub cs χ v.vtx.root
    rw [h0, map_zero, sub_zero] at this
    exact F16.Glue.root_ne_zero cs (F44.Vert.mem_roots_of_mem_aPos cs ha) this.symm
  have hneg : ∀ x : B →₀ ℝ, x ≠ 0 → -x ≠ x := fun x hx h => by
    apply hx
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hLpos : 0 < χ.order + 2 := by omega
  unfold piR
  rw [hrx]
  rcases v with ⟨hh, ⟨a, y⟩⟩
  simp only at htw hx0 hrx ⊢
  by_cases hexc : (∃ i, χ.colour i = false ∧ a = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ a = -simpleRoot i
  · rw [ite_cond_eq_true _ _ (eq_true hexc)] at htw ⊢
    have hk' : k (Rphi χ a) = k a + (((2 + (χ.order + 2) : ℕ)) : ZMod (2 * (χ.order + 2))) := by
      rcases htw with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 (hneg _ hx0)
      · rw [h2]; push_cast; ring
    obtain ⟨q, hq⟩ := angle_shift (χ.order + 2) hLpos (k a) (2 + (χ.order + 2)) (if hh then 1 else 0)
    unfold xiRay xiAngle
    simp only []
    rw [hk']
    simp only [Nat.cast_add, Nat.cast_ofNat] at hq ⊢
    rw [hq]
    set θ := Real.pi * (((k a).val : ℝ) + if hh then 1 else 0) / ((χ.order : ℝ) + 2)
    have hφ : Real.pi * (2 + ((χ.order : ℝ) + 2)) / ((χ.order : ℝ) + 2) = phiR χ + Real.pi := by
      unfold phiR
      have : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
      field_simp
    rw [rotC_apply, hφ]
    have ec : Real.cos (θ + (phiR χ + Real.pi) - q * (2 * Real.pi)) = -Real.cos (θ + phiR χ) := by
      rw [Real.cos_sub_nat_mul_two_pi, ← add_assoc, Real.cos_add_pi]
    have es : Real.sin (θ + (phiR χ + Real.pi) - q * (2 * Real.pi)) = -Real.sin (θ + phiR χ) := by
      rw [Real.sin_sub_nat_mul_two_pi, ← add_assoc, Real.sin_add_pi]
    rw [ec, es, neg_smul_neg, neg_smul_neg]
  · rw [ite_cond_eq_false _ _ (eq_false hexc)] at htw ⊢
    have hk' : k (Rphi χ a) = k a + ((2 : ℕ) : ZMod (2 * (χ.order + 2))) := by
      rcases htw with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [h2]; push_cast; ring
      · exact absurd h1.symm (hneg _ hx0)
    obtain ⟨q, hq⟩ := angle_shift (χ.order + 2) hLpos (k a) 2 (if hh then 1 else 0)
    unfold xiRay xiAngle
    simp only []
    rw [hk']
    simp only [Nat.cast_add, Nat.cast_ofNat] at hq ⊢
    rw [hq]
    set θ := Real.pi * (((k a).val : ℝ) + if hh then 1 else 0) / ((χ.order : ℝ) + 2)
    have hφ : Real.pi * 2 / ((χ.order : ℝ) + 2) = phiR χ := by
      unfold phiR
      ring
    rw [rotC_apply, hφ, Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]

/-! ## The bound on the two classes -/

/-- The roots of every face of the cluster complex are linearly independent (Fomin-Zelevinsky; proved below for finite
irreducible systems: `fzliAt`). -/
def FZLIAt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) [Finite W] : Prop :=
  ∀ f ∈ gammaC χ, LinearIndependent ℝ (fun a : f => (a : B →₀ ℝ))

theorem rho_injective (cs : CoxeterSystem M W) (g : W) : Function.Injective (ρ cs g) := by
  intro x y h
  have := congrArg (ρ cs g⁻¹) h
  rwa [← rho_mul, ← rho_mul, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply,
    F16.Glue.geometricRepresentation_one_apply] at this

/-- The points of a face of `CPF(W)` are linearly independent. -/
theorem cpf_pts_indep (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hFZ : FZLIAt χ) {s : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) : LinearIndependent ℝ (fun v : s => (v : CPFVtx B).pt) := by
  classical
  obtain ⟨f, hf, u, hsu⟩ := (F16.CpfApi.mem_cpf_iff cs χ s).1 hs
  have hmem : ∀ v : s, ∃ a ∈ f, (⟨a, ρ cs u (xv χ a)⟩ : CPFVtx B) = v := fun v => (hsu v).1 v.2
  have hroot : ∀ v : s, (v : CPFVtx B).root ∈ f := fun v => by
    obtain ⟨a, ha, hav⟩ := hmem v
    rw [← hav]
    exact ha
  have hpt : ∀ v : s, (v : CPFVtx B).pt = ρ cs u (xv χ (v : CPFVtx B).root) := fun v => by
    obtain ⟨a, ha, hav⟩ := hmem v
    rw [← hav]
  let r : s → f := fun v => ⟨(v : CPFVtx B).root, hroot v⟩
  have hr : Function.Injective r := by
    intro v w hvw
    have h1 : (v : CPFVtx B).root = (w : CPFVtx B).root := congrArg Subtype.val hvw
    apply Subtype.ext
    have h2 := hpt v
    have h3 := hpt w
    cases hv : (v : CPFVtx B)
    cases hw : (w : CPFVtx B)
    rw [hv] at h1 h2
    rw [hw] at h1 h3
    simp only at h1 h2 h3
    subst h1
    rw [h2, h3]
  -- the `x_a` of `f` are independent: `(1 - c)` sends them to the roots
  let Lc : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - ρ cs (χ.prod true * χ.prod false)
  have hx : LinearIndependent ℝ (fun a : f => xv χ (a : B →₀ ℝ)) := by
    apply LinearIndependent.of_comp Lc
    have : (Lc ∘ fun a : f => xv χ (a : B →₀ ℝ)) = fun a : f => (a : B →₀ ℝ) := by
      funext a
      exact F44.Bridge.xv_sub cs χ a
    rw [this]
    exact hFZ f hf
  have hux : LinearIndependent ℝ (fun a : f => ρ cs u (xv χ (a : B →₀ ℝ))) :=
    hx.map' (ρ cs u) (LinearMap.ker_eq_bot.2 (rho_injective cs u))
  have := hux.comp r hr
  convert this using 1
  funext v
  exact hpt v

/-- Distinct atoms of an orbit complex are disjoint. -/
theorem atoms_disjoint {V : Type} [LinearOrder V] {Y : Finset (Finset V)} (hY : ∀ s ∈ Y, ∀ t, t ⊆ s → t ∈ Y)
    (π : V ≃ V) {a a' : Finset V} (ha : a ∈ atoms Y π) (ha' : a' ∈ atoms Y π) (hne : a ≠ a') : Disjoint a a' := by
  rw [Finset.disjoint_iff_ne]
  rintro x hx y hy rfl
  obtain ⟨haY, -, hai, hamin⟩ := OrbitApi.mem_atoms_iff.1 ha
  obtain ⟨-, -, hai', hamin'⟩ := OrbitApi.mem_atoms_iff.1 ha'
  have hI : (a ∩ a').image π = a ∩ a' := by
    rw [Finset.image_inter_of_injOn _ _ (π.injective.injOn), hai, hai']
  have hIY : a ∩ a' ∈ Y := hY a haY _ Finset.inter_subset_left
  have hne' : (a ∩ a').Nonempty := ⟨x, Finset.mem_inter.2 ⟨hx, hy⟩⟩
  have e1 := hamin _ hIY Finset.inter_subset_left hne' hI
  have e2 := hamin' _ hIY Finset.inter_subset_right hne' hI
  exact hne (e1.symm.trans e2)

/-- the roots of a face of the cluster complex are linearly independent. A face lies in a cluster;
`c_w` and `1 - c` are invertible. -/
theorem fzliAt (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) : FZLIAt χ := by
  classical
  intro f hf
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  obtain ⟨C, hCmem, hCmax⟩ := ((gammaC χ).filter (fun C => f ⊆ C)).exists_max_image Finset.card
    ⟨f, Finset.mem_filter.2 ⟨hf, Finset.Subset.refl f⟩⟩
  obtain ⟨hCΓ, hfC⟩ := Finset.mem_filter.1 hCmem
  by_cases hfe : f = ∅
  · subst hfe
    exact linearIndependent_empty_type
  have hne : C.Nonempty := (Finset.nonempty_iff_ne_empty.2 hfe).mono hfC
  have hCl : HXRF.IsCluster Q C := ⟨hCΓ, fun C' hC' hCC' =>
    Finset.eq_of_subset_of_card_le hCC' (hCmax C' (Finset.mem_filter.2 ⟨hC', hfC.trans hCC'⟩))⟩
  obtain ⟨Bs, hBs⟩ := HXRF.U07Aux.cluster_basis Q C hCl hne
  have h1 : LinearIndependent ℝ (fun j : C => HXRF.lam Q j) := by
    have := Bs.linearIndependent
    convert this using 1
    funext j
    exact (hBs j).symm
  have h2 : LinearIndependent ℝ (fun j : C => xv χ (j : B →₀ ℝ)) :=
    LinearIndependent.of_comp (HXRF.grp Q (HXRF.cw Q)) h1
  let Lc : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - ρ cs (χ.prod true * χ.prod false)
  have hker : LinearMap.ker Lc = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact (F16.one_sub_cox_bijective cs χ).1.1 hxy
  have h3 : LinearIndependent ℝ (fun j : C => (j : B →₀ ℝ)) := by
    have := h2.map' Lc hker
    convert this using 1
    funext j
    exact (F44.Bridge.xv_sub cs χ j).symm
  refine h3.comp (fun a : f => (⟨a.1, hfC a.2⟩ : C)) ?_
  intro a b h
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

set_option maxHeartbeats 4000000 in
/-- **The bound.** A face of the trace has at most `dim E / 2` atoms in each copy. -/
theorem class_bound (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hFZ : FZLIAt χ) (hXI : XIAt cs χ ω k)
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r)
    (σ : Module.End ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (hσJ : ∀ z, σ (cJ z) = cJ (σ z)) (π : XiVtx B ≃ XiVtx B)
    (hFan : IsCompleteFan (fixIn ⊤ σ) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π))
    (c : Finset (AtomOf (XiVtx B))) (hc : c ∈ orbitC (Xi cs χ ω k) π) (b : Bool) :
    2 * (c ∩ halfAtoms (orbitC (Xi cs χ ω k) π) b).card ≤ Module.finrank ℝ (fixIn ⊤ σ) := by
  classical
  set D := orbitC (Xi cs χ ω k) π
  set A := c ∩ halfAtoms D b with hAdef
  have hXic : ∀ s ∈ Xi cs χ ω k, ∀ t, t ⊆ s → t ∈ Xi cs χ ω k :=
    fun s hs t hts => F74.SphPerm.mem_Xi_of_subset cs χ ω k hs hts
  obtain ⟨hcsub, hcXi⟩ := OrbitApi.mem_orbitC_iff.1 hc
  -- each member of `A` is an atom, all of whose vertices are in the copy `b`
  have hAat : ∀ x ∈ A, x.val ∈ atoms (Xi cs χ ω k) π := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hcsub (Finset.mem_inter.1 hx).1)
    exact ha
  have hAb : ∀ x ∈ A, ∀ v ∈ x.val, v.half = b := fun x hx =>
    (Finset.mem_filter.1 (Finset.mem_inter.1 hx).2).2
  have hAne : ∀ x ∈ A, x.val.Nonempty := fun x hx => (atoms_spec _ _ x.val (hAat x hx)).2.1
  set U := A.biUnion AtomOf.val with hUdef
  have hUc : U ⊆ c.biUnion AtomOf.val := Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left
  have hUXi : U ∈ Xi cs χ ω k := hXic _ hcXi _ hUc
  have hUb : ∀ v ∈ U, v.half = b := fun v hv => by
    obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.1 hv
    exact hAb x hx v hvx
  set t := U.image XiVtx.vtx with htdef
  have hUt : U = t.image (XiVtx.mk b) := F74.RowAtoms.eq_image_vtx hUb
  have htcpf : t ∈ cpf cs χ := (F74.RowFaces.xi_half_faces cs χ ω k hU1 b t).1 (hUt ▸ hUXi)
  have hind := cpf_pts_indep cs χ hFZ htcpf
  -- disjointness of the atoms of `A`
  have hdisj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint x.val y.val := fun x hx y hy hxy =>
    atoms_disjoint hXic π (hAat x hx) (hAat y hy) (fun h => hxy (by rcases x with ⟨xv⟩; rcases y with ⟨yv⟩; simp only at h; subst h; rfl))
  -- the atom of a vertex
  have hex : ∀ v ∈ U, ∃ x ∈ A, v ∈ x.val := fun v hv => Finset.mem_biUnion.1 hv
  let atm : XiVtx B → AtomOf (XiVtx B) := fun v => if h : v ∈ U then (hex v h).choose else ⟨∅⟩
  have hatm : ∀ x ∈ A, ∀ v ∈ x.val, atm v = x := by
    intro x hx v hv
    have hvU : v ∈ U := Finset.mem_biUnion.2 ⟨x, hx, hv⟩
    simp only [atm, dif_pos hvU]
    obtain ⟨h1, h2⟩ := (hex v hvU).choose_spec
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ h1 x hx hne) h2 hv
  -- vectors in `E`
  have hE1 : ∀ x ∈ A, orbitSum (xiRay χ k) x ∈ fixIn ⊤ σ := fun x hx =>
    hFan.2.1 c hc x (Finset.mem_inter.1 hx).1
  have hE2 : ∀ z ∈ fixIn ⊤ σ, cJ z ∈ fixIn ⊤ σ := by
    intro z hz
    unfold fixIn at hz ⊢
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hz ⊢
    refine ⟨Submodule.mem_top, ?_⟩
    have h2 : σ z = z := by
      have := hz.2
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
      exact this
    rw [LinearMap.sub_apply, Module.End.one_apply, hσJ, h2, sub_self]
  let g : (A ⊕ A) → fixIn ⊤ σ := fun i => match i with
    | Sum.inl x => ⟨orbitSum (xiRay χ k) x.1, hE1 x.1 x.2⟩
    | Sum.inr x => ⟨cJ (orbitSum (xiRay χ k) x.1), hE2 _ (hE1 x.1 x.2)⟩
  have hg' : LinearIndependent ℝ (fun i => ((g i : fixIn ⊤ σ) : (B →₀ ℝ) × (B →₀ ℝ))) := by
    apply Fintype.linearIndependent_iff.2
    intro coef hsum
    -- the relation in `V × V`
    have hsum' : ∑ x : A, (coef (Sum.inl x) • orbitSum (xiRay χ k) x.1 +
        coef (Sum.inr x) • cJ (orbitSum (xiRay χ k) x.1)) = 0 := by
      rw [Fintype.sum_sum_type] at hsum
      rw [← hsum, Finset.sum_add_distrib]
    -- as a sum over the vertices
    let α : XiVtx B → ℝ := fun v => if h : atm v ∈ A then coef (Sum.inl ⟨atm v, h⟩) else 0
    let β : XiVtx B → ℝ := fun v => if h : atm v ∈ A then coef (Sum.inr ⟨atm v, h⟩) else 0
    have hαx : ∀ x : A, ∀ v ∈ x.1.val, α v = coef (Sum.inl x) := fun x v hv => by
      simp only [α, hatm x.1 x.2 v hv, dif_pos x.2]
    have hβx : ∀ x : A, ∀ v ∈ x.1.val, β v = coef (Sum.inr x) := fun x v hv => by
      simp only [β, hatm x.1 x.2 v hv, dif_pos x.2]
    have hvert : ∑ v ∈ U, (α v • xiRay χ k v + β v • cJ (xiRay χ k v)) = 0 := by
      rw [hUdef, Finset.sum_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)]
      rw [← hsum', ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold orbitSum
      rw [Finset.smul_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hαx x v hv, hβx x v hv]
    -- the two components
    have hJ : ∀ v : XiVtx B, cJ (xiRay χ k v) = (-(Real.sin (xiAngle χ k v) • v.vtx.pt), Real.cos (xiAngle χ k v) • v.vtx.pt) :=
      fun v => by simp [cJ, xiRay]
    have hfst : ∑ v ∈ U, (α v * Real.cos (xiAngle χ k v) - β v * Real.sin (xiAngle χ k v)) • v.vtx.pt = 0 := by
      have := congrArg Prod.fst hvert
      rw [Prod.fst_sum, Prod.fst_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hJ]
      simp only [xiRay, Prod.fst_add, Prod.smul_fst, sub_smul, smul_smul, smul_neg]
      abel
    have hsnd : ∑ v ∈ U, (α v * Real.sin (xiAngle χ k v) + β v * Real.cos (xiAngle χ k v)) • v.vtx.pt = 0 := by
      have := congrArg Prod.snd hvert
      rw [Prod.snd_sum, Prod.snd_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hJ]
      simp only [xiRay, Prod.snd_add, Prod.smul_snd, add_smul, smul_smul]
    -- independence over the vertices
    have hinjU : Set.InjOn XiVtx.vtx (U : Set (XiVtx B)) := fun v hv w hw h => by
      cases v; cases w
      simp only at h
      have := (hUb _ hv).trans (hUb _ hw).symm
      simp only at this
      rw [this, h]
    have hzero : ∀ G : XiVtx B → ℝ, ∑ v ∈ U, G v • v.vtx.pt = 0 → ∀ v ∈ U, G v = 0 := by
      intro G hG v hv
      have hGt : ∑ w : t, G (XiVtx.mk b w.1) • (w.1 : CPFVtx B).pt = 0 := by
        rw [Finset.sum_coe_sort t (fun w => G (XiVtx.mk b w) • w.pt), htdef, Finset.sum_image hinjU]
        rw [← hG]
        refine Finset.sum_congr rfl fun w hw => ?_
        have : XiVtx.mk b w.vtx = w := F74.RowAtoms.mk_vtx (hUb w hw)
        rw [this]
      have := (Fintype.linearIndependent_iff.1 hind) (fun w => G (XiVtx.mk b w.1)) hGt
        ⟨v.vtx, Finset.mem_image_of_mem _ hv⟩
      simp only at this
      rwa [F74.RowAtoms.mk_vtx (hUb v hv)] at this
    have hab : ∀ v ∈ U, α v = 0 ∧ β v = 0 := by
      intro v hv
      have h1 := hzero _ hfst v hv
      have h2 := hzero _ hsnd v hv
      have hcs := Real.sin_sq_add_cos_sq (xiAngle χ k v)
      constructor
      · have : α v = Real.cos (xiAngle χ k v) * (α v * Real.cos (xiAngle χ k v) - β v * Real.sin (xiAngle χ k v)) +
            Real.sin (xiAngle χ k v) * (α v * Real.sin (xiAngle χ k v) + β v * Real.cos (xiAngle χ k v)) := by
          linear_combination (-(α v)) * hcs
        rw [this, h1, h2]; ring
      · have : β v = Real.cos (xiAngle χ k v) * (α v * Real.sin (xiAngle χ k v) + β v * Real.cos (xiAngle χ k v)) -
            Real.sin (xiAngle χ k v) * (α v * Real.cos (xiAngle χ k v) - β v * Real.sin (xiAngle χ k v)) := by
          linear_combination (-(β v)) * hcs
        rw [this, h1, h2]; ring
    intro i
    rcases i with x | x
    · obtain ⟨v, hv⟩ := hAne x.1 x.2
      have hvU : v ∈ U := Finset.mem_biUnion.2 ⟨x.1, x.2, hv⟩
      rw [← hαx x v hv]
      exact (hab v hvU).1
    · obtain ⟨v, hv⟩ := hAne x.1 x.2
      have hvU : v ∈ U := Finset.mem_biUnion.2 ⟨x.1, x.2, hv⟩
      rw [← hβx x v hv]
      exact (hab v hvU).2
  have hg : LinearIndependent ℝ g := LinearIndependent.of_comp (fixIn ⊤ σ).subtype hg'
  have := hg.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe] at this
  omega

theorem sigR_cJ (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : ℕ) (u : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    sigR cs χ j u (cJ z) = cJ (sigR cs χ j u z) := by
  have hrot : ∀ φ : ℝ, ∀ z : (B →₀ ℝ) × (B →₀ ℝ), rotC φ (cJ z) = cJ (rotC φ z) := by
    intro φ z
    unfold rotC
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]
  have hact : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), cAct cs u (cJ z) = cJ (cAct cs u z) := by
    intro z
    simp [cAct, cJ]
  have hpow : ∀ n : ℕ, ∀ z : (B →₀ ℝ) × (B →₀ ℝ), (rotC (phiR χ) ^ n) (cJ z) = cJ ((rotC (phiR χ) ^ n) z) := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hrot]
  unfold sigR
  rw [Module.End.mul_apply, Module.End.mul_apply, hact, hpow]

/-! ## Assembly -/

theorem verts_trace_subset' (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (τ : CPFVtx B → CPFVtx B) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = ⟨v.half, τ v.vtx⟩) :
    verts (orbitC (Xi cs χ ω k) π) ⊆
      halfAtoms (orbitC (Xi cs χ ω k) π) false ∪ halfAtoms (orbitC (Xi cs χ ω k) π) true := by
  intro A hA
  have hA' := hA
  rw [F16.verts_orbitC] at hA'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hA'
  obtain ⟨haY, -, hinv, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
  have ha0Y : a.filter (fun v => v.half = false) ∈ Xi cs χ ω k :=
    F74.SphPerm.mem_Xi_of_subset cs χ ω k haY (Finset.filter_subset _ a)
  have ha0inv : (a.filter (fun v => v.half = false)).image π = a.filter (fun v => v.half = false) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hva, hvh⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · rw [← hinv]
        exact Finset.mem_image_of_mem _ hva
      · rw [hπ a haY v hva]
        exact hvh
    · exact (Finset.card_image_of_injective _ π.injective).ge
  by_cases h0 : (a.filter (fun v => v.half = false)).Nonempty
  · have heq := hmin _ ha0Y (Finset.filter_subset _ a) h0 ha0inv
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hA, fun v hv => ?_⟩)
    have hv' : v ∈ a.filter (fun v => v.half = false) := by
      rw [heq]
      exact hv
    exact (Finset.mem_filter.1 hv').2
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hA, fun v hv => ?_⟩)
    have hvh : ¬ v.half = false := fun h => h0 ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩
    cases hb : v.half
    · exact absurd hb hvh
    · rfl

theorem rotcm_of (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hXI : XIAt cs χ ω k)
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r)
    (hFZ : FZLIAt χ) (hR : XiRotAt cs χ ω k) (j : ℕ) (u : W) :
    IsCM (rotRow cs χ j u) := by
  classical
  obtain ⟨π, hπ, hFan, hH, hind⟩ := trace_rot cs χ ω k hXI hU1 hR (rayRot cs hirr χ ω k hk) j u
  have hcov : ∀ s ∈ orbitC (Xi cs χ ω k) π,
      s ⊆ halfAtoms (orbitC (Xi cs χ ω k) π) false ∪ halfAtoms (orbitC (Xi cs χ ω k) π) true := by
    intro s hs x hx
    have hxv : x ∈ verts (orbitC (Xi cs χ ω k) π) := by
      unfold verts
      refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hx⟩, ?_⟩
      exact (orbitC_isComplex _ π hXI.1).2 s hs {x} (Finset.singleton_subset_iff.2 hx)
    exact verts_trace_subset' cs χ ω k (fun x => (Rx χ)^[j] (act cs u x)) π hπ hxv
  have hb : ∀ c ∈ orbitC (Xi cs χ ω k) π, ∀ b : Bool,
      2 * ((c ∩ halfAtoms (orbitC (Xi cs χ ω k) π) b).card : ℤ) ≤
        ((Module.finrank ℝ (fixIn ⊤ (sigR cs χ j u)) : ℤ) - 1) + 1 := by
    intro c hc b
    have := class_bound cs χ ω k hFZ hXI hU1 (sigR cs χ j u) (sigR_cJ cs χ j u) π hFan c hc b
    omega
  have hsplit := cm_split (orbitC (Xi cs χ ω k) π) ((Module.finrank ℝ (fixIn ⊤ (sigR cs χ j u)) : ℤ) - 1) _ _ hH hcov
    (F74.Sph.disjoint_halfAtoms _ _) (fun c hc => hb c hc false) (fun c hc => hb c hc true)
  have hcm := hsplit.1
  rw [hind false] at hcm
  have hiso := F11.Iso.simpIso_image (F74.RowIso.atomEmb false) (rotRow cs χ j u)
    (orbitC_isComplex _ _ (cpf_isComplex cs χ))
  exact (F11.simpIso_isCM _ _ hiso).2 hcm

end Proofs

/-- for every finite irreducible system, colouring, fundamental weights and decoration, the rotation `R` on both
copies maps the faces of the doubled cluster fan onto its faces (proved below: `xirot`). -/
def XIROT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiRotAt cs χ ω k

def ROTCM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (j : ℕ) (u : W),
      IsCM (rotRow cs χ j u) ∧ IsPure (rotRow cs χ j u)

theorem xirot : XIROT := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  exact L85XR.xiRot cs hM χ hω k hk

def UNIT_L85ROTCM : Prop := F74.XI → F74.U1E → ROTCM

theorem unitProof_L85ROTCM : UNIT_L85ROTCM := by
  intro hXI hU1 B W _ _ M _ _ cs hM χ j u
  have hROT := xirot
  have hFZ : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs), FZLIAt χ :=
    fun B W _ _ M _ _ cs hM χ => fzliAt cs hM χ
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  have h := rotcm_of cs hM χ ω k hk (hXI B W M cs hM χ ω hω k hk) (hU1 B W M cs hM χ ω hω k hk) (hFZ B W M cs hM χ)
    (hROT B W M cs hM χ ω hω k hk) j u
  exact ⟨h, F31.PureGlue.isPure_of_isCM _ h⟩

end L85ROT
