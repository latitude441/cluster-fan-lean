/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Steps.R0
public import Library.Steps.S1
public import Library.Steps.G4
public import Library.Steps.G5
public import Library.Steps.F4b
public import Library.Steps.F2a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace S2

open F26

/-- a region of `Y` is a piece `R` of `N₂` with `R ⊆ Y`; `span` is `Submodule.span ℝ`; -/
def UNIT_S2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q ρ : B →₀ ℝ) (ε : ℝ) (N N₂ Y : Set (B →₀ ℝ)),
    N = R0.NQ cs q → C2.IsPiece χ e N Y →
    (∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) → 0 < ε →
    N₂ = R0.NQ cs (q - ε • ρ) → N₂ = N ∪ R0.PhiQpos cs q →
    -- (a)
    (∀ w ∈ Y, ∃ R : Set (B →₀ ℝ), (C2.IsPiece χ e N₂ R ∧ R ⊆ Y) ∧
      G5.Ro χ e w ∩ R0.PhiQ cs q ⊆ Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q)) ∧
    -- (b)
    (∀ R : Set (B →₀ ℝ), C2.IsPiece χ e N₂ R → R ⊆ Y →
      ∃ Rs : Set (B →₀ ℝ), (C2.IsPiece χ e N₂ Rs ∧ Rs ⊆ Y) ∧ C2.NPlus χ e N₂ Rs ∩ R0.PhiQ cs q = ∅ ∧
        Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) ≤ Submodule.span ℝ (C2.NMinus χ e N₂ Rs ∩ R0.PhiQ cs q))

end S2

namespace S2Aux

open F26
open Classical

section Pi

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

noncomputable abbrev PF (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  HXF4BAux.PosF (Glue.toF16 χ) e S

theorem mem_PF (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ} :
    γ ∈ PF χ e S ↔ γ ∈ G3.PhiS χ e S ∧ γ ∈ positiveRoots cs := by
  rw [PF, HXF4BAux.mem_PosF]; exact Iff.rfl

theorem piS_iff (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ} :
    γ ∈ G5.PiS χ e S ↔ HXF4BAux.IndP (PF χ e S) γ :=
  HXF4BAux.PiS_iff (Glue.toF16 χ) e S

theorem PF_nn (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    ∀ q ∈ PF χ e S, HXF4BAux.Nn q ∧ q ≠ 0 := fun q hq =>
  ⟨fun k => ((mem_PF χ e S).1 hq).2.2 k, F16.Glue.root_ne_zero cs ((mem_PF χ e S).1 hq).1.1⟩

theorem PF_norm (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    ∀ p ∈ PF χ e S, HXF4BAux.Gf M p p = 2 := fun p hp =>
  HXF4BAux.root_norm cs ((mem_PF χ e S).1 hp).1.1

theorem PF_np (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    ∀ β ∈ PF χ e S, ∀ γ ∈ PF χ e S, ∀ t : ℝ, 0 < t → β = t • γ → β = γ := by
  intro β hβ γ' hγ' t ht h
  have h1 := PF_norm χ e S β hβ
  have h2 := PF_norm χ e S γ' hγ'
  rw [h] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  rw [h2] at h1
  have ht1 : t = 1 := by nlinarith
  rw [h, ht1, one_smul]

theorem piS_sub (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ} (h : γ ∈ G5.PiS χ e S) :
    γ ∈ PF χ e S := ((piS_iff χ e S).1 h).1

theorem piS_pos (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ} (h : γ ∈ G5.PiS χ e S) :
    γ ∈ positiveRoots cs := ((mem_PF χ e S).1 (piS_sub χ e S h)).2

/-- every positive root of `Φ_S` is a nonnegative combination of `Π_S`. -/
theorem decomp (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ} (hγ : γ ∈ PF χ e S) :
    ∃ (T : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ), (∀ β ∈ T, β ∈ G5.PiS χ e S ∧ 0 ≤ c β) ∧
      γ = ∑ β ∈ T, c β • β := by
  have h1 := HXF4BAux.gen (PF χ e S).card (PF χ e S) rfl (PF_nn χ e S) (PF_np χ e S) γ hγ
  obtain ⟨f, -, hsum⟩ := Submodule.mem_span_finset.1 h1
  refine ⟨(PF χ e S).filter (fun δ => δ ∉ Submodule.span NNReal (((PF χ e S).erase δ : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))),
    fun β => (f β : ℝ), fun β hβ => ?_, ?_⟩
  · have hβ' := Finset.mem_filter.1 hβ
    exact ⟨(piS_iff χ e S).2 ⟨hβ'.1, hβ'.2⟩, NNReal.coe_nonneg _⟩
  · exact hsum.symm.trans (Finset.sum_congr rfl (fun a _ => by rw [NNReal.smul_def]))

theorem piS_neg (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {p q : B →₀ ℝ}
    (hp : p ∈ G5.PiS χ e S) (hq : q ∈ G5.PiS χ e S) (hpq : p ≠ q) : E1.formP M p q ≤ 0 := by
  have := HXF4BAux.neg_pair (HXF4BAux.Gf M) (HXF4BAux.Gf_symm M) (PF χ e S) (PF_nn χ e S) (PF_np χ e S)
    (fun p hp q hq => HXF4BAux.refl_PF (Glue.toF16 χ) e S hp hq) ((piS_iff χ e S).1 hp) ((piS_iff χ e S).1 hq) hpq
  rwa [HXF4BAux.Gf_apply] at this

theorem piS_indep (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (D : Finset (B →₀ ℝ))
    (hD : ∀ p ∈ D, p ∈ G5.PiS χ e S) : LinearIndepOn ℝ id (D : Set (B →₀ ℝ)) := by
  refine HXF4BAux.indep_core (HXF4BAux.Gf M) (HXF4BAux.Gf_pos cs) D
    (fun p hp => PF_nn χ e S p (piS_sub χ e S (hD p hp))) (fun p hp q hq hpq => ?_)
  rw [HXF4BAux.Gf_apply]
  exact piS_neg χ e S (hD p hp) (hD q hq) hpq

/-- independent vectors take prescribed values under the form. -/
theorem eval_surj (M : CoxeterMatrix B) (hpd : ∀ v : B →₀ ℝ, v ≠ 0 → 0 < E1.formP M v v)
    (D : Finset (B →₀ ℝ)) (hli : LinearIndepOn ℝ id (D : Set (B →₀ ℝ))) (f : (B →₀ ℝ) → ℝ) :
    ∃ v : B →₀ ℝ, ∀ d ∈ D, E1.formP M d v = f d := by
  let U : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ (D : Set (B →₀ ℝ))
  let Ψ : U →ₗ[ℝ] (D → ℝ) := LinearMap.pi (fun d : D => (S1Aux.lfm M d.1).comp U.subtype)
  have hΨ : ∀ u d, Ψ u d = E1.formP M d.1 u.1 := fun u d => by
    simp [Ψ, S1Aux.lfm_apply]
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : ∀ d ∈ D, E1.formP M d u.1 = 0 := fun d hd => by
      have := congrFun hu ⟨d, hd⟩
      rwa [hΨ] at this
    have h1 := S1Aux.span_orth M u.1 (D : Set (B →₀ ℝ)) (fun d hd => h0 d hd) u.1 u.2
    by_contra hne
    have hne' : u.1 ≠ 0 := fun h => hne (Subtype.ext h)
    have := hpd u.1 hne'
    linarith
  have hfr : Module.finrank ℝ U = Module.finrank ℝ (D → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact finrank_span_finset_eq_card hli
  have hsurj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := U) (V₂ := (D → ℝ)) hfr (f := Ψ)).1 hinj
  obtain ⟨u, hu⟩ := hsurj (fun d => f d.1)
  refine ⟨u.1, fun d hd => ?_⟩
  have := congrFun hu ⟨d, hd⟩
  rwa [hΨ] at this

end Pi

section Basic

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B}

theorem formP_comm (M : CoxeterMatrix B) (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x :=
  HXE1Aux.fsymm x y

theorem formP_sub_smul_right (M : CoxeterMatrix B) (γ x y : B →₀ ℝ) (t : ℝ) :
    E1.formP M γ (x - t • y) = E1.formP M γ x - t * E1.formP M γ y := by
  rw [formP_comm M γ, HXF4BAux.formP_sub_smul, formP_comm M x, formP_comm M y]

theorem formP_coord (M : CoxeterMatrix B) (π d : B →₀ ℝ) :
    E1.formP M π d = ∑ i, d i * E1.formP M π (Finsupp.single i 1) := by
  have hd : d = ∑ i, d i • (Finsupp.single i (1 : ℝ)) := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  conv_lhs => rw [hd, formP_comm, S1Aux.formP_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [formP_comm M (Finsupp.single i 1) π]

/-- a bound of the form on a coordinate box. -/
theorem form_bound (M : CoxeterMatrix B) (π : B →₀ ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : ℝ) (d : B →₀ ℝ), 0 ≤ η → (∀ i, |d i| ≤ η) → |E1.formP M π d| ≤ K * η := by
  refine ⟨∑ i, |E1.formP M π (Finsupp.single i 1)|, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  intro η d hη hd
  rw [formP_coord M π d]
  calc |∑ i, d i * E1.formP M π (Finsupp.single i 1)|
      ≤ ∑ i, |d i * E1.formP M π (Finsupp.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, η * |E1.formP M π (Finsupp.single i 1)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
    _ = (∑ i, |E1.formP M π (Finsupp.single i 1)|) * η := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- a small positive number below finitely many positive ratios. -/
theorem small_t {α : Type} (A : Finset α) (a b : α → ℝ) (h : ∀ x ∈ A, 0 < a x ∧ 0 ≤ b x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ A, t * b x < a x := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x A hx ih =>
    obtain ⟨t, ht, htA⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨hax, hbx⟩ := h x (Finset.mem_insert_self x A)
    refine ⟨min t (a x / (2 * (b x + 1))), lt_min ht (by positivity), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · have h1 : min t (a y / (2 * (b y + 1))) ≤ a y / (2 * (b y + 1)) := min_le_right _ _
      calc min t (a y / (2 * (b y + 1))) * b y ≤ a y / (2 * (b y + 1)) * b y :=
            mul_le_mul_of_nonneg_right h1 hbx
        _ < a y := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (h y (Finset.mem_insert_of_mem hy)).2) (htA y hy)

end Basic

section Carrier

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem piece_not_ON {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hY : C2.IsPiece χ e N Y)
    {w : B →₀ ℝ} (hw : w ∈ Y) : w ∉ C1.ON χ e N := by
  obtain ⟨x, hx, rfl⟩ := hY
  have h1 := connectedComponentIn_subset ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) hw
  obtain ⟨w', hw', hww'⟩ := h1
  have : w' = w := DFunLike.coe_injective hww'
  rw [← this]; exact hw'

theorem Ro_not_N {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hY : C2.IsPiece χ e N Y)
    {w : B →₀ ℝ} (hw : w ∈ Y) {γ : B →₀ ℝ} (hγ : γ ∈ N) : γ ∉ G5.Ro χ e w := by
  intro h
  apply piece_not_ON hY hw
  exact Set.mem_iUnion₂.2 ⟨γ, hγ, h.2⟩

theorem exists_carrier (χ : Bicolouring cs) (e : Bool) (w : B →₀ ℝ) : ∃ S, G4.IsCarrier χ e w S := by
  obtain ⟨S, hS, t, ht, hyt⟩ := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).1 w
  exact ⟨S, hS, t, ht, hyt⟩

theorem Ro_iff {χ : Bicolouring cs} {e : Bool} {w : B →₀ ℝ} {S : Finset (B →₀ ℝ)}
    (hc : G4.IsCarrier χ e w S) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) :
    γ ∈ G5.Ro χ e w ↔ γ ∈ G3.PhiS χ e S := by
  have := ((G4.unitProof_G4 B W M cs χ e γ hγ).1 w S hc)
  constructor
  · intro h; exact this.2 h.2
  · intro h; exact ⟨hγ, this.1 h⟩

noncomputable def PiT (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (S : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  (PF χ e S).filter (fun π => π ∈ G5.PiS χ e S ∧ E1.formP M π q = 0)

theorem mem_PiT {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {S : Finset (B →₀ ℝ)} {π : B →₀ ℝ} :
    π ∈ PiT χ e q S ↔ π ∈ G5.PiS χ e S ∧ E1.formP M π q = 0 := by
  unfold PiT
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨piS_sub χ e S h.1, h⟩⟩

/-- the roots of `Φ_S ∩ Φ_q^+` are positive combinations of `Π_T`. -/
theorem decompT {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {N Y : Set (B →₀ ℝ)} (hN : N = R0.NQ cs q)
    (hY : C2.IsPiece χ e N Y) {w : B →₀ ℝ} (hw : w ∈ Y) {S : Finset (B →₀ ℝ)} (hc : G4.IsCarrier χ e w S)
    {γ : B →₀ ℝ} (hγ : γ ∈ G5.Ro χ e w) (hq : E1.formP M γ q = 0) :
    ∃ (T1 : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ), (∀ β ∈ T1, β ∈ PiT χ e q S ∧ 0 < c β) ∧
      γ = ∑ β ∈ T1, c β • β := by
  have hγPF : γ ∈ PF χ e S := (mem_PF χ e S).2 ⟨(Ro_iff hc hγ.1).1 hγ, hγ.1⟩
  obtain ⟨T0, c, hT0, hsum⟩ := decomp χ e S hγPF
  have hbq : ∀ β ∈ T0, 0 ≤ E1.formP M β q := by
    intro β hβ
    have hβPi := (hT0 β hβ).1
    have hβPF := piS_sub χ e S hβPi
    have hβpos := ((mem_PF χ e S).1 hβPF).2
    have hβRo : β ∈ G5.Ro χ e w := (Ro_iff hc hβpos).2 ((mem_PF χ e S).1 hβPF).1
    by_contra hneg
    push_neg at hneg
    exact Ro_not_N hY hw (by rw [hN]; exact ⟨hβpos, hneg⟩) hβRo
  have hq' : ∑ β ∈ T0, c β * E1.formP M β q = 0 := by
    rw [← S1Aux.formP_sum_left, ← hsum]; exact hq
  have hterm : ∀ β ∈ T0, c β * E1.formP M β q = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => mul_nonneg (hT0 β hβ).2 (hbq β hβ))).1 hq'
  refine ⟨T0.filter (fun β => c β ≠ 0), c, fun β hβ => ?_, ?_⟩
  · obtain ⟨hβT, hcb⟩ := Finset.mem_filter.1 hβ
    refine ⟨mem_PiT.2 ⟨(hT0 β hβT).1, ?_⟩, lt_of_le_of_ne (hT0 β hβT).2 (Ne.symm hcb)⟩
    have := hterm β hβT
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcb
    · exact h
  · rw [hsum]
    refine (Finset.sum_filter_of_ne fun β _ hne => ?_).symm
    intro h; apply hne; rw [h, zero_smul]

theorem decompT_neg {χ : Bicolouring cs} {e : Bool} {q : B →₀ ℝ} {S : Finset (B →₀ ℝ)}
    {T1 : Finset (B →₀ ℝ)} {c : (B →₀ ℝ) → ℝ} {γ : B →₀ ℝ} (h : ∀ β ∈ T1, β ∈ PiT χ e q S ∧ 0 < c β)
    (hγ : γ = ∑ β ∈ T1, c β • β) (hγ0 : γ ≠ 0) {x : B →₀ ℝ}
    (hx : ∀ π ∈ PiT χ e q S, E1.formP M π x < 0) : E1.formP M γ x < 0 := by
  have hne : T1.Nonempty := by
    rcases T1.eq_empty_or_nonempty with h0 | h0
    · exfalso; apply hγ0; rw [hγ, h0]; simp
    · exact h0
  rw [hγ, S1Aux.formP_sum_left]
  exact Finset.sum_neg (fun β hβ => mul_neg_of_pos_of_neg (h β hβ).2 (hx β (h β hβ).1)) hne

end Carrier

section Region

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the box around `w`. -/
def Nb (w : B →₀ ℝ) (r : ℝ) (x : B →₀ ℝ) : Prop := ∀ i, |x i - w i| < r

theorem convex_H (w : B →₀ ℝ) (r : ℝ) (P : Finset (B →₀ ℝ)) (M : CoxeterMatrix B) :
    Convex ℝ {x : B →₀ ℝ | Nb w r x ∧ ∀ π ∈ P, E1.formP M π x < 0} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun π hπ => ?_⟩
  · have h1 := hx.1 i
    have h2 := hy.1 i
    have : (a • x + b • y) i - w i = a * (x i - w i) + b * (y i - w i) := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have : w i = (a + b) * w i := by rw [hab, one_mul]
      nlinarith [this]
    rw [this]
    calc |a * (x i - w i) + b * (y i - w i)| ≤ |a * (x i - w i)| + |b * (y i - w i)| := abs_add_le _ _
      _ = a * |x i - w i| + b * |y i - w i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < r := by
          have hm : max |x i - w i| |y i - w i| < r := max_lt h1 h2
          have e1 : a * |x i - w i| ≤ a * max |x i - w i| |y i - w i| :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) ha
          have e2 : b * |y i - w i| ≤ b * max |x i - w i| |y i - w i| :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hb
          have e3 : a * max |x i - w i| |y i - w i| + b * max |x i - w i| |y i - w i| =
              max |x i - w i| |y i - w i| := by rw [← add_mul, hab, one_mul]
          linarith
  · have e1 : E1.formP M π (a • x + b • y) = a * E1.formP M π x + b * E1.formP M π y := by
      rw [formP_comm M π, S1Aux.formP_add_left, S1Aux.formP_smul_left, S1Aux.formP_smul_left,
        formP_comm M x, formP_comm M y]
    rw [e1]
    have h1 := hx.2 π hπ
    have h2 := hy.2 π hπ
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h] at hab ⊢
      have : b = 1 := by linarith
      rw [this]; linarith
    · nlinarith

theorem exists_region (χ : Bicolouring cs) (e : Bool) (q ρ : B →₀ ℝ) (ε : ℝ) (N N₂ Y : Set (B →₀ ℝ))
    (hN : N = R0.NQ cs q) (hY : C2.IsPiece χ e N Y)
    (hρ : ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) (hε : 0 < ε)
    (h2a : N₂ = R0.NQ cs (q - ε • ρ)) (h2b : N₂ = N ∪ R0.PhiQpos cs q)
    {w : B →₀ ℝ} (hw : w ∈ Y) {S : Finset (B →₀ ℝ)} (hc : G4.IsCarrier χ e w S) :
    ∃ (ε0 : ℝ) (R : Set (B →₀ ℝ)), 0 < ε0 ∧ C2.IsPiece χ e N₂ R ∧ R ⊆ Y ∧
      (∀ x, Nb w ε0 x → (∀ π ∈ PiT χ e q S, E1.formP M π x < 0) → x ∈ R) ∧
      (∀ π ∈ PiT χ e q S, ∀ x, Nb w ε0 x → (x ∈ G2.Wall χ e π ↔ E1.formP M π x = 0)) ∧
      (∃ x0, Nb w ε0 x0 ∧ ∀ π ∈ PiT χ e q S, E1.formP M π x0 < 0) := by
  classical
  have hcoN : C1.IsCoClosed cs N := by rw [hN]; exact HXH6Aux.nq_cc χ e q
  obtain ⟨⟨ε1, hε1, hRo⟩, -, hcc⟩ := G5.unitProof_G5 B W M cs χ e w S hc
  have hRoπ : ∀ π ∈ PiT χ e q S, π ∈ G5.Ro χ e w := fun π hπ => by
    have h := mem_PiT.1 hπ
    exact (Ro_iff hc (piS_pos χ e S h.1)).2 ((mem_PF χ e S).1 (piS_sub χ e S h.1)).1
  have hex : ∀ β ∈ PiT χ e q S, ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - w i| < ε) →
      (x ∈ G2.Wall χ e β ↔ E1.formP M β x = 0) := by
    intro β hβ
    obtain ⟨ε, hε, h⟩ := hcc β (hRoπ β hβ)
    exact ⟨ε, hε, fun x hx => (h x hx).2 (mem_PiT.1 hβ).1⟩
  choose! εf hεf hεf2 using hex
  obtain ⟨m, hm, hmlt⟩ := HXG4cAux.pos_min (PiT χ e q S) εf (fun β hβ => hεf β hβ)
  set ε0 : ℝ := min ε1 m with hε0def
  have hε0 : 0 < ε0 := lt_min hε1 hm
  have hwall : ∀ π ∈ PiT χ e q S, ∀ x, Nb w ε0 x → (x ∈ G2.Wall χ e π ↔ E1.formP M π x = 0) :=
    fun π hπ x hx => hεf2 π hπ x (fun i => lt_of_lt_of_le (hx i) ((min_le_right _ _).trans (hmlt π hπ).le))
  have hnear1 : ∀ x, Nb w ε0 x → G5.Ro χ e x ⊆ G5.Ro χ e w :=
    fun x hx => hRo x (fun i => lt_of_lt_of_le (hx i) (min_le_left _ _))
  have hH : ∀ x, Nb w ε0 x → (∀ π ∈ PiT χ e q S, E1.formP M π x < 0) → x ∉ C1.ON χ e N₂ := by
    intro x hx hneg hON
    obtain ⟨γ, hγ, hxγ⟩ := Set.mem_iUnion₂.1 hON
    have hγ' := hγ
    rw [h2b] at hγ'
    have hγpos : γ ∈ positiveRoots cs := by
      rcases hγ' with hγ' | hγ'
      · rw [hN] at hγ'; exact hγ'.1
      · exact hγ'.1
    have hRox : γ ∈ G5.Ro χ e x := ⟨hγpos, hxγ⟩
    have hRow := hnear1 x hx hRox
    rcases hγ' with hγ' | hγ'
    · exact Ro_not_N hY hw hγ' hRow
    · obtain ⟨T1, c, hT1, hsum⟩ := decompT hN hY hw hc hRow hγ'.2
      have hγ0 : γ ≠ 0 := F16.Glue.root_ne_zero cs hγpos.1
      have hneg' := decompT_neg hT1 hsum hγ0 hneg
      have h0 : E1.formP M γ x = 0 := hxγ.1
      linarith
  -- the point x0
  obtain ⟨-, -, -, -, -, -, -, -, hd1, -, -, -, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hcoN hY
  obtain ⟨hwP, hwM⟩ := (hd1 w).1 hw
  have hfin := C2a.finite_pos cs
  obtain ⟨t1, ht1, ht1b⟩ := small_t (Finset.univ : Finset B) (fun _ => ε0) (fun i => |ρ i|)
    (fun i _ => ⟨hε0, abs_nonneg _⟩)
  obtain ⟨t2, ht2, ht2b⟩ := small_t (hfin.toFinset.filter (fun γ => γ ∈ C2.NPlus χ e N Y))
    (fun γ => E1.formP M γ w) (fun γ => E1.formP M γ ρ) (by
      intro γ hγ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hγ
      have hpos : γ ∈ positiveRoots cs := hfin.mem_toFinset.1 h1
      exact ⟨hwP γ h2, (hρ γ hpos).le⟩)
  set t : ℝ := min t1 t2 with htdef
  have ht : 0 < t := lt_min ht1 ht2
  have hx0Nb : Nb w ε0 (w - t • ρ) := by
    intro i
    have : (w - t • ρ) i - w i = -(t * ρ i) := by
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [this, abs_neg, abs_mul, abs_of_pos ht]
    calc t * |ρ i| ≤ t1 * |ρ i| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      _ < ε0 := ht1b i (Finset.mem_univ i)
  have hx0neg : ∀ π ∈ PiT χ e q S, E1.formP M π (w - t • ρ) < 0 := by
    intro π hπ
    have hπw : E1.formP M π w = 0 := (hRoπ π hπ).2.1
    have hπpos : π ∈ positiveRoots cs := (hRoπ π hπ).1
    rw [formP_sub_smul_right, hπw]
    have := hρ π hπpos
    nlinarith
  have hNpos : ∀ γ ∈ N, γ ∈ positiveRoots cs := fun γ hγ => by rw [hN] at hγ; exact hγ.1
  have hx0Y : w - t • ρ ∈ Y := by
    refine (hd1 _).2 ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩
    · have hγpos := hNpos γ hγ.1
      have hmem : γ ∈ hfin.toFinset.filter (fun γ => γ ∈ C2.NPlus χ e N Y) :=
        Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hγpos, hγ⟩
      have h1 := ht2b γ hmem
      have h2 : t * E1.formP M γ ρ ≤ t2 * E1.formP M γ ρ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (hρ γ hγpos).le
      rw [formP_sub_smul_right]
      linarith
    · have hγpos := hNpos γ hγ.1
      have h1 := hwM γ hγ
      have h2 := hρ γ hγpos
      rw [formP_sub_smul_right]
      nlinarith
  have hx0N2 : w - t • ρ ∉ C1.ON χ e N₂ := hH _ hx0Nb hx0neg
  -- the region
  let F1 : Set (B → ℝ) := (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ
  let F2 : Set (B → ℝ) := (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N₂)ᶜ
  have hx0F2 : ((w - t • ρ : B →₀ ℝ) : B → ℝ) ∈ F2 := ⟨_, hx0N2, rfl⟩
  have hsub : F2 ⊆ F1 := by
    apply Set.image_mono
    apply Set.compl_subset_compl.2
    intro z hz
    obtain ⟨γ, hγ, hzγ⟩ := Set.mem_iUnion₂.1 hz
    exact Set.mem_iUnion₂.2 ⟨γ, by rw [h2b]; exact Or.inl hγ, hzγ⟩
  refine ⟨ε0, {y | (y : B → ℝ) ∈ connectedComponentIn F2 ((w - t • ρ : B →₀ ℝ) : B → ℝ)}, hε0,
    ⟨w - t • ρ, hx0N2, rfl⟩, ?_, ?_, hwall, ⟨w - t • ρ, hx0Nb, hx0neg⟩⟩
  · intro y hy
    have hcc2 : connectedComponentIn F2 ((w - t • ρ : B →₀ ℝ) : B → ℝ) ⊆
        connectedComponentIn F1 ((w - t • ρ : B →₀ ℝ) : B → ℝ) :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx0F2)
        ((connectedComponentIn_subset _ _).trans hsub)
    have h1 := hcc2 hy
    obtain ⟨x, hx, hYdef⟩ := hY
    rw [hYdef] at hx0Y ⊢
    have h3 := connectedComponentIn_eq hx0Y
    show (y : B → ℝ) ∈ connectedComponentIn F1 (x : B → ℝ)
    rw [h3]; exact h1
  · intro x hx hneg
    let Hset : Set (B →₀ ℝ) := {x | Nb w ε0 x ∧ ∀ π ∈ PiT χ e q S, E1.formP M π x < 0}
    have hconv : Convex ℝ ((fun z : B →₀ ℝ => (z : B → ℝ)) '' Hset) :=
      (convex_H w ε0 (PiT χ e q S) M).linear_image (Finsupp.lcoeFun (R := ℝ) (M := ℝ) (α := B))
    have hsubF2 : ((fun z : B →₀ ℝ => (z : B → ℝ)) '' Hset) ⊆ F2 := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hH z hz.1 hz.2, rfl⟩
    have hx0H : ((w - t • ρ : B →₀ ℝ) : B → ℝ) ∈ ((fun z : B →₀ ℝ => (z : B → ℝ)) '' Hset) :=
      ⟨_, ⟨hx0Nb, hx0neg⟩, rfl⟩
    exact hconv.isPreconnected.subset_connectedComponentIn hx0H hsubF2 ⟨x, ⟨hx, hneg⟩, rfl⟩

end Region

section PartA

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem partA (χ : Bicolouring cs) (e : Bool) (q ρ : B →₀ ℝ) (ε : ℝ) (N N₂ Y : Set (B →₀ ℝ))
    (hN : N = R0.NQ cs q) (hY : C2.IsPiece χ e N Y)
    (hρ : ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) (hε : 0 < ε)
    (h2a : N₂ = R0.NQ cs (q - ε • ρ)) (h2b : N₂ = N ∪ R0.PhiQpos cs q) :
    ∀ w ∈ Y, ∃ R : Set (B →₀ ℝ), (C2.IsPiece χ e N₂ R ∧ R ⊆ Y) ∧
      G5.Ro χ e w ∩ R0.PhiQ cs q ⊆ Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) := by
  classical
  intro w hw
  obtain ⟨S, hc⟩ := exists_carrier χ e w
  obtain ⟨ε0, R, hε0, hRp, hRY, hHR, hwall, x0, hx0, hx0neg⟩ :=
    exists_region χ e q ρ ε N N₂ Y hN hY hρ hε h2a h2b hw hc
  refine ⟨R, ⟨hRp, hRY⟩, ?_⟩
  have hctx : S1Aux.Ctx χ e q ρ ε N N₂ Y R := ⟨hN, hY, hρ, hε, h2a, h2b, hRp, hRY⟩
  have hRoπ : ∀ π ∈ PiT χ e q S, π ∈ G5.Ro χ e w := fun π hπ => by
    have h := mem_PiT.1 hπ
    exact (Ro_iff hc (piS_pos χ e S h.1)).2 ((mem_PF χ e S).1 (piS_sub χ e S h.1)).1
  have hkey : ∀ β ∈ PiT χ e q S, β ∈ C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q := by
    intro β hβ
    have hβPi := mem_PiT.1 hβ
    have hβpos := piS_pos χ e S hβPi.1
    have hβPhiQ : β ∈ R0.PhiQ cs q := ⟨hβpos.1, hβPi.2⟩
    have hβN2 : β ∈ N₂ := by rw [h2b]; exact Or.inr ⟨hβpos, hβPi.2⟩
    refine ⟨?_, hβPhiQ⟩
    obtain ⟨-, ha2, -, -, -, -, -, hc8, -, -, -, -, -⟩ :=
      C2.unitProof_C2 B W M cs χ e N₂ R hctx.ccN2 hRp
    have hgen : ∃ y' ∈ C2.Cl R, C2.IsGeneric χ e β y' := by
      have hli := piS_indep χ e S (PiT χ e q S) (fun p hp => (mem_PiT.1 hp).1)
      obtain ⟨v, hv⟩ := eval_surj M (S1Aux.pdP χ e) (PiT χ e q S) hli
        (fun d => if d = β then 0 else 1)
      have hvβ : E1.formP M β v = 0 := by have := hv β hβ; simpa using this
      have hvπ : ∀ π ∈ PiT χ e q S, π ≠ β → E1.formP M π v = 1 := by
        intro π hπ hne; have := hv π hπ; simpa [hne] using this
      choose! K hK0 hK using fun π (_ : π ∈ PiT χ e q S) => form_bound M π
      obtain ⟨t, ht, htb⟩ := small_t (Finset.univ : Finset B) (fun _ => ε0 / 4) (fun i => |v i|)
        (fun i _ => ⟨by positivity, abs_nonneg _⟩)
      let y0 : B →₀ ℝ := w - t • v
      have hy0Nb : ∀ i, |y0 i - w i| < ε0 / 4 := by
        intro i
        have : y0 i - w i = -(t * v i) := by
          simp only [y0, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
        rw [this, abs_neg, abs_mul, abs_of_pos ht]
        exact htb i (Finset.mem_univ i)
      have hπw : ∀ π ∈ PiT χ e q S, E1.formP M π w = 0 := fun π hπ => (hRoπ π hπ).2.1
      have hy0π : ∀ π ∈ PiT χ e q S, π ≠ β → E1.formP M π y0 = -t := by
        intro π hπ hne
        simp only [y0]
        rw [formP_sub_smul_right, hπw π hπ, hvπ π hπ hne]; ring
      have hy0β : E1.formP M β y0 = 0 := by
        simp only [y0]
        rw [formP_sub_smul_right, hπw β hβ, hvβ]; ring
      have hy0Wall : y0 ∈ G2.Wall χ e β :=
        (hwall β hβ y0 (fun i => lt_of_lt_of_le (hy0Nb i) (by linarith))).2 hy0β
      obtain ⟨η1, hη1, hη1b⟩ := small_t (PiT χ e q S) (fun _ => t / 2) K
        (fun π hπ => ⟨by positivity, hK0 π hπ⟩)
      set η : ℝ := min η1 (ε0 / 4) with hηdef
      have hη : 0 < η := lt_min hη1 (by positivity)
      obtain ⟨y', hy'gen, hy'near⟩ := ha2 β hβpos y0 hy0Wall η hη
      have hy'β : y' ∈ G2.Wall χ e β := by
        have : β ∈ G5.Ro χ e y' := by rw [hy'gen]; exact Set.mem_singleton β
        exact this.2
      have hy'β0 : E1.formP M β y' = 0 := hy'β.1
      have hy'π : ∀ π ∈ PiT χ e q S, E1.formP M π y' ≤ 0 := by
        intro π hπ
        by_cases hπβ : π = β
        · rw [hπβ, hy'β0]
        · have hb := hK π hπ η (y' - y0) hη.le (fun i => by
            have := hy'near i
            simp only [Finsupp.sub_apply]; exact this.le)
          rw [S1Aux.formP_sub_right, hy0π π hπ hπβ] at hb
          have h2 : K π * η ≤ K π * η1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (hK0 π hπ)
          have h3 := hη1b π hπ
          have h4 : η1 * K π = K π * η1 := mul_comm _ _
          have := (abs_le.1 hb).2
          linarith
      have hy'Nb : ∀ i, |y' i - w i| < ε0 / 2 := by
        intro i
        have h1 := abs_sub_le (y' i) (y0 i) (w i)
        have h2 := hy'near i
        have h3 := hy0Nb i
        have h4 : η ≤ ε0 / 4 := min_le_right _ _
        linarith
      refine ⟨y', fun δ hδ => ?_, hy'gen⟩
      obtain ⟨s, hs, hsb⟩ := small_t (Finset.univ : Finset B) (fun _ => min δ (ε0 / 4)) (fun i => |ρ i|)
        (fun i _ => ⟨lt_min hδ (by positivity), abs_nonneg _⟩)
      have hzy : ∀ i, |(y' - s • ρ) i - y' i| < min δ (ε0 / 4) := by
        intro i
        have : (y' - s • ρ) i - y' i = -(s * ρ i) := by
          simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
        rw [this, abs_neg, abs_mul, abs_of_pos hs]
        exact hsb i (Finset.mem_univ i)
      refine ⟨y' - s • ρ, hHR _ (fun i => ?_) (fun π hπ => ?_), fun i => lt_of_lt_of_le (hzy i) (min_le_left _ _)⟩
      · have h1 := abs_sub_le ((y' - s • ρ) i) (y' i) (w i)
        have h2 := hzy i
        have h3 := hy'Nb i
        have h4 : min δ (ε0 / 4) ≤ ε0 / 4 := min_le_right _ _
        linarith
      · rw [formP_sub_smul_right]
        have h1 := hy'π π hπ
        have h2 := hρ π (piS_pos χ e S (mem_PiT.1 hπ).1)
        nlinarith
    obtain ⟨y', hy'Cl, hy'gen⟩ := hgen
    obtain ⟨-, -, hmem⟩ := hc8 β hβN2 y' hy'Cl hy'gen
    rcases hmem with hP | hM
    · exfalso
      have h1 := hP.2.2 x0 (hHR x0 hx0 hx0neg)
      have h2 := hx0neg β hβ
      linarith
    · exact hM
  intro γ hγ
  obtain ⟨T1, c, hT1, hsum⟩ := decompT hN hY hw hc hγ.1 hγ.2.2
  rw [hsum]
  exact Submodule.sum_mem _ (fun β hβ => Submodule.smul_mem _ _ (Submodule.subset_span (hkey β (hT1 β hβ).1)))

end PartA

section PartB

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem partB (χ : Bicolouring cs) (e : Bool) (q ρ : B →₀ ℝ) (ε : ℝ) (N N₂ Y : Set (B →₀ ℝ))
    (hN : N = R0.NQ cs q) (hY : C2.IsPiece χ e N Y)
    (hρ : ∀ γ ∈ positiveRoots cs, 0 < E1.formP M γ ρ) (hε : 0 < ε)
    (h2a : N₂ = R0.NQ cs (q - ε • ρ)) (h2b : N₂ = N ∪ R0.PhiQpos cs q)
    (hA : ∀ w ∈ Y, ∃ R : Set (B →₀ ℝ), (C2.IsPiece χ e N₂ R ∧ R ⊆ Y) ∧
      G5.Ro χ e w ∩ R0.PhiQ cs q ⊆ Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q)) :
    ∀ R : Set (B →₀ ℝ), C2.IsPiece χ e N₂ R → R ⊆ Y →
      ∃ Rs : Set (B →₀ ℝ), (C2.IsPiece χ e N₂ Rs ∧ Rs ⊆ Y) ∧ C2.NPlus χ e N₂ Rs ∩ R0.PhiQ cs q = ∅ ∧
        Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) ≤ Submodule.span ℝ (C2.NMinus χ e N₂ Rs ∩ R0.PhiQ cs q) := by
  classical
  let d : Set (B →₀ ℝ) → ℕ := fun R => Module.finrank ℝ (Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q))
  have hdle : ∀ R, d R ≤ Fintype.card B := fun R => by
    have := Submodule.finrank_le (Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q))
    simpa using this
  have key : ∀ m : ℕ, ∀ R : Set (B →₀ ℝ), C2.IsPiece χ e N₂ R → R ⊆ Y → Fintype.card B - d R = m →
      ∃ Rs : Set (B →₀ ℝ), (C2.IsPiece χ e N₂ Rs ∧ Rs ⊆ Y) ∧ C2.NPlus χ e N₂ Rs ∩ R0.PhiQ cs q = ∅ ∧
        Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) ≤ Submodule.span ℝ (C2.NMinus χ e N₂ Rs ∩ R0.PhiQ cs q) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro R hR hRY hm
    by_cases hne : (C2.NPlus χ e N₂ R ∩ R0.PhiQ cs q).Nonempty
    · have hctx : S1Aux.Ctx χ e q ρ ε N N₂ Y R := ⟨hN, hY, hρ, hε, h2a, h2b, hR, hRY⟩
      obtain ⟨-, -, hc, hd⟩ := S1.unitProof_S1 B W M cs χ e q ρ ε N N₂ Y R hN hY hρ hε h2a h2b hR hRY
      obtain ⟨w, ⟨hwY, hwCl⟩, hw0, γ0, hγ0, hγ0w⟩ := hd hne
      obtain ⟨z, ⟨hzY, hzCl⟩, hzP, hzMn, hzMz⟩ := hc
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hd3, -, -⟩ := C2.unitProof_C2 B W M cs χ e N₂ R hctx.ccN2 hR
      obtain ⟨R', ⟨hR', hR'Y⟩, hspan⟩ := hA w hwY
      have hN0 : C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q ⊆ G5.Ro χ e w ∩ R0.PhiQ cs q := by
        intro β hβ
        exact ⟨hd3 w hwCl β (Or.inr hβ.1) (hw0 β hβ), hβ.2⟩
      have hγ0Ro : γ0 ∈ G5.Ro χ e w ∩ R0.PhiQ cs q :=
        ⟨hd3 w hwCl γ0 (Or.inl hγ0.1) hγ0w, hγ0.2⟩
      have hle : Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) ≤
          Submodule.span ℝ (C2.NMinus χ e N₂ R' ∩ R0.PhiQ cs q) :=
        (Submodule.span_mono hN0).trans ((Submodule.span_le.2 hspan))
      have hγ0not : γ0 ∉ Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) := by
        intro hmem
        have h0 := S1Aux.span_orth M z (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q)
          (fun f hf => hzMz f hf) γ0 hmem
        have h1 := hzP γ0 hγ0.1
        linarith
      have hlt : Submodule.span ℝ (C2.NMinus χ e N₂ R ∩ R0.PhiQ cs q) <
          Submodule.span ℝ (C2.NMinus χ e N₂ R' ∩ R0.PhiQ cs q) := by
        refine lt_of_le_of_ne hle (fun h => hγ0not ?_)
        rw [h]; exact hspan hγ0Ro
      have hdlt : d R < d R' := Submodule.finrank_lt_finrank_of_lt hlt
      have hm' : Fintype.card B - d R' < m := by
        have := hdle R'
        omega
      obtain ⟨Rs, hRs, hRs0, hRsle⟩ := ih _ hm' R' hR' hR'Y rfl
      exact ⟨Rs, hRs, hRs0, hle.trans hRsle⟩
    · exact ⟨R, ⟨hR, hRY⟩, Set.not_nonempty_iff_eq_empty.1 hne, le_rfl⟩
  intro R hR hRY
  exact key _ R hR hRY rfl

end PartB

end S2Aux

theorem S2.unitProof_S2 : S2.UNIT_S2 := by
  intro B W _ M _ _ cs χ e q ρ ε N N₂ Y hN hY hρ hε h2a h2b
  have hA := S2Aux.partA χ e q ρ ε N N₂ Y hN hY hρ hε h2a h2b
  exact ⟨hA, S2Aux.partB χ e q ρ ε N N₂ Y hN hY hρ hε h2a h2b hA⟩
