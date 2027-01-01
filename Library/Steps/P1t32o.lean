/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.O2a
public import Library.Base060.Gamma
public import Library.Steps.P1t23as
public import Library.Steps.P1l34
public import Library.Steps.P1t23c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- those acceptances the copies give way to imports, with the bridge "each copy is definitionally its original".)
namespace P1T3S

open F1 F16 P1OD3

/-- `cone(f)`: -/
def coneF {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {v | ∃ c : (B →₀ ℝ) → ℝ, (∀ a ∈ f, 0 ≤ c a) ∧ v = ∑ a ∈ f, c a • TWU.lamV χ a}

/-- the five clauses together. -/
def F1FAN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
    (∀ f ∈ gammaC χ, ∃ C ∈ gammaC χ, f ⊆ C ∧ ∀ C' ∈ gammaC χ, C ⊆ C' → C' = C) ∧
    (∀ C ∈ gammaC χ, (∀ C' ∈ gammaC χ, C ⊆ C' → C' = C) → C.card = Fintype.card B) ∧
    (∀ f ∈ gammaC χ, LinearIndependent ℝ (fun a : f => TWU.lamV χ (a : B →₀ ℝ))) ∧
    (∀ f ∈ gammaC χ, ∀ g ∈ gammaC χ, coneF χ f ∩ coneF χ g = coneF χ (f ∩ g)) ∧
    (∀ v : B →₀ ℝ, ∃ f ∈ gammaC χ, v ∈ coneF χ f)

def L34 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)), f ∈ gammaC χ → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      (∃! C, (C ∈ gammaC χ ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧
        ∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ) ∧
      ∀ C, (C ∈ gammaC χ ∧ C.card = Fintype.card B) → f ⊆ C →
        (∀ a ∈ C, a ∉ f → wallSign cs (yM χ false) C a = σ) →
          (↑((C \ f).image (wallR cs (yM χ false) C)) : Set (B →₀ ℝ)) = PiY cs (yM χ false) f

/-- A cluster: -/
def IsClu {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ C.card = Fintype.card B

def DB {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : Prop :=
  IsClu χ C ∧ IsClu χ C' ∧ C ≠ C' ∧ ∃ a ∈ C, ∃ a' ∈ C', C.erase a = C'.erase a' ∧
    wallSign cs (yM χ false) C a = 1 ∧ wallSign cs (yM χ false) C' a' = -1

end P1T3S

namespace P1T32O

open F1 F16 P1OD3 P1T3S

attribute [local instance] F16.CPFVtx.linearOrder

open Classical in

def LIST32 {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop) (N : ℕ) (Cs : ℕ → Finset (B →₀ ℝ))
    (ws : ℕ → W) : Prop :=
  (∀ i < N, Cs i ∈ gammaC χ ∧ (∀ a ∈ Cs i, a ∈ positiveRoots cs) ∧ (Cs i).card = Fintype.card B) ∧
  (∀ C ∈ gammaC χ, (∀ a ∈ C, a ∈ positiveRoots cs) → C.card = Fintype.card B → ∀ w, ∃ i < N, Cs i = C ∧ ws i = w) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → ws i = ws j → i = j) ∧
  ∀ i j, i < j → j < N → cs.length (ws i * χ.prod false) ≤ cs.length (ws j * χ.prod false) ∧
    (ws i = ws j → lt ((Cs j).image (F49.tauC χ true)) ((Cs i).image (F49.tauC χ true)))

open Classical in
/-- `t⁺(w, C) = {a ∈ C : e_{τ_b C}(τ_b a) = 1 or w c_w r_{τ_b C}(τ_b a) ∈ -Φ⁺}`. -/
noncomputable def tplus {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (C : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  C.filter fun a => wallSign cs (yM χ false) (C.image (F49.tauC χ true)) (F49.tauC χ true a) = 1 ∨
    IsNegRoot cs (CoxeterSystem.geometricRepresentation cs (w * χ.prod false)
      (wallR cs (yM χ false) (C.image (F49.tauC χ true)) (F49.tauC χ true a)))

open Classical in
/-- **Theorem 3.2 of the earlier paper on shellings, the order part**: for every strict linear order `lt` of the clusters that extends
"directly before", every listing of the facets `(w, C)` of `CPF⁺` in the stated order has the restriction faces
`t⁺(w, C)`: the faces of `(w, C)` in no earlier facet are those whose label set contains `t⁺(w, C)`. -/
def ORD32 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop),
    ((∀ C, ¬ lt C C) ∧ (∀ C₁ C₂ C₃, lt C₁ C₂ → lt C₂ C₃ → lt C₁ C₃) ∧
      (∀ C ∈ gammaC χ, ∀ C' ∈ gammaC χ, C.card = Fintype.card B → C'.card = Fintype.card B → C ≠ C' →
        lt C C' ∨ lt C' C)) →
    (∀ C C', DB cs χ C C' → lt C C') →
    ∀ (N : ℕ) (Cs : ℕ → Finset (B →₀ ℝ)) (ws : ℕ → W), LIST32 cs χ lt N Cs ws →
      ∀ i < N, ∀ f, f ⊆ Cs i →
        ((∀ j < i, ¬ faceX cs (yM χ false) f (ws i) ⊆ faceX cs (yM χ false) (Cs j) (ws j)) ↔
          tplus cs χ (ws i) (Cs i) ⊆ f)

def UNIT_P1T32O : Prop :=
  P1O2A.L35I → P1O2A.L35II → P1O2A.WALLY → P1O2A.POSY → P1O2A.DICH → L34 → F1FAN → ORD32

end P1T32O

namespace HXP1T32OAux

open F1 F16 P1OD3 P1T3S Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "τ" => F49.tauC χ true
local notation "G" => F16.CoxeterMatrix.geometricForm M

/-- Rotation acts bijectively on a face and preserves the face condition. -/
private theorem rotatedFace {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) :
    C.image τ ∈ gammaC χ ∧ (C.image τ).card = C.card ∧ (C.image τ).image τ = C := by
  obtain ⟨hl, hc⟩ := (CpfApi.mem_gammaC_iff χ C).1 hC
  have hinv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 true
  have him := (F49.BaseApi.tau_aPos16 cs χ).1 true
  refine ⟨(CpfApi.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩, Finset.card_image_of_injOn ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact him a (hl ha)
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
    have hd := F49.C1Api.compat_iff_fzDC cs χ χ' rfl
    have h := (hd a (hl ha) b (hl hb)).1 (hc a ha b hb (fun e => hxy (congrArg τ e)))
    exact (hd _ (him a (hl ha)) _ (him b (hl hb))).2
      ⟨((F26.hfz_fzDC cs χ').2.2 true a (hl ha) b (hl hb)).trans h.1, hxy⟩
  · intro a ha b hb e
    exact (hinv a (hl ha)).symm.trans ((congrArg τ e).trans (hinv b (hl hb)))
  · ext a
    constructor
    · intro ha
      obtain ⟨_, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      simpa only [hinv x (hl hx)] using hx
    · intro ha
      exact Finset.mem_image.2 ⟨τ a, Finset.mem_image_of_mem _ ha, hinv a (hl ha)⟩

private theorem rotateMembership {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : τ a ∈ C.image τ ↔ a ∈ C := by
  refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
  have hinv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 true
  have eq := congrArg τ e
  rw [hinv b (F60.Gamma.subset_aPos_of_mem_gammaC hC hb), hinv a ha] at eq
  exact eq ▸ hb

/-- The two epsilon choices have the same defining predicate after relabelling. -/
private theorem rotatedWall {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) {a} (ha : a ∈ C) :
    wallR cs (yM χ true) C a = wallR cs (yM χ false) (C.image τ) (τ a) := by
  have hl := F60.Gamma.subset_aPos_of_mem_gammaC hC
  have hinv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 true
  unfold wallR
  congr 1
  funext r
  apply propext
  apply and_congr_right
  intro _
  constructor
  · intro h x hx hxa
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    have v := h b hb (fun e => hxa (congrArg τ e))
    simpa [yM] using v
  · intro h b hb hba
    have ne : τ b ≠ τ a := by
      intro eq
      exact hba ((hinv b (hl hb)).symm.trans ((congrArg τ eq).trans (hinv a (hl ha))))
    simpa [yM] using h (τ b) (Finset.mem_image_of_mem _ hb) ne

omit [Finite W] in
private theorem rotatedPi (f : Finset (B →₀ ℝ)) :
    PiY cs (yM χ true) f = PiY cs (yM χ false) (f.image τ) := by
  have hp : PhiY cs (yM χ true) f = PhiY cs (yM χ false) (f.image τ) := by
    ext r
    simp [PhiY, yM]
  simp only [PiY, hp]

/-- The wall functional is nonzero on the one cluster vector it does not annihilate. -/
private theorem wallPair_ne (hw : P1O2A.WALLY) (hF : F1FAN)
    {E : Finset (B →₀ ℝ)} (hE : IsClu χ E) {b} (hb : b ∈ E) :
    G (wallR cs (yM χ false) E b) (yM χ false b) ≠ 0 := by
  let r := wallR cs (yM χ false) E b
  obtain ⟨hr, harr⟩ := hw B W M cs χ false E hE.1 hE.2 b hb
  have hi := (hF B W M cs χ).2.2.1 E hE.1
  have htop := hi.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_coe, Module.finrank_finsupp_self, hE.2])
  intro hz
  have hzero : G r = 0 := by
    apply LinearMap.ext_on_range htop
    intro k
    change G r (yM χ false k.val) = 0
    by_cases hk : k.val = b
    · simpa [hk, r] using hz
    · exact harr _ k.property hk
  have hp := F16.Glue.geometricForm_pos cs r (F16.Glue.root_ne_zero cs hr.1)
  exact (ne_of_gt hp) (DFunLike.congr_fun hzero r)

private theorem rotatedSign (hw : P1O2A.WALLY) (hF : F1FAN)
    {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) {a} (ha : a ∈ C) :
    wallSign cs (yM χ true) C a = -wallSign cs (yM χ false) (C.image τ) (τ a) := by
  have hrot := rotatedFace χ hC.1
  have hn := wallPair_ne χ hw hF (E := C.image τ) ⟨hrot.1, hrot.2.1.trans hC.2⟩
    (Finset.mem_image_of_mem _ ha)
  change G _ (TWU.lamV χ (τ a)) ≠ 0 at hn
  rcases lt_or_gt_of_ne hn with h | h <;>
    simp [wallSign, rotatedWall χ hC.1 ha, yM, h, not_lt_of_ge h.le]

/-- Only the positive labels can have negative wall sign after rotating back. -/
private theorem positiveAtMinus (hw : P1O2A.WALLY) (hF : F1FAN)
    {E : Finset (B →₀ ℝ)} (hE : IsClu χ E) {b} (hb : b ∈ E)
    (hs : wallSign cs (yM χ false) E b = -1) : τ b ∈ positiveRoots cs := by
  have hl := F60.Gamma.subset_aPos_of_mem_gammaC hE.1 hb
  rcases (CpfApi.mem_aPos cs _).1 ((F49.BaseApi.tau_aPos16 cs χ).1 true b hl) with hp | ⟨i, hi⟩
  · exact hp
  have hback : b = τ (-simpleRoot i) :=
    ((F49.BaseApi.tau_eq16 cs χ).2.2.2 true b hl).symm.trans (congrArg τ hi)
  have hweight : yM χ false b = TWM.fundW M i := by
    change TWU.lamV χ b = _
    rw [hback]
    cases hc : χ.colour i with
    | false =>
      have hh : τ (-simpleRoot i) = -simpleRoot i :=
        F20.TauApi.TauInt.tauC_neg_simpleRoot_of_ne (F20.Glue.ofF16 χ) (e := true)
          (i := i) (by change χ.colour i ≠ true; simp [hc])
      rw [hh, LD1Aux.lam_neg_simple]
      simp [TWU.epsCol, hc]
    | true =>
      have hh : τ (-simpleRoot i) = simpleRoot i :=
        F20.TauApi.TauInt.tauC_neg_simpleRoot_self (F20.Glue.ofF16 χ) hc
      rw [hh]
      simp [TWU.lamV, F16.simpleRoot, TWU.epsCol, hc]
  let r := wallR cs (yM χ false) E b
  have hr := (hw B W M cs χ false E hE.1 hE.2 b hb).1
  have hω : F20.IsFundamentalWeights M (fun j => (2 : ℝ) • TWM.fundW M j) := by
    intro j k
    change G (simpleRoot k) ((2 : ℝ) • TWM.fundW M j) = _
    by_cases e : k = j <;> simpa [e] using LD1Aux.weight_spec cs j k
  have hv := F20.OptApi.form_omega_apply (M := M) _ hω i r
  change G ((2 : ℝ) • TWM.fundW M i) r = r i at hv
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_comm] at hv
  have hn : G r (yM χ false b) ≠ 0 := wallPair_ne χ hw hF hE hb
  have hp : 0 < G r (yM χ false b) := by
    rw [hweight] at hn ⊢
    exact lt_of_le_of_ne (by linarith [show 0 ≤ r i from hr.2 i]) (Ne.symm hn)
  change (if 0 < G r (yM χ false b) then (1 : ℤ) else -1) = -1 at hs
  norm_num [hp] at hs

omit [DecidableEq B] in
/-- On positive labels the sheet indexed by w is the sheet of the rotated map indexed by w c_w. -/
private theorem positiveSheetFace (w : W) (f : Finset (B →₀ ℝ)) (hf : ∀ a ∈ f, a ∈ positiveRoots cs) :
    faceX cs (yM χ true) f (w * χ.prod false) = faceX cs (yM χ false) f w := by
  unfold faceX
  apply Finset.image_congr
  intro a ha
  have ht : τ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a :=
    F20.TauApi.tauC_of_nonneg cs (F20.Glue.ofF16 χ) true a (hf a ha).2
  have hlabel : yM χ true a = CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ a) := by
    change -TWU.lamV χ (τ a) = _
    rw [ht]
    simpa using congrArg Neg.neg (LD1Aux.lam_colour cs χ false a)
  apply congrArg (fun v => (⟨a, v⟩ : CPFVtx B))
  change CoxeterSystem.geometricRepresentation cs (w * χ.prod false) (yM χ true a) =
    CoxeterSystem.geometricRepresentation cs w (TWU.lamV χ a)
  rw [hlabel, ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, F49.BaseApi.prod_mul_self16,
    mul_one]

private noncomputable abbrev positiveFaces : Finset (Finset (B →₀ ℝ)) :=
  (gammaC χ).filter fun C => ∀ a ∈ C, a ∈ positiveRoots cs

local notation "Γ" => positiveFaces χ

private theorem rotatedCompletionSigns (hw : P1O2A.WALLY) (hF : F1FAN)
    {C f : Finset (B →₀ ℝ)} (hC : IsClu χ C) (hf : f ∈ gammaC χ) :
    (∀ a ∈ C, a ∉ f → wallSign cs (yM χ true) C a = 1) ↔
    (∀ b ∈ C.image τ, b ∉ f.image τ → wallSign cs (yM χ false) (C.image τ) b = -1) := by
  constructor
  · intro hs b hb hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have h := hs a ha (fun h => hn (Finset.mem_image_of_mem _ h))
    rw [rotatedSign χ hw hF hC ha] at h
    omega
  · intro hs a ha hn
    have hna := (rotateMembership χ hf (F60.Gamma.subset_aPos_of_mem_gammaC hC.1 ha)).not.mpr hn
    rw [rotatedSign χ hw hF hC ha, hs _ (Finset.mem_image_of_mem _ ha) hna]
    decide

/-- Lemma 3.4 selects the unique completion, and every added label rotates back to a positive root. -/
private theorem positiveCompletion (hw : P1O2A.WALLY) (h34 : L34) (hF : F1FAN)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ Γ) :
    ∃! C, (C ∈ Γ ∧ C.card = Fintype.card B) ∧ f ⊆ C ∧
      ∀ a ∈ C, a ∉ f → wallSign cs (yM χ true) C a = 1 := by
  obtain ⟨hface, hpos⟩ := Finset.mem_filter.1 hf
  have rf := rotatedFace χ hface
  obtain ⟨E, ⟨hE, hsub, hs⟩, hu⟩ := (h34 B W M cs χ (f.image τ) rf.1 (-1) (Or.inr rfl)).1
  have re := rotatedFace χ hE.1
  have hc : IsClu χ (E.image τ) := ⟨re.1, re.2.1.trans hE.2⟩
  have hfc : f ⊆ E.image τ := rf.2.2 ▸ Finset.image_subset_image (f := τ) hsub
  have cp : ∀ a ∈ E.image τ, a ∈ positiveRoots cs := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    by_cases h : b ∈ f.image τ
    · exact hpos _ (rf.2.2 ▸ Finset.mem_image_of_mem τ h)
    · exact positiveAtMinus χ hw hF hE hb (hs b hb h)
  refine ⟨E.image τ, ⟨⟨Finset.mem_filter.2 ⟨hc.1, cp⟩, hc.2⟩, hfc, ?_⟩, ?_⟩
  · apply (rotatedCompletionSigns χ hw hF hc hface).2
    rwa [re.2.2]
  · rintro D ⟨⟨hd, hcard⟩, hfd, hsign⟩
    have hD : IsClu χ D := ⟨(Finset.mem_filter.1 hd).1, hcard⟩
    have rd := rotatedFace χ hD.1
    have he := hu (D.image τ) ⟨⟨rd.1, rd.2.1.trans hcard⟩, Finset.image_subset_image hfd,
      (rotatedCompletionSigns χ hw hF hD hface).1 hsign⟩
    exact rd.2.2.symm.trans (congrArg (Finset.image τ) he)

private theorem completionWalls (hw : P1O2A.WALLY) (h34 : L34) (hF : F1FAN)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ Γ) (C : Finset (B →₀ ℝ)) (hc : C ∈ Γ)
    (hd : C.card = Fintype.card B) (hsub : f ⊆ C)
    (hs : ∀ a ∈ C, a ∉ f → wallSign cs (yM χ true) C a = 1) :
    (↑((C \ f).image (wallR cs (yM χ true) C)) : Set (B →₀ ℝ)) = PiY cs (yM χ true) f := by
  have hface := (Finset.mem_filter.1 hf).1
  have hC : IsClu χ C := ⟨(Finset.mem_filter.1 hc).1, hd⟩
  have rf := rotatedFace χ hface
  have rc := rotatedFace χ hC.1
  have he := (h34 B W M cs χ (f.image τ) rf.1 (-1) (Or.inr rfl)).2 (C.image τ)
    ⟨rc.1, rc.2.1.trans hd⟩ (Finset.image_subset_image hsub)
    ((rotatedCompletionSigns χ hw hF hC hface).1 hs)
  rw [rotatedPi χ f, ← he]
  ext r
  change r ∈ (C \ f).image _ ↔ r ∈ ((C.image τ) \ (f.image τ)).image _
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
    obtain ⟨haC, haf⟩ := Finset.mem_sdiff.1 ha
    have hn := (rotateMembership χ hface (F60.Gamma.subset_aPos_of_mem_gammaC hC.1 haC)).not.mpr haf
    exact Finset.mem_image.2 ⟨τ a, Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ haC, hn⟩,
      (rotatedWall χ hC.1 haC).symm.trans e⟩
  · intro h
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
    obtain ⟨hbC, hbf⟩ := Finset.mem_sdiff.1 hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hbC
    exact Finset.mem_image.2 ⟨a, Finset.mem_sdiff.2 ⟨ha, fun h => hbf (Finset.mem_image_of_mem _ h)⟩,
      (rotatedWall χ hC.1 ha).trans e⟩

private theorem rotateRidge {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) {a} (ha : a ∈ C) :
    (C.erase a).image τ = (C.image τ).erase (τ a) := by
  have hl := F60.Gamma.subset_aPos_of_mem_gammaC hC
  have hinv := (F49.BaseApi.tau_eq16 cs χ).2.2.2 true
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hne, hbC⟩ := Finset.mem_erase.1 hb
    refine Finset.mem_erase.2 ⟨fun h => hne ?_, Finset.mem_image_of_mem _ hbC⟩
    exact (hinv b (hl hbC)).symm.trans ((congrArg τ h).trans (hinv a (hl ha)))
  · intro hx
    obtain ⟨hne, hxC⟩ := Finset.mem_erase.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hxC
    exact Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨fun h => hne (congrArg τ h), hb⟩, rfl⟩

/-- Complete the ridge with sign +1 for y. Its rotated cluster is directly after the original one. -/
private theorem precedingCluster (hw : P1O2A.WALLY) (h34 : L34) (hF : F1FAN)
    (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop)
    (hdb : ∀ C D, DB cs χ C D → lt C D)
    (C : Finset (B →₀ ℝ)) (hc : C ∈ Γ) (hk : C.card = Fintype.card B) (a) (ha : a ∈ C)
    (hs : wallSign cs (yM χ true) C a = -1) :
    ∃ D ∈ Γ, D.card = Fintype.card B ∧ lt (C.image τ) (D.image τ) ∧ C.erase a ⊂ D := by
  obtain ⟨hcFace, hcPos⟩ := Finset.mem_filter.1 hc
  have hC : IsClu χ C := ⟨hcFace, hk⟩
  let g := C.erase a
  have hgc : g ⊆ C := Finset.erase_subset _ _
  have hg : g ∈ Γ := Finset.mem_filter.2
    ⟨(CpfApi.gammaC_isComplex cs χ).2 _ hcFace _ hgc, fun x hx => hcPos x (hgc hx)⟩
  have hgsize : g.card + 1 = Fintype.card B := (Finset.card_erase_add_one ha).trans hk
  obtain ⟨D, ⟨⟨hd, hdk⟩, hgd, hsign⟩, _⟩ := positiveCompletion χ hw h34 hF g hg
  have hD : IsClu χ D := ⟨(Finset.mem_filter.1 hd).1, hdk⟩
  have hstrict : g ⊂ D := ⟨hgd, fun h => by have := Finset.card_le_card h; omega⟩
  have hCD : C ≠ D := by
    rintro rfl
    have := hsign a ha (Finset.notMem_erase a C)
    omega
  have hdiff : (D \ g).card = 1 := by rw [Finset.card_sdiff_of_subset hgd]; omega
  obtain ⟨d, he⟩ := Finset.card_eq_one.1 hdiff
  have hdm : d ∈ D \ g := he.symm ▸ Finset.mem_singleton_self d
  obtain ⟨hdD, hdg⟩ := Finset.mem_sdiff.1 hdm
  have her : g = D.erase d := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => Finset.mem_erase.2 ⟨fun h => hdg (h ▸ hx), hgd hx⟩
    · have := Finset.card_erase_add_one hdD
      omega
  have rc := rotatedFace χ hC.1
  have rd := rotatedFace χ hD.1
  refine ⟨D, hd, hdk, hdb _ _ ?_, hstrict⟩
  refine ⟨⟨rc.1, rc.2.1.trans hk⟩, ⟨rd.1, rd.2.1.trans hdk⟩,
    fun e => hCD (rc.2.2.symm.trans ((congrArg (Finset.image τ) e).trans rd.2.2)),
    τ a, Finset.mem_image_of_mem _ ha, τ d, Finset.mem_image_of_mem _ hdD, ?_, ?_, ?_⟩
  · exact (rotateRidge χ hC.1 ha).symm.trans ((congrArg (Finset.image τ) her).trans (rotateRidge χ hD.1 hdD))
  · have := rotatedSign χ hw hF hC ha
    omega
  · have := rotatedSign χ hw hF hD hdD
    have := hsign d hdD hdg
    omega

private theorem shiftedListing (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop)
    (N : ℕ) (Cs : ℕ → Finset (B →₀ ℝ)) (ws : ℕ → W) (hL : P1T32O.LIST32 cs χ lt N Cs ws) :
    IsSheetList cs Γ (fun C D => lt (D.image τ) (C.image τ)) N Cs (fun i => ws i * χ.prod false) := by
  obtain ⟨hmem, hevery, honce, hord⟩ := hL
  refine ⟨fun i hi => ⟨Finset.mem_filter.2 ⟨(hmem i hi).1, (hmem i hi).2.1⟩,
    (hmem i hi).2.2⟩, ?_, ?_, ?_⟩
  · intro C hc hk z
    obtain ⟨hg, hp⟩ := Finset.mem_filter.1 hc
    obtain ⟨i, hi, he, hw⟩ := hevery C hg hp hk (z * χ.prod false)
    exact ⟨i, hi, he, by simp only [hw, mul_assoc, F49.BaseApi.prod_mul_self16 cs χ false, mul_one]⟩
  · intro i hi j hj he hz
    exact honce i hi j hj he (mul_right_cancel hz)
  · intro i j hij hj
    exact ⟨(hord i j hij hj).1, fun h => (hord i j hij hj).2 (mul_right_cancel h)⟩

private theorem shiftedRestriction (hw : P1O2A.WALLY) (hF : F1FAN) (w : W)
    {C : Finset (B →₀ ℝ)} (hC : IsClu χ C) :
    tY cs (yM χ true) (w * χ.prod false) C = P1T32O.tplus cs χ w C := by
  ext a
  rw [P1O2A.mem_tY]
  simp only [P1T32O.tplus, Finset.mem_filter]
  apply and_congr_right
  intro ha
  simp [rotatedSign χ hw hF hC ha, rotatedWall χ hC.1 ha]

private theorem restrictionAt (hI : P1O2A.L35I) (hII : P1O2A.L35II) (hw : P1O2A.WALLY)
    (hp : P1O2A.POSY) (hd : P1O2A.DICH) (h34 : L34) (hF : F1FAN)
    (lt : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop)
    (ho : (∀ C, ¬ lt C C) ∧ (∀ A B C, lt A B → lt B C → lt A C) ∧
      (∀ C ∈ gammaC χ, ∀ D ∈ gammaC χ, C.card = Fintype.card B → D.card = Fintype.card B →
        C ≠ D → lt C D ∨ lt D C))
    (hdb : ∀ C D, DB cs χ C D → lt C D)
    (N : ℕ) (Cs : ℕ → Finset (B →₀ ℝ)) (ws : ℕ → W) (hL : P1T32O.LIST32 cs χ lt N Cs ws)
    (i : ℕ) (hi : i < N) (f : Finset (B →₀ ℝ)) (hf : f ⊆ Cs i) :
    (∀ j < i, ¬ faceX cs (yM χ false) f (ws i) ⊆ faceX cs (yM χ false) (Cs j) (ws j)) ↔
      P1T32O.tplus cs χ (ws i) (Cs i) ⊆ f := by
  have hdown : ∀ f ∈ Γ, ∀ g, g ⊆ f → g ∈ Γ := by
    intro s hs g hgs
    obtain ⟨hγ, hpos⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨(CpfApi.gammaC_isComplex cs χ).2 _ hγ _ hgs,
      fun a ha => hpos a (hgs ha)⟩
  have hne : Finset.Nonempty Γ := ⟨∅, Finset.mem_filter.2 ⟨(CpfApi.gammaC_isComplex cs χ).1, by simp⟩⟩
  have htotal : ∀ C ∈ Γ, ∀ D ∈ Γ, C.card = Fintype.card B → D.card = Fintype.card B → C ≠ D →
      lt (D.image τ) (C.image τ) ∨ lt (C.image τ) (D.image τ) := by
    intro C hc D he hnc hnd hne'
    have rc := rotatedFace χ (Finset.mem_filter.1 hc).1
    have rd := rotatedFace χ (Finset.mem_filter.1 he).1
    apply ho.2.2 _ rd.1 _ rc.1 (rd.2.1.trans hnd) (rc.2.1.trans hnc)
    intro eq
    exact hne' (rc.2.2.symm.trans ((congrArg (Finset.image τ) eq.symm).trans rd.2.2))
  have h := P1O2A.unitProof_PROP36A hI hII hw hp hd B W M cs χ true Γ
    (fun C D => lt (D.image τ) (C.image τ)) (fun _ h => (Finset.mem_filter.1 h).1)
    hne hdown ⟨fun C => ho.1 _, fun _ _ _ h₁ h₂ => ho.2.1 _ _ _ h₂ h₁, htotal⟩
    (positiveCompletion χ hw h34 hF) (completionWalls χ hw h34 hF)
    (precedingCluster χ hw h34 hF lt hdb) N Cs (fun j => ws j * χ.prod false)
    (shiftedListing χ lt N Cs ws hL) i hi f hf
  have hc := hL.1 i hi
  change (∀ j < i, ¬ faceX cs (yM χ true) f (ws i * χ.prod false) ⊆
      faceX cs (yM χ true) (Cs j) (ws j * χ.prod false)) ↔
      tY cs (yM χ true) (ws i * χ.prod false) (Cs i) ⊆ f at h
  rw [shiftedRestriction χ hw hF _ ⟨hc.1, hc.2.2⟩] at h
  refine Iff.trans ?_ h
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [positiveSheetFace χ _ f (fun a ha => hc.2.1 a (hf ha)),
    positiveSheetFace χ _ (Cs j) (hL.1 j (hj.trans hi)).2.1]

end HXP1T32OAux

theorem P1T32O.unitProof_P1T32O : P1T32O.UNIT_P1T32O := by
  intro hI hII hw hp hd h34 hF B W _ _ M _ _ cs χ
  exact HXP1T32OAux.restrictionAt χ hI hII hw hp hd h34 hF

theorem P1T3S.coneF_bridge : @P1T3S.coneF = @P1T23S.coneF := rfl
theorem P1T3S.F1FAN_bridge : @P1T3S.F1FAN = @P1T23S.F1FAN := rfl

theorem P1T3S.L34_bridge : @P1T3S.L34 = @P1L34.L34 := rfl
theorem P1T3S.IsClu_bridge : @P1T3S.IsClu = @P1T23C.IsClu := rfl
theorem P1T3S.DB_bridge : @P1T3S.DB = @P1T23C.DB := rfl
