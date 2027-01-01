/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G4
public import Library.Steps.R0
public import Library.Steps.F2a
public import Library.Steps.V3
public import Library.Steps.W3
public import Library.Steps.E3a
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R3

open F26

open Classical in
/-- the atoms of a face `S`: -/
noncomputable def atoms {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Finset (Finset (B →₀ ℝ)) :=
  S.image (fun b => ({b, E3A.Flab (Glue.toF16 χ) e b} : Finset (B →₀ ℝ)))

/-- `M_o = 1/2 (λ_b + λ_{F b})` for the atom `o = {b, F b}`, written as the mean `(1/|o|) Σ_{b ∈ o} λ_b` (the same
vector: for `F b ≠ b` the two are equal by definition, for `F b = b` both are `λ_b`); -/
noncomputable def MoOf {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (o : Finset (B →₀ ℝ)) : B →₀ ℝ :=
  (1 / (o.card : ℝ)) • ∑ b ∈ o, E1.lamP (Glue.toF16 χ) e b

/--
(2) If `S` is a free face and `v = Σ_o k_o M_o` over its atoms with all `k_o > 0`, then `S = S(v)`. -/
def UNIT_R3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card B → ∀ (χ : Bicolouring cs) (e : Bool),
      (∀ v ∈ R0.C0 χ e, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S →
        R0.IsFree χ e S ∧
        ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ atoms χ e S, 0 < k o) ∧ v = (∑ o ∈ atoms χ e S, k o • MoOf χ e o) ∧
          ∀ k' : Finset (B →₀ ℝ) → ℝ, v = (∑ o ∈ atoms χ e S, k' o • MoOf χ e o) → ∀ o ∈ atoms χ e S, k' o = k o) ∧
      (∀ (S : Finset (B →₀ ℝ)) (k : Finset (B →₀ ℝ) → ℝ), R0.IsFree χ e S → (∀ o ∈ atoms χ e S, 0 < k o) →
        G4.IsCarrier χ e (∑ o ∈ atoms χ e S, k o • MoOf χ e o) S)

end R3

namespace HXR3Aux

open F26
open Classical

section Gen

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem F_mem_inv (χ : Bicolouring cs) (e : Bool) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) :
    (E3A.Flab (Glue.toF16 χ) e) b ∈ F16.aPos cs ∧ (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) = b := by
  have h1 := (F49.BaseApi.tau_aPos16 cs (Glue.toF16 χ)).1 (!e) b hb
  have h2 := (F49.BaseApi.tau_eq16 cs (Glue.toF16 χ)).2.2.2 (!e) b hb
  rw [HXE3AAux.flab_eq (Glue.toF16 χ) e b]
  refine ⟨h1, ?_⟩
  rw [HXE3AAux.flab_eq (Glue.toF16 χ) e (F49.tauC (Glue.toF16 χ) (!e) b)]
  exact h2

theorem gamma_sub (χ' : F16.Bicolouring cs) {S : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ') :
    S ⊆ F16.aPos cs ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat χ' a b := by
  unfold F16.gammaC at hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact hS

theorem gamma_mk (χ' : F16.Bicolouring cs) {S : Finset (B →₀ ℝ)} (h1 : S ⊆ F16.aPos cs)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat χ' a b) : S ∈ F16.gammaC χ' := by
  unfold F16.gammaC
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨h1, h2⟩

theorem gamma_image_F (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)}
    (hS : S ∈ F16.gammaC (Glue.toF16 χ)) : S.image (E3A.Flab (Glue.toF16 χ) e) ∈ F16.gammaC (Glue.toF16 χ) := by
  obtain ⟨h1, h2⟩ := gamma_sub _ hS
  apply gamma_mk
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    exact (F_mem_inv χ e (h1 hb)).1
  · intro c hc d hd hcd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
    have hab : a ≠ b := fun h => hcd (by rw [h])
    have hr := (E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).1
    exact (hr.2.1 a (h1 ha) b (h1 hb) hab).2 (h2 a ha b hb hab)

theorem formP_sum (u : B →₀ ℝ) (T : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ) (x : (B →₀ ℝ) → (B →₀ ℝ)) :
    E1.formP M u (∑ b ∈ T, c b • x b) = ∑ b ∈ T, c b * E1.formP M u (x b) := by
  unfold E1.formP
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem c0_coord (χ : Bicolouring cs) (e : Bool) {v : B →₀ ℝ} (hv : v ∈ R0.C0 χ e) :
    ∃ s : B → ℝ, (∀ j, 0 ≤ s j) ∧ (∀ l, v l = if χ.colour l = e then s l else 0) := by
  obtain ⟨s, hs, hveq⟩ := hv
  refine ⟨s, hs, fun l => ?_⟩
  rw [hveq]
  first
    | (simp [Finsupp.coe_finsetSum, Finset.sum_apply, F26.simpleRoot, F16.simpleRoot, Finsupp.single_apply]; done)
    | (simp [Finsupp.coe_finsetSum, Finset.sum_apply, F26.simpleRoot, Finsupp.single_apply]; done)
    | (simp [Finsupp.coe_finsetSum, Finset.sum_apply, F26.simpleRoot, F16.simpleRoot, Finsupp.single_apply]; split_ifs <;> simp_all)

/-- the atoms: closure and fibre sum -/
theorem atom_mem (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hclo : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) b ∈ S)
    (hinv : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) = b) {o : Finset (B →₀ ℝ)} (ho : o ∈ R3.atoms χ e S) {b : B →₀ ℝ}
    (hb : b ∈ o) : b ∈ S ∧ o = ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) := by
  have ho' : o ∈ S.image (fun b => ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ))) := ho
  obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 ho'
  rcases Finset.mem_insert.1 hb with h | hb'
  · subst h
    exact ⟨hb0, rfl⟩
  · have h := Finset.mem_singleton.1 hb'
    subst h
    refine ⟨hclo b0 hb0, ?_⟩
    show ({b0, (E3A.Flab (Glue.toF16 χ) e) b0} : Finset (B →₀ ℝ)) = {(E3A.Flab (Glue.toF16 χ) e) b0, (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b0)}
    rw [hinv b0 hb0]
    exact Finset.pair_comm _ _

theorem atom_rep (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} {o : Finset (B →₀ ℝ)}
    (ho : o ∈ R3.atoms χ e S) : ∃ b ∈ S, b ∈ o ∧ o = ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) := by
  have ho' : o ∈ S.image (fun b => ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ))) := ho
  obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 ho'
  exact ⟨b0, hb0, Finset.mem_insert_self _ _, rfl⟩

theorem mem_atoms (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} {b : B →₀ ℝ} (hb : b ∈ S) :
    ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) ∈ R3.atoms χ e S := by
  have : ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) ∈ S.image (fun b => ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ))) :=
    Finset.mem_image_of_mem _ hb
  exact this

theorem sum_atoms (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hclo : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) b ∈ S)
    (hinv : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) = b) {X : Type} [AddCommMonoid X] (f : (B →₀ ℝ) → X) :
    ∑ o ∈ R3.atoms χ e S, ∑ b ∈ o, f b = ∑ b ∈ S, f b := by
  have h := Finset.sum_fiberwise_of_maps_to (s := S)
    (t := S.image (fun b => ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ))))
    (g := fun b => ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)))
    (fun b hb => Finset.mem_image_of_mem _ hb) f
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro o ho
  have ho' : o ∈ S.image (fun b => ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ))) := ho
  obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 ho'
  have hset : (({b0, (E3A.Flab (Glue.toF16 χ) e) b0} : Finset (B →₀ ℝ))) =
      S.filter (fun b => ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) = {b0, (E3A.Flab (Glue.toF16 χ) e) b0}) := by
    ext b
    rw [Finset.mem_filter]
    constructor
    · intro hb
      rcases Finset.mem_insert.1 hb with h1 | h1
      · subst h1
        exact ⟨hb0, rfl⟩
      · have h2 := Finset.mem_singleton.1 h1
        subst h2
        refine ⟨hclo b0 hb0, ?_⟩
        show ({(E3A.Flab (Glue.toF16 χ) e) b0, (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b0)} : Finset (B →₀ ℝ)) = {b0, (E3A.Flab (Glue.toF16 χ) e) b0}
        rw [hinv b0 hb0]
        exact Finset.pair_comm _ _
    · rintro ⟨hbS, hg⟩
      have : b ∈ ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) := Finset.mem_insert_self _ _
      rw [hg] at this
      exact this
  exact Finset.sum_congr hset (fun _ _ => rfl)

theorem sum_Mo (χ : Bicolouring cs) (e : Bool) {S : Finset (B →₀ ℝ)} (hclo : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) b ∈ S)
    (hinv : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) = b) (k : Finset (B →₀ ℝ) → ℝ) :
    ∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o =
      ∑ b ∈ S, (k ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) / (({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)).card : ℝ)) • (E1.lamP (Glue.toF16 χ) e) b := by
  refine Eq.trans ?_ (sum_atoms χ e hclo hinv
    (fun b => (k ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) / (({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)).card : ℝ)) • (E1.lamP (Glue.toF16 χ) e) b))
  apply Finset.sum_congr rfl
  intro o ho
  unfold R3.MoOf
  rw [smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨_, hob⟩ := atom_mem χ e hclo hinv ho hb
  rw [← hob, mul_one_div]

theorem part2 (χ : Bicolouring cs) (e : Bool) :
    ∀ (S : Finset (B →₀ ℝ)) (k : Finset (B →₀ ℝ) → ℝ), R0.IsFree χ e S →
      (∀ o ∈ R3.atoms χ e S, 0 < k o) →
        G4.IsCarrier χ e (∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o) S := by
  intro S k hfree hk
  obtain ⟨hSg, hFS, _⟩ := hfree
  obtain ⟨hsub, _⟩ := gamma_sub _ hSg
  have hclo : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) b ∈ S := by
    intro b hb
    have : (E3A.Flab (Glue.toF16 χ) e) b ∈ (E3A.Flab (Glue.toF16 χ) e) '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
    rw [hFS] at this
    exact this
  have hinv : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) = b := fun b hb => (F_mem_inv χ e (hsub hb)).2
  unfold G4.IsCarrier
  refine ⟨hSg, fun b => k ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) / (({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)).card : ℝ), ?_, ?_⟩
  · intro b hb
    have hm := mem_atoms χ e hb
    have hc : 0 < (({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨b, Finset.mem_insert_self _ _⟩)
    exact div_pos (hk _ hm) hc
  · exact sum_Mo χ e hclo hinv k

theorem part1 (χ : Bicolouring cs) (e : Bool) :
    ∀ v ∈ R0.C0 χ e, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e v S →
      R0.IsFree χ e S ∧
      ∃ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, 0 < k o) ∧
        v = (∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o) ∧
        ∀ k' : Finset (B →₀ ℝ) → ℝ, v = (∑ o ∈ R3.atoms χ e S, k' o • R3.MoOf χ e o) →
          ∀ o ∈ R3.atoms χ e S, k' o = k o := by
  intro v hv0 S hC
  obtain ⟨s, hs0, hvl⟩ := c0_coord χ e hv0
  unfold G4.IsCarrier at hC
  obtain ⟨hSg, t, ht, hv⟩ := hC
  obtain ⟨hsub, hpair⟩ := gamma_sub _ hSg
  have hr := (E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).1
  obtain ⟨_, _, _, _, _, hlamF0, _, hpairJ, _⟩ := W3.unitProof_W3 B W M cs (Glue.toF16 χ) e
  have hV3 := V3.unitProof_V3 B W M cs (Glue.toF16 χ)
  obtain ⟨hex, huniq⟩ := F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e
  -- (alpha_j, v) = 2 s_j
  have hform : ∀ j, χ.colour j = e → E1.formP M (F16.simpleRoot j) v = 2 * s j := by
    intro j hj
    rw [HXE1Aux.expandR]
    rw [Finset.sum_eq_single j]
    · rw [hvl j, if_pos hj, HXE1Aux.G_self]
      ring
    · intro l _ hlj
      by_cases hl : χ.colour l = e
      · have h0 := HXE1Aux.G_same (Glue.toF16 χ) (Ne.symm hlj) (hj.trans hl.symm)
        rw [h0]
        ring
      · rw [hvl l, if_neg hl]
        ring
    · intro h
      exact absurd (Finset.mem_univ j) h
  -- c_J v = -v
  have hcJ : F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) v = -v := by
    ext l
    simp only [Finsupp.coe_neg, Pi.neg_apply]
    by_cases hl : χ.colour l = e
    · rw [HXE1Aux.cJ_coord_same (Glue.toF16 χ) e v l hl, hform l hl, hvl l, if_pos hl]
      ring
    · have hl' : χ.colour l = !e := by
        cases e <;> cases h : χ.colour l <;> simp_all
      rw [HXE1Aux.cJ_coord_other (Glue.toF16 χ) e v l hl', hvl l, if_neg hl]
      simp
  -- no -alpha_j in S
  have hnoneg : ∀ j, χ.colour j = e → -F16.simpleRoot j ∉ S := by
    intro j hj hmem
    have hsum : E1.formP M (F16.simpleRoot j) v = ∑ b ∈ S, t b * b j := by
      rw [hv, formP_sum]
      apply Finset.sum_congr rfl
      intro b _
      have h8 : E1.formP M (F16.simpleRoot j) ((E1.lamP (Glue.toF16 χ) e) b) = b j := hpairJ b j hj
      rw [h8]
    have h2 : E1.formP M (F16.simpleRoot j) v = - t (-F16.simpleRoot j) := by
      rw [hsum, Finset.sum_eq_single (-F16.simpleRoot j)]
      · simp [F16.simpleRoot]
      · intro b hb hne
        have hbj : b j = 0 :=
          (hr.2.2.2 j b (hsub hb) hne).1 (hpair _ hmem b hb (Ne.symm hne))
        rw [hbj]
        ring
      · intro h
        exact absurd hmem h
    have h3 := hform j hj
    have h4 := hs0 j
    have h5 := ht _ hmem
    linarith
  -- lam (F b) = - c_J lam b on S
  have hlamF : ∀ b ∈ S, (E1.lamP (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) =
      -(F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e)) ((E1.lamP (Glue.toF16 χ) e) b) := by
    intro b hb
    have := hlamF0 b (hsub hb) (by
      rintro ⟨j, hj, hbj⟩
      exact hnoneg j hj (hbj ▸ hb))
    exact this
  have hveq : v = ∑ b ∈ S, t b • (E1.lamP (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) := by
    calc v = -(F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e) v) := by
          rw [hcJ, neg_neg]
      _ = -(F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod e)
            (∑ b ∈ S, t b • (E1.lamP (Glue.toF16 χ) e) b)) := by rw [← hv]
      _ = ∑ b ∈ S, t b • (E1.lamP (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) := by
          rw [map_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro b hb
          rw [map_smul, hlamF b hb, smul_neg]
  -- F S = S by uniqueness
  have hS'g := gamma_image_F χ e hSg
  have hS'pos : ∀ c ∈ S.image (E3A.Flab (Glue.toF16 χ) e), 0 < t ((E3A.Flab (Glue.toF16 χ) e) c) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    rw [(F_mem_inv χ e (hsub hb)).2]
    exact ht b hb
  have hsum' : ∑ b ∈ S, t b • (E1.lamP (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) = ∑ c ∈ S.image (E3A.Flab (Glue.toF16 χ) e), t ((E3A.Flab (Glue.toF16 χ) e) c) • (E1.lamP (Glue.toF16 χ) e) c := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [(F_mem_inv χ e (hsub hb)).2]
    · intro a ha b hb hab
      rw [← (F_mem_inv χ e (hsub ha)).2, hab, (F_mem_inv χ e (hsub hb)).2]
  have heq : ∑ b ∈ S, t b • (E1.lamP (Glue.toF16 χ) e) b = ∑ c ∈ S.image (E3A.Flab (Glue.toF16 χ) e), t ((E3A.Flab (Glue.toF16 χ) e) c) • (E1.lamP (Glue.toF16 χ) e) c := by
    rw [← hv, hveq, hsum']
  obtain ⟨hSS, htt⟩ := huniq S hSg (S.image (E3A.Flab (Glue.toF16 χ) e)) hS'g t (fun c => t ((E3A.Flab (Glue.toF16 χ) e) c)) ht hS'pos heq
  have hFS : (E3A.Flab (Glue.toF16 χ) e) '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) := by
    rw [← Finset.coe_image, ← hSS]
  have hclo : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) b ∈ S := by
    intro b hb
    have : (E3A.Flab (Glue.toF16 χ) e) b ∈ (E3A.Flab (Glue.toF16 χ) e) '' (S : Set (B →₀ ℝ)) := ⟨b, hb, rfl⟩
    rw [hFS] at this
    exact this
  have hinv : ∀ b ∈ S, (E3A.Flab (Glue.toF16 χ) e) ((E3A.Flab (Glue.toF16 χ) e) b) = b := fun b hb => (F_mem_inv χ e (hsub hb)).2
  refine ⟨?_, ?_⟩
  · unfold R0.IsFree
    exact ⟨hSg, hFS, hnoneg⟩
  · -- t is constant on atoms
    have hconst : ∀ o ∈ R3.atoms χ e S, ∀ b ∈ o, ∀ b' ∈ o, t b' = t b := by
      intro o ho b hb b' hb'
      obtain ⟨hbS, hob⟩ := atom_mem χ e hclo hinv ho hb
      rw [hob] at hb'
      rcases Finset.mem_insert.1 hb' with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h]
        exact (htt b hbS).symm
    have hkval : ∀ o ∈ R3.atoms χ e S, ∀ b ∈ o, (∑ b' ∈ o, t b') = (o.card : ℝ) * t b := by
      intro o ho b hb
      rw [Finset.sum_congr rfl (fun b' hb' => hconst o ho b hb b' hb'), Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ o ∈ R3.atoms χ e S, ∀ b ∈ o, 0 < (o.card : ℝ) :=
      fun o _ b hb => Nat.cast_pos.2 (Finset.card_pos.2 ⟨b, hb⟩)
    -- the sum in terms of t
    have hMo : ∀ k : Finset (B →₀ ℝ) → ℝ, (∀ o ∈ R3.atoms χ e S, k o = ∑ b' ∈ o, t b') →
        ∑ o ∈ R3.atoms χ e S, k o • R3.MoOf χ e o = v := by
      intro k hk
      rw [sum_Mo χ e hclo hinv k, hv]
      apply Finset.sum_congr rfl
      intro b hb
      have hm := mem_atoms χ e hb
      have hbm : b ∈ ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) := Finset.mem_insert_self _ _
      rw [hk _ hm, hkval _ hm b hbm]
      have := (hcard _ hm b hbm).ne'
      field_simp
    refine ⟨fun o => ∑ b' ∈ o, t b', ?_, (hMo _ (fun o _ => rfl)).symm, ?_⟩
    · intro o ho
      obtain ⟨b, hbS, hbo, _⟩ := atom_rep χ e ho
      show 0 < ∑ b' ∈ o, t b'
      rw [hkval o ho b hbo]
      exact mul_pos (hcard o ho b hbo) (ht b hbS)
    · intro k' hk'
      rw [sum_Mo χ e hclo hinv k', hv] at hk'
      have hli := (hV3 S hSg).2.2 e
      have hz : ∑ i : S, (fun b => k' ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) /
          (({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)).card : ℝ) - t b) (i : B →₀ ℝ) • (E1.lamP (Glue.toF16 χ) e) (i : B →₀ ℝ) = 0 := by
        rw [Finset.sum_coe_sort S (fun b => (k' ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) /
          (({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)).card : ℝ) - t b) • (E1.lamP (Glue.toF16 χ) e) b)]
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← hk', sub_self]
      have hco := Fintype.linearIndependent_iff.1 hli _ hz
      intro o ho
      obtain ⟨b, hbS, hbo, hob⟩ := atom_rep χ e ho
      have h1 : k' ({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)) / (({b, (E3A.Flab (Glue.toF16 χ) e) b} : Finset (B →₀ ℝ)).card : ℝ) - t b = 0 :=
        hco ⟨b, hbS⟩
      have h2 : k' o / (o.card : ℝ) = t b := by
        rw [hob]
        exact sub_eq_zero.1 h1
      have hc := (hcard o ho b hbo).ne'
      show k' o = ∑ b' ∈ o, t b'
      rw [hkval o ho b hbo]
      field_simp at h2
      linarith

end Gen

end HXR3Aux

theorem R3.unitProof_R3 : R3.UNIT_R3 := by
  intro B W _ M _ _ cs _hirr _hcard χ e
  exact ⟨HXR3Aux.part1 χ e, HXR3Aux.part2 χ e⟩
