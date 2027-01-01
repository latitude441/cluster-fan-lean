/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanlinkd
public import Library.Steps.Fanflag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DGHBOTH

open F1 F16 F74

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- The two copies `{1} × F ∪ {2} × F` of a set `F` of vertices of `CPF(W)`. Copy 1 is `half = false`, copy 2 is `half = true`. -/
noncomputable def dbl {B : Type} (F : Finset (CPFVtx B)) : Finset (XiVtx B) := F.image (XiVtx.mk false) ∪ F.image (XiVtx.mk true)

/-- `(v, w)` is linked (`mixedAdj`) if and only if `{(1, v), (2, w)}` is an edge of `D(W) = Xi`. -/
def EDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ v ∈ verts (cpf cs χ), ∀ w ∈ verts (cpf cs χ),
      mixedAdj cs χ ω k v w ↔ {XiVtx.mk false v, XiVtx.mk true w} ∈ Xi cs χ ω k

/-- Two vertices `v`, `w` of `CPF(W)` are linked in both orders if and only if `v = w` or `v` and `w` lie in a common facet of `CPF(W)`. -/
def BOTH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ v ∈ verts (cpf cs χ), ∀ w ∈ verts (cpf cs χ),
      (mixedAdj cs χ ω k v w ∧ mixedAdj cs χ ω k w v) ↔ (v = w ∨ ∃ F ∈ facets (cpf cs χ), v ∈ F ∧ w ∈ F)

/-- The two copies of a face of `CPF(W)` form together a face of `D(W)`. -/
def TWOCOPIES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ F ∈ cpf cs χ, dbl F ∈ Xi cs χ ω k

def UNIT_DGHBOTH : Prop := EDGE ∧ BOTH ∧ TWOCOPIES

end DGHBOTH

namespace DGHBOTH

open F1 F16 F74 F18 FANPLACE FANJOIN FANLINKD

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Irr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "bf" => F16.CoxeterMatrix.geometricForm M

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hM hω in
/-- the smaller level against the larger one: the number `m` is zero -/
theorem mm_low {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hl : HXT41.levIdx χ b ≤ HXT41.levIdx χ a) : mm χ b a = 0 := by
  rw [mm_lev cs χ hM hω hb ha, ite_eq_right (by omega)]

include hM hω in
/-- compatibility by the number `m` -/
theorem compat_mm {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) (hl : HXT41.levIdx χ b ≤ HXT41.levIdx χ a) : Compat χ a b ↔ mm χ a b = 0 := by
  classical
  obtain ⟨st, hst⟩ := ex_st cs
  have hR := roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)
  rw [mm_lev cs χ hM hω ha hb]
  obtain ⟨x, ⟨hx, hx0, hx1⟩, rfl⟩ := hR.1.surjOn ha
  obtain ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩ := hR.1.surjOn hb
  have lx : (HXT41.levIdx χ (bt χ x) : ℤ) = x.1 := (hR.2.1 x hx hx0 hx1).1
  have ly : (HXT41.levIdx χ (bt χ y) : ℤ) = y.1 := (hR.2.1 y hy hy0 hy1).1
  have hne : x ≠ y := fun h => hab (by rw [h])
  have hyx : y.1 ≤ x.1 := by omega
  have hE : 2 * bf (xv χ (bt χ x)) (bt χ y) = ip M (dd χ y) (ll χ ω x) := by
    rw [xv_lam cs χ hM hω hst ha, ← lam_bt cs χ hM hω hx]
    unfold bt
    rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_comm]; rfl
  rw [hR.2.2 x y hx hy hy0 hyx hx1 hne, ← hE]
  split_ifs with hc
  · constructor
    · intro h; linarith
    · intro h; linarith
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [hE]
    rcases (show y.1 = x.1 ∨ x.1 - y.1 = 1 by omega) with h | h
    · rw [n1e cs χ hM hω hy hx h, ite_eq_right (Ne.symm hne)]
    · exact n3 cs χ hM hω hy hx (Or.inl h)

include hM hω in
/-- on a face of the cluster complex all numbers `m` are zero -/
theorem mm_face {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) {a b : B →₀ ℝ} (ha : a ∈ f) (hb : b ∈ f) : mm χ a b = 0 := by
  have h := (F16.CpfApi.mem_gammaC_iff _ _).1 hf
  rcases le_total (HXT41.levIdx χ a) (HXT41.levIdx χ b) with hl | hl
  · exact mm_low cs χ hM hω (h.1 hb) (h.1 ha) hl
  · by_cases hab : a = b
    · subst hab; exact mm_low cs χ hM hω (h.1 ha) (h.1 ha) le_rfl
    · exact (compat_mm cs χ hM hω (h.1 ha) (h.1 hb) hab hl).1 (h.2 a ha b hb hab)

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hω hk in
/-- all pairs of vertices of one facet are linked -/
theorem facet_self {F : Finset (CPFVtx B)} (hF : F ∈ facets (cpf cs χ)) : ∀ v ∈ F, ∀ w ∈ F, mixedAdj cs χ ω k v w := by
  classical
  refine (adj_iff_ok cs χ hM hω hk hF hF).2 ?_
  obtain ⟨C, hC, g, rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ F).1 hF
  intro v hv w hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
  unfold OK
  simp only
  rw [F16.Glue.geometricForm_geometricRepresentation, sub_self, mm_face cs χ hM hω hC.1 ha hb]

include hM hω hk in
/-- the case where the label of `w` has the smaller level -/
theorem both_le {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hl : HXT41.levIdx χ b ≤ HXT41.levIdx χ a) (g g' : W)
    (h1 : mixedAdj cs χ ω k ⟨a, ρ g (xv χ a)⟩ ⟨b, ρ g' (xv χ b)⟩) (h2 : mixedAdj cs χ ω k ⟨b, ρ g' (xv χ b)⟩ ⟨a, ρ g (xv χ a)⟩) :
    (⟨a, ρ g (xv χ a)⟩ : CPFVtx B) = ⟨b, ρ g' (xv χ b)⟩ ∨ {(⟨a, ρ g (xv χ a)⟩ : CPFVtx B), ⟨b, ρ g' (xv χ b)⟩} ∈ cpf cs χ := by
  classical
  have mem : ∀ {c : B →₀ ℝ} (u : W), c ∈ aPos cs → (⟨c, ρ u (xv χ c)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := fun u hc => (F44.Vert.mem_verts_cpf cs χ _).2 ⟨hc, u, rfl⟩
  obtain ⟨u, hu1, hu2⟩ := (F79.Base.mixIff cs hM χ ω hω k hk hb ha g' g).1 h2
  rw [ite_eq_right (by omega), pow_zero, F16.Glue.geometricRepresentation_one_apply] at hu2
  rw [← hu1, ← hu2]
  by_cases hab : a = b
  · subst hab; exact Or.inl rfl
  refine Or.inr ?_
  have o1 := ok_of_adj cs χ hM hω hk (mem g ha) (mem g' hb) h1
  have o2 := ok_of_adj cs χ hM hω hk (mem g' hb) (mem g ha) h2
  unfold OK at o1 o2
  simp only at o1 o2
  rw [mm_low cs χ hM hω ha hb hl, F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm (xv χ b)] at o2
  rw [o2] at o1
  have hc := (compat_mm cs χ hM hω ha hb hab hl).2 o1.symm
  have hc' := ((compat_props cs χ hM).2 a ha b hb).1 hc
  refine (F16.CpfApi.mem_cpf_iff cs χ _).2 ⟨{a, b}, (F16.CpfApi.mem_gammaC_iff _ _).2 ⟨?_, ?_⟩, u, fun v => ?_⟩
  · intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact ha
    · rw [Finset.mem_singleton.1 hc]; exact hb
  · intro c hc d hd hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd rfl hcd
    · assumption
    · assumption
    · exact absurd rfl hcd
  · constructor
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact ⟨a, Finset.mem_insert_self _ _, h.symm⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (Finset.mem_singleton.1 h).symm⟩
    · rintro ⟨c, hc, rfl⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 hc]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

include hM hω hk in
/-- linked in both orders: equal, or a face of `CPF(W)` -/
theorem both_core {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ)) (h1 : mixedAdj cs χ ω k v w) (h2 : mixedAdj cs χ ω k w v) :
    v = w ∨ {v, w} ∈ cpf cs χ := by
  obtain ⟨a, y⟩ := v
  obtain ⟨b, y'⟩ := w
  obtain ⟨ha, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 hv
  obtain ⟨hb, g', hg'⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 hw
  simp only at ha hg hb hg'
  subst hg; subst hg'
  rcases le_total (HXT41.levIdx χ b) (HXT41.levIdx χ a) with hl | hl
  · exact both_le cs χ hM hω hk ha hb hl g g' h1 h2
  · rcases both_le cs χ hM hω hk hb ha hl g' g h2 h1 with h | h
    · exact Or.inl h.symm
    · rw [Finset.pair_comm]; exact Or.inr h

end Irr

theorem edge : EDGE := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω k hk v hv w hw
  constructor
  · intro h
    have h1 := FANFLAG.unitProof_FANFLAG.1 B W M cs hM χ ω hω k hk {v} {w} (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hv)
      (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hw)
      (fun x hx y hy hne => absurd ((Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm) hne)
      (fun x hx y hy hne => absurd ((Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm) hne)
      (fun x hx y hy => by rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]; exact h) 0
    obtain ⟨A, hA, A', hA', h2, h3, h4⟩ := FANFLAG.cone2_facets cs χ hM hω hk h1
    refine (FANFLAG.mem_Xi cs χ ω k _).2 ⟨A, hA, A', hA', h2, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, XiVtx.mk.injEq, true_and, Bool.false_eq_true, false_and, or_false] at hx
      rw [hx]; exact h3 v rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton, XiVtx.mk.injEq, true_and, Bool.true_eq_false, false_and, false_or] at hx
      rw [hx]; exact h4 w rfl
  · intro h
    obtain ⟨A, hA, A', hA', h2, h3, h4⟩ := (FANFLAG.mem_Xi cs χ ω k _).1 h
    exact h2 v (h3 v (by simp)) w (h4 w (by simp))

theorem both : BOTH := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω k hk v hv w hw
  constructor
  · rintro ⟨h1, h2⟩
    refine (both_core cs χ hM hω hk hv hw h1 h2).imp id fun h => ?_
    obtain ⟨F, hF, h3⟩ := F74.Act.exists_facet_cpf cs χ h
    exact ⟨F, hF, h3 (by simp), h3 (by simp)⟩
  · intro h
    obtain ⟨F, hF, h1, h2⟩ : ∃ F ∈ facets (cpf cs χ), v ∈ F ∧ w ∈ F := by
      rcases h with rfl | h
      · obtain ⟨F, hF, h3⟩ := F74.Act.exists_facet_cpf cs χ ((L90SPH.mem_verts_iff _ _).1 hv)
        exact ⟨F, hF, h3 (Finset.mem_singleton_self _), h3 (Finset.mem_singleton_self _)⟩
      · exact h
    exact ⟨facet_self cs χ hM hω hk hF v h1 w h2, facet_self cs χ hM hω hk hF w h2 v h1⟩

theorem twocopies : TWOCOPIES := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω k hk F hF
  obtain ⟨A, hA, h⟩ := F74.Act.exists_facet_cpf cs χ hF
  refine (FANFLAG.mem_Xi cs χ ω k _).2 ⟨A, hA, A, hA, facet_self cs χ hM hω hk hA, fun x hx => h ?_, fun x hx => h ?_⟩
  · unfold dbl at hx
    simpa using hx
  · unfold dbl at hx
    simpa using hx

theorem unitProof_DGHBOTH : UNIT_DGHBOTH := ⟨edge, both, twocopies⟩

end DGHBOTH
