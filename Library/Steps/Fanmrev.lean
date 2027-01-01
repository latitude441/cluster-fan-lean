/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

set_option linter.all false

/-! The reversal lemma for `m`-clusters. -/

namespace FANMREV

open F1 F16 FUSSPL VIII11M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- **The reversal lemma.**

Statement. For a place `x = (t, i)` put `x' = (-t, i)` (`br x`). Let `m ≥ 1`, and let `C`, `D` be two `m`-clusters with condition (1) of Lemma 11.6: `⟨d_a, l_b⟩ = 0` for all lifts `a` of `C` and `b` of `D` with `h + 1 ≤ t_b - t_a ≤ L - 1`.
Then `C'` and `D'` are `m`-clusters, and the pair `(D', C')` has condition (1). If `K` has the coefficients of `d_a = ∑_b K_ba d_b`, then `G'_(b'a') = K_ba` has the coefficients of `d_(a') = ∑_(b') G'_(b'a') d_(b')`, without a sign; in the same way
`K'_(a'b') = G_ab`. For `m ≥ 2` the matrix `K` is the inverse of `G`, that is, `∑_b K_ba b̃ = ã` for `b̃ = ∑_a G_ab ã`.

Hand proof. Let `c_1` be the product of the simple reflections of one colour, with `l_(x') = c_1 l_x`. Then `⟨d_(x'), l_(y')⟩ = ⟨d_y, l_x⟩` for all places `x`, `y`. The map `x ↦ x'` is an involution, and `(sh_m^k x)' = sh_m^(-k) x'`. So it keeps
the compatibility of `m`-labels, and it maps `m`-clusters to `m`-clusters. For `b' ∈ D'` and `a' ∈ C'` we have `t_(a') - t_(b') = t_b - t_a` and `⟨d_(b'), l_(a')⟩ = ⟨d_a, l_b⟩`, which is condition (1) for `(D', C')`. Now let
`d_a = ∑_b K_ba d_b`. As `d_x = (1 - γ) l_x` and `1 - γ` is injective, `l_a = ∑_b K_ba l_b`. We apply `c_1` and then `1 - γ` and get `d_(a') = ∑_b K_ba d_(b')`. The window `t_a ≤ t_b ≤ t_a + L - 1` becomes `t_(a') - L + 1 ≤ t_(b') ≤ t_(a')`, which is
the window in the definition of `G'`. The rule for `K'` has the same proof. The last claim is Lemma 11.7 (3), whose proof uses only condition (1).

Fidelity. Clusters are the sets of all lifts (`IsCl`), `Ml1` is condition (1), `IsG` and `IsK` are the matrices of Lemma 11.7 (1), as in the theorem for `m ≥ 2`; the map `st` is `i ↦ i*`. The pair is not assumed to be a linked pair of facets.
`IsG χ m (D') (C') G'` says that `G'` has the coefficients for the pair `(D', C')`, the first set is the one of the basis. For `m = 1` the lemma says nothing on the inverse. -/
def REV : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (st : B → B),
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ m : ℕ, 1 ≤ m →
      ∀ C D : Set (ℤ × B), IsCl χ st m C → IsCl χ st m D → Ml1 χ m C D →
        (IsCl χ st m (br '' C) ∧ IsCl χ st m (br '' D) ∧ Ml1 χ m (br '' D) (br '' C)) ∧
        (∀ K, IsK χ m C D K → IsG χ m (br '' D) (br '' C) fun b a => K (br b) (br a)) ∧
        (∀ G, IsG χ m C D G → IsK χ m (br '' D) (br '' C) fun a b => G (br a) (br b)) ∧
        (2 ≤ m → ∀ G K, IsG χ m C D G → IsK χ m C D K → ∀ a ∈ C, (Finsupp.single a 1 : ℤ × B →₀ ℝ) = ∑ b ∈ Wn χ m D a.1, K b a • tb χ m C G b)

section Pf
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem br_inj : Function.Injective (br : ℤ × B → ℤ × B) := fun x y h => by rw [← br_br x, h, br_br]

theorem im_im (C : Set (ℤ × B)) : br '' (br '' C) = C := by
  ext x; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [br_br]
  · intro h; exact ⟨br x, ⟨x, h, rfl⟩, br_br x⟩

include hM hst hm in
theorem cl_br {C : Set (ℤ × B)} (hC : IsCl χ st m C) : IsCl χ st m (br '' C) := by
  refine ⟨PC_br hM χ hm hst hC.1, fun E hE hs => ?_⟩
  have h1 : C ≤ br '' E := by have := Set.image_mono (f := br) hs; rwa [im_im] at this
  have h2 := Set.image_mono (f := br) (hC.2 (PC_br hM χ hm hst hE) h1)
  rwa [im_im] at h2

include hM hst hm in
theorem d_br {c : ℤ × B} (hc : IsPl χ c) {S : Finset (ℤ × B)} (hS : ∀ b ∈ S, IsPl χ b) (k : ℤ × B → ℝ) (h : dv χ c = ∑ b ∈ S, k b • dv χ b) :
    dv χ (br c) = ∑ b ∈ S, k b • dv χ (br b) := by
  have h1 := d_to_l hM χ hm hst hc hS k h
  rw [dl hM χ (br_pl χ hc), lv_br hM χ hc, h1, map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b hb => by rw [dl hM χ (br_pl χ (hS b hb)), lv_br hM χ (hS b hb), map_smul, map_smul, smul_sub]

theorem wn_br (C : Set (ℤ × B)) (s : ℤ) : Wn χ m (br '' C) (-s - Lp χ m + 1) = (Wn χ m C s).image br := by
  ext x
  rw [mem_Wn, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩
    unfold br at h1 h2; dsimp only at h1 h2
    exact ⟨y, (mem_Wn χ).2 ⟨hy, by omega, by omega⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h0, h1, h2⟩ := (mem_Wn χ).1 hy
    refine ⟨⟨y, h0, rfl⟩, ?_, ?_⟩ <;> unfold br <;> dsimp only <;> omega

end Pf

theorem unitProof_FANMREV : REV := by
  intro B W _ _ _ _ M cs hM χ st hst m hm C D hC hD h1
  classical
  refine ⟨⟨cl_br hM χ hm hst hC, cl_br hM χ hm hst hD, ?_⟩, fun K hK => ?_, fun G hG => ?_, fun hm2 G K hG hK a ha => K_inv χ hM hm2 hC.1 hD.1 h1 hG hK ha⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩ h2 h3
    rw [bk_br hM χ (hD.1.pl b hb) (hC.1.pl a ha)]
    unfold br at h2 h3; dsimp only at h2 h3
    exact h1 a ha b hb (by omega) (by omega)
  · rintro _ ⟨a, ha, rfl⟩
    rw [d_br hM χ hm hst (hC.1.pl a ha) (fun b hb => hD.1.pl b ((mem_Wn χ).1 hb).1) (fun b => K b a) (hK a ha), show (br a).1 = -a.1 from rfl, wn_br, Finset.sum_image br_inj.injOn]
    exact Finset.sum_congr rfl fun b _ => by show _ = K (br (br b)) (br (br a)) • _; rw [br_br, br_br]
  · rintro _ ⟨b, hb, rfl⟩
    have e : (br b).1 = -(b.1 - Lp χ m + 1) - Lp χ m + 1 := by show -b.1 = _; ring
    rw [d_br hM χ hm hst (hD.1.pl b hb) (fun a ha => hC.1.pl a ((mem_Wn χ).1 ha).1) (fun a => G a b) (hG b hb), e, wn_br, Finset.sum_image br_inj.injOn]
    exact Finset.sum_congr rfl fun a _ => by show _ = G (br (br a)) (br (br b)) • _; rw [br_br, br_br]

end FANMREV
