/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotcm
public import Library.Steps.Mslift

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SIGNCUT

open F1 F16 F74 ROTCM

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the fan of a set `H` of rows `(j, w)`: the orbit complex of the doubled cluster fan under the maps `R^j ∘ w`, on both copies -/
noncomputable def rowFan (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : Set (ℕ × W)) :
    Finset (Finset (AtomOf (XiVtx B))) := orbitS (Xi cs χ ω k) (liftXi '' (rowT χ '' H))

/-- all vertices of `G` lie in the copy `b` (`false` = red, `true` = blue) -/
def Mono (b : Bool) (G : Finset (AtomOf (XiVtx B))) : Prop := ∀ A ∈ G, ∀ v ∈ A.val, v.half = b

/-- a facet of the colour `b`: a face of the colour `b` that no other face of this colour contains -/
def ColourFacet (Ψ : Finset (Finset (AtomOf (XiVtx B)))) (b : Bool) (G : Finset (AtomOf (XiVtx B))) : Prop :=
  G ∈ Ψ ∧ Mono b G ∧ ∀ G' ∈ Ψ, Mono b G' → G ⊆ G' → G = G'

/-- `g` is a lift of `G`: the vertices over `G` lie in the facet `(C, g)` of `CPF(W)` for a cluster `C` -/
def IsLift {cs : CoxeterSystem M W} (χ : Bicolouring cs) (G : Finset (AtomOf (XiVtx B))) (g : W) : Prop :=
  ∃ C, IsCluster χ C ∧ ∀ A ∈ G, ∀ v ∈ A.val, v.vtx.root ∈ C ∧ v.vtx.pt = F16.CoxeterSystem.geometricRepresentation cs g (xv χ v.vtx.root)

/-- the points of `V` over `G` -/
def ptsOver (G : Finset (AtomOf (XiVtx B))) : Set (B →₀ ℝ) := {y | ∃ A ∈ G, ∃ v ∈ A.val, v.vtx.pt = y}

end Defs

section Park

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `R_v(G) ⊆ G'`: there is a cone `c ⊇ G` of the fan `Ψ` in which no coordinate of `v` off `G` is positive, and each atom of `c` with a positive coordinate lies in `G'` -/
def Park {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (Ψ : Finset (Finset (AtomOf (XiVtx B))))
    (v : (B →₀ ℝ) × (B →₀ ℝ)) (G G' : Finset (AtomOf (XiVtx B))) : Prop :=
  ∃ c ∈ Ψ, G ⊆ c ∧ ∃ l : AtomOf (XiVtx B) → ℝ, v = ∑ A ∈ c, l A • orbitSum (xiRay χ k) A ∧ (∀ A ∈ c, A ∉ G → l A ≤ 0) ∧ ∀ A ∈ c, 0 < l A → A ∈ G'

end Park

/-- **The sign cut, the expansion, the common span and Theorem 3 for the fan of a set of rows**: see the hand statement. -/
def UNIT_SIGNCUT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), IsIrreducible M →
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)), IsDecoration cs χ k →
    (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (g : W), ∀ β ∈ positiveRoots cs, ∃ r < χ.order + 2,
      (∀ a ∈ C, (HXT41.levIdx χ a ≤ r → 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (g * χ.prod false) β) (F16.CoxeterSystem.geometricRepresentation cs g (xv χ a))) ∧
        (r < HXT41.levIdx χ a → F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (g * χ.prod false) β) (F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)) ≤ 0)) ∧
      ∀ v ∈ verts (cpf cs χ), (∀ a ∈ C, mixedAdj cs χ ω k ⟨a, F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ v) →
        (HXT41.levIdx χ v.root + 1 ≤ r → 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (g * χ.prod false) β) v.pt) ∧
          (r < HXT41.levIdx χ v.root + 1 → F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (g * χ.prod false) β) v.pt ≤ 0)) ∧
    (∀ (H : Set (ℕ × W)), ∀ G ∈ rowFan cs χ ω k H, ∀ v ∈ rowFix χ H,
      (∃ c ∈ rowFan cs χ ω k H, G ⊆ c ∧ ∃ l : AtomOf (XiVtx B) → ℝ, v = ∑ A ∈ c, l A • orbitSum (xiRay χ k) A ∧ ∀ A ∈ c, A ∉ G → l A ≤ 0) ∧
      (∀ c ∈ rowFan cs χ ω k H, ∀ c' ∈ rowFan cs χ ω k H, G ⊆ c → G ⊆ c' → ∀ l l' : AtomOf (XiVtx B) → ℝ,
        v = ∑ A ∈ c, l A • orbitSum (xiRay χ k) A → v = ∑ A ∈ c', l' A • orbitSum (xiRay χ k) A → (∀ A ∈ c, A ∉ G → l A ≤ 0) → (∀ A ∈ c', A ∉ G → l' A ≤ 0) →
          ∀ A ∈ c, 0 < l A → A ∈ c' ∧ 0 < l' A) ∧
      ((∀ c ∈ rowFan cs χ ω k H, c ∉ facets (rowFan cs χ ω k H) → v ∉ Submodule.span ℝ (orbitSum (xiRay χ k) '' (c : Set (AtomOf (XiVtx B))))) →
        ∃! c, c ∈ facets (rowFan cs χ ω k H) ∧ G ⊆ c ∧ ∃ l : AtomOf (XiVtx B) → ℝ, v = ∑ A ∈ c, l A • orbitSum (xiRay χ k) A ∧ (∀ A ∈ c, l A ≠ 0) ∧ ∀ A ∈ c, A ∉ G → l A < 0)) ∧
    (∀ (H : Set (ℕ × W)) (L : Submodule ℝ (B →₀ ℝ)), rowFix χ H = L.prod L →
      (∀ (b : Bool) (G : Finset (AtomOf (XiVtx B))), ColourFacet (rowFan cs χ ω k H) b G →
        G.card = Module.finrank ℝ L ∧ (∃ g : W, IsLift χ G g) ∧
        (∀ z, z ∈ Submodule.span ℝ (ptsOver G) ↔ ∀ β ∈ roots cs, (∀ y ∈ L, F16.CoxeterMatrix.geometricForm M β y = 0) → F16.CoxeterMatrix.geometricForm M β z = 0) ∧
        ∀ g : W, IsLift χ G g → ∀ g' : W, IsLift χ G g' ↔ ∀ z ∈ L, F16.CoxeterSystem.geometricRepresentation cs (g' * g⁻¹) z = z) ∧
      (∃ x ∈ L, ∀ β ∈ roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 → ∀ y ∈ L, F16.CoxeterMatrix.geometricForm M β y = 0) ∧
      ∀ x ∈ L, (∀ β ∈ roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 → ∀ y ∈ L, F16.CoxeterMatrix.geometricForm M β y = 0) →
        ∀ v ∈ L.prod L, (∀ β ∈ roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
            F16.CoxeterMatrix.geometricForm M β (v.1 + x) ^ 2 + F16.CoxeterMatrix.geometricForm M β v.2 ^ 2 <
              (Real.sin (Real.pi / (2 * ((χ.order + 2 : ℕ) : ℝ))) * F16.CoxeterMatrix.geometricForm M β x) ^ 2) →
          (∀ G G' : {G // ColourFacet (rowFan cs χ ω k H) false G},
            Relation.TransGen (fun G G' : {G // ColourFacet (rowFan cs χ ω k H) false G} => Park χ k (rowFan cs χ ω k H) v G.1 G'.1) G G' →
            Relation.TransGen (fun G G' : {G // ColourFacet (rowFan cs χ ω k H) false G} => Park χ k (rowFan cs χ ω k H) v G.1 G'.1) G' G →
              ∀ g g' : W, IsLift χ G.1 g → IsLift χ G'.1 g' → ∀ z ∈ L, F16.CoxeterSystem.geometricRepresentation cs (g' * g⁻¹) z = z) ∧
          ∀ σ : Equiv.Perm {G // ColourFacet (rowFan cs χ ω k H) false G}, (∀ G, Park χ k (rowFan cs χ ω k H) v G.1 (σ G).1) →
            ∀ (G : {G // ColourFacet (rowFan cs χ ω k H) false G}) (g g' : W), IsLift χ G.1 g → IsLift χ (σ G).1 g' → ∀ z ∈ L, F16.CoxeterSystem.geometricRepresentation cs (g' * g⁻¹) z = z) ∧
    ∀ w : W, (rowFix χ {((0 : ℕ), w)} = (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1)).prod (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1))) ∧
      ∀ j : ℕ, 2 * j = χ.order + 2 → rowFix χ {(j, w)} = (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1)).prod (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1))

end SIGNCUT

/-! # SCA: the sign cut in the frames of a bipartite gallery (no Coxeter type, no word) -/

open Finset

namespace SGAL.Gal

set_option linter.unusedSectionVars false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}

variable (G) in
/-- `v` is a root that is positive at the time `t`: it lies in a frame of the times `t, ..., t + h - 1`. -/
def Pos (t : ℤ) (v : V) : Prop := ∃ τ : ℤ, t ≤ τ ∧ τ < t + G.h ∧ v ∈ G.Fr τ

theorem Pos.wt {t : ℤ} {v a : V} (hv : G.Pos t v) (ha : a ∈ G.Fr t) : 0 ≤ G.B (G.X a) v := by
  obtain ⟨τ, h1, h2, h3⟩ := hv; exact G.wt_pos ha h1 h2 h3

theorem Pos.cwt {t : ℤ} {v b : V} (hv : G.Pos (t + 1) v) (hb : b ∈ G.Fr t) : 0 ≤ G.B (G.c (G.X b)) v := by
  obtain ⟨τ, h1, h2, h3⟩ := hv; exact G.cwt_nonneg hb (by omega) (by omega) h3

/-- A root is not positive and negative at one time. -/
theorem Pos.absurd {t : ℤ} {v : V} (h : G.Pos t v) (h' : G.Pos t (-v)) : False := by
  have e := G.expand (t - 1) v
  rw [sub_add_cancel] at e
  have h1 : ∀ a ∈ G.Fr t, G.B (G.X a) v • a = 0 := fun a ha => by
    have := h'.wt ha; rw [map_neg] at this
    rw [le_antisymm (by linarith) (h.wt ha), zero_smul]
  have h2 : ∀ b ∈ G.Fr (t - 1), G.B (G.c (G.X b)) v • b = 0 := fun b hb => by
    have a1 := Pos.cwt (by rwa [sub_add_cancel]) hb (v := v)
    have a2 := Pos.cwt (by rwa [sub_add_cancel]) hb (v := -v)
    rw [map_neg] at a2
    rw [le_antisymm (by linarith) a1, zero_smul]
  rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2, sub_zero] at e
  obtain ⟨τ, -, -, h3⟩ := h
  have := G.norm h3
  rw [e] at this; simp at this

/-- One step of the walk of a positive root. -/
theorem Pos.step {t : ℤ} {v : V} (h : G.Pos t v) {T : Finset V} (hT : T ⊆ G.Fr t) :
    G.Pos (t + 1) (G.rf T v) ∨ (v ∈ G.Fr t ∧ v ∉ T ∧ G.rf T v = v ∧ G.Pos (t + 1) (-v)) := by
  classical
  have h2 := G.two_le
  obtain ⟨τ, h1, h3, h4⟩ := h
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · have hn : G.Pos (t + 1) (-v) := ⟨t + G.h, by omega, by omega, G.neg_mem.mpr (by rwa [neg_neg])⟩
    by_cases hv : v ∈ T
    · left
      have : G.rf T v = -v := by
        rw [rf_apply, Finset.sum_eq_single v, G.norm h4]
        · module
        · intro b hb hne; rw [G.orth (hT hb) h4 hne, zero_smul]
        · intro h; exact _root_.absurd hv h
      rwa [this]
    · right
      refine ⟨h4, hv, ?_, hn⟩
      rw [rf_apply, Finset.sum_eq_zero, sub_zero]
      intro b hb; rw [G.orth (hT hb) h4 (fun e => hv (e ▸ hb)), zero_smul]
  · left
    obtain ⟨s', a1, a2, a3⟩ := G.flip T hT h4 hlt h3
    exact ⟨s', by omega, by omega, by rwa [rf_apply]⟩

/-- The frames of one half period are disjoint. -/
theorem frame_disjoint {τ τ' : ℤ} (h1 : τ < τ') (h2 : τ' < τ + G.h) {v : V} (h : v ∈ G.Fr τ) (h' : v ∈ G.Fr τ') : False :=
  Pos.absurd (t := τ + 1) ⟨τ', by omega, by omega, h'⟩ ⟨τ + G.h, by omega, by omega, G.neg_mem.mpr (by rwa [neg_neg])⟩

theorem run_inj {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ) : ∀ (n : ℕ) {u v : V}, G.run C s0 n u = G.run C s0 n v → u = v := by
  intro n
  induction n with
  | zero => intro u v h; exact h
  | succ n ih =>
    intro u v h
    rw [run_succ, run_succ] at h
    have := congrArg (G.rf (C (s0 + n))) h
    rw [rf_invol (hC.sub _), rf_invol (hC.sub _)] at this
    exact ih this

/-- A positive root changes its sign in one period of the walk. -/
theorem first_change {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ) {β : V} (hβ : G.Pos s0 β) :
    ∃ r : ℕ, r < G.h + 2 ∧ (∀ n ≤ r, G.Pos (s0 + n) (G.run C s0 n β)) ∧ G.run C s0 r β ∈ G.Fr (s0 + r) ∧ G.run C s0 r β ∉ C (s0 + r) := by
  classical
  by_contra hno
  push Not at hno
  have key : ∀ m : ℕ, m ≤ G.h + 2 → ∀ n ≤ m, G.Pos (s0 + n) (G.run C s0 n β) := by
    intro m
    induction m with
    | zero => intro _ n hn; obtain rfl : n = 0 := by omega
              rw [run_zero]; simpa using hβ
    | succ m ih =>
      intro hm n hn
      rcases Nat.le_succ_iff.mp hn with h | rfl
      · exact ih (by omega) n h
      · have h1 := ih (by omega)
        rcases (h1 m le_rfl).step (hC.sub (s0 + m)) with h | ⟨h2, h3, -, -⟩
        · rw [run_succ]; push_cast; rwa [← add_assoc]
        · exact absurd (hno m (by omega) h1 h2) h3
  have h1 := key (G.h + 2) le_rfl _ le_rfl
  rw [run_end hC] at h1
  refine h1.absurd ?_
  obtain ⟨τ, a1, a2, a3⟩ := hβ
  refine ⟨τ + 2 + G.h, by push_cast; omega, by push_cast; omega, G.neg_mem.mpr ?_⟩
  rw [neg_neg]; exact G.c_mem' a3

/-- The walk of a root that is positive at the time
`s0` under the reflections of `C` changes its sign exactly once in the period. -/
theorem cut {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ)
    (hcard : ∑ n ∈ range (G.h + 2), (C (s0 + n)).card = (G.Fr (s0 + G.h)).card + (G.Fr (s0 + (G.h + 1 : ℕ))).card) {β : V} (hβ : G.Pos s0 β) :
    ∃ r : ℕ, r < G.h + 2 ∧ (∀ n ≤ r, G.Pos (s0 + n) (G.run C s0 n β)) ∧ ∀ n, r < n → n ≤ G.h + 2 → G.Pos (s0 + n) (-G.run C s0 n β) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset V, P = (range G.h).biUnion fun n => G.Fr (s0 + n) := ⟨_, rfl⟩
  have memP : ∀ v, v ∈ P ↔ G.Pos s0 v := fun v => by
    rw [hP]; simp only [mem_biUnion, mem_range]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨s0 + n, by omega, by omega, h2⟩
    · rintro ⟨τ, h1, h2, h3⟩; exact ⟨(τ - s0).toNat, by omega, by rwa [show s0 + ((τ - s0).toNat : ℤ) = τ by omega]⟩
  have cardP : P.card = ∑ n ∈ range G.h, (G.Fr (s0 + n)).card := by
    rw [hP]
    refine Finset.card_biUnion fun i hi j hj hij => Finset.disjoint_left.mpr fun v h1 h2 => ?_
    rw [mem_coe, mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact frame_disjoint (by omega) (by omega) h1 h2
    · exact frame_disjoint (by omega) (by omega) h2 h1
  obtain ⟨S, hS⟩ : ∃ S : Finset (Σ _ : ℕ, V), S = (range (G.h + 2)).sigma fun n => G.Fr (s0 + n) \ C (s0 + n) := ⟨_, rfl⟩
  have cardS : S.card = P.card := by
    have h1 : S.card + ∑ n ∈ range (G.h + 2), (C (s0 + n)).card = ∑ n ∈ range (G.h + 2), (G.Fr (s0 + n)).card := by
      rw [hS, Finset.card_sigma, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => Finset.card_sdiff_add_card_eq_card (hC.sub _)
    rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, ← cardP] at h1
    omega
  have hfc : ∀ v : V, ∃ r : ℕ, G.Pos s0 v → r < G.h + 2 ∧ (∀ n ≤ r, G.Pos (s0 + n) (G.run C s0 n v)) ∧
      G.run C s0 r v ∈ G.Fr (s0 + r) ∧ G.run C s0 r v ∉ C (s0 + r) := fun v => by
    by_cases h : G.Pos s0 v
    · obtain ⟨r, hr⟩ := first_change hC s0 h; exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using hfc
  obtain ⟨f, hf⟩ : ∃ f : V → (Σ _ : ℕ, V), ∀ v, f v = ⟨r v, G.run C s0 (r v) v⟩ := ⟨_, fun _ => rfl⟩
  have himg : P.image f = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, -, h3, h4⟩ := hr v ((memP v).mp hv)
      rw [hS, hf, Finset.mem_sigma]
      exact ⟨mem_range.mpr h1, mem_sdiff.mpr ⟨h3, h4⟩⟩
    · rw [cardS, Finset.card_image_of_injOn]
      intro u _ v _ h
      simp only [hf, Sigma.mk.injEq, heq_eq_eq] at h
      rw [h.1] at h
      exact run_inj hC s0 _ h.2
  obtain ⟨h1, h2, h3, h4⟩ := hr β hβ
  refine ⟨r β, h1, h2, fun n hn => ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    intro hnN
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · rcases (ih hlt (by omega)).step (hC.sub (s0 + n)) with h | ⟨k1, k2, -, -⟩
      · rw [run_succ]; push_cast; rwa [map_neg, add_assoc] at h
      · exfalso
        have : (⟨n, -G.run C s0 n β⟩ : Σ _ : ℕ, V) ∈ S := by
          rw [hS, Finset.mem_sigma]; exact ⟨mem_range.mpr (show n < G.h + 2 by omega), mem_sdiff.mpr ⟨k1, k2⟩⟩
        rw [← himg] at this
        obtain ⟨v, hv, h⟩ := Finset.mem_image.mp this
        simp only [hf, Sigma.mk.injEq, heq_eq_eq] at h
        rw [h.1, ← map_neg] at h
        have h5 := run_inj hC s0 _ h.2
        rw [h5] at hv
        exact hβ.absurd ((memP _).mp hv)
    · rcases (h2 (r β) le_rfl).step (hC.sub (s0 + r β)) with h | ⟨-, -, k3, k4⟩
      · exfalso
        have e : G.rf (C (s0 + r β)) (G.run C s0 (r β) β) = G.run C s0 (r β) β := by
          rw [rf_apply, Finset.sum_eq_zero, sub_zero]
          intro b hb; rw [G.orth (hC.sub _ hb) h3 (fun e => h4 (e ▸ hb)), zero_smul]
        rw [e] at h
        have := G.two_le
        exact h.absurd ⟨s0 + r β + G.h, by omega, by omega, G.neg_mem.mpr (by rwa [neg_neg])⟩
      · rw [run_succ, k3]; push_cast; rwa [add_assoc] at k4

/-- the weight vectors of `C` (red, the
time is the place) and the points `y` of the second colour (the time is one more than the place of the label) pair with `β` to `≥ 0` up to the time `r` and to `≤ 0`
after it. -/
theorem sign_cut {C : ℤ → Finset V} (hC : Clu G C) (s0 : ℤ)
    (hcard : ∑ n ∈ range (G.h + 2), (C (s0 + n)).card = (G.Fr (s0 + G.h)).card + (G.Fr (s0 + (G.h + 1 : ℕ))).card) {β : V} (hβ : G.Pos s0 β) :
    ∃ r : ℕ, r < G.h + 2 ∧
      (∀ n < G.h + 2, ∀ e ∈ C (s0 + n), (n ≤ r → 0 ≤ G.B β (G.X e)) ∧ (r < n → G.B β (G.X e) ≤ 0)) ∧
      ∀ p < G.h + 2, ∀ e ∈ G.Fr (s0 + p), ∀ y, G.run C s0 (p + 1) y = G.c (G.X e) → (p + 1 ≤ r → 0 ≤ G.B β y) ∧ (r < p + 1 → G.B β y ≤ 0) := by
  obtain ⟨r, h1, h2, h3⟩ := cut hC s0 hcard hβ
  refine ⟨r, h1, fun n hn e he => ?_, fun p hp e he y hy => ?_⟩
  · have e1 : G.B β (G.X e) = G.B (G.X e) (G.run C s0 n β) := by
      rw [← run_iso (fun t => hC.sub t) s0 n β, run_before hC s0 n hn he n le_rfl, G.symm]
    rw [e1]
    refine ⟨fun h => (h2 n h).wt (hC.sub _ he), fun h => ?_⟩
    have := (h3 n h hn.le).wt (hC.sub _ he)
    rw [map_neg] at this; linarith
  · have e1 : G.B β y = G.B (G.c (G.X e)) (G.run C s0 (p + 1) β) := by
      rw [← run_iso (fun t => hC.sub t) s0 (p + 1) β, hy, G.symm]
    rw [e1]
    refine ⟨fun h => Pos.cwt (by have := h2 (p + 1) h; push_cast at this; rwa [add_assoc]) he, fun h => ?_⟩
    have := Pos.cwt (by have := h3 (p + 1) h (by omega); push_cast at this; rwa [add_assoc]) he
    rw [map_neg] at this; linarith

end SGAL.Gal

/-! # SCB: the sign cut for the clusters of `(W, χ)` and the points that are linked to a facet; the dual roots of a cluster -/

open Finset

namespace SGC

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT frameB posSys)
open SGINST (gal deck Frm mem_Frm mem_Frm_iff tc tc_succ rt rt_inj base_of_cluster gal_Fr gal_X gal_B gal_c gal_h)

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "gf" => F16.CoxeterMatrix.geometricForm

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- The lifted cluster. -/
noncomputable def CC (C : Finset V) : ℤ → Finset V := SGAL.CL (deck cs χ hM) C (fun a => (levIdx χ a : ℤ))

theorem clu {C : Finset V} (hC : IsCluster χ C) : SGAL.Clu (gal cs χ hM) (CC cs χ hM C) := SGAL.Gal.clu_CL _ (base_of_cluster cs χ hM hC)

theorem mem_CC {C : Finset V} (hC : IsCluster χ C) {t : ℤ} {a : V} :
    a ∈ CC cs χ hM C t ↔ ∃ a0 ∈ C, ∃ k : ℤ, t = levIdx χ a0 + k * ((gal cs χ hM).h + 2) ∧ a = (deck cs χ hM).f k a0 :=
  SGAL.mem_CL (base_of_cluster cs χ hM hC).rng0 (base_of_cluster cs χ hM hC).rng1

theorem self_mem {C : Finset V} (hC : IsCluster χ C) {a : V} (ha : a ∈ C) : a ∈ CC cs χ hM C (0 + (levIdx χ a : ℤ)) :=
  (mem_CC cs χ hM hC).mpr ⟨a, ha, 0, by ring, ((deck cs χ hM).zero a).symm⟩

theorem card_Frm (t : ℤ) : (Frm cs χ t).card = (univ.filter fun i => χ.colour i = tc t).card := by
  classical
  unfold SGINST.Frm
  exact Finset.card_image_of_injective _ fun i j h => rt_inj cs χ t h

/-- A cluster has as many labels as two neighbouring frames. -/
theorem card_CC {C : Finset V} (hC : IsCluster χ C) :
    ∑ n ∈ range ((gal cs χ hM).h + 2), (CC cs χ hM C (0 + n)).card =
      ((gal cs χ hM).Fr (0 + (gal cs χ hM).h)).card + ((gal cs χ hM).Fr (0 + ((gal cs χ hM).h + 1 : ℕ))).card := by
  classical
  have h1 : ∀ n ∈ range ((gal cs χ hM).h + 2), (CC cs χ hM C (0 + n)).card = (C.filter fun a => levIdx χ a = n).card := by
    intro n hn
    rw [mem_range] at hn
    congr 1
    ext a
    rw [mem_CC cs χ hM hC, mem_filter]
    constructor
    · rintro ⟨a0, h0, k, h2, rfl⟩
      have h3 := (base_of_cluster cs χ hM hC).rng1 a0 h0
      have h4 := (base_of_cluster cs χ hM hC).rng0 a0 h0
      have hk : k = 0 := by
        have a1 : k * (((gal cs χ hM).h : ℤ) + 2) < 1 * (((gal cs χ hM).h : ℤ) + 2) := by
          have : (n : ℤ) < (gal cs χ hM).h + 2 := by exact_mod_cast hn
          linarith
        have a2 : (-1) * (((gal cs χ hM).h : ℤ) + 2) < k * (((gal cs χ hM).h : ℤ) + 2) := by
          have : (0 : ℤ) ≤ n := Int.natCast_nonneg n
          linarith
        have a3 := lt_of_mul_lt_mul_right a1 (by positivity)
        have a4 := lt_of_mul_lt_mul_right a2 (by positivity)
        omega
      subst hk
      rw [(deck cs χ hM).zero]
      exact ⟨h0, by omega⟩
    · rintro ⟨h2, h3⟩
      exact ⟨a, h2, 0, by rw [h3]; ring, ((deck cs χ hM).zero a).symm⟩
  rw [Finset.sum_congr rfl h1, ← Finset.card_eq_sum_card_fiberwise fun a ha => ?_, gal_Fr, gal_Fr, card_Frm, card_Frm]
  · rw [((F76.OneSheet.isCluster_iff cs χ C).mp hC).2, show (0 + (((gal cs χ hM).h + 1 : ℕ) : ℤ)) = 0 + ((gal cs χ hM).h : ℤ) + 1 by push_cast; ring,
      ← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (fun i => χ.colour i = tc (0 + ((gal cs χ hM).h : ℤ)))]
    congr 2
    ext i; simp only [mem_filter, mem_univ, true_and, tc_succ]; cases χ.colour i <;> cases tc (0 + ((gal cs χ hM).h : ℤ)) <;> simp
  · have := (base_of_cluster cs χ hM hC).rng1 a ha
    simp only [coe_range, Set.mem_Iio]
    exact_mod_cast this

/-- A positive root, carried by the first colour, is positive at the time `0`. -/
theorem pos_zero {β : V} (hβ : β ∈ positiveRoots cs) : (gal cs χ hM).Pos 0 (ρ cs (χ.prod false) β) := by
  have h0 : gT χ 0 = χ.prod false := HXT190.gT_natCast χ 0
  obtain ⟨j, hj, h⟩ := (HXT190.posSys_eq_frames cs χ (F84.Plugs.hST cs hM χ) 0 (ρ cs (χ.prod false) β)).mp ⟨β, hβ, by rw [h0]⟩
  exact ⟨0 + j, by omega, by rw [gal_h]; omega, (mem_Frm_iff cs χ).mpr h⟩

/-- the place of a point that is linked to all labels of a cluster -/
theorem linked_run {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {C : Finset V} (hC : IsCluster χ C) {b : V} (hb : b ∈ aPos cs) (g' : W) (hl : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, ρ cs g' (xv χ b)⟩) :
    (gal cs χ hM).run (CC cs χ hM C) 0 (levIdx χ b + 1) (ρ cs g' (xv χ b)) = (gal cs χ hM).c ((gal cs χ hM).X b) := by
  have hCl := clu cs χ hM hC
  have hB := base_of_cluster cs χ hM hC
  obtain ⟨p, hp⟩ : ∃ p, p = levIdx χ b := ⟨_, rfl⟩
  have hbs := HXT41.levIdx_spec cs hM χ hb
  have hbF : b ∈ (gal cs χ hM).Fr (p : ℤ) := by
    rw [gal_Fr, mem_Frm_iff, ← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ (by rw [hp]; exact hbs.1), hp]; exact hbs.2
  -- the pairings
  have hin : ∀ a ∈ C, (gal cs χ hM).B ((gal cs χ hM).X a) (ρ cs g' (xv χ b)) =
      if p + 1 ≤ levIdx χ a then (gal cs χ hM).B ((gal cs χ hM).X a) ((gal cs χ hM).c ((gal cs χ hM).X b)) else (gal cs χ hM).B ((gal cs χ hM).X a) ((gal cs χ hM).X b) := by
    intro a ha
    have haP : a ∈ aPos cs := HXT80.mem_aPos_of_isCluster hC ha
    have h1 : gf M (xv χ a) (ρ cs g' (xv χ b)) = gf M (xv χ a) (ρ cs ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) :=
      HXT80.inner_of_mixedAdj cs χ ω k (F79.Base.mixIff cs hM χ ω hω k hk) haP hb g' (hl a ha)
    rw [← hp] at h1
    simp only [gal_B, gal_X, gal_c]
    rw [h1]
    by_cases h2 : p + 2 ≤ levIdx χ a
    · rw [ite_eq_left h2, ite_eq_left (by omega), pow_one]; rfl
    · rw [ite_eq_right h2, pow_zero, F16.Glue.geometricRepresentation_one_apply]
      by_cases h3 : p + 1 ≤ levIdx χ a
      · rw [ite_eq_left h3]
        have h4 := (gal cs χ hM).wt_adj (t := (p : ℤ)) (a := a) (b := b) (by have := hB.fr a ha; rwa [show ((levIdx χ a : ℕ) : ℤ) = p + 1 by omega] at this) hbF
        have h5 := (gal cs χ hM).X_sub b
        rw [← h5, map_sub] at h4
        simp only [gal_B, gal_X, gal_c] at h4
        linarith
      · rw [ite_eq_right h3]
  rw [← hp, ← sub_eq_zero]
  refine hCl.span (0 + ((p + 1 : ℕ) : ℤ)) _ fun s h1 h2 a' ha' => ?_
  obtain ⟨a, ha, j, hs, rfl⟩ := (mem_CC cs χ hM hC).mp ha'
  have h3 := hB.rng0 a ha
  have h4 := hB.rng1 a ha
  have hj : j = 0 ∨ j = 1 := by
    have h5 : ((p : ℕ) : ℤ) ≤ (gal cs χ hM).h + 1 := by rw [gal_h, hp]; exact_mod_cast hbs.1
    push_cast at h1 h2
    have a1 : j * (((gal cs χ hM).h : ℤ) + 2) < 2 * (((gal cs χ hM).h : ℤ) + 2) := by linarith
    have a2 : (-1) * (((gal cs χ hM).h : ℤ) + 2) < j * (((gal cs χ hM).h : ℤ) + 2) := by linarith [Int.natCast_nonneg (n := p)]
    have a3 := lt_of_mul_lt_mul_right a1 (by positivity)
    have a4 := lt_of_mul_lt_mul_right a2 (by positivity)
    omega
  have hself := self_mem cs χ hM hC ha
  have hlt : levIdx χ a < (gal cs χ hM).h + 2 := by exact_mod_cast h4
  have hiso := SGAL.Gal.run_iso (fun t => hCl.sub t) 0 (p + 1)
  have hple : p ≤ (gal cs χ hM).h + 1 := by rw [gal_h, hp]; exact hbs.1
  rcases hj with rfl | rfl
  · rw [(deck cs χ hM).zero, map_sub]
    have h6 : p + 1 ≤ levIdx χ a := by push_cast at h1; omega
    have h7 := hiso ((gal cs χ hM).X a) (ρ cs g' (xv χ b))
    rw [SGAL.Gal.run_before hCl 0 _ hlt hself _ h6] at h7
    rw [h7, hin a ha, ite_eq_left h6, sub_self]
  · rw [(deck cs χ hM).one, map_neg, (gal cs χ hM).cX, map_neg, LinearMap.neg_apply, map_sub, (gal cs χ hM).iso]
    have h6 : levIdx χ a < p + 1 := by push_cast at h2; omega
    have h7 := hiso ((gal cs χ hM).X a) (ρ cs g' (xv χ b))
    rw [SGAL.Gal.run_after hCl 0 _ hself _ h6 (by omega)] at h7
    rw [h7, hin a ha, ite_eq_right (by omega), sub_self, neg_zero]

include hM in

theorem cluster_cut {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {C : Finset V} (hC : IsCluster χ C) (g : W) {β : V} (hβ : β ∈ positiveRoots cs) : ∃ r < χ.order + 2,
      (∀ a ∈ C, (levIdx χ a ≤ r → 0 ≤ gf M (ρ cs (g * χ.prod false) β) (ρ cs g (xv χ a))) ∧
        (r < levIdx χ a → gf M (ρ cs (g * χ.prod false) β) (ρ cs g (xv χ a)) ≤ 0)) ∧
      ∀ v ∈ verts (cpf cs χ), (∀ a ∈ C, mixedAdj cs χ ω k ⟨a, ρ cs g (xv χ a)⟩ v) →
        (levIdx χ v.root + 1 ≤ r → 0 ≤ gf M (ρ cs (g * χ.prod false) β) v.pt) ∧
          (r < levIdx χ v.root + 1 → gf M (ρ cs (g * χ.prod false) β) v.pt ≤ 0) := by
  have hCl := clu cs χ hM hC
  have hB := base_of_cluster cs χ hM hC
  obtain ⟨r, hr, h1, h2⟩ := SGAL.Gal.sign_cut hCl 0 (card_CC cs χ hM hC) (pos_zero cs χ hM hβ)
  refine ⟨r, hr, fun a ha => ?_, fun v hv hl => ?_⟩
  · have h3 := h1 (levIdx χ a) (by exact_mod_cast hB.rng1 a ha) a (self_mem cs χ hM hC ha)
    simp only [gal_B, gal_X] at h3
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricForm_geometricRepresentation]
    exact ⟨fun h => by linarith [h3.1 h], fun h => by linarith [h3.2 h]⟩
  · obtain ⟨b, y⟩ := v
    obtain ⟨hb, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ _).mp hv
    simp only at hb hu
    subst hu
    have hl' : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, ρ cs (g⁻¹ * u) (xv χ b)⟩ := fun a ha => by
      have := (F74.Act.mixedAdj_act cs χ ω k g⁻¹ _ _).mpr (hl a ha)
      simp only [act] at this
      rwa [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
        F16.Glue.geometricRepresentation_one_apply] at this
    have hbs := HXT41.levIdx_spec cs hM χ hb
    have h3 := h2 (levIdx χ b) (by rw [gal_h]; omega) b (by
      rw [zero_add, gal_Fr, mem_Frm_iff, ← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ hbs.1]; exact hbs.2) _
      (linked_run cs χ hM hω hk hC hb _ hl')
    have e : gf M (ρ cs (g * χ.prod false) β) (ρ cs u (xv χ b)) = gf M (ρ cs (χ.prod false) β) (ρ cs (g⁻¹ * u) (xv χ b)) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs g (ρ cs (χ.prod false) β), ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
    simp only [gal_B] at h3
    simp only [e]
    exact ⟨fun h => by linarith [h3.1 h], fun h => by linarith [h3.2 h]⟩

include hM in

theorem dual_root {C : Finset V} (hC : IsCluster χ C) {a : V} (ha : a ∈ C) :
    ∃ β ∈ roots cs, gf M β (xv χ a) ≠ 0 ∧ ∀ b ∈ C, b ≠ a → gf M β (xv χ b) = 0 := by
  have haP : ∀ {a}, a ∈ C → a ∈ aPos cs := fun ha => HXT80.mem_aPos_of_isCluster hC ha
  have hs := fun {a} (ha : a ∈ C) => F79.Base.spec cs hM χ (haP ha)
  obtain ⟨U, hU1, hU2⟩ : ∃ U : W, (∀ b ∈ C, levIdx χ a ≤ levIdx χ b → ρ cs U (xv χ b) = xv χ b) ∧
      ∀ b ∈ C, levIdx χ b < levIdx χ a → ρ cs U (xv χ b) = ρ cs (χ.prod true * χ.prod false) (xv χ b) := by
    rcases Nat.eq_zero_or_pos (levIdx χ a) with h0 | h0
    · exact ⟨1, fun b _ _ => F16.Glue.geometricRepresentation_one_apply cs _, fun b _ h => by omega⟩
    · refine ⟨HXT61.chainU χ C (levIdx χ a - 1), fun b hb h => F79.Base.chainFixHigh cs hM χ C hC b hb _ _ (hs hb).1 (by omega) (hs hb).2, fun b hb h => ?_⟩
      have hv := F79.Base.chainFixLow cs hM χ C hC b hb _ (levIdx χ a - 1) (hs hb).1 (by omega) (hs hb).2
      conv_lhs => rw [← hv]
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      unfold HXT61.chainV
      rw [mul_inv_cancel_left]
  have key : ∀ x, gf M (ρ cs U⁻¹ a) x = gf M a (ρ cs U x) := fun x => by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs U, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  have haR : a ∈ roots cs := by
    have h1 := (base_of_cluster cs χ hM hC).fr a ha
    obtain ⟨i, -, h⟩ := (mem_Frm cs χ).mp h1
    rw [h]; exact ⟨_, i, rfl⟩
  refine ⟨ρ cs U⁻¹ a, F16.Glue.geometricRepresentation_mem_roots cs U⁻¹ haR, ?_, fun b hb hne => ?_⟩
  · rw [key, hU1 a ha le_rfl]
    have h1 := (gal cs χ hM).wt_self ((base_of_cluster cs χ hM hC).fr a ha)
    simp only [gal_B, gal_X] at h1
    rw [F16.Glue.geometricForm_comm]; intro h; rw [h] at h1; norm_num at h1
  · rw [key]
    rcases le_or_gt (levIdx χ a) (levIdx χ b) with h | h
    · rw [hU1 b hb h, F16.Glue.geometricForm_comm]
      exact F79.Base.pairwise cs hM χ C hC b a hb ha hne _ _ (hs hb).1 h (hs hb).2 (hs ha).2
    · rw [hU2 b hb h]
      have h1 := (gal cs χ hM).euler a b
      simp only [gal_B, gal_X] at h1
      rw [F79.Base.pairwise cs hM χ C hC a b ha hb hne.symm _ _ (hs ha).1 h.le (hs ha).2 (hs hb).2] at h1
      have h2 : 2 * gf M a (ρ cs (χ.prod true * χ.prod false) (xv χ b)) = -(2 * 0) := h1
      linarith

end SGC

/-! # SCC: the chamber at a face of a complete simplicial fan in which a point has no positive coordinate off the face -/

open Finset

namespace SGC

open F1 F74 ROTCM

section Star

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

/-- a positive combination of the rays of a cone `c` lies in the cone `c'` only if `c ⊆ c'` -/
theorem pos_subset (hF : IsCompleteFan E ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {m : ι → ℝ} (hm : ∀ a ∈ c, 0 < m a)
    (h : ∑ a ∈ c, m a • ρ a ∈ coneOf ρ c') : c ⊆ c' := by
  have h1 : ∑ a ∈ c, m a • ρ a ∈ coneOf ρ (c ∩ c') := by
    rw [← hF.2.2.2.1 c hc c' hc']; exact ⟨⟨m, fun a ha => (hm a ha).le, rfl⟩, h⟩
  obtain ⟨n, -, h2⟩ := h1
  have h3 : ∑ a ∈ c, m a • ρ a = ∑ a ∈ c, (if a ∈ c' then n a else 0) • ρ a := by
    rw [h2, ← Finset.sum_filter_add_sum_filter_not c (· ∈ c') (fun a => (if a ∈ c' then n a else 0) • ρ a), Finset.filter_mem_eq_inter]
    rw [Finset.sum_eq_zero (s := c.filter fun a => ¬ a ∈ c') fun a ha => by rw [ite_eq_right (mem_filter.1 ha).2, zero_smul], add_zero]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (mem_inter.1 ha).2]
  intro a ha
  by_contra hn
  have := eq_of (hF.2.2.1 c hc) h3 ha
  rw [ite_eq_right hn] at this
  exact (hm a ha).ne' this

theorem sum_ind {G c : Finset ι} (h : G ⊆ c) : ∑ a ∈ G, ρ a = ∑ a ∈ c, (if a ∈ G then (1 : ℝ) else 0) • ρ a := by
  rw [← Finset.sum_subset h fun a _ ha => by rw [ite_eq_right ha, zero_smul]]
  exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha, one_smul]

theorem star_exists (hF : IsCompleteFan E ρ Φ) {G : Finset ι} (hG : G ∈ Φ) {v : U} (hv : v ∈ E) :
    ∃ c ∈ Φ, G ⊆ c ∧ ∃ l : ι → ℝ, v = ∑ a ∈ c, l a • ρ a ∧ ∀ a ∈ c, a ∉ G → l a ≤ 0 := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ a ∈ G, ρ a := ⟨_, rfl⟩
  have hsE : s ∈ E := by rw [hs]; exact Submodule.sum_mem _ fun a ha => hF.2.1 G hG a ha
  have hp : ∀ n : ℕ, ∃ c : Φ, -v + (n : ℝ) • s ∈ coneOf ρ (c : Finset ι) := fun n => by
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 (-v + (n : ℝ) • s) (E.add_mem (E.neg_mem hv) (E.smul_mem _ hsE)); exact ⟨⟨c, hc⟩, h⟩
  choose f hf using hp
  obtain ⟨⟨c, hc⟩, hinf⟩ := Finite.exists_infinite_fiber f
  have hS : (f ⁻¹' {⟨c, hc⟩}).Infinite := Set.infinite_coe_iff.1 hinf
  have hfc : ∀ n ∈ f ⁻¹' {⟨c, hc⟩}, ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ -v + (n : ℝ) • s = ∑ a ∈ c, l a • ρ a := fun n hn => by
    have := hf n; rw [show f n = ⟨c, hc⟩ from hn] at this; exact this
  have hI := hF.2.2.1 c hc
  obtain ⟨n0, hn0⟩ := hS.nonempty
  obtain ⟨m0, hm0, hlt⟩ := hS.exists_gt n0
  obtain ⟨l0, -, e0⟩ := hfc n0 hn0
  obtain ⟨l1, -, e1⟩ := hfc m0 hm0
  have hd : (0 : ℝ) < m0 - n0 := by rw [sub_pos]; exact_mod_cast hlt
  obtain ⟨γ, hγ⟩ : ∃ γ : ι → ℝ, ∀ a, γ a = (l1 a - l0 a) / (m0 - n0) := ⟨_, fun _ => rfl⟩
  have es : s = ∑ a ∈ c, γ a • ρ a := by
    have h1 : ((m0 : ℝ) - n0) • s = ∑ a ∈ c, (l1 a - l0 a) • ρ a := by
      simp only [sub_smul, Finset.sum_sub_distrib]; rw [← e0, ← e1]; module
    have h2 : s = ((m0 : ℝ) - n0)⁻¹ • (((m0 : ℝ) - n0) • s) := by rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    rw [h2, h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hγ, smul_smul]; congr 1; field_simp
  obtain ⟨α, hα⟩ : ∃ α : ι → ℝ, ∀ a, α a = l0 a - n0 * γ a := ⟨_, fun _ => rfl⟩
  have ev : -v = ∑ a ∈ c, α a • ρ a := by
    simp only [hα, sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [← Finset.smul_sum, ← es, ← e0]; abel
  have hall : ∀ n ∈ f ⁻¹' {⟨c, hc⟩}, ∀ a ∈ c, 0 ≤ α a + n * γ a := fun n hn a ha => by
    obtain ⟨l, h1, h2⟩ := hfc n hn
    have : ∑ a ∈ c, l a • ρ a = ∑ a ∈ c, (α a + n * γ a) • ρ a := by
      simp only [add_smul, Finset.sum_add_distrib, mul_smul]
      rw [← Finset.smul_sum, ← es, ← ev, h2]
    rw [← eq_of hI this ha]; exact h1 a ha
  have hγ0 : ∀ a ∈ c, 0 ≤ γ a := fun a ha => by
    by_contra h
    push Not at h
    obtain ⟨n1, hn1⟩ := exists_nat_gt (α a / -γ a)
    obtain ⟨n, hn, hlt⟩ := hS.exists_gt n1
    have h1 := hall n hn a ha
    have h2 : (n1 : ℝ) < n := by exact_mod_cast hlt
    have h3 : α a / -γ a < n := hn1.trans h2
    rw [div_lt_iff₀ (by linarith)] at h3
    linarith
  have hGc : G ⊆ c := by
    refine pos_subset hF hG hc (m := fun _ => 1) (fun _ _ => one_pos) ?_
    simp only [one_smul]
    rw [← hs, es]; exact ⟨γ, hγ0, rfl⟩
  refine ⟨c, hc, hGc, fun a => -α a, ?_, fun a ha haG => ?_⟩
  · simp only [neg_smul, Finset.sum_neg_distrib]; rw [← ev, neg_neg]
  · have h1 : γ a = 0 := by
      have := eq_of hI (es.symm.trans (hs.trans (sum_ind hGc))) ha
      rw [this, ite_eq_right haG]
    have := hall n0 hn0 a ha
    rw [h1] at this; linarith

theorem star_unique (hF : IsCompleteFan E ρ Φ) {G c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) (hGc : G ⊆ c) (hGc' : G ⊆ c') {v : U} {l l' : ι → ℝ}
    (h : v = ∑ a ∈ c, l a • ρ a) (h' : v = ∑ a ∈ c', l' a • ρ a) (hn : ∀ a ∈ c, a ∉ G → l a < 0) (hn' : ∀ a ∈ c', a ∉ G → l' a < 0) :
    c = c' ∧ ∀ a ∈ c, l a = l' a := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ a ∈ c, |l a| + ∑ a ∈ c', |l' a| := ⟨_, rfl⟩
  have b1 : ∀ a ∈ c, l a < L := fun a ha => by
    have h1 := Finset.single_le_sum (f := fun a => |l a|) (fun a _ => abs_nonneg _) ha
    have h2 := le_abs_self (l a)
    have h3 : 0 ≤ ∑ a ∈ c', |l' a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  have b2 : ∀ a ∈ c', l' a < L := fun a ha => by
    have h1 := Finset.single_le_sum (f := fun a => |l' a|) (fun a _ => abs_nonneg _) ha
    have h2 := le_abs_self (l' a)
    have h3 : 0 ≤ ∑ a ∈ c, |l a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  have ex : ∀ {d : Finset ι} {m : ι → ℝ}, G ⊆ d → v = ∑ a ∈ d, m a • ρ a →
      L • ∑ a ∈ G, ρ a - v = ∑ a ∈ d, ((if a ∈ G then L else 0) - m a) • ρ a := fun {d m} hGd hm => by
    rw [hm, sum_ind hGd, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, ← sub_smul]; split_ifs <;> simp
  have p1 : ∀ a ∈ c, 0 < (if a ∈ G then L else 0) - l a := fun a ha => by
    split_ifs with hG
    · linarith [b1 a ha]
    · linarith [hn a ha hG]
  have p2 : ∀ a ∈ c', 0 < (if a ∈ G then L else 0) - l' a := fun a ha => by
    split_ifs with hG
    · linarith [b2 a ha]
    · linarith [hn' a ha hG]
  have h1 : c ⊆ c' := pos_subset hF hc hc' p1 (by rw [← ex hGc h, ex hGc' h']; exact ⟨_, fun a ha => (p2 a ha).le, rfl⟩)
  have h2 : c' ⊆ c := pos_subset hF hc' hc p2 (by rw [← ex hGc' h', ex hGc h]; exact ⟨_, fun a ha => (p1 a ha).le, rfl⟩)
  obtain rfl := Finset.Subset.antisymm h1 h2
  exact ⟨rfl, fun a ha => eq_of (hF.2.2.1 c hc) (h.symm.trans h') ha⟩

/-- For a point in no span of a cone that is not maximal, the cone at `G` is maximal and the coordinates are not zero. -/
theorem star_generic (hF : IsCompleteFan E ρ Φ) {G : Finset ι} (hG : G ∈ Φ) {v : U} (hv : v ∈ E)
    (hgen : ∀ c ∈ Φ, c ∉ F1.facets Φ → v ∉ Submodule.span ℝ (ρ '' (c : Set ι))) :
    ∃ c ∈ F1.facets Φ, G ⊆ c ∧ ∃ l : ι → ℝ, v = ∑ a ∈ c, l a • ρ a ∧ (∀ a ∈ c, l a ≠ 0) ∧ ∀ a ∈ c, a ∉ G → l a < 0 := by
  obtain ⟨c, hc, hGc, l, e, hl⟩ := star_exists hF hG hv
  have hmem : ∀ d : Finset ι, ∑ a ∈ d, l a • ρ a ∈ Submodule.span ℝ (ρ '' (d : Set ι)) := fun d =>
    Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  have hne : ∀ a ∈ c, l a ≠ 0 := fun a ha h0 => by
    have h1 : c.erase a ∈ Φ := hF.1.2 c hc _ (Finset.erase_subset _ _)
    refine hgen _ h1 (fun hf => ?_) ?_
    · have h2 := (Finset.mem_filter.1 hf).2 c hc (Finset.erase_subset _ _)
      rw [← h2] at ha; exact Finset.notMem_erase a c ha
    · rw [e, ← Finset.add_sum_erase _ _ ha, h0, zero_smul, zero_add]; exact hmem _
  refine ⟨c, ?_, hGc, l, e, hne, fun a ha haG => lt_of_le_of_ne (hl a ha haG) (hne a ha)⟩
  by_contra hf
  exact hgen c hc hf (by rw [e]; exact hmem c)

end Star

end SGC

/-! # SCD: the faces of one colour in the fan of a set of rows: lifts, common span, lift cosets -/

open Finset

namespace SGC

open F1 F16 F74 ROTCM SIGNCUT
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "gf" => F16.CoxeterMatrix.geometricForm

theorem mem_rowFix' {cs : CoxeterSystem M W} (χ : Bicolouring cs) (H : Set (ℕ × W)) (z : V × V) : z ∈ rowFix χ H ↔ ∀ p ∈ H, rowL χ p z = z := by
  simp [rowFix, Submodule.mem_iInf, sub_eq_zero]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem fanXi (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) : IsCompleteFan ⊤ (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk

theorem finrank_prodS (L : Submodule ℝ V) : Module.finrank ℝ (L.prod L) = 2 * Module.finrank ℝ L := by
  haveI : Module.Free ℝ L := Module.Free.of_divisionRing ℝ L
  rw [LinearEquiv.finrank_eq (Submodule.prodEquiv L L), Module.finrank_prod]; ring

/-- the fan of a set of rows is a complete simplicial fan in the fixed space of the rows -/
theorem fanRow (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (H : Set (ℕ × W)) : IsCompleteFan (rowFix χ H) (orbitSum (xiRay χ k)) (rowFan cs χ ω k H) := by
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hM⟩
  let ℋ : Set ((XiVtx B → XiVtx B) × ((V × V) →ₗ[ℝ] (V × V))) := (fun p => (liftXi (rowT χ p), rowL χ p)) '' H
  have hT := traceS (fanXi cs χ hM hω hk) ℋ
    (by
      rintro _ ⟨p, _, rfl⟩ c hc ⟨b, v⟩ ha
      exact (ray_row cs χ k hk b p (F74.Def.mem_verts_of_mem_Xi cs χ ω k hc ha)).1)
    (by
      rintro _ ⟨p, _, rfl⟩ c hc
      exact Xi_row Q hω k hk p hc)
  have e1 : Prod.fst '' ℋ = liftXi '' (rowT χ '' H) := by simp only [ℋ, Set.image_image]
  have e2 : (⊤ ⊓ ⨅ σ ∈ Prod.snd '' ℋ, LinearMap.ker (σ - 1) : Submodule ℝ (V × V)) = rowFix χ H := by
    ext z
    rw [fix_iff, mem_rowFix']
    constructor
    · exact fun h p hp => h.2 _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro h
      refine ⟨Submodule.mem_top, ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact h p hp
  rw [e1, e2] at hT
  exact hT

/-- a face of the doubled fan lies in a pair of facets of the two copies -/
theorem xi_sub {ω : B → V} {k : V → ZMod (2 * (χ.order + 2))} {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) : ∃ C C' : Finset V, IsCluster χ C ∧ IsCluster χ C' ∧ ∃ u r : W, SheetAdj cs χ ω k C C' r ∧
    ∀ v ∈ c, (v.half = false → v.vtx.root ∈ C ∧ v.vtx.pt = ρ cs u (xv χ v.vtx.root)) ∧
      (v.half = true → v.vtx.root ∈ C' ∧ v.vtx.pt = ρ cs (u * r) (xv χ v.vtx.root)) := by
  classical
  have hf : ∃ f ∈ F1.facets (Xi cs χ ω k), c ⊆ f := by
    rw [F76.facets_xi cs χ ω k]
    unfold Xi at hc
    obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.1 hc
    exact ⟨f, hf, Finset.mem_powerset.1 h⟩
  obtain ⟨f, hf, hcf⟩ := hf
  obtain ⟨C, C', hC, hC', u, r, hs, rfl⟩ := (F79.Facets.mem_facets_xi_iff cs χ ω k f).1 hf
  refine ⟨C, C', hC, hC', u, r, hs, fun v hv => ?_⟩
  rcases Finset.mem_union.1 (hcf hv) with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact ⟨fun _ => ⟨ha, rfl⟩, fun h => by simp at h⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact ⟨fun h => by simp at h, fun _ => ⟨ha, rfl⟩⟩

theorem vtx_inj {ω : B → V} {k : V → ZMod (2 * (χ.order + 2))} {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k) {v w : XiVtx B} (hv : v ∈ c) (hw : w ∈ c) (h1 : v.half = w.half) (h2 : v.vtx.root = w.vtx.root) : v = w := by
  obtain ⟨C, C', -, -, u, r, -, h⟩ := xi_sub cs χ hc
  have h3 : v.vtx.pt = w.vtx.pt := by
    cases hb : v.half with
    | false => rw [((h v hv).1 hb).2, ((h w hw).1 (h1 ▸ hb)).2, h2]
    | true => rw [((h v hv).2 hb).2, ((h w hw).2 (h1 ▸ hb)).2, h2]
  obtain ⟨b, a, y⟩ := v
  obtain ⟨b', a', y'⟩ := w
  simp only at h1 h2 h3
  subst h1 h2 h3; rfl

/-- **every face of one colour has a lift** -/
theorem lift_exists (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : Set (ℕ × W)} {b : Bool} {G : Finset (AtomOf (XiVtx B))} (hG : G ∈ rowFan cs χ ω k H) (hb : Mono b G) : ∃ g : W, IsLift χ G g := by
  obtain ⟨-, hU⟩ := mem_orbitS.1 hG
  obtain ⟨C, C', hC, hC', u, r, -, h⟩ := xi_sub cs χ hU
  cases b with
  | false => exact ⟨u, C, hC, fun A hA v hv => (h v (Finset.mem_biUnion.2 ⟨A, hA, hv⟩)).1 (hb A hA v hv)⟩
  | true => exact ⟨u * r, C', hC', fun A hA v hv => (h v (Finset.mem_biUnion.2 ⟨A, hA, hv⟩)).2 (hb A hA v hv)⟩

/-- an element of `W` that fixes the space of the rows fixes each point over each face of the fan -/
theorem fix_pts (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : Set (ℕ × W)} {G : Finset (AtomOf (XiVtx B))} (hG : G ∈ rowFan cs χ ω k H) {u : W}
    (hu : ∀ z ∈ rowFix χ H, ρ cs u z.1 = z.1 ∧ ρ cs u z.2 = z.2) {y : V} (hy : y ∈ ptsOver G) : ρ cs u y = y := by
  classical
  obtain ⟨A, hA, v, hv, rfl⟩ := hy
  have hF := fanXi cs χ hM hω hk
  obtain ⟨hGA, -⟩ := mem_orbitS.1 hG
  have hAX : A.val ∈ Xi cs χ ω k := (mem_atomsS.1 (atom_val (hGA hA))).1
  have hinj : Function.Injective (liftXi (B := B) (act cs u)) := by
    rintro ⟨b, a, y⟩ ⟨b', a', y'⟩ h
    have h1 := congrArg XiVtx.half h
    have h2 := congrArg (fun v : XiVtx B => v.vtx.root) h
    have h3 := congrArg (fun v : XiVtx B => v.vtx.pt) h
    simp only [liftXi, act] at h1 h2 h3
    have h4 := F16.Glue.geometricRepresentation_apply_injective cs u h3
    subst h1 h2 h4; rfl
  have hray : ∀ w : XiVtx B, xiRay χ k (liftXi (act cs u) w) = (ρ cs u (xiRay χ k w).1, ρ cs u (xiRay χ k w).2) := fun w =>
    Prod.ext (map_smul (ρ cs u) _ _).symm (map_smul (ρ cs u) _ _).symm
  have hsum : ∑ w ∈ A.val, xiRay χ k w = ∑ w ∈ A.val.image (liftXi (act cs u)), xiRay χ k w := by
    rw [Finset.sum_image fun x _ y _ h => hinj h]
    have h1 := hu _ ((fanRow cs χ hM hω hk H).2.1 G hG A hA)
    unfold orbitSum at h1
    rw [Prod.fst_sum, Prod.snd_sum, map_sum, map_sum] at h1
    simp only [hray]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Prod.fst_sum]; exact h1.1.symm
    · rw [Prod.snd_sum, Prod.snd_sum]; exact h1.2.symm
  have hsub : A.val ⊆ A.val.image (liftXi (act cs u)) := by
    refine pos_subset hF hAX (Xi_act cs χ ω k u hAX) (m := fun _ => 1) (fun _ _ => one_pos) ?_
    simp only [one_smul]
    rw [hsum]
    exact ⟨fun _ => 1, fun _ _ => zero_le_one, by simp only [one_smul]⟩
  have heq := Finset.eq_of_subset_of_card_le hsub Finset.card_image_le
  have h1 : liftXi (act cs u) v ∈ A.val := by rw [heq]; exact Finset.mem_image_of_mem _ hv
  have h2 := vtx_inj cs χ hAX h1 hv rfl rfl
  exact congrArg (fun w : XiVtx B => w.vtx.pt) h2

/-- **the complex span of the orbit sums of one colour**: `t` atoms give `2t` independent vectors, all in `S × S` for the span `S` of the points -/
theorem colour_span (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : Set (ℕ × W)} {L : Submodule ℝ V} (hE : rowFix χ H = L.prod L) {b : Bool} {G : Finset (AtomOf (XiVtx B))} (hG : G ∈ rowFan cs χ ω k H)
    (hb : Mono b G) : G.card ≤ Module.finrank ℝ L ∧ (Module.finrank ℝ L ≤ G.card → L ≤ Submodule.span ℝ (ptsOver G)) := by
  classical
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hM⟩
  obtain ⟨h1, h2⟩ := mem_orbitS.1 hG
  have hd := disj (fanXi cs χ hM hω hk).1 h1
  have hy : LinearIndependent ℝ (fun v : (G.biUnion AtomOf.val : Finset (XiVtx B)) => (v : XiVtx B).vtx.pt) := by
    have hbU : ∀ v ∈ G.biUnion AtomOf.val, v.half = b := fun v hv => by obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.1 hv; exact hb A hA v h
    have hs : ((G.biUnion AtomOf.val).image XiVtx.vtx).image (XiVtx.mk b) = G.biUnion AtomOf.val := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := G.biUnion AtomOf.val)]
      exact Finset.image_congr fun v hv => by rw [Function.comp, ← hbU v hv]; rfl
    have hsX := (F74.xi_half_faces cs χ ω k (u1e B W M cs hM χ ω hω k hk) b _).1 (by rw [hs]; exact h2)
    have h3 := pts_indep Q hsX
    let e : {x // x ∈ G.biUnion AtomOf.val} → {x // x ∈ (G.biUnion AtomOf.val).image XiVtx.vtx} := fun v => ⟨(v : XiVtx B).vtx, Finset.mem_image_of_mem _ v.2⟩
    refine h3.comp e fun v w h => Subtype.ext ?_
    have h4 : (v : XiVtx B).vtx = (w : XiVtx B).vtx := congrArg Subtype.val h
    exact vtx_inj cs χ h2 v.2 w.2 ((hbU _ v.2).trans (hbU _ w.2).symm) (by rw [h4])
  let r0 : XiVtx B → V × V := xiRay χ k
  let J : V × V → V × V := fun z => (-z.2, z.1)
  let F : G ⊕ G → V × V := Sum.elim (fun A => orbitSum r0 A.1) (fun A => J (orbitSum r0 A.1))
  let θ : XiVtx B → ℝ := xiAngle χ k
  have ho1 : ∀ A : AtomOf (XiVtx B), (orbitSum r0 A).1 = orbitSum (fun v => Real.cos (θ v) • v.vtx.pt) A := fun A => by unfold orbitSum; rw [Prod.fst_sum]; rfl
  have ho2 : ∀ A : AtomOf (XiVtx B), (orbitSum r0 A).2 = orbitSum (fun v => Real.sin (θ v) • v.vtx.pt) A := fun A => by unfold orbitSum; rw [Prod.snd_sum]; rfl
  have hF : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let α : AtomOf (XiVtx B) → ℝ := fun A => if h : A ∈ G then c (Sum.inl ⟨A, h⟩) else 0
    let β : AtomOf (XiVtx B) → ℝ := fun A => if h : A ∈ G then c (Sum.inr ⟨A, h⟩) else 0
    have hα : ∀ x : G, α x.1 = c (Sum.inl x) := fun x => by simp [α]
    have hβ : ∀ x : G, β x.1 = c (Sum.inr x) := fun x => by simp [β]
    have e1 : ∑ A ∈ G, α A • orbitSum r0 A + ∑ A ∈ G, β A • J (orbitSum r0 A) = 0 := by
      have h := hc
      rw [Fintype.sum_sum_type] at h
      rw [← G.sum_coe_sort fun A => α A • orbitSum r0 A, ← G.sum_coe_sort fun A => β A • J (orbitSum r0 A), ← h]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by rw [hα]; rfl
      · exact Finset.sum_congr rfl fun x _ => by rw [hβ]; rfl
    have e2 : ∑ v ∈ G.biUnion AtomOf.val, (cf G α v * Real.cos (θ v) - cf G β v * Real.sin (θ v)) • v.vtx.pt = 0 := by
      have h := congrArg Prod.fst e1
      rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum] at h
      simp only [Prod.smul_fst, J, smul_neg, Finset.sum_neg_distrib, ho1, ho2] at h
      rw [sum_cf hd, sum_cf hd, ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at h
      rw [← Prod.fst_zero (M := V) (N := V), ← h]
      exact Finset.sum_congr rfl fun v _ => by module
    have e3 : ∑ v ∈ G.biUnion AtomOf.val, (cf G α v * Real.sin (θ v) + cf G β v * Real.cos (θ v)) • v.vtx.pt = 0 := by
      have h := congrArg Prod.snd e1
      rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum] at h
      simp only [Prod.smul_snd, J, ho1, ho2] at h
      rw [sum_cf hd, sum_cf hd, ← Finset.sum_add_distrib] at h
      rw [← Prod.snd_zero (M := V) (N := V), ← h]
      exact Finset.sum_congr rfl fun v _ => by module
    have key : ∀ A ∈ G, α A = 0 ∧ β A = 0 := by
      intro A hA
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val (h1 hA))).2.1
      have hvU : v ∈ G.biUnion AtomOf.val := Finset.mem_biUnion.2 ⟨A, hA, hv⟩
      have g1 := @eq_zero_of _ _ _ _ _ (fun v : XiVtx B => v.vtx.pt) _ hy _ e2 _ hvU
      have g2 := @eq_zero_of _ _ _ _ _ (fun v : XiVtx B => v.vtx.pt) _ hy _ e3 _ hvU
      rw [cf_eq hd α hA hv, cf_eq hd β hA hv] at g1 g2
      have g3 := Real.sin_sq_add_cos_sq (θ v)
      constructor
      · linear_combination (Real.cos (θ v)) * g1 + (Real.sin (θ v)) * g2 - (α A) * g3
      · linear_combination (-Real.sin (θ v)) * g1 + (Real.cos (θ v)) * g2 - (β A) * g3
    rintro (x | x)
    · rw [← hα]; exact (key x.1 x.2).1
    · rw [← hβ]; exact (key x.1 x.2).2
  have h3 := finrank_span_eq_card hF
  rw [Fintype.card_sum, Fintype.card_coe] at h3
  have hr : ∀ A ∈ G, (orbitSum r0 A).1 ∈ L ∧ (orbitSum r0 A).2 ∈ L := fun A hA => by
    have := (fanRow cs χ hM hω hk H).2.1 G hG A hA; rw [hE] at this; exact this
  have h4 : Submodule.span ℝ (Set.range F) ≤ L.prod L := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩
    · exact hr x.1 x.2
    · exact ⟨L.neg_mem (hr x.1 x.2).2, (hr x.1 x.2).1⟩
  have h6 : Module.finrank ℝ (L.prod L) = 2 * Module.finrank ℝ L := by
    rw [finrank_prodS]
  have h5 := Submodule.finrank_mono h4
  rw [h3, h6] at h5
  refine ⟨by omega, fun hle z hz => ?_⟩
  have h7 : Submodule.span ℝ (Set.range F) = L.prod L := Submodule.eq_of_le_of_finrank_le h4 (by rw [h3, h6]; omega)
  let S := Submodule.span ℝ (ptsOver G)
  have hS : ∀ A ∈ G, (orbitSum r0 A).1 ∈ S ∧ (orbitSum r0 A).2 ∈ S := fun A hA => by
    rw [ho1, ho2]
    exact ⟨Submodule.sum_mem _ fun v hv => S.smul_mem _ (Submodule.subset_span ⟨A, hA, v, hv, rfl⟩), Submodule.sum_mem _ fun v hv => S.smul_mem _ (Submodule.subset_span ⟨A, hA, v, hv, rfl⟩)⟩
  have h8 : Submodule.span ℝ (Set.range F) ≤ S.prod S := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩
    · exact hS x.1 x.2
    · exact ⟨S.neg_mem (hS x.1 x.2).2, (hS x.1 x.2).1⟩
  have h9 : (z, (0 : V)) ∈ S.prod S := h8 (by rw [h7]; exact ⟨hz, L.zero_mem⟩)
  exact h9.1

/-- **a facet of one colour has `dim L` atoms, and its points span a space that contains `L`** -/
theorem facet_span (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : Set (ℕ × W)} {L : Submodule ℝ V} (hE : rowFix χ H = L.prod L) {b : Bool} {G : Finset (AtomOf (XiVtx B))}
    (hG : ColourFacet (rowFan cs χ ω k H) b G) : G.card = Module.finrank ℝ L ∧ L ≤ Submodule.span ℝ (ptsOver G) := by
  classical
  obtain ⟨hGF, hGb, hmax⟩ := hG
  have hF := fanRow cs χ hM hω hk H
  have h0 := colour_span cs χ hM hω hk hE hGF hGb
  -- a maximal cone over `G`
  obtain ⟨c, hc, hGc⟩ := HXT8.exists_facet_superset hGF
  have hcF : c ∈ rowFan cs χ ω k H := (Finset.mem_filter.1 hc).1
  have h1 := HXT8.card_facet hF c hc
  have h6 : Module.finrank ℝ (L.prod L) = 2 * Module.finrank ℝ L := by
    rw [finrank_prodS]
  rw [hE, h6] at h1
  have hhalf : ∀ b' : Bool, (c.filter fun A => ∀ v ∈ A.val, v.half = b') ∈ rowFan cs χ ω k H := fun b' => hF.1.2 c hcF _ (Finset.filter_subset _ _)
  have hbd := fun b' => (colour_span cs χ hM hω hk hE (hhalf b') (b := b') fun A hA => (Finset.mem_filter.1 hA).2).1
  have hGe : G = c.filter fun A => ∀ v ∈ A.val, v.half = b := hmax _ (hhalf b) (fun A hA => (Finset.mem_filter.1 hA).2) fun A hA => Finset.mem_filter.2 ⟨hGc hA, hGb A hA⟩
  have hcov : c ⊆ (c.filter fun A => ∀ v ∈ A.val, v.half = b) ∪ c.filter fun A => ∀ v ∈ A.val, v.half = !b := fun A hA => by
    have hX : ∀ (b : Bool) (s : Finset (CPFVtx B)), s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ := F74.xi_half_faces cs χ ω k (u1e B W M cs hM χ ω hω k hk)
    obtain ⟨b', s, -, hs⟩ := (atom_half (fanXi cs χ hM hω hk).1 hX).1 (atom_val ((mem_orbitS.1 hcF).1 hA))
    have h : ∀ v ∈ A.val, v.half = b' := fun v hv => by rw [← hs] at hv; obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv; rfl
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hA, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hA, h⟩)
  have h2 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h3 := hbd b
  have h4 := hbd (!b)
  rw [← hGe] at h2 h3
  have h5 : G.card = Module.finrank ℝ L := by omega
  exact ⟨h5, h0.2 h5.ge⟩

theorem common_span (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : Set (ℕ × W)} {L : Submodule ℝ V} (hE : rowFix χ H = L.prod L) {b : Bool} {G : Finset (AtomOf (XiVtx B))}
    (hG : ColourFacet (rowFan cs χ ω k H) b G) (z : V) :
    z ∈ Submodule.span ℝ (ptsOver G) ↔ ∀ β ∈ roots cs, (∀ y ∈ L, gf M β y = 0) → gf M β z = 0 := by
  classical
  constructor
  · intro hz β hβ hL
    have hfix : ∀ y ∈ ptsOver G, gf M β y = 0 := fun y hy => by
      have h1 := fix_pts cs χ hM hω hk hG.1 (u := rootRefl cs β) (fun z hz => by
        rw [hE] at hz
        rw [F73.RootApi.rootRefl_apply cs hβ, F73.RootApi.rootRefl_apply cs hβ, hL _ hz.1, hL _ hz.2]; simp) hy
      rw [F73.RootApi.rootRefl_apply cs hβ, sub_eq_self] at h1
      rcases smul_eq_zero.1 h1 with h | h
      · linarith
      · exact absurd h (F16.Glue.root_ne_zero cs hβ)
    have h2 : Submodule.span ℝ (ptsOver G) ≤ LinearMap.ker (gf M β) := Submodule.span_le.2 fun y hy => hfix y hy
    exact h2 hz
  · intro hz
    obtain ⟨g, C, hC, hg⟩ := lift_exists cs χ hM hω hk hG.1 hG.2.1
    have hLS := (facet_span cs χ hM hω hk hE hG).2
    have hspan := F76.OneSheet.span_xv_eq_top cs χ C hC.1 (F79.Base.clusterPure cs χ C hC)
    have h1 : ρ cs g⁻¹ z ∈ Submodule.span ℝ (Set.range fun a : C => xv χ (a : V)) := by rw [hspan]; trivial
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    have h2 : z = ∑ a : C, m a • ρ cs g (xv χ (a : V)) := by
      have := congrArg (ρ cs g) hm
      rw [F16.Glue.geometricRepresentation_apply_inv_apply, map_sum] at this
      rw [← this]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    rw [h2]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : ∃ A ∈ G, ∃ v ∈ A.val, v.vtx.root = (a : V)
    · obtain ⟨A, hA, v, hv, e⟩ := ha
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, hA, v, hv, by rw [(hg A hA v hv).2, e]⟩)
    · push Not at ha
      obtain ⟨β, hβ, h3, h4⟩ := dual_root cs χ hM hC a.2
      have h5 : ∀ y ∈ L, gf M (ρ cs g β) y = 0 := fun y hy => by
        have h6 : Submodule.span ℝ (ptsOver G) ≤ LinearMap.ker (gf M (ρ cs g β)) := Submodule.span_le.2 fun y hy => by
          obtain ⟨A, hA, v, hv, rfl⟩ := hy
          have h7 := hg A hA v hv
          change gf M (ρ cs g β) v.vtx.pt = 0
          rw [h7.2, F16.Glue.geometricForm_geometricRepresentation]
          exact h4 _ h7.1 (ha A hA v hv)
        exact h6 (hLS hy)
      have h8 := hz _ (F16.Glue.geometricRepresentation_mem_roots cs g hβ) h5
      rw [h2, map_sum, Finset.sum_eq_single a (fun b _ hb => by
        rw [map_smul, F16.Glue.geometricForm_geometricRepresentation, h4 _ b.2 fun h => hb (Subtype.ext h), smul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        map_smul, F16.Glue.geometricForm_geometricRepresentation, smul_eq_mul] at h8
      rcases mul_eq_zero.1 h8 with h | h
      · rw [h, zero_smul]; exact Submodule.zero_mem _
      · exact absurd h h3

theorem lift_coset (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {H : Set (ℕ × W)} {L : Submodule ℝ V} (hE : rowFix χ H = L.prod L) {b : Bool} {G : Finset (AtomOf (XiVtx B))}
    (hG : ColourFacet (rowFan cs χ ω k H) b G) {g : W} (hg : IsLift χ G g) (g' : W) : IsLift χ G g' ↔ ∀ z ∈ L, ρ cs (g' * g⁻¹) z = z := by
  obtain ⟨C, hC, h⟩ := hg
  have hx : ∀ A ∈ G, ∀ v ∈ A.val, ρ cs (g' * g⁻¹) v.vtx.pt = ρ cs g' (xv χ v.vtx.root) := fun A hA v hv => by
    rw [(h A hA v hv).2, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
  constructor
  · rintro ⟨C', -, h'⟩ z hz
    have h1 : Submodule.span ℝ (ptsOver G) ≤ LinearMap.ker (ρ cs (g' * g⁻¹) - 1) := Submodule.span_le.2 fun y hy => by
      obtain ⟨A, hA, v, hv, rfl⟩ := hy
      change (ρ cs (g' * g⁻¹) - 1) v.vtx.pt = 0
      rw [LinearMap.sub_apply, Module.End.one_apply, hx A hA v hv, ← (h' A hA v hv).2, sub_self]
    have h2 := h1 ((facet_span cs χ hM hω hk hE hG).2 hz)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h2
    exact h2
  · intro hu
    refine ⟨C, hC, fun A hA v hv => ⟨(h A hA v hv).1, ?_⟩⟩
    rw [← hx A hA v hv]
    exact (fix_pts cs χ hM hω hk hG.1 (fun z hz => by rw [hE] at hz; exact ⟨hu _ hz.1, hu _ hz.2⟩) ⟨A, hA, v, hv, rfl⟩).symm

end SGC

/-! # SCE: Theorem 3 for the fan of a set of rows, without a premise on the fan -/

open Finset

namespace SGC

open F1 F16 F74 ROTCM SIGNCUT
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Star

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

/-- the atoms with a positive coordinate do not depend on the choice of the cone -/
theorem pos_unique (hF : IsCompleteFan E ρ Φ) {G c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) (hGc : G ⊆ c) (hGc' : G ⊆ c') {v : U} {l l' : ι → ℝ}
    (h : v = ∑ a ∈ c, l a • ρ a) (h' : v = ∑ a ∈ c', l' a • ρ a) (hn : ∀ a ∈ c, a ∉ G → l a ≤ 0) (hn' : ∀ a ∈ c', a ∉ G → l' a ≤ 0)
    {a : ι} (ha : a ∈ c) (hp : 0 < l a) : a ∈ c' ∧ 0 < l' a := by
  have key : ∀ {d : Finset ι} {m : ι → ℝ}, v = ∑ a ∈ d, m a • ρ a → v = ∑ a ∈ d.filter (fun a => a ∈ G ∨ m a ≠ 0), m a • ρ a := fun {d m} hm => by
    rw [hm]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun a h1 h2 => ?_).symm
    have : m a = 0 := by by_contra h3; exact h2 (mem_filter.2 ⟨h1, Or.inr h3⟩)
    rw [this, zero_smul]
  obtain ⟨h1, h2⟩ := star_unique hF (hF.1.2 c hc _ (Finset.filter_subset (fun a => a ∈ G ∨ l a ≠ 0) _)) (hF.1.2 c' hc' _ (Finset.filter_subset (fun a => a ∈ G ∨ l' a ≠ 0) _))
    (fun a h => mem_filter.2 ⟨hGc h, Or.inl h⟩) (fun a h => mem_filter.2 ⟨hGc' h, Or.inl h⟩) (key h) (key h')
    (fun a h1 h2 => lt_of_le_of_ne (hn a (mem_filter.1 h1).1 h2) ((mem_filter.1 h1).2.resolve_left h2))
    (fun a h1 h2 => lt_of_le_of_ne (hn' a (mem_filter.1 h1).1 h2) ((mem_filter.1 h1).2.resolve_left h2))
  have h3 : a ∈ c.filter fun a => a ∈ G ∨ l a ≠ 0 := mem_filter.2 ⟨ha, Or.inr hp.ne'⟩
  refine ⟨?_, by rw [← h2 a h3]; exact hp⟩
  rw [h1] at h3; exact (mem_filter.1 h3).1

end Star

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "gf" => F16.CoxeterMatrix.geometricForm

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem kval (hM : IsIrreducible M) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {a : V} (ha : a ∈ aPos cs) : (k a).val = levIdx χ a := by
  have hn := (HXT41.levIdx_spec cs hM χ ha).1
  rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk a ha]
  unfold HXT41.kDec
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem fan_cosets (hM : IsIrreducible M) {ω : B → V} (hω : IsFundamentalWeights M ω) {k : V → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {H : Set (ℕ × W)} {L : Submodule ℝ V} (hE : rowFix χ H = L.prod L) {x : V} (hxL : x ∈ L)
    (hgen : ∀ β ∈ roots cs, gf M β x = 0 → ∀ y ∈ L, gf M β y = 0) {v : V × V} (hvE : v ∈ L.prod L)
    (hv : ∀ β ∈ roots cs, gf M β x ≠ 0 →
      gf M β (v.1 + x) ^ 2 + gf M β v.2 ^ 2 < (Real.sin (Real.pi / (2 * ((χ.order + 2 : ℕ) : ℝ))) * gf M β x) ^ 2) :
    let F := {G // ColourFacet (rowFan cs χ ω k H) false G}
    let P : F → F → Prop := fun G G' => Park χ k (rowFan cs χ ω k H) v G.1 G'.1
    (∀ G G' : F, Relation.TransGen P G G' → Relation.TransGen P G' G → ∀ g g', IsLift χ G.1 g → IsLift χ G'.1 g' → ∀ z ∈ L, ρ cs (g' * g⁻¹) z = z) ∧
      ∀ σ : Equiv.Perm F, (∀ G, P G (σ G)) → ∀ G g g', IsLift χ G.1 g → IsLift χ (σ G).1 g' → ∀ z ∈ L, ρ cs (g' * g⁻¹) z = z := by
  classical
  intro F P
  have hF := fanRow cs χ hM hω hk H
  have hXi := fanXi cs χ hM hω hk
  have : Finite F := Finite.of_injective (fun G : F => (⟨G.1, G.2.1⟩ : rowFan cs χ ω k H)) fun a b h => Subtype.ext (congrArg (fun z : rowFan cs χ ω k H => z.1) h)
  have hst := fun G : F => star_exists hF G.2.1 (v := v) (by rw [hE]; exact hvE)
  choose c hc hGc l hl hneg using hst
  have hU := fun G : F => (mem_orbitS.1 (hc G)).2
  have hsub := fun G : F => (mem_orbitS.1 (hc G)).1
  have hfac := fun G : F => xi_sub cs χ (hU G)
  choose C C' hC hC' g r hs hlab using hfac
  let U : F → Finset (XiVtx B) := fun G => (c G).biUnion AtomOf.val
  let X : Finset (XiVtx B) := (Xi cs χ ω k).biUnion id
  have hUX : ∀ G, U G ⊆ X := fun G a ha => Finset.mem_biUnion.2 ⟨U G, hU G, ha⟩
  let e : ℝ := 0
  let y : F → X → V := fun G a => if a.1 ∈ U G then ρ cs (g G * χ.prod false)⁻¹ a.1.vtx.pt else 0
  let q : F → X → ℕ := fun G a => if a.1 ∈ U G then levIdx χ a.1.vtx.root + (if a.1.half then 1 else 0) else 0
  let m : F → X → ℝ := fun G a => if a.1 ∈ U G then -cf (c G) (l G) a.1 else 0
  have haP : ∀ G, ∀ a ∈ U G, a.vtx.root ∈ aPos cs := fun G a ha => ((F44.Vert.mem_verts_cpf cs χ _).mp (F74.Def.mem_verts_of_mem_Xi cs χ ω k (hU G) ha)).1
  have hang : ∀ G, ∀ a : X, a.1 ∈ U G → xiAngle χ k a.1 = q G a * (Real.pi / ((χ.order + 2 : ℕ) : ℝ)) := fun G a ha => by
    simp only [xiAngle, q, ite_eq_left ha, kval cs χ hM hk (haP G _ ha)]
    push_cast
    split_ifs <;> push_cast <;> ring
  have hback : ∀ G, ∀ a : X, a.1 ∈ U G → ρ cs (g G * χ.prod false) (y G a) = a.1.vtx.pt := fun G a ha => by
    simp only [y, ite_eq_left ha]; exact F16.Glue.geometricRepresentation_apply_inv_apply cs _ _
  have hq : ∀ G a, q G a ≤ χ.order + 2 := fun G a => by
    simp only [q]
    split_ifs with h1 h2
    · have := (HXT41.levIdx_spec cs hM χ (haP G _ h1)).1; omega
    · have := (HXT41.levIdx_spec cs hM χ (haP G _ h1)).1; omega
    · omega
  have hsum : ∀ (G : F) (f : XiVtx B → V), ∑ a : X, (if a.1 ∈ U G then f a.1 else 0) = ∑ a ∈ U G, f a := fun G f => by
    rw [X.sum_coe_sort fun a => if a ∈ U G then f a else 0, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hUX G)]
  have hexp : ∀ G, v = ∑ a ∈ U G, cf (c G) (l G) a • xiRay χ k a := fun G => (hl G).trans (sum_cf (disj hXi.1 (hsub G)) (l G) _)
  have e1 : ∀ G, -v.1 = ∑ a, (m G a * Real.cos (q G a * (Real.pi / ((χ.order + 2 : ℕ) : ℝ)))) • ρ cs (g G * χ.prod false) (y G a) := fun G => by
    have h1 : -v.1 = ∑ a ∈ U G, -((cf (c G) (l G) a * Real.cos (xiAngle χ k a)) • a.vtx.pt) := by
      rw [Finset.sum_neg_distrib]
      conv_lhs => rw [hexp G, Prod.fst_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [Prod.smul_fst, mul_smul]; rfl
    rw [h1, ← hsum G]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.1 ∈ U G
    · rw [hback G a ha, ← hang G a ha]; simp only [m, ite_eq_left ha, neg_mul, neg_smul]
    · simp only [m, ite_eq_right ha, zero_mul, zero_smul]
  have e2 : ∀ G, -v.2 = ∑ a, (m G a * Real.sin (q G a * (Real.pi / ((χ.order + 2 : ℕ) : ℝ)))) • ρ cs (g G * χ.prod false) (y G a) := fun G => by
    have h1 : -v.2 = ∑ a ∈ U G, -((cf (c G) (l G) a * Real.sin (xiAngle χ k a)) • a.vtx.pt) := by
      rw [Finset.sum_neg_distrib]
      conv_lhs => rw [hexp G, Prod.snd_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [Prod.smul_snd, mul_smul]; rfl
    rw [h1, ← hsum G]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.1 ∈ U G
    · rw [hback G a ha, ← hang G a ha]; simp only [m, ite_eq_left ha, neg_mul, neg_smul]
    · simp only [m, ite_eq_right ha, zero_mul, zero_smul]
  -- the lifts
  have hliftG : ∀ G : F, ∀ A ∈ G.1, ∀ w ∈ A.val, w.vtx.pt = ρ cs (g G) (xv χ w.vtx.root) := fun G A hA w hw =>
    ((hlab G w (Finset.mem_biUnion.2 ⟨A, hGc G hA, hw⟩)).1 (G.2.2.1 A hA w hw)).2
  have hlift : ∀ G : F, IsLift χ G.1 (g G) := fun G => ⟨C G, hC G, fun A hA w hw =>
    (hlab G w (Finset.mem_biUnion.2 ⟨A, hGc G hA, hw⟩)).1 (G.2.2.1 A hA w hw)⟩
  -- (ii) the coincidence of the parking vertices
  have hu : ∀ G G', P G G' → ∀ a, m G a < 0 → ρ cs ((g G * χ.prod false)⁻¹ * (g G' * χ.prod false)) (y G a) = y G a := by
    rintro G G' ⟨c', hc', hGc', l', hl', hneg', hpos'⟩ a ha
    have haU : a.1 ∈ U G := by by_contra h; simp only [m, ite_eq_right h] at ha; exact lt_irrefl _ ha
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 haU
    simp only [m, ite_eq_left haU, cf_eq (disj hXi.1 (hsub G)) (l G) hA haA] at ha
    have hlA : 0 < l G A := by linarith
    obtain ⟨h1, h2⟩ := pos_unique hF (hc G) hc' (hGc G) hGc' (hl G) hl' (hneg G) hneg' hA hlA
    have hAG' := hpos' A h1 h2
    have hAG : A ∈ G.1 := by by_contra h; linarith [hneg G A hA h]
    have p1 := hliftG G A hAG a.1 haA
    have p2 := hliftG G' A hAG' a.1 haA
    have h3 : y G a = ρ cs (χ.prod false)⁻¹ (xv χ a.1.vtx.root) := by
      simp only [y, ite_eq_left haU]
      rw [mul_inv_rev, F16.Glue.geometricRepresentation_mul_apply, p1, F16.Glue.geometricRepresentation_inv_apply_apply]
    have h4 : ρ cs (g G' * χ.prod false) (y G a) = a.1.vtx.pt := by
      rw [h3, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply, ← p2]
    rw [F16.Glue.geometricRepresentation_mul_apply, h4]
    simp only [y, ite_eq_left haU]
  -- (iii) the sign cut
  have h6 : ∀ G, ∀ β ∈ positiveRoots cs, (∀ a, m G a < 0 → gf M β (y G a) = 0) →
      ∃ r < χ.order + 2, ∀ a, (q G a ≤ r → 0 ≤ gf M β (y G a)) ∧ (r < q G a → gf M β (y G a) ≤ 0) := by
    intro G β hβ _
    obtain ⟨s, hs1, hr1, hr2⟩ := cluster_cut cs χ hM hω hk (hC G) (g G) hβ
    refine ⟨s, hs1, fun a => ?_⟩
    by_cases ha : a.1 ∈ U G
    · have h1 : gf M β (y G a) = gf M (ρ cs (g G * χ.prod false) β) a.1.vtx.pt := by
        rw [← hback G a ha, F16.Glue.geometricForm_geometricRepresentation]
      rw [h1]
      simp only [q, ite_eq_left ha]
      cases hb : a.1.half with
      | false =>
        obtain ⟨h2, h3⟩ := (hlab G a.1 ha).1 hb
        have := hr1 _ h2
        rw [← h3] at this
        simpa using this
      | true =>
        obtain ⟨h2, h3⟩ := (hlab G a.1 ha).2 hb
        have := hr2 a.1.vtx (F74.Def.mem_verts_of_mem_Xi cs χ ω k (hU G) ha) fun b hbC => by
          have h4 := (F74.Act.mixedAdj_act cs χ ω k (g G) _ _).mpr (hs G b hbC _ h2)
          simp only [act] at h4
          rw [← F16.Glue.geometricRepresentation_mul_apply, ← h3] at h4
          exact h4
        simpa using this
    · simp only [y, ite_eq_right ha, map_zero, le_refl, implies_true, and_self]
  have hmain := MSL.lift_cosets_cut cs hxL hgen (N := χ.order + 2) (v₁ := v.1) (v₂ := v.2) hv P (fun G => g G * χ.prod false) y q m hq e1 e2 hu h6
  have hconj : ∀ G G' : F, g G' * χ.prod false * (g G * χ.prod false)⁻¹ = g G' * (g G)⁻¹ := fun G G' => by group
  have hall : ∀ G G' : F, (∀ z ∈ L, ρ cs (g G' * χ.prod false * (g G * χ.prod false)⁻¹) z = z) → ∀ g₁ g₂, IsLift χ G.1 g₁ → IsLift χ G'.1 g₂ → ∀ z ∈ L, ρ cs (g₂ * g₁⁻¹) z = z := by
    intro G G' h g₁ g₂ h₁ h₂ z hz
    rw [hconj] at h
    have a1 := (lift_coset cs χ hM hω hk hE G.2 h₁ (g G)).1 (hlift G) z hz
    have a2 := (lift_coset cs χ hM hω hk hE G'.2 (hlift G') g₂).1 h₂ z hz
    have e3 : g₂ * g₁⁻¹ = (g₂ * (g G')⁻¹) * ((g G' * (g G)⁻¹) * (g G * g₁⁻¹)) := by group
    rw [e3, F16.Glue.geometricRepresentation_mul_apply cs (g₂ * (g G')⁻¹), F16.Glue.geometricRepresentation_mul_apply cs (g G' * (g G)⁻¹), a1, h z hz, a2]
  exact ⟨fun G G' h1 h2 g₁ g₂ h₁ h₂ => hall G G' (hmain.1 G G' h1 h2) g₁ g₂ h₁ h₂, fun σ hσ G g₁ g₂ h₁ h₂ => hall G (σ G) (hmain.2 σ hσ G) g₁ g₂ h₁ h₂⟩

/-- the row `(0, w)`: the fixed space is `L ⊗ ℂ` for `L = ker (w - 1)` -/
theorem rowFix_one (w : W) : rowFix χ {((0 : ℕ), w)} = (LinearMap.ker (ρ cs w - 1)).prod (LinearMap.ker (ρ cs w - 1)) := by
  ext z
  rw [mem_rowFix', Submodule.mem_prod]
  simp [rowL, rotL_apply, sub_eq_zero, Prod.ext_iff]

/-- the rows `(j, w)` with `2 j = h + 2`: the fixed space is `L ⊗ ℂ` for `L = ker (w + 1)` -/
theorem rowFix_neg (w : W) {j : ℕ} (hj : 2 * j = χ.order + 2) : rowFix χ {(j, w)} = (LinearMap.ker (ρ cs w + 1)).prod (LinearMap.ker (ρ cs w + 1)) := by
  have h1 : 2 * Real.pi * (j : ℝ) / ((χ.order : ℝ) + 2) = Real.pi := by
    have h2 : (2 : ℝ) * j = χ.order + 2 := by exact_mod_cast hj
    have h3 : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
    rw [div_eq_iff h3, ← h2]; ring
  ext z
  rw [mem_rowFix', Submodule.mem_prod]
  simp [rowL, rotL_apply, h1, Prod.ext_iff, neg_eq_iff_add_eq_zero, add_eq_zero_iff_eq_neg]

end SGC

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **The sign cut, the common span and Theorem 3 for the fan.** -/
theorem SIGNCUT.unitProof_SIGNCUT : SIGNCUT.UNIT_SIGNCUT := by
  intro B W _ _ M _ _ cs χ hM ω hω k hk
  refine ⟨fun C hC g β hβ => SGC.cluster_cut cs χ hM hω hk hC g hβ, fun H G hG v hv => ?_, fun H L hE => ⟨fun b G hG => ?_, ?_, fun x hx hgen v hv hb => ?_⟩, fun w => ⟨SGC.rowFix_one cs χ w, fun j hj => SGC.rowFix_neg cs χ w hj⟩⟩
  · have hF := SGC.fanRow cs χ hM hω hk H
    refine ⟨SGC.star_exists hF hG hv, fun c hc c' hc' h1 h2 l l' e e' n n' A hA hp => SGC.pos_unique hF hc hc' h1 h2 e e' n n' hA hp, fun hgen => ?_⟩
    obtain ⟨c, hc, h1, l, e, h0, hn⟩ := SGC.star_generic hF hG hv hgen
    refine ⟨c, ⟨hc, h1, l, e, h0, hn⟩, ?_⟩
    rintro c' ⟨hc', h1', l', e', -, hn'⟩
    exact (SGC.star_unique hF (Finset.mem_filter.1 hc').1 (Finset.mem_filter.1 hc).1 h1' h1 e' e hn' hn).1
  · exact ⟨(SGC.facet_span cs χ hM hω hk hE hG).1, SGC.lift_exists cs χ hM hω hk hG.1 hG.2.1, SGC.common_span cs χ hM hω hk hE hG, fun g hg g' => SGC.lift_coset cs χ hM hω hk hE hG hg g'⟩
  · obtain ⟨x, hx, h⟩ := MSL.exists_generic cs (L : Set (B →₀ ℝ))
    rw [Submodule.span_eq] at hx
    exact ⟨x, hx, h⟩
  · exact SGC.fan_cosets cs χ hM hω hk hE hx hgen hv hb
