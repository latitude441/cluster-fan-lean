/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fliso3
public import Library.Steps.Viii10b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Topology Filter
open scoped Manifold ContDiff

namespace FLISO6
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP FLISO3
open CLMAXI (IsFrame IsRealForm rv)
open FANCHAR (Lists lft time)

section Statements
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `z_C(φ, ψ) = q̄_C(ψ) + i q_C(φ)` on `T × T`; `K` are the numbers `K_ab` of the cluster `C` with the list `c` -/
noncomputable def zz {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : B → B →₀ ℝ) (K : B → Lbl cs → ℝ) (z : TT χ × TT χ) : B → ℂ :=
  fun i => (qbar K z.2.1 i : ℂ) + (q χ c z.1.1 i : ℂ) * Complex.I

/-- Theorem VI.42 -/
def S_cover (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  2 ≤ Fintype.card B → ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R → ∀ G : CS χ → Orb cs, FlatZ cs χ R Set.univ G → IsCoveringMap G ∧ Function.Surjective G

/-- Lemma 10.4, with the matrices `B^C`, for each exchange graph `A` that belongs to `W` -/
def S_atlas (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) →
    ∃ T : TT χ ≃ₜ A.X, (∀ (φ : TT χ) (i : B), (T φ).1 s₀ (o₀ i) = q χ O φ.1 i) ∧
      (∀ φ ψ : TT χ, (T φ, T ψ) ∈ A.S ↔ ∃ c, Lists χ c ∧ ∀ i, 0 < q χ c ψ.1 i ∨ q χ c ψ.1 i = 0 ∧ 0 < q χ c φ.1 i) ∧
      (∀ s : A.V, ∃ (c : B → B →₀ ℝ) (o : B ≃ A.I s), Lists χ c ∧ (∀ X, VIII10B.IsExMat χ c X → ∀ i j, A.v s (o i) (o j) = X i j) ∧ ∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) ∧
      (∀ c, Lists χ c → ∃ (s : A.V) (o : B ≃ A.I s), (∀ X, VIII10B.IsExMat χ c X → ∀ i j, A.v s (o i) (o j) = X i j) ∧ ∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) ∧
      ∀ (s : A.V) (c : B → B →₀ ℝ) (o : B ≃ A.I s), Lists χ c → (∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) → ∀ X, VIII10B.IsExMat χ c X → ∀ i j, A.v s (o i) (o j) = X i j

/-- the text of Section VI.17 on `z_C`, on the whole space `T × T` -/
def S_zC (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (c : B → B →₀ ℝ) (hc : Lists χ c) (K : B → Lbl cs → ℝ), IsK χ c K →
    (∀ (z : TT χ × TT χ) (i : B), zz χ c K z i = Complex.I * starRingEnd ℂ (wC χ c K z i)) ∧
    IsHomeomorph (zz χ c K) ∧
    (∀ (β : Finset B) (s : CS χ), zS χ (⟨c, hc⟩, β) s = zz χ c K s.1) ∧
    (∀ (β : Finset B) (c' : B → B →₀ ℝ) (hc' : Lists χ c') (β' : Finset B) (K' : B → Lbl cs → ℝ), IsK χ c' K' → ∀ z ∈ UA χ hc β ∩ UA χ hc' β', ∃ N : Matrix B B ℝ, IsUnit N ∧
      ∀ᶠ z' in 𝓝 z, wC χ c' K' z' = (N.map ((↑) : ℝ → ℂ)).mulVec (wC χ c K z') ∧ zz χ c' K' z' = (N.map ((↑) : ℝ → ℂ)).mulVec (zz χ c K z')) ∧
    zz χ c K '' UA χ hc Finset.univ = {w | ∀ i, 0 < (w i).re} ∧
    (∀ z : TT χ × TT χ, z ∈ UA χ hc Finset.univ ↔ ∀ b : Lbl cs, z.2.1 b ≠ 0 ↔ ∃ i, c i = b.1) ∧
    ∀ z : TT χ × TT χ, z ∈ UA χ hc ∅ ↔ ∀ b : Lbl cs, z.1.1 b ≠ 0 ↔ ∃ i, c i = b.1

/-- the text of Section VI.17 on flat maps, and the last sentence of Section VI.21 -/
def S_flatmap (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : Prop :=
  ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealForm cs χ R →
    (∀ (e : Reg cs) (f : (B → ℂ) → B → ℂ), IsFrame cs χ f e → (∀ i, (fun z => f z i) ∈ R e) → ∀ N : Matrix B B ℝ, IsUnit N →
      IsFrame cs χ (fun z => (N.map ((↑) : ℝ → ℂ)).mulVec (f z)) e ∧ ∀ i, (fun z => (N.map ((↑) : ℝ → ℂ)).mulVec (f z) i) ∈ R e) ∧
    (∀ (P : Set (CS χ)) (G : CS χ → Orb cs), IsOpen P → ContinuousOn G P → (∀ s ∈ P, ∃ α : CLHALF.Idx χ, s.1 ∈ Ut χ α ∧ ∃ e f, Fr cs χ (zS χ α) G s e f ∧ ∀ i, (fun z => f z i) ∈ R e) → FlatZ cs χ R P G) ∧
    ∀ (P : Set (CS χ)) (G : CS χ → Orb cs), FlatZ cs χ R P G →
      (∀ s ∈ P, ∀ α : CLHALF.Idx χ, s.1 ∈ Ut χ α → ∀ e f, Fr cs χ (zS χ α) G s e f → ∃ X : CS χ → Reg cs, ContinuousAt X s ∧ X s = e ∧ ∀ᶠ s' in 𝓝 s, G s' = oc cs (X s') ∧ f (vc cs (X s').1) = zS χ α s') ∧
      IsLocalHomeomorphOn G P ∧
      ∃ κ : Orb cs ≃ₜ Orb cs, (∀ e : Reg cs, ∃ e' : Reg cs, (∀ i, vc cs e'.1 i = starRingEnd ℂ (vc cs e.1 i)) ∧ κ (oc cs e) = oc cs e') ∧
        (letI := CLMFD.sCharted χ hM
         ContMDiffOn 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (fun s => κ (G s)) P)

/-- Lemma VI.36 -/
def S_W (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (c d : B → B →₀ ℝ) (hc : Lists χ c), Lists χ d → ∀ β : Finset B, (∀ i ∈ β, ∃ j, d j = c i) → ∀ φ : TT χ, (∀ i, i ∉ β → 0 ≤ q χ c φ.1 i) →
    ∀ G, IsG χ d G → ∀ j, q χ d φ.1 j = ∑ i, G j (lab hc i) * q χ c φ.1 i

/-- the text at formula (10.9): the places of the other colouring -/
def S_places (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (b : Lbl cs) (m : ℤ), time (QGFan.op χ) b.1 (-m - 1) = -1 - time χ b.1 m ∧
    F16.CoxeterSystem.geometricRepresentation cs ((QGFan.op χ).prod false) (lft (QGFan.op χ) (-m - 1) b.1) = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m b.1)) ∧
  (∀ F F' : ℤ → W, F 0 = 1 → (∀ t, F (t + 1) = F t * χ.prod (decide (Odd t))) → F' 0 = 1 → (∀ t, F' (t + 1) = F' t * (QGFan.op χ).prod (decide (Odd t))) →
    ∀ (t : ℤ) (i : B), χ.colour i = decide (Odd t) → (QGFan.op χ).colour i = decide (Odd (-1 - t)) ∧
      F16.CoxeterSystem.geometricRepresentation cs (F' (-1 - t)) (simpleRoot i) = -F16.CoxeterSystem.geometricRepresentation cs (F t) (simpleRoot i) ∧
      ∀ (b : Lbl cs) (m : ℤ), time χ b.1 m = t → F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m b.1) = F16.CoxeterSystem.geometricRepresentation cs (F t) (simpleRoot i) →
        time (QGFan.op χ) b.1 (-m - 1) = -1 - t ∧
          F16.CoxeterSystem.geometricRepresentation cs ((QGFan.op χ).prod false) (lft (QGFan.op χ) (-m - 1) b.1) = F16.CoxeterSystem.geometricRepresentation cs (F' (-1 - t)) (simpleRoot i)) ∧
  (∀ t s : ℤ, t - 1 ≤ s ∧ s ≤ t + χ.order ↔ (-1 - t) - (QGFan.op χ).order ≤ -1 - s ∧ -1 - s ≤ (-1 - t) + 1) ∧
  (∀ c : B → B →₀ ℝ, Lists (QGFan.op χ) c ↔ Lists χ c) ∧ TT (QGFan.op χ) = TT χ

/-- Remark 10.12: the matrix `(K_ad)` is the inverse of `G^{DC}`, and `q̄_C(ψ)` for `supp ψ ⊆ D` -/
def S_inverse (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (c d : B → B →₀ ℝ) (hc : Lists χ c) (hd : Lists χ d) (K G : B → Lbl cs → ℝ), IsK χ c K → IsG χ d G →
    (Matrix.of fun j i => G j (lab hc i)) * (Matrix.of fun i j => K i (lab hd j)) = 1 ∧ (Matrix.of fun i j => K i (lab hd j)) * (Matrix.of fun j i => G j (lab hc i)) = 1 ∧
    ∀ ψ : TT χ, (∀ b : Lbl cs, ψ.1 b ≠ 0 → ∃ j, d j = b.1) → (∀ i, qbar K ψ.1 i = ∑ j, K i (lab hd j) * ψ.1 (lab hd j)) ∧ ∀ j, ψ.1 (lab hd j) = ∑ i, G j (lab hc i) * qbar K ψ.1 i

/-- Lemma 10.1, formula (10.4): -/
def S_exmat (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ c, Lists χ c → ∀ X, VIII10B.IsExMat χ c X ↔ ∀ x e, X x e = exB χ c x e

/-- Section 10.5: the charts of `V_ℂ^reg / W` -/
def S_charts6 (cs : CoxeterSystem M W) : Prop :=
  ∀ k ∈ atlas (B → ℂ) (Orb cs), ∀ u ∈ k.source, ∃ e, oc cs e = u ∧ ∀ᶠ e' in 𝓝 e, oc cs e' ∈ k.source ∧ k (oc cs e') = vc cs e'.1

/-- Section VI.17: the continued germ -/
def S_germ (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ m : unitInterval → CS χ, Continuous m → ∀ α : CLHALF.Idx χ, (m 0).1 ∈ Ut χ α →
    (∃ z, ContZ χ m z ∧ z 0 =ᶠ[𝓝 (m 0)] zS χ α) ∧
    ∀ z z', ContZ χ m z → ContZ χ m z' → z 0 =ᶠ[𝓝 (m 0)] zS χ α → z' 0 =ᶠ[𝓝 (m 0)] zS χ α → ∀ r, z r =ᶠ[𝓝 (m r)] z' r

/-- Remark 10.12: for a cluster `C` as in the definition of `S_W` and `A = supp ψ`: `A ⊆ C` and `(φ, ψ) ∈ U(C, A)` -/
def S_supp (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (z : TT χ × TT χ) (c : B → B →₀ ℝ) (hc : Lists χ c), (∀ i, ((q χ c z.1.1 i : ℂ) + (q χ c z.2.1 i : ℂ) * Complex.I) ∈ Hhalf) →
    (∀ b : Lbl cs, z.2.1 b ≠ 0 → ∃ i, c i = b.1) ∧ ∀ β : Finset B, (∀ i, i ∈ β ↔ z.2.1 (lab hc i) ≠ 0) → z ∈ UA χ hc β

/-- Section 10.5: the set `U(σ, τ)` of Bridgeland and Ruddat for `σ = X_s`, `τ = X_{s,J}` is `U(s, J)` -/
def S_domains (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (A : TropAtlas) (s₀ : A.V) (o₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (o₀ i) (o₀ j) = v0 χ i j) →
    ∀ (s : A.V) (J : Set (A.I s)), BRCHART.U A (BRCHART.sig A s) (XF A s J) = UJ A s J

/-- Section 10.5: the example in type `A_2` with `I_0 = {i}`, `C = {0, 1}`, `ψ = 1` at the label `2` -/
def S_example (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i j : B, (∀ k, k = i ∨ k = j) → M i j = 3 → χ.colour i = false → χ.colour j = true →
    ∃ (c : B → B →₀ ℝ) (b : Lbl cs), Lists χ c ∧ time χ (c i) 0 = 0 ∧ time χ (c j) 0 = 1 ∧ time χ b.1 0 = 2 ∧
      ∃ ψ : TT χ, (∀ b', ψ.1 b' = if b' = b then 1 else 0) ∧ q χ c ψ.1 i = -1 ∧ q χ c ψ.1 j = 1 ∧ ∀ K, IsK χ c K → qbar K ψ.1 i = -1 ∧ qbar K ψ.1 j = 0

/-- formula (1.1), formula (10.9): the numbers `G_ab` and `K_ab` exist and are unique -/
def S_numbers (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ c, Lists χ c → (∃! G, IsG χ c G) ∧ ∃! K, IsK χ c K

end Statements

def UNIT_FLISO6 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs),
    S_cover cs χ ∧ S_atlas cs χ ∧ S_zC cs χ ∧ S_flatmap cs hM χ ∧ S_W cs χ ∧ S_places cs χ ∧ S_inverse cs χ ∧ S_exmat cs χ ∧ S_charts6 cs ∧ S_germ cs χ ∧ S_supp cs χ ∧ S_domains cs χ ∧ S_example cs χ ∧ S_numbers cs χ

end FLISO6

namespace FLISO6
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP FLISO3
open CLMAXI (IsFrame IsRealForm rv rv_emb frame_inv frame_an ev_iff)
open FANCHAR (Lists lft time)

section Proofs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem cover (hM : IsIrreducible M) (χ : Bicolouring cs) : S_cover cs χ := fun h2 R hR G hG => by
  obtain ⟨h1, h3⟩ := (flatZ_iff hM hR G).1 hG
  have h4 := CLCOVER.cover hM h2 (cR_form hR) h1 h3
  have h5 : G = cjH ∘ fun s => cjO (G s) := funext fun s => (cjO_cjO _).symm
  have h6 : IsCoveringMap G := by rw [h5]; exact h4.homeomorph_comp cjH
  exact ⟨h6, CLCOVER.cover_surj hM χ h6⟩

/-! ### Lemma 10.4 -/

theorem trop_q (φ : TT χ) (a : B → B →₀ ℝ) : Q cs χ a (VIII10A.ofF cs φ.1) = q χ a φ.1 := Q_ofF cs χ a φ.1

/-- the chart determines the list -/
theorem list_uniq (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} (hc : Lists χ c) (hc' : Lists χ c') (h : ∀ (φ : TT χ) i, q χ c φ.1 i = q χ c' φ.1 i) : c = c' := by
  funext i
  obtain ⟨φ, hφ⟩ := (homeo cs χ hM hc).bijective.surjective (Pi.single i 1)
  have h0 : q χ c φ.1 = Pi.single i 1 := hφ
  have n0 : ∀ j, 0 ≤ q χ c φ.1 j := fun j => by
    rw [h0]; by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]; exact zero_le_one
    · rw [Pi.single_eq_of_ne hj]
  have h1 := cone_of_nonneg cs χ hM hc n0
  have h2 := cone_of_nonneg cs χ hM hc' (φ := φ) fun j => by rw [← h]; exact n0 j
  have h3 := q_own cs χ hM hc h1
  have h4 := q_own cs χ hM hc' h2
  have h5 : φ.1 (lab hc' i) ≠ 0 := by
    rw [← congrFun h4 i, ← h, h0, Pi.single_eq_same]; exact one_ne_zero
  obtain ⟨j, hj⟩ := h1.2 _ h5
  have h6 : lab hc' i = lab hc j := Subtype.ext hj.symm
  have h7 : j = i := by
    by_contra hne
    apply h5
    rw [h6, ← congrFun h3 j, h0, Pi.single_eq_of_ne hne]
  rw [h7] at hj
  exact hj

theorem atlas6 (hM : IsIrreducible M) (χ : Bicolouring cs) : S_atlas cs χ := fun A s₀ o₀ he => by
  obtain ⟨-, ⟨Ψ, -, -, -, h5⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  obtain ⟨T, hT, -⟩ := h5 A s₀ o₀ he
  have hG := BRCHART.good_of cs χ T hM he hT
  have hS : ∀ z, z ∈ CS χ ↔ (T.prodCongr T) z ∈ A.S := HOLALL.theta_S hM he hT
  have h0 : ∀ (φ : TT χ) (i : B), (T φ).1 s₀ (o₀ i) = q χ O φ.1 i := fun φ i => hT _ ((isG_GG cs χ hM (lists_O cs χ)).2 rfl) φ i
  have hm : ∀ (s : A.V) (c : B → B →₀ ℝ) (o : B ≃ A.I s), Lists χ c → (∀ (φ : TT χ) (i : B), (T φ).1 s (o i) = q χ c φ.1 i) → ∀ X, VIII10B.IsExMat χ c X → ∀ i j, A.v s (o i) (o j) = X i j := fun s c o hc h X hX i j => by
    obtain ⟨v, f, p, hr, hv, h2⟩ := vertex_reach A o₀ he s
    obtain ⟨a, ha, h3, h4⟩ := reach_list cs χ hM hr
    have h6 : ∀ (φ : TT χ) (i : B), (T φ).1 s (p i) = q χ a φ.1 i := fun φ i => by
      obtain ⟨d, hd, hφd⟩ := TT_list cs χ φ.2
      rw [(T φ).2 s₀ s, h2, show (fun i => (T φ).1 s₀ (o₀ i)) = Q cs χ O (VIII10A.ofF cs φ.1) from funext fun i => by rw [h0, trop_q], h4 _ (trop_ofF cs χ hd hφd), trop_q]
    have h7 : c = a ∘ (o.trans p.symm) := list_uniq hM hc (lists_perm cs χ ha _) fun φ i => by
      rw [← h, ← trop_q φ (a ∘ _), Q_perm cs χ hM ha, trop_q, ← h6]
      simp
    rw [(VIII10B.exMat_iff cs χ hM hc X).1 hX, h7]
    show _ = L73W.clExch cs χ (a ∘ (o.trans p.symm)) j i
    rw [VIII10B.clExch_perm, ← h3, ← hv]
    simp
  refine ⟨T, h0, fun φ ψ => ?_, fun s => ?_, fun c hc => ?_, hm⟩
  · refine (hS (φ, ψ)).symm.trans (exists_congr fun c => and_congr_right fun _ => forall_congr' fun i => ?_)
    exact mem_Hhalf _ _
  · obtain ⟨o⟩ := hG.num s
    obtain ⟨c, h⟩ := hG.list s o
    exact ⟨c, o, h.1, hm s c o h.1 h.2, h.2⟩
  · obtain ⟨s, o, h⟩ := hG.vert c hc
    exact ⟨s, o, hm s c o hc h.2, h.2⟩

/-! ### the chart `z_C` on `T × T` -/

theorem zz_ib (c : B → B →₀ ℝ) (K : B → Lbl cs → ℝ) (z : TT χ × TT χ) : zz χ c K z = ib (wC χ c K z) := funext fun i => by
  rw [ib_apply]
  show _ = Complex.I * starRingEnd ℂ ((q χ c z.1.1 i : ℂ) + (qbar K z.2.1 i : ℂ) * Complex.I)
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  unfold zz; linear_combination (qbar K z.2.1 i : ℂ) * Complex.I_mul_I

theorem supp_phi (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) (φ : TT χ) : (∀ i, 0 < q χ c φ.1 i) ↔ ∀ b : Lbl cs, φ.1 b ≠ 0 ↔ ∃ i, c i = b.1 := by
  constructor
  · intro h b
    have h1 := cone_of_nonneg cs χ hM hc fun i => (h i).le
    refine ⟨h1.2 b, fun ⟨i, hi⟩ => ?_⟩
    rw [show b = lab hc i from Subtype.ext hi.symm, ← congrFun (q_own cs χ hM hc h1) i]
    exact (h i).ne'
  · intro h i
    have h1 : φ.1 ∈ TTD χ c := ⟨φ.2, fun b hb => (h b).1 hb⟩
    rw [congrFun (q_own cs χ hM hc h1) i]
    exact lt_of_le_of_ne (φ.2.1 _) (Ne.symm ((h _).2 ⟨i, rfl⟩))

theorem all_iff (hM : IsIrreducible M) {c : B → B →₀ ℝ} (hc : Lists χ c) (z : TT χ × TT χ) : z ∈ UA χ hc Finset.univ ↔ ∀ i, 0 < q χ c z.2.1 i :=
  (Set.ext_iff.1 (ONECLUSTER.tube_Ut cs χ hM hc) z).symm.trans (ONECLUSTER.mem_Tube cs χ)

theorem zC (hM : IsIrreducible M) (χ : Bicolouring cs) : S_zC cs χ := fun c hc K hK => by
  obtain ⟨⟨-, h1, -⟩, -, h3, h4⟩ := (stab_charts hM χ).2 c hc K hK
  have e0 : zz χ c K = ibH ∘ wC χ c K := funext fun z => zz_ib c K z
  have hh : IsHomeomorph (zz χ c K) := by rw [e0]; exact ibH.isHomeomorph.comp h1
  refine ⟨fun z i => congrFun (zz_ib c K z) i, hh, fun β s => ?_, fun β c' hc' β' K' hK' z hz => ?_, ?_, fun z => (all_iff hM hc z).trans (supp_phi hM hc z.2), fun z => ?_⟩
  · obtain rfl := (isK_GG hM hc K).1 hK; rfl
  · obtain ⟨N, hN, h5⟩ := h3 β c' hc' β' K' hK' z hz
    refine ⟨N, hN, h5.mono fun z' h6 => ⟨h6, ?_⟩⟩
    rw [zz_ib, zz_ib, h6]; exact ib_cM N _
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      have h5 := (all_iff hM hc z).1 hz
      have h6 := h4 z.2 (cone_of_nonneg cs χ hM hc fun i => (h5 i).le).2 i
      show 0 < ((qbar K z.2.1 i : ℂ) + (q χ c z.1.1 i : ℂ) * Complex.I).re
      have : ((qbar K z.2.1 i : ℂ) + (q χ c z.1.1 i : ℂ) * Complex.I).re = qbar K z.2.1 i := by simp
      rw [this, h6.1, ← h6.2]; exact h5 i
    · intro hw
      obtain ⟨z, hz⟩ := hh.surjective w
      refine ⟨z, ?_, hz⟩
      obtain rfl := (isK_GG hM hc K).1 hK
      refine mem_all hM hc fun i => ?_
      have : zT χ c z i = w i := congrFun hz i
      rw [this]; exact hw i
  · refine Iff.trans ⟨fun h i => h.2 i (Finset.notMem_empty i), fun h => ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => h i⟩⟩ (supp_phi hM hc z.1)

/-! ### flat maps -/

theorem lift_ex {c : CS χ → B → ℂ} {G : CS χ → Orb cs} {s : CS χ} {e : Reg cs} {f : (B → ℂ) → B → ℂ} (hc : ContinuousAt c s) (h : Fr cs χ c G s e f) (hG : ContinuousAt G s) {H : OpenPartialHomeomorph (B → ℂ) (B → ℂ)}
    (hH1 : vc cs e.1 ∈ H.source) (hH2 : ∀ z, H z = f z) : ∃ X : CS χ → Reg cs, ContinuousAt X s ∧ X s = e ∧ ∀ᶠ s' in 𝓝 s, G s' = oc cs (X s') ∧ c s' ∈ H.target ∧ rv cs (X s') = H.symm (c s') := by
  have : Nonempty (Reg cs) := ⟨e⟩
  let E := (rv_emb (cs := cs)).toOpenPartialHomeomorph (rv cs)
  have hE : ∀ e' : Reg cs, E.symm (rv cs e') = e' := fun e' => E.left_inv (show e' ∈ E.source by simp [E])
  have k1 : ∀ e' : Reg cs, vc cs e'.1 ∈ H.source → H.symm (f (vc cs e'.1)) = rv cs e' := fun e' h1 => by rw [← hH2]; exact H.left_inv h1
  have k2 : c s = f (vc cs e.1) := h.val
  have h1 := h.2.2
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h1
  refine ⟨fun s' => E.symm (H.symm (c s')), ?_, ?_, ?_⟩
  · have a1 : ContinuousAt H.symm (c s) := H.continuousAt_symm (by rw [k2, ← hH2]; exact H.map_source hH1)
    have a2 : ContinuousAt E.symm (H.symm (c s)) := E.continuousAt_symm (by rw [k2, k1 e hH1]; exact E.map_source (show e ∈ E.source by simp [E]))
    exact ContinuousAt.comp (g := E.symm) a2 (ContinuousAt.comp (g := H.symm) a1 hc)
  · show E.symm (H.symm (c s)) = e; rw [k2, k1 e hH1, hE]
  · filter_upwards [hp1, lift_near hG h.1 (hp2.and (ev_iff.2 (H.open_source.mem_nhds hH1)))] with s' a1 ⟨e', ⟨a2, a3⟩, a4⟩
    have a5 : c s' = f (vc cs e'.1) := hp a1 a2 a4
    have a6 : E.symm (H.symm (c s')) = e' := by rw [a5, k1 e' a3, hE]
    exact ⟨by rw [a6]; exact a4, by rw [a5, ← hH2]; exact H.map_source a3, by rw [a6, a5, k1 e' a3]⟩

theorem loc_homeo (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} {P : Set (CS χ)} {G : CS χ → Orb cs} (hG : FlatZ cs χ R P G) : IsLocalHomeomorphOn G P := by
  refine IsLocalHomeomorphOn.mk G P fun s hs => ?_
  obtain ⟨α, hα⟩ := (CS_iff cs χ hM s.1).1 s.2
  obtain ⟨e, f, hf, -⟩ := hG.2.2 s hs α hα
  obtain ⟨H, hH1, hH2⟩ := frame_inv hf.2.1
  obtain ⟨X, hX1, hX2, hX3⟩ := lift_ex (zS_open hM α).continuous.continuousAt hf (hG.cont hs) hH1 hH2
  have : Nonempty (Reg cs) := ⟨e⟩
  have : Nonempty (CS χ) := ⟨s⟩
  let E := (rv_emb (cs := cs)).toOpenPartialHomeomorph (rv cs)
  let Z := (zS_open hM α).toOpenPartialHomeomorph (zS χ α)
  have hlo : IsLocalHomeomorph (oc cs) := isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨Oe, hO1, hO2⟩ := hlo e
  have hE : ∀ e' : Reg cs, E.symm (rv cs e') = e' := fun e' => E.left_inv (show e' ∈ E.source by simp [E])
  have hEt : ∀ e' : Reg cs, rv cs e' ∈ E.target := fun e' => E.map_source (show e' ∈ E.source by simp [E])
  obtain ⟨V, hV, hVo, hsV⟩ := mem_nhds_iff.1 (hX3.and (hX1.eventually (by rw [hX2]; exact Oe.open_source.mem_nhds hO1)))
  refine ⟨(((Z.trans H.symm).trans E.symm).trans Oe).restrOpen V hVo, ?_, fun s' hs' => ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨?_, hsV⟩
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hV hsV
    have b1 : E.symm (H.symm (zS χ α s)) = X s := by rw [← a3, hE]
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨⟨⟨by simp [Z], a2⟩, ?_⟩, ?_⟩
    · show H.symm (zS χ α s) ∈ E.target
      rw [← a3]; exact hEt _
    · show E.symm (H.symm (zS χ α s)) ∈ Oe.source
      rw [b1]; exact a4
  · rw [OpenPartialHomeomorph.restrOpen_source] at hs'
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hV hs'.2
    show G s' = Oe (E.symm (H.symm (zS χ α s')))
    rw [← a3, hE, a1, hO2]

/-- a map with frames in the coordinates `w_C` is holomorphic -/
theorem hol_fr (hM : IsIrreducible M) {F : CS χ → Orb cs} {s : CS χ} {α : CLHALF.Idx χ} (hα : s.1 ∈ Ut χ α) {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : Fr cs χ (fun s : CS χ => wm χ α s.1) F s e g) (hF : ContinuousAt F s) :
    letI := CLMFD.sCharted χ hM; ContMDiffAt 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω F s := by
  let := CLMFD.sCharted χ hM
  have := CLMFD.s_mfd χ hM
  obtain ⟨H, hH1, hH2⟩ := frame_inv h.2.1
  have hc : ContinuousAt (fun s : CS χ => wm χ α s.1) s := ((wH cs χ hM α).continuous.comp continuous_subtype_val).continuousAt
  obtain ⟨X, hX1, hX2, hX3⟩ := lift_ex hc h hF hH1 hH2
  have hs : F s ∈ (chartAt (B → ℂ) (oc cs e)).source := by rw [h.1]; exact mem_chart_source _ _
  obtain ⟨a, ha⟩ := CLMFD.orb_chart cs (chart_mem_atlas (B → ℂ) (oc cs e)) (mem_chart_source _ _)
  have h8 : wm χ α s.1 = g (rv cs e) := h.val
  have h9 : g (rv cs e) ∈ H.target := by rw [← hH2]; exact H.map_source hH1
  have h10 : H.symm (g (rv cs e)) = rv cs e := by rw [← hH2]; exact H.left_inv hH1
  refine CLMFD.hol_of (c := CLMFD.sCh χ hM α) (Set.mem_range_self α) (chart_mem_atlas (B → ℂ) (oc cs e)) (by rw [CLMFD.sCh_source]; exact hα) (F := fun w => LINEZ.gC cs a (H.symm w)) ?_ ?_
  · filter_upwards [hX3, hX1.eventually (by rw [hX2]; exact ha)] with s' ⟨a1, _, a3⟩ a4
    rw [a1, CLMFD.sCh_apply, ← a3]; exact a4
  · rw [CLMFD.sCh_apply, h8]
    obtain ⟨E, hE⟩ := h.2.1.2
    have hGa : AnalyticAt ℂ g (rv cs e) := frame_an h.2.1
    have hH3 : (H : (B → ℂ) → B → ℂ) = g := funext hH2
    have h14 : ContDiffAt ℂ ω H.symm (g (rv cs e)) := by
      refine H.contDiffAt_symm h9 (f₀' := E) ?_ ?_
      · rw [h10, hE, hH3]; exact hGa.differentiableAt.hasFDerivAt
      · rw [h10, hH3]; exact hGa.contDiffAt
    exact (LINEZ.gC cs a).contDiff.contDiffAt.comp _ h14

theorem flatmap (hM : IsIrreducible M) (χ : Bicolouring cs) : S_flatmap cs hM χ := fun R hR => by
  refine ⟨fun e f hf hfR N hN => ⟨?_, fun i => real_mv hR hfR N i⟩, fun P G hP hG h => ⟨hP, hG, fun s hs α hα => ?_⟩, fun P G hG => ⟨fun s hs α hα e f hf => ?_, loc_homeo hM hG, cjH, fun e => ⟨cjR e, fun i => congrFun (vc_cjR e) i, rfl⟩, ?_⟩⟩
  · have h1 : Fr cs χ (S := Reg cs) (fun e' => f (vc cs e'.1)) (fun e' => oc cs e') e e f := by
      refine ⟨rfl, hf, ?_⟩
      obtain ⟨Ue, hUe, hUi⟩ := CLCOVER.oc_inj hM χ e
      filter_upwards [prod_mem_nhds hUe hUe] with p hp h2
      show f (vc cs p.1.1) = f (vc cs p.2.1)
      rw [hUi hp.1 hp.2 h2]
    exact (h1.mv (cM_unit hN)).2.1
  · obtain ⟨β, hβ, e, f, h1, h2⟩ := h s hs
    obtain ⟨L, hL, h3⟩ := zS_trans hM hα hβ
    exact ⟨e, _, (h1.mv (cM_unit hL)).congr h3 .rfl .rfl, real_mv hR h2 L⟩
  · obtain ⟨H, hH1, hH2⟩ := frame_inv hf.2.1
    obtain ⟨X, hX1, hX2, hX3⟩ := lift_ex (zS_open hM α).continuous.continuousAt hf (hG.cont hs) hH1 hH2
    refine ⟨X, hX1, hX2, hX3.mono fun s' ⟨a1, a2, a3⟩ => ⟨a1, ?_⟩⟩
    show f (rv cs (X s')) = _
    rw [a3, ← hH2]; exact H.right_inv a2
  · let := CLMFD.sCharted χ hM
    intro s hs
    obtain ⟨α, hα⟩ := (CS_iff cs χ hM s.1).1 s.2
    obtain ⟨e, f, hf, -⟩ := hG.2.2 s hs α hα
    have h1 := hf.conj
    have h2 : (fun s => ib (zS χ α s)) = fun s : CS χ => wm χ α s.1 := funext fun s' => by rw [zS_wm, ib_ib]
    rw [h2] at h1
    exact (hol_fr hM hα h1 (cjO_cont.continuousAt.comp (hG.cont hs))).contMDiffWithinAt

/-! ### Lemma VI.36 and the short clauses -/

theorem isoW (hM : IsIrreducible M) (χ : Bicolouring cs) : S_W cs χ := fun c d hc hd β hβ φ hφ G hG => by
  obtain ⟨K, hK, -⟩ := (stab_charts hM χ).1 c hc
  have key := ((stab_charts hM χ).2 c hc K hK).2.1
  -- a point `ψ` with support `A`
  obtain ⟨z₀, hz₀⟩ := (ZH hM hc).surjective fun i => if i ∈ β then 1 else 0
  have z1 : ∀ i, (zT χ c z₀ i).re = if i ∈ β then 1 else 0 := fun i => by
    rw [← ZH_apply hM hc, hz₀]; by_cases hi : i ∈ β <;> simp [hi]
  have z2 : ∀ i, 0 ≤ (zT χ c z₀ i).re := fun i => by rw [z1]; split_ifs <;> norm_num
  have z3 := psi_eq hM hc z2
  have z4 : ∀ b : Lbl cs, z₀.2.1 b ≠ 0 → ∃ j, d j = b.1 := fun b hb => by
    obtain ⟨i, hi⟩ := (coneT hM hc z2).2 b hb
    have : b = lab hc i := Subtype.ext hi.symm
    rw [this, z3, z1] at hb
    have hi' : i ∈ β := by by_contra h; exact hb (ite_eq_right h)
    obtain ⟨j, hj⟩ := hβ i hi'
    exact ⟨j, hj.trans hi⟩
  -- the case `> 0`
  have pos : ∀ φ' : TT χ, (∀ i, i ∉ β → 0 < q χ c φ'.1 i) → ∀ j, q χ d φ'.1 j = ∑ i, G j (lab hc i) * q χ c φ'.1 i := fun φ' h j => by
    have h1 := (key β (φ', z₀.2) ⟨fun i hi => by show 0 < z₀.2.1 (lab hc i); rw [z3, z1, ite_eq_left hi]; exact one_pos, fun i hi => h i hi⟩ d hd z4 G hG).1 j
    have h2 := congrArg Complex.re h1
    simpa [wC, Complex.re_sum] using h2
  -- the limit
  have hq := homeo cs χ hM hc
  let g : TT χ ≃ₜ (B → ℝ) := hq.homeomorph
  have hg : ∀ φ' : TT χ, g φ' = q χ c φ'.1 := fun φ' => rfl
  let u : ℝ → TT χ := fun ε => g.symm fun i => q χ c φ.1 i + ε
  have hu : ∀ ε i, q χ c (u ε).1 i = q χ c φ.1 i + ε := fun ε i => by rw [← hg, g.apply_symm_apply]
  have hu0 : u 0 = φ := by
    show g.symm _ = φ
    rw [Homeomorph.symm_apply_eq, hg]; funext i; exact add_zero _
  have huc : Continuous u := g.symm.continuous.comp (continuous_pi fun i => continuous_const.add continuous_id)
  have hqd : Continuous fun φ' : TT χ => q χ d φ'.1 := (homeo cs χ hM hd).continuous
  intro j
  have l1 : Continuous fun ε => q χ d (u ε).1 j := (continuous_apply j).comp (hqd.comp huc)
  have l2 : Continuous fun ε : ℝ => ∑ i, G j (lab hc i) * (q χ c φ.1 i + ε) := by fun_prop
  have l3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q χ d (u ε).1 j = ∑ i, G j (lab hc i) * (q χ c φ.1 i + ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [pos (u ε) (fun i hi => by rw [hu]; exact add_pos_of_nonneg_of_pos (hφ i hi) hε) j]
    exact Finset.sum_congr rfl fun i _ => by rw [hu]
  have l4 := tendsto_nhds_unique ((l1.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' l3) ((l2.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [hu0] at l4
  simpa using l4

theorem place_op (χ : Bicolouring cs) (b : Lbl cs) (hM : IsIrreducible M) (m : ℤ) : time (QGFan.op χ) b.1 (-m - 1) = -1 - time χ b.1 m ∧
    F16.CoxeterSystem.geometricRepresentation cs ((QGFan.op χ).prod false) (lft (QGFan.op χ) (-m - 1) b.1) = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m b.1) := by
  constructor
  · rw [time_op hM b.2]; unfold time; ring
  · rw [CLHALF.lft_op cs χ, show -(-m - 1) = 1 + m by ring, VIII10A.lft_add, VIII10A.lft_one, QGFan.op_prod, map_neg, ← Module.End.mul_apply, ← map_mul, ← mul_assoc]
    rw [show (χ.prod (!false)) * χ.prod true = 1 from QGFan.prod_sq (χ := χ) true, one_mul]

theorem F_op (χ : Bicolouring cs) {F F' : ℤ → W} (h0 : F 0 = 1) (h : ∀ t, F (t + 1) = F t * χ.prod (decide (Odd t))) (h0' : F' 0 = 1)
    (h' : ∀ t, F' (t + 1) = F' t * (QGFan.op χ).prod (decide (Odd t))) (t : ℤ) : F' (-1 - t) = F (t + 1) := by
  have hs : ∀ b, χ.prod b * χ.prod b = 1 := fun b => QGFan.prod_sq (χ := χ) b
  have e : ∀ t : ℤ, (!decide (Odd (-1 - t))) = decide (Odd t) := fun t => by
    by_cases ht : Odd t
    · have : ¬ Odd (-1 - t) := by rw [Int.not_odd_iff_even]; obtain ⟨k, rfl⟩ := ht; exact ⟨-1 - k, by ring⟩
      rw [decide_eq_true ht, decide_eq_false this]; rfl
    · have : Odd (-1 - t) := by obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.1 ht; exact ⟨-1 - k, by ring⟩
      rw [decide_eq_false ht, decide_eq_true this]; rfl
  -- one step: `F' (-t) = F' (-1-t) c_t`
  have k : ∀ t : ℤ, F' (-t) = F' (-1 - t) * χ.prod (decide (Odd t)) := fun t => by
    have := h' (-1 - t); rw [show -1 - t + 1 = -t by ring, QGFan.op_prod, e] at this; exact this
  have k' : ∀ t : ℤ, F' (-1 - t) = F' (-t) * χ.prod (decide (Odd t)) := fun t => by rw [k t, mul_assoc, hs, mul_one]
  have main : ∀ t : ℤ, F' (-t) = F t := fun t => by
    induction t using Int.induction_on with
    | zero => rw [neg_zero, h0, h0']
    | succ n ih => rw [h, ← ih, ← k', show -((n : ℤ) + 1) = -1 - n by ring]
    | pred n ih =>
      have h1 := h (-(n : ℤ) - 1)
      have h2 := k (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -n by ring] at h1
      rw [show -1 - (-(n : ℤ) - 1) = - -(n : ℤ) by ring, ih, h1, mul_assoc, hs, mul_one] at h2
      exact h2
  rw [k', main, h]

theorem places (hM : IsIrreducible M) (χ : Bicolouring cs) : S_places cs χ := by
  refine ⟨fun b m => place_op χ b hM m, fun F F' h0 h h0' h' t i hi => ?_, fun t s => ?_, fun c => lists_op cs χ, TT_op cs χ⟩
  · have h1 : F16.CoxeterSystem.geometricRepresentation cs (F' (-1 - t)) (simpleRoot i) = -F16.CoxeterSystem.geometricRepresentation cs (F t) (simpleRoot i) := by
      rw [F_op χ h0 h h0' h', h, F16.Glue.geometricRepresentation_mul_apply, CLHALF.prod_self cs χ hi, map_neg]
    refine ⟨?_, h1, fun b m hb hr => ⟨by rw [(place_op χ b hM m).1, hb], by rw [(place_op χ b hM m).2, hr, h1]⟩⟩
    show (!χ.colour i) = _
    rw [hi]
    by_cases ht : Odd t
    · have : ¬ Odd (-1 - t) := by rw [Int.not_odd_iff_even]; obtain ⟨k, rfl⟩ := ht; exact ⟨-1 - k, by ring⟩
      rw [decide_eq_true ht, decide_eq_false this]; rfl
    · have : Odd (-1 - t) := by obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.1 ht; exact ⟨-1 - k, by ring⟩
      rw [decide_eq_false ht, decide_eq_true this]; rfl
  · rw [QGFan.op_order]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem inverse (hM : IsIrreducible M) (χ : Bicolouring cs) : S_inverse cs χ := fun c d hc hd K G hK hG => by
  obtain rfl := (isK_GG hM hc K).1 hK
  obtain rfl := (isG_GG cs χ hM hd).1 hG
  refine ⟨Gm_op cs χ hM hd hc, Gm_op' cs χ hM hd hc, fun ψ hψ => ?_⟩
  have h1 : ψ.1 ∈ TTD χ d := ⟨ψ.2, hψ⟩
  have h2 := chart_im cs χ hM hc hd h1
  have h3 := q_own cs χ hM hd h1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have h4 := congrFun (congrArg (Gm cs (QGFan.op χ) c d).mulVec h2) i
    rw [Matrix.mulVec_mulVec, Gm_op' cs χ hM hd hc, Matrix.one_mulVec, h3] at h4
    exact h4.symm
  · rw [← congrFun h3 j, h2]; rfl

theorem exmat (hM : IsIrreducible M) (χ : Bicolouring cs) : S_exmat cs χ := fun c hc X => by
  rw [VIII10B.exMat_iff cs χ hM hc]
  exact ⟨fun h x e => by rw [h]; rfl, fun h => funext fun x => funext fun e => h x e⟩

theorem charts6 (cs : CoxeterSystem M W) : S_charts6 cs := fun k hk u hu => by
  obtain ⟨e, rfl⟩ := oc_surj cs u
  obtain ⟨g, hg⟩ := CLMFD.orb_chart cs hk hu
  refine ⟨g • e, (oc_eq cs).2 ⟨g, rfl⟩, ?_⟩
  have h1 : Tendsto (fun e' : Reg cs => g⁻¹ • e') (𝓝 (g • e)) (𝓝 e) := by
    have := (continuous_const_smul (T := Reg cs) g⁻¹).tendsto (g • e)
    rwa [inv_smul_smul] at this
  filter_upwards [h1.eventually hg] with e' he'
  have h2 : oc cs (g⁻¹ • e') = oc cs e' := (oc_eq cs).2 ⟨g⁻¹, rfl⟩
  rw [h2] at he'
  refine ⟨he'.1, ?_⟩
  rw [he'.2, ← CLMFD.rv_smul, smul_inv_smul]; rfl

theorem germ (hM : IsIrreducible M) (χ : Bicolouring cs) : S_germ cs χ := fun m hm α hα =>
  ⟨contZ_ex hM hm hα, fun z z' h h' h0 h0' r => contZ_uniq hM hm h h' (h0.trans h0'.symm) r⟩

theorem supp7 (hM : IsIrreducible M) (χ : Bicolouring cs) : S_supp cs χ := fun z c hc h => by
  have h0 : ∀ i, 0 < q χ c z.2.1 i ∨ q χ c z.2.1 i = 0 ∧ 0 < q χ c z.1.1 i := fun i => (mem_Hhalf _ _).1 (h i)
  have h1 := cone_of_nonneg cs χ hM hc (φ := z.2) fun i => (h0 i).elim le_of_lt fun h => h.1.ge
  have h2 := q_own cs χ hM hc h1
  refine ⟨h1.2, fun β hβ => ⟨fun i hi => lt_of_le_of_ne (z.2.2.1 _) (Ne.symm ((hβ i).1 hi)), fun i hi => ?_⟩⟩
  have h3 : q χ c z.2.1 i = 0 := by rw [congrFun h2 i]; by_contra h4; exact hi ((hβ i).2 h4)
  exact (h0 i).elim (fun h => absurd h3 h.ne') fun h => h.2

theorem domains (hM : IsIrreducible M) (χ : Bicolouring cs) : S_domains cs χ := fun A s₀ o₀ he s J => by
  classical
  obtain ⟨-, ⟨Ψ, -, -, -, h5⟩, -⟩ := HOLALL.unitProof_HOLALL B W M cs hM χ
  obtain ⟨T, hT, -⟩ := h5 A s₀ o₀ he
  have hG := BRCHART.good_of cs χ T hM he hT
  obtain ⟨o⟩ := hG.num s
  obtain ⟨c, h⟩ := hG.list s o
  rw [J_image o J]
  set β : Finset B := Finset.univ.filter fun i => o i ∈ J with hβ
  ext p
  obtain ⟨x, y⟩ := p
  obtain ⟨φ, rfl⟩ := T.surjective x
  obtain ⟨ψ, rfl⟩ := T.surjective y
  have hH : Has c (β.image c) := fun y hy => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hy; exact ⟨i, hi⟩
  have h7 := BRCHART.U_iff cs χ hM hG h hH (φ, ψ)
  have h8 : (Finset.univ.filter fun i => c i ∈ β.image c) = β := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨k, hk, hki⟩ => h.1.1 hki ▸ hk, fun hi => ⟨i, hi, rfl⟩⟩
  rw [h8] at h7
  rw [XF_eq hM h β]
  exact h7.trans (UJ_iff hM hG h β (φ, ψ)).symm

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem sr_self (i : B) : (simpleRoot i : B →₀ ℝ) i = 1 := by unfold simpleRoot; exact Finsupp.single_eq_same
theorem sr_ne {i k : B} (h : k ≠ i) : (simpleRoot i : B →₀ ℝ) k = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne h

theorem example6 (hM : IsIrreducible M) (χ : Bicolouring cs) : S_example cs χ := fun i j hij hm hi hj => by
  classical
  have hne : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by decide)
  have hu : ∀ f : B → ℝ, ∑ k, f k = f i + f j := fun f => by
    have : (Finset.univ : Finset B) = {i, j} := by ext k; simpa using hij k
    rw [this, Finset.sum_pair hne]
  have hu' : ∀ f : B → B →₀ ℝ, ∑ k, f k = f i + f j := fun f => by
    have : (Finset.univ : Finset B) = {i, j} := by ext k; simpa using hij k
    rw [this, Finset.sum_pair hne]
  -- the two reflections
  have p0 : χ.prod false = cs.simple i := by
    unfold Bicolouring.prod
    have : (Finset.univ.filter fun k => χ.colour k = false) = {i} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (hij k).resolve_right fun hk => by rw [hk, hj] at h; exact absurd h (by decide), fun h => by rw [h, hi]⟩
    simp only [this, Finset.noncommProd_singleton]
  have p1 : χ.prod true = cs.simple j := by
    unfold Bicolouring.prod
    have : (Finset.univ.filter fun k => χ.colour k = true) = {j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => (hij k).resolve_left fun hk => by rw [hk, hi] at h; exact absurd h (by decide), fun h => by rw [h, hj]⟩
    simp only [this, Finset.noncommProd_singleton]
  have hf : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) = -(1 / 2) := by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric j i, hm]
    norm_num [Real.cos_pi_div_three]
  have hg : σ (χ.prod true * χ.prod false) (-simpleRoot i) = simpleRoot i + simpleRoot j := by
    rw [F16.Glue.geometricRepresentation_mul_apply, p0, p1, map_neg, F16.Glue.geometricRepresentation_simple_simpleRoot, neg_neg, F16.Glue.geometricRepresentation_simple_apply, hf]
    module
  have r1 : Rphi χ (-simpleRoot i) = simpleRoot i + simpleRoot j := by
    unfold Rphi
    rw [ite_eq_right, ite_eq_right, hg]
    · rintro ⟨k, hk, h⟩
      have : i = k := by by_contra h'; have := DFunLike.congr_fun h i; rw [Finsupp.neg_apply, Finsupp.neg_apply, sr_self, sr_ne h'] at this; norm_num at this
      rw [← this, hi] at hk; exact absurd hk (by decide)
    · rintro ⟨k, hk, h⟩
      have h1 := DFunLike.congr_fun h i
      rw [Finsupp.neg_apply, sr_self] at h1
      by_cases h' : i = k
      · rw [← h', sr_self] at h1; norm_num at h1
      · rw [sr_ne h'] at h1; norm_num at h1
  have ho : 2 ≤ χ.order := by
    have h1 : 0 < χ.order := orderOf_pos _
    have h2 : χ.order ≠ 1 := fun h => by
      have h3 : χ.prod true * χ.prod false = 1 := orderOf_eq_one_iff.1 h
      rw [h3, F16.Glue.geometricRepresentation_one_apply] at hg
      have := DFunLike.congr_fun hg j
      rw [Finsupp.neg_apply, Finsupp.add_apply, sr_self, sr_ne hne.symm] at this; norm_num at this
    omega
  -- the three labels and their levels
  have l0 : HXT41.levIdx χ (-simpleRoot i) = 0 := lev_white cs χ hM hi
  have m1 : (simpleRoot j : B →₀ ℝ) ∈ lev χ 1 := (F72.Prim.mem_lev_one χ _).2 ⟨j, hj, rfl⟩
  have m2 : (simpleRoot i + simpleRoot j : B →₀ ℝ) ∈ lev χ 2 := (F72.Prim.mem_lev_two χ _).2 ⟨i, hi, r1.symm⟩
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have l1 : HXT41.levIdx χ (simpleRoot j) = 1 := HXT41.levIdx_eq cs hM χ (by omega) m1
  have l2 : HXT41.levIdx χ (simpleRoot i + simpleRoot j) = 2 := HXT41.levIdx_eq cs hM χ (by omega) m2
  have a0 : (-simpleRoot i : B →₀ ℝ) ∈ aPos cs := (F44.Bridge.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  have a1 : (simpleRoot j : B →₀ ℝ) ∈ aPos cs := hL.1 1 (by omega) m1
  have a2 : (simpleRoot i + simpleRoot j : B →₀ ℝ) ∈ aPos cs := hL.1 2 (by omega) m2
  have k1 : Compat χ (-simpleRoot i) (simpleRoot j) := (F72.Rot.compat_neg_simpleRoot cs χ i a1).2 (sr_ne hne)
  have k2 : Compat χ (simpleRoot j) (-simpleRoot i) := ((F49.compat_c1 cs χ).1 _ a0 _ a1).1 k1
  -- the cluster
  let c : B → B →₀ ℝ := fun k => if k = i then -simpleRoot i else simpleRoot j
  have c0 : c i = -simpleRoot i := by simp [c]
  have c1 : c j = simpleRoot j := by simp [c, hne.symm]
  have hcn : (-simpleRoot i : B →₀ ℝ) ≠ simpleRoot j := fun h => by
    have := DFunLike.congr_fun h i; rw [Finsupp.neg_apply, sr_self, sr_ne hne] at this; norm_num at this
  have hc : Lists χ c := by
    let φ : Lbl cs → ℝ := fun b => if b.1 = -simpleRoot i ∨ b.1 = simpleRoot j then 1 else 0
    have hφ0 : ∀ b, φ b ≠ 0 → b.1 = -simpleRoot i ∨ b.1 = simpleRoot j := fun b hb => by by_contra h; exact hb (ite_eq_right h)
    have hφ : φ ∈ TT χ := ⟨fun b => by show 0 ≤ (if _ then (1 : ℝ) else 0); split_ifs <;> norm_num, fun b b' hb hb' hn => by
      rcases hφ0 b hb with h | h <;> rcases hφ0 b' hb' with h' | h'
      · exact absurd (Subtype.ext (h.trans h'.symm)) hn
      · rw [h, h']; exact k1
      · rw [h, h']; exact k2
      · exact absurd (Subtype.ext (h.trans h'.symm)) hn⟩
    obtain ⟨d, hd, hdφ⟩ := TT_list cs χ hφ
    obtain ⟨x, hx⟩ := hdφ.2 ⟨_, a0⟩ (by show (if _ then (1 : ℝ) else 0) ≠ 0; rw [ite_eq_left (Or.inl rfl)]; exact one_ne_zero)
    obtain ⟨y, hy⟩ := hdφ.2 ⟨_, a1⟩ (by show (if _ then (1 : ℝ) else 0) ≠ 0; rw [ite_eq_left (Or.inr rfl)]; exact one_ne_zero)
    have hxy : x ≠ y := fun h => hcn (hx.symm.trans ((congrArg d h).trans hy))
    have hinj : Function.Injective fun k => if k = i then x else y := fun k k' h => by
      have h' : (if k = i then x else y) = if k' = i then x else y := h
      by_cases e : k = i <;> by_cases e' : k' = i
      · rw [e, e']
      · rw [ite_eq_left e, ite_eq_right e'] at h'; exact absurd h' hxy
      · rw [ite_eq_right e, ite_eq_left e'] at h'; exact absurd h'.symm hxy
      · rw [(hij k).resolve_left e, (hij k').resolve_left e']
    have hce : c = d ∘ Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj) := funext fun k => by
      rcases hij k with h | h
      · rw [h, c0]; simp [hx]
      · rw [h, c1]; simp [hne.symm, hy]
    rw [hce]; exact lists_perm cs χ hd _
  let b : Lbl cs := ⟨_, a2⟩
  have t0 : ∀ m : ℤ, time χ (c i) m = m * ((χ.order : ℤ) + 2) := fun m => by rw [c0]; unfold time; rw [l0]; simp
  have t1 : ∀ m : ℤ, time χ (c j) m = 1 + m * ((χ.order : ℤ) + 2) := fun m => by rw [c1]; unfold time; rw [l1]; simp
  have t2 : time χ b.1 0 = 2 := by show time χ (simpleRoot i + simpleRoot j) 0 = 2; unfold time; rw [l2]; simp
  have ho' : (2 : ℤ) ≤ χ.order := by exact_mod_cast ho
  let ψ : TT χ := ⟨fun b' => if b' = b then 1 else 0, fun b' => by show 0 ≤ (if _ then (1 : ℝ) else 0); split_ifs <;> norm_num, fun b' b'' h h' hn => by
    have e1 : b' = b := by by_contra h1; exact h (ite_eq_right h1)
    have e2 : b'' = b := by by_contra h1; exact h' (ite_eq_right h1)
    exact absurd (e1.trans e2.symm) hn⟩
  have hs : ∀ (G : B → Lbl cs → ℝ) (k : B), ∑ b', G k b' * ψ.1 b' = G k b := fun G k => by
    rw [Finset.sum_eq_single b]
    · show G k b * (if b = b then 1 else 0) = _; rw [ite_eq_left rfl, mul_one]
    · intro b' _ h; show G k b' * (if b' = b then 1 else 0) = _; rw [ite_eq_right h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨c, b, hc, by rw [t0]; ring, by rw [t1]; ring, t2, ψ, fun b' => rfl, ?_⟩
  have hG := (isG_GG cs χ hM hc).2 (rfl : GG cs χ c = GG cs χ c)
  have g1 := hG b 0 (fun _ => 0) fun k => by rcases hij k with h | h <;> rw [h, t2] <;> [rw [t0]; rw [t1]] <;> constructor <;> linarith
  rw [hu'] at g1
  simp only [CLJUMP.lft_zero] at g1
  rw [c0, c1] at g1
  have g2 := DFunLike.congr_fun g1 i
  have g3 := DFunLike.congr_fun g1 j
  simp only [b, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, sr_self, sr_ne hne, sr_ne hne.symm, smul_eq_mul] at g2 g3
  have q0 : ∀ k, q χ c ψ.1 k = GG cs χ c k b := fun k => hs _ k
  refine ⟨by rw [q0]; linarith, by rw [q0]; linarith, fun K hK => ?_⟩
  have g4 := hK b 0 (fun k => if k = i then 1 else 0) fun k => by
    rcases hij k with h | h
    · rw [h, t2, ite_eq_left rfl, t0]; constructor <;> linarith
    · rw [h, t2, ite_eq_right hne.symm, t1]; constructor <;> linarith
  rw [hu'] at g4
  simp only [↓reduceIte, ite_eq_right hne.symm, CLJUMP.lft_zero, VIII10A.lft_one] at g4
  rw [c0, c1, hg] at g4
  have g5 := DFunLike.congr_fun g4 i
  have g6 := DFunLike.congr_fun g4 j
  simp only [b, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, sr_self, sr_ne hne, sr_ne hne.symm, smul_eq_mul] at g5 g6
  have q1 : ∀ k, qbar K ψ.1 k = K k b := fun k => hs _ k
  exact ⟨by rw [q1]; linarith, by rw [q1]; linarith⟩

theorem numbers (hM : IsIrreducible M) (χ : Bicolouring cs) : S_numbers cs χ := fun _ hc =>
  ⟨⟨_, (isG_GG cs χ hM hc).2 rfl, fun _ h => (isG_GG cs χ hM hc).1 h⟩, ⟨_, (isK_GG hM hc _).2 rfl, fun _ h => (isK_GG hM hc _).1 h⟩⟩

end Proofs

/-- Source: Lemma 7.1, Remark 7.8 and Lemma B.2 of the paper on the geometry; the existence and
uniqueness of the numbers G_ab and K_ab; the exchange matrices of Lemma 3.1 there. The clause on
flat maps that are coverings is not a numbered statement of the present papers.

Hand proof: The theorem collects fourteen clauses, each proved above. Lemma 7.1 (atlas6): the
coordinates q_O at the first vertex define theta. Going from vertex to vertex by mutations, the rule
for the coordinates of a tropical point agrees with the rule for a flip of clusters, and the
matrices B^C change in the same way. So each vertex s has a list C of a cluster with coordinates q_C
and with matrix B^C, and each cluster occurs. The chart determines the list. The set S is then the
set of pairs that are in the half-plane chart of some cluster. Lemma B.2 (isoW): the chart theorem
is applied to a point psi whose support is the given part of the cluster. On the open set where the
coordinates q_C(phi) outside this part are positive, it compares the complex coordinates of the two
clusters, and the real part of this comparison is the matrix G. The coordinates are homeomorphisms,
so both sides are continuous in phi, and adding epsilon to each coordinate and letting epsilon go to
0 gives the case >= 0. Remark 7.8: if q_C(psi) >= 0, then psi is in the cone of C, so its support is
in C and the numbers q_C(psi) are the values of psi. This gives supp psi in C and (phi,psi) in U(C,
supp psi). The matrix K is the inverse of G^DC, because both are window matrices for the two
colourings. Coverings (cover): near a regular point the real and imaginary parts of the flat
coordinates are a chart. A flat map with real frames has, over a small ball in this chart, a sheet
through each point of the fibre, and so it is a covering map. Its image is open and closed in a
connected space, so it is onto. Uniqueness of G_ab and K_ab: the roots of the lifts in a window are
a basis.

Fidelity: Lemma 7.1 is stated for each exchange graph that belongs to W. The formal proof of Lemma
B.2 uses the charts and a limit, not the flips of the printed proof. Of Remark 7.8 the statement has
the facts on supports, on the sets U(C,A) and on the inverse matrix, and the example in type A_2;
the comparison with the text of Bridgeland and Ruddat is not a formal statement. Of the exchange
lemmas only the clause on the exchange matrix and on the numbers is here. -/
theorem unitProof_FLISO6 : UNIT_FLISO6 := fun B W _ _ M _ _ cs hM χ =>
  ⟨cover hM χ, atlas6 hM χ, zC hM χ, flatmap hM χ, isoW hM χ, places hM χ, inverse hM χ, exmat hM χ, charts6 cs, germ hM χ, supp7 hM χ, domains hM χ, example6 hM χ, numbers hM χ⟩

end FLISO6
