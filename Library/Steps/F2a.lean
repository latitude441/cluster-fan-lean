/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E1
public import Library.Steps.V2
public import Library.Steps.V3
public import Library.Steps.F1ab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2A

open F16

/-- two such representations have the
same cluster face and the same coefficients (uniqueness). -/
def UNIT_F2A : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
      (∀ y : B →₀ ℝ, ∃ S ∈ gammaC χ, ∃ t : (B →₀ ℝ) → ℝ,
        (∀ b ∈ S, 0 < t b) ∧ y = ∑ b ∈ S, t b • E1.lamP χ e b) ∧
      (∀ S ∈ gammaC χ, ∀ S' ∈ gammaC χ, ∀ t t' : (B →₀ ℝ) → ℝ,
        (∀ b ∈ S, 0 < t b) → (∀ b ∈ S', 0 < t' b) →
        ∑ b ∈ S, t b • E1.lamP χ e b = ∑ b ∈ S', t' b • E1.lamP χ e b →
          S = S' ∧ ∀ b ∈ S, t b = t' b)

end F2A

namespace HXF2AAux

open Finset

section Abs

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

theorem crd_exists [FiniteDimensional ℝ V] (v : ι → V) (T : Finset ι)
    (hind : LinearIndependent ℝ (fun b : T => v b)) (hcard : T.card = Module.finrank ℝ V) :
    ∃ c : V →ₗ[ℝ] (ι → ℝ), (∀ y, y = ∑ b ∈ T, c y b • v b) ∧
      ∀ (a : ι → ℝ) (y : V), y = ∑ b ∈ T, a b • v b → ∀ b ∈ T, c y b = a b := by
  classical
  have hc : Fintype.card T = Module.finrank ℝ V := by simpa using hcard
  let bs : Module.Basis T ℝ V := basisOfLinearIndependentOfCardEqFinrank' (fun b : T => v b) hind hc
  have hbs : ∀ i : T, bs i = v i := fun i => by simp [bs]
  refine ⟨{ toFun := fun y b => if h : b ∈ T then bs.repr y ⟨b, h⟩ else 0
            map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
  · intro y z; funext b; by_cases h : b ∈ T <;> simp [h]
  · intro r y; funext b; by_cases h : b ∈ T <;> simp [h]
  · intro y
    refine (bs.sum_repr y).symm.trans ?_
    rw [← Finset.sum_coe_sort T]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.2, hbs]
  · intro a y hy b hb
    have h1 : y = ∑ i : T, a i • bs i := by
      rw [hy, ← Finset.sum_coe_sort T]
      apply Finset.sum_congr rfl
      intro i _
      rw [hbs]
    have h2 := bs.repr_sum_self (fun i : T => a i)
    rw [← h1] at h2
    have h3 := congrFun h2 ⟨b, hb⟩
    simpa [hb] using h3

theorem swap_id (v : ι → V) (S : Finset ι) (b0 b1 : ι) (κ : ℝ) (hκ : κ ≠ 0) (a : ι → ℝ)
    (hv1 : v b1 = κ • v b0 + ∑ b ∈ S, a b • v b) (ρ : ι → ℝ) (c : ℝ) :
    c • v b0 + ∑ b ∈ S, ρ b • v b = (c / κ) • v b1 + ∑ b ∈ S, (ρ b - c / κ * a b) • v b := by
  have h1 : ∑ b ∈ S, (ρ b - c / κ * a b) • v b
      = ∑ b ∈ S, ρ b • v b - (c / κ) • ∑ b ∈ S, a b • v b := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [sub_smul, mul_smul]
  have h2 : c / κ * κ = c := by field_simp
  rw [h1, hv1, smul_add, smul_smul, h2]
  abel

open Filter Topology in
theorem exist_abs [FiniteDimensional ℝ V] (v : ι → V) (F : Finset (Finset ι))
    (hsub : ∀ S ∈ F, ∀ S' : Finset ι, S' ⊆ S → S' ∈ F)
    (hind : ∀ S ∈ F, LinearIndependent ℝ (fun b : S => v b))
    (hunq : ∀ S ∈ F, ∀ S' ∈ F, ∀ t t' : ι → ℝ, (∀ b ∈ S, 0 < t b) → (∀ b ∈ S', 0 < t' b) →
        ∑ b ∈ S, t b • v b = ∑ b ∈ S', t' b • v b → S = S')
    (hex : ∃ T ∈ F, T.card = Module.finrank ℝ V)
    (hridge : ∀ S ∈ F, S.card + 1 = Module.finrank ℝ V → ∀ b0 ∉ S, insert b0 S ∈ F →
        ∃ b1 ∉ S, b1 ≠ b0 ∧ insert b1 S ∈ F)
    (y : V) : ∃ S ∈ F, ∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ y = ∑ b ∈ S, t b • v b := by
  classical
  by_contra hy
  push_neg at hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℝ V := ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : Finset (Finset ι), ∀ T, T ∈ Cl ↔ T ∈ F ∧ T.card = n :=
    ⟨F.filter (fun T => T.card = n), fun T => Finset.mem_filter⟩
  have hcl : ∀ T ∈ Cl, ∃ c : V →ₗ[ℝ] (ι → ℝ), (∀ y, y = ∑ b ∈ T, c y b • v b) ∧
      ∀ (a : ι → ℝ) (y : V), y = ∑ b ∈ T, a b • v b → ∀ b ∈ T, c y b = a b := by
    intro T hT
    rw [hCl] at hT
    exact crd_exists v T (hind T hT.1) (by rw [hT.2, hn])
  choose! crd hcrd1 hcrd2 using hcl
  -- a point of U is a point of a positive cone of a face
  have hCU_pos : ∀ y', (∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T y' b) →
      ∃ S ∈ F, ∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ y' = ∑ b ∈ S, t b • v b := by
    rintro y' ⟨T, hT, hnn⟩
    refine ⟨T.filter (fun b => 0 < crd T y' b), hsub T ((hCl T).1 hT).1 _ (Finset.filter_subset _ _),
      crd T y', ?_, ?_⟩
    · intro b hb
      exact (Finset.mem_filter.1 hb).2
    · have h := hcrd1 T hT y'
      rw [Finset.sum_filter_of_ne]
      · exact h
      · intro b hb hne
        have h0 : crd T y' b ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
        exact lt_of_le_of_ne (hnn b hb) (Ne.symm h0)
  have hyU : ¬ (∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T y b) := by
    intro h
    obtain ⟨S, hS, t, ht, hrep⟩ := hCU_pos y h
    exact hy S hS t ht hrep
  obtain ⟨S0, hS0F, hS0c⟩ := hex
  have hS0 : S0 ∈ Cl := (hCl S0).2 ⟨hS0F, by rw [hS0c, hn]⟩
  -- small faces and the proper subspaces
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Finset ι), ∀ T, T ∈ Fs ↔ T ∈ F ∧ T.card + 2 ≤ n :=
    ⟨F.filter (fun T => T.card + 2 ≤ n), fun T => Finset.mem_filter⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset ι → Submodule ℝ V, ∀ T, W T =
      Submodule.span ℝ ((insert y (T.image v) : Finset V) : Set V) := ⟨_, fun _ => rfl⟩
  have hWtop : ∀ T ∈ Fs, W T ≠ ⊤ := by
    intro T hT hTop
    have hc := ((hFs T).1 hT).2
    have h1 : Module.finrank ℝ (W T) ≤ (insert y (T.image v)).card := by
      rw [hW]
      exact finrank_span_finset_le_card (R := ℝ) _
    have h2 : (insert y (T.image v)).card ≤ T.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    rw [hTop, finrank_top, ← hn] at h1
    omega
  have hd : ∃ d : V, ∀ T ∈ Fs, d ∉ W T := by
    have hnot : (⊤ : Subspace ℝ V) ∉ Fs.image W := by
      intro h
      obtain ⟨T, hT, hTW⟩ := Finset.mem_image.1 h
      exact hWtop T hT hTW
    have hne := Subspace.biUnion_ne_univ_of_top_notMem hnot
    by_contra hcon
    push_neg at hcon
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨T, hT, hx⟩ := hcon x
    simp only [Set.mem_iUnion]
    exact ⟨W T, Finset.mem_image_of_mem W hT, hx⟩
  obtain ⟨d, hd'⟩ := hd
  obtain ⟨e, he⟩ : ∃ e : V, e = ∑ b ∈ S0, v b := ⟨_, rfl⟩
  have hc0e : ∀ b ∈ S0, crd S0 e b = 1 := by
    intro b hb
    exact hcrd2 S0 hS0 (fun _ => 1) e (by simp [he]) b hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ b ∈ S0, |crd S0 d b| := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    have := Finset.sum_nonneg (fun b (_ : b ∈ S0) => abs_nonneg (crd S0 d b))
    rw [hM]; linarith
  have hεcone : ∀ ε : ℝ, 0 < ε → ε < 1 / M → ∀ b ∈ S0, 0 ≤ 1 + ε * crd S0 d b := by
    intro ε hε0 hε1 b hb
    have h1 : |crd S0 d b| ≤ ∑ b ∈ S0, |crd S0 d b| :=
      Finset.single_le_sum (f := fun b => |crd S0 d b|) (fun b _ => abs_nonneg (crd S0 d b)) hb
    have h2 : ε * M < 1 := by
      calc ε * M < (1 / M) * M := mul_lt_mul_of_pos_right hε1 hMpos
        _ = 1 := by field_simp
    have h3 : -|crd S0 d b| ≤ crd S0 d b := neg_abs_le _
    have h4 := mul_le_mul_of_nonneg_left h3 hε0.le
    have h5 := mul_le_mul_of_nonneg_left h1 hε0.le
    rw [hM] at h2
    nlinarith
  have hsub1 : ∀ T ∈ Fs, ({ε : ℝ | e + ε • d ∈ W T}).Subsingleton := by
    intro T hT ε1 h1 ε2 h2
    by_contra hne
    apply hd' T hT
    have h1' : e + ε1 • d ∈ W T := h1
    have h2' : e + ε2 • d ∈ W T := h2
    have h3 : (ε1 - ε2) • d ∈ W T := by
      have : (ε1 - ε2) • d = (e + ε1 • d) - (e + ε2 • d) := by rw [sub_smul]; abel
      rw [this]
      exact Submodule.sub_mem _ h1' h2'
    have h4 : (ε1 - ε2)⁻¹ • ((ε1 - ε2) • d) ∈ W T := Submodule.smul_mem _ _ h3
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h4
  have hBad : (⋃ T ∈ (Fs : Set (Finset ι)), {ε : ℝ | e + ε • d ∈ W T}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet Fs) (fun T hT => (hsub1 T hT).finite)
  obtain ⟨ε, ⟨hε0, hε1⟩, hεnot⟩ := ((Set.Ioo_infinite (show (0:ℝ) < 1 / M by positivity)).diff hBad).nonempty
  obtain ⟨y0, hy0cone, hy0W⟩ : ∃ y0 : V, (∀ b ∈ S0, 0 ≤ crd S0 y0 b) ∧ ∀ T ∈ Fs, y0 ∉ W T := by
    refine ⟨e + ε • d, ?_, ?_⟩
    · intro b hb
      rw [map_add, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc0e b hb]
      exact hεcone ε hε0 hε1 b hb
    · intro T hT hmem
      apply hεnot
      simp only [Set.mem_iUnion]
      exact ⟨T, hT, hmem⟩
  -- the segment
  obtain ⟨p, hp⟩ : ∃ p : ℝ → V, ∀ s, p s = y0 + s • (y - y0) := ⟨_, fun _ => rfl⟩
  have hG : ∀ T ∈ Fs, ∀ s : ℝ, s < 1 → ∀ t : ι → ℝ, p s ≠ ∑ b ∈ T, t b • v b := by
    intro T hT s hs1 t heq
    apply hy0W T hT
    have hm : (1 - s) • y0 = (∑ b ∈ T, t b • v b) - s • y := by
      rw [← heq, hp]; module
    have hmem : (∑ b ∈ T, t b • v b) - s • y ∈ W T := by
      rw [hW]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ (fun b hb => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem v hb)))))) (Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))))
    have h1 : y0 = (1 - s)⁻¹ • ((1 - s) • y0) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.2 hs1)), one_smul]
    rw [h1, hm]
    exact Submodule.smul_mem _ _ hmem
  have hg : ∀ T b (s : ℝ), crd T (p s) b = crd T y0 b + s * crd T (y - y0) b := by
    intro T b s
    rw [hp, map_add, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcont : ∀ T b, Continuous (fun s : ℝ => crd T (p s) b) := by
    intro T b
    have : (fun s : ℝ => crd T (p s) b) = fun s => crd T y0 b + s * crd T (y - y0) b :=
      funext (hg T b)
    rw [this]
    exact continuous_const.add (continuous_id.mul continuous_const)
  obtain ⟨Sset, hSset⟩ : ∃ Sset : Set ℝ, ∀ s, s ∈ Sset ↔ ∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T (p s) b :=
    ⟨{s | ∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T (p s) b}, fun s => Iff.rfl⟩
  have hclosed : IsClosed Sset := by
    have : Sset = ⋃ T ∈ (Cl : Set (Finset ι)), ⋂ b ∈ (T : Set ι), {s : ℝ | 0 ≤ crd T (p s) b} := by
      ext s
      simp [hSset]
    rw [this]
    apply (Finset.finite_toSet Cl).isClosed_biUnion
    intro T _
    apply isClosed_biInter
    intro b _
    exact isClosed_le continuous_const (hcont T b)
  have hlocal : ∀ x ∈ Sset ∩ Set.Ico (0:ℝ) 1, Sset ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx0, hx1⟩
    suffices h : Sset ∈ 𝓝 x from mem_nhdsWithin_of_mem_nhds h
    obtain ⟨T0, hT0, hnn⟩ := (hSset x).1 hxS
    have hT0F := (hCl T0).1 hT0
    set t : ι → ℝ := crd T0 (p x) with ht
    have hrep : p x = ∑ b ∈ T0, t b • v b := hcrd1 T0 hT0 (p x)
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset ι, Z = T0.filter (fun b => ¬ 0 < t b) := ⟨_, rfl⟩
    have hZcard : Z.card ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have hsum := Finset.card_filter_add_card_filter_not (s := T0) (fun b => 0 < t b)
      have hT' : T0.filter (fun b => 0 < t b) ∈ Fs :=
        (hFs _).2 ⟨hsub T0 hT0F.1 _ (Finset.filter_subset _ _), by rw [hZ] at hcon; omega⟩
      apply hG _ hT' x hx1 t
      rw [Finset.sum_filter_of_ne]
      · exact hrep
      · intro b hb hne
        have h0 : t b ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
        exact lt_of_le_of_ne (hnn b hb) (Ne.symm h0)
    have hmemS' : ∀ b, b ∈ Z ↔ b ∈ T0 ∧ ¬ 0 < t b := by
      intro b; rw [hZ]; exact Finset.mem_filter
    rcases (by omega : Z.card = 0 ∨ Z.card = 1) with h0 | h1
    · -- all coefficients positive
      have hpos : ∀ b ∈ T0, 0 < t b := by
        intro b hb
        by_contra hcon
        have : b ∈ Z := (hmemS' b).2 ⟨hb, hcon⟩
        rw [Finset.card_eq_zero.1 h0] at this
        simp at this
      have hev : ∀ᶠ s in 𝓝 x, ∀ b ∈ T0, 0 < crd T0 (p s) b := by
        rw [Filter.eventually_all_finset]
        intro b hb
        exact ((hcont T0 b).tendsto x).eventually (lt_mem_nhds (hpos b hb))
      exact hev.mono (fun s hs => (hSset s).2 ⟨T0, hT0, fun b hb => (hs b hb).le⟩)
    · obtain ⟨b0, hZb⟩ := Finset.card_eq_one.1 h1
      have hb0 : b0 ∈ T0 ∧ ¬ 0 < t b0 := (hmemS' b0).1 (by rw [hZb]; exact Finset.mem_singleton_self _)
      have ht0 : t b0 = 0 := le_antisymm (not_lt.1 hb0.2) (hnn b0 hb0.1)
      have hpos : ∀ b ∈ T0, b ≠ b0 → 0 < t b := by
        intro b hb hne
        by_contra hcon
        have : b ∈ Z := (hmemS' b).2 ⟨hb, hcon⟩
        rw [hZb] at this
        exact hne (Finset.mem_singleton.1 this)
      obtain ⟨S, hSdef⟩ : ∃ S : Finset ι, S = T0.erase b0 := ⟨_, rfl⟩
      have hmemS : ∀ b, b ∈ S ↔ b ∈ T0 ∧ b ≠ b0 := by
        intro b; rw [hSdef, Finset.mem_erase]; tauto
      have hb0S : b0 ∉ S := fun h => ((hmemS b0).1 h).2 rfl
      have hT0S : insert b0 S = T0 := by rw [hSdef]; exact Finset.insert_erase hb0.1
      have hSF : S ∈ F := hsub T0 hT0F.1 S (by rw [hSdef]; exact Finset.erase_subset _ _)
      have hScard : S.card + 1 = n := by
        rw [hSdef, Finset.card_erase_of_mem hb0.1]
        have : 0 < T0.card := Finset.card_pos.2 ⟨b0, hb0.1⟩
        omega
      obtain ⟨b1, hb1S, hb1ne, hT1F⟩ := hridge S hSF (by rw [hScard, hn]) b0 hb0S
        (by rw [hT0S]; exact hT0F.1)
      have hT1 : insert b1 S ∈ Cl :=
        (hCl _).2 ⟨hT1F, by rw [Finset.card_insert_of_notMem hb1S]; exact hScard⟩
      have hsum : ∀ f : ι → V, ∑ b ∈ T0, f b = f b0 + ∑ b ∈ S, f b := by
        intro f; rw [← hT0S, Finset.sum_insert hb0S]
      obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = crd T0 (v b1) := ⟨_, rfl⟩
      have hv1 : v b1 = a b0 • v b0 + ∑ b ∈ S, a b • v b := by
        have h := hcrd1 T0 hT0 (v b1)
        rw [hsum] at h
        rw [ha]; exact h
      have hκne : a b0 ≠ 0 := by
        intro hκ0
        have hv1' : v b1 = ∑ b ∈ S, a b • v b := by rw [hv1, hκ0]; simp
        have hr1 : v b1 = ∑ b ∈ insert b1 S, (fun b => if b = b1 then (0:ℝ) else a b) b • v b := by
          rw [Finset.sum_insert hb1S, hv1']
          simp only [if_true, zero_smul, zero_add]
          apply Finset.sum_congr rfl
          intro b hb
          rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))]
        have hzero : ∑ b ∈ S, (fun b => if b = b1 then (1:ℝ) else 0) b • v b = 0 :=
          Finset.sum_eq_zero (fun b hb => by
            have hne : ¬ b = b1 := fun h : b = b1 => hb1S (h ▸ hb)
            simp only [hne, if_false, zero_smul])
        have hr2 : v b1 = ∑ b ∈ insert b1 S, (fun b => if b = b1 then (1:ℝ) else 0) b • v b := by
          rw [Finset.sum_insert hb1S, hzero]
          simp
        have e1 := hcrd2 (insert b1 S) hT1 _ (v b1) hr1 b1 (Finset.mem_insert_self _ _)
        have e2 := hcrd2 (insert b1 S) hT1 _ (v b1) hr2 b1 (Finset.mem_insert_self _ _)
        simp only [if_true] at e1 e2
        have := e1.symm.trans e2
        norm_num at this
      have hκneg : a b0 < 0 := by
        rcases lt_or_gt_of_ne hκne with h | h
        · exact h
        · exfalso
          have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b ∈ S, 0 < t b - ε / a b0 * a b := by
            have : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ b ∈ S, 0 < t b - ε / a b0 * a b := by
              rw [Filter.eventually_all_finset]
              intro b hb
              have hc : Continuous (fun ε : ℝ => t b - ε / a b0 * a b) := by fun_prop
              have h0 : 0 < t b - (0:ℝ) / a b0 * a b := by
                rw [zero_div, zero_mul, sub_zero]
                exact hpos b ((hmemS b).1 hb).1 ((hmemS b).1 hb).2
              exact (hc.tendsto 0).eventually (lt_mem_nhds h0)
            exact Filter.Eventually.filter_mono nhdsWithin_le_nhds this
          obtain ⟨ε, hε, hε0⟩ := (hev.and (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := (0:ℝ)))).exists
          have hε' : 0 < ε := hε0
          have hpos0 : ∀ b ∈ T0, 0 < (fun b => if b = b0 then ε else t b) b := by
            intro b hb
            by_cases hbb : b = b0
            · simp only [hbb, if_true]; exact hε'
            · simp only [hbb, if_false]; exact hpos b hb hbb
          have hpos1 : ∀ b ∈ insert b1 S,
              0 < (fun b => if b = b1 then ε / a b0 else t b - ε / a b0 * a b) b := by
            intro b hb
            by_cases hbb : b = b1
            · simp only [hbb, if_true]; exact div_pos hε' h
            · simp only [hbb, if_false]
              have hbS : b ∈ S := by
                rcases Finset.mem_insert.1 hb with h' | h'
                · exact absurd h' hbb
                · exact h'
              exact hε b hbS
          have heq : ∑ b ∈ T0, (fun b => if b = b0 then ε else t b) b • v b
              = ∑ b ∈ insert b1 S, (fun b => if b = b1 then ε / a b0 else t b - ε / a b0 * a b) b • v b := by
            rw [hsum, Finset.sum_insert hb1S]
            simp only [if_true]
            have h1 : ∑ b ∈ S, (if b = b0 then ε else t b) • v b = ∑ b ∈ S, t b • v b :=
              Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b0 => hb0S (h ▸ hb))])
            have h2 : ∑ b ∈ S, (if b = b1 then ε / a b0 else t b - ε / a b0 * a b) • v b
                = ∑ b ∈ S, (t b - ε / a b0 * a b) • v b :=
              Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))])
            rw [h1, h2]
            exact swap_id v S b0 b1 (a b0) hκne a hv1 t ε
          have hTT := hunq T0 hT0F.1 (insert b1 S) hT1F _ _ hpos0 hpos1 heq
          have hb1T : b1 ∈ T0 := by rw [hTT]; exact Finset.mem_insert_self _ _
          exact hb1S ((hmemS b1).2 ⟨hb1T, hb1ne⟩)
      -- the neighbourhood
      have hev : ∀ᶠ s in 𝓝 x, ∀ b ∈ S, 0 < crd T0 (p s) b ∧
          0 < crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b := by
        rw [Filter.eventually_all_finset]
        intro b hb
        have hbT : b ∈ T0 ∧ b ≠ b0 := (hmemS b).1 hb
        have hc1 := hcont T0 b
        have hc0 := hcont T0 b0
        have h1 : 0 < crd T0 (p x) b := hpos b hbT.1 hbT.2
        have h2 : 0 < crd T0 (p x) b - crd T0 (p x) b0 / a b0 * a b := by
          have h00 : crd T0 (p x) b0 = 0 := ht0
          rw [h00, zero_div, zero_mul, sub_zero]; exact h1
        have hcc : Continuous (fun s => crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) :=
          hc1.sub ((hc0.div_const _).mul_const _)
        exact ((hc1.tendsto x).eventually (lt_mem_nhds h1)).and
          ((hcc.tendsto x).eventually (lt_mem_nhds h2))
      refine hev.mono (fun s hs => ?_)
      refine (hSset s).2 ?_
      by_cases hc : 0 ≤ crd T0 (p s) b0
      · refine ⟨T0, hT0, fun b hb => ?_⟩
        by_cases hbb : b = b0
        · rw [hbb]; exact hc
        · exact (hs b ((hmemS b).2 ⟨hb, hbb⟩)).1.le
      · push_neg at hc
        refine ⟨insert b1 S, hT1, fun b hb => ?_⟩
        have hrep' : p s = ∑ b ∈ insert b1 S,
            (fun b => if b = b1 then crd T0 (p s) b0 / a b0
              else crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) b • v b := by
          rw [Finset.sum_insert hb1S]
          simp only [if_true]
          have h2 : ∑ b ∈ S, (if b = b1 then crd T0 (p s) b0 / a b0
              else crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) • v b
              = ∑ b ∈ S, (crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) • v b :=
            Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))])
          rw [h2, ← swap_id v S b0 b1 (a b0) hκne a hv1 (crd T0 (p s)) (crd T0 (p s) b0)]
          have := hcrd1 T0 hT0 (p s)
          rw [hsum] at this
          exact this
        have hcc := hcrd2 (insert b1 S) hT1 _ (p s) hrep' b hb
        rw [hcc]
        by_cases hbb : b = b1
        · simp only [hbb, if_true]
          exact (div_pos_of_neg_of_neg hc hκneg).le
        · simp only [hbb, if_false]
          have hbS : b ∈ S := by
            rcases Finset.mem_insert.1 hb with h' | h'
            · exact absurd h' hbb
            · exact h'
          exact (hs b hbS).2.le
  have h0S : (0:ℝ) ∈ Sset := by
    rw [hSset]
    refine ⟨S0, hS0, ?_⟩
    rw [hp, zero_smul, add_zero]
    exact hy0cone
  have hIcc := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hclosed.inter isClosed_Icc) h0S hlocal
  have h1S : (1:ℝ) ∈ Sset := hIcc ⟨zero_le_one, le_rfl⟩
  obtain ⟨T, hT, hnn⟩ := (hSset 1).1 h1S
  have hp1 : p 1 = y := by rw [hp, one_smul]; abel
  rw [hp1] at hnn
  exact hyU ⟨T, hT, hnn⟩
end Abs

section Conc

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem lamP_add (e : Bool) (x y : B →₀ ℝ) :
    E1.lamP χ e (x + y) = E1.lamP χ e x + E1.lamP χ e y := by
  unfold E1.lamP
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : χ.colour i = e
  · simp [h, add_smul]
  · simp [h, add_smul]
    abel

theorem lamP_smul (e : Bool) (r : ℝ) (x : B →₀ ℝ) :
    E1.lamP χ e (r • x) = r • E1.lamP χ e x := by
  unfold E1.lamP
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : χ.colour i = e
  · simp only [h, if_true, Finsupp.smul_apply, smul_eq_mul]
    module
  · simp only [h, if_false, Finsupp.smul_apply, smul_eq_mul]
    module

noncomputable def lamL (e : Bool) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun := E1.lamP χ e
  map_add' := lamP_add χ e
  map_smul' := fun r x => by
    simp only [RingHom.id_apply]
    exact lamP_smul χ e r x

theorem lamL_apply (e : Bool) (x : B →₀ ℝ) : lamL χ e x = E1.lamP χ e x := rfl

theorem lamL_inj (e : Bool) (x : B →₀ ℝ) (hx : lamL χ e x = 0) : x = 0 := by
  ext l
  have h := HXE1Aux.lamPair χ e x (F16.simpleRoot l)
  rw [lamL_apply] at hx
  rw [hx] at h
  have h0 : E1.formP M (0 : B →₀ ℝ) (F16.simpleRoot l) = 0 := by simp [E1.formP]
  rw [h0] at h
  have hsum : ∑ k, (if χ.colour k = e then x k * (F16.simpleRoot l) k
      else -(x k * (F16.simpleRoot l) k)) = if χ.colour l = e then x l else -x l := by
    rw [Finset.sum_eq_single l]
    · simp [F16.simpleRoot]
    · intro k _ hk
      simp [F16.simpleRoot, Finsupp.single_apply, hk, Ne.symm hk]
    · intro h'
      exact absurd (Finset.mem_univ l) h'
  rw [hsum] at h
  by_cases hc : χ.colour l = e
  · simp only [hc, if_true] at h
    simpa using h.symm
  · simp only [hc, if_false] at h
    have : x l = 0 := by linarith
    simpa using this

theorem lamL_sum (e : Bool) (S : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ) :
    lamL χ e (∑ b ∈ S, t b • b) = ∑ b ∈ S, t b • E1.lamP χ e b := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul]
  rfl

theorem mem_gamma_sub {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) : S ⊆ aPos cs := by
  classical
  unfold gammaC at hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact hS.1

theorem hmain (v : (B →₀ ℝ) → ℝ) (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ))
    (hℓ : ∀ S ∈ gammaC χ, (∀ b ∈ S, ℓ S b = v b) ∧ (∀ b ∈ aPos cs, b ∉ S → ℓ S b < v b))
    (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ) (S' : Finset (B →₀ ℝ)) (hS' : S' ∈ gammaC χ)
    (t t' : (B →₀ ℝ) → ℝ) (ht : ∀ b ∈ S, 0 < t b) (ht' : ∀ b ∈ S', 0 < t' b)
    (heq : ∑ b ∈ S, t b • b = ∑ b ∈ S', t' b • b) :
    ∑ b ∈ S, t b * v b ≤ ∑ b ∈ S', t' b * v b ∧
      (∑ b ∈ S, t b * v b = ∑ b ∈ S', t' b * v b → S' ⊆ S) := by
  have hA : ∑ b ∈ S, t b * v b = ∑ b ∈ S', t' b * ℓ S b := by
    have h1 : ℓ S (∑ b ∈ S, t b • b) = ℓ S (∑ b ∈ S', t' b • b) := by rw [heq]
    rw [map_sum, map_sum] at h1
    simp only [map_smul, smul_eq_mul] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(hℓ S hS).1 b hb]
  have hle : ∀ b ∈ S', t' b * ℓ S b ≤ t' b * v b := by
    intro b hb
    by_cases hbS : b ∈ S
    · rw [(hℓ S hS).1 b hbS]
    · exact (mul_lt_mul_of_pos_left ((hℓ S hS).2 b (mem_gamma_sub χ hS' hb) hbS) (ht' b hb)).le
  refine ⟨?_, ?_⟩
  · rw [hA]
    exact Finset.sum_le_sum hle
  · intro hEq b hb
    by_contra hbS
    have hlt : ∑ b ∈ S', t' b * ℓ S b < ∑ b ∈ S', t' b * v b :=
      Finset.sum_lt_sum hle ⟨b, hb,
        mul_lt_mul_of_pos_left ((hℓ S hS).2 b (mem_gamma_sub χ hS' hb) hbS) (ht' b hb)⟩
    rw [← hA] at hlt
    exact absurd hEq (ne_of_lt hlt)

theorem uniq_faces (hV2 : ∃ (v : (B →₀ ℝ) → ℝ) (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ)),
      ∀ S ∈ gammaC χ, (∀ b ∈ S, ℓ S b = v b) ∧ (∀ b ∈ aPos cs, b ∉ S → ℓ S b < v b))
    (e : Bool) :
    ∀ S ∈ gammaC χ, ∀ S' ∈ gammaC χ, ∀ t t' : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 < t b) →
      (∀ b ∈ S', 0 < t' b) →
      ∑ b ∈ S, t b • E1.lamP χ e b = ∑ b ∈ S', t' b • E1.lamP χ e b → S = S' := by
  obtain ⟨v, ℓ, hℓ⟩ := hV2
  intro S hS S' hS' t t' ht ht' heq
  have hlin : ∑ b ∈ S, t b • b = ∑ b ∈ S', t' b • b := by
    have h1 : lamL χ e (∑ b ∈ S, t b • b) = lamL χ e (∑ b ∈ S', t' b • b) := by
      rw [lamL_sum, lamL_sum]; exact heq
    have h2 : lamL χ e ((∑ b ∈ S, t b • b) - (∑ b ∈ S', t' b • b)) = 0 := by
      rw [map_sub, h1, sub_self]
    exact sub_eq_zero.1 (lamL_inj χ e _ h2)
  have m1 := hmain χ v ℓ hℓ S hS S' hS' t t' ht ht' hlin
  have m2 := hmain χ v ℓ hℓ S' hS' S hS t' t ht' ht hlin.symm
  have hv : ∑ b ∈ S, t b * v b = ∑ b ∈ S', t' b * v b := le_antisymm m1.1 m2.1
  exact Finset.Subset.antisymm (m2.2 hv.symm) (m1.2 hv)

end Conc

end HXF2AAux

theorem F2A.unitProof_F2A : F2A.UNIT_F2A := by
  intro B W _ M _ _ cs χ e
  classical
  have hV2 := V2.unitProof_V2 B W M cs χ
  have hV3 := V3.unitProof_V3 B W M cs χ
  have hF1 := F1AB.unitProof_F1AB B W M cs χ
  have hfr : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B := by simp
  have huniq := HXF2AAux.uniq_faces χ hV2 e
  refine ⟨?_, ?_⟩
  · intro y
    have hemp : (∅ : Finset (B →₀ ℝ)) ∈ F16.gammaC χ := by
      unfold F16.gammaC
      rw [Finset.mem_filter]
      exact ⟨Finset.empty_mem_powerset _, by simp⟩
    refine HXF2AAux.exist_abs (ι := B →₀ ℝ) (V := B →₀ ℝ) (E1.lamP χ e) (F16.gammaC χ) ?_ ?_ huniq ?_ ?_ y
    · intro S hS S' hsub
      unfold F16.gammaC at hS ⊢
      rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨hsub.trans hS.1, fun a ha b hb hab => hS.2 a (hsub ha) b (hsub hb) hab⟩
    · intro S hS
      exact (hV3 S hS).2.2 e
    · obtain ⟨T, hT, _, hTc⟩ := hF1.1 ∅ hemp
      exact ⟨T, hT, by rw [hTc, hfr]⟩
    · intro S hS hcard b0 hb0 hins
      have hcard' : S.card + 1 = Fintype.card B := by rw [← hfr]; exact hcard
      have h2 := hF1.2 S hS hcard'
      have hT0 : insert b0 S ∈ (F16.gammaC χ).filter
          (fun T => S ⊆ T ∧ T.card = Fintype.card B) := by
        rw [Finset.mem_filter]
        exact ⟨hins, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hb0]; exact hcard'⟩
      obtain ⟨T1, hT1, hne⟩ := Finset.exists_mem_ne (by rw [h2]; norm_num) (insert b0 S)
      rw [Finset.mem_filter] at hT1
      obtain ⟨hT1g, hST1, hT1c⟩ := hT1
      obtain ⟨b1, hb1, hb1T⟩ := Finset.exists_eq_insert_iff.2
        ⟨hST1, by rw [hT1c]; exact hcard'⟩
      refine ⟨b1, hb1, ?_, hb1T ▸ hT1g⟩
      intro hb
      exact hne (by rw [← hb1T, hb])
  · intro S hS S' hS' t t' ht ht' heq
    have hSS : S = S' := huniq S hS S' hS' t t' ht ht' heq
    subst hSS
    refine ⟨rfl, ?_⟩
    have hli := (hV3 S hS).2.2 e
    have hz : ∑ i : S, (fun b => t b - t' b) (i : B →₀ ℝ) • E1.lamP χ e (i : B →₀ ℝ) = 0 := by
      rw [Finset.sum_coe_sort S (fun b => (t b - t' b) • E1.lamP χ e b)]
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [heq, sub_self]
    have := Fintype.linearIndependent_iff.1 hli (fun i : S => t i - t' i) hz
    intro b hb
    have := this ⟨b, hb⟩
    simpa [sub_eq_zero] using this
