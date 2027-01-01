/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P3p214n
public import Library.Steps.P5l31

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4R61

open F1 F16 PRINTBR

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The map `R` of Josuat-Vergès on the pairs `(f, x W_f)`: `R(f, x W_f) = (R(f), x W_f κ_f)`, `κ_f = f_(0) ⋯ f_(h-1)`. -/
noncomputable def rJV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (x : Finset (B →₀ ℝ) × Set W) : Finset (B →₀ ℝ) × Set W :=
  (x.1.image (Rphi χ), P1C.rtr x.2 ((List.range χ.order).map (F48.levProd χ x.1)).prod)

open Classical in
/-- The printed formula for `S` on the vertices `(b, y)`: `(b, y)` if `b = -α_j`, `j` white; `(c_● b, -y)` otherwise. -/
noncomputable def SV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : CPFVtx B) : CPFVtx B :=
  if ∃ j, χ.colour j = false ∧ z.root = -simpleRoot j then z
  else ⟨CoxeterSystem.geometricRepresentation cs (χ.prod true) z.root, -z.pt⟩

open Classical in
/-- The printed formula for `S R` on the vertices `(b, y)`: `(b, y)` if `b = -α_j`, `j` black; `(c_○ b, -y)` otherwise. -/
noncomputable def SRV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : CPFVtx B) : CPFVtx B :=
  if ∃ j, χ.colour j = true ∧ z.root = -simpleRoot j then z
  else ⟨CoxeterSystem.geometricRepresentation cs (χ.prod false) z.root, -z.pt⟩

/-- `R = S ∘ S R` on the vertices. -/
noncomputable def RV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : CPFVtx B) : CPFVtx B := SV χ (SRV χ z)

open Classical in
/-- `c_(X ∖ T)`: the product of the `s_j` with `j` in the class `X` of colour `e` and `-α_j ∉ T`; these `s_j` commute. -/
noncomputable def cOff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) : W :=
  (Finset.univ.filter fun j => χ.colour j = e ∧ -simpleRoot j ∉ T).noncommProd cs.simple fun i hi j hj _ =>
    χ.comm i j ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)

open Classical in
/-- **The two reflections and the rotation on the vertices and on all faces.**

Source. Remark 5.15 of the paper on the doubled cluster fan.

Hand proof. The map S on pairs (b, y) of a root and a point is defined by two cases: it fixes (b, y) if b = -alpha_j
with j in one colour class, and otherwise it sends (b, y) to (c b, -y), where c is the product of the simple
reflections of the other colour class. The second reflection is the same with the two classes exchanged, and R is the
composition of the two. Compare the entry of the root and the entry of the point in both cases; they agree with the
vertex maps of the paper, so the equalities hold on the vertices. S maps the face with label set T and point x to the
face with label set S(T) and the point x multiplied by the product of the simple reflections s_j with j in the first
colour class and -alpha_j not in T. The pairs (f, x W_f) of Josuat-Verges correspond to the faces by a map Phi that is
an isomorphism of ordered sets and commutes with W. Under Phi his maps become S, the other reflection and R.

Fidelity. His maps are defined for rank at least 2; the statement here is for each finite irreducible W and for each
of the two colourings. The colour decides which of the two printed reflections is called S.
-/
def UNIT_P4R61 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      -- the model: the vector λ_b of a label, the vertices (b, y) with y in W λ_b, the faces [T, x]
      (∀ (b : B →₀ ℝ) (i : B), 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (Printed.labelPoint χ b) =
        if χ.colour i = true then b i else -b i) ∧
      (∀ v : CPFVtx B, v ∈ verts (cpf cs χ) ↔
        v.root ∈ aPos cs ∧ ∃ x : W, v.pt = CoxeterSystem.geometricRepresentation cs x (Printed.labelPoint χ v.root)) ∧
      (∀ s : Finset (CPFVtx B), s ∈ cpf cs χ ↔ ∃ T ∈ gammaC χ, ∃ x : W, s = Printed.pointsFace χ T x) ∧
      -- S R is S ∘ R for the maps of Josuat-Vergès on the pairs (f, x W_f)
      (∀ x ∈ P1B.cpfJV cs χ, P1C.srJV χ x = P1C.sJV χ (rJV χ x)) ∧
      -- on vertices: the identification of the pairs (f, x W_f) with the faces of the model carries S, S R and R to the
      -- printed maps
      (∃ Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B),
        (∀ f ∈ F48.gammaJV χ, ∀ x : W,
          Φ (f, coset x (P3P214N.Wbar cs χ f)) = Printed.pointsFace χ f (x * χ.prod false)) ∧
        Set.BijOn Φ (P1B.cpfJV cs χ) (↑(cpf cs χ) : Set (Finset (CPFVtx B))) ∧
        (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, (Φ x ⊆ Φ y ↔ P1B.LeJV x y)) ∧
        (∀ (u : W), ∀ x ∈ P1B.cpfJV cs χ, Φ (x.1, coset u x.2) = (Φ x).image (act cs u)) ∧
        ∀ x ∈ P1B.cpfJV cs χ,
          (P1C.sJV χ x ∈ P1B.cpfJV cs χ ∧ Φ (P1C.sJV χ x) = (Φ x).image (SV χ)) ∧
          (P1C.srJV χ x ∈ P1B.cpfJV cs χ ∧ Φ (P1C.srJV χ x) = (Φ x).image (SRV χ)) ∧
          (rJV χ x ∈ P1B.cpfJV cs χ ∧ Φ (rJV χ x) = (Φ x).image (RV χ))) ∧
      -- the same maps are the maps S, S R and R of the complexes K(F, w)
      (∀ v ∈ verts (cpf cs χ), SV χ v = Sx χ v ∧ SRV χ v = SRx χ v ∧ RV χ v = Rx χ v) ∧
      -- on faces
      ∀ T ∈ gammaC χ, ∀ x : W,
        (Printed.pointsFace χ T x).image (SV χ) = Printed.pointsFace χ (T.image (Sphi χ)) (x * cOff χ false T) ∧
        (Printed.pointsFace χ T x).image (SRV χ) =
          Printed.pointsFace χ (T.image fun b => Sphi χ (Rphi χ b)) (x * cOff χ true T) ∧
        (Printed.pointsFace χ T x).image (RV χ) =
          Printed.pointsFace χ (T.image (Rphi χ))
            (x * cOff χ true T * cOff χ false (T.image fun b => Sphi χ (Rphi χ b)))

end P4R61

namespace HXP4R61Aux

open F1 F16 PRINTBR Classical P4R61

attribute [local instance] F16.CPFVtx.linearOrder

open private form_lambda labelF_eq_sphi from Library.Steps.P5l31

section A
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem form_ext (cs : CoxeterSystem M W) {x y : B →₀ ℝ}
    (h : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = F16.CoxeterMatrix.geometricForm M (simpleRoot i) y) : x = y := by
  apply F8.CH.coordMap_injective (M := M) (F16.Glue.geometricForm_pos cs)
  funext i
  exact h i

theorem lambda_neg (b : B →₀ ℝ) : PaperThreeOne.lambda χ b = -Printed.labelPoint χ b := by
  apply form_ext cs
  intro i
  rw [form_lambda, map_neg]
  have h := Printed.labelPoint_pairing cs χ b i
  change 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (Printed.labelPoint χ b) = _ at h
  cases hc : χ.colour i <;> simp [hc] at h ⊢ <;> linarith

theorem lambda_swap (b : B →₀ ℝ) : PaperThreeOne.lambda (P1C.swapC χ) b = Printed.labelPoint χ b := by
  apply form_ext cs
  intro i
  rw [form_lambda]
  have h := Printed.labelPoint_pairing cs χ b i
  change 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (Printed.labelPoint χ b) = _ at h
  cases hc : χ.colour i <;> simp [hc, P1C.swapC] at h ⊢ <;> linarith

theorem twist_eq (T : Finset (B →₀ ℝ)) : PaperThreeOne.twist χ T = cOff χ false T := by
  unfold PaperThreeOne.twist cOff PaperThreeOne.omitted
  apply Finset.noncommProd_congr
  · ext i; simp
  · intro _ _; rfl

theorem twist_swap (T : Finset (B →₀ ℝ)) : PaperThreeOne.twist (P1C.swapC χ) T = cOff χ true T := by
  unfold PaperThreeOne.twist cOff PaperThreeOne.omitted
  apply Finset.noncommProd_congr
  · ext i; simp [P1C.swapC]
  · intro _ _; rfl

theorem sv_root (z : CPFVtx B) : (SV χ z).root = Sphi χ z.root := by
  rw [(F49.BaseApi.tau_eq16 cs χ).1]
  unfold SV F49.tauC
  by_cases h : ∃ j, χ.colour j = false ∧ z.root = -simpleRoot j
  · have h' : ∃ i, χ.colour i ≠ true ∧ z.root = -simpleRoot i := by simpa using h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬∃ i, χ.colour i ≠ true ∧ z.root = -simpleRoot i := by simpa using h
    rw [ite_eq_right h, ite_eq_right h']

theorem srv_root (z : CPFVtx B) (hz : z.root ∈ aPos cs) : (SRV χ z).root = Sphi χ (Rphi χ z.root) := by
  rw [(F49.BaseApi.tau_eq16 cs χ).2.2.1 _ hz]
  unfold SRV F49.tauC
  by_cases h : ∃ j, χ.colour j = true ∧ z.root = -simpleRoot j
  · have h' : ∃ i, χ.colour i ≠ false ∧ z.root = -simpleRoot i := by simpa using h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬∃ i, χ.colour i ≠ false ∧ z.root = -simpleRoot i := by simpa using h
    rw [ite_eq_right h, ite_eq_right h']

theorem sv_pt (z : CPFVtx B) : (SV χ z).pt = if ∃ j, χ.colour j = false ∧ z.root = -simpleRoot j then z.pt else -z.pt := by
  unfold SV; split_ifs <;> rfl

theorem srv_pt (z : CPFVtx B) : (SRV χ z).pt = if ∃ j, χ.colour j = true ∧ z.root = -simpleRoot j then z.pt else -z.pt := by
  unfold SRV; split_ifs <;> rfl

theorem vtx_ext {z w : CPFVtx B} (h1 : z.root = w.root) (h2 : z.pt = w.pt) : z = w := by
  cases z; cases w; simp_all

/-- `S` on faces. -/
theorem s_face (hirr : IsIrreducible M) {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ) (x : W) :
    (Printed.pointsFace χ T x).image (SV χ) = Printed.pointsFace χ (T.image (Sphi χ)) (x * cOff χ false T) := by
  have h := ((PaperThreeOne.lemma_3_1 B W M cs hirr χ).1 T hT x).1
  let ψ : PaperThreeOne.Point B → CPFVtx B := fun p => ⟨p.1, -p.2⟩
  have hψ (T' : Finset (B →₀ ℝ)) (y : W) : (PaperThreeOne.face χ T' y).image ψ = Printed.pointsFace χ T' y := by
    unfold PaperThreeOne.face Printed.pointsFace
    rw [Finset.image_image]
    ext z
    simp only [Finset.mem_image, Function.comp_apply, ψ, lambda_neg, map_neg, neg_neg]
  have h2 := congrArg (fun s : Finset (PaperThreeOne.Point B) => Finset.image ψ s) h
  beta_reduce at h2
  rw [hψ, twist_eq, labelF_eq_sphi] at h2
  rw [← h2, ← hψ T x, Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun p _ => ?_
  apply vtx_ext
  · simp only [Function.comp_apply, sv_root, ψ, PaperThreeOne.vertexF, labelF_eq_sphi]
  · simp only [Function.comp_apply, sv_pt, ψ, PaperThreeOne.vertexF, PaperThreeOne.IsNegativeJ]
    by_cases hB : ∃ j, χ.colour j = false ∧ p.1 = -simpleRoot j <;> simp [hB]

/-- `S R` on faces. -/
theorem sr_face (hirr : IsIrreducible M) {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ) (x : W) :
    (Printed.pointsFace χ T x).image (SRV χ) =
      Printed.pointsFace χ (T.image fun b => Sphi χ (Rphi χ b)) (x * cOff χ true T) := by
  have hT' : T ∈ gammaC (P1C.swapC χ) := by rw [HXP1CAux.gamma_swap]; exact hT
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ T).1 hT).1
  have h := ((PaperThreeOne.lemma_3_1 B W M cs hirr (P1C.swapC χ)).1 T hT' x).1
  let ψ : PaperThreeOne.Point B → CPFVtx B := fun p => ⟨p.1, p.2⟩
  have hψ (T' : Finset (B →₀ ℝ)) (y : W) : (PaperThreeOne.face (P1C.swapC χ) T' y).image ψ = Printed.pointsFace χ T' y := by
    unfold PaperThreeOne.face Printed.pointsFace
    rw [Finset.image_image]
    ext z
    simp only [Finset.mem_image, Function.comp_apply, ψ, lambda_swap]
  have hlab : ∀ b ∈ aPos cs, PaperThreeOne.labelF (P1C.swapC χ) b = Sphi χ (Rphi χ b) := by
    intro b hb
    rw [labelF_eq_sphi, (F49.BaseApi.tau_eq16 cs (P1C.swapC χ)).1, (F49.BaseApi.tau_eq16 cs χ).2.2.1 _ hb]
    unfold F49.tauC
    simp only [HXP1CAux.swap_prod, Bool.not_true]
    have : (∃ i, (P1C.swapC χ).colour i ≠ true ∧ b = -simpleRoot i) ↔ ∃ i, χ.colour i ≠ false ∧ b = -simpleRoot i := by
      simp [P1C.swapC]
    simp only [this]
  have h2 := congrArg (fun s : Finset (PaperThreeOne.Point B) => Finset.image ψ s) h
  beta_reduce at h2
  rw [hψ, twist_swap, Finset.image_congr (fun b hb => hlab b (hsub (Finset.mem_coe.1 hb)))] at h2
  rw [← h2, ← hψ T x, Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun p hp => ?_
  have hp1 : p.1 ∈ aPos cs := by
    unfold PaperThreeOne.face at hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact hsub hb
  apply vtx_ext
  · simp only [Function.comp_apply, ψ, PaperThreeOne.vertexF]
    rw [srv_root χ _ hp1, hlab _ hp1]
  · simp only [Function.comp_apply, srv_pt, ψ, PaperThreeOne.vertexF, PaperThreeOne.IsNegativeJ, P1C.swapC]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false]

theorem s_sr_label {b : B →₀ ℝ} (hb : b ∈ aPos cs) : Sphi χ (Sphi χ (Rphi χ b)) = Rphi χ b :=
  F44.Bridge.sphi_sphi cs χ ((F49.BaseApi.tau_aPos16 cs χ).2.mapsTo hb)

theorem r_face (hirr : IsIrreducible M) {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ) (x : W) :
    (Printed.pointsFace χ T x).image (RV χ) = Printed.pointsFace χ (T.image (Rphi χ))
      (x * cOff χ true T * cOff χ false (T.image fun b => Sphi χ (Rphi χ b))) := by
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ T).1 hT).1
  have h1 : (Printed.pointsFace χ T x).image (RV χ) = ((Printed.pointsFace χ T x).image (SRV χ)).image (SV χ) := by
    rw [Finset.image_image]; rfl
  have hT2 : (T.image fun b => Sphi χ (Rphi χ b)) ∈ gammaC χ := F44.JvSR.srphi_gammaC cs hirr χ T hT
  rw [h1, sr_face χ hirr hT, s_face χ hirr hT2, Finset.image_image]
  congr 1
  exact Finset.image_congr fun b hb => s_sr_label χ (hsub (Finset.mem_coe.1 hb))

theorem r_gamma (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) : f.image (Rphi χ) ∈ gammaC χ := by
  have h1 := F44.JvS.sphi_gammaC cs hirr χ _ (F44.JvSR.srphi_gammaC cs hirr χ f hf)
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1
  rw [Finset.image_image] at h1
  convert h1 using 1
  exact Finset.image_congr fun b hb => (s_sr_label χ (hsub (Finset.mem_coe.1 hb))).symm

/-- The level `0` of `R f` and the level `h` of `f` have the same product. -/
theorem lev_shift (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    F48.levProd χ (f.image (Rphi χ)) 0 = F48.levProd χ f χ.order := by
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1
  have hinj := (F49.BaseApi.tau_aPos16 cs χ).2.injOn
  have htop := (F44.top_levels cs χ hL).1
  have hR : ∀ i, χ.colour i = false → Rphi χ (simpleRoot i) = -simpleRoot i := by
    intro i hi
    unfold Rphi
    rw [ite_eq_left ⟨i, hi, rfl⟩]
  have hrefl (i : B) : rootRefl cs (-simpleRoot i) = rootRefl cs (simpleRoot i) := by
    rw [F47.OptApi.rootRefl_negSimple, F48.RootApi.rootRefl_simpleRoot]
  have hset : (f.image (Rphi χ)).filter (fun a => a ∈ lev χ 0) = (f.filter (fun a => a ∈ lev χ χ.order)).image (Rphi χ) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, htop, F48.Levels.mem_lev_zero_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, i, hi, he⟩
      refine ⟨b, ⟨hb, i, hi, ?_⟩, rfl⟩
      exact hinj (hsub hb) (F48.Levels.mem_aPos_of_mem_lev cs χ hL (Nat.le_succ _) (by rw [htop]; exact ⟨i, hi, rfl⟩)) (he.trans (hR i hi).symm)
    · rintro ⟨b, ⟨hb, i, hi, rfl⟩, rfl⟩
      exact ⟨⟨_, hb, rfl⟩, i, hi, hR i hi⟩
  unfold F48.levProd
  have hperm : ((f.image (Rphi χ)).filter (fun a => a ∈ lev χ 0)).toList.Perm
      ((f.filter (fun a => a ∈ lev χ χ.order)).toList.map (Rphi χ)) := by
    rw [hset]
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).2 fun a => ?_
    · refine (Finset.nodup_toList _).map_on ?_
      intro a ha b hb he
      rw [Finset.mem_toList, Finset.mem_filter] at ha hb
      exact hinj (hsub ha.1) (hsub hb.1) he
    · simp only [Finset.mem_toList, Finset.mem_image, List.mem_map]
  have hroot : ∀ a ∈ ((f.image (Rphi χ)).filter (fun a => a ∈ lev χ 0)).toList, ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
    intro a ha
    rw [Finset.mem_toList, Finset.mem_filter, F48.Levels.mem_lev_zero_iff] at ha
    exact ha.2
  have hcomm : ((f.image (Rphi χ)).filter (fun a => a ∈ lev χ 0)).toList.map (rootRefl cs) |>.Pairwise Commute := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
    intro a b ha hb _
    obtain ⟨i, hi, rfl⟩ := hroot a ha
    obtain ⟨j, hj, rfl⟩ := hroot b hb
    rw [F47.OptApi.rootRefl_negSimple, F47.OptApi.rootRefl_negSimple]
    exact χ.comm i j (hi.trans hj.symm)
  rw [(hperm.map (rootRefl cs)).prod_eq' hcomm, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [Finset.mem_toList, Finset.mem_filter, htop] at ha
  obtain ⟨i, hi, rfl⟩ := ha.2
  rw [Function.comp_apply, hR i hi, hrefl]

omit [Fintype B] [Finite W] in
theorem rtr_mul (C : Set W) (a b : W) : P1C.rtr (P1C.rtr C a) b = P1C.rtr C (a * b) := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y * a, ⟨y, hy, rfl⟩, by group⟩

theorem sr_eq (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (C : Set W) :
    P1C.srJV χ (f, C) = P1C.sJV χ (rJV χ (f, C)) := by
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1
  unfold P1C.srJV P1C.sJV rJV
  refine Prod.ext ?_ ?_
  · simp only [Finset.image_image]
    refine Finset.image_congr fun b hb => ?_
    rw [Function.comp_apply, ← (F49.BaseApi.tau_eq16 cs χ).1, (F49.BaseApi.tau_eq16 cs χ).2.2.1 _ (hsub (Finset.mem_coe.1 hb))]
  · simp only [rtr_mul, lev_shift χ hirr hf]
    rw [List.range_succ, List.map_append, List.prod_append]
    simp [mul_assoc]

/-- The level `0` of `S g` is the level `0` of `g`; so `S` is an involution on the pairs. -/
theorem lev_s {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    F48.levProd χ (f.image (F49.tauC χ true)) 0 = F48.levProd χ f 0 := by
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1
  have h2 := (F49.BaseApi.tau_eq16 cs χ).2.2.2 true
  have hfix : ∀ i, χ.colour i = false → F49.tauC χ true (-simpleRoot i) = -simpleRoot i := by
    intro i hi
    unfold F49.tauC
    rw [ite_eq_left ⟨i, by simp [hi], rfl⟩]
  unfold F48.levProd
  have : (f.image (F49.tauC χ true)).filter (fun a => a ∈ lev χ 0) = f.filter (fun a => a ∈ lev χ 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, F48.Levels.mem_lev_zero_iff]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, i, hi, he⟩
      have : b = -simpleRoot i := by rw [← h2 b (hsub hb), he, hfix i hi]
      subst this
      rw [hfix i hi]
      exact ⟨hb, i, hi, rfl⟩
    · rintro ⟨hb, i, hi, rfl⟩
      exact ⟨⟨_, hb, hfix i hi⟩, i, hi, rfl⟩
  rw [this]

theorem lev_zero_sq {f : Finset (B →₀ ℝ)} (hirr : IsIrreducible M) :
    F48.levProd χ f 0 * χ.prod false * (F48.levProd χ f 0 * χ.prod false) = 1 := by
  have h1 := HXP1CAux.lp_sq cs χ hirr f (Nat.zero_le (χ.order + 1))
  have hc : Commute (F48.levProd χ f 0) (χ.prod false) := by
    unfold F48.levProd
    apply Commute.list_prod_left
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    obtain ⟨-, k, hk, rfl⟩ := (HXP1CAux.mem_zero cs χ).1 ha
    rw [F47.OptApi.rootRefl_negSimple]
    exact HXP1CAux.comm_class cs χ hk
  have h2 : χ.prod false * χ.prod false = 1 := F47.OptApi.prod_mul_self' ..
  calc _ = F48.levProd χ f 0 * (χ.prod false * F48.levProd χ f 0) * χ.prod false := by group
    _ = (F48.levProd χ f 0 * F48.levProd χ f 0) * (χ.prod false * χ.prod false) := by rw [← hc.eq]; group
    _ = 1 := by rw [h1, h2, one_mul]

theorem s_s (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (C : Set W) :
    P1C.sJV χ (P1C.sJV χ (f, C)) = (f, C) := by
  have hsub := ((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1
  unfold P1C.sJV
  refine Prod.ext ?_ ?_
  · simp only [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := f)]
    exact Finset.image_congr fun b hb => (F49.BaseApi.tau_eq16 cs χ).2.2.2 true b (hsub (Finset.mem_coe.1 hb))
  · simp only [rtr_mul, lev_s χ hf, lev_zero_sq χ hirr]
    ext z
    simp [P1C.rtr]

end A

theorem main : UNIT_P4R61 := by
  intro B W _ _ M _ _ cs hirr χ
  obtain ⟨hlam, hgam, Φ, ⟨hval, hbij, hord, heq⟩, hSR, ⟨hneg, -, hS⟩, -⟩ := P3P214N.unitProof_P3P214N B W M cs hirr χ
  have hcpf : ∀ s : Finset (CPFVtx B), s ∈ cpf cs χ ↔ ∃ T ∈ gammaC χ, ∃ x : W, s = Printed.pointsFace χ T x := by
    intro s
    constructor
    · intro hs
      obtain ⟨x, ⟨f, hf, v, rfl⟩, he⟩ := hbij.surjOn (Finset.mem_coe.2 hs)
      exact ⟨f, hgam ▸ hf, v * χ.prod false, he.symm.trans (hval f hf v)⟩
    · rintro ⟨T, hT, x, rfl⟩
      have hT' : T ∈ F48.gammaJV χ := hgam ▸ hT
      have h := hval T hT' (x * χ.prod false)
      rw [mul_assoc, F47.OptApi.prod_mul_self', mul_one] at h
      rw [← h]
      exact Finset.mem_coe.1 (hbij.mapsTo ⟨T, hT', _, rfl⟩)
  have hsr : ∀ x ∈ P1B.cpfJV cs χ, P1C.srJV χ x = P1C.sJV χ (rJV χ x) := by
    rintro _ ⟨f, hf, v, rfl⟩
    exact sr_eq χ hirr (hgam ▸ hf) _
  have hSV : ∀ x ∈ P1B.cpfJV cs χ, Φ (P1C.sJV χ x) = (Φ x).image (SV χ) := by
    intro x hx
    have h := congrArg (Finset.image P1C.negV) (hS x hx).2
    have hnn : ∀ s : Finset (CPFVtx B), (s.image P1C.negV).image P1C.negV = s := by
      intro s
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun z _ => by simp [P1C.negV]
    rw [hnn, Finset.image_image, Finset.image_image] at h
    rw [h]
    refine Finset.image_congr fun z _ => ?_
    have hsw : (∃ j, (P1C.swapC χ).colour j = true ∧ z.root = -simpleRoot j) ↔
        (∃ j, χ.colour j = false ∧ z.root = -simpleRoot j) := by simp [P1C.swapC]
    unfold SV
    by_cases hB : ∃ j, χ.colour j = false ∧ z.root = -simpleRoot j
    · simp only [Function.comp_apply, P1C.negV, P1C.Fpt, hsw.2 hB, hB, if_true, neg_neg]
    · have hB' : ¬∃ j, (P1C.swapC χ).colour j = true ∧ z.root = -simpleRoot j := fun h => hB (hsw.1 h)
      simp only [Function.comp_apply, P1C.negV, P1C.Fpt, hB', hB, if_false, neg_neg, HXP1CAux.swap_prod, Bool.not_false]
  have hSRV : ∀ x ∈ P1B.cpfJV cs χ, Φ (P1C.srJV χ x) = (Φ x).image (SRV χ) := fun x hx => (hSR x hx).2
  have hr : ∀ x ∈ P1B.cpfJV cs χ, rJV χ x = P1C.sJV χ (P1C.srJV χ x) := by
    rintro x hx
    obtain ⟨f, hf, v, rfl⟩ := hx
    have hf' : f ∈ gammaC χ := hgam ▸ hf
    have hRf := r_gamma χ hirr hf'
    rw [sr_eq χ hirr hf']
    exact (s_s χ hirr hRf _).symm
  have hverts : ∀ v : CPFVtx B, v ∈ verts (cpf cs χ) ↔
      v.root ∈ aPos cs ∧ ∃ x : W, v.pt = CoxeterSystem.geometricRepresentation cs x (Printed.labelPoint χ v.root) := by
    intro v
    have hlp : ∀ (x : W) (b : B →₀ ℝ), CoxeterSystem.geometricRepresentation cs (x * χ.prod false) (Printed.labelPoint χ b) =
        CoxeterSystem.geometricRepresentation cs x (xv χ b) := by
      intro x b
      unfold Printed.labelPoint
      rw [F16.Glue.geometricRepresentation_mul_apply, F39.SxSign.prod_apply_prod_apply]
    rw [F47.OptApi.mem_verts_iff cs χ v]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      exact ⟨u * χ.prod false, by rw [hlp]; exact hu⟩
    · rintro ⟨u, hu⟩
      refine ⟨u * χ.prod false, ?_⟩
      have := hlp (u * χ.prod false) v.root
      rw [mul_assoc, F47.OptApi.prod_mul_self', mul_one] at this
      exact hu.trans this
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  refine ⟨hlam, hverts, hcpf, hsr, ⟨Φ, hval, hbij, hord, fun u x hx => (heq u x hx).2, fun x hx =>
    ⟨⟨(hS x hx).1, hSV x hx⟩, ⟨(hSR x hx).1, hSRV x hx⟩, ?_⟩⟩, ?_, fun T hT x =>
    ⟨by convert s_face χ hirr hT x, by convert sr_face χ hirr hT x, by convert r_face χ hirr hT x⟩⟩
  · rw [hr x hx]
    refine ⟨(hS _ (hSR x hx).1).1, ?_⟩
    rw [hSV _ (hSR x hx).1, hSRV x hx, Finset.image_image]
    rfl
  · intro v hv
    have ha : v.root ∈ aPos cs := ((hverts v).1 hv).1
    have h1 : SV χ v = Sx χ v := by
      apply vtx_ext
      · rw [sv_root, F44.sx_eq cs χ v hv]
      · rw [sv_pt, F44.sx_eq cs χ v hv]
    have h2 : SRV χ v = SRx χ v := by
      apply vtx_ext
      · rw [srv_root χ v ha, (F44.rx_eq cs χ hL v hv).2]
      · rw [srv_pt, (F44.rx_eq cs χ hL v hv).2]
    refine ⟨h1, h2, ?_⟩
    apply vtx_ext
    · rw [RV, sv_root, srv_root χ v ha, s_sr_label χ ha, (F44.rx_eq cs χ hL v hv).1]
    · rw [RV, sv_pt, srv_pt, srv_root χ v ha, (F44.rx_eq cs χ hL v hv).1]
      -- S R b = -α_i, i white, exactly for b = α_i
      have hw : (∃ j, χ.colour j = false ∧ Sphi χ (Rphi χ v.root) = -simpleRoot j) ↔
          ∃ j, χ.colour j = false ∧ v.root = simpleRoot j := by
        rw [(F49.BaseApi.tau_eq16 cs χ).2.2.1 _ ha]
        have hneg : ∀ i, χ.colour i = false → CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) = -simpleRoot i :=
          fun i hi => F20.TauApi.TauInt.prod_simpleRoot_self cs (F44.Bridge.to20 χ) hi
        constructor
        · rintro ⟨j, hj, he⟩
          refine ⟨j, hj, ?_⟩
          unfold F49.tauC at he
          split_ifs at he with hc
          · obtain ⟨i, hi, hv'⟩ := hc
            rw [hv'] at he
            have hij := F44.Vert.simpleRoot_injective (neg_injective he)
            subst hij
            exact absurd hj hi
          · have h3 := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod false)) he
            rw [map_neg, hneg j hj, neg_neg, F47.OptApi.prod_prod_apply] at h3
            exact h3
        · rintro ⟨j, hj, he⟩
          refine ⟨j, hj, ?_⟩
          unfold F49.tauC
          rw [ite_eq_right, he, hneg j hj]
          rintro ⟨i, -, he'⟩
          rw [he] at he'
          have := congrArg (fun z : B →₀ ℝ => z j) he'
          simp only [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply, if_true] at this
          split_ifs at this <;> norm_num at this
      simp only [hw]
      have hex : ¬((∃ j, χ.colour j = false ∧ v.root = simpleRoot j) ∧ ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j) := by
        rintro ⟨⟨j, hj, he⟩, i, hi, he'⟩
        rw [he] at he'
        have := congrArg (fun z : B →₀ ℝ => z j) he'
        simp only [simpleRoot, Finsupp.neg_apply, Finsupp.single_apply, if_true] at this
        split_ifs at this <;> norm_num at this
      by_cases e1 : ∃ j, χ.colour j = false ∧ v.root = simpleRoot j <;>
        by_cases e2 : ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j
      · exact absurd ⟨e1, e2⟩ hex
      · simp only [e1, e2, if_true, if_false, true_or]
      · simp only [e1, e2, if_true, if_false, or_true]
      · simp only [e1, e2, if_false, or_self, neg_neg]

end HXP4R61Aux

theorem P4R61.unitProof_P4R61 : P4R61.UNIT_P4R61 := HXP4R61Aux.main
