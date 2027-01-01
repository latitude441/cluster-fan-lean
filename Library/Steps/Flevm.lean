/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.A3easy
public import Library.Steps.R3even
public import Library.Steps.Viii11m

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FLEVM

/-! ## Statement -/

open F1 F16 FUSS P1OF R3EVEN FUSSRAY VIII11M A3EASY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `K` is the complex `CPF^(m)(W)_Y` of the print: its faces are the finite sets of classes `[x; y]` that lie in a facet of `CPF^(m)(W)` and all of whose vertices `[x; y]` have `y ∈ Y`.
(The pairs of one class differ in `y` only by the sign, so the condition does not depend on the pair.) -/
def IsCPFY (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) (K : Finset (Finset (Vt B))) : Prop :=
  ∀ F : Finset (Vt B), F ∈ K ↔ (∃ A ∈ Fcs χ st m, (F : Set (Vt B)) ⊆ A) ∧ ∀ v ∈ F, ∀ q ∈ v, q.2 ∈ Y

/-- The power `R^k`, `k ∈ ℤ`: for `k ≥ 0` it is `R` applied `k` times, for `k < 0` it is `R⁻¹ [x; y] = [x[1]; -y]` applied `-k` times. -/
noncomputable def Rz (χ : Bicolouring cs) (st : B → B) : ℤ → Vt B → Vt B
  | Int.ofNat n => (Rm χ st)^[n]
  | Int.negSucc n => (Ri χ st)^[n + 1]

end Defs

/-- **The complex on a flat.** Let `m ≥ 2` and let `Y` be the flat of a set `A` of roots. The complex `CPF^(m)(W)_Y` on the classes `[x; y]` exists and is unique; for `A = ∅` the flat is `V` and the complex is
`CPF^(m)(W)`. There is a choice `p` of a place `x = p a` for each label `a`; for each such choice the map `(a, y) ↦ [p a; -/
def MODELY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, IsStar χ st →
      (∀ A : Set (B →₀ ℝ), ∃! K, IsCPFY χ st m (flat M A) K) ∧
      flat M (∅ : Set (B →₀ ℝ)) = ⊤ ∧ (∀ K, IsCPFY χ st m (flat M ∅) K ↔ IsCPF χ st m K) ∧
      (∃ p : (B →₀ ℝ) × ℕ → ℤ × B, ∀ a ∈ labelsM cs m, PlOf χ m a (p a)) ∧
      ∀ p : (B →₀ ℝ) × ℕ → ℤ × B, (∀ a ∈ labelsM cs m, PlOf χ m a (p a)) → Dict χ st m (Th χ st m p) ∧
        ∀ (A : Set (B →₀ ℝ)) (K : Finset (Finset (Vt B))), IsCPFY χ st m (flat M A) K →
          ∀ F : Finset (Vt B), F ∈ K ↔ ∃ f ∈ cpfL cs χ m, (∀ v ∈ f, v.pt ∈ flat M A) ∧ (F : Set (Vt B)) = Th χ st m p '' (f : Set (FussVtx B))

/-- **The orbit complexes of the reflections for even `m`, for every flat.** Let `W` be finite irreducible, with either colouring, let `m ≥ 2` be even, let `Y` be a flat (the vectors orthogonal to a set `A` of roots) and let `w ∈ W` with
`w Y = Y`. The orbit complexes `K₁` of `S₁ ∘ w` and `K₂` of `S₂ ∘ w` on `CPF^(m)(W)_Y` are pure and Cohen-Macaulay over `ℤ`, with `dim K₁ = dim (Y ∩ ker (w - 1)) - 1` and
`dim K₂ = dim (Y ∩ ker (w + 1)) - 1`. (They are also shellable.) The linear order on the vertices is any one; it only serves to write down complexes.

Source. Corollary 8.3(3) of the paper on the doubled cluster fan, the case of even m.

Hand proof. Let L = mh + 2. The complex of the classes [x; y] with y in Y is isomorphic to a combinatorial model of
the complex over Y. The isomorphism is composed with a power R^k, with k = (L - m)/2 for one reflection and k one
larger for the other; for even m this k is an integer, and with it S_1 and S_2 become the two reflections of the
model. The isomorphism commutes with w. For the model an earlier theorem for even m says that the orbit complexes of
the two reflections composed with w are pure and shellable, of dimension dim(Y cap ker(w-1)) - 1 and dim(Y cap
ker(w+1)) - 1. A shellable complex is Cohen-Macaulay over Z, and all these properties pass through an isomorphism.

Fidelity. Y is the common fixed space of a set of reflections and w Y = Y. The statement gives in addition that the
complexes are shellable. The formal route goes through this shelling; the printed proof uses bounds from linear
independence and a lemma on balanced spheres. The linear order on the vertices is arbitrary.
-/
def COR3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Even m →
    ∀ st : B → B, IsStar χ st → ∀ A : Set (B →₀ ℝ), A ⊆ roots cs → ∀ w : W, (flat M A).map (F16.CoxeterSystem.geometricRepresentation cs w) = flat M A →
      ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPFY χ st m (flat M A) K →
        let K₁ := orbitC K fun v => S1 (Wa cs w v)
        let K₂ := orbitC K fun v => S2 χ st (Wa cs w v)
        (IsPure K₁ ∧ IsCM K₁ ∧ dim K₁ = (Module.finrank ℝ ↥(flat M A ⊓ fixP cs w) : ℤ) - 1 ∧ SHL.Shellable K₁) ∧
        (IsPure K₂ ∧ IsCM K₂ ∧ dim K₂ = (Module.finrank ℝ ↥(flat M A ⊓ fixN cs w) : ℤ) - 1 ∧ SHL.Shellable K₂)

/-- **The other reflections, the powers of `R`.** Let `m ≥ 2` (even or odd). On the vertices of `CPF^(m)(W)` the maps `R^k`, `k ∈ ℤ`, are the powers of `R`, they commute with `W`, and
`R^l S₁ R^(-l) = R^(2l) S₁` and `R^l S₂ R^(-l) = R^(2l-1) S₁` for every `l ∈ ℤ`. -/
def POWERS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, IsStar χ st → ∀ v ∈ Vtx χ st m,
      (Rz χ st 0 v = v ∧ Rz χ st 1 v = Rm χ st v ∧ ∀ k l : ℤ, Rz χ st l v ∈ Vtx χ st m ∧ Rz χ st (k + l) v = Rz χ st k (Rz χ st l v)) ∧
      (∀ (k : ℤ) (w : W), Rz χ st k (Wa cs w v) = Wa cs w (Rz χ st k v)) ∧
      ∀ l : ℤ, Rz χ st l (S1 (Rz χ st (-l) v)) = Rz χ st (2 * l) (S1 v) ∧ Rz χ st l (S2 χ st (Rz χ st (-l) v)) = Rz χ st (2 * l - 1) (S1 v)

/-- **The other reflections, the orbit complexes.** Let `m ≥ 2` (even or odd), `w ∈ W` and `k ∈ ℤ`. The orbit complex of `R^k S₁ ∘ w` on `CPF^(m)(W)` is isomorphic to the orbit complex `K₁` of `S₁ ∘ w` if `k` is
even, and to the orbit complex `K₂` of `S₂ ∘ w` if `k` is odd. -/
def OTHER : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, IsStar χ st → ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPF χ st m K → ∀ (w : W) (k : ℤ),
      (Even k → SimpIso (orbitC K fun v => Rz χ st k (S1 (Wa cs w v))) (orbitC K fun v => S1 (Wa cs w v))) ∧
      (Odd k → SimpIso (orbitC K fun v => Rz χ st k (S1 (Wa cs w v))) (orbitC K fun v => S2 χ st (Wa cs w v)))

/-- **The same on a flat** (not in the print, which has only `Y = V`): for each flat `Y` and each `w` with `w Y = Y` the isomorphisms hold for the orbit complexes on `CPF^(m)(W)_Y`. -/
def OTHERY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, IsStar χ st → ∀ A : Set (B →₀ ℝ), A ⊆ roots cs → ∀ w : W, (flat M A).map (F16.CoxeterSystem.geometricRepresentation cs w) = flat M A →
      ∀ [LinearOrder (Vt B)] (K : Finset (Finset (Vt B))), IsCPFY χ st m (flat M A) K → ∀ k : ℤ,
        (Even k → SimpIso (orbitC K fun v => Rz χ st k (S1 (Wa cs w v))) (orbitC K fun v => S1 (Wa cs w v))) ∧
        (Odd k → SimpIso (orbitC K fun v => Rz χ st k (S1 (Wa cs w v))) (orbitC K fun v => S2 χ st (Wa cs w v)))

def UNIT_FLEVM : Prop := MODELY ∧ COR3 ∧ POWERS ∧ OTHER ∧ OTHERY

end FLEVM

/-! ## Proofs -/

namespace FLEVM

open F1 F16 FUSS P1OF R3EVEN FUSSRAY VIII11M A3EASY

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-! ### The maps keep the condition on the points -/

section Pts
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (Y : Submodule ℝ (B →₀ ℝ))

/-- all points of the class are in `Y` -/
def Pt (v : Vt B) : Prop := ∀ q ∈ v, q.2 ∈ Y

omit [Fintype B] in
theorem pt_img {f : ℤ × B → ℤ × B} {v : Vt B} : Pt Y ((fun q => (f q.1, -q.2)) '' v) ↔ Pt Y v :=
  ⟨fun h q hq => (Submodule.neg_mem_iff Y).1 (h _ ⟨q, hq, rfl⟩), fun h => by rintro _ ⟨q, hq, rfl⟩; exact (Submodule.neg_mem_iff Y).2 (h q hq)⟩

theorem pt_R {v : Vt B} : Pt Y (Rm χ st v) ↔ Pt Y v := pt_img Y
theorem pt_Ri {v : Vt B} : Pt Y (Ri χ st v) ↔ Pt Y v := pt_img Y
omit [Fintype B] in
theorem pt_S1 {v : Vt B} : Pt Y (S1 v) ↔ Pt Y v := ⟨fun h q hq => h (br q.1, q.2) ⟨q, hq, rfl⟩, fun h => by rintro _ ⟨q, hq, rfl⟩; exact h q hq⟩
theorem S2_Ri (v : Vt B) : S2 χ st v = Ri χ st (S1 v) := by unfold S2 Ri S1; rw [Set.image_image]
theorem pt_S2 {v : Vt B} : Pt Y (S2 χ st v) ↔ Pt Y v := by rw [S2_Ri, pt_Ri, pt_S1]

omit [Fintype B] in
theorem pt_W {w : W} (hw : Y.map (F16.CoxeterSystem.geometricRepresentation cs w) = Y) {v : Vt B} (h : Pt Y v) : Pt Y (Wa cs w v) := by
  rintro _ ⟨q, hq, rfl⟩
  have := Submodule.mem_map_of_mem (f := F16.CoxeterSystem.geometricRepresentation cs w) (h q hq)
  rwa [hw] at this

theorem pt_Rz (k : ℤ) {v : Vt B} : Pt Y (Rz χ st k v) ↔ Pt Y v := by
  have it : ∀ f : Vt B → Vt B, (∀ v, Pt Y (f v) ↔ Pt Y v) → ∀ n v, Pt Y (f^[n] v) ↔ Pt Y v := fun f hf n => by
    induction n with
    | zero => exact fun v => Iff.rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', hf, ih]
  cases k with
  | ofNat n => exact it _ (fun v => pt_R χ st Y) n v
  | negSucc n => exact it _ (fun v => pt_Ri χ st Y) (n + 1) v

/-- the powers of `R` commute with `w` -/
theorem Rz_W (k : ℤ) (w : W) (v : Vt B) : Rz χ st k (Wa cs w v) = Wa cs w (Rz χ st k v) := by
  have it : ∀ f : Vt B → Vt B, (∀ v, f (Wa cs w v) = Wa cs w (f v)) → ∀ n v, f^[n] (Wa cs w v) = Wa cs w (f^[n] v) := fun f hf n => by
    induction n with
    | zero => exact fun v => rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hf]
  have im : ∀ (f : ℤ × B → ℤ × B) (v : Vt B), (fun q : (ℤ × B) × (B →₀ ℝ) => (f q.1, -q.2)) '' (Wa cs w v) = Wa cs w ((fun q => (f q.1, -q.2)) '' v) := fun f v => by
    unfold Wa
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun q _ => by dsimp only; rw [map_neg]
  cases k with
  | ofNat n => exact it _ (im _) n v
  | negSucc n => exact it _ (im _) (n + 1) v

end Pts

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B} (hst : IsStar χ st)

local notation "XX" => cpfL cs χ m

/-! ### The dictionary for each choice of places, with the points -/

include hM hm hst in

theorem dict_th {p : (B →₀ ℝ) × ℕ → ℤ × B} (hp : ∀ a ∈ labelsM cs m, PlOf χ m a (p a)) : Dict χ st m (Th χ st m p) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨-, h14, -, -, -, -, -, -, h19, -, -⟩ := (unitProof_VIII11M cs hM χ m hm).2 st hst
  obtain ⟨-, -, -, hB, -⟩ := h14
  obtain ⟨b1, b2, b3⟩ := hB p hp
  obtain ⟨c0, ⟨cR, -⟩, ⟨cS, -⟩, ⟨cS2, -⟩, cW, cRel, c2, -⟩ := h19
  obtain ⟨r1, r2, -, r4, -⟩ := unitProof_FUSSRAY B W M cs hM χ m hm1
  set Φ := Th χ st m p with hΦ
  have hr : ∀ v ∈ verts XX, rv χ m false (Φ v) = ray χ m false v := fun v hv => by rw [(b3 v hv).1, A3EASY.ray_eq]
  have hi : ∀ v ∈ verts XX, ∀ v' ∈ verts XX, ray χ m false v = ray χ m false v' → v = v' := fun v hv v' hv' h =>
    ((r2 v hv false).2 v' hv' false 1 one_pos (by rw [one_smul]; exact h)).2
  have inj := rv_inj_aux χ b1 hr hi
  have hR : ∀ v ∈ verts XX, fuR χ m v ∈ verts XX := fun v hv => (r1 v hv).2.1
  have hS : ∀ v ∈ verts XX, fuS χ m v ∈ verts XX := fun v hv => (r1 v hv).2.2.1
  have hRk : ∀ k, ∀ v ∈ verts XX, (fuR χ m)^[k] v ∈ verts XX := fun k => by
    induction k with
    | zero => exact fun v hv => hv
    | succ k ih => intro v hv; rw [Function.iterate_succ_apply']; exact hR _ (ih v hv)
  have rot : ∀ v ∈ verts XX, Rm χ st (Φ (fuR χ m v)) = Φ v := fun v hv => by
    have h1 := b1.mapsTo (Finset.mem_coe.2 (hR v hv))
    refine inj _ (cR.mapsTo h1) _ (b1.mapsTo (Finset.mem_coe.2 hv)) ?_
    rw [← (c2 _ h1).2.1, ← (c2 _ h1).1, hr _ (hR v hv), hr v hv]
    have h2 := (r1 v hv).2.2.2.2.1
    have h3 := (r1 _ (hR v hv)).2.2.2.1
    rw [← h3] at h2
    exact h2
  have s1 : ∀ v ∈ verts XX, S1 (Φ v) = Φ ((fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v)) := fun v hv => by
    have h1 := b1.mapsTo (Finset.mem_coe.2 hv)
    have h2 := hRk (m * χ.order + 2 - m) _ (hS v hv)
    refine inj _ (cS.mapsTo h1) _ (b1.mapsTo (Finset.mem_coe.2 h2)) ?_
    rw [← (c2 _ h1).2.2.1, hr _ h2, hr v hv, ← (r1 v hv).2.2.2.2.2.1]
    exact Prod.ext rfl rfl
  refine ⟨b1, fun F => ⟨?_, ?_⟩, ?_, rot, s1, ?_⟩
  · rintro ⟨A, hA, hF⟩
    obtain ⟨f, hf, rfl⟩ := (b2 A).1 hA
    classical
    refine ⟨f.filter fun v => Φ v ∈ F, (X_cx hM χ hm).2 f hf.1 _ (Finset.filter_subset _ _), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := hF hx
      exact ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hv, hx⟩), rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨f', hf', hs, hc⟩ := FUSSFAN.pure' ⟨B, M, W, cs, P1MKB.swapC χ, hM⟩ (χ := χ) rfl hm1 _ hf
    exact ⟨_, (b2 _).2 ⟨f', (fct_card hM χ hm1).2 ⟨hf', hc⟩, rfl⟩, Set.image_mono (Finset.coe_subset.2 hs)⟩
  · intro w v hv
    change cl χ st m _ _ = Wa cs w (cl χ st m _ _)
    rw [(c0 _ _).2.2.2 w, map_smul]; rfl
  · intro v hv
    have h1 := b1.mapsTo (Finset.mem_coe.2 hv)
    have h2 := hRk (m * χ.order + 2 - m) _ (hS v hv)
    refine cR.injOn (cS2.mapsTo h1) (b1.mapsTo (Finset.mem_coe.2 (hRk _ _ (hS v hv)))) ?_
    rw [(cRel _ h1).2.1, Function.iterate_succ_apply', rot _ h2, s1 v hv]

include hM hm hst in
theorem p_ex : ∃ p : (B →₀ ℝ) × ℕ → ℤ × B, ∀ a ∈ labelsM cs m, PlOf χ m a (p a) := by
  obtain ⟨⟨⟨p, hp, -⟩, -⟩, -⟩ := (unitProof_VIII11M cs hM χ m hm).2 st hst
  exact ⟨p, fun a ha => (hp a ha).1⟩

/-- the points of the class `Th p (a, y)` are `y` and `-y`, up to repetition -/
theorem pt_th (p : (B →₀ ℝ) × ℕ → ℤ × B) (Y : Submodule ℝ (B →₀ ℝ)) (v : FussVtx B) : Pt Y (Th χ st m p v) ↔ v.pt ∈ Y := by
  have e : eps χ m (v.root, v.colour) = 1 ∨ eps χ m (v.root, v.colour) = -1 := by
    have e : eps χ m (v.root, v.colour) = (-1 : ℝ) ^ turns χ m v := by unfold eps turns; dsimp only; split_ifs <;> rfl
    rw [e]; exact neg_one_pow_eq_or ℝ _
  have h0 : eps χ m (v.root, v.colour) • v.pt ∈ Y ↔ v.pt ∈ Y := by
    rcases e with e | e <;> rw [e]
    · rw [one_smul]
    · rw [neg_one_smul]; exact Submodule.neg_mem_iff Y
  constructor
  · intro h; exact h0.1 (h _ (cl_self χ _ _))
  · rintro h _ ⟨k, rfl⟩
    dsimp only
    unfold FUSSPL.sgv
    split_ifs
    · exact h0.2 h
    · exact (Submodule.neg_mem_iff Y).2 (h0.2 h)

/-! ### The complex on the flat -/

omit [DecidableEq B] [Finite W] in
theorem cpfy_iff {Y : Submodule ℝ (B →₀ ℝ)} {K K' : Finset (Finset (Vt B))} (hK : IsCPF χ st m K) (hK' : IsCPFY χ st m Y K') (F : Finset (Vt B)) :
    F ∈ K' ↔ F ∈ K ∧ ∀ v ∈ F, Pt Y v := by
  rw [hK' F, hK F]; rfl

include hM hm hst in
theorem full_ex : ∃ K : Finset (Finset (Vt B)), IsCPF χ st m K := by
  obtain ⟨p, hp⟩ := p_ex hM χ hm hst
  exact K_ex χ (dict_th hM χ hm hst hp)

include hM hm hst in
theorem cpfy_ex (Y : Submodule ℝ (B →₀ ℝ)) : ∃! K : Finset (Finset (Vt B)), IsCPFY χ st m Y K := by
  classical
  obtain ⟨K, hK⟩ := full_ex hM χ hm hst
  refine ⟨K.filter fun F => ∀ v ∈ F, Pt Y v, fun F => ?_, fun K' hK' => Finset.ext fun F => ?_⟩
  · rw [Finset.mem_filter, hK F]; rfl
  · rw [cpfy_iff χ hK hK' F, Finset.mem_filter]

section KY
variable [LinearOrder (Vt B)] {Y : Submodule ℝ (B →₀ ℝ)} {K K' : Finset (Finset (Vt B))}

include hM hm hst in
theorem ky_cx (hK : IsCPF χ st m K) (hK' : IsCPFY χ st m Y K') : IsComplex K' ∧ ∀ v, v ∈ verts K' ↔ v ∈ verts K ∧ Pt Y v := by
  have hc := (vK hM χ hm hst hK).1
  have hc' : IsComplex K' := ⟨(cpfy_iff χ hK hK' _).2 ⟨hc.1, by simp⟩, fun s hs t hts =>
    (cpfy_iff χ hK hK' t).2 ⟨hc.2 s ((cpfy_iff χ hK hK' s).1 hs).1 t hts, fun v hv => ((cpfy_iff χ hK hK' s).1 hs).2 v (hts hv)⟩⟩
  refine ⟨hc', fun v => ⟨fun hv => ?_, fun ⟨hv, h⟩ => ?_⟩⟩
  · obtain ⟨s, hs, hvs⟩ := (mem_v hc').1 hv
    obtain ⟨h1, h2⟩ := (cpfy_iff χ hK hK' s).1 hs
    exact ⟨(mem_v hc).2 ⟨s, h1, hvs⟩, h2 v hvs⟩
  · obtain ⟨s, hs, hvs⟩ := (mem_v hc).1 hv
    refine (mem_v hc').2 ⟨{v}, (cpfy_iff χ hK hK' _).2 ⟨hc.2 s hs _ (Finset.singleton_subset_iff.2 hvs), fun u hu => ?_⟩, Finset.mem_singleton_self v⟩
    rw [Finset.mem_singleton.1 hu]; exact h

end KY

/-! ### The powers of `R` on the vertices -/

section Pow
include hM hst

theorem Rz_v (k : ℤ) {v : Vt B} (hv : v ∈ Vtx χ st m) : Rz χ st k v ∈ Vtx χ st m := by
  have it : ∀ f : Vt B → Vt B, (∀ v ∈ Vtx χ st m, f v ∈ Vtx χ st m) → ∀ n, f^[n] v ∈ Vtx χ st m := fun f hf n => by
    induction n with
    | zero => exact hv
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  cases k with
  | ofNat n => exact it _ (fun _ h => vR hM χ hst h) n
  | negSucc n => exact it _ (fun _ h => vRi hM χ hst h) (n + 1)

theorem Rz_succ (k : ℤ) {v : Vt B} (hv : v ∈ Vtx χ st m) : Rz χ st (k + 1) v = Rm χ st (Rz χ st k v) := by
  cases k with
  | ofNat n => exact Function.iterate_succ_apply' (Rm χ st) n v
  | negSucc n =>
    cases n with
    | zero => exact (R_Ri hM χ hst hv).symm
    | succ n =>
      have e : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := by rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      rw [e]
      change (Ri χ st)^[n + 1] v = Rm χ st ((Ri χ st)^[n + 1 + 1] v)
      rw [Function.iterate_succ_apply' (Ri χ st) (n + 1) v]
      exact (R_Ri hM χ hst (Rz_v hM χ hst (Int.negSucc n) hv)).symm

theorem Rz_pred (k : ℤ) {v : Vt B} (hv : v ∈ Vtx χ st m) : Rz χ st (k - 1) v = Ri χ st (Rz χ st k v) := by
  have h := Rz_succ hM χ hst (k - 1) hv
  rw [sub_add_cancel] at h
  rw [h, Ri_R hM χ hst (Rz_v hM χ hst _ hv)]

theorem Rz_add (k l : ℤ) {v : Vt B} (hv : v ∈ Vtx χ st m) : Rz χ st (k + l) v = Rz χ st k (Rz χ st l v) := by
  induction k using Int.induction_on with
  | zero => rw [zero_add]; rfl
  | succ k ih => rw [show (k : ℤ) + 1 + l = k + l + 1 by ring, Rz_succ hM χ hst _ hv, ih, Rz_succ hM χ hst _ (Rz_v hM χ hst l hv)]
  | pred k ih => rw [show -(k : ℤ) - 1 + l = -k + l - 1 by ring, Rz_pred hM χ hst _ hv, ih, Rz_pred hM χ hst _ (Rz_v hM χ hst l hv)]

/-- `S₁ R^k = R^(-k) S₁` -/
theorem S1_Rz (k : ℤ) {v : Vt B} (hv : v ∈ Vtx χ st m) : S1 (Rz χ st k v) = Rz χ st (-k) (S1 v) := by
  have hv' := vS1 hM χ hv
  have one : ∀ u ∈ Vtx χ st m, S1 (Rm χ st u) = Ri χ st (S1 u) := fun u hu => by
    have h := S1RS1 hM χ hst (vS1 hM χ hu)
    rwa [S1_S1 χ hu] at h
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [Rz_succ hM χ hst _ hv, one _ (Rz_v hM χ hst _ hv), ih, show -((k : ℤ) + 1) = -k - 1 by ring, Rz_pred hM χ hst _ hv']
  | pred k ih =>
    have hu := Rz_v hM χ hst (-(k : ℤ) - 1) hv
    have h1 := Rz_succ hM χ hst (-(k : ℤ) - 1) hv
    rw [sub_add_cancel] at h1
    rw [h1, one _ hu] at ih
    rw [show -(-(k : ℤ) - 1) = - -(k : ℤ) + 1 by ring, Rz_succ hM χ hst _ hv', ← ih, R_Ri hM χ hst (vS1 hM χ hu)]

omit hM hst [DecidableEq B] [Finite W] in
theorem S2_Rz (v : Vt B) : S2 χ st v = Rz χ st (-1) (S1 v) := S2_Ri χ st v

include hm in
theorem aut_Rz (k : ℤ) : IsAut χ st m (Rz χ st k) := by
  have hm1 : 1 ≤ m := by omega
  have it : ∀ f : Vt B → Vt B, (∀ A ∈ Fcs χ st m, f '' A ∈ Fcs χ st m) → ∀ n, ∀ A ∈ Fcs χ st m, f^[n] '' A ∈ Fcs χ st m := fun f hf n => by
    induction n with
    | zero => intro A hA; rw [Function.iterate_zero, Set.image_id]; exact hA
    | succ n ih => intro A hA; rw [Function.iterate_succ', Set.image_comp]; exact hf _ (ih A hA)
  have hF : ∀ k : ℤ, ∀ A ∈ Fcs χ st m, Rz χ st k '' A ∈ Fcs χ st m := fun k => by
    cases k with
    | ofNat n => exact it _ (fun _ h => fcs_R hM χ hm1 hst h) n
    | negSucc n => exact it _ (fun _ h => fcs_Ri hM χ hm1 hst h) (n + 1)
  refine aut_gen χ (ψ := Rz χ st (-k)) (fun _ h => Rz_v hM χ hst k h) (fun _ h => Rz_v hM χ hst (-k) h) (fun v h => ?_) (fun v h => ?_) (hF k) (hF (-k))
  · rw [← Rz_add hM χ hst _ _ h, neg_add_cancel]; rfl
  · rw [← Rz_add hM χ hst _ _ h, add_neg_cancel]; rfl

end Pow

/-! ### The orbit complexes of `R^k S₁ w` -/

include hM hm hst in
/-- transport along a power of `R` -/
theorem go [LinearOrder (Vt B)] {Y : Submodule ℝ (B →₀ ℝ)} {K : Finset (Finset (Vt B))} (hK : IsCPFY χ st m Y K) (l : ℤ) {T T' : Vt B → Vt B}
    (hT : ∀ A ∈ Fcs χ st m, T '' A ∈ Fcs χ st m) (hP : ∀ v, Pt Y v → Pt Y (T v)) (hc : ∀ v ∈ Vtx χ st m, T' (Rz χ st l v) = Rz χ st l (T v)) :
    SimpIso (orbitC K T) (orbitC K T') := by
  obtain ⟨K₀, hK₀⟩ := full_ex hM χ hm hst
  obtain ⟨hcx, hv⟩ := ky_cx hM χ hm hst hK₀ hK
  have hV := (vK hM χ hm hst hK₀).2
  have ha := aut_Rz hM χ hm hst l
  refine (orb_trans hcx (Rz χ st l) (ha.1.injOn.mono fun v h => hV v ((hv v).1 (Finset.mem_coe.1 h)).1) (fun F => ?_)
    (fun v h => (hv _).2 ⟨kv hM χ hm hst hK₀ hT ((hv v).1 h).1, hP v ((hv v).1 h).2⟩) fun v h => hc v (hV v ((hv v).1 h).1)).2
  rw [cpfy_iff χ hK₀ hK F, aut_K hM χ hm hst hK₀ ha F]
  constructor
  · rintro ⟨⟨s, hs, e⟩, h⟩
    refine ⟨s, (cpfy_iff χ hK₀ hK s).2 ⟨hs, fun v hvs => (pt_Rz χ st Y l).1 (h _ ?_)⟩, e⟩
    exact Finset.mem_coe.1 (by rw [e]; exact ⟨v, hvs, rfl⟩)
  · rintro ⟨s, hs, e⟩
    obtain ⟨h1, h2⟩ := (cpfy_iff χ hK₀ hK s).1 hs
    refine ⟨⟨s, h1, e⟩, fun v hvF => ?_⟩
    have hvF' := Finset.mem_coe.2 hvF
    rw [e] at hvF'
    obtain ⟨u, hu, rfl⟩ := hvF'
    exact (pt_Rz χ st Y l).2 (h2 u hu)

include hM hm hst in
theorem other [LinearOrder (Vt B)] {Y : Submodule ℝ (B →₀ ℝ)} {K : Finset (Finset (Vt B))} (hK : IsCPFY χ st m Y K) {w : W}
    (hw : Y.map (F16.CoxeterSystem.geometricRepresentation cs w) = Y) (k : ℤ) :
    (Even k → SimpIso (orbitC K fun v => Rz χ st k (S1 (Wa cs w v))) (orbitC K fun v => S1 (Wa cs w v))) ∧
    (Odd k → SimpIso (orbitC K fun v => Rz χ st k (S1 (Wa cs w v))) (orbitC K fun v => S2 χ st (Wa cs w v))) := by
  have hT : ∀ A ∈ Fcs χ st m, (fun v => Rz χ st k (S1 (Wa cs w v))) '' A ∈ Fcs χ st m := fun A hA => by
    have h1 := fcs_S1 hM χ (by omega : 1 ≤ m) hst (fcs_W χ w hA)
    have h2 := ((aut_Rz hM χ hm hst k).2 _ (fcs_vtx χ h1)).1 h1
    rwa [Set.image_image, Set.image_image] at h2
  have hP : ∀ v, Pt Y v → Pt Y (Rz χ st k (S1 (Wa cs w v))) := fun v h => (pt_Rz χ st Y k).2 ((pt_S1 Y).2 (pt_W Y hw h))
  have vW : ∀ v ∈ Vtx χ st m, Wa cs w v ∈ Vtx χ st m := fun v hv =>
    by obtain ⟨x, g, hx, rfl⟩ := hv; exact ⟨x, w * g, hx, by rw [Wa_cl, rho_mul]⟩
  constructor
  · rintro ⟨l, rfl⟩
    refine go hM χ hm hst hK (-l) hT hP fun v hv => ?_
    have h1 := vS1 hM χ (vW v hv)
    rw [← Rz_W, S1_Rz hM χ hst _ (vW v hv), ← Rz_add hM χ hst _ _ h1]
    congr 1; ring
  · rintro ⟨l, rfl⟩
    refine go hM χ hm hst hK (-l - 1) hT hP fun v hv => ?_
    have h1 := vS1 hM χ (vW v hv)
    rw [← Rz_W, S2_Rz, S1_Rz hM χ hst _ (vW v hv), ← Rz_add hM χ hst _ _ h1, ← Rz_add hM χ hst _ _ h1]
    congr 1; ring

/-! ### Even `m`, a flat `Y` -/

omit [Finite W] [DecidableEq B] in
theorem fuR_pt (Y : Submodule ℝ (B →₀ ℝ)) (v : FussVtx B) : (fuR χ m v).pt ∈ Y ↔ v.pt ∈ Y := by
  unfold fuR; split_ifs <;> first | exact Iff.rfl | exact Submodule.neg_mem_iff Y

omit [Finite W] [DecidableEq B] in
theorem fuS_pt (Y : Submodule ℝ (B →₀ ℝ)) (v : FussVtx B) : (fuS χ m v).pt ∈ Y ↔ v.pt ∈ Y := by
  unfold fuS; split_ifs <;> first | exact Iff.rfl | exact Submodule.neg_mem_iff Y

omit [Finite W] [DecidableEq B] in
theorem fuRk_pt (Y : Submodule ℝ (B →₀ ℝ)) (k : ℕ) (v : FussVtx B) : ((fuR χ m)^[k] v).pt ∈ Y ↔ v.pt ∈ Y := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => rw [Function.iterate_succ_apply', fuR_pt, ih]

omit [DecidableEq B] in
open Classical in
theorem mem_Y {A : Set (B →₀ ℝ)} {f : Finset (FussVtx B)} : f ∈ cpfmY cs χ m A ↔ f ∈ XX ∧ ∀ v ∈ f, v.pt ∈ flat M A := by
  unfold cpfmY; exact Finset.mem_filter

include hM hm in
theorem Y_cx (A : Set (B →₀ ℝ)) : IsComplex (cpfmY cs χ m A) ∧ ∀ v, v ∈ verts (cpfmY cs χ m A) ↔ v ∈ verts XX ∧ v.pt ∈ flat M A := by
  have hc := X_cx hM χ hm
  have hc' : IsComplex (cpfmY cs χ m A) := ⟨(mem_Y χ).2 ⟨hc.1, by simp⟩, fun s hs t hts => (mem_Y χ).2 ⟨hc.2 s ((mem_Y χ).1 hs).1 t hts, fun v hv => ((mem_Y χ).1 hs).2 v (hts hv)⟩⟩
  refine ⟨hc', fun v => ⟨fun hv => ?_, fun ⟨hv, h⟩ => ?_⟩⟩
  · obtain ⟨s, hs, hvs⟩ := (mem_v hc').1 hv
    exact ⟨(mem_v hc).2 ⟨s, ((mem_Y χ).1 hs).1, hvs⟩, ((mem_Y χ).1 hs).2 v hvs⟩
  · obtain ⟨s, hs, hvs⟩ := (mem_v hc).1 hv
    refine (mem_v hc').2 ⟨{v}, (mem_Y χ).2 ⟨hc.2 s hs _ (Finset.singleton_subset_iff.2 hvs), fun u hu => ?_⟩, Finset.mem_singleton_self v⟩
    rw [Finset.mem_singleton.1 hu]; exact h

include hM hm hst in
/-- the faces of `CPF^(m)(W)_Y` through `Th p ∘ R^k` -/
theorem KY_face {p : (B →₀ ℝ) × ℕ → ℤ × B} (hp : ∀ a ∈ labelsM cs m, PlOf χ m a (p a)) [LinearOrder (Vt B)] {A : Set (B →₀ ℝ)} {K : Finset (Finset (Vt B))}
    (hK : IsCPFY χ st m (flat M A) K) (k : ℕ) (F : Finset (Vt B)) :
    F ∈ K ↔ ∃ s ∈ cpfmY cs χ m A, (F : Set (Vt B)) = (fun v => Th χ st m p ((fuR χ m)^[k] v)) '' (s : Set (FussVtx B)) := by
  obtain ⟨K₀, hK₀⟩ := full_ex hM χ hm hst
  have hpt : ∀ v, Pt (flat M A) (Th χ st m p ((fuR χ m)^[k] v)) ↔ v.pt ∈ flat M A := fun v => by rw [pt_th, fuRk_pt]
  rw [cpfy_iff χ hK₀ hK F, K_face hM χ hm (dict_th hM χ hm hst hp) hst hK₀ k F]
  constructor
  · rintro ⟨⟨s, hs, e⟩, h⟩
    refine ⟨s, (mem_Y χ).2 ⟨hs, fun v hvs => (hpt v).1 (h _ ?_)⟩, e⟩
    exact Finset.mem_coe.1 (by rw [e]; exact ⟨v, hvs, rfl⟩)
  · rintro ⟨s, hs, e⟩
    obtain ⟨h1, h2⟩ := (mem_Y χ).1 hs
    refine ⟨⟨s, h1, e⟩, fun v hvF => ?_⟩
    have hvF' := Finset.mem_coe.2 hvF
    rw [e] at hvF'
    obtain ⟨u, hu, rfl⟩ := hvF'
    exact (hpt u).2 (h2 u hu)

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem eigY_eq (A : Set (B →₀ ℝ)) (w : W) : eigY cs A 1 w = flat M A ⊓ fixP cs w ∧ eigY cs A (-1) w = flat M A ⊓ fixN cs w := by
  have h := eigY_none (cs := cs) w
  unfold eigY at h ⊢
  have h0 : flat M (∅ : Set (B →₀ ℝ)) = ⊤ := eq_top_iff.2 fun v _ r hr => absurd hr (Set.notMem_empty r)
  rw [h0, top_inf_eq, top_inf_eq] at h
  rw [h.1, h.2]; exact ⟨rfl, rfl⟩

/-- pure, Cohen-Macaulay, of dimension `d - 1`, shellable -/
theorem fin_tr {V U : Type} [LinearOrder V] [LinearOrder U] {X : Finset (Finset V)} {X' : Finset (Finset U)} {d : ℕ} (h : PureShell X d) (hc : IsComplex X') (hi : SimpIso X X') :
    IsPure X' ∧ IsCM X' ∧ dim X' = (d : ℤ) - 1 ∧ SHL.Shellable X' := by
  obtain ⟨h1, h2, h3⟩ := PSD_iso h.1 hc hi ⟨shell_pure h.2.1, h.2.1, by linarith [h.2.2.1]⟩
  exact ⟨h1, SHCM.unitProof_SHCM.{0, 0}.2.1 U X' h2, h3, h2⟩

include hM hm hst in
theorem cor3 (he : Even m) {A : Set (B →₀ ℝ)} (hA : A ⊆ roots cs) {w : W} (hw : (flat M A).map (F16.CoxeterSystem.geometricRepresentation cs w) = flat M A)
    [LinearOrder (Vt B)] {K : Finset (Finset (Vt B))} (hK : IsCPFY χ st m (flat M A) K) :
    (IsPure (orbitC K fun v => S1 (Wa cs w v)) ∧ IsCM (orbitC K fun v => S1 (Wa cs w v)) ∧
      dim (orbitC K fun v => S1 (Wa cs w v)) = (Module.finrank ℝ ↥(flat M A ⊓ fixP cs w) : ℤ) - 1 ∧ SHL.Shellable (orbitC K fun v => S1 (Wa cs w v))) ∧
    (IsPure (orbitC K fun v => S2 χ st (Wa cs w v)) ∧ IsCM (orbitC K fun v => S2 χ st (Wa cs w v)) ∧
      dim (orbitC K fun v => S2 χ st (Wa cs w v)) = (Module.finrank ℝ ↥(flat M A ⊓ fixN cs w) : ℤ) - 1 ∧ SHL.Shellable (orbitC K fun v => S2 χ st (Wa cs w v))) := by
  obtain ⟨p, hp⟩ := p_ex hM χ hm hst
  have hD := dict_th hM χ hm hst hp
  have hw' : ∀ v ∈ flat M A, F16.CoxeterSystem.geometricRepresentation cs w v ∈ flat M A := fun v hv => by
    have := Submodule.mem_map_of_mem (f := F16.CoxeterSystem.geometricRepresentation cs w) hv
    rwa [hw] at this
  obtain ⟨hX, hV⟩ := Y_cx hM χ hm A
  have hf : ∀ k, Set.InjOn (fun v => Th χ st m p ((fuR χ m)^[k] v)) (verts (cpfmY cs χ m A) : Set (FussVtx B)) := fun k v hv v' hv' h => by
    have a := ((hV v).1 (Finset.mem_coe.1 hv)).1
    have a' := ((hV v').1 (Finset.mem_coe.1 hv')).1
    exact Rk_inj hM χ hm k a a' (hD.bij.injOn (Finset.mem_coe.2 (Rk_v hM χ hm k a)) (Finset.mem_coe.2 (Rk_v hM χ hm k a')) h)
  have a1 := orb_trans hX _ (hf ((m * χ.order + 2 - m) / 2)) (KY_face hM χ hm hst hp hK _) (T := fun v => fuS χ m (fuAct cs w v)) (T' := fun v => S1 (Wa cs w v))
    (fun v hv => by
      obtain ⟨h1, h2⟩ := (hV v).1 hv
      exact (hV _).2 ⟨S_v hM χ hm (W_v hM χ hm w h1), (fuS_pt χ _ _).2 (hw' _ h2)⟩) fun v hv => by
      have hv := ((hV v).1 hv).1
      rw [← hD.act w _ (Rk_v hM χ hm _ hv), ← comm_of hM χ hm hD hst w hv, (conj hM χ hm hD he (W_v hM χ hm w hv)).1]
  have a2 := orb_trans hX _ (hf ((m * χ.order + 2 - m) / 2 + 1)) (KY_face hM χ hm hst hp hK _) (T := fun v => fuT χ m (fuAct cs w v)) (T' := fun v => S2 χ st (Wa cs w v))
    (fun v hv => by
      obtain ⟨h1, h2⟩ := (hV v).1 hv
      exact (hV _).2 ⟨S_v hM χ hm (R_v hM χ hm (W_v hM χ hm w h1)), (fuS_pt χ _ _).2 ((fuR_pt χ _ _).2 (hw' _ h2))⟩) fun v hv => by
      have hv := ((hV v).1 hv).1
      rw [← hD.act w _ (Rk_v hM χ hm _ hv), ← comm_of hM χ hm hD hst w hv, (conj hM χ hm hD he (W_v hM χ hm w hv)).2]
  have h1 := unitProof_R3EVEN.1 B W M cs hM χ m (by omega) he A hA w hw'
  have h2 := unitProof_R3EVEN.2 B W M cs hM χ m (by omega) he A hA w hw'
  rw [(eigY_eq A w).1] at h1
  rw [(eigY_eq A w).2] at h2
  exact ⟨fin_tr h1 a1.1 a1.2, fin_tr h2 a2.1 a2.2⟩

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem flat_none : flat M (∅ : Set (B →₀ ℝ)) = ⊤ := eq_top_iff.2 fun _ _ r hr => absurd hr (Set.notMem_empty r)

omit [DecidableEq B] [Finite W] in
theorem cpfy_none (K : Finset (Finset (Vt B))) : IsCPFY χ st m (flat M ∅) K ↔ IsCPF χ st m K := by
  rw [flat_none]
  exact forall_congr' fun F => iff_congr Iff.rfl (and_iff_left fun _ _ _ _ => Submodule.mem_top)

end Main

theorem modely : MODELY := by
  intro B W _ _ M _ _ cs hM χ m hm st hst
  classical
  refine ⟨fun A => cpfy_ex hM χ hm hst _, flat_none, cpfy_none χ, p_ex hM χ hm hst, fun p hp => ⟨dict_th hM χ hm hst hp, fun A K hK F => ?_⟩⟩
  let _ : LinearOrder (Vt B) := linearOrderOfSTO WellOrderingRel
  rw [KY_face hM χ hm hst hp hK 0 F]
  exact exists_congr fun s => by rw [mem_Y, and_assoc]; rfl

theorem powers : POWERS := by
  intro B W _ _ M _ _ cs hM χ m hm st hst v hv
  have h1 := vS1 hM χ hv
  refine ⟨⟨rfl, rfl, fun k l => ⟨Rz_v hM χ hst l hv, Rz_add hM χ hst k l hv⟩⟩, fun k w => Rz_W χ st k w v, fun l => ⟨?_, ?_⟩⟩
  · rw [S1_Rz hM χ hst _ hv, ← Rz_add hM χ hst _ _ h1]; congr 1; ring
  · rw [S2_Rz, S1_Rz hM χ hst _ hv, ← Rz_add hM χ hst _ _ h1, ← Rz_add hM χ hst _ _ h1]; congr 1; ring

theorem unitProof_FLEVM : UNIT_FLEVM :=
  ⟨modely,
    fun B W _ _ M _ _ cs hM χ m hm he st hst A hA w hw _ K hK => cor3 hM χ hm hst he hA hw hK,
    powers,
    fun B W _ _ M _ _ cs hM χ m hm st hst _ K hK w k => other hM χ hm hst ((cpfy_none χ K).2 hK) (by rw [flat_none]; exact Submodule.map_top _ |>.trans (LinearMap.range_eq_top.2 fun x => ⟨F16.CoxeterSystem.geometricRepresentation cs w⁻¹ x, by rw [← rho_mul, mul_inv_cancel, rho_one]⟩)) k,
    fun B W _ _ M _ _ cs hM χ m hm st hst A hA w hw _ K hK k => other hM χ hm hst hK hw k⟩

end FLEVM
