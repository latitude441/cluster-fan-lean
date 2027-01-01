/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanreal
public import Library.Base060.Main
public import Library.Base074.Act
public import Library.StepsJ.Ls44m.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANPOLY

open F1 F16 F74 F76 FANZETA

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `f` is linear on each cone of the doubled cluster fan. -/
def LinearOnCones (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) : Prop :=
  ∀ K ∈ cones cs χ ω k, ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z ∈ K, f z = L z

/-- `f` is convex, in the form for functions that are linear on cones: `f (z + z') ≤ f z + f z'`. -/
def Subadd (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) : Prop := ∀ z z', f (z + z') ≤ f z + f z'

/-- `f` is strictly convex on the fan: `f (z + z') ≤ f z + f z'`, with equality only if `z` and `z'` lie in a common cone of the fan. -/
def StrictlyConvex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) : Prop :=
  Subadd f ∧ ∀ z z', f (z + z') = f z + f z' → ∃ K ∈ cones cs χ ω k, z ∈ K ∧ z' ∈ K

/-- `P` has the cones of the fan as the cones over its faces: for each maximal cone there is a linear function `L` with `L ≤ 1` on `P` such that the cone consists
of the nonnegative multiples of the points `p` of `P` with `L p = 1`. (For a convex polytope with `0` in its interior: the fan is the fan of the faces.) -/
def IsFaceFanOf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (P : Set ((B →₀ ℝ) × (B →₀ ℝ))) : Prop :=
  ∀ c ∈ facets (Xi cs χ ω k), ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ p ∈ P, L p ≤ 1) ∧
    coneOf (xiRay χ k) c = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ P, L p = 1 ∧ z = t • p}

/-- The set `P` of linear functions has the fan as its normal fan: each maximal cone is the set of the vectors `z` at which some `p` in `P` has the largest value
of all elements of `P`. (For a convex polytope `P` in the dual space: the fan is the normal fan.) -/
def IsNormalFanOf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (P : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ)) : Prop :=
  ∀ c ∈ facets (Xi cs χ ω k), ∃ p ∈ P, coneOf (xiRay χ k) c = {z | ∀ q ∈ P, q z ≤ p z}

end Defs

/-- The Coxeter matrix of type `D_4`: the node `1` is joined to the nodes `0`, `2` and `3`. (The matrix `CoxeterMatrix.D 4` of Mathlib is not used: at this
version it also has the entry `3` at the pair `(2, 3)`, so it is not of type `D_4`.) -/
def D4 : _root_.CoxeterMatrix (Fin 4) where
  M := !![1, 3, 2, 2;
          3, 1, 3, 3;
          2, 3, 1, 2;
          2, 3, 2, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal := by intro i j; fin_cases i <;> fin_cases j <;> simp

/-- The four statements for the Coxeter matrix `M`. For every finite Coxeter system with the matrix `M`, every colouring, the fundamental weights and every
decoration: (1) a convex function that is linear on each cone of the doubled cluster fan is linear; (2) no strictly convex function is linear on each cone;
(3) the fan is not the fan of the faces of a convex polytope; (4) the fan is not the normal fan of a convex polytope. In (3) and (4) the set `P` is arbitrary. -/
def IsRigid {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
    (∀ f, LinearOnCones cs χ ω k f → Subadd f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
    (¬ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P

/-- the four statements hold for the types `D_4` and `H_3`. (`CoxeterMatrix.H₃` is the matrix of Mathlib: orders `3` at `(0, 1)`, `5` at `(1, 2)`, `2` at `(0, 2)`.) -/
def UNIT_FANPOLY : Prop := IsRigid D4 ∧ IsRigid _root_.CoxeterMatrix.H₃

end FANPOLY

namespace FANPOLY

open F1 F16 F74 F76 FANZETA FANREAL
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Avg
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem zpw_lin (n : ℤ) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ n (z + z') = zpw χ n z + zpw χ n z' := by
  rw [zpw_eq, zpw_eq, zpw_eq, map_add]

theorem zpw_smul (n : ℤ) (r : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ n (r • z) = r • zpw χ n z := by
  rw [zpw_eq, zpw_eq, map_smul]

theorem wmul_lin (w : W) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : wmul cs w (z + z') = wmul cs w z + wmul cs w z' := by
  simp [wmul]

theorem wmul_zpw (w : W) (n : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : wmul cs w (zpw χ n z) = zpw χ n (wmul cs w z) := by
  simp [wmul, zpw]

theorem wmul_mul (w w' : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : wmul cs (w * w') z = wmul cs w (wmul cs w' z) := by
  simp [wmul]

theorem zpw_half (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ (χ.order + 2 : ℕ) z = -z := by
  have h : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  have e : ((((χ.order + 2 : ℕ) : ℤ)) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = Real.pi := by
    push_cast; field_simp
  unfold zpw
  rw [e, Real.cos_pi, Real.sin_pi]
  ext <;> simp

theorem zpw_full (z : (B →₀ ℝ) × (B →₀ ℝ)) : zpw χ (2 * (χ.order + 2) : ℕ) z = z := by
  rw [show ((2 * (χ.order + 2) : ℕ) : ℤ) = ((χ.order + 2 : ℕ) : ℤ) + ((χ.order + 2 : ℕ) : ℤ) by push_cast; ring, zpw_add, zpw_half, zpw_half, neg_neg]

/-- a function with all symmetries -/
structure Good (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) : Prop where
  pl : LinearOnCones cs χ ω k F
  sub : Subadd F
  w : ∀ (g : W) z, F (wmul cs g z) = F z
  z1 : ∀ z, F (zpw χ 1 z) = F z

theorem Good.zn {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (h : Good cs χ ω k F) (n : ℤ) :
    ∀ z, F (zpw χ n z) = F z := by
  induction n using Int.induction_on with
  | zero => intro z; rw [zpw_zero]
  | succ n ih => intro z; rw [add_comm, zpw_add, h.z1, ih]
  | pred n ih => intro z; rw [← h.z1 (zpw χ (-↑n - 1) z), ← zpw_add, show (1 : ℤ) + (-↑n - 1) = -↑n by ring, ih]

theorem Good.neg {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (h : Good cs χ ω k F) (z) : F (-z) = F z := by
  rw [← zpw_half cs χ z, h.zn]

/-- the sum of the translates of `f` -/
noncomputable def avg (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : ℝ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ n ∈ Finset.range (2 * (χ.order + 2)), ∑ g : W, f (zpw χ (n : ℤ) (wmul cs g z))

theorem cones_zpw (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    (n : ℕ) : ∀ K ∈ cones cs χ ω k, zpw χ (n : ℤ) '' K ∈ cones cs χ ω k := by
  have hz1 : (fun K => zpw χ 1 '' K) '' cones cs χ ω k = cones cs χ ω k := by
    rw [zpw_one]; exact (unitProof_FANZETA B W M cs hM χ ω hω k hk).1.2.1
  induction n with
  | zero => intro K hK; rw [Nat.cast_zero, zpw_image_zero]; exact hK
  | succ n ih => intro K hK; rw [Nat.cast_succ, add_comm, zpw_image, ← hz1]; exact ⟨_, ih K hK, rfl⟩

theorem cones_wmul (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    (g : W) : ∀ K ∈ cones cs χ ω k, wmul cs g '' K ∈ cones cs χ ω k := by
  intro K hK
  have := (unitProof_FANZETA B W M cs hM χ ω hω k hk).1.1 g
  rw [← this]; exact ⟨K, hK, rfl⟩

noncomputable def zwL (n : ℤ) (g : W) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) where
  toFun z := zpw χ n (wmul cs g z)
  map_add' z z' := by rw [wmul_lin, zpw_lin]
  map_smul' r z := by rw [RingHom.id_apply, ← zpw_smul]; congr 1; simp [wmul]

theorem avg_good (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : Subadd f) : Good cs χ ω k (avg cs χ f) := by
  let _ : Fintype W := Fintype.ofFinite W
  refine ⟨fun K hK => ?_, fun z z' => ?_, fun g z => ?_, fun z => ?_⟩
  · have h1 : ∀ (n : ℕ) (g : W), ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z ∈ K, f (zpw χ (n : ℤ) (wmul cs g z)) = L z := fun n g => by
      obtain ⟨L, hL⟩ := hf _ (cones_zpw cs χ hM hω hk n _ (cones_wmul cs χ hM hω hk g K hK))
      exact ⟨L ∘ₗ zwL cs χ n g, fun z hz => hL _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩⟩
    choose L hL using h1
    refine ⟨∑ n ∈ Finset.range (2 * (χ.order + 2)), ∑ g : W, L n g, fun z hz => ?_⟩
    simp only [avg, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun g _ => hL n g z hz
  · simp only [avg, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun g _ => ?_
    rw [wmul_lin, zpw_lin]; exact hs _ _
  · simp only [avg]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [← wmul_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => rfl
  · simp only [avg]
    have h1 : ∀ n : ℕ, ∑ g : W, f (zpw χ (n : ℤ) (wmul cs g (zpw χ 1 z))) = ∑ g : W, f (zpw χ ((n + 1 : ℕ) : ℤ) (wmul cs g z)) := fun n =>
      Finset.sum_congr rfl fun g _ => by rw [wmul_zpw, ← zpw_add, Nat.cast_succ]
    rw [Finset.sum_congr rfl fun n _ => h1 n]
    have h2 := Finset.sum_range_succ (fun n : ℕ => ∑ g : W, f (zpw χ (n : ℤ) (wmul cs g z))) (2 * (χ.order + 2))
    have h3 := Finset.sum_range_succ' (fun n : ℕ => ∑ g : W, f (zpw χ (n : ℤ) (wmul cs g z))) (2 * (χ.order + 2))
    rw [h2] at h3
    simp only [zpw_full, Nat.cast_zero, zpw_zero] at h3
    linarith

/-- `0` lies in a cone, so a function that is linear on the cones is `0` there -/
theorem zero_val {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k))
    {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) : f 0 = 0 := by
  obtain ⟨c, hc, h0⟩ := hF.2.2.2.2 0 trivial
  obtain ⟨L, hL⟩ := hf _ ⟨c, hc, rfl⟩
  rw [hL 0 h0, map_zero]

/-- if every symmetric convex function that is linear on the cones is zero, then every convex function that is linear on the cones is linear -/
theorem rigid_of (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    (H : ∀ F, Good cs χ ω k F → ∀ z, F z = 0) {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : Subadd f) :
    ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z := by
  let _ : Fintype W := Fintype.ofFinite W
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have h0 := zero_val cs χ hF hf
  have hA := avg_good cs χ hM hω hk hf hs
  have hp : ∀ z, 0 ≤ f z + f (-z) := fun z => by have := hs z (-z); rwa [add_neg_cancel, h0] at this
  have hneg : ∀ z, f (-z) = -f z := by
    intro z
    have e1 : avg cs χ f z + avg cs χ f (-z) = 0 := by rw [H _ hA, H _ hA, add_zero]
    have e2 : ∀ (n : ℤ) (g : W), zpw χ n (wmul cs g (-z)) = -zpw χ n (wmul cs g z) := fun n g => (zwL cs χ n g).map_neg z
    simp only [avg, ← Finset.sum_add_distrib, e2] at e1
    have e3 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ => Finset.sum_nonneg fun g _ => hp _).1 e1 0 (Finset.mem_range.2 (by omega))
    have e4 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => hp _).1 e3 1 (Finset.mem_univ _)
    have e5 : zpw χ ((0 : ℕ) : ℤ) (wmul cs (1 : W) z) = z := by rw [Nat.cast_zero, zpw_zero]; simp [wmul]
    rw [e5] at e4; linarith
  have hadd : ∀ z z', f (z + z') = f z + f z' := fun z z' => by
    refine le_antisymm (hs z z') ?_
    have := hs (-z) (-z')
    rw [← neg_add, hneg, hneg, hneg] at this; linarith
  have hpos : ∀ (r : ℝ) z, 0 ≤ r → f (r • z) = r * f z := fun r z hr => by
    obtain ⟨c, hc, l, hl, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨L, hL⟩ := hf _ ⟨c, hc, rfl⟩
    rw [hL z ⟨l, hl, hz⟩, hL (r • z) ⟨fun a => r * l a, fun a ha => mul_nonneg hr (hl a ha), by rw [hz, Finset.smul_sum]; simp only [smul_smul]⟩, map_smul, smul_eq_mul]
  refine ⟨{ toFun := f, map_add' := hadd, map_smul' := fun r z => ?_ }, fun z => rfl⟩
  rw [RingHom.id_apply, smul_eq_mul]
  rcases le_total 0 r with h | h
  · exact hpos r z h
  · have := hpos (-r) z (by linarith)
    rw [show (-r) • z = -(r • z) from neg_smul r z, hneg] at this; linarith

/-- a linear function is not strictly convex, and no convex set has the fan as the fan of its faces, or as its normal fan -/
theorem not_strict (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} : ¬ ∀ z z', L (z + z') = L z + L z' → ∃ K ∈ cones cs χ ω k, z ∈ K ∧ z' ∈ K := by
  intro h
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  obtain ⟨i⟩ := hM.1
  let z : (B →₀ ℝ) × (B →₀ ℝ) := (simpleRoot i, 0)
  obtain ⟨K, ⟨c, hc, rfl⟩, ⟨l, hl, e1⟩, ⟨l', hl', e2⟩⟩ := h z (-z) (map_add _ _ _)
  have e3 : ∑ a ∈ c, (l a + l' a) • xiRay χ k a = 0 := by
    rw [Finset.sum_congr rfl fun a _ => add_smul (l a) (l' a) (xiRay χ k a), Finset.sum_add_distrib, ← e1, ← e2, add_neg_cancel]
  have e4 : ∀ a ∈ c, l a = 0 := fun a ha => by
    have := ROTCM.eq_zero_of (hF.2.2.1 _ hc) e3 ha
    have := hl a ha; have := hl' a ha; linarith
  have e5 : z = 0 := by rw [e1]; exact Finset.sum_eq_zero fun a ha => by rw [e4 a ha, zero_smul]
  have e6 := DFunLike.congr_fun (congrArg Prod.fst e5) i
  simp [z, simpleRoot] at e6

end Avg

/-- the first level of the node `i`: `0` for a white node and `1` for a black node -/
def bit {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) : ℕ := if χ.colour i then 1 else 0

section Lab
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the label of the node `i` at the level `2 m + bit i` -/
noncomputable def lab (m : ℕ) (i : B) : B →₀ ℝ := ϱ ((χ.prod true * χ.prod false) ^ m) (if χ.colour i then simpleRoot i else -simpleRoot i)

/-- twice the weight vector of the label `lab m i` -/
noncomputable def wt (ω : B → B →₀ ℝ) (m : ℕ) (i : B) : B →₀ ℝ :=
  ϱ ((χ.prod true * χ.prod false) ^ m) (if χ.colour i then ω i else ϱ (χ.prod false) (ω i))

theorem lab_succ (m : ℕ) (i : B) : lab cs χ (m + 1) i = ϱ (χ.prod true * χ.prod false) (lab cs χ m i) := by
  unfold lab; rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply]

theorem wt_succ (ω : B → B →₀ ℝ) (m : ℕ) (i : B) : wt cs χ ω (m + 1) i = ϱ (χ.prod true) (ϱ (χ.prod false) (wt cs χ ω m i)) := by
  unfold wt; rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]

theorem lab_zero (i : B) : lab cs χ 0 i = if χ.colour i then simpleRoot i else -simpleRoot i := by
  unfold lab; rw [pow_zero, F16.Glue.geometricRepresentation_one_apply]

theorem wt_zero (ω : B → B →₀ ℝ) (i : B) : wt cs χ ω 0 i = if χ.colour i then ω i else ϱ (χ.prod false) (ω i) := by
  unfold wt; rw [pow_zero, F16.Glue.geometricRepresentation_one_apply]

variable (hM : IsIrreducible M)

include hM in
theorem lab_lev (m : ℕ) (i : B) (h : 2 * m + bit χ i ≤ χ.order + 1) : lab cs χ m i ∈ lev χ (2 * m + bit χ i) := by
  induction m with
  | zero =>
    rw [lab_zero]; unfold bit lev
    cases hc : χ.colour i
    · simp only [Bool.false_eq_true, ite_false]; exact ⟨_, ⟨i, hc, rfl⟩, rfl⟩
    · simp only [ite_true]; exact ⟨_, ⟨i, hc, rfl⟩, rfl⟩
  | succ m ih =>
    rw [show 2 * (m + 1) + bit χ i = (2 * m + bit χ i) + 2 by ring, HXT42.lev_add_two cs hM χ (by omega), lab_succ, F16.Glue.geometricRepresentation_inv_apply_apply]
    exact ih (by omega)

include hM in
theorem lab_ap (m : ℕ) (i : B) (h : 2 * m + bit χ i ≤ χ.order + 1) : lab cs χ m i ∈ aPos cs := (F44.OptApi.levelsL1_at cs hM χ).1 _ h (lab_lev cs χ hM m i h)

include hM in
theorem lab_idx (m : ℕ) (i : B) (h : 2 * m + bit χ i ≤ χ.order + 1) : levIdx χ (lab cs χ m i) = 2 * m + bit χ i := HXT41.levIdx_eq cs hM χ h (lab_lev cs χ hM m i h)

include hM in
theorem lab_xv {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (m : ℕ) (i : B) (h : 2 * m + bit χ i ≤ χ.order + 1) :
    xv χ (lab cs χ m i) = (1 / 2 : ℝ) • wt cs χ ω m i := by
  have h0 := lab_lev cs χ hM 0 i (by omega)
  have key : xv χ (lab cs χ 0 i) = (1 / 2 : ℝ) • wt cs χ ω 0 i := by
    rw [lab_zero] at h0 ⊢; rw [wt_zero]
    unfold bit at h0
    cases hc : χ.colour i
    · simp only [hc, Bool.false_eq_true, ite_false] at h0 ⊢
      obtain ⟨j, -, e1, e2⟩ := HXT42.lev_even cs hM χ hω (m := 0) (by omega) h0
      rw [pow_zero, F16.Glue.geometricRepresentation_one_apply] at e1
      rw [← root_inj (neg_injective e1)] at e2
      rw [e2, pow_zero, one_mul]
    · simp only [hc, ite_true] at h0 ⊢
      obtain ⟨j, -, e1, e2⟩ := HXT42.lev_odd cs hM χ hω (m := 0) (by omega) h0
      rw [pow_zero, F16.Glue.geometricRepresentation_one_apply] at e1
      rw [← root_inj e1] at e2
      rw [e2, pow_zero, F16.Glue.geometricRepresentation_one_apply]
  have e1 : lab cs χ m i = ϱ ((χ.prod true * χ.prod false) ^ m) (lab cs χ 0 i) := by rw [lab_zero]; rfl
  have e2 : wt cs χ ω m i = ϱ ((χ.prod true * χ.prod false) ^ m) (wt cs χ ω 0 i) := by rw [wt_zero]; rfl
  rw [e1, HXT42.xv_cox_pow, key, map_smul, ← e2]

include hM in
theorem lab_R (m : ℕ) (i : B) (h : 2 * m + bit χ i + 2 ≤ χ.order + 1) : Rphi χ (lab cs χ m i) = lab cs χ (m + 1) i := by
  rw [HXT42.rphi_eq_cox cs hM χ h (lab_lev cs χ hM m i (by omega)), lab_succ]

include hM in
/-- compatibility does not change if both levels go up by two -/
theorem lab_shift (m n : ℕ) (i j : B) (h : 2 * m + bit χ i + 2 ≤ χ.order + 1) (h' : 2 * n + bit χ j + 2 ≤ χ.order + 1) :
    Compat χ (lab cs χ (m + 1) i) (lab cs χ (n + 1) j) ↔ Compat χ (lab cs χ m i) (lab cs χ n j) := by
  rw [← lab_R cs χ hM m i h, ← lab_R cs χ hM n j h']
  exact F60.Rot.compat_rphi_iff cs χ _ (lab_ap cs χ hM m i (by omega)) _ (lab_ap cs χ hM n j (by omega))

/-- the action of a class product on the coordinates in the fundamental weights -/
theorem prod_comb {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (e : Bool) (v : B → ℝ) :
    ϱ (χ.prod e) (∑ i, v i • ω i) =
      ∑ j, (v j - ∑ i, if χ.colour i = e then v i * (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i)) else 0) • ω j := by
  rw [F44.Bridge.prod_apply]
  have h1 : ∀ i, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (∑ i, v i • ω i)) • (simpleRoot i : B →₀ ℝ) =
      ∑ j, (v i * (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i))) • ω j := fun i => by
    rw [pairing hω]
    conv_lhs => rw [expand cs hω (simpleRoot i)]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← sub_smul, Finset.sum_filter]

end Lab

/-- a nonnegative multiple of a ray of a face lies in its cone -/
theorem cone_pt {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U} {c : Finset ι} {v : ι} (hv : v ∈ c) {t : ℝ} (ht : 0 ≤ t) :
    t • ρ v ∈ coneOf ρ c := by
  refine ⟨fun a => if a = v then t else 0, fun a _ => ?_, ?_⟩
  · show 0 ≤ if a = v then t else 0
    split_ifs; exacts [ht, le_rfl]
  · show t • ρ v = ∑ a ∈ c, (if a = v then t else 0) • ρ a
    rw [Finset.sum_eq_single v (fun b _ hb => by rw [ite_eq_right hb, zero_smul]) (fun h => absurd hv h), ite_eq_left rfl]

section Face
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the vertices of the two copies over the initial cluster and over a set `D` of labels, at the group element `1` -/
noncomputable def joint (D : Finset (B →₀ ℝ)) : Finset (XiVtx B) :=
  (Finset.univ.image fun i => (⟨false, ⟨lab cs χ 0 i, xv χ (lab cs χ 0 i)⟩⟩ : XiVtx B)) ∪ D.image fun b => (⟨true, ⟨b, xv χ b⟩⟩ : XiVtx B)

include hM hω hk in
/-- the initial cluster is linked with every compatible set -/
theorem joint_mem {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ) : joint cs χ D ∈ Xi cs χ ω k := by
  classical
  have hclus : ∀ {C : Finset (B →₀ ℝ)}, C ∈ gammaC χ → C.card = Fintype.card B → IsCluster χ C := fun {C} hC hc =>
    ⟨hC, fun D hD hCD => Finset.eq_of_subset_of_card_le hCD (by rw [hc]; exact (F60.gamma_pure cs χ D hD).1)⟩
  obtain ⟨-, g, hg, hDg, hgc⟩ := F60.gamma_pure cs χ D hD
  have hC0 : (Finset.univ.image fun i => lab cs χ 0 i) = HXT45.starCluster χ χ.colour true := by
    unfold HXT45.starCluster
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine exists_congr fun i => ?_
    rw [lab_zero]; cases χ.colour i <;> simp
  have hC0m : IsCluster χ (Finset.univ.image fun i => lab cs χ 0 i) := by
    rw [hC0]
    exact ⟨HXT45.starCluster_mem_gammaC cs hM χ χ.colour true, fun D hD h => (HXT45.starCluster_maximal cs hM χ χ.colour true hD h).symm⟩
  have hone : ∀ v : B →₀ ℝ, ϱ (1 : W) v = v := F16.Glue.geometricRepresentation_one_apply cs
  have hb1 : ∀ i, bit χ i ≤ 1 := fun i => by unfold bit; split_ifs <;> omega
  unfold Xi
  refine Finset.mem_biUnion.2 ⟨((Finset.univ.image fun i => lab cs χ 0 i).image fun a => (⟨a, xv χ a⟩ : CPFVtx B)).image (XiVtx.mk false) ∪
    (g.image fun b => (⟨b, xv χ b⟩ : CPFVtx B)).image (XiVtx.mk true), ?_, ?_⟩
  · unfold xiFacets
    refine Finset.mem_image.2 ⟨((Finset.univ.image fun i => lab cs χ 0 i).image fun a => (⟨a, xv χ a⟩ : CPFVtx B), g.image fun b => (⟨b, xv χ b⟩ : CPFVtx B)),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact (F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨_, hC0m, 1, by simp only [hone]⟩
    · exact (F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨g, hclus hg hgc, 1, by simp only [hone]⟩
    · intro v hv w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      have hbp : b ∈ aPos cs := ((F16.CpfApi.mem_gammaC_iff χ g).mp hg).1 hb
      have h := (F79.Base.mixIff cs hM χ ω hω k hk (lab_ap cs χ hM 0 i (by have := hb1 i; omega)) hbp 1 1).2 ⟨1, rfl, by
        rw [ite_eq_right (by rw [lab_idx cs χ hM 0 i (by have := hb1 i; omega)]; have := hb1 i; omega), pow_zero, hone]⟩
      rwa [hone, hone] at h
  · rw [Finset.mem_powerset]
    unfold joint
    rw [Finset.image_image, Finset.image_image, Finset.image_image]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_subset_image hDg)

include hM hω hk in
/-- the ray of a label -/
theorem ray_lab (b : Bool) (m : ℕ) (i : B) (h : 2 * m + bit χ i ≤ χ.order + 1) :
    xiRay χ k ⟨b, ⟨lab cs χ m i, xv χ (lab cs χ m i)⟩⟩ = (1 / 2 : ℝ) • zpw χ (2 * m + bit χ i + (if b then 1 else 0) : ℕ) (wt cs χ ω m i, 0) := by
  have h1 : (k (lab cs χ m i)).val = 2 * m + bit χ i := by
    rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk _ (lab_ap cs χ hM m i h)]
    unfold HXT41.kDec
    rw [lab_idx cs χ hM m i h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2 : xiAngle χ k ⟨b, ⟨lab cs χ m i, xv χ (lab cs χ m i)⟩⟩ = ((2 * m + bit χ i + (if b then 1 else 0) : ℕ) : ℤ) * (Real.pi / ((χ.order : ℝ) + 2)) := by
    unfold xiAngle
    simp only [h1]
    cases b <;> push_cast <;> simp <;> ring
  unfold xiRay
  rw [h2]
  simp only [lab_xv cs χ hM hω m i h, zpw]
  ext <;> simp <;> ring

include hM hω hk in
/-- the points that lie in the cone of `joint D` -/
theorem mem_c0 (D : Finset (B →₀ ℝ)) (i : B) : zpw χ (bit χ i : ℕ) (wt cs χ ω 0 i, 0) ∈ coneOf (xiRay χ k) (joint cs χ D) := by
  classical
  have hb1 : bit χ i ≤ 1 := by unfold bit; split_ifs <;> omega
  have h := ray_lab cs χ hM hω hk false 0 i (by omega)
  set v : XiVtx B := ⟨false, ⟨lab cs χ 0 i, xv χ (lab cs χ 0 i)⟩⟩ with hv
  have hm : v ∈ joint cs χ D := Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have h2 := cone_pt (ρ := xiRay χ k) hm (t := 2) (by norm_num)
  rw [h, smul_smul] at h2
  simpa using h2

include hM hω hk in
theorem mem_cD {D : Finset (B →₀ ℝ)} (m : ℕ) (i : B) (hle : 2 * m + bit χ i ≤ χ.order + 1) (hD : lab cs χ m i ∈ D) :
    zpw χ (2 * m + bit χ i + 1 : ℕ) (wt cs χ ω m i, 0) ∈ coneOf (xiRay χ k) (joint cs χ D) := by
  classical
  have h := ray_lab cs χ hM hω hk true m i hle
  set v : XiVtx B := ⟨true, ⟨lab cs χ m i, xv χ (lab cs χ m i)⟩⟩ with hv
  have hm : v ∈ joint cs χ D := Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hD, rfl⟩)
  have h2 := cone_pt (ρ := xiRay χ k) hm (t := 2) (by norm_num)
  rw [h, smul_smul] at h2
  simpa using h2

include hM hω hk in
/-- the inequality of a relation: a symmetric convex function on a combination of points of one cone -/
theorem ineq {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F) {D : Finset (B →₀ ℝ)} (hD : D ∈ gammaC χ) {κ : Type} (s : Finset κ) (a : κ → ℝ)
    (p : κ → (B →₀ ℝ) × (B →₀ ℝ)) (ha : ∀ i ∈ s, 0 ≤ a i) (hp : ∀ i ∈ s, p i ∈ coneOf (xiRay χ k) (joint cs χ D)) {u u' : (B →₀ ℝ) × (B →₀ ℝ)}
    (h : u + u' = ∑ i ∈ s, a i • p i) : ∑ i ∈ s, a i * F (p i) ≤ F u + F u' := by
  obtain ⟨L, hL⟩ := hF.pl _ ⟨_, joint_mem cs χ hM hω hk hD, rfl⟩
  have h1 : ∑ i ∈ s, a i • p i ∈ coneOf (xiRay χ k) (joint cs χ D) := by
    choose! l hl hl' using hp
    refine ⟨fun x => ∑ i ∈ s, a i * l i x, fun x hx => Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hl i hi x hx), ?_⟩
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    conv_lhs => rw [hl' i hi, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  have h2 := hF.sub u u'
  rw [h, hL _ h1, map_sum] at h2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h2
  rw [map_smul, smul_eq_mul, hL _ (hp i hi)]

include hM hω hk in
/-- a symmetric function that is zero at the fundamental weights is zero -/
theorem zero_of {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F) (h0 : ∀ i, F (ω i, 0) = 0) : ∀ z, F z = 0 := by
  have hfan : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  intro z
  obtain ⟨c, hc, l, hl, hz⟩ := hfan.2.2.2.2 z trivial
  obtain ⟨L, hL⟩ := hF.pl _ ⟨c, hc, rfl⟩
  have hray : ∀ v ∈ c, L (xiRay χ k v) = 0 := by
    intro v hv
    obtain ⟨hr, u, hu⟩ := (F44.Vert.mem_verts_cpf cs χ v.vtx).1 (F74.Def.mem_verts_of_mem_Xi cs χ ω k hc hv)
    obtain ⟨n, i, g, t, ht, e⟩ : ∃ (n : ℤ) (i : B) (g : W) (t : ℝ), 0 < t ∧ xiRay χ k v = t • zpw χ n (wmul cs g (ω i, 0)) := by
      have hx : ∃ (i : B) (g : W), xv χ v.vtx.root = (1 / 2 : ℝ) • ϱ g (ω i) := by
        obtain ⟨h1, h2⟩ := HXT41.levIdx_spec cs hM χ hr
        rcases Nat.even_or_odd' (levIdx χ v.vtx.root) with ⟨q, hq | hq⟩
        · rw [hq] at h1 h2
          obtain ⟨i, -, -, e⟩ := HXT42.lev_even cs hM χ hω h1 h2; exact ⟨i, _, e⟩
        · rw [hq] at h1 h2
          obtain ⟨i, -, -, e⟩ := HXT42.lev_odd cs hM χ hω h1 h2; exact ⟨i, _, e⟩
      obtain ⟨i, g, e⟩ := hx
      refine ⟨((k v.vtx.root).val + (if v.half then 1 else 0) : ℕ), i, u * g, 1 / 2, by norm_num, ?_⟩
      have h2 : xiAngle χ k v = (((k v.vtx.root).val + (if v.half then 1 else 0) : ℕ) : ℤ) * (Real.pi / ((χ.order : ℝ) + 2)) := by
        unfold xiAngle
        cases v.half <;> push_cast <;> simp <;> ring
      unfold xiRay
      rw [h2, hu, e]
      simp only [zpw, wmul, map_smul, map_zero, F16.Glue.geometricRepresentation_mul_apply]
      ext <;> simp <;> ring
    have h1 : F (t⁻¹ • xiRay χ k v) = 0 := by
      rw [e, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, hF.zn, hF.w, h0]
    have hmem : t⁻¹ • xiRay χ k v ∈ coneOf (xiRay χ k) c := cone_pt hv (inv_pos.2 ht).le
    rw [hL _ hmem, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_pos.2 ht).ne'
  rw [hL z ⟨l, hl, hz⟩, hz, map_sum]
  exact Finset.sum_eq_zero fun a ha => by rw [map_smul, hray a ha, smul_zero]

include hM hω hk in
theorem nonneg {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F) (z) : 0 ≤ F z := by
  have hfan : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have h := hF.sub z (-z)
  rw [add_neg_cancel, zero_val cs χ hfan hF.pl, hF.neg] at h; linarith

end Face

section More
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the vector with the coordinates `v` in the fundamental weights -/
noncomputable def cb (ω : B → B →₀ ℝ) (v : B → ℝ) : B →₀ ℝ := ∑ i, v i • ω i

theorem cb_single (ω : B → B →₀ ℝ) (i : B) : ω i = cb ω (Pi.single i 1) := by
  unfold cb
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]

theorem cb_add (ω : B → B →₀ ℝ) (v v' : B → ℝ) : cb ω v + cb ω v' = cb ω (v + v') := by
  simp [cb, add_smul, Finset.sum_add_distrib]

theorem cb_neg (ω : B → B →₀ ℝ) (v : B → ℝ) : -cb ω v = cb ω (-v) := by
  simp [cb]

theorem cb_sub (ω : B → B →₀ ℝ) (v v' : B → ℝ) : cb ω v - cb ω v' = cb ω (v - v') := by
  simp [cb, sub_smul, Finset.sum_sub_distrib]

theorem cb_inj {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {v v' : B → ℝ} (h : cb ω v = cb ω v') : v = v' := by
  funext j
  have := congrArg (F16.CoxeterMatrix.geometricForm M (simpleRoot j)) h
  unfold cb at this
  rwa [pairing hω, pairing hω] at this

theorem F_wt {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F) (n : ℤ) (g : W) (i : B) :
    F (zpw χ n (ϱ g (ω i), 0)) = F (ω i, 0) := by
  rw [hF.zn, ← hF.w g (ω i, 0)]; simp [wmul]

theorem F_wt' {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F) (n : ℤ) (m : ℕ) (i : B) :
    F (zpw χ n (wt cs χ ω m i, 0)) = F (ω i, 0) := by
  unfold wt
  split_ifs
  · exact F_wt cs χ hF _ _ _
  · rw [← F16.Glue.geometricRepresentation_mul_apply]; exact F_wt cs χ hF _ _ _

theorem F_neg {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F) (n : ℤ) (v : B →₀ ℝ) :
    F (zpw χ n (-v, 0)) = F (zpw χ n (v, 0)) := by
  rw [hF.zn, hF.zn, ← hF.neg]; simp

/-- a pairwise compatible set of labels -/
theorem mem_gam {D : Finset (B →₀ ℝ)} (h1 : ∀ a ∈ D, a ∈ aPos cs) (h2 : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Compat χ a b) : D ∈ gammaC χ :=
  (F16.CpfApi.mem_gammaC_iff χ D).mpr ⟨h1, h2⟩

end More

namespace TD4

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (D4) W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem ent : ∀ i j : Fin 4, D4 i j = if i = j then 1 else if i = 1 ∨ j = 1 then 3 else 2 := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem adj {i : Fin 4} (h : i ≠ 1) : (coxeterGraph (D4)).Adj i 1 := by
  refine ⟨h, Or.inl ?_⟩
  show D4 i 1 ≠ 2
  rw [ent, ite_eq_right h, ite_eq_left (Or.inr rfl)]; decide

theorem irr : F16.IsIrreducible (D4) := by
  have h : ∀ i : Fin 4, (coxeterGraph (D4)).Reachable i 1 := fun i => by
    by_cases hi : i = 1
    · rw [hi]
    · exact (adj hi).reachable
  exact ⟨⟨1⟩, { preconnected := fun x y => (h x).trans (h y).symm, nonempty := ⟨1⟩ }⟩

theorem col {i : Fin 4} (h : i ≠ 1) : χ.colour i = !χ.colour 1 := by
  have := F16.Glue.colour_ne_of_adj χ (adj h)
  cases h1 : χ.colour i <;> cases h2 : χ.colour 1 <;> simp_all

theorem form (i j : Fin 4) : 2 * F16.CoxeterMatrix.geometricForm (D4) (simpleRoot i) (simpleRoot j) =
    if i = j then 2 else if i = 1 ∨ j = 1 then -1 else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, ent]
  split_ifs
  · simp
  · push_cast; rw [Real.cos_pi_div_three]; norm_num
  · push_cast; rw [Real.cos_pi_div_two]; norm_num

/-- the reflection in the centre, in weight coordinates -/
def Tc (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 0 + v 1, -v 1, v 2 + v 1, v 3 + v 1]
/-- the product of the reflections in the three end nodes, in weight coordinates -/
def Tl (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![-v 0, v 1 + v 0 + v 2 + v 3, -v 2, -v 3]

variable {ω : Fin 4 → Fin 4 →₀ ℝ} (hω : IsFundamentalWeights (D4) ω)

include hω in
theorem act_c (v : Fin 4 → ℝ) : ϱ (χ.prod (χ.colour 1)) (cb ω v) = cb ω (Tc v) := by
  unfold cb
  rw [prod_comb cs χ hω]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [form, Fin.sum_univ_four, col cs χ (show (0 : Fin 4) ≠ 1 by decide), col cs χ (show (2 : Fin 4) ≠ 1 by decide), col cs χ (show (3 : Fin 4) ≠ 1 by decide)]
  fin_cases j <;> cases χ.colour 1 <;> simp [Tc] <;> ring

include hω in
theorem act_l (v : Fin 4 → ℝ) : ϱ (χ.prod (!χ.colour 1)) (cb ω v) = cb ω (Tl v) := by
  unfold cb
  rw [prod_comb cs χ hω]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [form, Fin.sum_univ_four, col cs χ (show (0 : Fin 4) ≠ 1 by decide), col cs χ (show (2 : Fin 4) ≠ 1 by decide), col cs χ (show (3 : Fin 4) ≠ 1 by decide)]
  fin_cases j <;> cases χ.colour 1 <;> simp [Tl] <;> ring

theorem Tcl3 (v : Fin 4 → ℝ) : Tc (Tl (Tc (Tl (Tc (Tl v))))) = -v := by
  funext i; fin_cases i <;> simp [Tc, Tl] <;> ring

theorem Tlc3 (v : Fin 4 → ℝ) : Tl (Tc (Tl (Tc (Tl (Tc v))))) = -v := by
  funext i; fin_cases i <;> simp [Tc, Tl] <;> ring

include hω in
theorem cox3 (v : Fin 4 → ℝ) : ϱ ((χ.prod true * χ.prod false) ^ 3) (cb ω v) = cb ω (-v) := by
  simp only [pow_succ, pow_zero, one_mul, F16.Glue.geometricRepresentation_mul_apply]
  have h1 := act_c cs χ hω
  have h2 := act_l cs χ hω
  cases h : χ.colour 1 <;> simp only [h, Bool.not_true, Bool.not_false] at h1 h2
  · simp only [h1, h2, Tlc3]
  · simp only [h1, h2, Tcl3]

include hω in
theorem cox2 : ϱ ((χ.prod true * χ.prod false) ^ 2) (ω 1) ≠ ω 1 := by
  intro h3
  rw [cb_single ω 1] at h3
  simp only [pow_succ, pow_zero, one_mul, F16.Glue.geometricRepresentation_mul_apply] at h3
  have h1 := act_c cs χ hω
  have h2 := act_l cs χ hω
  cases h : χ.colour 1 <;> simp only [h, Bool.not_true, Bool.not_false] at h1 h2 <;> simp only [h1, h2] at h3 <;>
    have h4 := congrFun (cb_inj hω h3) 0 <;> simp [Tc, Tl] at h4

include hω in
theorem order : χ.order = 6 := by
  have hv : ∀ v : Fin 4 →₀ ℝ, ∃ x, v = cb ω x := fun v => ⟨_, expand cs hω v⟩
  have h6 : (χ.prod true * χ.prod false) ^ 6 = 1 := by
    apply F16.Glue.geometricRepresentation_injective cs
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := hv v
    rw [show 6 = 3 + 3 from rfl, pow_add, F16.Glue.geometricRepresentation_mul_apply, cox3 cs χ hω, cox3 cs χ hω, neg_neg, F16.Glue.geometricRepresentation_one_apply]
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h6 fun p hp hd => ?_
  have h : p = 2 ∨ p = 3 := by
    have h1 : p ∈ Nat.primeFactors 6 := Nat.mem_primeFactors.2 ⟨hp, hd, by norm_num⟩
    have h2 : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · intro h
    have h1 := cox3 cs χ hω (Pi.single 1 1)
    rw [show 6 / 2 = 3 from rfl] at h
    rw [h, F16.Glue.geometricRepresentation_one_apply] at h1
    have := congrFun (cb_inj hω h1) 1
    simp at this; norm_num at this
  · intro h
    refine cox2 cs χ hω ?_
    rw [show 6 / 3 = 2 from rfl] at h
    rw [h, F16.Glue.geometricRepresentation_one_apply]

end TD4

namespace TD4

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem D4 W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the numbers of the certificate -/
theorem nums : ∃ c s q : ℝ, c = Real.cos (Real.pi / 8) ∧ s = Real.sin (Real.pi / 8) ∧ q = Real.cos (Real.pi / 4) ∧ q = Real.sin (Real.pi / 4) ∧
    2 * c ^ 2 = 1 + q ∧ 2 * c * s = q ∧ c ^ 2 + s ^ 2 = 1 ∧ 2 * q ^ 2 = 1 ∧ 0 < c ∧ 0 < s ∧ 0 < q := by
  have h2 : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
  have hq : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine ⟨_, _, _, rfl, rfl, rfl, hq, ?_, ?_, Real.cos_sq_add_sin_sq _, ?_, ?_, ?_, ?_⟩
  · rw [← h2, Real.cos_two_mul]; ring
  · rw [hq, ← h2, Real.sin_two_mul]; ring
  · have := Real.cos_sq_add_sin_sq (Real.pi / 4); rw [← hq] at this; linarith
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  · rw [Real.cos_pi_div_four]; positivity

theorem trig : Real.cos (3 * (Real.pi / 8)) = Real.sin (Real.pi / 8) ∧ Real.sin (3 * (Real.pi / 8)) = Real.cos (Real.pi / 8) ∧
    Real.cos (5 * (Real.pi / 8)) = -Real.sin (Real.pi / 8) ∧ Real.sin (5 * (Real.pi / 8)) = Real.cos (Real.pi / 8) ∧
    Real.cos (4 * (Real.pi / 8)) = 0 ∧ Real.sin (4 * (Real.pi / 8)) = 1 ∧ Real.cos (2 * (Real.pi / 8)) = Real.cos (Real.pi / 4) ∧
    Real.sin (2 * (Real.pi / 8)) = Real.sin (Real.pi / 4) ∧ Real.cos (6 * (Real.pi / 8)) = -Real.cos (Real.pi / 4) ∧
    Real.sin (6 * (Real.pi / 8)) = Real.sin (Real.pi / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 3 * (Real.pi / 8) = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
  · rw [show 3 * (Real.pi / 8) = Real.pi / 2 - Real.pi / 8 by ring, Real.sin_pi_div_two_sub]
  · rw [show 5 * (Real.pi / 8) = Real.pi / 8 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  · rw [show 5 * (Real.pi / 8) = Real.pi / 8 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  · rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · congr 1; ring
  · congr 1; ring
  · rw [show 6 * (Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  · rw [show 6 * (Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]

variable (ho : χ.order = 6)

include ho in
theorem zp (n : ℤ) (v : Fin 4 →₀ ℝ) : zpw χ n (v, 0) = (Real.cos (n * (Real.pi / 8)) • v, Real.sin (n * (Real.pi / 8)) • v) := by
  unfold zpw
  rw [ho, show (((6 : ℕ) : ℝ) + 2) = 8 by norm_num]
  simp

include ho in
/-- the relation of the first wall: `ζ x + ζ⁻¹ (-y) = (A + ζ² x + ζ⁶ y) / (2 cos (π/8))` for `A = x - y`, turned by `ζ^k` -/
theorem rel1 (k : ℕ) (x y A : Fin 4 →₀ ℝ) (h : A = x - y) :
    zpw χ ((k : ℤ) + 1) (x, 0) + zpw χ ((k : ℤ) - 1) (-y, 0) =
      ∑ i : Fin 3, (![1 / (2 * Real.cos (Real.pi / 8)), 1 / (2 * Real.cos (Real.pi / 8)), 1 / (2 * Real.cos (Real.pi / 8))] : Fin 3 → ℝ) i •
        (![zpw χ (k : ℕ) (A, 0), zpw χ (k + 2 : ℕ) (x, 0), zpw χ (k + 6 : ℕ) (y, 0)] : Fin 3 → (Fin 4 →₀ ℝ) × (Fin 4 →₀ ℝ)) i := by
  have h0 : zpw χ 1 (x, 0) + zpw χ (-1) (-y, 0) = (1 / (2 * Real.cos (Real.pi / 8))) • (A, 0) + (1 / (2 * Real.cos (Real.pi / 8))) • zpw χ 2 (x, 0) +
      (1 / (2 * Real.cos (Real.pi / 8))) • zpw χ 6 (y, 0) := by
    obtain ⟨c, s, q, hc, hs, hq, hq', e1, e2, e3, e4, c0, s0, q0⟩ := nums
    obtain ⟨-, -, -, -, -, -, t1, t2, t3, t4⟩ := trig
    simp only [zp cs χ ho]
    push_cast
    rw [t1, t2, t3, t4, ← hq, ← hq', show (1 : ℝ) * (Real.pi / 8) = Real.pi / 8 by ring, show (-1 : ℝ) * (Real.pi / 8) = -(Real.pi / 8) by ring, Real.cos_neg, Real.sin_neg, ← hc, ← hs, h]
    have e5 : 1 / (2 * c) * (1 + q) = c := by rw [← e1]; field_simp
    have e6 : 1 / (2 * c) * q = s := by rw [← e2]; field_simp
    refine Prod.ext ?_ ?_ <;> ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.neg_apply, smul_eq_mul, smul_zero, Finsupp.coe_zero, Pi.zero_apply]
    · linear_combination (y i - x i) * e5
    · linear_combination (-x i - y i) * e6
  have h1 := congrArg (zpw χ (k : ℤ)) h0
  simp only [zpw_lin, zpw_smul, ← zpw_add] at h1
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  exact h1

include ho in
/-- the relation of the second wall: `ζ³ P + ζ⁵ Q = sin (π/8) A + cos (π/8) ζ⁴ (B₀ + B₁ + B₂)` for `P - Q = A` and `P + Q = B₀ + B₁ + B₂`, turned by `ζ^k` -/
theorem rel2 (k : ℕ) (P Q A : Fin 4 →₀ ℝ) (b : Fin 3 → Fin 4 →₀ ℝ) (h : A = P - Q) (h' : P + Q = b 0 + b 1 + b 2) :
    zpw χ ((k : ℤ) + 3) (P, 0) + zpw χ ((k : ℤ) + 5) (Q, 0) =
      ∑ i : Fin 4, (![Real.sin (Real.pi / 8), Real.cos (Real.pi / 8), Real.cos (Real.pi / 8), Real.cos (Real.pi / 8)] : Fin 4 → ℝ) i •
        (![zpw χ (k : ℕ) (A, 0), zpw χ (k + 4 : ℕ) (b 0, 0), zpw χ (k + 4 : ℕ) (b 1, 0), zpw χ (k + 4 : ℕ) (b 2, 0)] : Fin 4 → (Fin 4 →₀ ℝ) × (Fin 4 →₀ ℝ)) i := by
  have h0 : zpw χ 3 (P, 0) + zpw χ 5 (Q, 0) = Real.sin (Real.pi / 8) • (A, 0) + Real.cos (Real.pi / 8) • zpw χ 4 (b 0, 0) +
      Real.cos (Real.pi / 8) • zpw χ 4 (b 1, 0) + Real.cos (Real.pi / 8) • zpw χ 4 (b 2, 0) := by
    obtain ⟨t1, t2, t3, t4, t5, t6, -, -, -, -⟩ := trig
    simp only [zp cs χ ho]
    push_cast
    rw [t1, t2, t3, t4, t5, t6, h]
    refine Prod.ext ?_ ?_ <;> ext i <;> have h2 := DFunLike.congr_fun h' i <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.neg_apply, smul_eq_mul, smul_zero, Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
    · ring
    · linear_combination Real.cos (Real.pi / 8) * h2
  have h1 := congrArg (zpw χ (k : ℤ)) h0
  simp only [zpw_lin, zpw_smul, ← zpw_add] at h1
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  exact h1

/-- the two inequalities have only the zero solution -/
theorem close {a b0 b1 b2 : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2)
    (e0 : 1 / (2 * Real.cos (Real.pi / 8)) * (a + b0 + b0) ≤ b0 + b0) (e1 : 1 / (2 * Real.cos (Real.pi / 8)) * (a + b1 + b1) ≤ b1 + b1)
    (e2 : 1 / (2 * Real.cos (Real.pi / 8)) * (a + b2 + b2) ≤ b2 + b2)
    (e3 : Real.sin (Real.pi / 8) * a + Real.cos (Real.pi / 8) * (b0 + b1 + b2) ≤ a + a) : a = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
  obtain ⟨c, s, q, hc, hs, hq, hq', e4, e5, e6, e7, c0, s0, q0⟩ := nums
  rw [← hc] at e0 e1 e2 e3; rw [← hs] at e3
  have q1 : 0.7071 < q := lt_of_pow_lt_pow_left₀ 2 q0.le (by linarith)
  have q2 : q < 0.7072 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have c1 : 0.9238 < c := lt_of_pow_lt_pow_left₀ 2 c0.le (by linarith)
  have c2 : c < 0.9240 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have s1 : 0.3826 < s := by
    by_contra hn
    have h3 := mul_le_mul c2.le (not_lt.1 hn) s0.le (by norm_num : (0 : ℝ) ≤ 0.9240)
    linarith
  have hk : ∀ x y : ℝ, 1 / (2 * c) * x ≤ y → x ≤ 2 * c * y := fun x y h => by
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * c by positivity)
    have e : 2 * c * (1 / (2 * c) * x) = x := by field_simp
    rwa [e] at h'
  have f0 := hk _ _ e0
  have f1 := hk _ _ e1
  have f2 := hk _ _ e2
  obtain ⟨S, hS⟩ : ∃ S, S = b0 + b1 + b2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have g : a + a + a ≤ (4 * c - 2) * S := by rw [hS]; linarith
  rw [← hS] at e3
  have g1 : c * S ≤ (2 - s) * a := by linarith
  have g2 : (2 - s) * a ≤ 1.6174 * a := mul_le_mul_of_nonneg_right (by linarith) ha
  have g3 : 0.9238 * S ≤ c * S := mul_le_mul_of_nonneg_right c1.le hS0
  have g4 : (4 * c - 2) * S ≤ 1.696 * S := mul_le_mul_of_nonneg_right (by linarith) hS0
  have g5 : S ≤ 0 := by linarith
  have g6 : a ≤ 0 := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end TD4

section Cor
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

/-- a cone of the fan contains no line -/
theorem pointed (hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k)) {c : Finset (XiVtx B)} (hc : c ∈ Xi cs χ ω k)
    {z : (B →₀ ℝ) × (B →₀ ℝ)} (h : z ∈ coneOf (xiRay χ k) c) (h' : -z ∈ coneOf (xiRay χ k) c) : z = 0 := by
  obtain ⟨l, hl, e1⟩ := h
  obtain ⟨l', hl', e2⟩ := h'
  have e3 : ∑ a ∈ c, (l a + l' a) • xiRay χ k a = 0 := by
    rw [Finset.sum_congr rfl fun a _ => add_smul (l a) (l' a) (xiRay χ k a), Finset.sum_add_distrib, ← e1, ← e2, add_neg_cancel]
  have e4 : ∀ a ∈ c, l a = 0 := fun a ha => by
    have := ROTCM.eq_zero_of (hF.2.2.1 _ hc) e3 ha
    have := hl a ha; have := hl' a ha; linarith
  rw [e1]; exact Finset.sum_eq_zero fun a ha => by rw [e4 a ha, zero_smul]

theorem facet_cover (hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k)) :
    ∀ c ∈ Xi cs χ ω k, ∃ f ∈ facets (Xi cs χ ω k), c ⊆ f := by
  intro c hc
  rw [F76.XiBase.facets_xi]
  unfold Xi at hc
  obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.1 hc
  exact ⟨f, hf, Finset.mem_powerset.1 h⟩

/-- if every convex function that is linear on the cones is linear, then linear functions `L c` of the maximal cones such that `L c` is the largest one on the cone
of `c` agree with one linear function -/
theorem glue (hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k))
    (H : ∀ f, LinearOnCones cs χ ω k f → Subadd f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z)
    (L : Finset (XiVtx B) → ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ)
    (hL : ∀ c ∈ facets (Xi cs χ ω k), ∀ c' ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, L c' z ≤ L c z) :
    ∃ L0 : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, L c z = L0 z := by
  have hne : (facets (Xi cs χ ω k)).Nonempty := by
    obtain ⟨c, hc, -⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨f, hf, -⟩ := facet_cover cs χ hF c hc
    exact ⟨f, hf⟩
  let g : (B →₀ ℝ) × (B →₀ ℝ) → ℝ := fun z => (facets (Xi cs χ ω k)).sup' hne fun c => L c z
  have hg : ∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, g z = L c z := fun c hc z hz =>
    le_antisymm (Finset.sup'_le _ _ fun c' hc' => hL c hc c' hc' z hz) (Finset.le_sup' (fun c => L c z) hc)
  obtain ⟨L0, h0⟩ := H g (by
    rintro K ⟨c, hc, rfl⟩
    obtain ⟨f, hf, hcf⟩ := facet_cover cs χ hF c hc
    exact ⟨L f, fun z hz => hg f hf z (cone_mono hcf hz)⟩) (fun z z' => Finset.sup'_le _ _ fun c hc => by
      rw [map_add]; exact add_le_add (Finset.le_sup' (fun c => L c z) hc) (Finset.le_sup' (fun c => L c z') hc))
  exact ⟨L0, fun c hc z hz => by rw [← hg c hc z hz, h0]⟩

/-- the consequences of rigidity for strictly convex functions and for polytopes -/
theorem corollaries (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)
    (H : ∀ f, LinearOnCones cs χ ω k f → Subadd f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) :
    (¬ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P := by
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  obtain ⟨i⟩ := hM.1
  let z0 : (B →₀ ℝ) × (B →₀ ℝ) := (simpleRoot i, 0)
  have hz0 : z0 ≠ 0 := fun h => by
    have := DFunLike.congr_fun (congrArg Prod.fst h) i
    simp [z0, simpleRoot] at this
  have hcov : ∀ z, ∃ c ∈ facets (Xi cs χ ω k), z ∈ coneOf (xiRay χ k) c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨f, hf, h⟩ := facet_cover cs χ hF c hc
    exact ⟨f, hf, cone_mono h hz⟩
  have hXi : ∀ {f}, f ∈ facets (Xi cs χ ω k) → f ∈ Xi cs χ ω k := fun h => (Finset.mem_filter.1 h).1
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf, hs, hs'⟩
    obtain ⟨L, hL⟩ := H f hf hs
    obtain ⟨K, ⟨c, hc, rfl⟩, h1, h2⟩ := hs' z0 (-z0) (by rw [hL, hL, hL, map_add])
    exact hz0 (pointed cs χ hF hc h1 h2)
  · rintro ⟨P, hP⟩
    choose! L hL1 hL2 using hP
    obtain ⟨L0, h0⟩ := glue cs χ hF H L (by
      intro c hc c' hc' z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, hp, e, rfl⟩ := hz
      rw [map_smul, map_smul, e, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hL1 c' hc' p hp) ht)
    have h1 : ∀ z, 0 ≤ L0 z ∧ (L0 z = 0 → z = 0) := fun z => by
      obtain ⟨c, hc, hz⟩ := hcov z
      have h2 := h0 c hc z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, -, e, rfl⟩ := hz
      rw [map_smul, e, smul_eq_mul, mul_one] at h2
      exact ⟨by rw [← h2]; exact ht, fun h3 => by rw [h2, h3, zero_smul]⟩
    refine hz0 ((h1 z0).2 (le_antisymm ?_ (h1 z0).1))
    have := (h1 (-z0)).1
    rw [map_neg] at this; linarith
  · rintro ⟨P, hP⟩
    choose! p hp1 hp2 using hP
    obtain ⟨L0, h0⟩ := glue cs χ hF H p (by
      intro c hc c' hc' z hz
      rw [hp2 c hc] at hz
      exact hz _ (hp1 c' hc'))
    have h1 : ∀ q ∈ P, ∀ z, q z ≤ L0 z := fun q hq z => by
      obtain ⟨c, hc, hz⟩ := hcov z
      rw [← h0 c hc z hz]
      rw [hp2 c hc] at hz
      exact hz q hq
    have h2 : ∀ q ∈ P, ∀ z, q z = L0 z := fun q hq z => by
      have h3 := h1 q hq (-z)
      rw [map_neg, map_neg] at h3
      linarith [h1 q hq z]
    obtain ⟨c, hc, -⟩ := hcov 0
    have h3 : ∀ z, z ∈ coneOf (xiRay χ k) c := fun z => by
      rw [hp2 c hc]
      intro q hq
      rw [h2 q hq, h2 _ (hp1 c hc)]
    exact hz0 (pointed cs χ hF (hXi hc) (h3 _) (h3 _))

end Cor

namespace TD4

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem D4 W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : Fin 4 → Fin 4 →₀ ℝ} (hω : IsFundamentalWeights D4 ω)

/-- the simple root `j` in weight coordinates -/
noncomputable def sr (j i : Fin 4) : ℝ := if i = j then 1 else if i = 1 ∨ j = 1 then -1 / 2 else 0

include cs hω in
theorem root_cb (j : Fin 4) : (simpleRoot j : Fin 4 →₀ ℝ) = cb ω (sr j) := by
  conv_lhs => rw [expand cs hω (simpleRoot j)]
  unfold cb
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := form i j
  unfold sr
  split_ifs at this ⊢ <;> linarith

include cs hω in
/-- the middle root of the end node `j` has the coefficient `0` at `j` -/
theorem mid {j : Fin 4} (hj : j ≠ 1) : cb ω (Tl (Tc (sr j))) j = 0 := by
  have h : ∀ a b : Fin 4, Tl (Tc (sr j)) = sr 1 + sr a + sr b → a ≠ j → b ≠ j → cb ω (Tl (Tc (sr j))) j = 0 := by
    intro a b h ha hb
    rw [h, ← cb_add, ← cb_add, ← root_cb cs hω, ← root_cb cs hω, ← root_cb cs hω]
    simp [simpleRoot, ha, hb, hj.symm]
  fin_cases j
  · exact h 2 3 (by funext i; fin_cases i <;> simp [Tl, Tc, sr] <;> norm_num) (by decide) (by decide)
  · exact absurd rfl hj
  · exact h 0 3 (by funext i; fin_cases i <;> simp [Tl, Tc, sr] <;> norm_num) (by decide) (by decide)
  · exact h 0 2 (by funext i; fin_cases i <;> simp [Tl, Tc, sr] <;> norm_num) (by decide) (by decide)

theorem mid' {j : Fin 4} (hj : j ≠ 1) : Tc (Tl (Tc (Tl (-sr j)))) = Tl (Tc (sr j)) := by
  fin_cases j
  · funext i; fin_cases i <;> simp [Tl, Tc, sr] <;> norm_num
  · exact absurd rfl hj
  · funext i; fin_cases i <;> simp [Tl, Tc, sr] <;> norm_num
  · funext i; fin_cases i <;> simp [Tl, Tc, sr] <;> norm_num

theorem pair_gam {a b : Fin 4 →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : Compat χ a b) : ({a, b} : Finset (Fin 4 →₀ ℝ)) ∈ gammaC χ := by
  refine mem_gam cs χ (by simp [ha, hb]) fun x hx y hy hxy => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact h
  · exact (F44.Bridge.compat_symm cs irr χ ha hb hxy.symm).1 h
  · exact absurd rfl hxy

/-- the three labels of the end nodes at one level -/
noncomputable def tri (m : ℕ) : Finset (Fin 4 →₀ ℝ) := {lab cs χ m 0, lab cs χ m 2, lab cs χ m 3}

theorem tri_gam (m : ℕ) (hp : ∀ j ≠ 1, lab cs χ m j ∈ aPos cs) (h : ∀ i ≠ 1, ∀ j ≠ 1, i ≠ j → Compat χ (lab cs χ m i) (lab cs χ m j)) : tri cs χ m ∈ gammaC χ := by
  have hm : ∀ x ∈ tri cs χ m, ∃ j, j ≠ 1 ∧ x = lab cs χ m j := fun x hx => by
    unfold tri at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [⟨0, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
  refine mem_gam cs χ (fun x hx => ?_) fun x hx y hy hxy => ?_
  · obtain ⟨j, hj, rfl⟩ := hm x hx; exact hp j hj
  · obtain ⟨i, hi, rfl⟩ := hm x hx
    obtain ⟨j, hj, rfl⟩ := hm y hy
    exact h i hi j hj fun e => hxy (by rw [e])

variable {k : (Fin 4 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {F : (Fin 4 →₀ ℝ) × (Fin 4 →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

include hω hk hF in
/-- the inequality of the first wall -/
theorem wall1 {j : Fin 4} (m m' : ℕ) (h1 : bit χ 1 + 2 = 2 * m + bit χ j + 1) (h2 : bit χ 1 + 6 = 2 * m' + bit χ j + 1) (h3 : 2 * m' + bit χ j ≤ 7)
    (hA : wt cs χ ω 0 1 = wt cs χ ω m j - wt cs χ ω m' j) (hc : Compat χ (lab cs χ m j) (lab cs χ m' j)) :
    1 / (2 * Real.cos (Real.pi / 8)) * (F (ω 1, 0) + F (ω j, 0) + F (ω j, 0)) ≤ F (ω j, 0) + F (ω j, 0) := by
  have ho := order cs χ hω
  have l1 : 2 * m + bit χ j ≤ χ.order + 1 := by omega
  have l2 : 2 * m' + bit χ j ≤ χ.order + 1 := by omega
  have hD := pair_gam cs χ (lab_ap cs χ irr m j l1) (lab_ap cs χ irr m' j l2) hc
  have hs : (0 : ℝ) ≤ 1 / (2 * Real.cos (Real.pi / 8)) := by
    have : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    positivity
  have h := ineq cs χ irr hω hk hF hD Finset.univ _ _ (by intro i _; fin_cases i <;> exact hs) (by
    intro i _
    fin_cases i
    · exact mem_c0 cs χ irr hω hk _ 1
    · show zpw χ ((bit χ 1 + 2 : ℕ) : ℤ) _ ∈ _
      rw [h1]; exact mem_cD cs χ irr hω hk m j l1 (by simp)
    · show zpw χ ((bit χ 1 + 6 : ℕ) : ℤ) _ ∈ _
      rw [h2]; exact mem_cD cs χ irr hω hk m' j l2 (by simp)) (rel1 cs χ ho (bit χ 1) _ _ _ hA)
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, F_neg cs χ hF, F_wt' cs χ hF] at h
  linarith

include hω hk hF in
/-- the inequality of the second wall -/
theorem wall2 (m : ℕ) (h1 : ∀ j ≠ 1, bit χ 1 + 4 = 2 * m + bit χ j + 1) (h3 : ∀ j ≠ 1, 2 * m + bit χ j ≤ 7) (g g' : W)
    (hA : wt cs χ ω 0 1 = ϱ g (ω 1) - ϱ g' (ω 1)) (hB : ϱ g (ω 1) + ϱ g' (ω 1) = wt cs χ ω m 0 + wt cs χ ω m 2 + wt cs χ ω m 3)
    (hc : ∀ i ≠ 1, ∀ j ≠ 1, i ≠ j → Compat χ (lab cs χ m i) (lab cs χ m j)) :
    Real.sin (Real.pi / 8) * F (ω 1, 0) + Real.cos (Real.pi / 8) * (F (ω 0, 0) + F (ω 2, 0) + F (ω 3, 0)) ≤ F (ω 1, 0) + F (ω 1, 0) := by
  have ho := order cs χ hω
  have l1 : ∀ j ≠ 1, 2 * m + bit χ j ≤ χ.order + 1 := fun j hj => by have := h3 j hj; omega
  have hD := tri_gam cs χ m (fun j hj => lab_ap cs χ irr m j (l1 j hj)) hc
  have c0 : 0 ≤ Real.cos (Real.pi / 8) := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).le
  have s0 : 0 ≤ Real.sin (Real.pi / 8) := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
  have hm : ∀ j, j ≠ 1 → lab cs χ m j ∈ tri cs χ m → zpw χ ((bit χ 1 + 4 : ℕ) : ℤ) (wt cs χ ω m j, 0) ∈ coneOf (xiRay χ k) (joint cs χ (tri cs χ m)) := fun j hj hj' => by
    rw [h1 j hj]; exact mem_cD cs χ irr hω hk m j (l1 j hj) hj'
  have h := ineq cs χ irr hω hk hF hD Finset.univ _ _ (by intro i _; fin_cases i <;> first | exact s0 | exact c0) (by
    intro i _
    fin_cases i
    · exact mem_c0 cs χ irr hω hk _ 1
    · exact hm 0 (by decide) (by simp [tri])
    · exact hm 2 (by decide) (by simp [tri])
    · exact hm 3 (by decide) (by simp [tri])) (rel2 cs χ ho (bit χ 1) _ _ _ ![wt cs χ ω m 0, wt cs χ ω m 2, wt cs χ ω m 3] hA hB)
  rw [Fin.sum_univ_four] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, F_wt cs χ hF, F_wt' cs χ hF] at h
  linarith

end TD4

namespace TD4

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem D4 W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : Fin 4 → Fin 4 →₀ ℝ} (hω : IsFundamentalWeights D4 ω)
variable {k : (Fin 4 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {F : (Fin 4 →₀ ℝ) × (Fin 4 →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

theorem leaf : ∀ j : Fin 4, j ≠ 1 → j = 0 ∨ j = 2 ∨ j = 3 := by decide

theorem e0 : (Pi.single 0 1 : Fin 4 → ℝ) = ![1, 0, 0, 0] := by funext i; fin_cases i <;> simp
theorem e1 : (Pi.single 1 1 : Fin 4 → ℝ) = ![0, 1, 0, 0] := by funext i; fin_cases i <;> simp
theorem e2 : (Pi.single 2 1 : Fin 4 → ℝ) = ![0, 0, 1, 0] := by funext i; fin_cases i <;> simp
theorem e3 : (Pi.single 3 1 : Fin 4 → ℝ) = ![0, 0, 0, 1] := by funext i; fin_cases i <;> simp

/-- the vectors of the relation of the first wall, white centre -/
theorem vec1 {j : Fin 4} (hj : j ≠ 1) : Tc (Pi.single 1 1) = (Pi.single j 1 : Fin 4 → ℝ) - Tl (Tc (Tl (Tc (Pi.single j 1)))) := by
  rcases leaf j hj with rfl | rfl | rfl <;> simp only [e0, e1, e2, e3] <;> funext i <;> fin_cases i <;> simp [Tl, Tc]

/-- the vectors of the relation of the first wall, black centre -/
theorem vec1' {j : Fin 4} (hj : j ≠ 1) : (Pi.single 1 1 : Fin 4 → ℝ) = Tc (Tl (Tl (Pi.single j 1))) - Tc (Tl (Tc (Tl (Tc (Tl (Tl (Pi.single j 1))))))) := by
  rcases leaf j hj with rfl | rfl | rfl <;> simp only [e0, e1, e2, e3] <;> funext i <;> fin_cases i <;> simp [Tl, Tc]

theorem vec2 : Tc (Pi.single 1 1) = (Pi.single 1 1 : Fin 4 → ℝ) - Tl (Tc (Pi.single 1 1)) := by
  rw [e1]; funext i; fin_cases i <;> simp [Tl, Tc]

theorem vec3 : (Pi.single 1 1 : Fin 4 → ℝ) + Tl (Tc (Pi.single 1 1)) = Tl (Tc (Pi.single 0 1)) + Tl (Tc (Pi.single 2 1)) + Tl (Tc (Pi.single 3 1)) := by
  rw [e0, e1, e2, e3]; funext i; fin_cases i <;> simp [Tl, Tc] <;> norm_num

theorem vec2' : (Pi.single 1 1 : Fin 4 → ℝ) = Tc (Pi.single 1 1) - Tc (Tl (Tc (Pi.single 1 1))) := by
  rw [e1]; funext i; fin_cases i <;> simp [Tl, Tc]

theorem vec3' : Tc (Pi.single 1 1 : Fin 4 → ℝ) + Tc (Tl (Tc (Pi.single 1 1))) =
    Tc (Tl (Tc (Tl (Tl (Pi.single 0 1))))) + Tc (Tl (Tc (Tl (Tl (Pi.single 2 1))))) + Tc (Tl (Tc (Tl (Tl (Pi.single 3 1))))) := by
  rw [e0, e1, e2, e3]; funext i; fin_cases i <;> simp [Tl, Tc] <;> norm_num

include hω hk hF in
set_option maxHeartbeats 1600000 in
/-- a symmetric convex function that is linear on the cones is zero at the fundamental weights -/
theorem zero_wt : F (ω 1, 0) = 0 ∧ F (ω 0, 0) = 0 ∧ F (ω 2, 0) = 0 ∧ F (ω 3, 0) = 0 := by
  have ho := order cs χ hω
  have hc := act_c cs χ hω
  have hl := act_l cs χ hω
  have hcol := fun {j : Fin 4} (hj : j ≠ 1) => col cs χ hj
  have hnn := fun z => nonneg cs χ irr hω hk hF z
  have hs := root_cb cs hω
  have hng : ∀ j : Fin 4, -(simpleRoot j : Fin 4 →₀ ℝ) = cb ω (-sr j) := fun j => by rw [hs, cb_neg]
  have ap := fun (m : ℕ) (j : Fin 4) (h : 2 * m + bit χ j ≤ 7) => lab_ap cs χ irr m j (by omega)
  have hsh := fun (m n : ℕ) (i j : Fin 4) (h : 2 * m + bit χ i + 2 ≤ 7) (h' : 2 * n + bit χ j + 2 ≤ 7) => lab_shift cs χ irr m n i j (by omega) (by omega)
  have hne : ∀ i j : Fin 4, i ≠ j → (-(simpleRoot j : Fin 4 →₀ ℝ)) i = 0 := fun i j h => by simp [simpleRoot, h.symm]
  suffices h : (∀ j ≠ 1, 1 / (2 * Real.cos (Real.pi / 8)) * (F (ω 1, 0) + F (ω j, 0) + F (ω j, 0)) ≤ F (ω j, 0) + F (ω j, 0)) ∧
      Real.sin (Real.pi / 8) * F (ω 1, 0) + Real.cos (Real.pi / 8) * (F (ω 0, 0) + F (ω 2, 0) + F (ω 3, 0)) ≤ F (ω 1, 0) + F (ω 1, 0) from
    close (hnn _) (hnn _) (hnn _) (hnn _) (h.1 0 (by decide)) (h.1 2 (by decide)) (h.1 3 (by decide)) h.2
  cases h : χ.colour 1
  · -- the centre is white
    rw [h] at hc hl
    simp only [Bool.not_false] at hl
    have hj1 : ∀ j ≠ (1 : Fin 4), χ.colour j = true := fun j hj => by rw [hcol hj, h]; rfl
    have b1 : bit χ 1 = 0 := by simp [bit, h]
    have bj : ∀ j ≠ (1 : Fin 4), bit χ j = 1 := fun j hj => by simp [bit, hj1 j hj]
    have L0 : ∀ j ≠ (1 : Fin 4), lab cs χ 0 j = cb ω (sr j) := fun j hj => by rw [lab_zero, hj1 j hj, ite_eq_left rfl, hs]
    have L1 : ∀ j ≠ (1 : Fin 4), lab cs χ 1 j = cb ω (Tl (Tc (sr j))) := fun j hj => by
      rw [lab_succ, L0 j hj, F16.Glue.geometricRepresentation_mul_apply, hc, hl]
    have L3 : ∀ j ≠ (1 : Fin 4), lab cs χ 3 j = -simpleRoot j := fun j hj => by
      rw [lab_succ, lab_succ, L1 j hj, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hc, hl, hc, hl, Tlc3, hng]
    have w1 : wt cs χ ω 0 1 = cb ω (Tc (Pi.single 1 1)) := by
      rw [wt_zero, h, ite_eq_right (by decide), cb_single ω 1, hc]
    have w0 : ∀ j ≠ (1 : Fin 4), wt cs χ ω 0 j = cb ω (Pi.single j 1) := fun j hj => by rw [wt_zero, hj1 j hj, ite_eq_left rfl, cb_single ω j]
    refine ⟨fun j hj => wall1 cs χ hω hk hF 0 2 (by have := bj j hj; omega) (by have := bj j hj; omega) (by have := bj j hj; omega) ?_ ?_, ?_⟩
    · rw [wt_succ, wt_succ, w0 j hj, w1, hc, hl, hc, hl, cb_sub, ← vec1 hj]
    · refine (F44.Bridge.compat_symm cs irr χ (ap 2 j (by have := bj j hj; omega)) (ap 0 j (by have := bj j hj; omega)) ?_).1 ?_
      · intro e
        have e1 := lab_idx cs χ irr 2 j (by have := bj j hj; omega)
        rw [e, lab_idx cs χ irr 0 j (by have := bj j hj; omega)] at e1; omega
      · rw [← hsh 2 0 j j (by have := bj j hj; omega) (by have := bj j hj; omega), L3 j hj, F72.Rot.compat_neg_simpleRoot cs χ j (ap 1 j (by have := bj j hj; omega)), L1 j hj]
        exact mid cs hω hj
    · refine wall2 cs χ hω hk hF 1 (fun j hj => by rw [b1, bj j hj]) (fun j hj => by rw [bj j hj]; omega) 1 (χ.prod true * χ.prod false) ?_ ?_ fun i hi j hj hij => ?_
      · rw [w1, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_mul_apply, cb_single ω 1, hc, hl, cb_sub]
        exact congrArg _ vec2
      · rw [wt_succ, wt_succ, wt_succ, w0 0 (by decide), w0 2 (by decide), w0 3 (by decide), F16.Glue.geometricRepresentation_one_apply,
          F16.Glue.geometricRepresentation_mul_apply, cb_single ω 1]
        simp only [hc, hl, cb_add]
        exact congrArg _ vec3
      · rw [← hsh 1 1 i j (by have := bj i hi; omega) (by have := bj j hj; omega), ← hsh 2 2 i j (by have := bj i hi; omega) (by have := bj j hj; omega), L3 i hi,
          F72.Rot.compat_neg_simpleRoot cs χ i (ap 3 j (by have := bj j hj; omega)), L3 j hj]
        exact hne i j hij
  · -- the centre is black
    rw [h] at hc hl
    simp only [Bool.not_true] at hl
    have hj1 : ∀ j ≠ (1 : Fin 4), χ.colour j = false := fun j hj => by rw [hcol hj, h]; rfl
    have b1 : bit χ 1 = 1 := by simp [bit, h]
    have bj : ∀ j ≠ (1 : Fin 4), bit χ j = 0 := fun j hj => by simp [bit, hj1 j hj]
    have L0 : ∀ j ≠ (1 : Fin 4), lab cs χ 0 j = -simpleRoot j := fun j hj => by rw [lab_zero, hj1 j hj, ite_eq_right (by decide)]
    have L2 : ∀ j ≠ (1 : Fin 4), lab cs χ 2 j = cb ω (Tl (Tc (sr j))) := fun j hj => by
      rw [lab_succ, lab_succ, L0 j hj, hng, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, hl, hc, hl, hc, mid' hj]
    have w1 : wt cs χ ω 0 1 = cb ω (Pi.single 1 1) := by rw [wt_zero, h, ite_eq_left rfl, cb_single ω 1]
    have w0 : ∀ j ≠ (1 : Fin 4), wt cs χ ω 0 j = cb ω (Tl (Pi.single j 1)) := fun j hj => by
      rw [wt_zero, hj1 j hj, ite_eq_right (by decide), cb_single ω j, hl]
    refine ⟨fun j hj => wall1 cs χ hω hk hF 1 3 (by have := bj j hj; omega) (by have := bj j hj; omega) (by have := bj j hj; omega) ?_ ?_, ?_⟩
    · rw [wt_succ cs χ ω 2 j, wt_succ cs χ ω 1 j, wt_succ cs χ ω 0 j, w0 j hj, w1]
      simp only [hc, hl, cb_sub]
      exact congrArg _ (vec1' hj)
    · rw [hsh 0 2 j j (by have := bj j hj; omega) (by have := bj j hj; omega), L0 j hj, F72.Rot.compat_neg_simpleRoot cs χ j (ap 2 j (by have := bj j hj; omega)), L2 j hj]
      exact mid cs hω hj
    · refine wall2 cs χ hω hk hF 2 (fun j hj => by rw [b1, bj j hj]) (fun j hj => by rw [bj j hj]; omega) (χ.prod true) (χ.prod true * χ.prod false * χ.prod true) ?_ ?_ fun i hi j hj hij => ?_
      · rw [w1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, cb_single ω 1]
        simp only [hc, hl, cb_sub]
        exact congrArg _ vec2'
      · rw [wt_succ, wt_succ, wt_succ, wt_succ, wt_succ, wt_succ, w0 0 (by decide), w0 2 (by decide), w0 3 (by decide),
          F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, cb_single ω 1]
        simp only [hc, hl, cb_add]
        exact congrArg _ vec3'
      · rw [hsh 1 1 i j (by have := bj i hi; omega) (by have := bj j hj; omega), hsh 0 0 i j (by have := bj i hi; omega) (by have := bj j hj; omega), L0 i hi,
          F72.Rot.compat_neg_simpleRoot cs χ i (ap 0 j (by have := bj j hj; omega)), L0 j hj]
        exact hne i j hij

end TD4

theorem nopolyD4 : IsRigid D4 := by
  intro W _ _ cs χ ω hω k hk
  have H : ∀ f, LinearOnCones cs χ ω k f → Subadd f → ∃ L : ((Fin 4 →₀ ℝ) × (Fin 4 →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z := fun f hf hs =>
    rigid_of cs χ TD4.irr hω hk (fun F hF => zero_of cs χ TD4.irr hω hk hF (by
      obtain ⟨h1, h0, h2, h3⟩ := TD4.zero_wt cs χ hω hk hF
      intro i; fin_cases i
      exacts [h0, h1, h2, h3])) hf hs
  exact ⟨H, corollaries cs χ TD4.irr hω hk H⟩

/-- a symmetric function that is linear on the cones is homogeneous -/
theorem homog {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F) {r : ℝ} (hr : 0 ≤ r) (z) : F (r • z) = r * F z := by
  have hfan : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  obtain ⟨c, hc, l, hl, hz⟩ := hfan.2.2.2.2 z trivial
  obtain ⟨L, hL⟩ := hF.pl _ ⟨c, hc, rfl⟩
  rw [hL z ⟨l, hl, hz⟩, hL (r • z) ⟨fun a => r * l a, fun a ha => mul_nonneg hr (hl a ha), by rw [hz, Finset.smul_sum]; simp only [smul_smul]⟩, map_smul, smul_eq_mul]

namespace TH3

/-- the golden ratio -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem φ_sq : φ * φ = φ + 1 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold φ; linarith

theorem φ_bd : 1.6180 < φ ∧ φ < 1.6181 := by
  have h1 : (2.2360 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 5 < 2.2362 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold φ; constructor <;> linarith

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem _root_.CoxeterMatrix.H₃ W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem ent : ∀ i j : Fin 3, _root_.CoxeterMatrix.H₃ i j = if i = j then 1 else if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then 3 else if i = 1 ∨ j = 1 then 5 else 2 := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem adj {i : Fin 3} (h : i ≠ 1) : (coxeterGraph _root_.CoxeterMatrix.H₃).Adj i 1 := by
  refine ⟨h, Or.inl ?_⟩
  show _root_.CoxeterMatrix.H₃ i 1 ≠ 2
  rw [ent]; revert h; revert i; decide

theorem irr : F16.IsIrreducible _root_.CoxeterMatrix.H₃ := by
  have h : ∀ i : Fin 3, (coxeterGraph _root_.CoxeterMatrix.H₃).Reachable i 1 := fun i => by
    by_cases hi : i = 1
    · rw [hi]
    · exact (adj hi).reachable
  exact ⟨⟨1⟩, { preconnected := fun x y => (h x).trans (h y).symm, nonempty := ⟨1⟩ }⟩

theorem col {i : Fin 3} (h : i ≠ 1) : χ.colour i = !χ.colour 1 := by
  have := F16.Glue.colour_ne_of_adj χ (adj h)
  cases h1 : χ.colour i <;> cases h2 : χ.colour 1 <;> simp_all

theorem form (i j : Fin 3) : 2 * F16.CoxeterMatrix.geometricForm _root_.CoxeterMatrix.H₃ (simpleRoot i) (simpleRoot j) =
    if i = j then 2 else if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then -1 else if i = 1 ∨ j = 1 then -φ else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, ent]
  split_ifs
  · simp
  · push_cast; rw [Real.cos_pi_div_three]; norm_num
  · push_cast; rw [Real.cos_pi_div_five]; unfold φ; ring
  · push_cast; rw [Real.cos_pi_div_two]; norm_num

/-- the reflection in the middle node, in weight coordinates -/
noncomputable def Tc (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0 + v 1, -v 1, v 2 + φ * v 1]
/-- the product of the reflections in the two end nodes, in weight coordinates -/
noncomputable def Tl (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 0, v 1 + v 0 + φ * v 2, -v 2]

variable {ω : Fin 3 → Fin 3 →₀ ℝ} (hω : IsFundamentalWeights _root_.CoxeterMatrix.H₃ ω)

include hω in
theorem act_c (v : Fin 3 → ℝ) : ϱ (χ.prod (χ.colour 1)) (cb ω v) = cb ω (Tc v) := by
  unfold cb
  rw [prod_comb cs χ hω]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [form, Fin.sum_univ_three, col cs χ (show (0 : Fin 3) ≠ 1 by decide), col cs χ (show (2 : Fin 3) ≠ 1 by decide)]
  fin_cases j <;> cases χ.colour 1 <;> simp [Tc] <;> ring

include hω in
theorem act_l (v : Fin 3 → ℝ) : ϱ (χ.prod (!χ.colour 1)) (cb ω v) = cb ω (Tl v) := by
  unfold cb
  rw [prod_comb cs χ hω]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [form, Fin.sum_univ_three, col cs χ (show (0 : Fin 3) ≠ 1 by decide), col cs χ (show (2 : Fin 3) ≠ 1 by decide)]
  fin_cases j <;> cases χ.colour 1 <;> simp [Tl] <;> ring

theorem p2 : φ ^ 2 = φ + 1 := by rw [pow_two]; exact φ_sq
theorem p3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * p2
theorem p4 : φ ^ 4 = 3 * φ + 2 := by linear_combination (φ ^ 2 + φ + 2) * p2
theorem p5 : φ ^ 5 = 5 * φ + 3 := by linear_combination (φ ^ 3 + φ ^ 2 + 2 * φ + 3) * p2

/-- comparison of two expressions in the golden ratio -/
macro "gold" : tactic => `(tactic| (try ring_nf) <;> (try simp only [p2, p3, p4, p5]) <;> (try ring))

/-- the square of the Coxeter element, in weight coordinates -/
theorem cl2 (v : Fin 3 → ℝ) : Tc (Tl (Tc (Tl v))) = ![φ * v 0 + φ * v 1 + v 2, -φ * v 0 - (φ + 1) * v 1 - (φ + 1) * v 2, v 0 + (φ + 1) * v 1 + (φ + 1) * v 2] := by
  funext i; fin_cases i <;> simp [Tc, Tl] <;> gold

theorem cl4 (v : Fin 3 → ℝ) : Tc (Tl (Tc (Tl (Tc (Tl (Tc (Tl v))))))) = -Tl (Tc v) := by
  rw [cl2, cl2]; funext i; fin_cases i <;> simp [Tc, Tl] <;> gold

theorem TT (v : Fin 3 → ℝ) : Tc (Tc v) = v := by funext i; fin_cases i <;> simp [Tc]
theorem LL (v : Fin 3 → ℝ) : Tl (Tl v) = v := by funext i; fin_cases i <;> simp [Tl] <;> ring

theorem Tn (v : Fin 3 → ℝ) : Tc (-v) = -Tc v := by funext i; fin_cases i <;> simp [Tc] <;> ring
theorem Ln (v : Fin 3 → ℝ) : Tl (-v) = -Tl v := by funext i; fin_cases i <;> simp [Tl] <;> ring

theorem cl5 (v : Fin 3 → ℝ) : Tc (Tl (Tc (Tl (Tc (Tl (Tc (Tl (Tc (Tl v))))))))) = -v := by
  rw [cl4]
  have h : Tl (Tc (Tc (Tl v))) = v := by rw [TT, LL]
  rw [h]

theorem lc5 (v : Fin 3 → ℝ) : Tl (Tc (Tl (Tc (Tl (Tc (Tl (Tc (Tl (Tc v))))))))) = -v := by
  have h := congrArg Tl (cl5 (Tl v))
  rwa [LL, Ln, LL] at h

include hω in
theorem cox5 (v : Fin 3 → ℝ) : ϱ ((χ.prod true * χ.prod false) ^ 5) (cb ω v) = cb ω (-v) := by
  simp only [pow_succ, pow_zero, one_mul, F16.Glue.geometricRepresentation_mul_apply]
  have h1 := act_c cs χ hω
  have h2 := act_l cs χ hω
  cases h : χ.colour 1 <;> simp only [h, Bool.not_true, Bool.not_false] at h1 h2
  · simp only [h1, h2, lc5]
  · simp only [h1, h2, cl5]

include hω in
theorem cox2 : ϱ ((χ.prod true * χ.prod false) ^ 2) (ω 1) ≠ ω 1 := by
  intro h3
  rw [cb_single ω 1] at h3
  simp only [pow_succ, pow_zero, one_mul, F16.Glue.geometricRepresentation_mul_apply] at h3
  have h1 := act_c cs χ hω
  have h2 := act_l cs χ hω
  have hb := φ_bd.1
  cases h : χ.colour 1 <;> simp only [h, Bool.not_true, Bool.not_false] at h1 h2 <;> simp only [h1, h2] at h3 <;>
    have h4 := congrFun (cb_inj hω h3) 0 <;> simp [Tc, Tl] at h4 <;> nlinarith [φ_sq]

include hω in
theorem order : χ.order = 10 := by
  have hv : ∀ v : Fin 3 →₀ ℝ, ∃ x, v = cb ω x := fun v => ⟨_, expand cs hω v⟩
  have h10 : (χ.prod true * χ.prod false) ^ 10 = 1 := by
    apply F16.Glue.geometricRepresentation_injective cs
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := hv v
    rw [show 10 = 5 + 5 from rfl, pow_add, F16.Glue.geometricRepresentation_mul_apply, cox5 cs χ hω, cox5 cs χ hω, neg_neg, F16.Glue.geometricRepresentation_one_apply]
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h10 fun p hp hd => ?_
  have h : p = 2 ∨ p = 5 := by
    have h1 : p ∈ Nat.primeFactors 10 := Nat.mem_primeFactors.2 ⟨hp, hd, by norm_num⟩
    have h2 : Nat.primeFactors 10 = {2, 5} := by decide +kernel
    rw [h2] at h1; simpa using h1
  rcases h with rfl | rfl
  · intro h
    have h1 := cox5 cs χ hω (Pi.single 1 1)
    rw [show 10 / 2 = 5 from rfl] at h
    rw [h, F16.Glue.geometricRepresentation_one_apply] at h1
    have := congrFun (cb_inj hω h1) 1
    simp at this; norm_num at this
  · intro h
    refine cox2 cs χ hω ?_
    rw [show 10 / 5 = 2 from rfl] at h
    rw [h, F16.Glue.geometricRepresentation_one_apply]

/-- the numbers of the certificate -/
theorem nums : ∃ c s q t : ℝ, c = Real.cos (Real.pi / 12) ∧ s = Real.sin (Real.pi / 12) ∧ q = Real.cos (Real.pi / 6) ∧ t = Real.sin (Real.pi / 6) ∧
    2 * c ^ 2 = 1 + q ∧ 2 * c * s = t ∧ c ^ 2 + s ^ 2 = 1 ∧ 4 * q ^ 2 = 3 ∧ 0 < c ∧ 0 < s ∧ 0 < q := by
  have h2 : (2 : ℝ) * (Real.pi / 12) = Real.pi / 6 := by ring
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_, ?_, Real.cos_sq_add_sin_sq _, ?_, ?_, ?_, ?_⟩
  · rw [← h2, Real.cos_two_mul]; ring
  · rw [← h2, Real.sin_two_mul]; ring
  · rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  · rw [Real.cos_pi_div_six]; positivity

theorem trig : Real.cos (5 * (Real.pi / 12)) = Real.sin (Real.pi / 12) ∧ Real.sin (5 * (Real.pi / 12)) = Real.cos (Real.pi / 12) ∧
    Real.cos (7 * (Real.pi / 12)) = -Real.sin (Real.pi / 12) ∧ Real.sin (7 * (Real.pi / 12)) = Real.cos (Real.pi / 12) ∧
    Real.cos (6 * (Real.pi / 12)) = 0 ∧ Real.sin (6 * (Real.pi / 12)) = 1 ∧ Real.cos (2 * (Real.pi / 12)) = Real.cos (Real.pi / 6) ∧
    Real.sin (2 * (Real.pi / 12)) = Real.sin (Real.pi / 6) ∧ Real.cos (10 * (Real.pi / 12)) = -Real.cos (Real.pi / 6) ∧
    Real.sin (10 * (Real.pi / 12)) = Real.sin (Real.pi / 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 5 * (Real.pi / 12) = Real.pi / 2 - Real.pi / 12 by ring, Real.cos_pi_div_two_sub]
  · rw [show 5 * (Real.pi / 12) = Real.pi / 2 - Real.pi / 12 by ring, Real.sin_pi_div_two_sub]
  · rw [show 7 * (Real.pi / 12) = Real.pi / 12 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  · rw [show 7 * (Real.pi / 12) = Real.pi / 12 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  · rw [show 6 * (Real.pi / 12) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [show 6 * (Real.pi / 12) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · congr 1; ring
  · congr 1; ring
  · rw [show 10 * (Real.pi / 12) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub]
  · rw [show 10 * (Real.pi / 12) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub]

variable (ho : χ.order = 10)

include ho in
theorem zp (n : ℤ) (v : Fin 3 →₀ ℝ) : zpw χ n (v, 0) = (Real.cos (n * (Real.pi / 12)) • v, Real.sin (n * (Real.pi / 12)) • v) := by
  unfold zpw
  rw [ho, show (((10 : ℕ) : ℝ) + 2) = 12 by norm_num]
  simp

include ho in
/-- first wall: `ζ x + ζ⁻¹ (-y) = (A + ζ² x + ζ¹⁰ y) / (2 cos (π/12))` for `A = x - y`, turned by `ζ^k` -/
theorem rel1 (k : ℕ) (x y A : Fin 3 →₀ ℝ) (h : A = x - y) :
    zpw χ ((k : ℤ) + 1) (x, 0) + zpw χ ((k : ℤ) - 1) (-y, 0) =
      ∑ i : Fin 3, (![1 / (2 * Real.cos (Real.pi / 12)), 1 / (2 * Real.cos (Real.pi / 12)), 1 / (2 * Real.cos (Real.pi / 12))] : Fin 3 → ℝ) i •
        (![zpw χ (k : ℕ) (A, 0), zpw χ (k + 2 : ℕ) (x, 0), zpw χ (k + 10 : ℕ) (y, 0)] : Fin 3 → (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) i := by
  have h0 : zpw χ 1 (x, 0) + zpw χ (-1) (-y, 0) = (1 / (2 * Real.cos (Real.pi / 12))) • (A, 0) + (1 / (2 * Real.cos (Real.pi / 12))) • zpw χ 2 (x, 0) +
      (1 / (2 * Real.cos (Real.pi / 12))) • zpw χ 10 (y, 0) := by
    obtain ⟨c, s, q, t, hc, hs, hq, hq', e1, e2, e3, e4, c0, s0, q0⟩ := nums
    obtain ⟨-, -, -, -, -, -, t1, t2, t3, t4⟩ := trig
    simp only [zp cs χ ho]
    push_cast
    rw [t1, t2, t3, t4, ← hq, ← hq', show (1 : ℝ) * (Real.pi / 12) = Real.pi / 12 by ring, show (-1 : ℝ) * (Real.pi / 12) = -(Real.pi / 12) by ring, Real.cos_neg, Real.sin_neg, ← hc, ← hs, h]
    have e5 : 1 / (2 * c) * (1 + q) = c := by rw [← e1]; field_simp
    have e6 : 1 / (2 * c) * t = s := by rw [← e2]; field_simp
    refine Prod.ext ?_ ?_ <;> ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.neg_apply, smul_eq_mul, smul_zero, Finsupp.coe_zero, Pi.zero_apply]
    · linear_combination (y i - x i) * e5
    · linear_combination (-x i - y i) * e6
  have h1 := congrArg (zpw χ (k : ℤ)) h0
  simp only [zpw_lin, zpw_smul, ← zpw_add] at h1
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  exact h1

include ho in
/-- second wall: `ζ P + ζ⁻¹ Q = c A + φ c A' + (s/φ) ζ⁶ E` for `P + Q = A + φ A'` and `E = φ (P - Q)`, turned by `ζ^k`; `1/φ = φ - 1` -/
theorem rel2 (k : ℕ) (P Q A A' E : Fin 3 →₀ ℝ) (h : P + Q = A + φ • A') (h' : E = φ • (P - Q)) :
    zpw χ ((k : ℤ) + 1) (P, 0) + zpw χ ((k : ℤ) - 1) (Q, 0) =
      ∑ i : Fin 3, (![Real.cos (Real.pi / 12), φ * Real.cos (Real.pi / 12), Real.sin (Real.pi / 12) * (φ - 1)] : Fin 3 → ℝ) i •
        (![zpw χ (k : ℕ) (A, 0), zpw χ (k : ℕ) (A', 0), zpw χ (k + 6 : ℕ) (E, 0)] : Fin 3 → (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) i := by
  have h0 : zpw χ 1 (P, 0) + zpw χ (-1) (Q, 0) = Real.cos (Real.pi / 12) • (A, 0) + (φ * Real.cos (Real.pi / 12)) • (A', 0) +
      (Real.sin (Real.pi / 12) * (φ - 1)) • zpw χ 6 (E, 0) := by
    obtain ⟨-, -, -, -, t5, t6, -, -, -, -⟩ := trig
    simp only [zp cs χ ho]
    push_cast
    rw [t5, t6, show (1 : ℝ) * (Real.pi / 12) = Real.pi / 12 by ring, show (-1 : ℝ) * (Real.pi / 12) = -(Real.pi / 12) by ring, Real.cos_neg, Real.sin_neg, h']
    refine Prod.ext ?_ ?_ <;> ext i <;> have h2 := DFunLike.congr_fun h i <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, smul_zero, Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
    · linear_combination Real.cos (Real.pi / 12) * h2
    · linear_combination (-Real.sin (Real.pi / 12) * (P i - Q i)) * φ_sq
  have h1 := congrArg (zpw χ (k : ℤ)) h0
  simp only [zpw_lin, zpw_smul, ← zpw_add] at h1
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  exact h1

include ho in
/-- third wall: `ζ⁵ R + (ζ⁷ S + (s/φ) A) = s A' + φ c ζ⁶ E` for `R - S = A' - (φ - 1) A` and `R + S = φ E`, turned by `ζ^k` -/
theorem rel3 (k : ℕ) (R S A A' E : Fin 3 →₀ ℝ) (h : R - S = A' - (φ - 1) • A) (h' : R + S = φ • E) :
    zpw χ ((k : ℤ) + 5) (R, 0) + (zpw χ ((k : ℤ) + 7) (S, 0) + (Real.sin (Real.pi / 12) * (φ - 1)) • zpw χ (k : ℕ) (A, 0)) =
      ∑ i : Fin 2, (![Real.sin (Real.pi / 12), φ * Real.cos (Real.pi / 12)] : Fin 2 → ℝ) i •
        (![zpw χ (k : ℕ) (A', 0), zpw χ (k + 6 : ℕ) (E, 0)] : Fin 2 → (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) i := by
  have h0 : zpw χ 5 (R, 0) + (zpw χ 7 (S, 0) + (Real.sin (Real.pi / 12) * (φ - 1)) • (A, 0)) = Real.sin (Real.pi / 12) • (A', 0) +
      (φ * Real.cos (Real.pi / 12)) • zpw χ 6 (E, 0) := by
    obtain ⟨t1, t2, t3, t4, t5, t6, -, -, -, -⟩ := trig
    simp only [zp cs χ ho]
    push_cast
    rw [t1, t2, t3, t4, t5, t6]
    refine Prod.ext ?_ ?_ <;> ext i <;> have h2 := DFunLike.congr_fun h i <;> have h3 := DFunLike.congr_fun h' i <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, smul_zero, Finsupp.coe_zero, Pi.zero_apply] at h2 h3 ⊢
    · linear_combination Real.sin (Real.pi / 12) * h2
    · linear_combination Real.cos (Real.pi / 12) * h3
  have h1 := congrArg (zpw χ (k : ℤ)) h0
  simp only [zpw_lin, zpw_smul, ← zpw_add] at h1
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  exact h1

/-- the three inequalities have only the zero solution -/
theorem close {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (e1 : 1 / (2 * Real.cos (Real.pi / 12)) * (b + a + a) ≤ a + a)
    (e2 : Real.cos (Real.pi / 12) * a + φ * Real.cos (Real.pi / 12) * d + Real.sin (Real.pi / 12) * (φ - 1) * b ≤ b + b)
    (e3 : Real.sin (Real.pi / 12) * d + φ * Real.cos (Real.pi / 12) * b ≤ d + d + Real.sin (Real.pi / 12) * (φ - 1) * a) : a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨c, s, q, t, hc, hs, -, -, e4, -, e6, e7, c0, s0, q0⟩ := nums
  obtain ⟨f1, f2⟩ := φ_bd
  rw [← hc] at e1 e2 e3; rw [← hs] at e2 e3
  have q1 : 0.8660 < q := lt_of_pow_lt_pow_left₀ 2 q0.le (by linarith)
  have q2 : q < 0.8661 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have c1 : 0.9659 < c := lt_of_pow_lt_pow_left₀ 2 c0.le (by linarith)
  have c2 : c < 0.9660 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have s1 : 0.2587 < s := lt_of_pow_lt_pow_left₀ 2 s0.le (by linarith)
  have s2 : s < 0.2589 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have g1 : b + a + a ≤ 2 * c * (a + a) := by
    have h' := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ 2 * c by positivity)
    have e : 2 * c * (1 / (2 * c) * (b + a + a)) = b + a + a := by field_simp
    rwa [e] at h'
  have r1 : 0.1598 ≤ s * (φ - 1) := by
    have := mul_le_mul s1.le (show (0.6180 : ℝ) ≤ φ - 1 by linarith) (by norm_num) s0.le; linarith
  have r2 : s * (φ - 1) ≤ 0.1601 := by
    have := mul_le_mul s2.le (show φ - 1 ≤ 0.6181 by linarith) (by linarith) (by norm_num); linarith
  have r3 : 1.5628 ≤ φ * c := by
    have := mul_le_mul f1.le c1.le (by norm_num) (by linarith); linarith
  have k1 : 2 * c * (a + a) ≤ 3.864 * a := by
    have := mul_le_mul_of_nonneg_right c2.le ha; linarith
  have k2 := mul_le_mul_of_nonneg_right c1.le ha
  have k3 := mul_le_mul_of_nonneg_right r3 hd
  have k4 := mul_le_mul_of_nonneg_right r1 hb
  have k5 := mul_le_mul_of_nonneg_right s1.le hd
  have k6 := mul_le_mul_of_nonneg_right r3 hb
  have k7 := mul_le_mul_of_nonneg_right r2 ha
  have z1 : a ≤ 0 := by linarith
  have z2 : b ≤ 0 := by linarith
  have z3 : d ≤ 0 := by linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end TH3

namespace TH3

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem _root_.CoxeterMatrix.H₃ W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : Fin 3 → Fin 3 →₀ ℝ} (hω : IsFundamentalWeights _root_.CoxeterMatrix.H₃ ω)

theorem p6 : φ ^ 6 = 8 * φ + 5 := by linear_combination (φ ^ 4 + φ ^ 3 + 2 * φ ^ 2 + 3 * φ + 5) * p2
theorem p7 : φ ^ 7 = 13 * φ + 8 := by linear_combination (φ ^ 5 + φ ^ 4 + 2 * φ ^ 3 + 3 * φ ^ 2 + 5 * φ + 8) * p2

/-- comparison of two expressions in the golden ratio -/
macro "gold2" : tactic => `(tactic| (try ring_nf) <;> (try simp only [p2, p3, p4, p5, p6, p7]) <;> (try ring_nf) <;> (try simp))

/-- the simple root `j` in weight coordinates -/
noncomputable def sr (j i : Fin 3) : ℝ := if i = j then 1 else if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then -1 / 2 else if i = 1 ∨ j = 1 then -φ / 2 else 0

include cs hω in
theorem root_cb (j : Fin 3) : (simpleRoot j : Fin 3 →₀ ℝ) = cb ω (sr j) := by
  conv_lhs => rw [expand cs hω (simpleRoot j)]
  unfold cb
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := form i j
  unfold sr
  split_ifs at this ⊢ <;> linarith

theorem cb_smul (r : ℝ) (v : Fin 3 → ℝ) : r • cb ω v = cb ω (r • v) := by
  unfold cb; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; rfl

include cs hω in
theorem mid : cb ω (Tl (Tc (sr 0))) 0 = 0 := by
  have h : Tl (Tc (sr 0)) = sr 1 + φ • sr 2 := by
    funext i; fin_cases i <;> simp [Tl, Tc, sr] <;> gold2
  rw [h, ← cb_add, ← cb_smul, ← root_cb cs hω, ← root_cb cs hω]
  simp [simpleRoot]

theorem pair_gam {a b : Fin 3 →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : Compat χ a b) : ({a, b} : Finset (Fin 3 →₀ ℝ)) ∈ gammaC χ := by
  refine mem_gam cs χ (by simp [ha, hb]) fun x hx y hy hxy => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact h
  · exact (F44.Bridge.compat_symm cs irr χ ha hb hxy.symm).1 h
  · exact absurd rfl hxy

variable {k : (Fin 3 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {F : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

theorem c0 : 0 ≤ Real.cos (Real.pi / 12) := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).le
theorem s0 : 0 ≤ Real.sin (Real.pi / 12) := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le

include hω hk hF in
/-- the inequality of the first wall -/
theorem wall1 (m m' : ℕ) (h1 : bit χ 1 + 2 = 2 * m + bit χ 0 + 1) (h2 : bit χ 1 + 10 = 2 * m' + bit χ 0 + 1) (h3 : 2 * m' + bit χ 0 ≤ 11)
    (hA : wt cs χ ω 0 1 = wt cs χ ω m 0 - wt cs χ ω m' 0) (hc : Compat χ (lab cs χ m 0) (lab cs χ m' 0)) :
    1 / (2 * Real.cos (Real.pi / 12)) * (F (ω 1, 0) + F (ω 0, 0) + F (ω 0, 0)) ≤ F (ω 0, 0) + F (ω 0, 0) := by
  have ho := order cs χ hω
  have l1 : 2 * m + bit χ 0 ≤ χ.order + 1 := by omega
  have l2 : 2 * m' + bit χ 0 ≤ χ.order + 1 := by omega
  have hD := pair_gam cs χ (lab_ap cs χ irr m 0 l1) (lab_ap cs χ irr m' 0 l2) hc
  have hs : (0 : ℝ) ≤ 1 / (2 * Real.cos (Real.pi / 12)) := by have := c0; positivity
  have h := ineq cs χ irr hω hk hF hD Finset.univ _ _ (by intro i _; fin_cases i <;> exact hs) (by
    intro i _
    fin_cases i
    · exact mem_c0 cs χ irr hω hk _ 1
    · show zpw χ ((bit χ 1 + 2 : ℕ) : ℤ) _ ∈ _
      rw [h1]; exact mem_cD cs χ irr hω hk m 0 l1 (by simp)
    · show zpw χ ((bit χ 1 + 10 : ℕ) : ℤ) _ ∈ _
      rw [h2]; exact mem_cD cs χ irr hω hk m' 0 l2 (by simp)) (rel1 cs χ ho (bit χ 1) _ _ _ hA)
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, F_neg cs χ hF, F_wt' cs χ hF] at h
  linarith

include hω in
theorem half (n : ℕ) (v : Fin 3 →₀ ℝ) : zpw χ (n + 12 : ℕ) (-v, 0) = zpw χ (n : ℕ) (v, 0) := by
  rw [zp cs χ (order cs χ hω), zp cs χ (order cs χ hω)]
  push_cast
  rw [show ((n : ℝ) + 12) * (Real.pi / 12) = n * (Real.pi / 12) + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
  simp

include hω hk hF in
/-- the inequality of the second wall -/
theorem wall2 (m : ℕ) (h1 : bit χ 1 + 6 = 2 * m + bit χ 0 + 1) (h2 : bit χ 2 = bit χ 0) (h3 : 2 * m + bit χ 0 ≤ 11) (g g' : W)
    (hA : ϱ g (ω 1) + ϱ g' (ω 1) = wt cs χ ω m 0 + φ • wt cs χ ω m 2) (hB : -wt cs χ ω 0 1 = φ • (ϱ g (ω 1) - ϱ g' (ω 1)))
    (hc : Compat χ (lab cs χ m 0) (lab cs χ m 2)) :
    Real.cos (Real.pi / 12) * F (ω 0, 0) + φ * Real.cos (Real.pi / 12) * F (ω 2, 0) + Real.sin (Real.pi / 12) * (φ - 1) * F (ω 1, 0) ≤ F (ω 1, 0) + F (ω 1, 0) := by
  have ho := order cs χ hω
  have l1 : 2 * m + bit χ 0 ≤ χ.order + 1 := by omega
  have l2 : 2 * m + bit χ 2 ≤ χ.order + 1 := by omega
  have hD := pair_gam cs χ (lab_ap cs χ irr m 0 l1) (lab_ap cs χ irr m 2 l2) hc
  have c0 := c0
  have s0 := s0
  have f1 := φ_bd.1
  have f2 : 0 ≤ φ - 1 := by linarith
  have f3 : 0 ≤ φ := by linarith
  have h := ineq cs χ irr hω hk hF hD Finset.univ _ _ (by intro i _; fin_cases i <;> first | exact c0 | exact mul_nonneg f3 c0 | exact mul_nonneg s0 f2) (by
    intro i _
    fin_cases i
    · show zpw χ ((bit χ 1 + 6 : ℕ) : ℤ) _ ∈ _
      rw [h1]; exact mem_cD cs χ irr hω hk m 0 l1 (by simp)
    · show zpw χ ((bit χ 1 + 6 : ℕ) : ℤ) _ ∈ _
      rw [h1, ← h2]; exact mem_cD cs χ irr hω hk m 2 l2 (by simp)
    · show zpw χ ((bit χ 1 + 6 + 6 : ℕ) : ℤ) _ ∈ _
      rw [show bit χ 1 + 6 + 6 = bit χ 1 + 12 from rfl, half cs χ hω]
      exact mem_c0 cs χ irr hω hk _ 1) (rel2 cs χ ho (bit χ 1 + 6) _ _ _ _ _ hA hB)
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, F_neg cs χ hF, F_wt cs χ hF, F_wt' cs χ hF] at h
  linarith

include hω hk hF in
/-- the inequality of the third wall -/
theorem wall3 (m : ℕ) (h1 : bit χ 2 + 6 = 2 * m + bit χ 1 + 1) (h3 : 2 * m + bit χ 1 ≤ 11) (g g' : W)
    (hA : ϱ g (ω 2) - ϱ g' (ω 2) = wt cs χ ω 0 2 - (φ - 1) • wt cs χ ω 0 0) (hB : ϱ g (ω 2) + ϱ g' (ω 2) = φ • wt cs χ ω m 1) :
    Real.sin (Real.pi / 12) * F (ω 2, 0) + φ * Real.cos (Real.pi / 12) * F (ω 1, 0) ≤ F (ω 2, 0) + F (ω 2, 0) + Real.sin (Real.pi / 12) * (φ - 1) * F (ω 0, 0) := by
  have ho := order cs χ hω
  have l1 : 2 * m + bit χ 1 ≤ χ.order + 1 := by omega
  have hD : ({lab cs χ m 1} : Finset (Fin 3 →₀ ℝ)) ∈ gammaC χ := mem_gam cs χ (by simpa using lab_ap cs χ irr m 1 l1) (by simp)
  have c0 := c0
  have s0 := s0
  have f1 := φ_bd.1
  have f2 : 0 ≤ φ - 1 := by linarith
  have f3 : 0 ≤ φ := by linarith
  have h := ineq cs χ irr hω hk hF hD Finset.univ _ _ (by intro i _; fin_cases i <;> first | exact s0 | exact mul_nonneg f3 c0) (by
    intro i _
    fin_cases i
    · exact mem_c0 cs χ irr hω hk _ 2
    · show zpw χ ((bit χ 2 + 6 : ℕ) : ℤ) _ ∈ _
      rw [h1]; exact mem_cD cs χ irr hω hk m 1 l1 (by simp)) (rel3 cs χ ho (bit χ 2) _ _ _ _ _ hA hB)
  have h' := hF.sub (zpw χ ((bit χ 2 : ℤ) + 7) (ϱ g' (ω 2), 0)) ((Real.sin (Real.pi / 12) * (φ - 1)) • zpw χ (bit χ 2 : ℕ) (wt cs χ ω 0 0, 0))
  rw [homog cs χ irr hω hk hF (mul_nonneg s0 f2)] at h'
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, F_wt cs χ hF, F_wt' cs χ hF] at h h'
  linarith

theorem e0 : (Pi.single 0 1 : Fin 3 → ℝ) = ![1, 0, 0] := by funext i; fin_cases i <;> simp
theorem e1 : (Pi.single 1 1 : Fin 3 → ℝ) = ![0, 1, 0] := by funext i; fin_cases i <;> simp
theorem e2 : (Pi.single 2 1 : Fin 3 → ℝ) = ![0, 0, 1] := by funext i; fin_cases i <;> simp

/-- a closed identity between vectors in weight coordinates -/
macro "vec" : tactic => `(tactic| (simp only [e0, e1, e2] <;> funext i <;> fin_cases i <;> simp [Tl, Tc] <;> gold2))

theorem v1 : Tc (Pi.single 1 1) = (Pi.single 0 1 : Fin 3 → ℝ) - Tl (Tc (Tl (Tc (Tl (Tc (Tl (Tc (Pi.single 0 1)))))))) := by vec
theorem v1' : (Pi.single 1 1 : Fin 3 → ℝ) = Tc (Tl (Tl (Pi.single 0 1))) - Tc (Tl (Tc (Tl (Tc (Tl (Tc (Tl (Tc (Tl (Tl (Pi.single 0 1))))))))))) := by vec
theorem v2 : Tl (Tc (Tl (Tc (Pi.single 1 1)))) + Tl (Tc (Tl (Tc (Tc (Pi.single 1 1))))) =
    Tl (Tc (Tl (Tc (Pi.single 0 1)))) + φ • Tl (Tc (Tl (Tc (Pi.single 2 1)))) := by vec
theorem v2a : -Tc (Pi.single 1 1) = φ • (Tl (Tc (Tl (Tc (Pi.single 1 1)))) - Tl (Tc (Tl (Tc (Tc (Pi.single 1 1)))))) := by vec
theorem v2' : Tc (Tl (Tc (Tl (Tc (Pi.single 1 1))))) + Tc (Tl (Tc (Tl (Pi.single 1 1)))) =
    Tc (Tl (Tc (Tl (Tc (Tl (Tl (Pi.single 0 1))))))) + φ • Tc (Tl (Tc (Tl (Tc (Tl (Tl (Pi.single 2 1))))))) := by vec
theorem v2a' : -(Pi.single 1 1 : Fin 3 → ℝ) = φ • (Tc (Tl (Tc (Tl (Tc (Pi.single 1 1))))) - Tc (Tl (Tc (Tl (Pi.single 1 1))))) := by vec
theorem v3 : Tl (Tc (Tl (Pi.single 2 1))) - Tl (Tc (Tl (Tc (Tl (Pi.single 2 1))))) = (Pi.single 2 1 : Fin 3 → ℝ) - (φ - 1) • Pi.single 0 1 := by vec
theorem v3a : Tl (Tc (Tl (Pi.single 2 1))) + Tl (Tc (Tl (Tc (Tl (Pi.single 2 1))))) = φ • Tl (Tc (Tl (Tc (Tl (Tc (Tc (Pi.single 1 1))))))) := by vec
theorem v3' : Tc (Tl (Pi.single 2 1)) - Tc (Tl (Tc (Tl (Pi.single 2 1)))) = Tl (Pi.single 2 1) - (φ - 1) • Tl (Pi.single 0 1) := by vec
theorem v3a' : Tc (Tl (Pi.single 2 1)) + Tc (Tl (Tc (Tl (Pi.single 2 1)))) = φ • Tc (Tl (Tc (Tl (Pi.single 1 1)))) := by vec

end TH3

namespace TH3

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem _root_.CoxeterMatrix.H₃ W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : Fin 3 → Fin 3 →₀ ℝ} (hω : IsFundamentalWeights _root_.CoxeterMatrix.H₃ ω)
variable {k : (Fin 3 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {F : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

include hω hk hF in
set_option maxHeartbeats 1600000 in
/-- a symmetric convex function that is linear on the cones is zero at the fundamental weights -/
theorem zero_wt : F (ω 0, 0) = 0 ∧ F (ω 1, 0) = 0 ∧ F (ω 2, 0) = 0 := by
  have ho := order cs χ hω
  have hc := act_c cs χ hω
  have hl := act_l cs χ hω
  have hcol := fun {j : Fin 3} (hj : j ≠ 1) => col cs χ hj
  have hnn := fun z => nonneg cs χ irr hω hk hF z
  have hs := root_cb cs hω
  have hng : ∀ j : Fin 3, -(simpleRoot j : Fin 3 →₀ ℝ) = cb ω (-sr j) := fun j => by rw [hs, cb_neg]
  have ap := fun (m : ℕ) (j : Fin 3) (h : 2 * m + bit χ j ≤ 11) => lab_ap cs χ irr m j (by omega)
  have hsh := fun (m n : ℕ) (i j : Fin 3) (h : 2 * m + bit χ i + 2 ≤ 11) (h' : 2 * n + bit χ j + 2 ≤ 11) => lab_shift cs χ irr m n i j (by omega) (by omega)
  have n1 : (1 : Fin 3) ≠ 0 := by decide
  have n2 : (0 : Fin 3) ≠ 1 := by decide
  have n3 : (2 : Fin 3) ≠ 1 := by decide
  have hne : (-(simpleRoot 2 : Fin 3 →₀ ℝ)) 0 = 0 := by simp [simpleRoot]
  suffices h : 1 / (2 * Real.cos (Real.pi / 12)) * (F (ω 1, 0) + F (ω 0, 0) + F (ω 0, 0)) ≤ F (ω 0, 0) + F (ω 0, 0) ∧
      Real.cos (Real.pi / 12) * F (ω 0, 0) + φ * Real.cos (Real.pi / 12) * F (ω 2, 0) + Real.sin (Real.pi / 12) * (φ - 1) * F (ω 1, 0) ≤ F (ω 1, 0) + F (ω 1, 0) ∧
      Real.sin (Real.pi / 12) * F (ω 2, 0) + φ * Real.cos (Real.pi / 12) * F (ω 1, 0) ≤ F (ω 2, 0) + F (ω 2, 0) + Real.sin (Real.pi / 12) * (φ - 1) * F (ω 0, 0) from
    close (hnn _) (hnn _) (hnn _) h.1 h.2.1 h.2.2
  cases h : χ.colour 1
  · -- the middle node is white
    rw [h] at hc hl
    simp only [Bool.not_false] at hl
    have hj0 : χ.colour 0 = true := by rw [hcol n2, h]; rfl
    have hj2 : χ.colour 2 = true := by rw [hcol n3, h]; rfl
    have b1 : bit χ 1 = 0 := by simp [bit, h]
    have b0 : bit χ 0 = 1 := by simp [bit, hj0]
    have b2 : bit χ 2 = 1 := by simp [bit, hj2]
    have L5 : ∀ j, χ.colour j = true → lab cs χ 5 j = -simpleRoot j := fun j hj => by
      rw [lab_succ, lab_succ, lab_succ, lab_succ, lab_succ, lab_zero, hj, ite_eq_left rfl, hs, cb_neg]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, lc5]
    have L1 : lab cs χ 1 0 = cb ω (Tl (Tc (sr 0))) := by
      rw [lab_succ, lab_zero, hj0, ite_eq_left rfl, hs, F16.Glue.geometricRepresentation_mul_apply, hc, hl]
    have w1 : wt cs χ ω 0 1 = cb ω (Tc (Pi.single 1 1)) := by
      rw [wt_zero, h, ite_eq_right (by decide), cb_single ω 1, hc]
    have w0 : ∀ j, χ.colour j = true → wt cs χ ω 0 j = cb ω (Pi.single j 1) := fun j hj => by rw [wt_zero, hj, ite_eq_left rfl, cb_single ω j]
    refine ⟨wall1 cs χ hω hk hF 0 4 (by omega) (by omega) (by omega) ?_ ?_,
      wall2 cs χ hω hk hF 2 (by omega) (by omega) (by omega) (χ.prod true * χ.prod false * χ.prod true * χ.prod false)
        (χ.prod true * χ.prod false * χ.prod true * χ.prod false * χ.prod false) ?_ ?_ ?_,
      wall3 cs χ hω hk hF 3 (by omega) (by omega) (χ.prod true * χ.prod false * χ.prod true)
        (χ.prod true * χ.prod false * χ.prod true * χ.prod false * χ.prod true) ?_ ?_⟩
    · rw [wt_succ cs χ ω 3, wt_succ cs χ ω 2, wt_succ cs χ ω 1, wt_succ cs χ ω 0, w0 0 hj0, w1]
      simp only [hc, hl, cb_sub]
      exact congrArg _ v1
    · refine (F44.Bridge.compat_symm cs irr χ (ap 4 0 (by omega)) (ap 0 0 (by omega)) ?_).1 ?_
      · intro e
        have e1 := lab_idx cs χ irr 4 0 (by omega)
        rw [e, lab_idx cs χ irr 0 0 (by omega)] at e1; omega
      · rw [← hsh 4 0 0 0 (by omega) (by omega), L5 0 hj0, F72.Rot.compat_neg_simpleRoot cs χ 0 (ap 1 0 (by omega)), L1]
        exact mid cs hω
    · rw [wt_succ cs χ ω 1, wt_succ cs χ ω 0, wt_succ cs χ ω 1, wt_succ cs χ ω 0, w0 0 hj0, w0 2 hj2, cb_single ω 1]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_add, cb_smul]
      exact congrArg _ v2
    · rw [w1, cb_single ω 1]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_sub, cb_smul, cb_neg]
      exact congrArg _ v2a
    · rw [← hsh 2 2 0 2 (by omega) (by omega), ← hsh 3 3 0 2 (by omega) (by omega), ← hsh 4 4 0 2 (by omega) (by omega), L5 0 hj0,
        F72.Rot.compat_neg_simpleRoot cs χ 0 (ap 5 2 (by omega)), L5 2 hj2]
      exact hne
    · rw [w0 0 hj0, w0 2 hj2, cb_single ω 2]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_sub, cb_smul]
      exact congrArg _ v3
    · rw [wt_succ cs χ ω 2, wt_succ cs χ ω 1, wt_succ cs χ ω 0, w1, cb_single ω 2]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_add, cb_smul]
      exact congrArg _ v3a
  · -- the middle node is black
    rw [h] at hc hl
    simp only [Bool.not_true] at hl
    have hj0 : χ.colour 0 = false := by rw [hcol n2, h]; rfl
    have hj2 : χ.colour 2 = false := by rw [hcol n3, h]; rfl
    have b1 : bit χ 1 = 1 := by simp [bit, h]
    have b0 : bit χ 0 = 0 := by simp [bit, hj0]
    have b2 : bit χ 2 = 0 := by simp [bit, hj2]
    have L0 : ∀ j, χ.colour j = false → lab cs χ 0 j = -simpleRoot j := fun j hj => by rw [lab_zero, hj, ite_eq_right (by decide)]
    have L4 : lab cs χ 4 0 = cb ω (Tl (Tc (sr 0))) := by
      rw [lab_succ, lab_succ, lab_succ, lab_succ, L0 0 hj0, hng]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cl4, Tn, Ln, neg_neg]
    have w1 : wt cs χ ω 0 1 = cb ω (Pi.single 1 1) := by rw [wt_zero, h, ite_eq_left rfl, cb_single ω 1]
    have w0 : ∀ j, χ.colour j = false → wt cs χ ω 0 j = cb ω (Tl (Pi.single j 1)) := fun j hj => by
      rw [wt_zero, hj, ite_eq_right (by decide), cb_single ω j, hl]
    refine ⟨wall1 cs χ hω hk hF 1 5 (by omega) (by omega) (by omega) ?_ ?_,
      wall2 cs χ hω hk hF 3 (by omega) (by omega) (by omega) (χ.prod true * χ.prod false * χ.prod true * χ.prod false * χ.prod true)
        (χ.prod true * χ.prod false * χ.prod true * χ.prod false) ?_ ?_ ?_,
      wall3 cs χ hω hk hF 2 (by omega) (by omega) (χ.prod true * χ.prod false)
        (χ.prod true * χ.prod false * χ.prod true * χ.prod false) ?_ ?_⟩
    · rw [wt_succ cs χ ω 4, wt_succ cs χ ω 3, wt_succ cs χ ω 2, wt_succ cs χ ω 1, wt_succ cs χ ω 0, w0 0 hj0, w1]
      simp only [hc, hl, cb_sub]
      exact congrArg _ v1'
    · rw [hsh 0 4 0 0 (by omega) (by omega), L0 0 hj0, F72.Rot.compat_neg_simpleRoot cs χ 0 (ap 4 0 (by omega)), L4]
      exact mid cs hω
    · rw [wt_succ cs χ ω 2, wt_succ cs χ ω 1, wt_succ cs χ ω 0, wt_succ cs χ ω 2, wt_succ cs χ ω 1, wt_succ cs χ ω 0, w0 0 hj0, w0 2 hj2, cb_single ω 1]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_add, cb_smul]
      exact congrArg _ v2'
    · rw [w1, cb_single ω 1]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_sub, cb_smul, cb_neg]
      exact congrArg _ v2a'
    · rw [hsh 2 2 0 2 (by omega) (by omega), hsh 1 1 0 2 (by omega) (by omega), hsh 0 0 0 2 (by omega) (by omega), L0 0 hj0,
        F72.Rot.compat_neg_simpleRoot cs χ 0 (ap 0 2 (by omega)), L0 2 hj2]
      exact hne
    · rw [w0 0 hj0, w0 2 hj2, cb_single ω 2]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_sub, cb_smul]
      exact congrArg _ v3'
    · rw [wt_succ cs χ ω 1, wt_succ cs χ ω 0, w1, cb_single ω 2]
      simp only [F16.Glue.geometricRepresentation_mul_apply, hc, hl, cb_add, cb_smul]
      exact congrArg _ v3a'

end TH3

/-- Bridge to the library: -/
theorem phi_bridge : FANPOLY.TH3.φ = LS44.φ := rfl

theorem nopolyH3 : IsRigid _root_.CoxeterMatrix.H₃ := by
  intro W _ _ cs χ ω hω k hk
  have H : ∀ f, LinearOnCones cs χ ω k f → Subadd f → ∃ L : ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z := fun f hf hs =>
    rigid_of cs χ TH3.irr hω hk (fun F hF => zero_of cs χ TH3.irr hω hk hF (by
      obtain ⟨h0, h1, h2⟩ := TH3.zero_wt cs χ hω hk hF
      intro i; fin_cases i
      exacts [h0, h1, h2])) hf hs
  exact ⟨H, corollaries cs χ TH3.irr hω hk H⟩

theorem unitProof_FANPOLY : UNIT_FANPOLY := ⟨nopolyD4, nopolyH3⟩

end FANPOLY
