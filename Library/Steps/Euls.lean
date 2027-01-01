/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.L80sgn
public import Library.Steps.Ltj
public import Library.Base024.Parity
public import Library.Base008.BR

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EULS

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- `χ̃(K(S, w)) = (-1)^n χ̃(K(SR, w))`, `n` the rank, and equal absolute values. -/
def UNIT_EULS : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G),
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S w) =
        (-1 : ℤ) ^ Fintype.card Q.B * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR w) ∧
      |LCTRE.rchi (Kfw Q.cs Q.chi Refl.S w)| = |LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR w)|

end EULS

namespace EULSAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- A simplicial isomorphism preserves the Euler sum over all faces. -/
private theorem rchi_eq_of_simpIso {V W : Type} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : F16.SimpIso X Y) :
    LCTRE.rchi X = LCTRE.rchi Y := by
  change F11.SimpIso X Y at h
  obtain ⟨e, he⟩ := h
  obtain ⟨hface, honto⟩ := F11.isSimpIsoMap_faces X Y e he
  unfold LCTRE.rchi
  refine Finset.sum_bij (fun A _ => F11.imageFace X Y e A)
    (fun A hA => (hface A hA).1) ?_ ?_ ?_
  · intro A hA B hB hab
    simp only [F11.imageFace, Finset.map_inj] at hab
    simpa only [F11.Iso.map_subtype_of_subset (he.1 A hA),
      F11.Iso.map_subtype_of_subset (he.1 B hB)] using
      congrArg (Finset.map (Function.Embedding.subtype (· ∈ F11.verts X))) hab
  · intro B hB
    obtain ⟨A, hA, hab⟩ := honto B hB
    exact ⟨A, hA, hab⟩
  · intro A hA
    rw [(hface A hA).2]

private theorem rank_middle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Finite ℤ B] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : g.comp f = 0) :
    Module.finrank ℤ (g.ker ⧸ f.range.comap g.ker.subtype) +
        (Module.finrank ℤ f.range + Module.finrank ℤ g.range) = Module.finrank ℤ B := by
  have hle := LinearMap.range_le_ker_iff.mpr h
  have h₁ := (f.range.comap g.ker.subtype).finrank_quotient_add_finrank
  have h₂ := g.ker.finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h₁
  rw [g.quotKerEquivRange.finrank_eq] at h₂
  omega

private theorem alternating_boundary_sum (r : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (r k + r (k + 1))) =
      r 0 - (-1 : ℤ) ^ m * r m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem euler_rank_sum {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) (h r : ℕ → ℤ) (h₀ : r 0 = 0) (h₁ : r (N + 1) = 0)
    (hcard : ∀ k : ℕ, ((faces X ((k : ℤ) - 1)).card : ℤ) = h k + (r k + r (k + 1))) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) := by
  have hm : ∀ s ∈ X, s.card ∈ Finset.range (N + 1) :=
    fun s hs => Finset.mem_range.mpr (by have := hN s hs; omega)
  have hsum : (∑ s ∈ X, (-1 : ℤ) ^ s.card) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * ((faces X ((k : ℤ) - 1)).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hm (fun k => (-1 : ℤ) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hf : X.filter (fun s => s.card = k) = faces X ((k : ℤ) - 1) := by
      unfold faces
      apply Finset.filter_congr
      intro s _
      omega
    rw [hf]
  have hadd :
      (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (h k + (r k + r (k + 1)))) =
        (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * h k) +
          ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (r k + r (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  calc
    LCTRE.rchi X = -(∑ s ∈ X, (-1 : ℤ) ^ s.card) := by
      simp [LCTRE.rchi, Finset.sum_neg_distrib]
    _ = _ := by
      rw [hsum]
      simp_rw [hcard]
      rw [hadd, alternating_boundary_sum, h₀, h₁, mul_zero, sub_zero, add_zero]

private theorem no_faces_above {V : Type} [LinearOrder V] (X : Finset (Finset V)) (N : ℕ)
    (hN : ∀ s ∈ X, s.card ≤ N) : IsEmpty (faces X (N : ℤ)) := by
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  obtain ⟨hX, hc⟩ := (F1.Sphere.mem_faces X (N : ℤ) s).mp hs
  have := hN s hX
  omega

private theorem euler_homology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (N : ℕ) (hN : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℤ (homology X ((k : ℤ) - 1)) : ℤ)) := by
  let r (k : ℕ) : ℤ := Module.finrank ℤ (bd X ((k : ℤ) - 1) ((k : ℤ) - 2)).range
  let : IsEmpty (faces X (-2)) := F1.Sphere.isEmpty_faces_of_lt X (-2) (by norm_num)
  let : IsEmpty (faces X (N : ℤ)) := no_faces_above X N hN
  have h₀ : r 0 = 0 := by
    have hzero : bd X (-1) (-2) = 0 := Subsingleton.elim _ _
    change (Module.finrank ℤ (bd X (-1) (-2)).range : ℤ) = 0
    simp [hzero]
  have h₁ : r (N + 1) = 0 := by
    dsimp only [r]
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
    have hzero : bd X (N : ℤ) (((N + 1 : ℕ) : ℤ) - 2) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  refine euler_rank_sum X N hN _ r h₀ h₁ (fun k => ?_)
  let n : ℤ := (k : ℤ) - 1
  have hzero : (bd X n (n - 1)).comp (bd X (n + 1) n) = 0 :=
    LinearMap.ext fun x => F8.BR.bdBd X hX.2 (n + 1) n (n - 1) x
  have h := rank_middle _ _ hzero
  have hchain : Module.finrank ℤ (Chains X n) = (faces X n).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hchain] at h
  dsimp only [r]
  rw [show (k : ℤ) - 2 = n - 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = n + 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 2 = n by dsimp [n]; omega]
  change ((faces X n).card : ℤ) = (Module.finrank ℤ (homology X n) : ℤ) +
    ((Module.finrank ℤ (bd X n (n - 1)).range : ℤ) +
      (Module.finrank ℤ (bd X (n + 1) n).range : ℤ))
  change Module.finrank ℤ (homology X n) +
    (Module.finrank ℤ (bd X (n + 1) n).range + Module.finrank ℤ (bd X n (n - 1)).range) =
    (faces X n).card at h
  omega

private theorem euler_cohomology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (N : ℕ) (hN : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = -(∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℤ (cohomology X ((k : ℤ) - 1)) : ℤ)) := by
  let r (k : ℕ) : ℤ := Module.finrank ℤ (cobd X ((k : ℤ) - 2) ((k : ℤ) - 1)).range
  let : IsEmpty (faces X (-2)) := F1.Sphere.isEmpty_faces_of_lt X (-2) (by norm_num)
  let : IsEmpty (faces X (N : ℤ)) := no_faces_above X N hN
  have h₀ : r 0 = 0 := by
    have hzero : cobd X (-2) (-1) = 0 := Subsingleton.elim _ _
    change (Module.finrank ℤ (cobd X (-2) (-1)).range : ℤ) = 0
    simp [hzero]
  have h₁ : r (N + 1) = 0 := by
    dsimp only [r]
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
    have hzero : cobd X (((N + 1 : ℕ) : ℤ) - 2) (N : ℤ) = 0 := Subsingleton.elim _ _
    rw [hzero]
    simp
  refine euler_rank_sum X N hN _ r h₀ h₁ (fun k => ?_)
  let n : ℤ := (k : ℤ) - 1
  have hzero : (cobd X n (n + 1)).comp (cobd X (n - 1) n) = 0 := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (bd X n (n - 1) (bd X (n + 1) n x)) = 0
    rw [F8.BR.bdBd X hX.2, map_zero]
  have h := rank_middle _ _ hzero
  have hchain : Module.finrank ℤ (Cochains X n) = (faces X n).card := by
    rw [(LinearEquiv.piRing ℤ ℤ (faces X n) ℤ).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hchain] at h
  dsimp only [r]
  rw [show (k : ℤ) - 2 = n - 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 1 = n + 1 by dsimp [n]; omega,
    show ((k + 1 : ℕ) : ℤ) - 2 = n by dsimp [n]; omega]
  change ((faces X n).card : ℤ) = (Module.finrank ℤ (cohomology X n) : ℤ) +
    ((Module.finrank ℤ (cobd X (n - 1) n).range : ℤ) +
      (Module.finrank ℤ (cobd X n (n + 1)).range : ℤ))
  change Module.finrank ℤ (cohomology X n) +
    (Module.finrank ℤ (cobd X (n - 1) n).range + Module.finrank ℤ (cobd X n (n + 1)).range) =
    (faces X n).card at h
  omega

private theorem euler_duality {V W : Type} [LinearOrder V] [LinearOrder W]
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (hX : IsComplex X) (hY : IsComplex Y)
    (N : ℕ) (hNX : ∀ s ∈ X, s.card ≤ N) (hNY : ∀ s ∈ Y, s.card ≤ N)
    (hdual : ∀ i : ℤ, Nonempty (homology X i ≃ₗ[ℤ] cohomology Y ((N : ℤ) - 2 - i))) :
    LCTRE.rchi X = (-1 : ℤ) ^ N * LCTRE.rchi Y := by
  let H (k : ℕ) : ℤ := Module.finrank ℤ (homology X ((k : ℤ) - 1))
  let C (k : ℕ) : ℤ := Module.finrank ℤ (cohomology Y ((k : ℤ) - 1))
  have hsum : (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * H k) =
      (-1 : ℤ) ^ N * (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * C k) := by
    calc
      _ = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - k) * C (N - k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ N := by have := Finset.mem_range.mp hk; omega
        have hC : H k = C (N - k) := by
          obtain ⟨e⟩ := hdual ((k : ℤ) - 1)
          have hdeg : (N : ℤ) - 2 - ((k : ℤ) - 1) = ((N - k : ℕ) : ℤ) - 1 := by
            rw [Nat.cast_sub hle]
            ring
          rw [hdeg] at e
          exact congrArg (fun n : ℕ => (n : ℤ)) e.finrank_eq
        have hsign : (-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - k) = (-1 : ℤ) ^ k := by
          have hsplit : N = k + (N - k) := by omega
          conv_lhs => lhs; rw [hsplit, pow_add]
          rw [mul_assoc, ← mul_pow]
          norm_num
        rw [hC, ← mul_assoc, hsign]
      _ = _ := by
        rw [Finset.mul_sum]
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k => (-1 : ℤ) ^ N * ((-1 : ℤ) ^ k * C k)) (N + 1))
  rw [euler_homology X hX N hNX, euler_cohomology Y hY N hNY]
  change -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * H k) =
    (-1 : ℤ) ^ N * -(∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * C k)
  rw [hsum, mul_neg]

/-! ### The signed identity -/

/-- A face of a homology `d`-sphere has at most `d + 1` vertices. -/
theorem card_le_of_sphere {V : Type} [LinearOrder V] (X : Finset (Finset V)) (d : ℤ)
    (h : IsHomologySphere X d) : ∀ s ∈ X, (s.card : ℤ) ≤ d + 1 := by
  intro s hs
  by_contra hc
  obtain ⟨e⟩ := (h.2 s hs (d - s.card)).1 rfl
  have : IsEmpty (faces (link X s) (d - (s.card : ℤ))) :=
    F1.Sphere.isEmpty_faces_of_lt (link X s) (d - (s.card : ℤ)) (by omega)
  have hs1 : Subsingleton (homology (link X s) (d - (s.card : ℤ))) := by
    unfold homology
    infer_instance
  have := e.symm.toEquiv.subsingleton
  exact not_subsingleton ℤ this

/-- Euler characteristics of complementary induced subcomplexes of a homology `(N-1)`-sphere. -/
theorem euler_complement {V : Type} [LinearOrder V] [Fintype V] (X : Finset (Finset V)) (N : ℕ)
    (h : IsHomologySphere X ((N : ℤ) - 1)) (A : Finset V) :
    LCTRE.rchi (induced X A) = (-1 : ℤ) ^ N * LCTRE.rchi (induced X Aᶜ) := by
  have hb : ∀ s ∈ X, s.card ≤ N := fun s hs => by
    have := card_le_of_sphere X _ h s hs
    omega
  refine euler_duality _ _ (F1.Sphere.isComplex_induced X A h.1) (F1.Sphere.isComplex_induced X Aᶜ h.1) N
    (fun s hs => hb s (Finset.mem_filter.mp hs).1) (fun s hs => hb s (Finset.mem_filter.mp hs).1) (fun i => ?_)
  have e := F1.alexander_duality X _ h A i
  rwa [show (N : ℤ) - 1 - 1 - i = (N : ℤ) - 2 - i by ring] at e

/-- `n - D(w)` is even, `D(w) = dim Fix(w) + dim Fix(-w)`. -/
theorem even_card_sub_eDim (Q : CoxFactor) (w : Q.G) :
    Even ((Fintype.card Q.B : ℤ) - (F71.eDim Q.cs w : ℤ)) := by
  have h := F24.Parity.even_finrank_sub_ker (F16.CoxeterMatrix.geometricForm Q.M)
    (fun u v => F16.Glue.geometricForm_comm u v) (F16.Glue.geometricForm_pos Q.cs)
    (F16.CoxeterSystem.geometricRepresentation Q.cs w)
    (F16.Glue.geometricForm_geometricRepresentation Q.cs w) ⊤ (fun _ _ => trivial)
  rw [top_inf_eq, top_inf_eq, finrank_top, Module.finrank_finsupp_self] at h
  unfold F71.eDim F71.ePlus F71.eMinus
  push_cast
  rwa [sub_sub] at h

/-- The signed identity from the trace sphere. -/
theorem euler_identity (Q : CoxFactor) (w : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S w) =
      (-1 : ℤ) ^ Fintype.card Q.B * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR w) := by
  obtain ⟨V, lo, ft, X, A, hX, h0, h1⟩ :=
    L80S.sphAt Q.cs Q.irr Q.chi (SIGN1GAL.unitProof_SIGN1GAL.1 _ _ _ Q.cs Q.irr Q.chi) w
  rw [← rchi_eq_of_simpIso _ _ h0, ← rchi_eq_of_simpIso _ _ h1, euler_complement X _ hX A]
  congr 1
  have h := even_card_sub_eDim Q w
  rw [Int.even_sub, Int.even_natCast, Int.even_natCast] at h
  rcases Nat.even_or_odd (F71.eDim Q.cs w) with he | ho
  · rw [he.neg_one_pow, (h.mpr he).neg_one_pow]
  · rw [ho.neg_one_pow, (Nat.not_even_iff_odd.mp fun hn => Nat.not_even_iff_odd.mpr ho (h.mp hn)).neg_one_pow]

end EULSAux

theorem EULS.unitProof_EULS : EULS.UNIT_EULS := by
  intro Q w
  have h := EULSAux.euler_identity Q w
  refine ⟨h, ?_⟩
  rw [h, abs_mul, abs_neg_one_pow, one_mul]
