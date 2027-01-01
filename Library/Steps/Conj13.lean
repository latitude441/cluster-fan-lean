/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Dc13
public import Library.Steps.Conj86

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RT
open Finset F16 F18 F48 Conj86 P4TR DC13
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable local instance instFQ5 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

/-! ### The multiplicity by cycles -/

theorem cyc_pow {N : ℕ} (σ : Equiv.Perm (Fin N)) {u n : ℕ} (h : (σ ^ u) ^ n = σ) : cycs (σ ^ u) = cycs σ := by
  have key : ∀ (σ : Equiv.Perm (Fin N)) (m : ℕ) (x y : Fin N), (σ ^ m).SameCycle x y → σ.SameCycle x y := by
    rintro σ m x y ⟨i, hi⟩
    exact ⟨m * i, by rw [zpow_mul, zpow_natCast, hi]⟩
  have e : cyO (σ ^ u) = cyO σ := by
    funext x
    ext y
    rw [mem_cyO, mem_cyO]
    exact ⟨key σ u x y, fun h' => key (σ ^ u) n x y (by rw [h]; exact h')⟩
  unfold cycs
  rw [e]

theorem mult_gal (N : ℕ) : GalD (fun (w : Equiv.Perm (Fin N)) μ => mult μ w) := by
  intro w μ u K hμ hw hu
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · rw [h0] at hu; rw [(Nat.coprime_zero_right u).mp hu, pow_one, pow_one]
  obtain ⟨n, hn⟩ := exists_inv_pow hK hu
  have h1 : ∀ m : ℕ, (μ ^ u) ^ m = 1 ↔ μ ^ m = 1 := by
    intro m
    constructor
    · intro h
      have : ((μ ^ u) ^ n) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
      rwa [hn μ hμ] at this
    · intro h; rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  have h2 : μ ^ u = 1 ↔ μ = 1 := by have := h1 1; rwa [pow_one, pow_one] at this
  show mult (μ ^ u) (w ^ u) = mult μ w
  unfold mult
  rw [cyc_pow w (hn w hw)]
  simp only [h1, h2]

def NCsym {n : ℕ} (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))) (χ : Bicolouring cs) : Prop :=
  NC cs χ fun w μ => mult μ w

/-- the Coxeter number of `S_(n+1)` is `n + 1` -/
theorem order_sym {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (χ : Bicolouring cs) : χ.order = n + 1 := DICTA.typeA_order χ hn

/-- **ROT is a theorem relative to (NC)**: Conjecture 8.6 for `S_(n+1)` -/
theorem rot_of_nc {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (hNC : NCsym cs χ) : ROT hn cs χ := by
  intro k w g hg φ hφ
  have h := rot_trace (QA hn cs χ) (fun w μ => mult μ w) (mult_gal (n + 1)) hNC k w g hg φ hφ
  have hc : Fintype.card (QA hn cs χ).B = n := Fintype.card_fin n
  have ho : (QA hn cs χ).chi.order = n + 1 := order_sym hn cs χ
  have e : Complex.exp (2 * Real.pi * Complex.I * k / ((QA hn cs χ).chi.order + 2)) = zN (n + 1) ^ k := by
    rw [ho]; unfold zN; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, e, ho]
  push_cast
  congr 1
  rw [hc]

/-! ### Conjecture 1.3 for all elements of the dihedral group -/

theorem card_split {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ a, q a ↔ ¬ p a) :
    (univ.filter p).card + (univ.filter q).card = Fintype.card α := by
  rw [Finset.filter_congr fun a _ => h a, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not p

/-- the sign `Σ(S R^k)` changes by `(-1)^n` with `k` -/
theorem sg_nJ (Q : CoxFactor) : LTJ.sg (LTJ.nJ' Q Refl.SR) = LTJ.sg (LTJ.nJ' Q Refl.S) * (-1) ^ Fintype.card Q.B := by
  have h1 : LTJ.nJ' Q Refl.S + LTJ.nJ' Q Refl.SR = Fintype.card Q.B := by
    unfold LTJ.nJ'
    exact card_split _ _ fun i => by simp only [LTJ.InJ]; cases Q.chi.colour i <;> simp
  have h2 : ∀ m : ℕ, LTJ.sg (m : ℤ) = (-1) ^ m := by intro m; unfold LTJ.sg; rw [zpow_natCast]; push_cast; rfl
  rw [h2, h2, ← h1, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- the vertex map of the element `S^ε R^k` of the dihedral group, composed with `w` -/
noncomputable def Dih {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (ε : Bool) (k : ℕ) (w : W) (v : CPFVtx B) : CPFVtx B :=
  if ε then Sx χ ((Rx χ)^[k] (act cs w v)) else (Rx χ)^[k] (act cs w v)

theorem dih_aut (Q : CoxFactor) (ε : Bool) (k : ℕ) (w : Q.G) : IsSimpAut (cpf Q.cs Q.chi) (Dih Q.chi ε k w) := by
  have h := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q w)
  cases ε
  · exact h
  · exact F52.Shared.isSimpAut_comp _ (F52.Shared.fx_isSimpAut Q Refl.S) h

/-- `R^i ∘ (S R^(2i+f) w) = (S R^f w) ∘ R^i` -/
theorem dih_conj (Q : CoxFactor) (i f : ℕ) (w : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[i] (Dih Q.chi true (i + (f + i)) w v) = Dih Q.chi true f w ((Rx Q.chi)^[i] v) := by
  have ha := F52.Shared.act_mem_verts Q w hv
  simp only [Dih, if_true]
  rw [Function.iterate_add_apply, F52.Shared.rx_iter_sx_rx_iter Q i (F52.Shared.rx_iter_mem_verts Q _ ha), Function.iterate_add_apply,
    F52.Shared.rx_iter_act Q i w v hv]

/-- the matrix of `S^ε R^k` on the pairs `(X_i, Y_i)` -/
noncomputable def DihM (N : ℕ) (ε : Bool) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := if ε then Sm * Rm N k else Rm N k

/-- the sign `Σ(S^ε R^k)` -/
noncomputable def DihS (Q : CoxFactor) (ε : Bool) (k : ℕ) : ℚ :=
  (if ε then LTJ.sg (LTJ.nJ' Q Refl.S) else 1) * (-1) ^ (k * Fintype.card Q.B)

theorem conj13_whole {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs)
    (h1 : HaimanOne (n + 1)) (h2 : HaimanInv (n + 1)) (hNC : NCsym cs χ) (ε : Bool) (k : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    (∃ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), ∀ v, (g v).1 = Dih χ ε k w v.1) ∧
    ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = Dih χ ε k w v.1) →
      (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧ ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * DihS (QA hn cs χ) ε k : ℚ) : ℂ) = Dl (DihM (n + 1) ε k) w := by
  have haut := dih_aut (QA hn cs χ) ε k w
  refine ⟨perm_of haut, fun g hg => ⟨induced_of haut hg, fun φ hφ => ?_⟩⟩
  have hc : Fintype.card (QA hn cs χ).B = n := Fintype.card_fin n
  cases ε with
  | false =>
    have h := rot_half hn cs χ h2 (rot_of_nc hn cs hcs χ hNC) k w g hg φ hφ
    have e : DihS (QA hn cs χ) false k = (-1) ^ (k * n) := by
      unfold DihS; rw [hc]; simp
    rw [e]; push_cast; exact h
  | true =>
    have key : ∀ (F : Refl) (i f : ℕ), k = i + (f + i) → (∀ v, Tmap χ F w v = Dih χ true f w v) →
        LTJ.sg (LTJ.nJ' (QA hn cs χ) F) = DihS (QA hn cs χ) true k →
        ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * DihS (QA hn cs χ) true k : ℚ) : ℂ) = Dl (DihM (n + 1) true k) w := by
      intro F i f hk hF hs
      obtain ⟨⟨g', hg'⟩, h3⟩ := refl_half hn cs hcs χ h1 F w
      obtain ⟨⟨φ', hφ'⟩, h4⟩ := h3 g' hg'
      obtain ⟨h, hh⟩ := perm_of (F52.Shared.rx_iter_isSimpAut (QA hn cs χ) i)
      have ht := trace_conj haut (F52.Shared.rx_iter_isSimpAut (QA hn cs χ) i) (dih_aut (QA hn cs χ) true f w) hg hh
        (fun v => (hg' v).trans (hF _)) (fun v => Subtype.ext (by
          rw [hh, hg, hg', hh, hk]
          exact (dih_conj (QA hn cs χ) i f w v.2).trans (hF _).symm)) φ φ' hφ hφ'
      have h5 := h4 φ' hφ'
      rw [ht, ← hs, h5]
      have h6 : ∀ a b, Dl (Sm * Rm (n + 1) a) w = Dl (Sm * Rm (n + 1) b) w := fun a b => by rw [Dl_refl_val h1, Dl_refl_val h1]
      cases F with
      | S => exact (congrArg (fun M => Dl M w) (by simp only [Fm, Rm_zero, mul_one])).trans (h6 0 k)
      | SR => exact h6 1 k
    rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
    · refine key Refl.S i 0 (by omega) (fun v => rfl) ?_
      unfold DihS; rw [hi, mul_assoc, pow_mul]; simp
    · refine key Refl.SR i 1 (by omega) (fun v => rfl) ?_
      rw [sg_nJ]; unfold DihS; rw [hi, add_mul, one_mul, pow_add, mul_assoc 2, pow_mul]; simp

end RT

namespace RT
open Finset F16 F18 F48 Conj86 P4TR DC13 TensorProduct
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ### Eigenspaces of a permutation of the coordinates -/

section PermEig
variable {N : ℕ} (w : Equiv.Perm (Fin N))

/-- `(P f)(z) = f(w⁻¹ z)`, that is `e_i ↦ e_(w i)` -/
noncomputable def permL : Module.End ℂ (Fin N → ℂ) := LinearMap.funLeft ℂ ℂ (w⁻¹ : Equiv.Perm (Fin N))

theorem permL_apply (f : Fin N → ℂ) (z : Fin N) : permL w f z = f (w⁻¹ z) := rfl

theorem cyO_card (x : Fin N) : (cyO w x).card = Function.minimalPeriod w x := by
  have hp : 0 < Function.minimalPeriod w x := Function.minimalPeriod_pos_of_mem_periodicPts (w.injective.mem_periodicPts x)
  have e : cyO w x = (range (Function.minimalPeriod w x)).image fun i => (w ^ i) x := by
    ext y
    rw [mem_cyO, mem_image]
    constructor
    · intro h
      obtain ⟨i, hi, hy⟩ := h.exists_pow_eq'
      refine ⟨i % Function.minimalPeriod w x, mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
      rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]; exact hy
    · rintro ⟨i, _, rfl⟩; exact ⟨i, by simp⟩
  rw [e, Finset.card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [Equiv.Perm.coe_pow] at hij
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij

theorem pow_mu {μ : ℂ} {x : Fin N} (hμ : μ ^ (cyO w x).card = 1) {a b : ℕ} (h : (w ^ a) x = (w ^ b) x) : μ ^ a = μ ^ b := by
  rw [cyO_card] at hμ
  have hp : 0 < Function.minimalPeriod w x := Function.minimalPeriod_pos_of_mem_periodicPts (w.injective.mem_periodicPts x)
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, ← Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_mod_minimalPeriod_eq (n := b)] at h
  exact pow_eq_pow_of_modEq (Function.iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h) hμ

theorem eig_iter {μ : ℂ} {f : Fin N → ℂ} (hf : f ∈ Module.End.eigenspace (permL w) μ) (k : ℕ) (z : Fin N) :
    f z = μ ^ k * f ((w ^ k) z) := by
  have h1 : ∀ z, f (w⁻¹ z) = μ * f z := fun z => congrFun (Module.End.mem_eigenspace_iff.mp hf) z
  have h2 : ∀ z, f z = μ * f (w z) := fun z => by rw [← h1]; simp
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [h2 z, ih (w z), pow_succ, pow_succ, Equiv.Perm.mul_apply]; ring

/-- the cycles with `μ ^ |C| = 1` -/
noncomputable def Idx (μ : ℂ) : Finset (Finset (Fin N)) := (cycs w).filter fun C => μ ^ C.card = 1

theorem finrank_permL (μ : ℂ) : Module.finrank ℂ (Module.End.eigenspace (permL w) μ) = (Idx w μ).card := by
  have hrep : ∀ C : {C // C ∈ Idx w μ}, ∃ x, cyO w x = C.1 := fun C => (mem_cycs w).mp (mem_filter.mp C.2).1
  choose rep hrepC using hrep
  have hmem : ∀ C : {C // C ∈ Idx w μ}, μ ^ C.1.card = 1 := fun C => (mem_filter.mp C.2).2
  let R : Module.End.eigenspace (permL w) μ →ₗ[ℂ] ({C // C ∈ Idx w μ} → ℂ) :=
    (LinearMap.funLeft ℂ ℂ rep).comp (Module.End.eigenspace (permL w) μ).subtype
  have hsame : ∀ x y : Fin N, cyO w x = cyO w y → ∃ k : ℕ, (w ^ k) x = y := by
    intro x y h
    have : y ∈ cyO w x := by rw [h]; exact self_cyO w y
    obtain ⟨i, _, hi⟩ := (mem_cyO.mp this).exists_pow_eq'
    exact ⟨i, hi⟩
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h
    apply Subtype.ext
    funext x
    show f x = 0
    by_cases hx : μ ^ (cyO w x).card = 1
    · let C : {C // C ∈ Idx w μ} := ⟨cyO w x, mem_filter.mpr ⟨cyO_mem w x, hx⟩⟩
      obtain ⟨k, hk⟩ := hsame x (rep C) (hrepC C).symm
      rw [eig_iter w hf k x, hk]
      have : f (rep C) = 0 := congrFun h C
      rw [this, mul_zero]
    · have h1 := eig_iter w hf (cyO w x).card x
      have h2 : (w ^ (cyO w x).card) x = x := by rw [cyO_card, Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
      rw [h2] at h1
      have h3 : (1 - μ ^ (cyO w x).card) * f x = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
      exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hx))
  have hsurj : Function.Surjective R := by
    intro g
    have hj : ∀ x, ∃ j : ℕ, ∀ h : cyO w x ∈ Idx w μ, (w ^ j) x = rep ⟨cyO w x, h⟩ := by
      intro x
      by_cases h : cyO w x ∈ Idx w μ
      · obtain ⟨k, hk⟩ := hsame x (rep ⟨_, h⟩) (hrepC ⟨_, h⟩).symm
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose j hj using hj
    let f : Fin N → ℂ := fun x => if h : cyO w x ∈ Idx w μ then μ ^ j x * g ⟨_, h⟩ else 0
    have hf : f ∈ Module.End.eigenspace (permL w) μ := by
      rw [Module.End.mem_eigenspace_iff]
      funext x
      have hc : cyO w (w⁻¹ x) = cyO w x := by
        ext y; rw [mem_cyO, mem_cyO, ← Equiv.Perm.sameCycle_apply_left (x := w⁻¹ x)]; simp
      show f (w⁻¹ x) = μ * f x
      simp only [f]
      by_cases h : cyO w x ∈ Idx w μ
      · have h' : cyO w (w⁻¹ x) ∈ Idx w μ := by rw [hc]; exact h
        rw [dif_pos h, dif_pos h']
        have e1 : (⟨cyO w (w⁻¹ x), h'⟩ : {C // C ∈ Idx w μ}) = ⟨cyO w x, h⟩ := Subtype.ext hc
        have e2 := hj (w⁻¹ x) h'
        rw [e1, ← hj x h] at e2
        have e3 : (w ^ j (w⁻¹ x)) (w⁻¹ x) = (w ^ (j x + 1)) (w⁻¹ x) := by
          rw [e2, pow_succ, Equiv.Perm.mul_apply]; simp
        rw [e1, pow_mu w (mem_filter.mp h').2 e3, pow_succ]; ring
      · rw [dif_neg h, dif_neg (by rw [hc]; exact h), mul_zero]
    refine ⟨⟨f, hf⟩, ?_⟩
    funext C
    show f (rep C) = g C
    have h : cyO w (rep C) ∈ Idx w μ := by rw [hrepC]; exact C.2
    have e1 : (⟨cyO w (rep C), h⟩ : {C // C ∈ Idx w μ}) = C := Subtype.ext (hrepC C)
    simp only [f]
    rw [dif_pos h, e1]
    have e2 := hj (rep C) h
    rw [e1] at e2
    have e3 : (w ^ j (rep C)) (rep C) = (w ^ 0) (rep C) := by rw [e2]; simp
    rw [pow_mu w (mem_filter.mp h).2 e3, pow_zero, one_mul]
  rw [(LinearEquiv.ofBijective R ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end PermEig

/-! ### The geometric representation of the symmetric group -/

variable {n : ℕ}

/-- the coordinate map `α_i ↦ e_i - e_(i+1)` as a linear map -/
noncomputable def EL : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := E
  map_add' a b := by funext z; unfold E; rw [map_add]; rfl
  map_smul' r a := by funext z; unfold E; rw [map_smul]; rfl

/-- the same map over `ℂ` -/
noncomputable def EC : ℂ ⊗[ℝ] (Fin n →₀ ℝ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.liftBaseChange ℂ ((LinearMap.compLeft (Algebra.linearMap ℝ ℂ) (Fin (n + 1))).comp EL)

theorem EC_tmul (c : ℂ) (v : Fin n →₀ ℝ) (z : Fin (n + 1)) : EC (c ⊗ₜ v) z = c * (E v z : ℂ) := by
  unfold EC; rw [LinearMap.liftBaseChange_tmul]; rfl

theorem split_C (x : ℂ ⊗[ℝ] (Fin n →₀ ℝ)) : ∃ a b : Fin n →₀ ℝ, x = 1 ⊗ₜ a + Complex.I ⊗ₜ b := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul c v =>
    refine ⟨c.re • v, c.im • v, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im c).symm
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx; obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩

theorem EC_inj : Function.Injective (EC (n := n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a, b, rfl⟩ := split_C x
  have h : ∀ z, E a z = 0 ∧ E b z = 0 := by
    intro z
    have h1 := congrFun hx z
    rw [map_add, Pi.add_apply, EC_tmul, EC_tmul] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    exact ⟨h2, h3⟩
  have e0 : E (0 : Fin n →₀ ℝ) = 0 := (EL (n := n)).map_zero
  rw [E_inj (show E a = E 0 by rw [e0]; funext z; exact (h z).1), E_inj (show E b = E 0 by rw [e0]; funext z; exact (h z).2)]
  simp

variable (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1)))) (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ)

include hcs in
theorem EC_act (w : Equiv.Perm (Fin (n + 1))) (x : ℂ ⊗[ℝ] (Fin n →₀ ℝ)) :
    EC (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x) = permL w (EC x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    funext z
    rw [LinearMap.baseChange_tmul, EC_tmul, permL_apply, EC_tmul, E_act cs hcs]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

include cs hcs in
theorem E_sum (v : Fin n →₀ ℝ) : ∑ z, E v z = 0 := by
  let s : (Fin n →₀ ℝ) →ₗ[ℝ] ℝ := (∑ z, LinearMap.proj z).comp EL
  have hs : ∀ v, s v = ∑ z, E v z := fun v => by simp [s, EL]
  have hi : ∀ w v, s (F16.CoxeterSystem.geometricRepresentation cs w v) = s v := by
    intro w v
    rw [hs, hs]
    simp only [E_act cs hcs]
    exact Equiv.sum_comp (w⁻¹ : Equiv.Perm (Fin (n + 1))) (E v)
  have h0 : s = 0 := by
    apply Finsupp.lhom_ext
    intro i r
    have h1 := hi (cs.simple i) (Finsupp.single i r)
    have h2 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (Finsupp.single i r) = -Finsupp.single i r := by
      have := F16.Glue.geometricRepresentation_simple_simpleRoot cs i
      have e : (Finsupp.single i r : Fin n →₀ ℝ) = r • Finsupp.single i 1 := by simp
      rw [e, map_smul]
      have h3 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (Finsupp.single i 1) = -Finsupp.single i 1 := this
      rw [h3, smul_neg]
    rw [h2, map_neg] at h1
    simp only [LinearMap.zero_apply]
    linarith
  rw [← hs, h0]; rfl

include hcs in
/-- **the multiplicity by cycles is the dimension of the eigenspace of the geometric representation** -/
theorem mult_eq_eigD (w : Equiv.Perm (Fin (n + 1))) (μ : ℂ) : mult μ w = eigD cs w μ := by
  set T := LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) with hT
  set K := Module.End.eigenspace (permL w) μ with hK
  have hact : ∀ x, EC (T x) = permL w (EC x) := EC_act cs hcs w
  -- the sum functional
  let s : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := ∑ z, LinearMap.proj z
  have hs : ∀ f, s f = ∑ z, f z := fun f => by simp [s]
  have hs0 : ∀ x, s (EC x) = 0 := by
    intro x
    obtain ⟨a, b, rfl⟩ := split_C x
    have h1 : ∀ v, ∑ z, ((E v z : ℝ) : ℂ) = 0 := fun v => by rw [← Complex.ofReal_sum, E_sum cs hcs v, Complex.ofReal_zero]
    rw [hs]
    simp only [map_add, Pi.add_apply, EC_tmul, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_zero, add_zero]
  have hssurj : Function.Surjective s := fun c => ⟨Pi.single 0 c, by rw [hs]; simp⟩
  have hrange : LinearMap.range (EC (n := n)) = LinearMap.ker s := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩; exact hs0 x
    · have h1 := LinearMap.finrank_range_add_finrank_ker s
      rw [LinearMap.range_eq_top.mpr hssurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
      rw [LinearMap.finrank_range_of_inj EC_inj, Module.finrank_baseChange, Module.finrank_finsupp_self, Fintype.card_fin]
      omega
  -- the eigenspace of `T` is the part of `K` with sum zero
  let sK : K →ₗ[ℂ] ℂ := s.comp K.subtype
  have e1 : (Module.End.eigenspace T μ).map EC = (LinearMap.ker sK).map K.subtype := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : T x = μ • x := Module.End.mem_eigenspace_iff.mp hx
      have h1 : EC x ∈ K := by rw [hK, Module.End.mem_eigenspace_iff, ← hact, hx', map_smul]
      exact ⟨⟨EC x, h1⟩, hs0 x, rfl⟩
    · rintro ⟨⟨f, hf⟩, h1, rfl⟩
      have h2 : f ∈ LinearMap.range (EC (n := n)) := by rw [hrange]; exact h1
      obtain ⟨x, rfl⟩ := h2
      refine ⟨x, ?_, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      apply EC_inj
      rw [hact, map_smul]; exact Module.End.mem_eigenspace_iff.mp hf
  have e2 : Module.finrank ℂ (Module.End.eigenspace T μ) = Module.finrank ℂ (LinearMap.ker sK) := by
    rw [(Submodule.equivMapOfInjective EC EC_inj _).finrank_eq, e1, ← (Submodule.equivMapOfInjective K.subtype K.injective_subtype _).finrank_eq]
  have e3 := LinearMap.finrank_range_add_finrank_ker sK
  have e4 : Module.finrank ℂ (LinearMap.range sK) = if μ = 1 then 1 else 0 := by
    split_ifs with h
    · have h1 : (fun _ => 1 : Fin (n + 1) → ℂ) ∈ K := by
        rw [hK, Module.End.mem_eigenspace_iff, h]; funext z; rw [permL_apply]; simp
      have h2 : LinearMap.range sK = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro c
        refine ⟨(c / (n + 1)) • ⟨_, h1⟩, ?_⟩
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [map_smul]
        show (c / (n + 1)) • s (fun _ => 1) = c
        rw [hs]; simp; field_simp
      rw [h2, finrank_top, Module.finrank_self]
    · have h2 : LinearMap.range sK = ⊥ := by
        rw [LinearMap.range_eq_bot]
        apply LinearMap.ext
        rintro ⟨f, hf⟩
        show s f = 0
        have h3 : s (permL w f) = s f := by rw [hs, hs]; exact Equiv.sum_comp (w⁻¹ : Equiv.Perm (Fin (n + 1))) f
        rw [Module.End.mem_eigenspace_iff.mp hf, map_smul, smul_eq_mul] at h3
        have h4 : (μ - 1) * s f = 0 := by rw [sub_mul, one_mul, h3, sub_self]
        exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr h)
      rw [h2, finrank_bot]
  have e5 : Module.finrank ℂ K = (Idx w μ).card := finrank_permL w μ
  have e6 : eigD cs w μ = Module.finrank ℂ (Module.End.eigenspace T μ) := rfl
  have e7 : mult μ w = (Idx w μ).card - (if μ = 1 then 1 else 0) := rfl
  rw [e6, e2, e7]
  omega

/-- the multiplicity depends only on the order of `μ` -/
theorem mult_order {N : ℕ} (w : Equiv.Perm (Fin N)) {μ ν : ℂ} (h : orderOf μ = orderOf ν) : mult μ w = mult ν w := by
  have h1 : ∀ m : ℕ, μ ^ m = 1 ↔ ν ^ m = 1 := fun m => by rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, h]
  have h2 : μ = 1 ↔ ν = 1 := by have := h1 1; rwa [pow_one, pow_one] at this
  unfold mult
  simp only [h1, h2]

theorem zN_order (N : ℕ) : orderOf (zN N) = N + 2 := by
  have := (Complex.isPrimitiveRoot_exp (N + 2) (by omega)).eq_orderOf
  rw [this]; unfold zN; push_cast; rfl

include hcs in
theorem nc_sym {χ : Bicolouring cs} (h : NC cs χ (eigD cs)) : NCsym cs χ := by
  intro m _ v w
  rw [h m v w, ← mult_eq_eigD cs hcs]

/-- `μ` is any root of 1 with the order of the rotation `R^k` in the dihedral group of order
`2(h + 2) = 2(n + 3)`. -/
theorem conj86_sym {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs) (hNC : NC cs χ (eigD cs)) (k : ℕ)
    (w : Equiv.Perm (Fin (n + 1))) (μ : ℂ) (hμ : orderOf μ = (n + 3) / Nat.gcd (n + 3) k) :
    (∃ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), ∀ v, (g v).1 = (Rx χ)^[k] (act cs w v.1)) ∧
    ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = (Rx χ)^[k] (act cs w v.1)) →
      (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧ ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) = (-1 : ℚ) ^ n * (-((n + 1 : ℕ) : ℚ) - 1) ^ eigD cs w μ := by
  have haut := dih_aut (QA hn cs χ) false k w
  refine ⟨perm_of haut, fun g hg => ⟨induced_of haut hg, fun φ hφ => ?_⟩⟩
  have h := rot_of_nc hn cs hcs χ (nc_sym cs hcs hNC) k w g hg φ hφ
  have ho : orderOf (zN (n + 1) ^ k) = orderOf μ := by
    rw [hμ]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp
    · rw [orderOf_pow' _ h0.ne', zN_order]
  rw [mult_order w ho, mult_eq_eigD cs hcs] at h
  have h2 : ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) : ℚ) : ℂ) =
      (((-1 : ℚ) ^ n * (-((n + 1 : ℕ) : ℚ) - 1) ^ eigD cs w μ : ℚ) : ℂ) := by rw [h]; push_cast; ring
  exact_mod_cast h2

/-- `Λ Σ = Δ` at every element `S^ε R^k` of the dihedral group of order `2(n + 3)` and every `w`. -/
theorem conj13_final {n : ℕ} (hn : 0 < n) (cs : CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))))
    (hcs : ∀ i, cs.simple i = Equiv.swap i.castSucc i.succ) (χ : Bicolouring cs)
    (h1 : HaimanOne (n + 1)) (h2 : HaimanInv (n + 1)) (hNC : NC cs χ (eigD cs)) (ε : Bool) (k : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    (∃ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), ∀ v, (g v).1 = Dih χ ε k w v.1) ∧
    ∀ g : Equiv.Perm (LTJ.Vt (QA hn cs χ)), (∀ v, (g v).1 = Dih χ ε k w v.1) →
      (∃ φ, LTJ.Induced (QA hn cs χ) g φ) ∧ ∀ φ, LTJ.Induced (QA hn cs χ) g φ →
        ((LinearMap.trace ℚ _ (φ (Fintype.card (QA hn cs χ).B)) * DihS (QA hn cs χ) ε k : ℚ) : ℂ) = Dl (DihM (n + 1) ε k) w :=
  conj13_whole hn cs hcs χ h1 h2 (nc_sym cs hcs hNC) ε k w

end RT
