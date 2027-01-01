/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussjall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace JALL
open PRINTBR Polynomial

section Cyc
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ}

/-- The conjugation by `c` on functions: `(τF)(u) = F(c u c⁻¹)`. -/
def tauF (c : G) (F : G → ℝ) (u : G) : ℝ := F (c * u * c⁻¹)

theorem tau_conv (hc : Cls ℓ) (c : G) (F H : G → ℝ) : conv ℓ (tauF c F) (tauF c H) = tauF c (conv ℓ F H) := by
  funext w
  unfold tauF conv
  refine Fintype.sum_equiv (MulAut.conj c).toEquiv _ _ fun u => ?_
  have e : (c * u * c⁻¹)⁻¹ * (c * w * c⁻¹) = c * (u⁻¹ * w) * c⁻¹ := by group
  show _ = if ℓ (c * u * c⁻¹) + ℓ ((c * u * c⁻¹)⁻¹ * (c * w * c⁻¹)) = ℓ (c * w * c⁻¹) then F (c * u * c⁻¹) * H ((c * u * c⁻¹)⁻¹ * (c * w * c⁻¹)) else 0
  rw [e, hc, hc, hc]

theorem tau_cls (c : G) {F : G → ℝ} (hF : Cls F) : tauF c F = F := funext fun u => hF c u

theorem tau_unit (c : G) : tauF c unitFn = (unitFn : G → ℝ) := tau_cls c unitFn_cls

/-- The trace rule at `c`: `(F * H)(c) = (H * τF)(c)`. -/
theorem trace_rule (hc : Cls ℓ) (c : G) (F H : G → ℝ) : conv ℓ F H c = conv ℓ H (tauF c F) c := by
  unfold conv tauF
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight c)) _ _ fun u => ?_
  have e1 : (u⁻¹ * c)⁻¹ * c = c⁻¹ * u * c⁻¹⁻¹ := by group
  have e2 : c * (c⁻¹ * u * c⁻¹⁻¹) * c⁻¹ = u := by group
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, e1, e2, hc c⁻¹ u]
  rw [add_comm, mul_comm (F u)]

/-- The cyclic product `X · τX · … · τ^(j-1)X`. -/
def cyc (ℓ : G → ℕ) (c : G) (X : G → ℝ) : ℕ → G → ℝ
  | 0 => unitFn
  | j + 1 => conv ℓ X (tauF c (cyc ℓ c X j))

theorem conv_one (hℓ : IsLen ℓ) (F H : G → ℝ) : conv ℓ F H 1 = F 1 * H 1 := by
  unfold conv
  rw [Finset.sum_eq_single 1]
  · simp [hℓ.one]
  · intro b _ hb
    rw [if_neg]
    intro h
    rw [hℓ.one] at h
    exact hb (hℓ.eq_one b (by omega))
  · simp

theorem cyc_one (hℓ : IsLen ℓ) (c : G) {X : G → ℝ} (hX : X 1 = 1) : ∀ j, cyc ℓ c X j 1 = 1
  | 0 => by simp [cyc, unitFn]
  | j + 1 => by
    show conv ℓ X (tauF c (cyc ℓ c X j)) 1 = 1
    rw [conv_one hℓ, hX, one_mul]
    show cyc ℓ c X j (c * 1 * c⁻¹) = 1
    rw [mul_one, mul_inv_cancel, cyc_one hℓ c hX j]

theorem rpow_zero' (hℓ : IsLen ℓ) {F : G → ℝ} (hF : F 1 = 1) : rpow ℓ F 0 = unitFn := by
  have := rpow_natCast hℓ F hF 0
  rw [Nat.cast_zero] at this; exact this

theorem rpow_one' (hℓ : IsLen ℓ) {F : G → ℝ} (hF : F 1 = 1) : rpow ℓ F 1 = F := by
  have := rpow_natCast hℓ F hF 1
  rw [Nat.cast_one] at this
  rw [this]
  show conv ℓ F unitFn = F
  exact conv_unit_right hℓ F

theorem rpow_cls (hc : Cls ℓ) {F : G → ℝ} (hF : Cls F) (x : ℝ) : Cls (rpow ℓ F x) := by
  intro g w
  unfold rpow
  rw [hc g w]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [npow_cls hc (F := fun v => F v - unitFn v) (fun g h => by show F _ - unitFn _ = F h - unitFn h; rw [hF, unitFn_cls g h]) j g w]

theorem rpow_add' (hℓ : IsLen ℓ) {F : G → ℝ} (hF : F 1 = 1) (x y : ℝ) : conv ℓ (rpow ℓ F x) (rpow ℓ F y) = rpow ℓ F (x + y) :=
  funext fun w => (rpow_add hℓ F hF x y w).symm

/-- The cyclic product of `X * Λ^e` for a class function `Λ`. -/
theorem cyc_twist (hℓ : IsLen ℓ) (hc : Cls ℓ) (c : G) (X : G → ℝ) {Λ : G → ℝ} (hΛ : Cls Λ) (h1 : Λ 1 = 1) (e : ℝ) :
    ∀ j : ℕ, cyc ℓ c (conv ℓ X (rpow ℓ Λ e)) j = conv ℓ (cyc ℓ c X j) (rpow ℓ Λ (j * e))
  | 0 => by
    rw [Nat.cast_zero, zero_mul, rpow_zero' hℓ h1]
    show unitFn = conv ℓ unitFn unitFn
    rw [conv_unit_left hℓ]
  | j + 1 => by
    show conv ℓ (conv ℓ X (rpow ℓ Λ e)) (tauF c (cyc ℓ c (conv ℓ X (rpow ℓ Λ e)) j)) = conv ℓ (conv ℓ X (tauF c (cyc ℓ c X j))) _
    rw [cyc_twist hℓ hc c X hΛ h1 e j, ← tau_conv hc, tau_cls c (rpow_cls hc hΛ _), conv_assoc hℓ, ← conv_assoc hℓ (rpow ℓ Λ e),
      ← conv_comm hc (tauF c (cyc ℓ c X j)) _ (rpow_cls hc hΛ e), conv_assoc hℓ, rpow_add' hℓ h1, conv_assoc hℓ]
    congr 3
    push_cast; ring

theorem conv_smul_sum (c : G) (X : G → ℝ) (F : ℕ → G → ℝ) (r : ℝ) (n : ℕ) (w : G) :
    conv ℓ X (tauF c fun u => ∑ j ∈ Finset.range n, r * F j u) w = ∑ j ∈ Finset.range n, r * conv ℓ X (tauF c (F j)) w :=
  conv_sum_right (Finset.range n) X (fun _ => r) (fun j => tauF c (F j)) w

/-- **The cyclic root.** Let `Λ` be a class function with `Λ(1) = 1` and `X(1) = 1`. If the cyclic product `X · τX · … · τ^(h-1)X` is `Λ^b` on the interval
below `c`, then `(Λ^y * X)(c) = Λ^(y + b/h)(c)` for every real `y`. -/
theorem cyclic_root (hℓ : IsLen ℓ) (hc : Cls ℓ) {NC : Set G} (hD : Down ℓ NC) {c : G} (hcN : c ∈ NC) {X Λ : G → ℝ} (hX : X 1 = 1) (hΛ : Cls Λ) (h1 : Λ 1 = 1)
    {h : ℕ} (hh : 0 < h) (b : ℝ) (hcyc : ∀ u ∈ NC, cyc ℓ c X h u = rpow ℓ Λ b u) (y : ℝ) :
    conv ℓ (rpow ℓ Λ y) X c = rpow ℓ Λ (y + b / h) c := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  set M := rpow ℓ Λ (-(b / h)) with hM
  set Y := conv ℓ X M with hY
  have hMc : Cls M := rpow_cls hc hΛ _
  have r1 : ∀ (F : G → ℝ) x, F 1 = 1 → rpow ℓ F x 1 = 1 := by
    intro F x hF
    unfold rpow
    rw [hℓ.one]
    simp [npow, unitFn]
  have hY1 : Y 1 = 1 := by rw [hY, conv_one hℓ, hX, hM, r1 Λ _ h1, one_mul]
  have hYh : ∀ u ∈ NC, cyc ℓ c Y h u = unitFn u := by
    intro u hu
    rw [hY, hM, cyc_twist hℓ hc c X hΛ h1]
    rw [conv_congr (F' := rpow ℓ Λ b) (H' := rpow ℓ Λ (h * -(b / h))) (fun v hv => ⟨hcyc v (hD u hu v hv).1, rfl⟩), rpow_add' hℓ h1]
    rw [show b + h * -(b / h) = 0 by field_simp; ring, rpow_zero' hℓ h1]
  set Q : G → ℝ := fun u => ∑ j ∈ Finset.range h, (1 / (h : ℝ)) * cyc ℓ c Y j u with hQ
  have hQ1 : Q 1 = 1 := by
    simp only [hQ, cyc_one hℓ c hY1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hYQ : ∀ u ∈ NC, conv ℓ Y (tauF c Q) u = Q u := by
    intro u hu
    rw [hQ, conv_smul_sum]
    show ∑ j ∈ Finset.range h, (1 / (h : ℝ)) * cyc ℓ c Y (j + 1) u = ∑ j ∈ Finset.range h, (1 / (h : ℝ)) * cyc ℓ c Y j u
    have a1 := Finset.sum_range_succ (fun j => (1 / (h : ℝ)) * cyc ℓ c Y j u) h
    have a2 := Finset.sum_range_succ' (fun j => (1 / (h : ℝ)) * cyc ℓ c Y j u) h
    rw [hYh u hu] at a1
    have a3 : cyc ℓ c Y 0 u = unitFn u := rfl
    rw [a3] at a2
    linarith
  set P := rpow ℓ Q (-1) with hP
  have hQP : conv ℓ Q P = unitFn := by
    have := rpow_add' hℓ hQ1 1 (-1)
    rwa [rpow_one' hℓ hQ1, add_neg_cancel, rpow_zero' hℓ hQ1] at this
  have hPQ : conv ℓ P Q = unitFn := by
    have := rpow_add' hℓ hQ1 (-1) 1
    rwa [rpow_one' hℓ hQ1, neg_add_cancel, rpow_zero' hℓ hQ1] at this
  set L := rpow ℓ Λ (y + b / h) with hL
  have hLc : Cls L := rpow_cls hc hΛ _
  -- `Λ^y * X = L * Y`
  have s1 : conv ℓ (rpow ℓ Λ y) X = conv ℓ L Y := by
    rw [hY, conv_comm hc X M hMc, ← conv_assoc hℓ, hL, hM, rpow_add' hℓ h1, add_neg_cancel_right]
  have s2 : Y = conv ℓ (conv ℓ Y (tauF c Q)) (tauF c P) := by
    rw [conv_assoc hℓ, tau_conv hc, hQP, tau_unit, conv_unit_right hℓ]
  calc conv ℓ (rpow ℓ Λ y) X c = conv ℓ L (conv ℓ (conv ℓ Y (tauF c Q)) (tauF c P)) c := by rw [s1, ← s2]
    _ = conv ℓ L (conv ℓ Q (tauF c P)) c :=
        conv_congr fun u hu => ⟨rfl, conv_congr fun v hv => ⟨hYQ v (hD _ (hD c hcN u hu).2 v hv).1, rfl⟩⟩
    _ = conv ℓ (conv ℓ L Q) (tauF c P) c := by rw [conv_assoc hℓ]
    _ = conv ℓ P (conv ℓ L Q) c := (trace_rule hc c P (conv ℓ L Q)).symm
    _ = conv ℓ P (conv ℓ Q L) c := by rw [conv_comm hc Q L hLc]
    _ = L c := by rw [← conv_assoc hℓ, hPQ, conv_unit_left hℓ]

end Cyc
/-- The cyclic law of the transfer elements, (13.1) of the source with `Lam` = `lam` on types: `X(1) = 1` and
`X · τX · … · τ^(h-1)X = Lam * Lam` on the interval below `c`, where `(τF)(u) = F(c u c⁻¹)` and `h` is the order of `c`. -/
def IsCyclicRoot {B W : Type} [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (lam : TypeFn) (c : W) (X : W → ℝ) : Prop :=
  X 1 = 1 ∧ ∀ u : W, reflLen cs u + reflLen cs (u⁻¹ * c) = reflLen cs c →
    cyc (reflLen cs) c X (orderOf c) u = conv (reflLen cs) (onW cs lam) (onW cs lam) u

/-- **Section 13 and Corollary 16 of the source, the algebra.** For every multiplicative `lam` there is ONE pair of multiplicative functions `α`, `ω` on
types such that for every irreducible finite Coxeter group, every Coxeter element `c`, `h` its order, every function `X` with the cyclic law and every `m`:
`(lam^m * X)(c) = lam^(m + 2/h)(c) = (α * ω^m)(c)`. -/
theorem count_form (lam : TypeFn) (hlam : IsMult lam) : ∃ α ω : TypeFn, IsMult α ∧ IsMult ω ∧
    ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
      ∀ l : List B, l.Nodup → (∀ i, i ∈ l) → ∀ X : W → ℝ, IsCyclicRoot cs lam (cs.wordProd l) X → ∀ m : ℕ,
        conv (reflLen cs) (npow (reflLen cs) (onW cs lam) m) X (cs.wordProd l) =
            rpow (reflLen cs) (onW cs lam) (m + 2 / (orderOf (cs.wordProd l) : ℝ)) (cs.wordProd l) ∧
        conv (reflLen cs) (npow (reflLen cs) (onW cs lam) m) X (cs.wordProd l) =
            conv (reflLen cs) (onW cs α) (npow (reflLen cs) (onW cs ω) m) (cs.wordProd l) := by
  obtain ⟨α, ω, hα, hω, h⟩ := J_all lam hlam 2
  refine ⟨α, ω, hα, hω, ?_⟩
  intro B W i1 i2 i3 i4 M cs hirr l hn hm X hX m
  set c := cs.wordProd l with hc
  have h1 := onW_one hlam cs
  have hcyc : ∀ u ∈ NCs cs c, cyc (reflLen cs) c X (orderOf c) u = rpow (reflLen cs) (onW cs lam) 2 u := by
    intro u hu
    rw [hX.2 u hu, show (2 : ℝ) = 1 + 1 by norm_num, ← rpow_add' (isLen cs) h1, rpow_one' (isLen cs) h1]
  have key := cyclic_root (isLen cs) (lenCls cs) (down cs c) (one_NC cs c) hX.1 (onW_cls cs hlam) h1 (orderOf_pos c) 2 hcyc (m : ℝ)
  rw [rpow_natCast (isLen cs) _ h1] at key
  refine ⟨key, ?_⟩
  rw [key, h B W M cs hirr l hn hm (m : ℝ), rpow_natCast (isLen cs) _ (onW_one hω cs)]

/-- The hypothesis of `count_form` is not empty: `lam^(2/h)` has the cyclic law. -/
theorem cyclicRoot_exists (lam : TypeFn) (hlam : IsMult lam) {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : W) : IsCyclicRoot cs lam c (rpow (reflLen cs) (onW cs lam) (2 / (orderOf c : ℝ))) := by
  have h1 := onW_one hlam cs
  have hh : ((orderOf c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (orderOf_pos c).ne'
  have e : ∀ j : ℕ, cyc (reflLen cs) c (rpow (reflLen cs) (onW cs lam) (2 / (orderOf c : ℝ))) j = rpow (reflLen cs) (onW cs lam) (j * (2 / (orderOf c : ℝ))) := by
    intro j
    induction j with
    | zero => rw [Nat.cast_zero, zero_mul, rpow_zero' (isLen cs) h1]; rfl
    | succ j ih =>
      show conv _ _ (tauF c (cyc _ c _ j)) = _
      rw [ih, tau_cls c (rpow_cls (lenCls cs) (onW_cls cs hlam) _), rpow_add' (isLen cs) h1]
      congr 1; push_cast; ring
  constructor
  · unfold rpow
    rw [(isLen cs).one]
    simp [npow, unitFn]
  · intro u _
    rw [e, show ((orderOf c : ℕ) : ℝ) * (2 / (orderOf c : ℝ)) = 1 + 1 by field_simp; norm_num, ← rpow_add' (isLen cs) h1, rpow_one' (isLen cs) h1]

end JALL
