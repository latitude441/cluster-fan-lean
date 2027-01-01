/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fusssgn
public import Library.Steps.L73winx
public import Library.Steps.Nfpos
public import Library.Steps.Fusstarget

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace T3ANGLE

open F1 F16 F74
open FANCHAR (Lists IsWindow)
open FUSSB

/--
(1) For every N, every adapted pair `p` of dissections of the (2N+2)-gon into N quadrangles and every real `s` with `0 ≤ s < π/(2N)`: the determinant of
`(G_ef cos(s(E_ef - N - 1)))` and `det G` have a positive product.
(2) If `N ≥ 2`, the determinant is 0 at `s = π/(2N)`.
(3) For every finite irreducible Coxeter system, every colouring, two clusters with window matrix `G` and every real `θ` with `0 ≤ θ < π/h`: the determinant of
`(G_ab sin((E_ab - 1)θ + (π - hθ)/2))` is not 0 and has the sign of `det G`. -/
def UNIT_T3ANGLE : Prop :=
  (∀ (N : ℕ) (p : Pair N) (τ : p.DQ ≃ p.DT),
    (∀ s : ℝ, 0 ≤ s → s < Real.pi / (2 * N) →
      0 < ((wt p.G fun e f => Real.cos (s * (p.E e f - N - 1))).submatrix id τ).det * ((re p.G).submatrix id τ).det) ∧
    (2 ≤ N → ((wt p.G fun e f => Real.cos (Real.pi / (2 * N) * (p.E e f - N - 1))).submatrix id τ).det = 0)) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G → ∀ θ : ℝ, 0 ≤ θ → θ < Real.pi / (χ.order : ℝ) →
      (FUSSSGN.shM χ a a' G θ).det ≠ 0 ∧ SignType.sign (FUSSSGN.shM χ a a' G θ).det = SignType.sign G.det

end T3ANGLE

/-! ### part Low1 -/

/-! The cone argument for the parameter `k < 0`: the resolvents `(1 - κ A)⁻¹`, `(1 - κ B)⁻¹` keep the cone of the admissible roots. -/

namespace T3LOW

open Finset SGAL SGAL.Gal

section Gsum
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- `1 + κ E + ... + κ^n E^n`, by recursion -/
noncomputable def gsum (E : Module.End ℝ X) (κ : ℝ) : ℕ → Module.End ℝ X
  | 0 => 1
  | n + 1 => 1 + κ • (gsum E κ n * E)

theorem gsum_zero (E : Module.End ℝ X) (κ : ℝ) (x : X) : gsum E κ 0 x = x := rfl
theorem gsum_succ (E : Module.End ℝ X) (κ : ℝ) (n : ℕ) (x : X) : gsum E κ (n + 1) x = x + κ • gsum E κ n (E x) := rfl

theorem gsum_tele (E : Module.End ℝ X) (κ : ℝ) (n : ℕ) : ∀ x : X, gsum E κ n (x - κ • E x) = x - κ ^ (n + 1) • (E ^ (n + 1)) x := by
  induction n with
  | zero => intro x; rw [gsum_zero, zero_add, pow_one, pow_one]
  | succ n ih =>
    intro x
    have e : E (x - κ • E x) = E x - κ • E (E x) := by rw [map_sub, map_smul]
    rw [gsum_succ, e, ih (E x), ← Module.End.mul_apply, ← pow_succ, smul_sub, smul_smul, ← pow_succ']
    abel

theorem gsum_inv {E : Module.End ℝ X} {κ : ℝ} {n : ℕ} (h : E ^ (n + 1) = 0) (x : X) : gsum E κ n (x - κ • E x) = x := by
  rw [gsum_tele, h, LinearMap.zero_apply, smul_zero, sub_zero]

end Gsum

section Cone
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {G : Gal V}
variable {C D : ℤ → Finset V} {f g f1 f2 : ℤ → ℤ → V → ℝ} {m0 δ Δ κ m K : ℝ}

/-- the resolvent of `A` moves the cone with the cost `f` to the cone with the cost `g` -/
theorem resA (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hκ : 0 ≤ κ) (sl : ∀ t, G.Slack t (f t))
    (hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f t (t + G.h) a = 0)
    (le : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → g t s a ≤ f t s a)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → g t s a + κ * f (t - 1) s a ≤ f t s a) (n : ℕ) :
    ∀ {x : ℤ → V} {w : ℝ}, G.TG C D f x w → G.TG C D g (gsum (G.opA C) κ n x) w := by
  induction n with
  | zero =>
    intro x w hx
    rw [gsum_zero, ← one_mul w]
    exact FUSSK.conv zero_le_one (fun t s a h1 h2 h3 => by rw [one_mul]; exact le t s a h1 h2 h3) hx
  | succ n ih =>
    intro x w hx
    induction hx with
    | zero => rw [map_zero]; exact TG.zero
    | add x y w w' _ _ h1 h2 => rw [map_add]; exact TG.add _ _ _ _ h1 h2
    | mono x w w' _ h ih' => exact TG.mono _ _ _ ih' h
    | sgl t s r l hl h1 h2 hr ha =>
      have hA : G.TG C D f (G.opA C (Pi.single t (l • r))) (l * f (t - 1) s r) := by
        rw [opA_single, map_smul]
        rcases step_back hcov hC hD (sl (t - 1)) (hi0 (t - 1)) (s := s) (r := r) (by omega) (by omega) hr
          (by rwa [sub_add_cancel]) with ⟨rfl, h0⟩ | ⟨h3, hp⟩
        · rw [h0, smul_zero, Pi.single_zero, hi0 _ _ hr, mul_zero]; exact TG.zero
        · exact hp.toTG hl
      rw [gsum_succ]
      refine TG.mono _ _ _ (TG.add _ _ _ _ (TG.sgl t s r l hl h1 h2 hr ha) ((ih hA).smul hκ)) ?_
      have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
      linarith

/-- the resolvent of `B` moves the cone with the cost `f` to the cone with the cost `g` -/
theorem resB (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (hκ : 0 ≤ κ) (sl : ∀ t, G.Slack t (f t))
    (lo0 : ∀ t a, a ∈ G.Fr t → f (t + 1) t a = 0)
    (le : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → g t s a ≤ f t s a)
    (e : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → g t s a + κ * f (t + 1) s a ≤ f t s a) (n : ℕ) :
    ∀ {x : ℤ → V} {w : ℝ}, G.TG C D f x w → G.TG C D g (gsum (G.opB D) κ n x) w := by
  induction n with
  | zero =>
    intro x w hx
    rw [gsum_zero, ← one_mul w]
    exact FUSSK.conv zero_le_one (fun t s a h1 h2 h3 => by rw [one_mul]; exact le t s a h1 h2 h3) hx
  | succ n ih =>
    intro x w hx
    induction hx with
    | zero => rw [map_zero]; exact TG.zero
    | add x y w w' _ _ h1 h2 => rw [map_add]; exact TG.add _ _ _ _ h1 h2
    | mono x w w' _ h ih' => exact TG.mono _ _ _ ih' h
    | sgl t s r l hl h1 h2 hr ha =>
      have hB : G.TG C D f (G.opB D (Pi.single t (l • r))) (l * f (t + 1) s r) := by
        rw [opB_single, map_smul]
        rcases step_forw hcov hC hD (sl (t + 1)) (lo0 t) h1 h2 hr ha with ⟨rfl, h0⟩ | ⟨h3, hp⟩
        · rw [h0, smul_zero, Pi.single_zero, lo0 _ _ hr, mul_zero]; exact TG.zero
        · exact hp.toTG hl
      rw [gsum_succ]
      refine TG.mono _ _ _ (TG.add _ _ _ _ (TG.sgl t s r l hl h1 h2 hr ha) ((ih hB).smul hκ)) ?_
      have := mul_le_mul_of_nonneg_left (e t s r hr h1 h2) hl
      linarith

/-- the operator `(1 - κ A)⁻¹ (1 - κ B)⁻¹` (truncated) -/
noncomputable def opR (G : Gal V) (C D : ℤ → Finset V) (κ : ℝ) (N : ℕ) : Module.End ℝ (ℤ → V) := gsum (G.opA C) κ N * gsum (G.opB D) κ N

/-- the data of the two costs for the parameter `k = -κ` -/
structure Low (G : Gal V) (f0 f1 f2 : ℤ → ℤ → V → ℝ) (κ m δ K0 : ℝ) : Prop where
  hκ : 0 ≤ κ
  hm : 0 < m
  hδ : 0 < δ
  hK : 0 ≤ K0
  sl1 : ∀ t, G.Slack t (f1 t)
  sl2 : ∀ t, G.Slack t (f2 t)
  hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0
  lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0
  leB : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a ≤ f1 t s a
  eB : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a + κ * f1 (t + 1) s a ≤ f1 t s a
  leA : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → m * f1 t s a ≤ f2 t s a
  eA : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → m * f1 t s a + κ * f2 (t - 1) s a ≤ f2 t s a
  lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f1 t s a
  cmp : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K0 * f0 t s a

variable {f0 : ℤ → ℤ → V → ℝ} {K0 : ℝ}

theorem opR_step (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (h2 : Low G f0 f1 f2 κ m δ K0) (N : ℕ) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f1 x w) : G.TG C D f1 (opR G C D κ N x) (m⁻¹ * w) := by
  have h3 := resB hcov hC hD h2.hκ h2.sl1 h2.lo0 h2.leB h2.eB N hx
  have h4 := resA (g := fun t s a => m * f1 t s a) hcov hC hD h2.hκ h2.sl2 h2.hi0 h2.leA h2.eA N h3
  refine FUSSK.conv (inv_nonneg.2 h2.hm.le) (fun t s a _ _ _ => ?_) h4
  rw [← mul_assoc, inv_mul_cancel₀ h2.hm.ne', one_mul]

theorem opR_pow (hcov : Cov G) (hC : Clu G C) (hD : Clu G D) (h2 : Low G f0 f1 f2 κ m δ K0) (N : ℕ) {x : ℤ → V} {w : ℝ}
    (hx : G.TG C D f1 x w) (r : ℕ) : G.TG C D f1 ((opR G C D κ N ^ r) x) (m⁻¹ ^ r * w) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    exact opR_step hcov hC hD h2 N ih

theorem gA_local : ∀ (n : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t ≤ u → u ≤ t + n → x u = y u) →
    gsum (G.opA C) κ n x t = gsum (G.opA C) κ n y t := by
  intro n
  induction n with
  | zero => intro t x y h; simpa [gsum_zero] using h t le_rfl (by simp)
  | succ n ih =>
    intro t x y h
    push_cast at h
    rw [gsum_succ, gsum_succ, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h t le_rfl (by omega),
      ih t (G.opA C x) (G.opA C y) fun u h1 h2 => by rw [opA_apply, opA_apply, h (u + 1) (by omega) (by omega)]]

theorem gB_local : ∀ (n : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - n ≤ u → u ≤ t → x u = y u) →
    gsum (G.opB D) κ n x t = gsum (G.opB D) κ n y t := by
  intro n
  induction n with
  | zero => intro t x y h; simpa [gsum_zero] using h t (by simp) le_rfl
  | succ n ih =>
    intro t x y h
    push_cast at h
    rw [gsum_succ, gsum_succ, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h t (by omega) le_rfl,
      ih t (G.opB D x) (G.opB D y) fun u h1 h2 => by rw [opB_apply, opB_apply, h (u - 1) (by omega) (by omega)]]

theorem opR_local (N : ℕ) : ∀ (r : ℕ) (t : ℤ) (x y : ℤ → V), (∀ u, t - r * N ≤ u → u ≤ t + r * N → x u = y u) →
    (opR G C D κ N ^ r) x t = (opR G C D κ N ^ r) y t := by
  intro r
  induction r with
  | zero => intro t x y h; simpa using h t (by simp) (by simp)
  | succ r ih =>
    intro t x y h
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    unfold opR
    rw [Module.End.mul_apply, Module.End.mul_apply]
    refine gA_local N t _ _ fun u h1 h2 => gB_local N u _ _ fun v h3 h4 => ih v x y fun z h5 h6 => h z ?_ ?_
    · push_cast; nlinarith
    · push_cast; nlinarith

end Cone

/-! growth on the cut spaces -/

open Module SGAL FANCHAR

section Grow
variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V} [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {T : Deck G} {lev : V → ℤ} {a b : ι → V} {Gm : Matrix ι ι ℝ} (hP : Gal.Pair T lev a b Gm)
variable {H : Type} [AddCommGroup H] [Module ℝ H] {bA bB : Basis (ι × ℤ) ℝ H} {sh : H →ₗ[ℝ] H}
variable (hd : Dat bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh)
variable (ρ : H →ₗ[ℝ] V) (hρA : ∀ i m, ρ (bA (i, m)) = T.f m (a i)) (hρB : ∀ j m, ρ (bB (j, m)) = T.f m (b j))

local notation "CC" => CL T (Finset.univ.image a) lev
local notation "DD" => CL T (Finset.univ.image b) lev
local notation "τA" => tm (fun i => lev (a i)) ((G.h : ℤ) + 2)
local notation "τB" => tm (fun j => lev (b j)) ((G.h : ℤ) + 2)
local notation "VVV" => VV bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh

/-- the operator `(1 - κ Dn)⁻¹ (1 - κ Up)⁻¹` (truncated) -/
noncomputable def RR (κ : ℝ) (N : ℕ) : Module.End ℝ VVV := gsum (Dn hd : Module.End ℝ VVV) κ N * gsum (Up hd : Module.End ℝ VVV) κ N

theorem rs_lin (u v : VVV) (l : ℝ) : rs ρ (u + l • v) = rs ρ u + l • rs ρ v := by funext s; simp [rs]

include hP hρA in
theorem rs_gD (κ : ℝ) (n : ℕ) : ∀ w : VVV, rs ρ (gsum (Dn hd : Module.End ℝ VVV) κ n w) = gsum (G.opA CC) κ n (rs ρ w) := by
  induction n with
  | zero => intro w; rfl
  | succ n ih => intro w; rw [gsum_succ, gsum_succ, rs_lin, ih, rs_dn hP hd ρ hρA]

include hP hρB in
theorem rs_gU (κ : ℝ) (n : ℕ) : ∀ w : VVV, rs ρ (gsum (Up hd : Module.End ℝ VVV) κ n w) = gsum (G.opB DD) κ n (rs ρ w) := by
  induction n with
  | zero => intro w; rfl
  | succ n ih => intro w; rw [gsum_succ, gsum_succ, rs_lin, ih, rs_up hP hd ρ hρB]

include hP hρA hρB in
theorem rs_RR (κ : ℝ) (N r : ℕ) (w : VVV) : rs ρ ((RR hd κ N ^ r) w) = (opR G CC DD κ N ^ r) (rs ρ w) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    unfold RR opR
    rw [Module.End.mul_apply, Module.End.mul_apply, rs_gD hP hd ρ hρA, rs_gU hP hd ρ hρB]

variable {f0 f1 f2 : ℤ → ℤ → V → ℝ} {m0 δ0 Δ0 δ m κ K0 : ℝ}

include hP in
/-- a sequence of seeds grows at most like `r m^(-r)` -/
theorem seed_bound3 (N : ℕ) (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (h2 : Low G f0 f1 f2 κ m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (x : ℤ → V)
    (hx : ∀ s, x s = 0 ∨ x s ∈ Gal.Ed CC DD s) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℕ) (t : ℤ), |ψ ((opR G CC DD κ N ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) x) t)| ≤ K * (2 * r + (2 * n + 1 : ℕ)) * m⁻¹ ^ r := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hm0 := hc.m0_nonneg
  have hδ := h2.hδ
  have hK0 := h2.hK
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.2 h2.hm.le
  set Kψ : ℝ := ∑ a ∈ Φ, |ψ a| with hKψ
  have hKψ0 : 0 ≤ Kψ := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hKb : ∀ s, ∀ a ∈ G.Fr s, |ψ a| ≤ Kψ := fun s a ha => Finset.single_le_sum (f := fun a => |ψ a|) (fun a _ => abs_nonneg _) (hΦ s ha)
  refine ⟨Kψ / δ * (K0 * (m0 ^ n * |Δ0|)) * (N + 1), by positivity, fun r t => ?_⟩
  let I : Finset ℤ := Finset.Ico (t - r * N - n) (t + r * N + n + 1)
  let y : ℤ → V := ∑ τ ∈ I, Pi.single τ (x τ)
  have hy : ∀ u, t - r * N - n ≤ u → u ≤ t + r * N + n → y u = x u := by
    intro u h1 h2
    simp only [y, Finset.sum_apply]
    rw [Finset.sum_eq_single u]
    · rw [Pi.single_eq_same]
    · intro v _ hv; rw [Pi.single_eq_of_ne hv.symm]
    · intro h; exact absurd (Finset.mem_Ico.2 ⟨h1, by linarith⟩) h
  have hyT : G.TG CC DD f0 y (∑ τ ∈ I, |Δ0|) := by
    refine Gal.TG.sum _ _ _ fun τ _ => ?_
    rcases hx τ with h | h
    · rw [h, Pi.single_zero]; exact Gal.TG.mono _ _ _ Gal.TG.zero (abs_nonneg _)
    · exact Gal.TG.mono _ _ _ (Gal.tg_seed (f := f0) hC hD h) ((hc.hi τ τ _ (hD.sub _ (Gal.mem_Ed.mp h).1) le_rfl (by have := G.two_le; omega)).trans (le_abs_self _))
  have hloc : (opR G CC DD κ N ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) x) t = (opR G CC DD κ N ^ r) (((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) y) t :=
    opR_local N r t _ _ fun u h1 h2 => opA_local _ n u x y (hy _ (by linarith) (by linarith)).symm
  rw [hloc]
  have hb := FUSSK.bnd hδ h2.lo hKb hKψ0 (opR_pow hcov hC hD h2 N (FUSSK.conv hK0 h2.cmp (hyT.opA_pow hcov hC hD hc n)) r) t
  refine hb.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico, show t + r * N + n + 1 - (t - r * N - n) = ((2 * (r * N) + (2 * n + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have h7 : (((2 * (r * N) + (2 * n + 1) : ℕ)) : ℝ) ≤ (N + 1) * (2 * r + ((2 * n + 1 : ℕ) : ℝ)) := by
    push_cast
    have a1 : (0 : ℝ) ≤ r := by positivity
    have a2 : (0 : ℝ) ≤ N := by positivity
    have a3 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg a2 a3]
  have h8 : 0 ≤ Kψ / δ * (K0 * (m0 ^ n * |Δ0|)) * m⁻¹ ^ r := by positivity
  calc _ = (Kψ / δ * (K0 * (m0 ^ n * |Δ0|)) * m⁻¹ ^ r) * (((2 * (r * N) + (2 * n + 1) : ℕ)) : ℝ) := by ring
    _ ≤ (Kψ / δ * (K0 * (m0 ^ n * |Δ0|)) * m⁻¹ ^ r) * ((N + 1) * (2 * r + ((2 * n + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h7 h8
    _ = _ := by ring

/-- the space of the slowly growing elements -/
def Slow3 (κ m : ℝ) (N : ℕ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) : Submodule ℝ VVV where
  carrier := {w | ∃ (K : ℝ) (L : ℕ), 0 ≤ K ∧ ∀ r : ℕ, |ψ (rs ρ ((RR hd κ N ^ r) w) t)| ≤ K * (2 * r + L) * |m| ^ r}
  zero_mem' := ⟨0, 0, le_rfl, fun r => by simp [rs]⟩
  add_mem' := by
    rintro v w ⟨K, L, hK, h⟩ ⟨K', L', hK', h'⟩
    refine ⟨K + K', L + L', add_nonneg hK hK', fun r => ?_⟩
    have e : ψ (rs ρ ((RR hd κ N ^ r) (v + w)) t) = ψ (rs ρ ((RR hd κ N ^ r) v) t) + ψ (rs ρ ((RR hd κ N ^ r) w) t) := by simp [rs]
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (h r) (h' r)).trans ?_)
    have p := pow_nonneg (abs_nonneg m) r
    have q1 : 0 ≤ K * L' * |m| ^ r := by positivity
    have q2 : 0 ≤ K' * L * |m| ^ r := by positivity
    push_cast; nlinarith
  smul_mem' := by
    rintro c w ⟨K, L, hK, h⟩
    refine ⟨|c| * K, L, by positivity, fun r => ?_⟩
    have e : ψ (rs ρ ((RR hd κ N ^ r) (c • w)) t) = c * ψ (rs ρ ((RR hd κ N ^ r) w) t) := by simp [rs]
    rw [e, abs_mul]
    calc _ ≤ |c| * (K * (2 * r + L) * |m| ^ r) := mul_le_mul_of_nonneg_left (h r) (abs_nonneg c)
      _ = _ := by ring

include hP hρA hρB in
theorem slow_seed3 (N : ℕ) (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (h2 : Low G f0 f1 f2 κ m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) (n : ℕ) (j : ι) :
    (Dn hd ^ n) (aL hd (Pi.single j 1)) ∈ Slow3 hd ρ κ m⁻¹ N ψ t := by
  have hC := Gal.clu_CL T hP.hA
  have hD := Gal.clu_CL T hP.hB
  have hs : ∀ s, rs ρ (aL hd (Pi.single j 1)) s = 0 ∨ rs ρ (aL hd (Pi.single j 1)) s ∈ Gal.Ed CC DD s := by
    intro s
    change ρ (tr bA τA (fun t => t < s) (ins bB (fun j => lev (b j)) (G.h + 2) s (Pi.single j 1))) = 0 ∨ ρ (tr bA τA (fun t => t < s) (ins bB (fun j => lev (b j)) (G.h + 2) s (Pi.single j 1))) ∈ _
    rw [ins_single]
    split_ifs with hdv
    · obtain ⟨m, hm⟩ := hdv
      have e : (s - lev (b j)) / ((G.h : ℤ) + 2) = m := by rw [hm, Int.mul_ediv_cancel_left _ (Lp G.h).ne']
      have hts : s = lev (b j) + m * (G.h + 2) := by linarith [mul_comm ((G.h : ℤ) + 2) m]
      rw [e]
      have hmem : T.f m (b j) ∈ DD s := hP.memB.mpr ⟨j, m, hts, rfl⟩
      rw [rho_dn hP ρ hρA s fun p hp => ?_, hρB]
      · by_cases hin : T.f m (b j) ∈ CC s
        · left
          rw [Gal.pc_apply, Finset.sum_eq_single _ (fun v hv hne => by rw [G.wt_orth (hC.sub _ hv) (hD.sub _ hmem) hne, zero_smul]) (fun h => absurd hin h),
            G.wt_self (hD.sub _ hmem), one_smul, sub_self]
        · right
          rw [Gal.pc_apply, Finset.sum_eq_zero, sub_zero]
          · exact Gal.mem_Ed.mpr ⟨hmem, hin⟩
          · intro v hv
            rw [G.wt_orth (hC.sub _ hv) (hD.sub _ hmem) (fun h => hin (h ▸ hv)), zero_smul]
      · have := hd.BA (j, m) p hp
        simp only [tm] at this ⊢
        constructor <;> linarith [this.1, this.2]
    · left; rw [map_zero, map_zero]
  obtain ⟨K, hK, h⟩ := seed_bound3 hP N hcov hc h2 Φ hΦ ψ _ hs n
  refine ⟨K, 2 * n + 1, hK, fun r => ?_⟩
  have e : rs ρ ((Dn hd ^ n) (aL hd (Pi.single j 1))) = ((G.opA CC : Module.End ℝ (ℤ → V)) ^ n) (rs ρ (aL hd (Pi.single j 1))) := by
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, rs_dn hP hd ρ hρA, ih]
  rw [rs_RR hP hd ρ hρA hρB, e, abs_of_nonneg (inv_nonneg.2 h2.hm.le)]
  exact h r t

include hP hρA hρB in
/-- every element grows slowly -/
theorem slow_all3 (N : ℕ) (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) (h2 : Low G f0 f1 f2 κ m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) (ψ : V →ₗ[ℝ] ℝ) (t : ℤ) (w : VVV) :
    w ∈ Slow3 hd ρ κ m⁻¹ N ψ t := by
  have h1 : ∀ (n : ℕ) (y : ι → ℝ), (Dn hd ^ n) (aL hd y) ∈ Slow3 hd ρ κ m⁻¹ N ψ t := by
    intro n y
    rw [show y = ∑ j, y j • (Pi.single j 1 : ι → ℝ) by
      funext i; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ (slow_seed3 hP hd ρ hρA hρB N hcov hc h2 Φ hΦ ψ t n j)
  have h2 : ∀ n : ℕ, ∀ w : VVV, w - (Dn hd ^ n) ((Up hd ^ n) w) ∈ Slow3 hd ρ κ m⁻¹ N ψ t := by
    intro n w
    induction n with
    | zero => simp
    | succ n ih =>
      have e := R1 hd ((Up hd ^ n) w)
      have : w - (Dn hd ^ (n + 1)) ((Up hd ^ (n + 1)) w) = (w - (Dn hd ^ n) ((Up hd ^ n) w)) + (Dn hd ^ n) (aL hd (dL ((Up hd ^ n) w))) := by
        rw [pow_succ, pow_succ' (Up hd), Module.End.mul_apply, Module.End.mul_apply]
        conv_rhs => rw [show aL hd (dL ((Up hd ^ n) w)) = (Up hd ^ n) w - Dn hd (Up hd ((Up hd ^ n) w)) from eq_sub_of_add_eq' e]
        rw [map_sub]; abel
      rw [this]; exact Submodule.add_mem _ ih (h1 n _)
  obtain ⟨n, hn⟩ := Up_nil hd
  have := h2 n w
  rwa [hn, LinearMap.zero_apply, map_zero, sub_zero] at this

include hP hρA hρB in
/-- the operator `y - (Dn + Up) - k Up Dn` is injective when `0 < 1 + k y < m` -/
theorem inj3 (hcov : Cov G) (hc : Cost G f0 m0 δ0 Δ0) {k : ℝ} (h2 : Low G f0 f1 f2 (-k) m δ K0) (Φ : Finset V) (hΦ : ∀ t, G.Fr t ⊆ Φ) {y : ℝ}
    (hy0 : 0 < 1 + k * y) (hy : 1 + k * y < m) (w : VVV) (hw : y • w = Dn hd w + Up hd w + k • Up hd (Dn hd w)) : w = 0 := by
  obtain ⟨n1, hn1⟩ := Up_nil hd
  obtain ⟨n2, hn2⟩ := Dn_nil hd
  let N := n1 + n2
  have e1 : (Up hd : Module.End ℝ VVV) ^ (N + 1) = 0 := by rw [show N + 1 = n1 + (n2 + 1) by simp only [N]; ring, pow_add, hn1, zero_mul]
  have e2 : (Dn hd : Module.End ℝ VVV) ^ (N + 1) = 0 := by rw [show N + 1 = n2 + (n1 + 1) by simp only [N]; ring, pow_add, hn2, zero_mul]
  set l := 1 + k * y with hl
  have hE : (w - (-k) • Dn hd w) - (-k) • Up hd (w - (-k) • Dn hd w) = l • w := by
    rw [hl, add_smul, mul_smul, hw, map_sub, map_smul]; module
  have hR : RR hd (-k) N w = l⁻¹ • w := by
    have h3 : RR hd (-k) N (l • w) = w := by
      rw [← hE]
      unfold RR
      rw [Module.End.mul_apply, gsum_inv e1, gsum_inv e2]
    rw [map_smul] at h3
    calc RR hd (-k) N w = l⁻¹ • (l • RR hd (-k) N w) := by rw [smul_smul, inv_mul_cancel₀ hy0.ne', one_smul]
      _ = l⁻¹ • w := by rw [h3]
  have hpow : ∀ r : ℕ, (RR hd (-k) N ^ r) w = l⁻¹ ^ r • w := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hR, smul_smul, pow_succ]
  have hC := Gal.clu_CL T hP.hA
  have hpos : 0 < l⁻¹ := inv_pos.2 hy0
  have hlt : m⁻¹ < l⁻¹ := (inv_lt_inv₀ h2.hm hy0).2 hy
  have key : ∀ (ψ : V →ₗ[ℝ] ℝ) (t : ℤ), ψ (rs ρ w t) = 0 := by
    intro ψ t
    obtain ⟨K, L, hK, h⟩ := slow_all3 hP hd ρ hρA hρB N hcov hc h2 Φ hΦ ψ t w
    have := Gal.growth_zero (a := |ψ (rs ρ w t)|) (K := K) L (inv_nonneg.2 h2.hm.le) hlt (abs_nonneg _) fun r => ?_
    · exact abs_eq_zero.1 this
    · have h3 := h r
      rw [hpow r, abs_of_nonneg (inv_nonneg.2 h2.hm.le)] at h3
      have e : ψ (rs ρ (l⁻¹ ^ r • w) t) = l⁻¹ ^ r * ψ (rs ρ w t) := by simp [rs]
      rw [e, abs_mul, abs_of_nonneg (pow_nonneg hpos.le r)] at h3
      linarith
  exact rs_inj hP hd ρ hρA w (funext fun t => hC.span 0 _ fun s _ _ a _ => key (G.B (G.X a)) t)

end Grow

end T3LOW

/-! ### part Low2 -/

/-! The two costs for `k = -κ < 0`, and the sign law on the whole interval `0 ≤ θ < π/h`. -/

namespace T3LOW

open Finset SGINST FUSSK
open F1 F16 F74
open HXT190 (gT frameB posSys)

section Costs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem trig (A Y w : ℝ) : Real.sin A * Real.sin Y - Real.sin (A - w) * Real.sin (Y + w) = Real.sin w * Real.sin (Y + w - A) := by
  rw [Real.sin_sub (Y + w) A, Real.cos_add, Real.sin_add, Real.sin_sub]
  linear_combination (-(Real.sin A * Real.sin Y)) * Real.sin_sq_add_cos_sq w

include hM in
/-- the two costs have all properties of the contraction -/
theorem low {κ ω : ℝ} (hκ : 0 < κ) (h0 : 0 < ω) (h1 : ω < Real.pi / ((χ.order : ℝ) + 1)) (hr : Real.sin ((χ.order + 1) * ω) = κ * Real.sin (χ.order * ω)) :
    ∃ (v v' : B → ℝ) (m0 δ0 Δ0 δ K0 : ℝ), SGAL.Cost (gal cs χ hM) (clk cs χ v') m0 δ0 Δ0 ∧
      Low (gal cs χ hM) (clk cs χ v') (cst cs χ v (g1 ω)) (cst cs χ v (g2 (-κ) ω)) κ (1 + κ ^ 2 - 2 * κ * Real.cos ω) δ K0 := by
  classical
  obtain ⟨v, hv, hper⟩ := perron cs χ hM
  have hclk := clock cs χ hM
  have : Nonempty B := hM.1
  have h2 : 2 ≤ χ.order := two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hhω : (χ.order + 1) * ω < Real.pi := by rwa [lt_div_iff₀ (by linarith), mul_comm] at h1
  have h1' : ω < Real.pi / χ.order := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hcos : Real.cos (Real.pi / (χ.order : ℝ)) ≤ Real.cos ω :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (div_le_self hpi.le (by linarith)) h1'.le
  have hωπ : ω < Real.pi := by nlinarith
  have hsω : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi h0 hωπ
  have hS : 0 < Real.sin ((χ.order + 1) * ω) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hhω
  have p1 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 < g1 ω j := fun j a b => by
    have a' : (1 : ℝ) ≤ j := by exact_mod_cast a
    have b' : (j : ℝ) ≤ χ.order := by exact_mod_cast b
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have p1' : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 ≤ g1 ω (j - 1) := fun j a b => by
    rcases eq_or_lt_of_le a with rfl | a
    · simp [g1]
    · exact (p1 _ (by omega) (by omega)).le
  have p2 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order + 1 → 0 ≤ g2 (-κ) ω j := fun j a b => by
    have a' : (1 : ℝ) ≤ j := by exact_mod_cast a
    have b' : (j : ℝ) ≤ χ.order + 1 := by exact_mod_cast b
    have key : g2 (-κ) ω j * Real.sin ((χ.order + 1) * ω) = κ * (Real.sin ω * Real.sin ((χ.order + 1 - j) * ω)) := by
      have t := trig ((j : ℝ) * ω) (χ.order * ω) ω
      rw [show (j : ℝ) * ω - ω = ((j : ℝ) - 1) * ω by ring, show (χ.order : ℝ) * ω + ω = (χ.order + 1) * ω by ring,
        show ((χ.order : ℝ) + 1) * ω - j * ω = (χ.order + 1 - j) * ω by ring] at t
      unfold g2
      rw [← t]
      linear_combination Real.sin ((j : ℝ) * ω) * hr
    have q : 0 ≤ Real.sin ((χ.order + 1 - j) * ω) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) h0.le) (by nlinarith)
    have : 0 ≤ g2 (-κ) ω j * Real.sin ((χ.order + 1) * ω) := by rw [key]; positivity
    exact nonneg_of_mul_nonneg_left this hS
  have eA' : ∀ j : ℤ, (1 + κ ^ 2 - 2 * κ * Real.cos ω) * g1 ω j + κ * g2 (-κ) ω (j + 1) = g2 (-κ) ω j := fun j => by
    have h3 := g1_rec ω j
    rw [g2_eq, g2_eq, add_sub_cancel_right]
    linear_combination κ * h3
  obtain ⟨v', δ0, Δ0, hc⟩ := hclk
  have hs1 := slackG cs χ hM hv hper (g := g1 ω) (g1_rec ω) (fun j a b => (p1 j a b).le) hcos
  have hs2 := slackG cs χ hM hv hper (g := g2 (-κ) ω) (g2_rec (-κ) ω) (fun j a b => p2 j a (by omega)) hcos
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (univ : Finset B) v univ_nonempty
  obtain ⟨j0, hj0, hj1⟩ := Finset.exists_min_image (Finset.Icc (1 : ℤ) χ.order) (g1 ω) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hj0
  have hj0p := p1 j0 hj0.1 hj0.2
  have hδ0 := hc.δpos
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).le
  have hm : 0 < 1 + κ ^ 2 - 2 * κ * Real.cos ω := by
    have := Real.sin_sq_add_cos_sq ω
    nlinarith [sq_nonneg (κ - Real.cos ω), mul_pos hsω hsω]
  refine ⟨v, v', _, δ0, Δ0, v i0 * g1 ω j0, (∑ i, v i) / δ0, hc, ⟨hκ.le, hm, mul_pos (hv i0) hj0p, div_nonneg hsum hδ0.le, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t a _
    rw [cst, gal_h, show t + (χ.order : ℤ) - t + 1 = (χ.order : ℤ) + 1 by ring]
    unfold g2
    push_cast
    rw [add_sub_cancel_right, hr, neg_mul, add_neg_cancel, mul_zero]
  · intro t a _
    rw [cst, show t - (t + 1) + 1 = 0 by ring]; simp [g1]
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, cst, hgt_rt]
    refine mul_le_mul_of_nonneg_left ?_ (hv i).le
    rw [g2_eq]
    have := mul_nonneg hκ.le (p1' (s - t + 1) (by omega) (by omega))
    linarith
  · intro t s a _ _ _
    refine le_of_eq ?_
    unfold cst
    rw [show s - (t + 1) + 1 = (s - t + 1) - 1 by ring, g2_eq]; ring
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, cst, hgt_rt]
    have e := eA' (s - t + 1)
    have q := mul_nonneg hκ.le (p2 (s - t + 1 + 1) (by omega) (by omega))
    have := mul_le_mul_of_nonneg_left (show (1 + κ ^ 2 - 2 * κ * Real.cos ω) * g1 ω (s - t + 1) ≤ g2 (-κ) ω (s - t + 1) by linarith) (hv i).le
    linarith
  · intro t s a _ _ _
    refine le_of_eq ?_
    unfold cst
    rw [show s - (t - 1) + 1 = (s - t + 1) + 1 by ring, ← eA' (s - t + 1)]
    ring
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, hgt_rt]
    exact mul_le_mul (hi0 i (mem_univ i)) (hj1 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hj0p.le (hv i).le
  · intro t s a ha h3 h4
    have h5 := hc.lo t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    calc cst cs χ v (g1 ω) t s (rt cs χ s i) = v i * g1 ω (s - t + 1) := by rw [cst, hgt_rt]
      _ ≤ v i * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (hv i).le
      _ = v i := mul_one _
      _ ≤ ∑ i, v i := Finset.single_le_sum (fun i _ => (hv i).le) (mem_univ i)
      _ = (∑ i, v i) / δ0 * δ0 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (div_nonneg hsum hδ0.le)

end Costs

open Module FANCHAR

section Main
open F1 F16 F74
open HXT41 (levIdx)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

set_option maxHeartbeats 800000 in
include hM in
/-- the determinant of the two-parameter matrix is not 0 for `k < 0`, below the end `ω` -/
theorem pair_low {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {k ω x : ℝ}
    (hk : k < 0) (h0 : 0 < ω) (h1 : ω < Real.pi / ((χ.order : ℝ) + 1)) (hr : Real.sin ((χ.order + 1) * ω) = -k * Real.sin (χ.order * ω))
    (hx : 2 * Real.cos ω < x) (hx2 : 0 < 1 + k * (x + k)) : (brK χ a a' G k x).det ≠ 0 := by
  obtain ⟨G0, hP, hw, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := fwd cs χ hM ha ha' hP hG
  have hGK := laurent_swap G K (fun i j => num χ (a i) (a' j)) σ hKG
  let κ : B → B → ℤ := fun i j => num χ (a i) (a' j)
  let e : HH B ≃ₗ[ℝ] HH B := (LinearEquiv.ofLinearMap (sub G κ) (sub (fun b i => K i b) (fun b i => σ i b))
    (sub_sub (fun b i => K i b) (fun j i => G i j) (fun b i => σ i b) (fun j i => κ i j) (fun i' i n => by
      rw [← hGK i' i n]))
    (sub_sub G K κ σ hKG) : ((B × ℤ) →₀ ℝ) ≃ₗ[ℝ] ((B × ℤ) →₀ ℝ))
  let bA : Basis (B × ℤ) ℝ (HH B) := (Finsupp.basisSingleOne : Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ))
  let bB : Basis (B × ℤ) ℝ (HH B) := bA.map e
  have hA : ∀ p, bA p = eA p := fun p => congrFun (Finsupp.coe_basisSingleOne (R := ℝ) (ι := B × ℤ)) p
  have hB : ∀ p, bB p = eB χ a a' G p := fun p => by
    rw [Basis.map_apply, hA]; exact sub_single G κ p.1 p.2
  have hAB : ∀ i m, eA (i, m) = ∑ j, K i j • eB χ a a' G (j, m + σ i j) := fun i m => by
    have h1 : e.symm (eA (i, m)) = ∑ j, K i j • eA (j, m + σ i j) := sub_single (fun b i => K i b) (fun b i => σ i b) i m
    rw [← e.apply_symm_apply (eA (i, m)), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hA, ← hB]; rfl
  have hd : Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    refine ⟨fun i m => ?_, fun j m => ?_, fun i => by positivity, fun i => ?_, fun q p hp => ?_, fun q p hp => ?_⟩
    · rw [hA, hA, shft_eA]
    · rw [hB, hB]; unfold eB; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, shft_eA]
      simp only [add_right_comm]
    · have := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1; omega
    · obtain ⟨j, m⟩ := q
      rw [hB, eB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply] at hi
      split_ifs at hi with h1
      · subst h1
        have hg : G i j ≠ 0 := fun h => hi (by rw [h]; simp)
        have t1 : (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧ (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := hP.time i j
        have t2 : ¬ (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) = 0 := fun h =>
          hg (hP.G_late (by change (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) ≤ 1; omega) (Or.inl h))
        have t3 : (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) := by omega
        simp only [tm]
        constructor <;> linarith [t1.1]
      · simp at hi
    · obtain ⟨i, m⟩ := q
      rw [hA, hAB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hB, Basis.repr_self, Finsupp.single_apply] at hj
      split_ifs at hj with h1
      · subst h1
        have hk : K i j ≠ 0 := fun h => hj (by rw [h]; simp)
        have := hKt i j hk
        simp only [time] at this
        simp only [tm]
        constructor <;> linarith [this.1, this.2]
      · simp at hj
  have hfin : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)) := fin hd
  have hid : (brK χ a a' G k x).det = G.det * (LinearMap.charpoly (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))).eval (x + k) := by
    refine det_id2 hd (G := G) (κ := κ) (fun i j m m' => ?_) k x
    rw [hB, eB, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply]
      by_cases hc : m' = m + κ i j
      · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]; simp
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Prod.mk.inj h).2.symm)]; simp
    · intro i' _ hne
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hne (Prod.mk.inj h).1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  let ρ : HH B →ₗ[ℝ] (B →₀ ℝ) := bA.constr ℝ fun p : B × ℤ => (SGINST.deck cs χ hM).f p.2 (a p.1)
  have hρA : ∀ i m, ρ (bA (i, m)) = (SGINST.deck cs χ hM).f m (a i) := fun i m => by
    exact bA.constr_basis ℝ _ (i, m)
  have hρB : ∀ j m, ρ (bB (j, m)) = (SGINST.deck cs χ hM).f m (a' j) := fun j m => by
    rw [hB, hP.lift_exp j m]; unfold eB; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hA, hρA]; rfl
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have hnz : (LinearMap.charpoly (Dn hd + Up hd + k • (Up hd ∘ₗ Dn hd))).eval (x + k) ≠ 0 := by
    intro h00
    rw [← det_gen] at h00
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero h00).ne'
    obtain ⟨v, v', m0, δ0, Δ0, δ, K0, hc, hlow⟩ := low cs χ hM (κ := -k) (by linarith) h0 h1 hr
    refine hw0 (inj3 hP hd ρ hρA hρB (SGINST.cov cs χ hM) hc hlow Φ hΦ (y := x + k) hx2 ?_ w ?_)
    · nlinarith [mul_pos_of_neg_of_neg hk (show 2 * Real.cos ω - x < 0 by linarith)]
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hw
      exact hw
  rw [hid]
  exact mul_ne_zero (det_ne cs χ hM ha ha' hG) hnz

include hM in
/-- the shifted sine matrix below the angle `π/(h+2)`: the determinant is not 0 -/
theorem sh_ne {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {θ : ℝ}
    (hθ0 : 0 < θ) (h1 : θ < Real.pi / ((χ.order : ℝ) + 2)) : (FUSSSGN.shM χ a a' G θ).det ≠ 0 := by
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hh : θ * (χ.order + 2) < Real.pi := by rwa [lt_div_iff₀ (by linarith)] at h1
  set α := (Real.pi - χ.order * θ) / 2 with hαd
  have hα0 : θ < α := by rw [hαd]; linarith
  have hα1 : α < Real.pi / 2 := by rw [hαd]; nlinarith
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  set k := Real.sin (θ - α) / Real.sin α with hkd
  have hk : k < 0 := div_neg_of_neg_of_pos (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)) sα
  have hf : FUSSK.ff χ.order k θ = Real.sin θ := by
    unfold FUSSK.ff
    rw [show ((χ.order : ℝ) + 1) * θ = Real.pi - (2 * α - θ) by rw [hαd]; ring, show (χ.order : ℝ) * θ = Real.pi - 2 * α by rw [hαd]; ring,
      Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul]
    have : k * (2 * Real.sin α * Real.cos α) = 2 * Real.sin (θ - α) * Real.cos α := by rw [hkd]; field_simp
    rw [this, Real.sin_sub]; ring
  have hle : θ ≤ Real.pi / ((χ.order : ℝ) + 1) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hend : FUSSK.ff χ.order k (Real.pi / ((χ.order : ℝ) + 1)) < 0 := by
    unfold FUSSK.ff
    rw [mul_div_cancel₀ _ (by linarith : (χ.order : ℝ) + 1 ≠ 0), Real.sin_pi, zero_add]
    refine mul_neg_of_neg_of_pos hk (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hcont : ContinuousOn (FUSSK.ff χ.order k) (Set.Icc θ (Real.pi / ((χ.order : ℝ) + 1))) := by unfold FUSSK.ff; fun_prop
  obtain ⟨ω, hω, hω0⟩ := intermediate_value_Icc' hle hcont ⟨hend.le, by rw [hf]; exact sθ.le⟩
  have n1 : θ < ω := lt_of_le_of_ne hω.1 fun h => by rw [← h, hf] at hω0; linarith
  have n2 : ω < Real.pi / ((χ.order : ℝ) + 1) := lt_of_le_of_ne hω.2 fun h => by rw [h] at hω0; linarith
  have hωπ : ω ≤ Real.pi := n2.le.trans (div_le_self hpi.le (by linarith))
  have hx : 2 * Real.cos ω < 2 * Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le hωπ n1; linarith
  have hmat : FUSSSGN.shM χ a a' G θ = Real.sin α • FUSSK.brK χ a a' G k (2 * Real.cos θ) := by
    ext i j
    unfold FUSSSGN.shM FUSSK.brK
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc, FUSSSGN.entry sθ.ne' sα.ne', mul_comm]
  rw [hmat, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ sα.ne') (pair_low cs χ hM ha ha' hG hk (by linarith) n2 ?_ hx ?_)
  · unfold FUSSK.ff at hω0; linarith
  · have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (k + Real.cos θ), mul_pos sθ sθ]

include hM in
/-- for `0 ≤ θ < π/h` the determinant of `(G_ab sin((E_ab - 1) θ + (π - hθ)/2))` is not 0 and has the sign of `det G`. -/
theorem sh_law {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ < Real.pi / (χ.order : ℝ)) :
    (FUSSSGN.shM χ a a' G θ).det ≠ 0 ∧ SignType.sign (FUSSSGN.shM χ a a' G θ).det = SignType.sign G.det := by
  have hpi := Real.pi_pos
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  rcases le_or_gt (Real.pi / ((χ.order : ℝ) + 2)) θ with h | h
  · exact FUSSSGN.main cs χ hM ha ha' hG h h1
  rcases eq_or_lt_of_le h0 with rfl | h0
  · have e : FUSSSGN.shM χ a a' G 0 = G := by
      ext i j
      unfold FUSSSGN.shM
      rw [Matrix.of_apply, mul_zero, mul_zero, zero_add, sub_zero, Real.sin_pi_div_two, mul_one]
    rw [e]; exact ⟨FUSSK.det_ne cs χ hM ha ha' hG, rfl⟩
  have hend := FUSSSGN.main cs χ hM ha ha' hG (θ := Real.pi / ((χ.order : ℝ) + 2)) le_rfl (div_lt_div_of_pos_left hpi (by linarith) (by linarith))
  have hc : Continuous fun t => (FUSSSGN.shM χ a a' G t).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [FUSSSGN.shM, Matrix.of_apply]
    fun_prop
  have hne : ∀ t, θ ≤ t → t ≤ Real.pi / ((χ.order : ℝ) + 2) → (FUSSSGN.shM χ a a' G t).det ≠ 0 := fun t a b => by
    rcases eq_or_lt_of_le b with rfl | b
    · exact hend.1
    · exact sh_ne cs χ hM ha ha' hG (h0.trans_le a) b
  refine ⟨hne θ le_rfl h.le, ?_⟩
  rw [← hend.2]
  rcases lt_or_gt_of_ne (hne θ le_rfl h.le) with p | p <;> rcases lt_or_gt_of_ne hend.1 with q | q
  · rw [sign_neg p, sign_neg q]
  · obtain ⟨t, ht, h3⟩ := intermediate_value_Icc h.le hc.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨p.le, q.le⟩)
    exact absurd h3 (hne t ht.1 ht.2)
  · obtain ⟨t, ht, h3⟩ := intermediate_value_Icc' h.le hc.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨q.le, p.le⟩)
    exact absurd h3 (hne t ht.1 ht.2)
  · rw [sign_pos p, sign_pos q]

end Main

end T3LOW

/-! ### part Tri -/

namespace T3UP
open F1 F16 F74 EarLimit

/-- the colouring of the path `A_n` by parity -/
def parCol {n : ℕ} {W : Type} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) : Bicolouring cs where
  colour i := decide (i.val % 2 = 0)
  comm i j h := by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    have hM : CoxeterMatrix.A n i j = 2 := by
      change (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) = 2
      have h' : (i.val % 2 = 0 ↔ j.val % 2 = 0) := decide_eq_decide.1 h
      rw [if_neg hij, if_neg (by omega)]
    have h2 := cs.simple_mul_simple_pow i j
    rw [hM, pow_two] at h2
    have h3 := eq_inv_of_mul_eq_one_left h2
    rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h3
    exact h3

/-- the weight `cos(θ (E - (n+3)/2))`, `E = (u+v+1-i-j) mod (n+3)` the time difference of the chords `(i,j)`, `(u,v)` of the `(n+3)`-gon -/
noncomputable def angW (n : ℕ) (θ : ℝ) (a b : Edge) : ℝ :=
  Real.cos (θ * (((stepE a b % ((n : ℤ) + 3) : ℤ) : ℝ) - ((n : ℝ) + 3) / 2))

theorem mul_pos_of_sign {a b : ℝ} (ha : a ≠ 0) (h : SignType.sign a = SignType.sign b) : 0 < b * a := by
  rcases lt_or_gt_of_ne ha with h1 | h1
  · rw [sign_neg h1] at h
    exact mul_pos_of_neg_of_neg (sign_eq_neg_one_iff.1 h.symm) h1
  · rw [sign_pos h1] at h
    exact mul_pos (sign_eq_one_iff.1 h.symm) h1

theorem tri_law (n : ℕ) (hn : 0 < n) (C D : Triangulation n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < Real.pi / ((n : ℝ) + 1)) :
    0 < ((shear C D).det : ℝ) * (shWeighted C D (angW n θ)).det := by
  obtain ⟨cs, -⟩ := NFPOSAux.typeASystem (n := n) hn
  let χ : Bicolouring cs := parCol cs
  have hM := DICTA.path_irreducible hn
  have ho : χ.order = n + 1 := DICTA.typeA_order χ hn
  obtain ⟨a, ia, ca, da⟩ := DICTA.tri_to_cluster χ hn C
  obtain ⟨a', ia', ca', da'⟩ := DICTA.tri_to_cluster χ hn D
  have ha : FANCHAR.Lists χ a := ⟨ia, ca⟩
  have ha' : FANCHAR.Lists χ a' := ⟨ia', ca'⟩
  obtain ⟨-, -, b3, -, b5⟩ := bridge2 n _ cs χ hn
  obtain ⟨hu, hwin⟩ := b3 a a' ia ia' ca ca' C D da da'
  obtain ⟨G, -, hG, -, -⟩ := FANCHAR.pr cs χ hM ha ha'
  obtain ⟨hG', hE⟩ := FUSSSGN.bridge cs χ hM ha ha' hG
  have hs : ∀ r s, G r s = (shear C D r s : ℝ) := (hwin G).1 hG'
  have key := T3LOW.sh_law cs χ hM ha ha' hG (θ := θ) h0 (by rw [ho]; push_cast; exact h1)
  have e1 : G.det = ((shear C D).det : ℝ) := by
    have : G = (shear C D).map (Int.castRingHom ℝ) := by ext r s; rw [hs]; rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have e2 : FUSSSGN.shM χ a a' G θ = shWeighted C D (angW n θ) := by
    ext r s
    simp only [FUSSSGN.shM, Matrix.of_apply, shWeighted]
    rw [hs]
    by_cases h : shear C D r s = 0
    · rw [h]; simp
    · have q : G r s ≠ 0 := by rw [hs]; exact_mod_cast h
      have t := hE r s q
      have hb := b5 C r (a r) ((cluster_data hn χ a ia ca).1 r) (a' s) ((cluster_data hn χ a' ia' ca').1 s) (da r) (by rw [← da' s]; exact h)
      have hEE : FANCHAR.Eab χ a a' r s = stepE (C.diag r) (D.diag s) % ((n : ℤ) + 3) := by
        rw [← t, da r, da' s]; exact hb.1
      rw [hEE, ho, angW, ← Real.sin_add_pi_div_two]
      congr 2
      push_cast; ring
  rw [e1, e2] at key
  exact mul_pos_of_sign key.1 key.2

end T3UP

/-! ### part Block -/

namespace T3UP
open EarLimit FUSSB FUSSB.TT FUSSB.Pair

variable {N : ℕ} (p : Pair N)

/-- the chord of the `L`-gon that belongs to a diagonal of `Q` (vertices numbered 0, 1, ..., L-1) -/
noncomputable def cQ (e : p.DQ) : Edge := dg p.Q 0 (.inl (dd p.Q p.pQ e))
/-- the chord of a diagonal of `T` -/
noncomputable def cT (f : p.DT) : Edge := dg p.T 1 (.inl (dd p.T p.pT f))

/-- where `G_ef` is not 0, `E_ef` is the time difference of the two chords modulo `L` -/
theorem E_key (M : ℕ) (hN : N = M + 1) (e : p.DQ) (f : p.DT) (h : p.G e f ≠ 0) :
    p.E e f = ((stepE (cQ p e) (cT p f) % (((2 * M + 1 : ℕ) : ℤ) + 3) : ℤ) : ℝ) := by
  have hk := (p.B3_1 e f h).choose_spec
  obtain ⟨-, -, -, m, hm, hE⟩ := hk
  have hE' : p.E e f = 2 * (m : ℝ) + 1 := by
    unfold Pair.E
    rw [dif_pos h, hE]; push_cast; ring
  generalize (p.B3_1 e f h).choose = k at hE
  have key : stepE (cQ p e) (cT p f) % (((2 * M + 1 : ℕ) : ℤ) + 3) = 2 * m + 1 := by
    unfold cQ cT
    obtain ⟨p0, p1, p2, p3, a0, a1, a2, a3, b0, b1, b2, b3, l1, l2, l3, l4⟩ := ixs p.Q 0 e.1
    obtain ⟨q0, q1, q2, q3, c0, c1, c2, c3, d0, d1, d2, d3, m1, m2, m3, m4⟩ := ixs p.T 1 f.1
    have s1 : p.Q.sz = M + 1 := by rw [p.hQ, hN]
    have s2 : p.T.sz = M + 1 := by rw [p.hT, hN]
    have st : stepE (dg p.Q 0 (.inl (dd p.Q p.pQ e))) (dg p.T 1 (.inl (dd p.T p.pT f))) = (q0 + q3 + 1 : ℤ) - (p0 + p3) := by
      change stepE (ix 0 (p.Q.vx 0 e.1 0), ix 0 (p.Q.vx 0 e.1 3)) (ix 1 (p.T.vx 1 f.1 0), ix 1 (p.T.vx 1 f.1 3)) = _
      rw [b0, b3, d0, d3]; rfl
    rw [st]
    have hc : ∃ z : ℤ, (q0 + q3 + 1 : ℤ) - (p0 + p3) = 2 * m + 1 + (2 * M + 4) * z := by
      unfold twoE beg fend TT.circ at hE
      rw [a0, a3, c0, c3, s1, s2] at hE
      push_cast at hE
      split_ifs at hE
      · exact ⟨-(2 * k), by linarith⟩
      · exact ⟨-(2 * k) + 1, by linarith⟩
      · exact ⟨-(2 * k) - 1, by linarith⟩
      · exact ⟨-(2 * k), by linarith⟩
    obtain ⟨z, hz⟩ := hc
    rw [hz]
    push_cast
    rw [show (2 * (M : ℤ) + 1 + 3) = 2 * M + 4 by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega
  rw [key, hE']; push_cast; ring

/-- if the law `det S * det (S o w) > 0` holds for all pairs of triangulations of the
`(2N+2)`-gon and `w` is positive for time differences that are not 0 modulo `L`, then it holds for each adapted pair of dissections into quadrangles. -/
theorem block_law (M : ℕ) (hN : N = M + 1) (w : Edge → Edge → ℝ)
    (law : ∀ C D : Triangulation (2 * M + 1), 0 < ((shear C D).det : ℝ) * (shWeighted C D w).det)
    (hw : ∀ x y, stepE x y ≠ 0 → |stepE x y| < ((2 * M + 1 : ℕ) : ℤ) + 3 → 0 < w x y) (τ : p.DQ ≃ p.DT) :
    0 < ((wt p.G fun e f => w (cQ p e) (cT p f)).submatrix id τ).det * ((re p.G).submatrix id τ).det := by
  have s1 : p.Q.sz = M + 1 := by rw [p.hQ, hN]
  have s2 : p.T.sz = M + 1 := by rw [p.hT, hN]
  let uQ : p.DQ ⊕ Cell p.Q ≃ {c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q := Equiv.sumCongr (dd p.Q p.pQ) (Equiv.refl _)
  let uT : p.DT ⊕ Cell p.T ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := Equiv.sumCongr (dd p.T p.pT) (Equiv.refl _)
  let ε : Fin (2 * M + 1) ≃ {c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q := (Fintype.equivOfCardEq (card_idx p.Q M s1 p.pQ)).trans uQ
  let δ : Fin (2 * M + 1) ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := (Fintype.equivOfCardEq (card_idx p.T M s2 p.pT)).trans uT
  have law := law (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ)
  let S := SS p.Q p.T M s1 ε
  let R : Matrix ({c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q) ({c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T) ℝ := fun x y => (S x y : ℝ)
  let W : Matrix ({c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q) ({c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T) ℝ :=
    fun x y => (S x y : ℝ) * w (dg p.Q 0 x) (dg p.T 1 y)
  have e1 : ((shear (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ)).det : ℝ) = (R.submatrix ε δ).det := by
    rw [shear_SS]; exact RingHom.map_det (Int.castRingHom ℝ) _
  have e2 : (shWeighted (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ) w).det = (W.submatrix ε δ).det := rfl
  rw [e1, e2] at law
  let ρ : p.DQ ⊕ Cell p.Q ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := (Equiv.sumCongr τ p.φ.symm).trans uT
  rw [renum R W ε δ uQ ρ] at law
  have hφ : ∀ c, Interl (p.Q.vx 0 c) (p.T.vx 1 (p.φ.symm c)) := fun c => by
    have := p.φ_int (p.φ.symm c); rwa [Equiv.apply_symm_apply] at this
  have z21 : ∀ c f, S (.inr c) (.inl f) = 0 := fun c f => SS_21 p.ad c f
  have z22 : ∀ c d, c ≠ d → S (.inr c) (.inr (p.φ.symm d)) = 0 := fun c d hcd =>
    SS_22 p.ad p.hs c _ fun hi => hcd (by have := (p.φ_iff _ _).1 hi; rwa [Equiv.apply_symm_apply] at this)
  have z11 : ∀ e f, S (.inl (dd p.Q p.pQ e)) (.inl (dd p.T p.pT f)) = p.G e f := fun e f => SS_11 p.ad p.hs _ _
  let dR : Cell p.Q → ℝ := fun c => (S (.inr c) (.inr (p.φ.symm c)) : ℝ)
  let dW : Cell p.Q → ℝ := fun c => (S (.inr c) (.inr (p.φ.symm c)) : ℝ) * w (dg p.Q 0 (.inr c)) (dg p.T 1 (.inr (p.φ.symm c)))
  let B1 : Matrix p.DQ (Cell p.Q) ℝ := fun e c => R (uQ (.inl e)) (ρ (.inr c))
  let B2 : Matrix p.DQ (Cell p.Q) ℝ := fun e c => W (uQ (.inl e)) (ρ (.inr c))
  have b1 : R.submatrix uQ ρ = Matrix.fromBlocks ((re p.G).submatrix id τ) B1 0 (Matrix.diagonal dR) := by
    ext x y
    rcases x with e | c <;> rcases y with f | d
    · change ((S (.inl (dd p.Q p.pQ e)) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) = _
      rw [z11]; rfl
    · rfl
    · change ((S (.inr c) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) = 0
      rw [z21]; simp
    · change ((S (.inr c) (.inr (p.φ.symm d)) : ℤ) : ℝ) = Matrix.diagonal dR c d
      by_cases hcd : c = d
      · subst hcd; rw [Matrix.diagonal_apply_eq]
      · rw [z22 c d hcd, Matrix.diagonal_apply_ne _ hcd]; simp
  have b2 : W.submatrix uQ ρ = Matrix.fromBlocks ((wt p.G fun e f => w (cQ p e) (cT p f)).submatrix id τ)
      B2 0 (Matrix.diagonal dW) := by
    ext x y
    rcases x with e | c <;> rcases y with f | d
    · change ((S (.inl (dd p.Q p.pQ e)) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) * w (dg p.Q 0 (.inl (dd p.Q p.pQ e))) (dg p.T 1 (.inl (dd p.T p.pT (τ f)))) =
        (p.G e (τ f) : ℝ) * w (cQ p e) (cT p (τ f))
      rw [z11]; rfl
    · rfl
    · change ((S (.inr c) (.inl (dd p.T p.pT (τ f))) : ℤ) : ℝ) * _ = 0
      rw [z21]; simp
    · change ((S (.inr c) (.inr (p.φ.symm d)) : ℤ) : ℝ) * _ = Matrix.diagonal dW c d
      by_cases hcd : c = d
      · subst hcd; rw [Matrix.diagonal_apply_eq]; rfl
      · rw [z22 c d hcd, Matrix.diagonal_apply_ne _ hcd]; simp
  rw [b1, b2, Matrix.det_fromBlocks_zero₂₁ _ B1, Matrix.det_fromBlocks_zero₂₁ _ B2, Matrix.det_diagonal, Matrix.det_diagonal] at law
  have hd : 0 < (∏ c, dR c) * ∏ c, dW c := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun c _ => ?_
    obtain ⟨h1, h2, h3⟩ := SS_22' (hA := s1) (ε := ε) c _ (hφ c)
    have hw := hw _ _ h2 (by rw [s1] at h3; push_cast at h3 ⊢; linarith)
    change 0 < (S (.inr c) (.inr (p.φ.symm c)) : ℝ) * ((S (.inr c) (.inr (p.φ.symm c)) : ℝ) * _)
    have h1' : S (.inr c) (.inr (p.φ.symm c)) = 1 ∨ S (.inr c) (.inr (p.φ.symm c)) = -1 := h1
    rcases h1' with h | h <;> rw [h] <;> simpa using hw
  by_contra hcon
  rw [not_lt] at hcon
  have h5 := mul_nonpos_of_nonpos_of_nonneg hcon hd.le
  refine absurd law (not_lt.2 (le_trans (le_of_eq ?_) h5))
  ring

/-- a weighted matrix depends only on the weights where `G` is not 0 -/
theorem wt_congr {ι κ : Type} {G : Matrix ι κ ℤ} {w w' : ι → κ → ℝ} (h : ∀ e f, G e f ≠ 0 → w e f = w' e f) : wt G w = wt G w' := by
  ext e f
  unfold wt
  by_cases h0 : G e f = 0
  · rw [h0]; simp
  · rw [h e f h0]

end T3UP

/-! ### part Law -/

namespace T3UP
open EarLimit FUSSB FUSSB.TT FUSSB.Pair

variable {N : ℕ} (p : Pair N)

theorem angW_pos {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < Real.pi / ((n : ℝ) + 1)) (x y : Edge) (h2 : stepE x y ≠ 0) (h3 : |stepE x y| < (n : ℤ) + 3) :
    0 < angW n θ x y := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have k1 : 1 ≤ stepE x y % ((n : ℤ) + 3) := by
    rcases lt_or_ge (stepE x y) 0 with h | h
    · rw [abs_of_neg h] at h3
      rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
    · rw [abs_of_nonneg h] at h3
      rw [Int.emod_eq_of_lt h h3]; omega
  have k2 : stepE x y % ((n : ℤ) + 3) ≤ (n : ℤ) + 2 := by
    have := Int.emod_lt_of_pos (stepE x y) (show (0 : ℤ) < (n : ℤ) + 3 by positivity)
    omega
  have k1' : (1 : ℝ) ≤ ((stepE x y % ((n : ℤ) + 3) : ℤ) : ℝ) := by exact_mod_cast k1
  have k2' : ((stepE x y % ((n : ℤ) + 3) : ℤ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast k2
  have h1' : θ * ((n : ℝ) + 1) < Real.pi := by rwa [lt_div_iff₀ hn] at h1
  unfold angW
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

theorem T3 (s : ℝ) (h0 : 0 ≤ s) (h1 : s < Real.pi / (2 * N)) (τ : p.DQ ≃ p.DT) :
    0 < ((wt p.G fun e f => Real.cos (s * (p.E e f - N - 1))).submatrix id τ).det * ((re p.G).submatrix id τ).det := by
  obtain ⟨M, hN⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := p.hN; omega⟩
  have hNr : (N : ℝ) = M + 1 := by exact_mod_cast hN
  have g1 : s < Real.pi / (((2 * M + 1 : ℕ) : ℝ) + 1) := by
    have e : (((2 * M + 1 : ℕ) : ℝ) + 1) = 2 * N := by rw [hNr]; push_cast; ring
    rw [e]; exact h1
  have hc : (wt p.G fun e f => Real.cos (s * (p.E e f - N - 1))) = wt p.G fun e f => angW (2 * M + 1) s (cQ p e) (cT p f) :=
    wt_congr fun e f h => by
      rw [angW, ← E_key p M hN e f h]
      congr 2
      rw [hNr]; push_cast; ring
  rw [hc]
  exact block_law p M hN _ (fun C D => tri_law (2 * M + 1) (by omega) C D h0 g1) (fun x y => angW_pos h0 g1 x y) τ

end T3UP

/-! ### part Null -/

namespace T3UP
open EarLimit

/-- the weight of a chord in the null vector: `sin(π (j-i-1)/(n+1))` -/
noncomputable def rho (n : ℕ) (e : Edge) : ℝ := Real.sin (Real.pi * ((e.2 : ℝ) - e.1 - 1) / ((n : ℝ) + 1))

theorem rho_pos {n : ℕ} {e : Edge} (h : Internal (n + 2) e) : 0 < rho n e := by
  obtain ⟨h1, h2, h3⟩ := h
  have a1 : (e.1 : ℝ) + 2 ≤ e.2 := by exact_mod_cast h1
  have a2 : (e.2 : ℝ) ≤ e.1 + n + 1 := by
    have : e.2 ≤ e.1 + n + 1 := by omega
    exact_mod_cast this
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · apply div_pos _ hn
    exact mul_pos Real.pi_pos (by linarith)
  · rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

/-- the periodic sequence -/
noncomputable def cosU (n : ℕ) (c : ℝ) (m : ℤ) : ℝ := Real.cos (Real.pi * (2 * m + 1 - c) / ((n : ℝ) + 1))

theorem cosU_per (n : ℕ) (c : ℝ) (m : ℤ) : cosU n c (m + ((n : ℤ) + 1)) = cosU n c m := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold cosU
  rw [← Real.cos_add_two_pi (Real.pi * (2 * m + 1 - c) / ((n : ℝ) + 1))]
  congr 1
  push_cast
  field_simp
  ring

theorem lift_cosU (n : ℕ) (c : ℝ) (e : Edge) (z : ℤ) :
    liftZ (cosU n c) e z = 2 * rho n e * Real.sin (Real.pi * ((timeZ n e z : ℝ) - c) / ((n : ℝ) + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold liftZ timeZ cosU rho
  rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow, smul_eq_mul, Real.cos_sub_cos]
  have e1 : (Real.pi * (2 * ((((e.1 : ℤ) + z : ℤ)) : ℝ) + 1 - c) / ((n : ℝ) + 1) + Real.pi * (2 * ((((e.2 : ℤ) + z - 1 : ℤ)) : ℝ) + 1 - c) / ((n : ℝ) + 1)) / 2 =
      Real.pi * ((e.1 : ℝ) + e.2 + 2 * z - c) / ((n : ℝ) + 1) := by push_cast; field_simp; ring
  have e2 : (Real.pi * (2 * ((((e.1 : ℤ) + z : ℤ)) : ℝ) + 1 - c) / ((n : ℝ) + 1) - Real.pi * (2 * ((((e.2 : ℤ) + z - 1 : ℤ)) : ℝ) + 1 - c) / ((n : ℝ) + 1)) / 2 =
      -(Real.pi * ((e.2 : ℝ) - e.1 - 1) / ((n : ℝ) + 1)) := by push_cast; field_simp; ring
  have e3 : Real.pi * ((((e.1 : ℤ) + e.2 + z * ((n : ℤ) + 3) : ℤ) : ℝ) - c) / ((n : ℝ) + 1) =
      Real.pi * ((e.1 : ℝ) + e.2 + 2 * z - c) / ((n : ℝ) + 1) + z * Real.pi := by push_cast; field_simp; ring
  rw [e1, e2, e3, Real.sin_add_int_mul_pi, Real.sin_neg]
  ring

/-- at the angle `π/(n+1)` the positive row vector `rho` kills the weighted shear matrix of each pair of triangulations. -/
theorem null_vec {n : ℕ} (C D : Triangulation n) (s : Fin n) :
    ∑ r, rho n (C.diag r) * ((shear C D r s : ℝ) * angW n (Real.pi / ((n : ℝ) + 1)) (C.diag r) (D.diag s)) = 0 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hi := D.internal s
  rcases hb : D.diag s with ⟨p, q⟩
  rw [hb] at hi
  obtain ⟨i1, i2, i3⟩ := hi
  simp only at i1 i2 i3
  let c : ℝ := (p : ℝ) + q
  let T : Fin n → ℤ := fun r => winZ n ((p : ℤ) + q - ((n : ℤ) + 1)) (C.diag r)
  have hT : ∀ r, timeZ n (p, q) 0 - ((n : ℤ) + 2) ≤ timeZ n (C.diag r) (T r) ∧ timeZ n (C.diag r) (T r) ≤ timeZ n (p, q) 0 + 1 := by
    intro r
    have h := winZ_mem n ((p : ℤ) + q - ((n : ℤ) + 1)) (C.diag r)
    have h0 : timeZ n (p, q) 0 = (p : ℤ) + q := by unfold timeZ; simp
    rw [h0]
    constructor
    · linarith [h.1]
    · linarith [h.2]
  have key := window_expansion real_tor C (cosU n c) (cosU_per n c) (p := p) (q := q) (by omega) i2 0 T hT
  have hz : liftZ (cosU n c) (p, q) 0 = 0 := by
    rw [lift_cosU]
    have : ((timeZ n (p, q) 0 : ℤ) : ℝ) - c = 0 := by unfold timeZ; push_cast; simp [c]
    rw [this]; simp
  rw [hz] at key
  have hterm : ∀ r, shearEdge C r (p, q) • liftZ (cosU n c) (C.diag r) (T r) =
      -2 * (rho n (C.diag r) * ((shear C D r s : ℝ) * angW n (Real.pi / ((n : ℝ) + 1)) (C.diag r) (p, q))) := by
    intro r
    have hsh : shear C D r s = shearEdge C r (p, q) := by unfold shear; rw [hb]
    rw [hsh, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
    by_cases h0 : shearEdge C r (p, q) = 0
    · rw [h0]; simp
    · have ht := time_formula_support C (by omega) i2 0 r (T r) (hT r) h0
      have h1 : ((timeZ n (C.diag r) (T r) : ℤ) : ℝ) - c = 1 - ((stepE (C.diag r) (p, q) % ((n : ℤ) + 3) : ℤ) : ℝ) := by
        rw [← ht]; unfold timeZ; push_cast; simp only [c]; ring
      rw [lift_cosU, h1, angW, ← Real.sin_add_pi_div_two]
      have h2 : Real.pi * (1 - ((stepE (C.diag r) (p, q) % ((n : ℤ) + 3) : ℤ) : ℝ)) / ((n : ℝ) + 1) =
          -(Real.pi / ((n : ℝ) + 1) * (((stepE (C.diag r) (p, q) % ((n : ℤ) + 3) : ℤ) : ℝ) - ((n : ℝ) + 3) / 2) + Real.pi / 2) := by
        field_simp; ring
      rw [h2, Real.sin_neg]
      ring
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum] at key
  exact (mul_eq_zero.1 key).resolve_left (by norm_num)

end T3UP

/-! ### part Zero -/

namespace T3UP
open EarLimit FUSSB FUSSB.TT FUSSB.Pair

variable {N : ℕ} (p : Pair N)

theorem T3_zero (h2 : 2 ≤ N) (τ : p.DQ ≃ p.DT) :
    ((wt p.G fun e f => Real.cos (Real.pi / (2 * N) * (p.E e f - N - 1))).submatrix id τ).det = 0 := by
  obtain ⟨M, hN⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hNr : (N : ℝ) = M + 1 := by exact_mod_cast hN
  have s1 : p.Q.sz = M + 1 := by rw [p.hQ, hN]
  have s2 : p.T.sz = M + 1 := by rw [p.hT, hN]
  have hang : Real.pi / (((2 * M + 1 : ℕ) : ℝ) + 1) = Real.pi / (2 * N) := by
    congr 1; rw [hNr]; push_cast; ring
  have hc : (wt p.G fun e f => Real.cos (Real.pi / (2 * N) * (p.E e f - N - 1))) =
      wt p.G fun e f => angW (2 * M + 1) (Real.pi / (((2 * M + 1 : ℕ) : ℝ) + 1)) (cQ p e) (cT p f) :=
    wt_congr fun e f h => by
      rw [angW, ← E_key p M hN e f h, hang]
      congr 2
      rw [hNr]; push_cast; ring
  rw [hc]
  set θ : ℝ := Real.pi / (((2 * M + 1 : ℕ) : ℝ) + 1) with hθ
  let uQ : p.DQ ⊕ Cell p.Q ≃ {c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q := Equiv.sumCongr (dd p.Q p.pQ) (Equiv.refl _)
  let uT : p.DT ⊕ Cell p.T ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := Equiv.sumCongr (dd p.T p.pT) (Equiv.refl _)
  let ε : Fin (2 * M + 1) ≃ {c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q := (Fintype.equivOfCardEq (card_idx p.Q M s1 p.pQ)).trans uQ
  let δ : Fin (2 * M + 1) ≃ {c : Cell p.T // ¬ IsRoot p.T c} ⊕ Cell p.T := (Fintype.equivOfCardEq (card_idx p.T M s2 p.pT)).trans uT
  have hcol : ∀ f : p.DT, ∑ e : p.DQ, rho (2 * M + 1) (cQ p e) * ((p.G e f : ℝ) * angW (2 * M + 1) θ (cQ p e) (cT p f)) = 0 := by
    intro f
    have key := null_vec (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ) (δ.symm (.inl (dd p.T p.pT f)))
    have hd : (tri p.T 1 M s2 δ).diag (δ.symm (.inl (dd p.T p.pT f))) = cT p f := by
      change dg p.T 1 (δ (δ.symm _)) = _
      rw [Equiv.apply_symm_apply]; rfl
    let F : {c : Cell p.Q // ¬ IsRoot p.Q c} ⊕ Cell p.Q → ℝ := fun x =>
      rho (2 * M + 1) (dg p.Q 0 x) * ((SS p.Q p.T M s1 ε x (.inl (dd p.T p.pT f)) : ℝ) * angW (2 * M + 1) θ (dg p.Q 0 x) (cT p f))
    have hsum : ∀ r, rho (2 * M + 1) ((tri p.Q 0 M s1 ε).diag r) * ((shear (tri p.Q 0 M s1 ε) (tri p.T 1 M s2 δ) r (δ.symm (.inl (dd p.T p.pT f))) : ℝ) *
          angW (2 * M + 1) θ ((tri p.Q 0 M s1 ε).diag r) ((tri p.T 1 M s2 δ).diag (δ.symm (.inl (dd p.T p.pT f))))) = F (ε r) := by
      intro r
      rw [hd, shear_SS, Matrix.submatrix_apply, Equiv.apply_symm_apply]; rfl
    have key : ∑ x, F x = 0 := (Equiv.sum_comp ε F).symm.trans ((Finset.sum_congr rfl fun r _ => (hsum r).symm).trans key)
    rw [Fintype.sum_sum_type] at key
    have hz : ∑ c : Cell p.Q, F (.inr c) = 0 := Finset.sum_eq_zero fun c _ => by
      change rho _ _ * ((SS p.Q p.T M s1 ε (.inr c) (.inl (dd p.T p.pT f)) : ℝ) * _) = 0
      rw [SS_21 p.ad c]; simp
    rw [hz, add_zero] at key
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) ((Equiv.sum_comp (dd p.Q p.pQ) fun x => F (.inl x)).trans key)
    change _ = rho _ _ * ((SS p.Q p.T M s1 ε (.inl (dd p.Q p.pQ e)) (.inl (dd p.T p.pT f)) : ℝ) * _)
    rw [SS_11 p.ad p.hs]; rfl
  have hne : Nonempty p.DQ := by
    rw [← Fintype.card_pos_iff, p.card_DQ]; omega
  obtain ⟨e0⟩ := hne
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun e => rho (2 * M + 1) (cQ p e), ?_, ?_⟩
  · intro h
    have h1 := congrFun h e0
    have h3 : Internal (2 * M + 1 + 2) (cQ p e0) := by
      have := dg_int p.Q 0 (.inl (dd p.Q p.pQ e0))
      rw [s1] at this
      convert this using 1
      rfl
    exact (rho_pos h3).ne' h1
  · ext f
    exact hcol (τ f)

end T3UP

namespace T3ANGLE
open FUSSB

theorem unitProof_T3ANGLE : UNIT_T3ANGLE :=
  ⟨fun _ p τ => ⟨fun s h0 h1 => T3UP.T3 p s h0 h1 τ, fun h2 => T3UP.T3_zero p h2 τ⟩,
    fun _ _ _ _ _ _ _ cs hM χ _ _ ha ha' _ hG _ h0 h1 => T3LOW.sh_law cs χ hM ha ha' hG h0 h1⟩

/-- part (1) with `s ≤ π/(2N)` is false; the witness is the pair `wPair` with N = 2 at s = π/4. -/
theorem plant_end : ¬ ∀ (N : ℕ) (p : Pair N) (τ : p.DQ ≃ p.DT) (s : ℝ), 0 ≤ s → s ≤ Real.pi / (2 * N) →
    0 < ((wt p.G fun e f => Real.cos (s * (p.E e f - N - 1))).submatrix id τ).det * ((re p.G).submatrix id τ).det := by
  intro h
  let p : Pair 2 := FUSSB.TT.wPair
  let τ : p.DQ ≃ p.DT := Fintype.equivOfCardEq (by rw [p.card_DQ, p.card_DT])
  have h1 := h 2 p τ _ (div_nonneg Real.pi_pos.le (by positivity)) le_rfl
  rw [T3UP.T3_zero p le_rfl τ, zero_mul] at h1
  exact lt_irrefl _ h1

/-- part (2) with `N ≥ 1` is false, for each pair with N = 1: the determinant is the empty one. -/
theorem plant_one (p : Pair 1) (τ : p.DQ ≃ p.DT) (w : p.DQ → p.DT → ℝ) : ((wt p.G w).submatrix id τ).det ≠ 0 := by
  have : IsEmpty p.DQ := by rw [← Fintype.card_eq_zero_iff, p.card_DQ]
  rw [Matrix.det_isEmpty]
  exact one_ne_zero

end T3ANGLE
