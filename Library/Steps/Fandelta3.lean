/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrad
public import Library.Steps.Fanrowcert
public import Library.Steps.Fanrowrk2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANDELTA3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO FANROWCERT Matrix
open FANRAD (Gm Arm Lk Big Dg)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `s_a = sin (a θ)` -/
noncomputable def sn (θ : ℝ) (a : ℕ) : ℝ := Real.sin ((a : ℝ) * θ)

/-- the vector `v((q, e k), r)`, with the value `0` for `k = 0` -/
noncomputable def rayA (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (e : ℕ → B) (k q : ℕ) (r : ℤ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  if k = 0 then 0 else ray cs χ ω (q, e k) r

/-- the sum of `Γ_im v((q, m), r)` over the nodes `m` other than `l` -/
noncomputable def rest (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (i l : B) (q : ℕ) (r : ℤ) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ∑ m ∈ Finset.univ.erase l, Gm M i m • ray cs χ ω (q, m) r

/-- heights: `H_i > 0` and `H_(i*) = H_i` (`i*` is the node with `ω_(i*)` in the orbit of `-ω_i`) -/
def Heights (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (H : B → ℝ) : Prop := (∀ i, 0 < H i) ∧ ∀ (i i' : B) (g : W), ω i' = -F16.CoxeterSystem.geometricRepresentation cs g (ω i) → H i' = H i

/-- **the rays `v(x, 0)` and `v(b, 0)` are not both tight** for any `L` in `Q_H`, for the fixed heights `H` -/
def NotBoth (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (H : B → ℝ) (x b : ℕ × B) : Prop :=
  ∀ L, Below cs χ ω H L → ¬ (L (ray cs χ ω x 0) = H x.2 ∧ L (ray cs χ ω b 0) = H b.2)

end Defs

/-- nothing is said on the other neighbours of `e (m+1)`. -/
def UNIT_FANDELTA3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →

      (∀ x b : ℕ × B, O1Pair cs χ ω x b 3 → Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0)) ∧
      -- the same in the words of the source: `i`, `j` joined by an edge with any label, `x = (t, i)`, `b = (t + 3, j)` places, `h ≥ 4` (that is `3 ≤ L - 3`)
      (∀ (t : ℕ) (i j : B), i ≠ j → M i j ≠ 2 → bit χ i = t % 2 → bit χ j = (t + 3) % 2 → 4 ≤ χ.order →
        O1Pair cs χ ω (t, i) (t + 3, j) 3 ∧ Excluded cs χ ω N (ray cs χ ω (t, i) 0) (ray cs χ ω (t + 3, j) 0)) ∧

      (∀ (e : ℕ → B) (k t : ℕ), FANRAD.Arm M e k → 1 ≤ k →
        (k ≤ t + 1 → bit χ (e k) = t % 2 →
          sn (ang χ) (k + 2) • ray cs χ ω (t, e k) 0 + sn (ang χ) (k + 1) • ray cs χ ω (t + 3, e (k + 1)) 0 =
              sn (ang χ) 2 • ray cs χ ω (t + 1 - k, e 1) (-1) + sn (ang χ) (k + 3) • rayA cs χ ω e (k - 1) (t + 1) 0 + Real.sin (ang χ) • ray cs χ ω (t + k + 2, e 2) 1 +
                sn (ang χ) k • rest cs χ ω (e (k + 1)) (e k) (t + 2) 0 ∧
            (4 * Real.cos (ang χ) ^ 2 - 1) • ray cs χ ω (t, e k) 0 + (2 * Real.cos (ang χ)) • ray cs χ ω (t + 3, e (k + 1)) 0 =
              (2 * Real.cos (ang χ)) • ray cs χ ω (t, e k) (-1) + ray cs χ ω (t + 3, e (k + 1)) 1 + rayA cs χ ω e (k - 1) (t + 1) 1 + rest cs χ ω (e (k + 1)) (e k) (t + 2) 0) ∧
        -- the mirror forms: `x = (t, k+1)`, `b = (t+3, k)`
        (k ≤ t → bit χ (e k) = (t + 1) % 2 →
          sn (ang χ) (k + 2) • ray cs χ ω (t + 3, e k) 0 + sn (ang χ) (k + 1) • ray cs χ ω (t, e (k + 1)) 0 =
              sn (ang χ) 2 • ray cs χ ω (t + k + 2, e 1) 1 + sn (ang χ) (k + 3) • rayA cs χ ω e (k - 1) (t + 2) 0 + Real.sin (ang χ) • ray cs χ ω (t + 1 - k, e 2) (-1) +
                sn (ang χ) k • rest cs χ ω (e (k + 1)) (e k) (t + 1) 0 ∧
            (4 * Real.cos (ang χ) ^ 2 - 1) • ray cs χ ω (t + 3, e k) 0 + (2 * Real.cos (ang χ)) • ray cs χ ω (t, e (k + 1)) 0 =
              (2 * Real.cos (ang χ)) • ray cs χ ω (t + 3, e k) 1 + ray cs χ ω (t, e (k + 1)) (-1) + rayA cs χ ω e (k - 1) (t + 2) (-1) + rest cs χ ω (e (k + 1)) (e k) (t + 1) 0)) ∧
      (3 ≤ Fintype.card B →

        (∀ (e : ℕ → B) (m k : ℕ), FANRAD.Arm M e m → 1 ≤ k → k + 1 ≤ m → 2 * k + 1 ≤ χ.order → ∀ H : B → ℝ, Heights cs ω H → (∀ a, 1 ≤ a → a ≤ k + 1 → (N *ᵥ H) (e a) ≤ 2 * H (e a)) →
          ∀ (t : ℕ) (i j : B), (i = e k ∧ j = e (k + 1)) ∨ (i = e (k + 1) ∧ j = e k) → bit χ i = t % 2 → NotBoth cs χ ω H (t, i) (t + 3, j)) ∧

        (∀ (e : ℕ → B) (m : ℕ) (q : B), FANRAD.Arm M e m → 1 ≤ m → q ≠ e m → FANRAD.Gm M (e (m + 1)) q ^ 2 = 2 → (∀ l, l ≠ e m → l ≠ q → FANRAD.Gm M (e (m + 1)) l = 0) → (∀ l, l ≠ e (m + 1) → FANRAD.Gm M q l = 0) →
          -- (a) the Coxeter number and the rows of `w` and of `q`
          χ.order = 2 * (m + 2) ∧
          (∀ H : B → ℝ, (N *ᵥ H) (e (m + 1)) = Real.cos (ang χ) * (H (e m) + Real.sqrt 2 * H q) + Real.sin (ang χ) * H (e 2) ∧
            (N *ᵥ H) q = Real.sqrt 2 * (Real.cos (ang χ) * H (e (m + 1)) + Real.sin (ang χ) * H (e 1))) ∧
          -- (b) the rows of the nodes `1, …, m` and one sum of the rows of `w` and `q` are enough
          ∀ H : B → ℝ, Heights cs ω H → (∀ a, 1 ≤ a → a ≤ m → (N *ᵥ H) (e a) ≤ 2 * H (e a)) →
            0 ≤ (2 * H (e (m + 1)) - (N *ᵥ H) (e (m + 1))) + 2 * Real.sqrt 2 * Real.sin (ang χ) ^ 2 * Real.cos (ang χ) * (2 * H q - (N *ᵥ H) q) →
            ∀ (t : ℕ) (i j : B), (i = e m ∧ j = e (m + 1)) ∨ (i = e (m + 1) ∧ j = e m) → bit χ i = t % 2 → NotBoth cs χ ω H (t, i) (t + 3, j)) ∧

        ∀ i j : B, 2 ≤ FANRAD.Gm M i j ^ 2 → ∀ P : Matrix B B ℝ, IsRowMatrix cs χ ω P → FANRAD.Gm M i j ^ 2 / 2 ≤ P i j * P j i ∧
          ∀ t : ℕ, bit χ i = t % 2 → Cert cs χ ω {0} (ray cs χ ω (t, i) 0) (ray cs χ ω (t + 3, j) 0))

end FANDELTA3

namespace FANDELTA3

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO FANROWCERT Matrix
open FANRAD (Gm Arm Lk Big Dg)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PDefs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the number `R_a = 2 s_(a+1) H_a - s_a H_(a+1) - s_(a+2) H_(a-1) - 2 s H_1` of a sequence of heights with `H_0 = 0` -/
noncomputable def Rn (θ : ℝ) (f : ℕ → ℝ) (a : ℕ) : ℝ := 2 * sn θ (a + 1) * f a - sn θ a * f (a + 1) - sn θ (a + 2) * f (a - 1) - 2 * Real.sin θ * f 1

/-- the number `Delta` of Corollary 2 -/
noncomputable def Dl (θ : ℝ) (f : ℕ → ℝ) (k : ℕ) (Y : ℝ) : ℝ :=
  sn θ (k + 2) * f k + sn θ (k + 1) * f (k + 1) - sn θ 2 * f 1 - sn θ (k + 3) * f (k - 1) - Real.sin θ * f 2 - sn θ k * Y

/-- the number `Lambda` of Corollary 2 -/
noncomputable def Lm (θ : ℝ) (f : ℕ → ℝ) (k : ℕ) (Y : ℝ) : ℝ :=
  (4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1) * f k + (2 * Real.cos θ - 1) * f (k + 1) - f (k - 1) - Y

/-- the number `E` of Section 4 -/
noncomputable def En (θ : ℝ) (f : ℕ → ℝ) (m : ℕ) (Y : ℝ) : ℝ :=
  2 * f (m + 1) - Real.cos θ * (f m + Y) - Real.sin θ * f 2 + 4 * Real.sin θ ^ 2 * Real.cos θ * (Y - Real.cos θ * f (m + 1) - Real.sin θ * f 1)

/-- the heights along the nodes `e 1, e 2, …`, with the value `0` at the index `0` -/
def hs (e : ℕ → B) (H : B → ℝ) (a : ℕ) : ℝ := if a = 0 then 0 else H (e a)

/-- the sum of `Γ_im H_m` over the nodes `m` other than `l` -/
noncomputable def restH (M : CoxeterMatrix B) (H : B → ℝ) (i l : B) : ℝ := ∑ m ∈ Finset.univ.erase l, Gm M i m * H m

end PDefs

section PartN
/-! ## Numbers: the sines `s_a = sin (a θ)` and the numbers `R_a` -/

variable {θ : ℝ}

theorem sn_zero : sn θ 0 = 0 := by simp [sn]

theorem sn_one : sn θ 1 = Real.sin θ := by simp [sn]

theorem sn_rec (a : ℕ) : sn θ (a + 2) = 2 * Real.cos θ * sn θ (a + 1) - sn θ a := by
  unfold sn; push_cast
  have h := Real.sin_add (((a : ℝ) + 1) * θ) θ
  have h' := Real.sin_sub (((a : ℝ) + 1) * θ) θ
  rw [show ((a : ℝ) + 1) * θ + θ = (a + 2) * θ by ring] at h
  rw [show ((a : ℝ) + 1) * θ - θ = a * θ by ring] at h'
  linarith

theorem sn_inv (a : ℕ) : sn θ (a + 1) ^ 2 + sn θ a ^ 2 - 2 * Real.cos θ * sn θ a * sn θ (a + 1) = Real.sin θ ^ 2 := by
  induction a with
  | zero => rw [sn_zero, zero_add, sn_one]; ring
  | succ a ih => rw [show a + 1 + 1 = a + 2 from rfl, sn_rec]; linear_combination ih

theorem sn_pos {n : ℕ} (h0 : 0 < θ) (hn : (n : ℝ) * θ < Real.pi) {a : ℕ} (h1 : 1 ≤ a) (ha : a ≤ n) : 0 < sn θ a := by
  have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
  have h2' : (a : ℝ) ≤ n := by exact_mod_cast ha
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) ((mul_le_mul_of_nonneg_right h2' h0.le).trans_lt hn)

/-- **Lemma 3 (a)**: the quotients `H_a / s_a` decrease -/
theorem ratio {k : ℕ} (hs : ∀ a, 1 ≤ a → a ≤ k + 1 → 0 < sn θ a) {f : ℕ → ℝ} (f0 : f 0 = 0) (fp : ∀ a, 1 ≤ a → a ≤ k → 0 < f a) (hR : ∀ a, 1 ≤ a → a + 1 ≤ k → 0 ≤ Rn θ f a) :
    ∀ a, 1 ≤ a → a ≤ k → Real.sin θ * f a ≤ sn θ a * f 1 ∧ sn θ (a - 1) * f a ≤ sn θ a * f (a - 1) := by
  intro a h1
  induction a, h1 using Nat.le_induction with
  | base => intro _; rw [Nat.sub_self, sn_one, sn_zero, f0]; constructor <;> simp
  | succ a h1 ih =>
    intro hk
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    obtain ⟨i1, i2⟩ := ih (by omega)
    have r := hR (n + 1) h1 hk
    unfold Rn at r
    rw [Nat.add_sub_cancel] at i2 r ⊢
    have s0 : 0 < Real.sin θ := by rw [← sn_one]; exact hs 1 le_rfl (by omega)
    have S1 := hs (n + 1) (by omega) (by omega)
    have S2 := hs (n + 2) (by omega) (by omega)
    have S3 := hs (n + 3) (by omega) (by omega)
    have F1 := fp (n + 1) h1 (by omega)
    have e1 := sn_rec (θ := θ) n
    have e2 := sn_rec (θ := θ) (n + 1)
    have e3 := sn_inv (θ := θ) (n + 1)
    simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl] at r e1 e2 e3 ⊢
    have key : sn θ (n + 1) * sn θ (n + 2) - sn θ n * sn θ (n + 3) = 2 * Real.cos θ * Real.sin θ ^ 2 := by
      rw [e2, ← e3]
      have e1' : sn θ n = 2 * Real.cos θ * sn θ (n + 1) - sn θ (n + 2) := by linarith
      rw [e1']; ring
    have c1 := Real.cos_le_one θ
    have t1 := mul_le_mul_of_nonneg_left i2 S3.le
    have t2 := mul_le_mul_of_nonneg_left i1 s0.le
    have t3 := mul_nonneg S1.le r
    have t4 : 0 ≤ 2 * Real.sin θ ^ 2 * (1 - Real.cos θ) * f (n + 1) := mul_nonneg (mul_nonneg (by positivity) (by linarith)) F1.le
    have A : sn θ (n + 1) * f (n + 2) ≤ sn θ (n + 2) * f (n + 1) := by
      refine le_of_mul_le_mul_left ?_ S1
      have k2 : (sn θ (n + 1) * sn θ (n + 2) - sn θ n * sn θ (n + 3)) * f (n + 1) = 2 * Real.cos θ * Real.sin θ ^ 2 * f (n + 1) := by rw [key]
      nlinarith
    refine ⟨?_, A⟩
    refine le_of_mul_le_mul_left ?_ S1
    have t5 := mul_le_mul_of_nonneg_left A s0.le
    have t6 := mul_le_mul_of_nonneg_left i1 S2.le
    linarith

/-- **Proposition P, the numbers**: the identity (3.2) and the bound (3.3) -/
theorem num_P {k : ℕ} (hk : 1 ≤ k) (h0 : 0 < θ) (hL : (2 * (k : ℝ) + 3) * θ ≤ Real.pi) {f : ℕ → ℝ} (f0 : f 0 = 0) (fp : ∀ a, 1 ≤ a → a ≤ k + 1 → 0 < f a)
    (hR : ∀ a, 1 ≤ a → a ≤ k + 1 → 0 ≤ Rn θ f a) (hD : Dl θ f k (f (k + 2)) ≤ 0) (hΛ : Lm θ f k (f (k + 2)) ≤ 0) : False := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a, 1 ≤ a → a ≤ k + 3 → 0 < sn θ a := fun a h1 h2 => sn_pos (n := k + 3) h0 (by push_cast; nlinarith) h1 h2
  have s0 : 0 < Real.sin θ := by rw [← sn_one]; exact hs 1 le_rfl (by omega)
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith⟩
  have c1 : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  have q := (ratio (k := k) (fun a h1 h2 => hs a h1 (by omega)) f0 (fun a h1 h2 => fp a h1 (by omega)) (fun a h1 h2 => hR a h1 (by omega)) k hk le_rfl).1
  have r1 := hR 1 le_rfl (by omega)
  have rk := hR k hk (by omega)
  have rk1 := hR (k + 1) (by omega) le_rfl
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have F1 := fp 1 le_rfl (by omega)
  have Fk := fp (n + 1) (by omega) (by omega)
  have S1 := hs (n + 1) (by omega) (by omega)
  have S2 := hs (n + 2) (by omega) (by omega)
  have S3 := hs (n + 3) (by omega) (by omega)
  have S4 := hs (n + 4) (by omega) (by omega)
  have e0 := sn_rec (θ := θ) n
  have e1 := sn_rec (θ := θ) (n + 1)
  have e2 := sn_rec (θ := θ) (n + 2)
  have e3 := sn_inv (θ := θ) (n + 2)
  have t2 := sn_rec (θ := θ) 0
  rw [zero_add, zero_add, sn_zero, sn_one, sub_zero] at t2
  have gap : sn θ n < sn θ (n + 3) := by
    have h := Real.sin_sub_sin (((n + 3 : ℕ) : ℝ) * θ) ((n : ℝ) * θ)
    push_cast at hL h
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 < Real.sin ((((n : ℝ) + 3) * θ - n * θ) / 2) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have h2 : 0 < Real.cos ((((n : ℝ) + 3) * θ + n * θ) / 2) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith⟩
    have h3 := mul_pos (mul_pos two_pos h1) h2
    unfold sn; push_cast; linarith
  unfold Dl at hD
  unfold Lm at hΛ
  unfold Rn at r1 rk rk1
  simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl, show n + 1 + 3 = n + 4 from rfl, show n + 1 + 1 + 1 = n + 3 from rfl, show n + 1 + 1 + 2 = n + 4 from rfl,
    show n + 2 + 1 = n + 3 from rfl, show n + 2 + 2 = n + 4 from rfl, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl, Nat.sub_self, f0, mul_zero, sub_zero, sn_one] at *
  obtain ⟨p, hp⟩ : ∃ p, p = sn θ (n + 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = sn θ (n + 3) := ⟨_, rfl⟩
  have e1' : sn θ (n + 1) = 2 * Real.cos θ * p - r := by rw [hp, hr]; linarith
  have e0' : sn θ n = 2 * Real.cos θ * (2 * Real.cos θ * p - r) - p := by rw [← e1', hp]; linarith
  rw [← hp, ← hr] at e2 e3
  rw [← hr, e0'] at gap
  rw [← hp, ← hr, e2, e1', t2] at hD
  rw [← hp, ← hr, e1'] at rk
  rw [← hp, ← hr, e2] at rk1
  rw [e1'] at q S1
  rw [← hp] at S2
  rw [← hr] at S3
  rw [e2] at S4
  rw [t2] at r1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Real.sin θ ^ 2 / (p + r) := ⟨_, rfl⟩
  have B : μ * (p + r) = Real.sin θ ^ 2 := by rw [hμ]; field_simp
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have u1 : 0 < Real.sin θ * f 1 - 2 * Real.cos θ * μ * f (n + 1) := by
    refine (mul_pos_iff_of_pos_left s0).1 ?_
    have v1 := mul_le_mul_of_nonneg_left q (show 0 ≤ 2 * Real.cos θ * μ by positivity)
    have v2 := mul_pos (mul_pos μ0 (sub_pos.2 gap)) F1
    have v3 : μ * (p + r) * f 1 = Real.sin θ ^ 2 * f 1 := by rw [B]
    linarith only [v1, v2, v3]
  have id : p * r * ((r * f (n + 1) + p * f (n + 2) - 2 * Real.cos θ * Real.sin θ * f 1 - (2 * Real.cos θ * r - p) * f n - Real.sin θ * f 2 - (2 * Real.cos θ * p - r) * f (n + 3)) +
        μ * ((4 * Real.cos θ ^ 2 - 2 * Real.cos θ - 1) * f (n + 1) + (2 * Real.cos θ - 1) * f (n + 2) - f n - f (n + 3))) =
      r * ((2 * Real.cos θ * p - r) + μ) * (2 * r * f (n + 2) - p * f (n + 3) - (2 * Real.cos θ * r - p) * f (n + 1) - 2 * Real.sin θ * f 1) +
        p * ((2 * Real.cos θ * r - p) + μ) * (2 * p * f (n + 1) - (2 * Real.cos θ * p - r) * f (n + 2) - r * f n - 2 * Real.sin θ * f 1) +
        p * r * (2 * (2 * Real.cos θ * Real.sin θ) * f 1 - Real.sin θ * f 2 - 2 * Real.sin θ * f 1) +
        2 * (1 - Real.cos θ) * p * r * (Real.sin θ * f 1 - 2 * Real.cos θ * μ * f (n + 1)) := by
    linear_combination (-2 * Real.sin θ * f 1 - 2 * (Real.cos θ * r - p) * f (n + 1) - 2 * (Real.cos θ * p - r) * f (n + 2)) * e3 +
      (2 * Real.sin θ * f 1 + 2 * (Real.cos θ * r - p) * f (n + 1) + 2 * (Real.cos θ * p - r) * f (n + 2)) * B
  have w1 := mul_nonneg (mul_nonneg S3.le (add_pos S1 μ0).le) rk1
  have w2 := mul_nonneg (mul_nonneg S2.le (add_pos S4 μ0).le) rk
  have w3 := mul_nonneg (mul_pos S2 S3).le r1
  have w4 : 0 < 2 * (1 - Real.cos θ) * p * r * (Real.sin θ * f 1 - 2 * Real.cos θ * μ * f (n + 1)) := by
    have : 0 < 1 - Real.cos θ := by linarith
    positivity
  have w5 := mul_nonpos_of_nonneg_of_nonpos (mul_pos S2 S3).le (add_nonpos hD (mul_nonpos_of_nonneg_of_nonpos μ0.le hΛ))
  linarith

/-- **Lemma 3 (b)**: the numbers `y_a` have `R_a = 0` -/
theorem Rn_bd (θ : ℝ) {a : ℕ} (h : 1 ≤ a) : Rn θ (VIII93U.bd θ) a = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  unfold Rn sn
  rw [Nat.add_sub_cancel, FANRAD.bd_eq, FANRAD.bd_eq, FANRAD.bd_eq, FANRAD.bd_one']
  push_cast
  have s1 : ∀ x : ℝ, Real.sin ((x + 1) * θ) = Real.sin (x * θ) * Real.cos θ + Real.cos (x * θ) * Real.sin θ := fun x => by rw [← Real.sin_add]; congr 1; ring
  have k1 : ∀ x : ℝ, Real.cos ((x + 1) * θ) = Real.cos (x * θ) * Real.cos θ - Real.sin (x * θ) * Real.sin θ := fun x => by rw [← Real.cos_add]; congr 1; ring
  rw [show ((n : ℝ) + 1 + 2) = n + 1 + 1 + 1 by ring]
  simp only [s1, k1]
  have P1 := Real.sin_sq_add_cos_sq θ
  have P2 := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
  generalize Real.sin θ = s at *
  generalize Real.cos θ = c at *
  generalize Real.sin ((n : ℝ) * θ) = S at *
  generalize Real.cos ((n : ℝ) * θ) = K at *
  linear_combination (2 * c * (2 * K ^ 2 * c + K ^ 2 * s ^ 2 + 2 * K ^ 2 + 2 * S ^ 2 * c + S ^ 2 * s ^ 2 + 2 * S ^ 2 - 2 * c - 2)) * P1 + (-4 * c * (c - 1) * (c + 1) ^ 2) * P2

/-- **Lemma 3 (c)**: the least quotient `H_a / y_a` is at the last index -/
theorem least {m : ℕ} (hs : ∀ a, 1 ≤ a → a ≤ m + 2 → 0 < sn θ a) {f y : ℕ → ℝ} (f0 : f 0 = 0) (y0 : y 0 = 0) (yp : ∀ a, 1 ≤ a → a ≤ m + 1 → 0 < y a)
    (hf : ∀ a, 1 ≤ a → a ≤ m → 0 ≤ Rn θ f a) (hy : ∀ a, 1 ≤ a → a ≤ m → Rn θ y a = 0) : ∀ a, 1 ≤ a → a ≤ m + 1 → f (m + 1) / y (m + 1) ≤ f a / y a := by
  classical
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (m + 1)) (fun a => f a / y a) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image ((Finset.Icc 1 (m + 1)).filter fun a => f a / y a ≤ f b / y b) id ⟨b, Finset.mem_filter.2 ⟨hb, le_rfl⟩⟩
  obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ha1
  have low : ∀ l, 1 ≤ l → l ≤ m + 1 → f a / y a ≤ f l / y l := fun l h3 h4 => ha2.trans (hmin l (Finset.mem_Icc.2 ⟨h3, h4⟩))
  rcases Nat.lt_or_ge m a with h3 | h3
  · obtain rfl : a = m + 1 := by omega
    exact low
  exfalso
  obtain ⟨M, hM⟩ : ∃ M, M = f a / y a := ⟨_, rfl⟩
  have ea : f a = M * y a := by rw [hM, div_mul_cancel₀ _ (yp a h1 h2).ne']
  have le : ∀ l, l ≤ m + 1 → M * y l ≤ f l := fun l h4 => by
    rcases Nat.eq_zero_or_pos l with h5 | h5
    · rw [h5, f0, y0, mul_zero]
    · rw [hM, ← le_div_iff₀ (yp l h5 h4)]; exact low l h5 h4
  have lt : M * y (a + 1) < f (a + 1) := by
    rw [hM, ← lt_div_iff₀ (yp (a + 1) (by omega) (by omega))]
    by_contra h4
    have h5 := hmax (a + 1) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, (not_lt.1 h4).trans ha2⟩)
    simp only [id] at h5; omega
  have r1 := hf a h1 h3
  have r2 := hy a h1 h3
  have q1 := mul_pos (hs a h1 (by omega)) (sub_pos.2 lt)
  have q2 := mul_nonneg (hs (a + 2) (by omega) (by omega)).le (sub_nonneg.2 (le (a - 1) (by omega)))
  have q3 := mul_nonneg (hs 1 le_rfl (by omega)).le (sub_nonneg.2 (le 1 (by omega)))
  rw [sn_one] at q3
  unfold Rn at r1 r2
  rw [ea] at r1
  have r3 : M * (2 * sn θ (a + 1) * y a - sn θ a * y (a + 1) - sn θ (a + 2) * y (a - 1) - 2 * Real.sin θ * y 1) = 0 := by rw [r2, mul_zero]
  nlinarith

/-- **Proposition B, the numbers**: the identity (4.2) and the value (4.3) -/
theorem num_B {m : ℕ} (hm : 1 ≤ m) (h0 : 0 < θ) (hL : ((m : ℝ) + 3) * θ = Real.pi / 2) {f : ℕ → ℝ} {Y : ℝ} (f0 : f 0 = 0) (fp : ∀ a, 1 ≤ a → a ≤ m + 1 → 0 < f a)
    (hR : ∀ a, 1 ≤ a → a ≤ m → 0 ≤ Rn θ f a) (hE : 0 ≤ En θ f m Y) (hD : Dl θ f m Y ≤ 0) : False := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hs : ∀ a, 1 ≤ a → a ≤ m + 3 → 0 < sn θ a := fun a h1 h2 => sn_pos (n := m + 3) h0 (by push_cast; linarith) h1 h2
  have s0 : 0 < Real.sin θ := by rw [← sn_one]; exact hs 1 le_rfl (by omega)
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩
  have c1 := Real.cos_le_one θ
  have P1 := Real.sin_sq_add_cos_sq θ
  -- the values of the sines
  have z3 : sn θ (m + 3) = 1 := by unfold sn; push_cast; rw [hL, Real.sin_pi_div_two]
  have z2 : sn θ (m + 2) = Real.cos θ := by unfold sn; push_cast; rw [show ((m : ℝ) + 2) * θ = Real.pi / 2 - θ by rw [← hL]; ring, Real.sin_pi_div_two_sub]
  have z1 : sn θ (m + 1) = 2 * Real.cos θ ^ 2 - 1 := by have := sn_rec (θ := θ) (m + 1); rw [show m + 1 + 2 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl, z3, z2] at this; linarith
  have z0 : sn θ m = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by have := sn_rec (θ := θ) m; rw [z2, z1] at this; linarith
  have k1 : Real.cos (((m : ℝ) + 1) * θ) = 2 * Real.sin θ * Real.cos θ := by rw [show ((m : ℝ) + 1) * θ = Real.pi / 2 - 2 * θ by rw [← hL]; ring, Real.cos_pi_div_two_sub, Real.sin_two_mul]
  have k2 : Real.cos (((m : ℝ) + 1 + 1) * θ) = Real.sin θ := by rw [show ((m : ℝ) + 1 + 1) * θ = Real.pi / 2 - θ by rw [← hL]; ring, Real.cos_pi_div_two_sub]
  have t2 := sn_rec (θ := θ) 0
  rw [zero_add, zero_add, sn_zero, sn_one, sub_zero] at t2
  have S1 := hs (m + 1) (by omega) (by omega)
  -- the comparison with the numbers `y_a`
  have hθ : (((2 * m + 4 : ℕ) : ℝ) + 2) * θ = Real.pi := by push_cast; linarith
  have yp : ∀ a, 1 ≤ a → a ≤ m + 1 → 0 < VIII93U.bd θ a := fun a h1 h2 => FANRAD.bd_pos hθ h1 (by omega)
  have L := least (θ := θ) (m := m) (fun a h1 h2 => hs a h1 (by omega)) f0 (VIII93U.bd_zero θ) yp hR (fun a h1 _ => Rn_bd θ h1)
  obtain ⟨M, hM⟩ : ∃ M, M = f (m + 1) / VIII93U.bd θ (m + 1) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact div_pos (fp _ (by omega) le_rfl) (yp _ (by omega) le_rfl)
  have ew : f (m + 1) = M * VIII93U.bd θ (m + 1) := by rw [hM, div_mul_cancel₀ _ (yp (m + 1) (by omega) le_rfl).ne']
  have l1 : M * VIII93U.bd θ 1 ≤ f 1 := by rw [hM, ← le_div_iff₀ (yp 1 le_rfl (by omega))]; exact L 1 le_rfl (by omega)
  have lm : M * VIII93U.bd θ m ≤ f m := by rw [hM, ← le_div_iff₀ (yp m hm (by omega))]; exact L m hm (by omega)
  have b1 := FANRAD.bd_one' θ
  have bm : VIII93U.bd θ m = (1 + 2 * Real.cos θ) * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) + m * Real.sin θ * (2 * Real.sin θ * Real.cos θ) := by
    have z0' := z0
    unfold sn at z0'
    rw [FANRAD.bd_eq, k1, z0']
  have bw : VIII93U.bd θ (m + 1) = (1 + 2 * Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) + (m + 1) * Real.sin θ * Real.sin θ := by
    have z1' := z1
    unfold sn at z1'
    push_cast at z1'
    rw [FANRAD.bd_eq]; push_cast; rw [k2, z1']
  have Φy : Real.sin θ * (1 + 2 * Real.cos θ ^ 2) * VIII93U.bd θ 1 + VIII93U.bd θ m - Real.cos θ * (3 - 2 * Real.cos θ ^ 2) * VIII93U.bd θ (m + 1) =
      Real.sin θ ^ 2 * Real.cos θ * (2 * Real.cos θ ^ 2 - 1) * (m + 1 - 2 * Real.cos θ) := by
    rw [b1, bm, bw]
    linear_combination (4 * Real.cos θ ^ 3 * (2 * Real.cos θ + 1)) * P1
  have c2 : Real.cos θ < 1 := by nlinarith
  have Φ0 : 0 < Real.sin θ * (1 + 2 * Real.cos θ ^ 2) * f 1 + f m - Real.cos θ * (3 - 2 * Real.cos θ ^ 2) * f (m + 1) := by
    have v1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ Real.sin θ * (1 + 2 * Real.cos θ ^ 2) by positivity)
    have v2 : 0 < M * (Real.sin θ ^ 2 * Real.cos θ * (2 * Real.cos θ ^ 2 - 1) * (m + 1 - 2 * Real.cos θ)) := by
      rw [z1] at S1
      have : 0 < (m : ℝ) + 1 - 2 * Real.cos θ := by linarith
      positivity
    rw [← Φy] at v2
    rw [ew]
    linarith
  -- the identity (4.2)
  have rm := hR m hm le_rfl
  unfold Rn at rm
  unfold Dl at hD
  unfold En at hE
  rw [z0, z1, z2] at rm
  rw [z0, z1, z2, z3, t2] at hD
  have id : Real.cos θ * (Real.cos θ * f m + (2 * Real.cos θ ^ 2 - 1) * f (m + 1) - 2 * Real.cos θ * Real.sin θ * f 1 - 1 * f (m - 1) - Real.sin θ * f 2 - (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) * Y) =
      Real.cos θ * (2 * f (m + 1) - Real.cos θ * (f m + Y) - Real.sin θ * f 2 + 4 * Real.sin θ ^ 2 * Real.cos θ * (Y - Real.cos θ * f (m + 1) - Real.sin θ * f 1)) +
        (2 * (2 * Real.cos θ ^ 2 - 1) * f m - (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) * f (m + 1) - Real.cos θ * f (m - 1) - 2 * Real.sin θ * f 1) +
        2 * Real.sin θ ^ 2 * (Real.sin θ * (1 + 2 * Real.cos θ ^ 2) * f 1 + f m - Real.cos θ * (3 - 2 * Real.cos θ ^ 2) * f (m + 1)) := by
    linear_combination (-2 * (f 1 * Real.sin θ + f m - 3 * f (m + 1) * Real.cos θ + 2 * Y * Real.cos θ ^ 2)) * P1
  have w1 := mul_nonpos_of_nonneg_of_nonpos c0.le hD
  have w2 := mul_nonneg c0.le hE
  have w3 := mul_pos (show 0 < 2 * Real.sin θ ^ 2 by positivity) Φ0
  linarith

end PartN

section PartV
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The relations (R) and (T) for a simple edge -/

theorem hs_zero (e : ℕ → B) (H : B → ℝ) : hs e H 0 = 0 := by unfold hs; rw [if_pos rfl]

theorem hs_pos (e : ℕ → B) (H : B → ℝ) {a : ℕ} (h : 1 ≤ a) : hs e H a = H (e a) := by unfold hs; rw [if_neg (by omega)]

/-- `s_(p+r) ζ^x = s_p ζ^(x+r) + s_r ζ^(x-p)`, the real and the imaginary part -/
theorem tr (p r x : ℝ) : Real.sin (p + r) * Real.cos x = Real.sin p * Real.cos (x + r) + Real.sin r * Real.cos (x - p) ∧
    Real.sin (p + r) * Real.sin x = Real.sin p * Real.sin (x + r) + Real.sin r * Real.sin (x - p) := by
  have h1 := Real.sin_sq_add_cos_sq r
  have h2 := Real.sin_sq_add_cos_sq p
  constructor
  · rw [Real.sin_add, Real.cos_add, Real.cos_sub]; ring
  · rw [Real.sin_add, Real.sin_add, Real.sin_sub]; ring

/-- the relation (R) for the vectors `x = p + α`, `b = p + β` -/
theorem relR (T : ℤ) (k : ℕ) (p α β : B →₀ ℝ) :
    sn (ang χ) (k + 2) • zL χ T (p + α) + sn (ang χ) (k + 1) • zL χ (T + 3) (p + β) =
      sn (ang χ) 2 • zL χ (T - k) α + sn (ang χ) (k + 3) • zL χ (T + 1) p + Real.sin (ang χ) • zL χ (T + k + 3) β + sn (ang χ) k • zL χ (T + 2) (p + α + β) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ang χ := ⟨_, rfl⟩
  simp only [zL_apply, ← hθ]
  unfold sn
  push_cast
  obtain ⟨a1, b1⟩ := tr (2 * θ) ((k : ℝ) * θ) ((T : ℝ) * θ + 2 * θ)
  obtain ⟨a1, b1⟩ := tr ((k : ℝ) * θ) (2 * θ) ((T : ℝ) * θ)
  obtain ⟨a2, b2⟩ := tr θ ((k : ℝ) * θ) (((T : ℝ) + 3) * θ)
  obtain ⟨a3, b3⟩ := tr θ (((k : ℝ) + 2) * θ) (((T : ℝ) + 1) * θ)
  rw [show (k : ℝ) * θ + 2 * θ = (k + 2) * θ by ring, show (T : ℝ) * θ + 2 * θ = (T + 2) * θ by ring, show (T : ℝ) * θ - k * θ = (T - k) * θ by ring] at a1 b1
  rw [show θ + (k : ℝ) * θ = (k + 1) * θ by ring, show ((T : ℝ) + 3) * θ + k * θ = (T + k + 3) * θ by ring, show ((T : ℝ) + 3) * θ - θ = (T + 2) * θ by ring] at a2 b2
  rw [show θ + ((k : ℝ) + 2) * θ = (k + 3) * θ by ring, show ((T : ℝ) + 1) * θ + (k + 2) * θ = (T + k + 3) * θ by ring, show ((T : ℝ) + 1) * θ - θ = T * θ by ring] at a3 b3
  refine Prod.ext ?_ ?_
  · show _ • _ • (p + α) + _ • _ • (p + β) = _ • _ • α + _ • _ • p + _ • _ • β + _ • _ • (p + α + β)
    linear_combination (norm := module) a1 • α + a2 • β + (a2 - a3) • p
  · show _ • _ • (p + α) + _ • _ • (p + β) = _ • _ • α + _ • _ • p + _ • _ • β + _ • _ • (p + α + β)
    linear_combination (norm := module) b1 • α + b2 • β + (b2 - b3) • p

/-- the mirror form of (R) -/
theorem relR' (T : ℤ) (k : ℕ) (p α β : B →₀ ℝ) :
    sn (ang χ) (k + 2) • zL χ (T + 3) (p + α) + sn (ang χ) (k + 1) • zL χ T (p + β) =
      sn (ang χ) 2 • zL χ (T + k + 3) α + sn (ang χ) (k + 3) • zL χ (T + 2) p + Real.sin (ang χ) • zL χ (T - k) β + sn (ang χ) k • zL χ (T + 1) (p + α + β) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ang χ := ⟨_, rfl⟩
  simp only [zL_apply, ← hθ]
  unfold sn
  push_cast
  obtain ⟨a1, b1⟩ := tr (2 * θ) ((k : ℝ) * θ) (((T : ℝ) + 3) * θ)
  obtain ⟨a2, b2⟩ := tr ((k : ℝ) * θ) θ ((T : ℝ) * θ)
  obtain ⟨a3, b3⟩ := tr (((k : ℝ) + 2) * θ) θ (((T : ℝ) + 2) * θ)
  rw [show 2 * θ + (k : ℝ) * θ = (k + 2) * θ by ring, show ((T : ℝ) + 3) * θ + k * θ = (T + k + 3) * θ by ring, show ((T : ℝ) + 3) * θ - 2 * θ = (T + 1) * θ by ring] at a1 b1
  rw [show (k : ℝ) * θ + θ = (k + 1) * θ by ring, show (T : ℝ) * θ + θ = (T + 1) * θ by ring, show (T : ℝ) * θ - k * θ = (T - k) * θ by ring] at a2 b2
  rw [show ((k : ℝ) + 2) * θ + θ = (k + 3) * θ by ring, show ((T : ℝ) + 2) * θ + θ = (T + 3) * θ by ring, show ((T : ℝ) + 2) * θ - (k + 2) * θ = (T - k) * θ by ring] at a3 b3
  refine Prod.ext ?_ ?_
  · show _ • _ • (p + α) + _ • _ • (p + β) = _ • _ • α + _ • _ • p + _ • _ • β + _ • _ • (p + α + β)
    linear_combination (norm := module) a1 • α + a2 • β + (a2 - a3) • p
  · show _ • _ • (p + α) + _ • _ • (p + β) = _ • _ • α + _ • _ • p + _ • _ • β + _ • _ • (p + α + β)
    linear_combination (norm := module) b1 • α + b2 • β + (b2 - b3) • p

/-- the relation (T) for the vectors `x`, `b`, `p + S = x + b`, and its mirror form -/
theorem relT (T : ℤ) (x b p : B →₀ ℝ) :
    ((4 * Real.cos (ang χ) ^ 2 - 1) • zL χ T x + (2 * Real.cos (ang χ)) • zL χ (T + 3) b =
      (2 * Real.cos (ang χ)) • zL χ (T - 1) x + zL χ (T + 4) b + zL χ (T + 2) p + zL χ (T + 2) (x + b - p)) ∧
    ((4 * Real.cos (ang χ) ^ 2 - 1) • zL χ (T + 3) x + (2 * Real.cos (ang χ)) • zL χ T b =
      (2 * Real.cos (ang χ)) • zL χ (T + 4) x + zL χ (T - 1) b + zL χ (T + 1) p + zL χ (T + 1) (x + b - p)) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ang χ := ⟨_, rfl⟩
  simp only [zL_apply, ← hθ]
  push_cast
  have C : ∀ y : ℝ, Real.cos (y * θ + θ) + Real.cos (y * θ - θ) = 2 * Real.cos θ * Real.cos (y * θ) := fun y => by rw [Real.cos_add, Real.cos_sub]; ring
  have S : ∀ y : ℝ, Real.sin (y * θ + θ) + Real.sin (y * θ - θ) = 2 * Real.cos θ * Real.sin (y * θ) := fun y => by rw [Real.sin_add, Real.sin_sub]; ring
  have e1 : ∀ y : ℝ, y * θ + θ = (y + 1) * θ := fun y => by ring
  have e2 : ∀ y : ℝ, y * θ - θ = (y - 1) * θ := fun y => by ring
  simp only [e1, e2] at C S
  have c0 := C T; have c1 := C (T + 1); have c2 := C (T + 2); have c3 := C (T + 3)
  have s0 := S T; have s1 := S (T + 1); have s2 := S (T + 2); have s3 := S (T + 3)
  rw [show (T : ℝ) + 1 + 1 = T + 2 by ring, show (T : ℝ) + 1 - 1 = T by ring] at c1 s1
  rw [show (T : ℝ) + 2 + 1 = T + 3 by ring, show (T : ℝ) + 2 - 1 = T + 1 by ring] at c2 s2
  rw [show (T : ℝ) + 3 + 1 = T + 4 by ring, show (T : ℝ) + 3 - 1 = T + 2 by ring] at c3 s3
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · show _ • _ • x + _ • _ • b = _ • _ • x + _ • b + _ • p + _ • (x + b - p)
    linear_combination (norm := module) (-(2 * Real.cos θ) * c0 - c1) • x - c3 • b
  · show _ • _ • x + _ • _ • b = _ • _ • x + _ • b + _ • p + _ • (x + b - p)
    linear_combination (norm := module) (-(2 * Real.cos θ) * s0 - s1) • x - s3 • b
  · show _ • _ • x + _ • _ • b = _ • _ • x + _ • b + _ • p + _ • (x + b - p)
    linear_combination (norm := module) (-(2 * Real.cos θ) * c3 - c2) • x - c0 • b
  · show _ • _ • x + _ • _ • b = _ • _ • x + _ • b + _ • p + _ • (x + b - p)
    linear_combination (norm := module) (-(2 * Real.cos θ) * s3 - s2) • x - s0 • b

variable {e : ℕ → B} {k : ℕ}

theorem Gm_lt (cs : CoxeterSystem M W) (i j : B) : Gm M i j < 2 := by
  unfold FANRAD.Gm; rw [F9.Plane.cosMatrix_apply]
  by_cases h : i = j
  · rw [if_pos h]; norm_num
  · rw [if_neg h]
    have h1 := F16.Glue.coxeterMatrix_ne_zero cs i j
    have h2 : (1 : ℝ) ≤ M i j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
    have h3 : 0 < Real.pi / M i j := div_pos Real.pi_pos (by linarith)
    have h4 : Real.pi / M i j ≤ Real.pi := div_le_self Real.pi_pos.le h2
    have h5 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h4 h3
    rw [Real.cos_zero] at h5; linarith

theorem arm_one (cs : CoxeterSystem M W) {m : ℕ} (A : Arm M e m) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m) : Gm M (e k) (e (k + 1)) = 1 ∧ ¬ (2 ≤ k ∧ e (k + 1) = e (k - 1)) := by
  have h2 := A k h1 hk (e (k + 1))
  have h3 := Gm_lt cs (e k) (e (k + 1))
  rw [if_pos rfl] at h2
  by_cases h : 2 ≤ k ∧ e (k + 1) = e (k - 1)
  · rw [if_pos h] at h2; rw [h2] at h3; norm_num at h3
  · rw [if_neg h, add_zero] at h2; exact ⟨h2, h⟩

/-- an arm may be cut -/
theorem cut {m : ℕ} (A : Arm M e m) {k : ℕ} (hk : k ≤ m) : Arm M e k := fun a h1 h2 => A a h1 (h2.trans hk)

include hω in
/-- the vectors at the edge `{k, k+1}`: `l_(t,k) = p + α`, `l_(t+3,k+1) = p + β` and the vector of the other neighbours of the node `k + 1` is `p + α + β` -/
theorem edge_vec (A : Arm M e k) (h1 : 1 ≤ k) {t : ℕ} (hk : k ≤ t + 1) (hi : bit χ (e k) = t % 2) :
    lv cs χ ω (t, e k) = Lk χ ω e (k - 1) (t + 1) + lv cs χ ω (t + 1 - k, e 1) ∧
      lv cs χ ω (t + 3, e (k + 1)) = Lk χ ω e (k - 1) (t + 1) + lv cs χ ω (t + k + 2, e 2) ∧
      ∑ j ∈ Finset.univ.erase (e k), Gm M (e (k + 1)) j • lv cs χ ω (t + 2, j) = Lk χ ω e (k - 1) (t + 1) + lv cs χ ω (t + 1 - k, e 1) + lv cs χ ω (t + k + 2, e 2) := by
  have b0 := A.bits χ k h1 (by omega)
  have b1 := A.bits χ (k + 1) (by omega) le_rfl
  have b2 := bit_le χ (e 1)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have i1 := A.I (χ := χ) hω n (by omega) (t + 1 - (n + 1)) (by omega)
  rw [show t + 1 - (n + 1) + n = t by omega, FANRAD.Lk_pos (by omega)] at i1
  have i2 := A.II (χ := χ) hω (n + 1) le_rfl (t + 2) (by omega)
  have i3 := A.II (χ := χ) hω n (by omega) (t + 1) (by omega)
  rw [show t + 1 + 1 = t + 2 from rfl] at i3
  rw [show t + 2 + 1 = t + 3 from rfl, FANRAD.Lk_pos (k := n + 1 + 1) (by omega)] at i2
  have w1 := A.wave (χ := χ) hω (k := 1) le_rfl (by omega) (s := t + 2 + n) (by omega)
  rw [FANRAD.Lk_pos le_rfl, FANRAD.Lk_pos le_rfl, FANRAD.Lk_pos (by omega), show Lk χ ω e (1 - 1) (t + 2 + n + 1) = 0 by unfold FANRAD.Lk; rw [if_pos rfl], add_zero] at w1
  have wk := A.wave (χ := χ) hω (k := n + 1) (by omega) le_rfl hi
  rw [Nat.add_sub_cancel, FANRAD.Lk_pos (k := n + 1) (by omega) t, FANRAD.Lk_pos (k := n + 1) (by omega) (t + 2), FANRAD.Lk_pos (k := n + 1 + 1) (by omega)] at wk
  have wn := FANRAD.wave hω (cs := cs) (χ := χ) (s := t + 1) (i := e (n + 1 + 1)) (by omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e (n + 1))), FANRAD.Gm_symm, (arm_one cs A (by omega) le_rfl).1, one_smul, show t + 1 + 2 = t + 3 from rfl, show t + 1 + 1 = t + 2 from rfl] at wn
  have hx : lv cs χ ω (t, e (n + 1)) = Lk χ ω e n (t + 1) + lv cs χ ω (t + 1 - (n + 1), e 1) := by rw [← i1]; abel
  have hb : lv cs χ ω (t + 3, e (n + 1 + 1)) = Lk χ ω e n (t + 1) + lv cs χ ω (t + (n + 1) + 2, e 2) := by
    rw [show t + (n + 1) + 2 = t + 2 + n + 1 by omega, show e 2 = e (1 + 1) from rfl, ← w1, show t + 2 + n + 2 = t + 3 + (n + 1) by omega, ← i2, ← i3]; abel
  refine ⟨hx, hb, ?_⟩
  have e1 : ∑ j ∈ Finset.univ.erase (e (n + 1)), Gm M (e (n + 1 + 1)) j • lv cs χ ω (t + 2, j) = lv cs χ ω (t, e (n + 1)) + lv cs χ ω (t + 3, e (n + 1 + 1)) - Lk χ ω e n (t + 1) := by
    have := eq_sub_of_add_eq' wn.symm
    rw [this]
    have w2 := eq_sub_of_add_eq' wk
    rw [w2]; abel
  rw [e1, hx, hb]; abel

include hω in
/-- the mirror form: `l_(t+3,k) = p + α`, `l_(t,k+1) = p + β` -/
theorem edge_vec' (A : Arm M e k) (h1 : 1 ≤ k) {t : ℕ} (hk : k ≤ t) (hi : bit χ (e k) = (t + 1) % 2) :
    lv cs χ ω (t + 3, e k) = Lk χ ω e (k - 1) (t + 2) + lv cs χ ω (t + k + 2, e 1) ∧
      lv cs χ ω (t, e (k + 1)) = Lk χ ω e (k - 1) (t + 2) + lv cs χ ω (t + 1 - k, e 2) ∧
      ∑ j ∈ Finset.univ.erase (e k), Gm M (e (k + 1)) j • lv cs χ ω (t + 1, j) = Lk χ ω e (k - 1) (t + 2) + lv cs χ ω (t + k + 2, e 1) + lv cs χ ω (t + 1 - k, e 2) := by
  have b0 := A.bits χ k h1 (by omega)
  have b1 := A.bits χ (k + 1) (by omega) le_rfl
  have b2 := bit_le χ (e 1)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have i1 := A.II (χ := χ) hω n (by omega) (t + 2) (by omega)
  rw [show t + 2 + 1 = t + 3 from rfl, FANRAD.Lk_pos (k := n + 1) (by omega)] at i1
  have i2 := A.I (χ := χ) hω (n + 1) le_rfl (t - (n + 1)) (by omega)
  rw [show t - (n + 1) + (n + 1) = t by omega, FANRAD.Lk_pos (k := n + 1 + 1) (by omega)] at i2
  have i3 := A.I (χ := χ) hω n (by omega) (t - (n + 1) + 2) (by omega)
  rw [show t - (n + 1) + 2 + n = t + 1 by omega] at i3
  have w1 := A.wave (χ := χ) hω (k := 1) le_rfl (by omega) (s := t - (n + 1)) (by omega)
  rw [FANRAD.Lk_pos le_rfl, FANRAD.Lk_pos le_rfl, FANRAD.Lk_pos (by omega), show Lk χ ω e (1 - 1) (t - (n + 1) + 1) = 0 by unfold FANRAD.Lk; rw [if_pos rfl], add_zero] at w1
  have wk := A.wave (χ := χ) hω (k := n + 1) (by omega) le_rfl hi
  rw [Nat.add_sub_cancel, FANRAD.Lk_pos (k := n + 1) (by omega) (t + 1), FANRAD.Lk_pos (k := n + 1) (by omega) (t + 1 + 2), FANRAD.Lk_pos (k := n + 1 + 1) (by omega), show t + 1 + 2 = t + 3 from rfl, show t + 1 + 1 = t + 2 from rfl] at wk
  have wn := FANRAD.wave hω (cs := cs) (χ := χ) (s := t) (i := e (n + 1 + 1)) (by omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e (n + 1))), FANRAD.Gm_symm, (arm_one cs A (by omega) le_rfl).1, one_smul] at wn
  have hx : lv cs χ ω (t + 3, e (n + 1)) = Lk χ ω e n (t + 2) + lv cs χ ω (t + (n + 1) + 2, e 1) := by rw [show t + (n + 1) + 2 = t + 3 + n by omega, ← i1]; abel
  have hb : lv cs χ ω (t, e (n + 1 + 1)) = Lk χ ω e n (t + 2) + lv cs χ ω (t + 1 - (n + 1), e 2) := by
    rw [show t + 1 - (n + 1) = t - (n + 1) + 1 by omega, show e 2 = e (1 + 1) from rfl, ← w1, ← i2, ← i3]; abel
  refine ⟨hx, hb, ?_⟩
  have e1 : ∑ j ∈ Finset.univ.erase (e (n + 1)), Gm M (e (n + 1 + 1)) j • lv cs χ ω (t + 1, j) = lv cs χ ω (t + 3, e (n + 1)) + lv cs χ ω (t, e (n + 1 + 1)) - Lk χ ω e n (t + 2) := by
    have := eq_sub_of_add_eq' wn.symm
    rw [this]
    have w2 := eq_sub_of_add_eq wk
    rw [w2]; abel
  rw [e1, hx, hb]; abel

theorem rayA_Lk (e : ℕ → B) (k q : ℕ) (r : ℤ) : rayA cs χ ω e k q r = zL χ ((q : ℤ) + r) (Lk χ ω e k q) := by
  unfold rayA FANRAD.Lk ray
  split_ifs <;> simp

theorem rest_lv (i l : B) (q : ℕ) (r : ℤ) : rest cs χ ω i l q r = zL χ ((q : ℤ) + r) (∑ j ∈ Finset.univ.erase l, Gm M i j • lv cs χ ω (q, j)) := by
  unfold rest ray; simp only [map_sum, map_smul]

include hω in
/-- **Lemma 1**: the relations (R) and (T), for `x = (t, k)`, `b = (t+3, k+1)` -/
theorem lemma1 (A : Arm M e k) (h1 : 1 ≤ k) {t : ℕ} (hk : k ≤ t + 1) (hi : bit χ (e k) = t % 2) :
    (sn (ang χ) (k + 2) • ray cs χ ω (t, e k) 0 + sn (ang χ) (k + 1) • ray cs χ ω (t + 3, e (k + 1)) 0 =
      sn (ang χ) 2 • ray cs χ ω (t + 1 - k, e 1) (-1) + sn (ang χ) (k + 3) • rayA cs χ ω e (k - 1) (t + 1) 0 + Real.sin (ang χ) • ray cs χ ω (t + k + 2, e 2) 1 +
        sn (ang χ) k • rest cs χ ω (e (k + 1)) (e k) (t + 2) 0) ∧
    ((4 * Real.cos (ang χ) ^ 2 - 1) • ray cs χ ω (t, e k) 0 + (2 * Real.cos (ang χ)) • ray cs χ ω (t + 3, e (k + 1)) 0 =
      (2 * Real.cos (ang χ)) • ray cs χ ω (t, e k) (-1) + ray cs χ ω (t + 3, e (k + 1)) 1 + rayA cs χ ω e (k - 1) (t + 1) 1 + rest cs χ ω (e (k + 1)) (e k) (t + 2) 0) := by
  obtain ⟨v1, v2, v3⟩ := edge_vec (cs := cs) (χ := χ) hω A h1 hk hi
  have c : ((t + 1 - k : ℕ) : ℤ) = t + 1 - k := by omega
  rw [rayA_Lk, rayA_Lk, rest_lv, v3]
  unfold ray
  simp only [v1, v2]
  constructor
  · have := relR (χ := χ) (t : ℤ) k (Lk χ ω e (k - 1) (t + 1)) (lv cs χ ω (t + 1 - k, e 1)) (lv cs χ ω (t + k + 2, e 2))
    rw [c]; push_cast
    rw [show (t : ℤ) + 0 = t by ring, show (t : ℤ) + 3 + 0 = t + 3 by ring, show (t : ℤ) + 1 - k + -1 = t - k by ring, show (t : ℤ) + 1 + 0 = t + 1 by ring, show (t : ℤ) + k + 2 + 1 = t + k + 3 by ring, show (t : ℤ) + 2 + 0 = t + 2 by ring]
    exact this
  · have := (relT (χ := χ) (t : ℤ) (Lk χ ω e (k - 1) (t + 1) + lv cs χ ω (t + 1 - k, e 1)) (Lk χ ω e (k - 1) (t + 1) + lv cs χ ω (t + k + 2, e 2)) (Lk χ ω e (k - 1) (t + 1))).1
    push_cast
    rw [show (t : ℤ) + 0 = t by ring, show (t : ℤ) + 3 + 0 = t + 3 by ring, show (t : ℤ) + -1 = t - 1 by ring, show (t : ℤ) + 1 + 1 = t + 2 by ring, show (t : ℤ) + 3 + 1 = t + 4 by ring, show (t : ℤ) + 2 + 0 = t + 2 by ring, this]
    congr 2; abel

include hω in
/-- **Lemma 1, the mirror form**: for `x = (t, k+1)`, `b = (t+3, k)` -/
theorem lemma1' (A : Arm M e k) (h1 : 1 ≤ k) {t : ℕ} (hk : k ≤ t) (hi : bit χ (e k) = (t + 1) % 2) :
    (sn (ang χ) (k + 2) • ray cs χ ω (t + 3, e k) 0 + sn (ang χ) (k + 1) • ray cs χ ω (t, e (k + 1)) 0 =
      sn (ang χ) 2 • ray cs χ ω (t + k + 2, e 1) 1 + sn (ang χ) (k + 3) • rayA cs χ ω e (k - 1) (t + 2) 0 + Real.sin (ang χ) • ray cs χ ω (t + 1 - k, e 2) (-1) +
        sn (ang χ) k • rest cs χ ω (e (k + 1)) (e k) (t + 1) 0) ∧
    ((4 * Real.cos (ang χ) ^ 2 - 1) • ray cs χ ω (t + 3, e k) 0 + (2 * Real.cos (ang χ)) • ray cs χ ω (t, e (k + 1)) 0 =
      (2 * Real.cos (ang χ)) • ray cs χ ω (t + 3, e k) 1 + ray cs χ ω (t, e (k + 1)) (-1) + rayA cs χ ω e (k - 1) (t + 2) (-1) + rest cs χ ω (e (k + 1)) (e k) (t + 1) 0) := by
  obtain ⟨v1, v2, v3⟩ := edge_vec' (cs := cs) (χ := χ) hω A h1 hk hi
  have c : ((t + 1 - k : ℕ) : ℤ) = t + 1 - k := by omega
  rw [rayA_Lk, rayA_Lk, rest_lv, v3]
  unfold ray
  simp only [v1, v2]
  constructor
  · have := relR' (χ := χ) (t : ℤ) k (Lk χ ω e (k - 1) (t + 2)) (lv cs χ ω (t + k + 2, e 1)) (lv cs χ ω (t + 1 - k, e 2))
    rw [c]; push_cast
    rw [show (t : ℤ) + 0 = t by ring, show (t : ℤ) + 3 + 0 = t + 3 by ring, show (t : ℤ) + 1 - k + -1 = t - k by ring, show (t : ℤ) + 1 + 0 = t + 1 by ring, show (t : ℤ) + k + 2 + 1 = t + k + 3 by ring, show (t : ℤ) + 2 + 0 = t + 2 by ring]
    exact this
  · have := (relT (χ := χ) (t : ℤ) (Lk χ ω e (k - 1) (t + 2) + lv cs χ ω (t + k + 2, e 1)) (Lk χ ω e (k - 1) (t + 2) + lv cs χ ω (t + 1 - k, e 2)) (Lk χ ω e (k - 1) (t + 2))).2
    push_cast
    rw [show (t : ℤ) + 0 = t by ring, show (t : ℤ) + 3 + 0 = t + 3 by ring, show (t : ℤ) + -1 = t - 1 by ring, show (t : ℤ) + 2 + -1 = t + 1 by ring, show (t : ℤ) + 3 + 1 = t + 4 by ring, show (t : ℤ) + 1 + 0 = t + 1 by ring, this]
    congr 2; abel

end PartV

section PartC
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Corollary 2 and the Propositions P and B in the numbers `R_a` -/

variable {e : ℕ → B} {k m : ℕ} {H : B → ℝ} {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ}

theorem L_ray (hL : Below cs χ ω H L) (x : ℕ × B) (r : ℤ) : L (ray cs χ ω x r) ≤ H x.2 := hL _ _ _

theorem L_rayA (hL : Below cs χ ω H L) (e : ℕ → B) (k q : ℕ) (r : ℤ) : L (rayA cs χ ω e k q r) ≤ hs e H k := by
  unfold rayA hs; split_ifs
  · rw [map_zero]
  · exact hL _ _ _

theorem L_rest (hL : Below cs χ ω H L) (i l : B) (q : ℕ) (r : ℤ) : L (rest cs χ ω i l q r) ≤ restH M H i l := by
  unfold rest restH; rw [map_sum]
  exact Finset.sum_le_sum fun j _ => by rw [map_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hL _ _ _) (FANRAD.Gm_nonneg cs i j)

/-- the signs of the coefficients of (R) and (T) -/
theorem signs (h1 : 1 ≤ k) (hh : 2 * k + 1 ≤ χ.order) : (∀ a, 1 ≤ a → a ≤ k + 3 → 0 < sn (ang χ) a) ∧ 0 < Real.sin (ang χ) ∧ 0 < Real.cos (ang χ) ∧ (2 * (k : ℝ) + 3) * ang χ ≤ Real.pi := by
  have ha := ang_pos χ
  have hL := ang_mul χ
  have h2 : 2 * (k : ℝ) + 1 ≤ χ.order := by exact_mod_cast hh
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have h4 : (2 * (k : ℝ) + 3) * ang χ ≤ Real.pi := by rw [← hL]; exact mul_le_mul_of_nonneg_right (by linarith) ha.le
  have h5 : ∀ a, 1 ≤ a → a ≤ k + 3 → 0 < sn (ang χ) a := fun a a1 a2 => sn_pos (n := k + 3) ha (by push_cast; nlinarith) a1 a2
  refine ⟨h5, by rw [← sn_one]; exact h5 1 le_rfl (by omega), Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith⟩, h4⟩

include hω in
/-- **Corollary 2**, `x = (t, k)`, `b = (t+3, k+1)` -/
theorem cor2 (A : Arm M e k) (h1 : 1 ≤ k) (hh : 2 * k + 1 ≤ χ.order) {t : ℕ} (ht : χ.order ≤ t) (hi : bit χ (e k) = t % 2) (hL : Below cs χ ω H L)
    (tx : L (ray cs χ ω (t, e k) 0) = H (e k)) (tb : L (ray cs χ ω (t + 3, e (k + 1)) 0) = H (e (k + 1))) :
    Dl (ang χ) (hs e H) k (restH M H (e (k + 1)) (e k)) ≤ 0 ∧ Lm (ang χ) (hs e H) k (restH M H (e (k + 1)) (e k)) ≤ 0 := by
  obtain ⟨S, s0, c0, -⟩ := signs (χ := χ) h1 hh
  obtain ⟨R, T⟩ := lemma1 (cs := cs) (χ := χ) hω A h1 (t := t) (by omega) hi
  have R := congrArg L R
  have T := congrArg L T
  simp only [map_add, map_smul, smul_eq_mul, tx, tb] at R T
  unfold Dl Lm
  rw [hs_pos e H h1, hs_pos e H (a := k + 1) (by omega), hs_pos e H (a := 1) le_rfl, hs_pos e H (a := 2) (by omega)]
  constructor
  · have q1 := mul_le_mul_of_nonneg_left (L_ray hL (t + 1 - k, e 1) (-1)) (S 2 (by omega) (by omega)).le
    have q2 := mul_le_mul_of_nonneg_left (L_rayA hL e (k - 1) (t + 1) 0) (S (k + 3) (by omega) le_rfl).le
    have q3 := mul_le_mul_of_nonneg_left (L_ray hL (t + k + 2, e 2) 1) s0.le
    have q4 := mul_le_mul_of_nonneg_left (L_rest hL (e (k + 1)) (e k) (t + 2) 0) (S k h1 (by omega)).le
    dsimp only at q1 q3
    linarith
  · have q1 := mul_le_mul_of_nonneg_left (L_ray hL (t, e k) (-1)) (mul_pos two_pos c0).le
    have q2 := L_ray hL (t + 3, e (k + 1)) 1
    have q3 := L_rayA hL e (k - 1) (t + 1) 1
    have q4 := L_rest hL (e (k + 1)) (e k) (t + 2) 0
    dsimp only at q1 q2
    linarith

include hω in
/-- **Corollary 2, the mirror form**, `x = (t, k+1)`, `b = (t+3, k)` -/
theorem cor2' (A : Arm M e k) (h1 : 1 ≤ k) (hh : 2 * k + 1 ≤ χ.order) {t : ℕ} (ht : χ.order ≤ t) (hi : bit χ (e k) = (t + 1) % 2) (hL : Below cs χ ω H L)
    (tx : L (ray cs χ ω (t, e (k + 1)) 0) = H (e (k + 1))) (tb : L (ray cs χ ω (t + 3, e k) 0) = H (e k)) :
    Dl (ang χ) (hs e H) k (restH M H (e (k + 1)) (e k)) ≤ 0 ∧ Lm (ang χ) (hs e H) k (restH M H (e (k + 1)) (e k)) ≤ 0 := by
  obtain ⟨S, s0, c0, -⟩ := signs (χ := χ) h1 hh
  obtain ⟨R, T⟩ := lemma1' (cs := cs) (χ := χ) hω A h1 (t := t) (by omega) hi
  have R := congrArg L R
  have T := congrArg L T
  simp only [map_add, map_smul, smul_eq_mul, tx, tb] at R T
  unfold Dl Lm
  rw [hs_pos e H h1, hs_pos e H (a := k + 1) (by omega), hs_pos e H (a := 1) le_rfl, hs_pos e H (a := 2) (by omega)]
  constructor
  · have q1 := mul_le_mul_of_nonneg_left (L_ray hL (t + k + 2, e 1) 1) (S 2 (by omega) (by omega)).le
    have q2 := mul_le_mul_of_nonneg_left (L_rayA hL e (k - 1) (t + 2) 0) (S (k + 3) (by omega) le_rfl).le
    have q3 := mul_le_mul_of_nonneg_left (L_ray hL (t + 1 - k, e 2) (-1)) s0.le
    have q4 := mul_le_mul_of_nonneg_left (L_rest hL (e (k + 1)) (e k) (t + 1) 0) (S k h1 (by omega)).le
    dsimp only at q1 q3
    linarith
  · have q1 := mul_le_mul_of_nonneg_left (L_ray hL (t + 3, e k) 1) (mul_pos two_pos c0).le
    have q2 := L_ray hL (t, e (k + 1)) (-1)
    have q3 := L_rayA hL e (k - 1) (t + 2) (-1)
    have q4 := L_rest hL (e (k + 1)) (e k) (t + 1) 0
    dsimp only at q1 q2
    linarith

/-- it is enough to look at late times -/
theorem shift {i j : B} {t : ℕ} (h : ∀ T, χ.order ≤ T → t % 2 = T % 2 → NotBoth cs χ ω H (T, i) (T + 3, j)) : NotBoth cs χ ω H (t, i) (t + 3, j) := by
  obtain ⟨T, hT, hp, hr⟩ := late (cs := cs) (χ := χ) (ω := ω) t i
  have e0 := hr 0 i 0
  rw [add_zero, add_zero] at e0
  intro L hL hh
  rw [e0, hr 3 j 0] at hh
  exact h T hT hp L hL hh

include hω in
/-- the two directions of the edge `{k, k+1}` together: both rays tight gives `Δ ≤ 0` and `Λ ≤ 0` -/
theorem cor2_both (A : Arm M e k) (h1 : 1 ≤ k) (hh : 2 * k + 1 ≤ χ.order) {i j : B} (hij : (i = e k ∧ j = e (k + 1)) ∨ (i = e (k + 1) ∧ j = e k)) {t : ℕ} (hi : bit χ i = t % 2)
    (hno : Dl (ang χ) (hs e H) k (restH M H (e (k + 1)) (e k)) ≤ 0 → Lm (ang χ) (hs e H) k (restH M H (e (k + 1)) (e k)) ≤ 0 → False) : NotBoth cs χ ω H (t, i) (t + 3, j) := by
  refine shift fun T hT hp L hL hh' => ?_
  have b1 := A.bits χ k h1 (by omega)
  have b2 := A.bits χ (k + 1) (by omega) le_rfl
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨d1, d2⟩ := cor2 hω A h1 hh hT (by omega) hL hh'.1 hh'.2
    exact hno d1 d2
  · obtain ⟨d1, d2⟩ := cor2' hω A h1 hh hT (by omega) hL hh'.1 hh'.2
    exact hno d1 d2

theorem hs_pos' (Hp : ∀ i, 0 < H i) (e : ℕ → B) {a : ℕ} (h : 1 ≤ a) : 0 < hs e H a := by rw [hs_pos e H h]; exact Hp _

/-- the other neighbour of the node `k + 1` of an arm is `k + 2` -/
theorem restH_arm (cs : CoxeterSystem M W) (A : Arm M e m) (h1 : 1 ≤ k) (hk : k + 1 ≤ m) : restH M H (e (k + 1)) (e k) = hs e H (k + 2) := by
  have h2 := (arm_one cs A (k := k + 1) (by omega) hk).2
  rw [Nat.add_sub_cancel] at h2
  have h3 : e (k + 1 + 1) ≠ e k := fun h => h2 ⟨by omega, h⟩
  rw [hs_pos e H (by omega)]
  unfold restH
  rw [Finset.sum_eq_single (e (k + 1 + 1))]
  · rw [A (k + 1) (by omega) hk, if_pos rfl, Nat.add_sub_cancel, if_neg fun h => h3 h.2, add_zero, one_mul]
  · intro j hj hne
    rw [A (k + 1) (by omega) hk, if_neg hne, Nat.add_sub_cancel, if_neg fun h => (Finset.ne_of_mem_erase hj) h.2, add_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_erase.2 ⟨h3, Finset.mem_univ _⟩) h

include hω in
/-- **Proposition P** in the numbers `R_a` -/
theorem prop_P (A : Arm M e m) (h1 : 1 ≤ k) (hk : k + 1 ≤ m) (hh : 2 * k + 1 ≤ χ.order) (Hp : ∀ i, 0 < H i) (hR : ∀ a, 1 ≤ a → a ≤ k + 1 → 0 ≤ Rn (ang χ) (hs e H) a)
    {i j : B} (hij : (i = e k ∧ j = e (k + 1)) ∨ (i = e (k + 1) ∧ j = e k)) {t : ℕ} (hi : bit χ i = t % 2) : NotBoth cs χ ω H (t, i) (t + 3, j) := by
  refine cor2_both hω (cut A (by omega)) h1 hh hij hi fun d1 d2 => ?_
  rw [restH_arm cs A h1 hk] at d1 d2
  exact num_P h1 (ang_pos χ) (signs (χ := χ) h1 hh).2.2.2 (hs_zero e H) (fun a h2 _ => hs_pos' Hp e h2) hR d1 d2

include hω in
/-- **Proposition B (b)** in the numbers `R_a` and `E` -/
theorem prop_B (A : Arm M e m) (hm : 1 ≤ m) (hord : χ.order = 2 * m + 4) {q : B} (hmq : e m ≠ q) (hw : ∀ l, l ≠ e m → l ≠ q → Gm M (e (m + 1)) l = 0) (Hp : ∀ i, 0 < H i)
    (hR : ∀ a, 1 ≤ a → a ≤ m → 0 ≤ Rn (ang χ) (hs e H) a) (hE : 0 ≤ En (ang χ) (hs e H) m (Gm M (e (m + 1)) q * H q))
    {i j : B} (hij : (i = e m ∧ j = e (m + 1)) ∨ (i = e (m + 1) ∧ j = e m)) {t : ℕ} (hi : bit χ i = t % 2) : NotBoth cs χ ω H (t, i) (t + 3, j) := by
  refine cor2_both hω A hm (by omega) hij hi fun d1 _ => ?_
  have hr : restH M H (e (m + 1)) (e m) = Gm M (e (m + 1)) q * H q := by
    unfold restH
    refine Finset.sum_eq_single q (fun l hl hne => ?_) fun h => absurd (Finset.mem_erase.2 ⟨hmq.symm, Finset.mem_univ _⟩) h
    rw [hw l (Finset.ne_of_mem_erase hl) hne, zero_mul]
  rw [hr] at d1
  have hθ := ang_mul χ
  rw [hord] at hθ; push_cast at hθ
  exact num_B hm (ang_pos χ) (by linarith) (hs_zero e H) (fun a h2 _ => hs_pos' Hp e h2) hR hE d1

end PartC

section PartR
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The rows of `N(W)` that the proof uses -/

variable {e : ℕ → B} {k m : ℕ} {H : B → ℝ} {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)
  {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
  {v : B → ℝ}

include hs2 in
theorem H_star (hH : Heights cs ω H) (j : B) : H (st j) = H j := by
  obtain ⟨q, hq⟩ : ∃ q, bit χ j = (q + χ.order) % 2 := ⟨bit χ j + χ.order, by have := bit_le χ j; omega⟩
  refine hH.2 j (st j) ((xw cs χ q)⁻¹ * xw cs χ (q + χ.order)) ?_
  have h1 : ϱ (xw cs χ (q + χ.order)) (ω j) = -ϱ (xw cs χ q) (ω (st j)) := hs2 j q hq
  rw [F16.Glue.geometricRepresentation_mul_apply, h1, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]

include hs2 in
/-- **the row (0.1)** of an arm node `a` with `2 a ≤ h`, as a value of `R_a` -/
theorem row_arm (F : FANRAD.Nf M χ.order (ang χ) (Real.pi / χ.order) v st N) (hH : Heights cs ω H) (A : Arm M e m) {a : ℕ} (h1 : 1 ≤ a) (ha : a ≤ m) (h2 : 2 * a ≤ χ.order) :
    Rn (ang χ) (hs e H) a = sn (ang χ) (a + 1) * (2 * H (e a) - (N *ᵥ H) (e a)) := by
  have r := F.arm e m A a h1 ha h2 H
  rw [H_star hs2 hH] at r
  have r' : sn (ang χ) (a + 1) * (N *ᵥ H) (e a) = sn (ang χ) a * H (e (a + 1)) + sn (ang χ) (a + 2) * hs e H (a - 1) + Real.sin (ang χ) * (H (e 1) + H (e 1)) := by
    unfold sn hs; push_cast
    refine r.trans ?_
    congr 2
    by_cases h : 2 ≤ a
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega), mul_zero]
  unfold Rn
  rw [mul_sub, r', hs_pos e H h1, hs_pos e H (a := a + 1) (by omega), hs_pos e H (a := 1) le_rfl]; ring

/-- on a full path with an odd Coxeter number the opposite node of the first node is the last node -/
theorem st_end (cs : CoxeterSystem M W) {h : ℕ} {θ ψ κ : ℝ} (G : Dg M v κ) (F : FANRAD.Nf M h θ ψ v st N) (P : FANRAD.Full M e m) (hm : 1 ≤ m) (hodd : h % 2 = 1) : st (e 1) = e (m + 1) := by
  obtain ⟨a, h1, h2, h3⟩ := P.all G hm (st (e 1))
  have row : ∀ j, Gm M (e a) j = if st j = e 2 then 1 else 0 := fun j => by
    have h4 := F.star (e 1) (st j)
    rw [F.stst, ← h3, P.1 1 le_rfl hm, if_neg (fun h => by omega : ¬ (2 ≤ 1 ∧ _)), add_zero] at h4
    exact h4
  rcases (by omega : a = m + 1 ∨ a = 1 ∨ (2 ≤ a ∧ a ≤ m)) with h4 | h4 | ⟨h4, h5⟩
  · rw [← h3, h4]
  · rw [h4] at h3
    have := F.par (e 1) h3.symm; omega
  · exfalso
    obtain ⟨n1, n2⟩ := arm_one cs P.1 h1 h5
    have r1 := row (e (a + 1))
    have r2 := row (e (a - 1))
    rw [n1] at r1
    have t1 : ¬ e (a - 1) = e (a + 1) := fun h => n2 ⟨h4, h.symm⟩
    have t2 : 2 ≤ a ∧ e (a - 1) = e (a - 1) := ⟨h4, rfl⟩
    rw [P.1 a h1 h5, if_neg t1, if_pos t2, zero_add] at r2
    have q1 : st (e (a + 1)) = e 2 := by by_contra h; rw [if_neg h] at r1; exact one_ne_zero r1
    have q2 : st (e (a - 1)) = e 2 := by by_contra h; rw [if_neg h] at r2; exact one_ne_zero r2
    exact n2 ⟨h4, by rw [← F.stst (e (a + 1)), q1, ← q2, F.stst]⟩

include hω hM hs2 in
/-- **the rows of the nodes `1, …, k + 1`** of an arm, `k + 1 ≤ m`, `2 k + 1 ≤ h`; for `2 k + 1 = h` the diagram is a path and the row of the node `k + 1` is read from the other end -/
theorem rows (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) (F : FANRAD.Nf M χ.order (ang χ) (Real.pi / χ.order) v st N) (hH : Heights cs ω H) (A : Arm M e m) (h1 : 1 ≤ k) (hk : k + 1 ≤ m)
    (hh : 2 * k + 1 ≤ χ.order) {a : ℕ} (a1 : 1 ≤ a) (ha : a ≤ k + 1) : Rn (ang χ) (hs e H) a = sn (ang χ) (a + 1) * (2 * H (e a) - (N *ᵥ H) (e a)) := by
  have h2 := ord_two cs χ hω hM
  by_cases h3 : 2 * a ≤ χ.order
  · exact row_arm hs2 F hH A a1 (by omega) h3
  obtain rfl : a = k + 1 := by omega
  have hh' : 2 * k + 1 = χ.order := by omega
  obtain ⟨e', m', g1, A', g3, g4⟩ := FANRAD.Arm.up G h2 rfl χ.order e m (by omega) A (by omega)
  have P : FANRAD.Full M e' m' := g4.resolve_left fun hb => by
    have := A'.len G h2 rfl (by omega) hb
    have h5 := F.par (e' (m' + 1)) (by
      rcases G.big_max hb (F.cnj _) with h | h
      · exact h
      · rw [F.vst] at h; exact absurd h (lt_irrefl _))
    omega
  have h0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  have o := P.order G h2 (by field_simp) (by omega)
  have hend := st_end cs G F P (by omega) (by omega)
  have R := (P.rev (by omega)).1
  have r := row_arm hs2 F hH R (a := k) h1 (by omega) (by omega)
  have hθ := ang_mul χ
  rw [← hh'] at hθ; push_cast at hθ
  have s2 : sn (ang χ) (k + 2) = sn (ang χ) (k + 1) := by
    unfold sn; push_cast; rw [show ((k : ℝ) + 2) * ang χ = Real.pi - (k + 1) * ang χ by rw [← hθ]; ring, Real.sin_pi_sub]
  have s3 : sn (ang χ) (k + 3) = sn (ang χ) k := by
    unfold sn; push_cast; rw [show ((k : ℝ) + 3) * ang χ = Real.pi - k * ang χ by rw [← hθ]; ring, Real.sin_pi_sub]
  have hH1 : H (e' (m' + 1)) = H (e' 1) := by rw [← hend, H_star hs2 hH]
  unfold Rn at r ⊢
  rw [hs_pos _ H h1, hs_pos _ H (a := k + 1) (by omega), hs_pos _ H (a := 1) le_rfl, hs_pos _ H (a := k - 1) (by omega)] at r
  rw [show m' + 2 - k = k + 1 by omega, show m' + 2 - (k + 1) = k by omega, show m' + 2 - (k - 1) = k + 2 by omega, show m' + 2 - 1 = m' + 1 by omega, hH1, g3 (k + 1) (by omega), g3 k (by omega), g3 (k + 2) (by omega), g3 1 (by omega)] at r
  rw [Nat.add_sub_cancel, hs_pos _ H h1, hs_pos _ H (a := k + 1) (by omega), hs_pos _ H (a := 1) le_rfl, hs_pos _ H (a := k + 1 + 1) (by omega), show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl, s2, s3]
  rw [s2] at r
  linarith

/-! ### The nodes `w` and `q` of Section 4 -/

include hω hM hN in
/-- the row of a node whose carrier is one place at half a turn -/
theorem one_row {i : B} {s : ℕ} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) {x : ℕ × B} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i {x} b)
    (hx : ta χ (s + 1) x = Real.pi / 2) (H : B → ℝ) : (N *ᵥ H) i = Real.cos (ang χ) * ∑ j, Gm M i j * H j + Real.sin (ang χ) * b x * H x.2 := by
  obtain ⟨X, b', C', he⟩ := hN i (s + 1) hs' (by omega)
  obtain ⟨e1, e2⟩ := carrier_unique hω hM hi hs C' C
  have E : (N *ᵥ H) i = ∑ j, ent cs χ ω (s + 1) X b' i j * H j := Finset.sum_congr rfl fun j _ => by show N i j * H j = _; rw [he j]
  rw [E, FANRAD.row_sum hω hM C' hi hs hs' H]
  subst e1
  have hb : b' x = b x := e2 x (Finset.mem_singleton_self x)
  rw [Finset.sum_singleton, hx, Real.sin_pi_div_two, div_one, hb, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pc wv
  rw [Finset.sum_singleton, hx, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, zero_smul, smul_zero, sub_zero, map_smul, up_eq hω hi, FANRAD.Gm_form, smul_eq_mul]
  ring

/-- **the Coxeter number of the diagram of Section 4** is `2 (m + 2)` -/
theorem order_B {h : ℕ} (h2 : 2 ≤ h) (G : Dg M v (2 * Real.cos (Real.pi / h))) (A : Arm M e m) (hm : 1 ≤ m) (cs : CoxeterSystem M W) {q : B} (hmq : e m ≠ q) (hg : Gm M (e (m + 1)) q ^ 2 = 2)
    (hw : ∀ l, l ≠ e m → l ≠ q → Gm M (e (m + 1)) l = 0) (hq : ∀ l, l ≠ e (m + 1) → Gm M q l = 0) : h = 2 * m + 4 := by
  classical
  have hone := (arm_one cs A hm le_rfl).1
  have hB : Big M (e (m + 1)) := by
    have := FANRAD.D2 (M := M) (e (m + 1)) hmq
    rw [hg, FANRAD.Gm_symm, hone] at this
    unfold FANRAD.Big; linarith
  have len := A.len G h2 rfl hm hB
  have a1 := A.sin G rfl m hm (by omega)
  have a2 := A.sin G rfl (m + 1) (by omega) le_rfl
  have ew := G.eig (e (m + 1))
  rw [Finset.sum_eq_add (e m) q hmq (fun l _ hl => by rw [hw l hl.1 hl.2, zero_mul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), FANRAD.Gm_symm _ (e m), hone, one_mul] at ew
  have eq := G.eig q
  rw [Finset.sum_eq_single (e (m + 1)) (fun l _ hl => by rw [hq l hl, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), FANRAD.Gm_symm q] at eq
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (h : ℝ) := ⟨_, rfl⟩
  rw [← hψ] at a1 a2 ew eq
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hπ := Real.pi_pos
  have ψ0 : 0 < ψ := by rw [hψ]; positivity
  have hψ' : (h : ℝ) * ψ = Real.pi := by rw [hψ]; field_simp
  have s0 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by nlinarith)
  have v1 := G.pos (e 1)
  push_cast at a2
  -- `κ v_m = (κ² - 2) v_w`
  have f1 : 2 * Real.cos ψ * v (e m) = ((2 * Real.cos ψ) ^ 2 - 2) * v (e (m + 1)) := by
    linear_combination (2 * Real.cos ψ) * ew + Gm M (e (m + 1)) q * eq - v (e (m + 1)) * hg
  have f2 : 2 * Real.cos ψ * Real.sin ((m : ℝ) * ψ) = ((2 * Real.cos ψ) ^ 2 - 2) * Real.sin (((m : ℝ) + 1) * ψ) := by
    refine mul_left_cancel₀ v1.ne' ?_
    linear_combination Real.sin ψ * f1 - 2 * Real.cos ψ * a1 + ((2 * Real.cos ψ) ^ 2 - 2) * a2
  have f3 := Real.sin_sub (((m : ℝ) + 1) * ψ) ψ
  rw [show ((m : ℝ) + 1) * ψ - ψ = m * ψ by ring] at f3
  have f4 := Real.cos_add (((m : ℝ) + 1) * ψ) ψ
  rw [show ((m : ℝ) + 1) * ψ + ψ = (m + 2) * ψ by ring] at f4
  have f5 : Real.cos (((m : ℝ) + 2) * ψ) = 0 := by
    refine mul_left_cancel₀ s0.ne' ?_
    rw [mul_zero, f4]
    rw [f3] at f2
    linear_combination (-1 / 2) * f2 - Real.sin (((m : ℝ) + 1) * ψ) * Real.sin_sq_add_cos_sq ψ
  by_contra hne
  have h5 : 2 * (m : ℝ) + 5 ≤ h := by exact_mod_cast (by omega : 2 * m + 5 ≤ h)
  refine absurd f5 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
  · have : 0 ≤ ((m : ℝ) + 2) * ψ := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_right h5 ψ0.le
    rw [hψ'] at this; linarith

include hω hM hN in
/-- **Proposition B (a)**: the rows of the nodes `w = e (m + 1)` and `q` -/
theorem rows_B (A : Arm M e m) (hm : 1 ≤ m) (hord : χ.order = 2 * m + 4) {q : B} (hmq : e m ≠ q) (hg : Gm M (e (m + 1)) q ^ 2 = 2)
    (hw : ∀ l, l ≠ e m → l ≠ q → Gm M (e (m + 1)) l = 0) (hq : ∀ l, l ≠ e (m + 1) → Gm M q l = 0) (H : B → ℝ) :
    (N *ᵥ H) (e (m + 1)) = Real.cos (ang χ) * (H (e m) + Gm M (e (m + 1)) q * H q) + Real.sin (ang χ) * H (e 2) ∧
      (N *ᵥ H) q = Gm M (e (m + 1)) q * (Real.cos (ang χ) * H (e (m + 1)) + Real.sin (ang χ) * H (e 1)) := by
  classical
  have hone := (arm_one cs A hm le_rfl).1
  obtain ⟨g, hg'⟩ : ∃ g, g = Gm M (e (m + 1)) q := ⟨_, rfl⟩
  have hgq : Gm M q (e (m + 1)) = g := by rw [FANRAD.Gm_symm, hg']
  have g0 : 0 < g := by
    refine lt_of_le_of_ne (by rw [hg']; exact FANRAD.Gm_nonneg cs _ _) fun h => ?_
    rw [← hg', ← h] at hg; norm_num at hg
  rw [← hg'] at hg ⊢
  have hbq := bit_adj χ (FANRAD.adj_of_Gm (by rw [hgq]; exact g0.ne')).1 (FANRAD.adj_of_Gm (by rw [hgq]; exact g0.ne')).2
  have bw := A.bits χ (m + 1) (by omega) le_rfl
  have b1 := bit_le χ (e 1)
  have b2 := A.bits χ 2 (by omega) (by omega)
  have hθ := ang_mul χ
  rw [hord] at hθ; push_cast at hθ
  -- the waves at `w` and at `q`
  have Ww : ∀ p, bit χ (e (m + 1)) = p % 2 → lv cs χ ω (p, e (m + 1)) + lv cs χ ω (p + 2, e (m + 1)) = lv cs χ ω (p + 1, e m) + g • lv cs χ ω (p + 1, q) := fun p hp => by
    rw [FANRAD.wave hω hp, Finset.sum_eq_add (e m) q hmq (fun l _ hl => by rw [hw l hl.1 hl.2, zero_smul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      FANRAD.Gm_symm _ (e m), hone, one_smul, ← hg']
  have Wq : ∀ p, bit χ q = p % 2 → lv cs χ ω (p, q) + lv cs χ ω (p + 2, q) = g • lv cs χ ω (p + 1, e (m + 1)) := fun p hp => by
    rw [FANRAD.wave hω hp, Finset.sum_eq_single (e (m + 1)) (fun l _ hl => by rw [hq l hl, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), hgq]
  -- `√2 l_(u,q)` in the vectors of the node `1`
  have Q : ∀ u, bit χ q = u % 2 → m + 1 ≤ u → g • lv cs χ ω (u, q) = lv cs χ ω (u + 1, e (m + 1)) + lv cs χ ω (u - 1 - m, e 1) ∧
      g • lv cs χ ω (u + 2, q) = lv cs χ ω (u + 1, e (m + 1)) + lv cs χ ω (u + 3 + m, e 1) := fun u hu hmu => by
    have I1 := A.I (χ := χ) hω m le_rfl (u - 1 - m) (by omega)
    rw [show u - 1 - m + m = u - 1 by omega, show u - 1 + 1 = u by omega, FANRAD.Lk_pos (by omega), FANRAD.Lk_pos hm] at I1
    have I2 := A.II (χ := χ) hω m le_rfl (u + 2) (by omega)
    rw [show u + 2 + 1 = u + 3 from rfl, FANRAD.Lk_pos (by omega), FANRAD.Lk_pos hm] at I2
    have w1 := Ww (u - 1) (by omega)
    rw [show u - 1 + 2 = u + 1 by omega, show u - 1 + 1 = u by omega] at w1
    have w2 := Ww (u + 1) (by omega)
    rw [show u + 1 + 2 = u + 3 from rfl, show u + 1 + 1 = u + 2 from rfl] at w2
    constructor
    · rw [← I1]; have := eq_sub_of_add_eq' w1.symm; rw [this]; abel
    · rw [← I2]; have := eq_sub_of_add_eq' w2.symm; rw [this]; abel
  -- (4.1)
  have neg : ∀ u, bit χ (e 1) = u % 2 → lv cs χ ω (u + 2 * m + 4, e 1) = -lv cs χ ω (u, e 1) := fun u hu => by
    obtain ⟨x1, x2⟩ := Q (u + 1 + m) (by omega) (by omega)
    have w0 := congrArg (fun p => g • p) (Wq (u + 1 + m) (by omega))
    simp only [smul_add, smul_smul] at w0
    rw [x1, x2, show u + 1 + m - 1 - m = u by omega, show u + 1 + m + 3 + m = u + 2 * m + 4 by omega, ← pow_two, hg, two_smul] at w0
    refine eq_neg_of_add_eq_zero_left ?_
    have w3 := sub_eq_zero.2 w0
    rw [← w3]; abel
  have two : ∀ s, χ.order ≤ s + 1 → ta χ (s + 1) (s - 1 - m, e 2) = Real.pi / 2 ∧ ta χ (s + 1) (s - 1 - m, e 1) = Real.pi / 2 := fun s hs => by
    have c : ((s - 1 - m : ℕ) : ℝ) = s - 1 - m := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    unfold ta; dsimp only; rw [c]; push_cast; constructor <;> linarith
  constructor
  · obtain ⟨s, hi, hs, hs'⟩ := first cs χ hM (e (m + 1))
    have C : CarrierAt cs χ ω (s + 1) (e (m + 1)) {(s - 1 - m, e 2)} (fun _ => 1) := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun _ _ => one_pos, ?_⟩
      · rw [Finset.mem_singleton.1 hx]; constructor <;> dsimp only <;> omega
      · rw [Finset.mem_singleton.1 hx]; dsimp only; omega
      · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
      · rw [Finset.sum_singleton, one_smul, Nat.add_sub_cancel, show s + 1 + 1 = s + 2 from rfl]
        have I1 := A.I (χ := χ) hω m le_rfl (s - m) (by omega)
        rw [show s - m + m = s by omega, FANRAD.Lk_pos (by omega)] at I1
        have I2 := A.II (χ := χ) hω m le_rfl (s + 1) (by omega)
        rw [show s + 1 + 1 = s + 2 from rfl, FANRAD.Lk_pos (k := m + 1) (by omega)] at I2
        have w1 := A.wave (χ := χ) hω (k := 1) le_rfl hm (s := s - 2 - m) (by omega)
        rw [FANRAD.Lk_pos le_rfl, FANRAD.Lk_pos le_rfl, FANRAD.Lk_pos (by omega), show Lk χ ω e (1 - 1) (s - 2 - m + 1) = 0 by unfold FANRAD.Lk; rw [if_pos rfl], add_zero, show s - 2 - m + 2 = s - m by omega,
          show s - 2 - m + 1 = s - 1 - m by omega] at w1
        have n1 := neg (s - 2 - m) (by omega)
        rw [show s - 2 - m + 2 * m + 4 = s + 2 + m by omega, ← I2] at n1
        rw [show e 2 = e (1 + 1) from rfl, ← w1, ← I1, ← neg_eq_iff_eq_neg.2 n1]; abel
    have r := one_row hω hM hN hi hs hs' C (two s hs').1 H
    rw [r, Finset.sum_eq_add (e m) q hmq (fun l _ hl => by rw [hw l hl.1 hl.2, zero_mul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), FANRAD.Gm_symm _ (e m), hone, one_mul, ← hg', mul_one]
  · obtain ⟨s, hi, hs, hs'⟩ := first cs χ hM q
    have C : CarrierAt cs χ ω (s + 1) q {(s - 1 - m, e 1)} (fun _ => g) := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun _ _ => g0, ?_⟩
      · rw [Finset.mem_singleton.1 hx]; constructor <;> dsimp only <;> omega
      · rw [Finset.mem_singleton.1 hx]; dsimp only; omega
      · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy
      · rw [Finset.sum_singleton, Nat.add_sub_cancel, show s + 1 + 1 = s + 2 from rfl]
        obtain ⟨x1, x2⟩ := Q s hi (by omega)
        have n1 := neg (s - 1 - m) (by omega)
        rw [show s - 1 - m + 2 * m + 4 = s + 3 + m by omega] at n1
        rw [n1] at x2
        refine smul_right_injective _ g0.ne' ?_
        show g • (lv cs χ ω (s, q) - lv cs χ ω (s + 2, q)) = g • g • lv cs χ ω (s - 1 - m, e 1)
        rw [smul_sub, x1, x2, smul_smul, ← pow_two, hg, two_smul]; abel
    have r := one_row hω hM hN hi hs hs' C (two s hs').2 H
    rw [r, Finset.sum_eq_single (e (m + 1)) (fun l _ hl => by rw [hq l hl, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), hgq]
    ring

end PartR

section PartE
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The multiple edges -/

variable {P N : Matrix B B ℝ} (hP : IsRowMatrix cs χ ω P) (hN : IsFanMatrix cs χ ω N) {v : B → ℝ} {st : B → B}

include hω hM hP in
/-- **the lower bound of the numbers `p_ij`**: `p_ij ≥ Γ_ij / (2 cos θ)` -/
theorem p_low (i j : B) : Gm M i j ≤ 2 * Real.cos (ang χ) * P i j := by
  obtain ⟨s, hi, hs, hs'⟩ := first cs χ hM i
  obtain ⟨T, R⟩ := rowfacts hω hM hP hs' hi
  have C := (car_spec hω hM hs' hi).1
  obtain ⟨-, e2, p0, -, -, -⟩ := R j
  have c0 := (FANRAD.ang_range (cs := cs) (χ := χ) hω hM).2
  by_cases hG0 : Gm M i j = 0
  · rw [hG0]; exact mul_nonneg (mul_pos two_pos c0).le p0
  have hadj := FANRAD.adj_of_Gm hG0
  have hb := bit_adj χ hadj.1 hadj.2
  generalize (car cs χ ω (s + 1) i).1 = X at *
  generalize (car cs χ ω (s + 1) i).2 = b at *
  have ha := ang_pos χ
  have hL := ang_mul χ
  have g0 : ∀ x ∈ X, 0 ≤ b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => by
    have h1 := T x hx
    exact mul_nonneg (C.pos x hx).le (sgn cs χ hω hM (x := (s + 1, j)) (y := x) (by show bit χ j = (s + 1) % 2; omega) (C.plc x hx) (by show x.1 < s + 1; omega) (by show s + 1 + 1 ≤ _; omega))
  have hG : Gm M i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := by rw [C.pair hω (j := j) hi, ← FANRAD.Gm_form, if_neg hadj.1]
  have e3 : P i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ * (Real.cos (ang χ) - Real.sin (ang χ) * Real.cot (ta χ (s + 1) x)) := by
    rw [e2]; unfold pc wv
    rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul, FANRAD.Gm_form, hG, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]; ring
  rw [e3, hG, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h1 := (sin_ta (χ := χ) (T x hx).1 (T x hx).2).1
  -- `2 c sin(τθ - θ) - sin(τθ) = sin(τθ - 2θ) ≥ 0`
  have h4 : 0 ≤ Real.sin (ta χ (s + 1) x - 2 * ang χ) := by
    have t1 : ((s : ℝ) + 2) ≤ x.1 + χ.order := by exact_mod_cast (T x hx).1
    have t2 : (x.1 : ℝ) ≤ s := by exact_mod_cast (T x hx).2
    refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
    · unfold ta; push_cast
      have := mul_nonneg (sub_nonneg.2 t2) ha.le
      linarith
    · unfold ta; push_cast
      have : ((s : ℝ) + 1 + 1 - x.1) * ang χ ≤ (χ.order + 2) * ang χ := mul_le_mul_of_nonneg_right (by linarith) ha.le
      linarith
  have h3 : 1 ≤ 2 * Real.cos (ang χ) * (Real.cos (ang χ) - Real.sin (ang χ) * Real.cot (ta χ (s + 1) x)) := by
    rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul] at h4
    rw [Real.cot_eq_cos_div_sin]
    refine le_of_mul_le_mul_right ?_ h1
    have e5 : 2 * Real.cos (ang χ) * (Real.cos (ang χ) - Real.sin (ang χ) * (Real.cos (ta χ (s + 1) x) / Real.sin (ta χ (s + 1) x))) * Real.sin (ta χ (s + 1) x) =
        2 * Real.cos (ang χ) * (Real.cos (ang χ) * Real.sin (ta χ (s + 1) x) - Real.sin (ang χ) * Real.cos (ta χ (s + 1) x)) := by field_simp
    rw [e5]; linarith
  have := mul_le_mul_of_nonneg_left h3 (g0 x hx)
  linarith

/-- the opposite node of a big node is the node itself, so `h` is even -/
theorem big_even {h : ℕ} {θ ψ κ : ℝ} (G : Dg M v κ) (F : FANRAD.Nf M h θ ψ v st N) {w : B} (hw : Big M w) : h % 2 = 0 := by
  refine F.par w ?_
  rcases G.big_max hw (F.cnj w) with h | h
  · exact h
  · rw [F.vst] at h; exact absurd h (lt_irrefl _)

include hω hM hP in
/-- **the row of a big node `w`**: `p_wj = cos θ Γ_wj` -/
theorem p_big (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i) (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) (hev : χ.order % 2 = 0) {w : B} (hw : Big M w) (j : B) :
    P w j = Real.cos (ang χ) * Gm M w j := by
  obtain ⟨s, hi, hs, hs'⟩ := first cs χ hM w
  obtain ⟨-, R⟩ := rowfacts hω hM hP hs' hi
  have C := (car_spec hω hM hs' hi).1
  have T := FANRAD.dom_times hω hM G.pos he C hi hs hs' fun l hl => by
    rcases G.big_max hw (FANRAD.orbit_odd (cs := cs) hl) with h | h
    · exact (congrArg v h).le
    · exact h.le
  obtain ⟨-, e2, -⟩ := R j
  rw [e2]
  have hθ := ang_mul χ
  have z : wv χ ω (s + 1) (car cs χ ω (s + 1) w).1 (car cs χ ω (s + 1) w).2 = 0 := by
    unfold wv
    refine Finset.sum_eq_zero fun x hx => ?_
    have h1 := T x hx
    have h2 : (2 : ℝ) * (s + 2) = 2 * x.1 + (χ.order + 2) := by exact_mod_cast (by omega : 2 * (s + 2) = 2 * x.1 + (χ.order + 2))
    have h3 : ta χ (s + 1) x = Real.pi / 2 := by
      unfold ta; push_cast
      rw [show (s : ℝ) + 1 + 1 - x.1 = (χ.order + 2) / 2 by linarith]; linarith
    rw [h3, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, zero_smul]
  unfold pc
  rw [z, smul_zero, sub_zero, map_smul, up_eq hω hi, FANRAD.Gm_form, smul_eq_mul]

/-- one end of a multiple edge is a big node -/
theorem one_big {κ : ℝ} (G : Dg M v κ) {i j : B} (h : 2 ≤ Gm M i j ^ 2) : Big M i ∨ Big M j := by
  by_cases hB : Big M i
  · exact Or.inl hB
  have hs : ¬ FANRAD.Simp M i := fun hs => by
    rcases hs j with h1 | h1 <;> rw [h1] at h <;> norm_num at h
  obtain ⟨p, -, h2, h3⟩ := G.leaf hB hs
  by_cases hj : j = p
  · rw [hj]; exact Or.inr h3
  · rw [h2 j hj] at h; norm_num at h

include hω hM hP in
/-- **multiple edges**: `p_ij p_ji ≥ Γ_ij² / 2` -/
theorem multi (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i) (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) (F : FANRAD.Nf M χ.order (ang χ) (Real.pi / χ.order) v st N) {i j : B}
    (h : 2 ≤ Gm M i j ^ 2) : Gm M i j ^ 2 / 2 ≤ P i j * P j i := by
  have key : ∀ a b : B, Big M a → Gm M a b ^ 2 / 2 ≤ P a b * P b a := fun a b ha => by
    rw [p_big hω hM hP he G (big_even G F ha) ha b]
    have h1 := mul_le_mul_of_nonneg_left (p_low hω hM hP b a) (G.nn a b)
    rw [FANRAD.Gm_symm b a] at h1
    linarith
  rcases one_big G h with hb | hb
  · exact key i j hb
  · have := key j i hb
    rw [FANRAD.Gm_symm j i, mul_comm (P j i)] at this; exact this

end PartE

section PartU
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Theorem U -/

variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {v : B → ℝ} {st : B → B}

include hω in
/-- a pair is excluded if the two rays are not both tight for each height vector -/
theorem excl_of {x b : ℕ × B} (h : ∀ H, IsHeight cs ω N H → NotBoth cs χ ω H x b) : Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0) := by
  intro H hH L hL i j hi hj hh
  refine h H hH L hL ⟨?_, ?_⟩
  · rw [hh.1]; exact height_eq hω hH.2.1 hi (rayOf x 0)
  · rw [hh.2]; exact height_eq hω hH.2.1 hj (rayOf b 0)

theorem of_excl {x b : ℕ × B} (h : Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0)) {H : B → ℝ} (hH : IsHeight cs ω N H) : NotBoth cs χ ω H x b :=
  fun L hL hh => h H hH L hL x.2 b.2 (rayOf x 0) (rayOf b 0) hh

include hω hM hN in
/-- the data of the diagram and of the matrix `N` -/
theorem data : ∃ (v : B → ℝ) (st : B → B), (∀ i, 0 < v i) ∧ (∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i) ∧
    (∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j)) ∧
    FANRAD.Nf M χ.order (ang χ) (Real.pi / χ.order) v st N := by
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  exact ⟨v, st, hv, he, hs2, FANRAD.mkNf hω hM hN hv he hs1 hs2 ((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2.1⟩

include hω hM in
/-- **Proposition P**, with the rows of `N(W)` -/
theorem P_rows (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j)) (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) (F : FANRAD.Nf M χ.order (ang χ) (Real.pi / χ.order) v st N)
    {e : ℕ → B} {m k : ℕ} (A : Arm M e m) (h1 : 1 ≤ k) (hk : k + 1 ≤ m) (hh : 2 * k + 1 ≤ χ.order) {H : B → ℝ} (hH : Heights cs ω H) (hr : ∀ a, 1 ≤ a → a ≤ k + 1 → (N *ᵥ H) (e a) ≤ 2 * H (e a))
    {t : ℕ} {i j : B} (hij : (i = e k ∧ j = e (k + 1)) ∨ (i = e (k + 1) ∧ j = e k)) (hi : bit χ i = t % 2) : NotBoth cs χ ω H (t, i) (t + 3, j) := by
  refine prop_P hω A h1 hk hh hH.1 (fun a a1 a2 => ?_) hij hi
  rw [rows hω hM hs2 G F hH A h1 hk hh a1 a2]
  exact mul_nonneg ((signs (χ := χ) h1 hh).1 (a + 1) (by omega) (by omega)).le (sub_nonneg.2 (hr a a1 a2))

include hω hM hN in
/-- **Proposition B**, with the rows of `N(W)` -/
theorem B_rows (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j)) (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) (F : FANRAD.Nf M χ.order (ang χ) (Real.pi / χ.order) v st N)
    {e : ℕ → B} {m : ℕ} {q : B} (A : Arm M e m) (hm : 1 ≤ m) (hmq : e m ≠ q) (hg : Gm M (e (m + 1)) q ^ 2 = 2) (hw : ∀ l, l ≠ e m → l ≠ q → Gm M (e (m + 1)) l = 0) (hq : ∀ l, l ≠ e (m + 1) → Gm M q l = 0) :
    χ.order = 2 * (m + 2) ∧
      (∀ H : B → ℝ, (N *ᵥ H) (e (m + 1)) = Real.cos (ang χ) * (H (e m) + Real.sqrt 2 * H q) + Real.sin (ang χ) * H (e 2) ∧
        (N *ᵥ H) q = Real.sqrt 2 * (Real.cos (ang χ) * H (e (m + 1)) + Real.sin (ang χ) * H (e 1))) ∧
      ∀ H : B → ℝ, Heights cs ω H → (∀ a, 1 ≤ a → a ≤ m → (N *ᵥ H) (e a) ≤ 2 * H (e a)) →
        0 ≤ (2 * H (e (m + 1)) - (N *ᵥ H) (e (m + 1))) + 2 * Real.sqrt 2 * Real.sin (ang χ) ^ 2 * Real.cos (ang χ) * (2 * H q - (N *ᵥ H) q) →
        ∀ (t : ℕ) (i j : B), (i = e m ∧ j = e (m + 1)) ∨ (i = e (m + 1) ∧ j = e m) → bit χ i = t % 2 → NotBoth cs χ ω H (t, i) (t + 3, j) := by
  have h2 := ord_two cs χ hω hM
  have hord := order_B h2 G A hm cs hmq hg hw hq
  have g2 : Gm M (e (m + 1)) q = Real.sqrt 2 := by rw [← hg, Real.sqrt_sq (G.nn _ _)]
  have R := rows_B hω hM hN A hm hord hmq hg hw hq
  rw [g2] at R
  refine ⟨by omega, R, fun H hH hr hE t i j hij hi => ?_⟩
  refine prop_B hω A hm hord hmq hw hH.1 (fun a a1 a2 => ?_) ?_ hij hi
  · rw [row_arm hs2 F hH A a1 a2 (by omega)]
    exact mul_nonneg ((signs (χ := χ) hm (by omega)).1 (a + 1) (by omega) (by omega)).le (sub_nonneg.2 (hr a a1 a2))
  · rw [(R H).1, (R H).2] at hE
    unfold En
    rw [g2, hs_pos e H hm, hs_pos e H (a := m + 1) (by omega), hs_pos e H (a := 1) le_rfl, hs_pos e H (a := 2) (by omega)]
    have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    refine hE.trans (le_of_eq ?_)
    linear_combination (-2 * Real.sin (ang χ) ^ 2 * Real.cos (ang χ) * (Real.cos (ang χ) * H (e (m + 1)) + Real.sin (ang χ) * H (e 1))) * s2

/-- **a simple edge without an end at a big node** is an edge `{k, k+1}` of an arm, `k + 1 ≤ m`, `2 k + 1 ≤ h` -/
theorem simple_in {h : ℕ} (h4 : 4 ≤ h) (G : Dg M v (2 * Real.cos (Real.pi / h))) {i j : B} (hi : ¬ Big M i) (hj : ¬ Big M j) (h1 : Gm M i j = 1) :
    ∃ (e : ℕ → B) (m k : ℕ), Arm M e m ∧ 1 ≤ k ∧ k + 1 ≤ m ∧ 2 * k + 1 ≤ h ∧ ((i = e k ∧ j = e (k + 1)) ∨ (i = e (k + 1) ∧ j = e k)) := by
  have si := G.simp_of hi h1
  -- the neighbours of a node of an arm
  have nb : ∀ (e : ℕ → B) (m a : ℕ), Arm M e m → 1 ≤ a → a ≤ m → e a = i → j = e (a + 1) ∨ (2 ≤ a ∧ j = e (a - 1)) := fun e m a A a1 a2 ha => by
    have r := A a a1 a2 j
    rw [ha, h1] at r
    by_contra hc
    push Not at hc
    rw [if_neg hc.1, if_neg fun h => hc.2 h.1 h.2] at r; norm_num at r
  by_cases hb : ∃ b, Big M b
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨e, m, a, a1, a2, ha, A, hB⟩ := G.arm_big (by omega) rfl hb hi si
    have len := A.len G (by omega) rfl (by omega) hB
    rcases nb e m a A a1 a2 ha with hn | ⟨h5, hn⟩
    · have : a ≠ m := fun h => hj (by rw [hn, h]; exact hB)
      exact ⟨e, m, a, A, a1, by omega, by omega, Or.inl ⟨ha.symm, hn⟩⟩
    · exact ⟨e, m, a - 1, A, by omega, by omega, by omega, Or.inr ⟨by rw [show a - 1 + 1 = a by omega]; exact ha.symm, hn⟩⟩
  · push Not at hb
    obtain ⟨e₀, m₀, hm₀, A₀, -, -⟩ := G.arm hi si
    obtain ⟨e, m, g1, -, -, g3⟩ := FANRAD.Arm.up G (by omega) rfl h e₀ m₀ hm₀ A₀ (by omega)
    have P : FANRAD.Full M e m := g3.resolve_left (hb _)
    have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have o := P.order (h := h) G (by omega) (by field_simp) (by omega)
    obtain ⟨a, a1, a2, ha⟩ := P.all G (by omega) i
    obtain ⟨k, k1, k2, hk⟩ : ∃ k, 1 ≤ k ∧ k ≤ m ∧ ((i = e k ∧ j = e (k + 1)) ∨ (i = e (k + 1) ∧ j = e k)) := by
      rcases Nat.lt_or_ge m a with h5 | h5
      · obtain rfl : a = m + 1 := by omega
        have r := P.2 j
        rw [ha, h1] at r
        refine ⟨m, by omega, le_rfl, Or.inr ⟨ha.symm, ?_⟩⟩
        by_contra hc; rw [if_neg hc] at r; norm_num at r
      · rcases nb e m a P.1 a1 h5 ha with hn | ⟨h6, hn⟩
        · exact ⟨a, a1, h5, Or.inl ⟨ha.symm, hn⟩⟩
        · exact ⟨a - 1, by omega, by omega, Or.inr ⟨by rw [show a - 1 + 1 = a by omega]; exact ha.symm, hn⟩⟩
    rcases Nat.lt_or_ge h (2 * k + 1) with h5 | h5
    · refine ⟨fun k => e (m + 2 - k), m, m + 1 - k, (P.rev (by omega)).1, by omega, by omega, by omega, ?_⟩
      show (i = e (m + 2 - (m + 1 - k)) ∧ j = e (m + 2 - (m + 1 - k + 1))) ∨ (i = e (m + 2 - (m + 1 - k + 1)) ∧ j = e (m + 2 - (m + 1 - k)))
      rw [show m + 2 - (m + 1 - k) = k + 1 by omega, show m + 2 - (m + 1 - k + 1) = k by omega]
      exact hk.symm
    · exact ⟨e, m, k, P.1, k1, by omega, h5, hk⟩

/-- a simple neighbour of a big node is the last node of an arm -/
theorem end_arm {h : ℕ} (h2 : 2 ≤ h) (G : Dg M v (2 * Real.cos (Real.pi / h))) {w u : B} (hw : Big M w) (h1 : Gm M w u = 1) : ∃ (e : ℕ → B) (m : ℕ), Arm M e m ∧ 1 ≤ m ∧ e m = u ∧ e (m + 1) = w ∧ 2 * m + 4 ≤ h := by
  have h1' : Gm M u w = 1 := by rw [G.symm]; exact h1
  have hu := G.big_simple hw h1
  obtain ⟨e, m, a, a1, a2, ha, A, hB⟩ := G.arm_big h2 rfl hw hu (G.simp_of hu h1')
  have r := A a a1 a2 w
  rw [ha, h1'] at r
  have h3 : w = e (a + 1) := by
    by_contra h4
    rw [if_neg h4, zero_add] at r
    by_cases h5 : 2 ≤ a ∧ w = e (a - 1)
    · exact A.Dle G (k := a - 1) (by omega) (by omega) (h5.2 ▸ hw)
    · rw [if_neg h5] at r; norm_num at r
  have h4 : a = m := by
    by_contra h5
    exact A.Dle G (k := a + 1) (by omega) (by omega) (h3 ▸ hw)
  subst h4
  exact ⟨e, a, A, a1, ha, h3.symm, A.len G h2 rfl a1 hB⟩

/-- **the count**: a big node `w` at the end of an arm, without a leaf `q` with `Γ_wq² = 2`, forces `n h > 20` -/
theorem count {h : ℕ} (h2 : 2 ≤ h) (G : Dg M v (2 * Real.cos (Real.pi / h))) {e : ℕ → B} {m : ℕ} (A : Arm M e m) (hm : 1 ≤ m) (hw : Big M (e (m + 1))) (hwu : Gm M (e (m + 1)) (e m) = 1) (hlen : 2 * m + 4 ≤ h)
    (hno : ¬ ∃ q, q ≠ e m ∧ Gm M (e (m + 1)) q ^ 2 = 2 ∧ ∀ l, l ≠ e (m + 1) → Gm M q l = 0) : 20 < Fintype.card B * h := by
  classical
  rcases Nat.lt_or_ge 3 (Fintype.card B) with h4 | h4
  · have := Nat.mul_le_mul (show 4 ≤ Fintype.card B from h4) (show 6 ≤ h by omega); omega
  have hc : Fintype.card B = 3 := le_antisymm h4 G.card
  have huw : e m ≠ e (m + 1) := fun h => by
    have := hwu; rw [h] at this; exact (FANRAD.adj_of_Gm (by rw [this]; exact one_ne_zero)).1 rfl
  obtain ⟨q, hq⟩ : ∃ q, q ∉ ({e m, e (m + 1)} : Finset B) := by
    by_contra hn; push Not at hn
    have := Finset.card_le_card (fun x _ => hn x : (Finset.univ : Finset B) ⊆ {e m, e (m + 1)})
    rw [Finset.card_univ, hc, Finset.card_pair huw] at this; omega
  have hq1 : q ≠ e m := fun h => hq (by rw [h]; exact Finset.mem_insert_self _ _)
  have hq2 : q ≠ e (m + 1) := fun h => hq (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hu : (Finset.univ : Finset B) = {q, e m, e (m + 1)} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_insert_of_notMem hq, Finset.card_pair huw, hc]
  have diag : ∀ l, Gm M l l = 0 := fun l => by by_contra h; exact (FANRAD.adj_of_Gm h).1 rfl
  -- `Γ_wq² ≥ 2`
  have hD : 2 ≤ Gm M (e (m + 1)) q ^ 2 := by
    have h5 := hw
    unfold FANRAD.Big FANRAD.Dq at h5
    rw [hu, Finset.sum_insert hq, Finset.sum_pair huw, hwu, diag] at h5
    linarith
  -- `q` is a leaf
  have leaf : ∀ l, l ≠ e (m + 1) → Gm M q l = 0 := fun l hl => by
    have h5 := Finset.mem_univ l
    rw [hu] at h5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5
    rcases h5 with h5 | h5 | h5
    · rw [h5]; exact diag q
    · rw [h5, G.symm]
      by_contra h6
      have r := A m hm le_rfl q
      rw [if_neg hq2, zero_add] at r
      by_cases h7 : 2 ≤ m ∧ q = e (m - 1)
      · have r2 := A (m - 1) (by omega) (by omega) (e (m + 1))
        rw [← h7.2, if_neg (by rw [show m - 1 + 1 = m by omega]; exact huw.symm), zero_add] at r2
        by_cases h8 : 2 ≤ m - 1 ∧ e (m + 1) = e (m - 1 - 1)
        · exact A.Dle G (k := m - 1 - 1) (by omega) (by omega) (h8.2 ▸ hw)
        · rw [if_neg h8, G.symm] at r2
          rw [r2] at hD; norm_num at hD
      · rw [if_neg h7] at r; exact h6 r
    · exact absurd h5 hl
  have h5 : Gm M (e (m + 1)) q ^ 2 = Gm M (e (m + 1)) q + 1 := by
    rcases G.val (e (m + 1)) q with h | h | h | h
    · rw [h.1] at hD; norm_num at hD
    · rw [h.1] at hD; norm_num at hD
    · exact absurd ⟨q, hq1, h.1, leaf⟩ hno
    · exact h.1
  -- so `h ≥ 10`
  have h10 : 10 ≤ h := by
    by_contra hlt
    have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have k8 := (FANRAD.kap_sq (h := h) (ψ := Real.pi / h) (by omega) (by field_simp)).2.1 (by omega)
    have g0 := G.nn (e (m + 1)) q
    have g1 : 1.6 < Gm M (e (m + 1)) q := by nlinarith
    have g3 := G.sq_lt (e (m + 1)) q
    have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have s50 := Real.sqrt_nonneg 5
    have q : 0 < ((1 + √5) / 2 - Gm M (e (m + 1)) q) * (Gm M (e (m + 1)) q + (√5 - 1) / 2) := mul_pos (by linarith) (by linarith)
    linarith only [q, s5, h5]
  rw [hc]; omega

include hω hM hN in
/-- **a simple edge at a big node** -/
theorem big_edge (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j)) (G : Dg M v (2 * Real.cos (Real.pi / χ.order))) (F : FANRAD.Nf M χ.order (ang χ) (Real.pi / χ.order) v st N)
    {w u : B} (hw : Big M w) (h1 : Gm M w u = 1) {H : B → ℝ} (hH : IsHeight cs ω N H) {t : ℕ} {i j : B} (hij : (i = u ∧ j = w) ∨ (i = w ∧ j = u)) (hi : bit χ i = t % 2) : NotBoth cs χ ω H (t, i) (t + 3, j) := by
  have h2 := ord_two cs χ hω hM
  obtain ⟨e, m, A, hm, rfl, rfl, len⟩ := end_arm h2 G hw h1
  have hH' : Heights cs ω H := ⟨hH.1, hH.2.1⟩
  by_cases hq : ∃ q, q ≠ e m ∧ Gm M (e (m + 1)) q ^ 2 = 2 ∧ ∀ l, l ≠ e (m + 1) → Gm M q l = 0
  · obtain ⟨q, q1, q2, q3⟩ := hq
    have others : ∀ l, l ≠ e m → l ≠ q → Gm M (e (m + 1)) l = 0 := fun l l1 l2 => by
      by_contra h3
      have h4 := G.one_le h3
      have h5 := FANRAD.D3 (M := M) (e (m + 1)) l1 l2 q1.symm
      have h6 := G.D_lt (e (m + 1))
      rw [h1, q2] at h5
      nlinarith
    refine (B_rows hω hM hN hs2 G F A hm q1.symm q2 others q3).2.2 H hH' (fun a _ _ => (hH.2.2 _).le) ?_ t i j hij hi
    obtain ⟨s0, c0⟩ := FANRAD.ang_range (cs := cs) (χ := χ) hω hM
    have r1 := hH.2.2 (e (m + 1))
    have r2 := mul_nonneg (show 0 ≤ 2 * Real.sqrt 2 * Real.sin (ang χ) ^ 2 * Real.cos (ang χ) by positivity) (sub_nonneg.2 (hH.2.2 q).le)
    linarith
  · have h20 := count h2 G A hm hw h1 len hq
    have hr := FANRAD.refl_count cs χ hM
    obtain ⟨-, h3, h4, -⟩ := (unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN
    have ρ := FANRAD.rho_gt_two hω hM G.card (by omega) hN h3 h4
    exact of_excl (excluded_of_cert hω hM hN (cert_of_rho hω hM hN ρ.le _ _)) hH

include hω hM hN in
/-- **Theorem U** -/
theorem theoremU {t : ℕ} {i j : B} (hij : i ≠ j) (hadj : M i j ≠ 2) (hi : bit χ i = t % 2) (hj : bit χ j = (t + 1) % 2) (h4 : 4 ≤ χ.order) : Excluded cs χ ω N (ray cs χ ω (t, i) 0) (ray cs χ ω (t + 3, j) 0) := by
  have hc1 : 1 < Fintype.card B := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
  rcases Nat.lt_or_ge 2 (Fintype.card B) with hc | hc
  · obtain ⟨v, st, hv, he, hs2, F⟩ := data hω hM hN
    have G := FANRAD.mkDg cs hM hc (ord_two cs χ hω hM) hv he
    have g0 : Gm M i j ≠ 0 := by
      rw [show Gm M i j = FANPERRON.Gam M i j from (FANRAD.Gm_form i j).symm]; exact (Gam_ne χ).2 ⟨hij, hadj⟩
    rcases G.cases g0 with h1 | h2
    · refine excl_of hω fun H hH => ?_
      by_cases bi : Big M i
      · exact big_edge hω hM hN hs2 G F bi h1 hH (Or.inr ⟨rfl, rfl⟩) hi
      by_cases bj : Big M j
      · exact big_edge hω hM hN hs2 G F bj (by rw [G.symm]; exact h1) hH (Or.inl ⟨rfl, rfl⟩) hi
      obtain ⟨e, m, k, A, k1, k2, k3, hk⟩ := simple_in h4 G bi bj h1
      exact P_rows hω hM hs2 G F A k1 k2 k3 ⟨hH.1, hH.2.1⟩ (fun a _ _ => (hH.2.2 _).le) hk hi
    · obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
      have := multi hω hM hP he G F h2
      exact excluded_of_cert hω hM hN (two_rows hω hM hP hi hj (by linarith))
  · have hc2 : Fintype.card B = 2 := by omega
    have two : ∀ a b : B, a ≠ b → M a b = M i j := fun a b hab => by
      obtain ⟨p, q, hpq, hu⟩ := Finset.card_eq_two.1 (show (Finset.univ : Finset B).card = 2 from hc2)
      have mem : ∀ l, l = p ∨ l = q := fun l => by have := Finset.mem_univ l; rw [hu] at this; simpa using this
      rcases mem a with ha | ha <;> rcases mem b with hb | hb <;> rcases mem i with hi | hi <;> rcases mem j with hj | hj <;> subst_vars <;> first | rfl | exact absurd rfl hab | exact absurd rfl hij | exact M.symmetric _ _
    obtain ⟨-, -, -, -, -, -, h5, -⟩ := FANROWRK2.unitProof_FANROWRK2 B W M cs hM hc2 (M i j) two χ ω hω N hN
    exact (h5 (t, i) (t + 3, j) ((o1_three hω h4 hi hj).2 ⟨hij, hadj⟩)).2

end PartU

theorem unitProof_FANDELTA3 : UNIT_FANDELTA3 := by
  intro B W _ _ M _ _ cs hM χ ω hω N hN
  have main : ∀ (t : ℕ) (i j : B), i ≠ j → M i j ≠ 2 → bit χ i = t % 2 → bit χ j = (t + 3) % 2 → 4 ≤ χ.order →
      O1Pair cs χ ω (t, i) (t + 3, j) 3 ∧ Excluded cs χ ω N (ray cs χ ω (t, i) 0) (ray cs χ ω (t + 3, j) 0) := fun t i j h1 h2 h3 h4 h5 =>
    ⟨(o1_three hω h5 h3 (by omega)).2 ⟨h1, h2⟩, theoremU hω hM hN h1 h2 h3 (by omega) h5⟩
  refine ⟨?_, main, fun e k t A h1 => ⟨fun h2 h3 => lemma1 hω A h1 h2 h3, fun h2 h3 => lemma1' hω A h1 h2 h3⟩, fun hc => ?_⟩
  · rintro ⟨t, i⟩ ⟨t', j⟩ h
    obtain ⟨h1, h2, h3, -, h5, -⟩ := id h
    dsimp only at h1 h2 h3
    subst h3
    obtain ⟨h6, h7⟩ := (o1_three hω h5 h1 (by omega)).1 h
    exact (main t i j h6 h7 h1 h2 h5).2
  · obtain ⟨v, st, hv, he, hs2, F⟩ := data hω hM hN
    have G := FANRAD.mkDg cs hM hc (ord_two cs χ hω hM) hv he
    refine ⟨fun e m k A h1 hk hh H hH hr t i j hij hi => P_rows hω hM hs2 G F A h1 hk hh hH hr hij hi, fun e m q A hm hq hg hw hl => B_rows hω hM hN hs2 G F A hm hq.symm hg hw hl, fun i j h2 P hP => ?_⟩
    have h3 := multi hω hM hP he G F h2
    refine ⟨h3, fun t hi => ?_⟩
    have g0 : Gm M i j ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
    have h4 := bit_adj χ (FANRAD.adj_of_Gm g0).1 (FANRAD.adj_of_Gm g0).2
    exact two_rows hω hM hP hi (by omega) (by linarith)

end FANDELTA3
