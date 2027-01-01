/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanchar
public import Library.Steps.Signclk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CLKCHAR

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The matrix `P(m) = ( p(t_a, t_b + 1) G_ab )` of the clock `m`: `t_a` is the time of the lift of `a i` in the window of `a' j`, `t_b` the level of `a' j`. -/
noncomputable def clM (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (m : ℤ → ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => SIGNCLK.p m (time χ (a i) (num χ (a i) (a' j))) ((levIdx χ (a' j) : ℤ) + 1) * G i j

/-- `E` is the operator `diag(m)`: multiplication by `m s` on the cut space at `s`. -/
def IsDiag (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (m : ℤ → ℝ) (E : Module.End ℝ (cutSeq χ a a' G)) : Prop :=
  ∀ w s, (E w).1 s = m s • w.1 s

end Defs

/-- For every finite irreducible Coxeter system, every colouring, all
lists `a`, `a'` of two clusters with the window matrix `G`, and every real clock `m` with `m (s + (h+2)) = m s` (no other condition on `m`): -/
def UNIT_CLKCHAR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (a a' : B → B →₀ ℝ), Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
    ∀ m : ℤ → ℝ, (∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) →
      (∃! E, IsDiag χ a a' G m E) ∧
      ∀ U D E : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D → IsDiag χ a a' G m E →
        (clM χ a a' G m).det = G.det * LinearMap.det (E - (U + D))

end CLKCHAR

/-! Part 1: the matrix identity. `Q = [A a; c g]` and `Q' = [B b; d e]` are inverse to each other; `E` is a third operator. -/

namespace CLKCHAR

open Matrix

section Mat
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable {A B E : Matrix κ κ ℝ} {a b S : Matrix κ ι ℝ} {c d : Matrix ι κ ℝ} {g e P : Matrix ι ι ℝ}

/-- If `(E - A - B) S = b P` and `d S = 1 - e P`, then `det (E - (B + A)) = (-1)^N det Q' det P`. -/
theorem det_block (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hn : IsNilpotent (A * (A - E)))
    (h1 : (E - (B + A)) * S = b * P) (h2 : d * S = 1 - e * P) :
    (E - (B + A)).det = (-1) ^ Fintype.card κ * (fromBlocks B b d e).det * P.det := by
  obtain ⟨-, k1, k2, k3, k4⟩ := FANGAL.blocks hQ
  have hX : fromBlocks (E - (B + A)) b d (-e) * fromBlocks 1 S 0 (-P) = fromBlocks (E - (B + A)) 0 d 1 := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · rw [h1, Matrix.mul_neg, add_neg_cancel]
    · simp
    · rw [h2, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_add_cancel]
  have d1 := congrArg Matrix.det hX
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂] at d1
  simp only [Matrix.det_one, one_mul, mul_one, Matrix.det_neg] at d1
  have hY : fromBlocks (-1 : Matrix κ κ ℝ) 0 0 (1 : Matrix ι ι ℝ) * fromBlocks (E - (B + A)) b d (-e) * fromBlocks (1 : Matrix κ κ ℝ) 0 0 (-1 : Matrix ι ι ℝ)
      = fromBlocks B b d e * fromBlocks (1 + A * (A - E)) 0 (c * (A - E)) 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    · have q1 : B * (A * (A - E)) + b * (c * (A - E)) = A - E := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, k1, Matrix.one_mul]
      have q2 : B * (1 + A * (A - E)) + b * (c * (A - E)) = B + (A - E) := by
        rw [Matrix.mul_add, Matrix.mul_one, add_assoc, q1]
      rw [q2]
      simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]
      abel
    · simp
    · have q1 : d * (A * (A - E)) + e * (c * (A - E)) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, k3, Matrix.zero_mul]
      have q2 : d * (1 + A * (A - E)) + e * (c * (A - E)) = d := by
        rw [Matrix.mul_add, Matrix.mul_one, add_assoc, q1, add_zero]
      rw [q2]; simp
    · simp
  have d2 := congrArg Matrix.det hY
  have hN : (1 + A * (A - E)).det = 1 := by
    have := FANGAL.det_one_sub_smul hn (-1)
    rwa [neg_one_smul, sub_neg_eq_add] at this
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂] at d2
  simp only [hN, Matrix.det_one, one_mul, mul_one, Matrix.det_neg] at d2
  have s1 : ((-1 : ℝ) ^ Fintype.card κ) * (-1) ^ Fintype.card κ = 1 := by rw [← mul_pow]; simp
  calc (E - (B + A)).det = (fromBlocks (E - (B + A)) b d (-e)).det * ((-1) ^ Fintype.card ι * P.det) := d1.symm
    _ = ((-1 : ℝ) ^ Fintype.card κ * (-1) ^ Fintype.card κ) * ((fromBlocks (E - (B + A)) b d (-e)).det * ((-1) ^ Fintype.card ι * P.det)) := by rw [s1, one_mul]
    _ = (-1 : ℝ) ^ Fintype.card κ * ((-1) ^ Fintype.card κ * (fromBlocks (E - (B + A)) b d (-e)).det * (-1) ^ Fintype.card ι) * P.det := by ring
    _ = _ := by rw [d2]

end Mat

end CLKCHAR

/-! Part 2: the operators on the periodic cut sequences. -/

namespace CLKCHAR

open Module FANCHAR SIGNCLK

section Abs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]
variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

local notation "τA" => tm α ((h : ℤ) + 2)
local notation "τB" => tm β ((h : ℤ) + 2)
local notation "VVV" => VV bA bB α β h sh

/-- multiplication by `f s` at the time `s` -/
noncomputable def dg (f : ℤ → ℝ) (hf : ∀ s, f (s + ((h : ℤ) + 2)) = f s) : VVV →ₗ[ℝ] VVV where
  toFun w := ⟨fun s => f s • w.1 s, fun s => ⟨(w.2.1 s).1.smul _, (w.2.1 s).2.smul _⟩, fun s => by beta_reduce; rw [hf, w.2.2, map_smul]⟩
  map_add' v w := by ext s; simp
  map_smul' r w := Subtype.ext (funext fun s => smul_comm (f s) r (w.1 s))

/-- the series `Dn^k aL` -/
noncomputable def zz (k : ℕ) (y : ι → ℝ) : VVV := (Dn hd ^ k) (aL hd y)

theorem Dn_top (k : ℕ) (hk : h + 1 ≤ k) (w : VVV) : (Dn hd ^ k) w = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  refine Subtype.ext (funext fun s => ?_)
  rw [Dn_pow]
  refine tr_eq_zero ((B_ge hd (w.2.1 _).2).mono fun t ht => ?_)
  have hk' : (h : ℤ) ≤ n := by exact_mod_cast (by omega : h ≤ n)
  simp only [not_lt]; linarith

theorem zz_top (k : ℕ) (hk : h + 1 ≤ k) (y : ι → ℝ) : zz hd k y = 0 := Dn_top hd k hk _

theorem Dn_zz (k : ℕ) (y : ι → ℝ) : Dn hd (zz hd k y) = zz hd (k + 1) y := by
  unfold zz; rw [pow_succ', Module.End.mul_apply]

/-- the four relations in the other order -/
theorem rel [Module.Finite ℝ VVV] :
    (∀ w, Up hd (Dn hd w) + bL hd (cL w) = w) ∧ (∀ y, Up hd (aL hd y) + bL hd (gL bA bB α β h y) = 0) ∧
    (∀ w : VVV, dL (Dn hd w) + eL bA bB α β h (cL w) = 0) ∧ ∀ y, dL (aL hd y) + eL bA bB α β h (gL bA bB α β h y) = y := by
  let F : (VVV × (ι → ℝ)) →ₗ[ℝ] (VVV × (ι → ℝ)) :=
    LinearMap.prod (Dn hd ∘ₗ LinearMap.fst ℝ _ _ + aL hd ∘ₗ LinearMap.snd ℝ _ _) (cL ∘ₗ LinearMap.fst ℝ _ _ + gL bA bB α β h ∘ₗ LinearMap.snd ℝ _ _)
  let F' : (VVV × (ι → ℝ)) →ₗ[ℝ] (VVV × (ι → ℝ)) :=
    LinearMap.prod (Up hd ∘ₗ LinearMap.fst ℝ _ _ + bL hd ∘ₗ LinearMap.snd ℝ _ _) (dL ∘ₗ LinearMap.fst ℝ _ _ + eL bA bB α β h ∘ₗ LinearMap.snd ℝ _ _)
  have hF : F * F' = 1 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨w, y⟩ := x
    refine Prod.ext ?_ ?_
    · change Dn hd (Up hd w + bL hd y) + aL hd (dL w + eL bA bB α β h y) = w
      rw [map_add, map_add, add_add_add_comm, R1, R2, add_zero]
    · change cL (Up hd w + bL hd y) + gL bA bB α β h (dL w + eL bA bB α β h y) = y
      rw [map_add, map_add, add_add_add_comm, R3, R4, zero_add]
  have hF' : F' * F = 1 := by
    have hs : Function.Surjective F := fun x => ⟨F' x, LinearMap.congr_fun hF x⟩
    have hi := LinearMap.injective_iff_surjective.mpr hs
    exact LinearMap.ext fun x => hi (LinearMap.congr_fun hF (F x))
  have key : ∀ w y, Up hd (Dn hd w + aL hd y) + bL hd (cL w + gL bA bB α β h y) = w ∧ dL (Dn hd w + aL hd y) + eL bA bB α β h (cL w + gL bA bB α β h y) = y := fun w y => by
    have := LinearMap.congr_fun hF' (w, y)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  refine ⟨fun w => ?_, fun y => ?_, fun w => ?_, fun y => ?_⟩
  · simpa using (key w 0).1
  · simpa using (key 0 y).1
  · simpa using (key w 0).2
  · simpa using (key 0 y).2

variable {m : ℤ → ℝ} (hm : ∀ s, m (s + ((h : ℤ) + 2)) = m s)

/-- multiplication of the row labels by a periodic function of their times -/
theorem ins_mul (b : Basis (ι × ℤ) ℝ H) (γ : ι → ℤ) {f : ℤ → ℝ} (hf : ∀ s, f (s + ((h : ℤ) + 2)) = f s) (s : ℤ) (x : ι → ℝ) :
    ins b γ (h + 2) s (fun i => f (γ i) * x i) = f s • ins b γ (h + 2) s x := by
  rw [ins_apply, ins_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hdv
  · obtain ⟨k, hk⟩ := hdv
    have : f s = f (γ j) := by
      rw [show s = γ j + k * ((h : ℤ) + 2) by linarith [mul_comm ((h : ℤ) + 2) k]]
      exact per_mul hf _ _
    rw [this, smul_smul]
  · rw [smul_zero]

theorem bL_mul {f : ℤ → ℝ} (hf : ∀ s, f (s + ((h : ℤ) + 2)) = f s) (x : ι → ℝ) (s : ℤ) :
    (bL hd (fun i => f (α i) * x i)).1 s = f (s - 1) • (bL hd x).1 s := by
  change tr bB τB (fun t => s ≤ t) (ins bA α (h + 2) (s - 1) fun i => f (α i) * x i) = f (s - 1) • tr bB τB (fun t => s ≤ t) (ins bA α (h + 2) (s - 1) x)
  rw [ins_mul bA α hf, map_smul]

theorem eL_mul {f : ℤ → ℝ} (hf : ∀ s, f (s + ((h : ℤ) + 2)) = f s) (x : ι → ℝ) (j : ι) :
    eL bA bB α β h (fun i => f (α i) * x i) j = f (β j) * eL bA bB α β h x j := by
  change bB.repr (ins bA α (h + 2) (β j) fun i => f (α i) * x i) (j, 0) = f (β j) * bB.repr (ins bA α (h + 2) (β j) x) (j, 0)
  rw [ins_mul bA α hf, map_smul]; rfl

/-- The operator `S = Σ_k diag(p(s, s+k+1)) Dn^k aL`. -/
noncomputable def SS : (ι → ℝ) →ₗ[ℝ] VVV :=
  ∑ k ∈ Finset.range (h + 2), dg (fun s => vbr m s (k + 1)) (fun s => vbr_per hm s (k + 1)) ∘ₗ (Dn hd ^ k) ∘ₗ aL hd

/-- The operator of the matrix `P(m)`. -/
noncomputable def PP (bA bB : Basis (ι × ℤ) ℝ H) (hd : Dat bA bB α β h sh) (m : ℤ → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun y i := vbr m (α i) 1 * gL bA bB α β h y i + ∑ k ∈ Finset.range (h + 1), vbr m (α i) (k + 2) * cL (zz hd k y) i
  map_add' x y := by
    funext i
    simp only [zz, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' r x := by
    funext i
    simp only [zz, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring

theorem SS_apply (y : ι → ℝ) (s : ℤ) : (SS hd hm y).1 s = ∑ k ∈ Finset.range (h + 2), vbr m s (k + 1) • (zz hd k y).1 s := by
  unfold SS
  rw [LinearMap.sum_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

theorem PP_eq (y : ι → ℝ) : PP bA bB hd m y = (fun i => vbr m (α i) 1 * gL bA bB α β h y i) + ∑ k ∈ Finset.range (h + 1), fun i => vbr m (α i) (k + 2) * cL (zz hd k y) i := by
  funext i
  rw [Pi.add_apply, Finset.sum_apply]; rfl

/-- `(diag(m) - (Up + Dn)) S = bL P`. -/
theorem rel1 [Module.Finite ℝ VVV] (y : ι → ℝ) : dg m hm (SS hd hm y) - (Up hd (SS hd hm y) + Dn hd (SS hd hm y)) = bL hd (PP bA bB hd m y) := by
  obtain ⟨r1, r2, -, -⟩ := rel hd
  refine Subtype.ext (funext fun s => ?_)
  have hDn : (Dn hd (SS hd hm y)).1 s = ∑ k ∈ Finset.range (h + 1), vbr m (s + 1) k • (zz hd k y).1 s := by
    rw [Dn_apply, SS_apply, map_sum]
    have e1 : ∀ k ∈ Finset.range (h + 2), tr bA τA (fun t => t < s) (vbr m (s + 1) (k + 1) • (zz hd k y).1 (s + 1)) = vbr m (s + 1) (k + 1) • (zz hd (k + 1) y).1 s := by
      intro k _
      rw [map_smul, ← Dn_zz]; rfl
    rw [Finset.sum_congr rfl e1]
    have e2 := Finset.sum_range_succ' (fun k => vbr m (s + 1) k • (zz hd k y).1 s) (h + 2)
    have e3 := Finset.sum_range_succ (fun k => vbr m (s + 1) k • (zz hd k y).1 s) (h + 2)
    have e4 := Finset.sum_range_succ (fun k => vbr m (s + 1) k • (zz hd k y).1 s) (h + 1)
    have z1 : (zz hd (h + 1) y).1 s = 0 := by rw [zz_top hd _ le_rfl]; rfl
    have z2 : (zz hd (h + 2) y).1 s = 0 := by rw [zz_top hd _ (by omega)]; rfl
    have z0 : vbr m (s + 1) 0 = 0 := rfl
    simp only [z1, z2, z0, smul_zero, zero_smul, add_zero] at e2 e3 e4
    rw [← e2, e3, e4]
  have hUp : (Up hd (SS hd hm y)).1 s = ∑ k ∈ Finset.range (h + 1), vbr m (s - 1) (k + 2) • ((zz hd k y).1 s - (bL hd (cL (zz hd k y))).1 s)
      - vbr m (s - 1) 1 • (bL hd (gL bA bB α β h y)).1 s := by
    rw [Up_apply, SS_apply, map_sum]
    have e1 : ∀ k ∈ Finset.range (h + 2), tr bB τB (fun t => s ≤ t) (vbr m (s - 1) (k + 1) • (zz hd k y).1 (s - 1)) = vbr m (s - 1) (k + 1) • (Up hd (zz hd k y)).1 s := by
      intro k _
      rw [map_smul]; rfl
    rw [Finset.sum_congr rfl e1, Finset.sum_range_succ' _ (h + 1)]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (sub_eq_add_neg _ _).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Dn_zz, show Up hd (Dn hd (zz hd k y)) = zz hd k y - bL hd (cL (zz hd k y)) from eq_sub_of_add_eq (r1 _)]; rfl
    · have : Up hd (zz hd 0 y) = -bL hd (gL bA bB α β h y) := eq_neg_of_add_eq_zero_left (by simpa [zz] using r2 y)
      rw [this, ← smul_neg]; rfl
  have hE : (dg m hm (SS hd hm y)).1 s = ∑ k ∈ Finset.range (h + 1), (m s * vbr m s (k + 1)) • (zz hd k y).1 s := by
    change m s • (SS hd hm y).1 s = _
    have z1 : (zz hd (h + 1) y).1 s = 0 := by rw [zz_top hd _ le_rfl]; rfl
    rw [SS_apply, Finset.sum_range_succ, z1, smul_zero, add_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  have hR : (bL hd (PP bA bB hd m y)).1 s = vbr m (s - 1) 1 • (bL hd (gL bA bB α β h y)).1 s
      + ∑ k ∈ Finset.range (h + 1), vbr m (s - 1) (k + 2) • (bL hd (cL (zz hd k y))).1 s := by
    rw [PP_eq, map_add, map_sum]
    change (bL hd _).1 s + ((∑ k ∈ Finset.range (h + 1), bL hd _ : VVV) : ℤ → H) s = _
    rw [bL_mul hd (f := fun t => vbr m t 1) (fun t => vbr_per hm t 1), AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => bL_mul hd (f := fun t => vbr m t (k + 2)) (fun t => vbr_per hm t (k + 2)) _ _
  change (dg m hm (SS hd hm y)).1 s - ((Up hd (SS hd hm y)).1 s + (Dn hd (SS hd hm y)).1 s) = _
  rw [hDn, hUp, hE, hR]
  have hs : ∑ k ∈ Finset.range (h + 1), (m s * vbr m s (k + 1)) • (zz hd k y).1 s
      = ∑ k ∈ Finset.range (h + 1), vbr m (s - 1) (k + 2) • ((zz hd k y).1 s - (bL hd (cL (zz hd k y))).1 s)
        + ∑ k ∈ Finset.range (h + 1), vbr m (s + 1) k • (zz hd k y).1 s
        + ∑ k ∈ Finset.range (h + 1), vbr m (s - 1) (k + 2) • (bL hd (cL (zz hd k y))).1 s := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := vbr_left m k (s - 1)
    rw [sub_add_cancel, show s - 1 + 2 = s + 1 by ring] at e
    rw [show m s * vbr m s (k + 1) = vbr m (s - 1) (k + 2) + vbr m (s + 1) k by rw [e]; ring, smul_sub, add_smul]
    abel
  rw [hs]; abel

/-- `dL S = 1 - eL P`. -/
theorem rel2 [Module.Finite ℝ VVV] (y : ι → ℝ) : dL (SS hd hm y) = y - eL bA bB α β h (PP bA bB hd m y) := by
  obtain ⟨-, -, r3, r4⟩ := rel hd
  funext j
  have e0 : dL (SS hd hm y) j = ∑ k ∈ Finset.range (h + 2), vbr m (β j) (k + 1) * dL (zz hd k y) j := by
    change bB.repr ((SS hd hm y).1 (β j)) (j, 0) = _
    rw [SS_apply, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; rfl
  have e1 : eL bA bB α β h (PP bA bB hd m y) j = vbr m (β j) 1 * eL bA bB α β h (gL bA bB α β h y) j
      + ∑ k ∈ Finset.range (h + 1), vbr m (β j) (k + 2) * eL bA bB α β h (cL (zz hd k y)) j := by
    rw [PP_eq, map_add, map_sum, Pi.add_apply, Finset.sum_apply, eL_mul (f := fun t => vbr m t 1) (fun t => vbr_per hm t 1)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => eL_mul (f := fun t => vbr m t (k + 2)) (fun t => vbr_per hm t (k + 2)) _ _
  have e2 : dL (zz hd 0 y) j = y j - eL bA bB α β h (gL bA bB α β h y) j := by
    have := congrFun (r4 y) j
    rw [Pi.add_apply] at this
    have h0 : zz hd 0 y = aL hd y := by simp [zz]
    rw [h0]; linarith
  have e3 : ∀ k, dL (zz hd (k + 1) y) j = -eL bA bB α β h (cL (zz hd k y)) j := fun k => by
    have := congrFun (r3 (zz hd k y)) j
    rw [Pi.add_apply, Pi.zero_apply, Dn_zz] at this
    linarith
  rw [e0, Finset.sum_range_succ' _ (h + 1), Pi.sub_apply, e1, e2, show vbr m (β j) (0 + 1) = 1 from rfl]
  have e4 : ∑ k ∈ Finset.range (h + 1), vbr m (β j) (k + 1 + 1) * dL (zz hd (k + 1) y) j
      = -∑ k ∈ Finset.range (h + 1), vbr m (β j) (k + 2) * eL bA bB α β h (cL (zz hd k y)) j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [e3]; ring
  rw [e4]; ring

/-- `Dn (Dn - diag(m))` moves the lower end of the support, so it is nilpotent. -/
theorem nil : IsNilpotent (Dn hd * (Dn hd - dg m hm)) := by
  have key : ∀ (n : ℕ) (w : VVV) (s : ℤ), Sup bA τA (fun t => s - h + n ≤ t) ((((Dn hd * (Dn hd - dg m hm)) ^ n : Module.End ℝ VVV) w).1 s) := by
    intro n
    induction n with
    | zero => intro w s; simpa using B_ge hd (w.2.1 s).2
    | succ n ih =>
      intro w s
      rw [pow_succ', Module.End.mul_apply]
      set x := ((Dn hd * (Dn hd - dg m hm)) ^ n : Module.End ℝ VVV) w with hx
      have hx' : ∀ s, Sup bA τA (fun t => s - h + n ≤ t) (x.1 s) := fun s => ih w s
      change Sup bA τA _ (tr bA τA (fun t => t < s) (tr bA τA (fun t => t < s + 1) (x.1 (s + 1 + 1)) - m (s + 1) • x.1 (s + 1)))
      refine sup_tr_and (Sup.sub (sup_tr_and ((hx' _).mono fun t ht => ?_)) (((hx' _).smul _).mono fun t ht => ?_))
      · push_cast; linarith
      · push_cast; linarith
  refine ⟨h, LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)⟩
  have k1 := key h w s
  refine Sup.disj (b := bA) (S := fun t => t < s) ((((Dn hd * (Dn hd - dg m hm)) ^ h : Module.End ℝ VVV) w).2.1 s).1 (k1.mono fun t ht => ?_)
  simp only [not_lt]; linarith

variable {G : Matrix ι ι ℝ} {κ : ι → ι → ℤ}

/-- the coefficient of a row label in the labels of the columns at the distance `n` -/
theorem insc (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) (i j : ι) (n : ℤ) :
    bA.repr (ins bB β (h + 2) (α i + n) (Pi.single j 1)) (i, 0) = if n = β j - (α i + κ i j * ((h : ℤ) + 2)) then G i j else 0 := by
  rw [ins_single]
  by_cases hdv : ((h : ℤ) + 2) ∣ α i + n - β j
  · rw [ite_eq_left hdv, hG]
    obtain ⟨k, hk⟩ := hdv
    have hk' : (α i + n - β j) / ((h : ℤ) + 2) = k := by rw [hk, Int.mul_ediv_cancel_left _ (Lp h).ne']
    rw [hk']
    by_cases h1 : (0 : ℤ) = k + κ i j
    · rw [ite_eq_left h1, ite_eq_left]
      have : k = -κ i j := by linarith
      rw [this] at hk
      linarith [mul_comm ((h : ℤ) + 2) (κ i j)]
    · rw [ite_eq_right h1, ite_eq_right]
      intro h2
      apply h1
      have h3 : ((h : ℤ) + 2) * (k + κ i j) = 0 := by rw [mul_add, ← hk, h2]; ring
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 (Lp h).ne'
      · exact h4.symm
  · rw [ite_eq_right hdv, ite_eq_right, map_zero, Finsupp.zero_apply]
    intro h2
    exact hdv ⟨-κ i j, by rw [h2]; ring⟩

theorem zz_apply (k : ℕ) (y : ι → ℝ) (s : ℤ) : (zz hd k y).1 s = tr bA τA (fun t => t < s) (ins bB β (h + 2) (s + k) y) := by
  unfold zz
  cases k with
  | zero => rw [pow_zero, Module.End.one_apply, Nat.cast_zero, add_zero]; rfl
  | succ k =>
    rw [Dn_pow]
    change tr bA τA (fun t => t < s) (tr bA τA (fun t => t < s + (k + 1)) (ins bB β (h + 2) (s + (k + 1)) y)) = _
    rw [tr_tr _ _ fun t ht => by linarith, Nat.cast_succ]

/-- the coefficients of `P(m)` -/
theorem PP_coef (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) (m : ℤ → ℝ) (i j : ι) :
    PP bA bB hd m (Pi.single j 1) i = vbr m (α i) (β j + 1 - (α i + κ i j * ((h : ℤ) + 2))).toNat * G i j := by
  have c0 : gL bA bB α β h (Pi.single j 1) i = if ((0 : ℕ) : ℤ) = β j - (α i + κ i j * ((h : ℤ) + 2)) then G i j else 0 := by
    have := insc (α := α) (β := β) (h := h) hG i j 0
    rw [add_zero] at this
    exact this
  have c1 : ∀ k : ℕ, cL (zz hd k (Pi.single j 1)) i = if ((k + 1 : ℕ) : ℤ) = β j - (α i + κ i j * ((h : ℤ) + 2)) then G i j else 0 := fun k => by
    change bA.repr ((zz hd k (Pi.single j 1)).1 (α i + 1)) (i, 0) = _
    rw [zz_apply, repr_tr, ite_eq_left (show tm α ((h : ℤ) + 2) (i, 0) < α i + 1 by simp [tm]), show α i + 1 + (k : ℤ) = α i + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    exact insc (α := α) (β := β) (h := h) hG i j _
  change vbr m (α i) 1 * gL bA bB α β h (Pi.single j 1) i + ∑ k ∈ Finset.range (h + 1), vbr m (α i) (k + 2) * cL (zz hd k (Pi.single j 1)) i = _
  rw [c0]
  simp only [c1]
  have hsum := Finset.sum_range_succ' (fun k : ℕ => vbr m (α i) (k + 1) * if ((k : ℕ) : ℤ) = β j - (α i + κ i j * ((h : ℤ) + 2)) then G i j else 0) (h + 1)
  rw [add_comm]
  refine hsum.symm.trans ?_
  by_cases h0 : G i j = 0
  · rw [h0]; simp
  have hb := hd.BA (j, 0) (i, κ i j) (by rw [hG]; simpa using h0)
  simp only [tm, zero_mul, add_zero] at hb
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = β j - (α i + κ i j * ((h : ℤ) + 2)) := ⟨(β j - (α i + κ i j * ((h : ℤ) + 2))).toNat, by rw [Int.toNat_of_nonneg]; linarith [hb.1]⟩
  have hnh : n < h + 2 := by
    have : (n : ℤ) ≤ h := by rw [hn]; linarith [hb.2]
    omega
  rw [Finset.sum_eq_single n]
  · rw [ite_eq_left hn, show (β j + 1 - (α i + κ i j * ((h : ℤ) + 2))).toNat = n + 1 by omega]
  · intro k _ hk
    rw [ite_eq_right, mul_zero]
    rw [← hn]; exact fun e => hk (by exact_mod_cast e)
  · intro hh; exact absurd (Finset.mem_range.mpr hnh) hh

include hd in

theorem det_clock [Module.Finite ℝ VVV] (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) :
    (Matrix.of fun i j => vbr m (α i) (β j + 1 - (α i + κ i j * ((h : ℤ) + 2))).toNat * G i j).det = G.det * LinearMap.det (dg m hm - (Up hd + Dn hd)) := by
  let bv := Module.finBasis ℝ VVV
  let bs := Pi.basisFun ℝ ι
  have hQ : Matrix.fromBlocks (LinearMap.toMatrix bv bv (Dn hd)) (LinearMap.toMatrix bs bv (aL hd)) (LinearMap.toMatrix bv bs cL) (LinearMap.toMatrix bs bs (gL bA bB α β h)) *
      Matrix.fromBlocks (LinearMap.toMatrix bv bv (Up hd)) (LinearMap.toMatrix bs bv (bL hd)) (LinearMap.toMatrix bv bs dL) (LinearMap.toMatrix bs bs (eL bA bB α β h)) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [← LinearMap.toMatrix_comp, ← map_add]
    congr 1
    · rw [show Dn hd ∘ₗ Up hd + aL hd ∘ₗ dL = LinearMap.id from LinearMap.ext (R1 hd), LinearMap.toMatrix_id]
    · rw [show Dn hd ∘ₗ bL hd + aL hd ∘ₗ eL bA bB α β h = 0 from LinearMap.ext (R2 hd), map_zero]
    · rw [show cL ∘ₗ Up hd + gL bA bB α β h ∘ₗ dL = 0 from LinearMap.ext (R3 hd), map_zero]
    · rw [show cL ∘ₗ bL hd + gL bA bB α β h ∘ₗ eL bA bB α β h = LinearMap.id from LinearMap.ext (R4 hd), LinearMap.toMatrix_id]
  have hnil : ∀ f : VVV →ₗ[ℝ] VVV, IsNilpotent f → IsNilpotent (LinearMap.toMatrix bv bv f) := fun f hf => by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, by rw [LinearMap.toMatrix_pow, hn, map_zero]⟩
  -- the block identity for this clock
  have main := det_block (E := LinearMap.toMatrix bv bv (dg m hm)) (S := LinearMap.toMatrix bs bv (SS hd hm)) (P := LinearMap.toMatrix bs bs (PP bA bB hd m)) hQ
    (by
      have := hnil _ (nil hd hm)
      rw [Module.End.mul_eq_comp, LinearMap.toMatrix_comp bv bv bv] at this
      rw [show LinearMap.toMatrix bv bv (Dn hd) - LinearMap.toMatrix bv bv (dg m hm) = LinearMap.toMatrix bv bv (Dn hd - dg m hm) from
        (map_sub (LinearMap.toMatrix bv bv) (Dn hd) (dg m hm)).symm]
      exact this)
    (by
      rw [← map_add, ← map_sub, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
      congr 1
      exact LinearMap.ext (rel1 hd hm))
    (by
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (v₁ := bs), ← map_sub]
      congr 1
      exact LinearMap.ext (rel2 hd hm))
  -- the sign and the determinant of `G`
  have hA := hnil _ (Dn_nil hd)
  have hT : (FANGAL.T (LinearMap.toMatrix bv bv (Dn hd)) (LinearMap.toMatrix bs bv (aL hd)) (LinearMap.toMatrix bv bs cL) (LinearMap.toMatrix bs bs (gL bA bB α β h)) 1) = G := by
    ext i j
    let S : (ι → ℝ) →ₗ[ℝ] VVV := bs.constr ℝ fun j => ser hd 1 j
    have hS : (1 - (1 : ℝ) • LinearMap.toMatrix bv bv (Dn hd)) * LinearMap.toMatrix bs bv S = LinearMap.toMatrix bs bv (aL hd) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← LinearMap.toMatrix_comp, ← map_smul, ← map_sub]
      congr 1
      refine bs.ext fun j => ?_
      have := ser_eq hd 1 j
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, S, Basis.constr_basis]
      rw [this, Pi.basisFun_apply]
    have hu : IsUnit (1 - (1 : ℝ) • LinearMap.toMatrix bv bv (Dn hd)).det := by rw [FANGAL.det_one_sub_smul hA]; exact isUnit_one
    have hS' : (1 - (1 : ℝ) • LinearMap.toMatrix bv bv (Dn hd))⁻¹ * LinearMap.toMatrix bs bv (aL hd) = LinearMap.toMatrix bs bv S := by
      rw [← hS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    unfold FANGAL.T
    rw [Matrix.mul_assoc, hS', ← LinearMap.toMatrix_comp, Matrix.add_apply, Matrix.smul_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_repr, LinearMap.comp_apply, smul_eq_mul]
    rw [show S (bs j) = ser hd 1 j from Basis.constr_basis _ _ _ _, show (bs j : ι → ℝ) = Pi.single j 1 from Pi.basisFun_apply _ _ _]
    rw [coef hd hG one_ne_zero i j, one_zpow, mul_one]
  have hG' := FANGAL.det_T hQ hA (hnil _ (Up_nil hd)) one_ne_zero
  rw [hT] at hG'
  have hQd := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_one] at hQd
  have hP : LinearMap.toMatrix bs bs (PP bA bB hd m) = Matrix.of fun i j => vbr m (α i) (β j + 1 - (α i + κ i j * ((h : ℤ) + 2))).toNat * G i j := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, show (bs j : ι → ℝ) = Pi.single j 1 from Pi.basisFun_apply _ _ _, PP_coef hd hG]; rfl
  rw [← map_add, ← map_sub, LinearMap.det_toMatrix, hP] at main
  have s1 : ((-1 : ℝ) ^ Fintype.card (Fin (Module.finrank ℝ VVV))) * (-1) ^ Fintype.card (Fin (Module.finrank ℝ VVV)) = 1 := by rw [← mul_pow]; simp
  rw [main, hG']
  set q := (Matrix.fromBlocks (LinearMap.toMatrix bv bv (Dn hd)) (LinearMap.toMatrix bs bv (aL hd)) (LinearMap.toMatrix bv bs cL) (LinearMap.toMatrix bs bs (gL bA bB α β h))).det
  set q' := (Matrix.fromBlocks (LinearMap.toMatrix bv bv (Up hd)) (LinearMap.toMatrix bs bv (bL hd)) (LinearMap.toMatrix bv bs dL) (LinearMap.toMatrix bs bs (eL bA bB α β h))).det
  set r := (Matrix.of fun i j => vbr m (α i) (β j + 1 - (α i + κ i j * ((h : ℤ) + 2))).toNat * G i j).det
  calc r = (((-1 : ℝ) ^ Fintype.card (Fin (Module.finrank ℝ VVV))) * (-1) ^ Fintype.card (Fin (Module.finrank ℝ VVV))) * (q * q') * r := by rw [s1, hQd, one_mul, one_mul]
    _ = _ := by ring

end Abs

end CLKCHAR

namespace CLKCHAR

open Module F1 F16 F74 FANCHAR
open HXT41 (levIdx)

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

set_option maxHeartbeats 800000 in
include hM in
/-- the identity for one ordered pair of lists -/
theorem clock_main {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G)
    {m : ℤ → ℝ} (hm : ∀ s, m (s + ((χ.order : ℤ) + 2)) = m s) :
      (∃! E, IsDiag χ a a' G m E) ∧
      ∀ U D E : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D → IsDiag χ a a' G m E →
        (clM χ a a' G m).det = G.det * LinearMap.det (E - (U + D)) := by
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
  have hsA : ∀ S w, w ∈ spA χ a S ↔ Sup bA (tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spA
    rw [show (eA : B × ℤ → HH B) = bA from funext fun p => (hA p).symm]; rfl
  have hsB : ∀ S w, w ∈ spB χ a a' G S ↔ Sup bB (tm (fun j => (levIdx χ (a' j) : ℤ)) (χ.order + 2)) (fun t => t ∈ S) w := fun S w => by
    rw [← mem_sp]; unfold spB
    rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]; rfl
  have hcut : cutSeq χ a a' G = VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    ext w
    refine and_congr (forall_congr' fun s => ?_) Iff.rfl
    unfold cut; rw [Submodule.mem_inf, hsA, hsB]; rfl
  -- a vector of the cut space in the complement is zero
  have hz : ∀ s x, InV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order s x → x ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s) → x = 0 := by
    intro s x hx hx2
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx2
    rw [hsB] at hy; rw [hsA] at hz
    have z0 : z = 0 := by
      refine Sup.disj (b := bA) (S := fun t => t ∈ Set.Ici s) hz ?_
      have := hx.1.sub (B_lt hd hy)
      rw [add_sub_cancel_left] at this
      exact this.mono fun t ht => by simpa using ht
    subst z0
    rw [add_zero] at hx ⊢
    exact Sup.disj (b := bB) (S := fun t => t ∈ Set.Iio s) hy (hx.2.mono fun t ht => by simpa using ht)
  unfold IsUp IsDn IsDiag
  rw [hcut]
  have hfin : Module.Finite ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)) := fin hd
  have upu : ∀ U : Module.End ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)),
      (∀ w s, w.1 (s - 1) - (U w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) → U = Up hd := by
    intro U hU
    refine LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)
    have h1 := Submodule.sub_mem _ (Submodule.mem_sup_left ((hsB (Set.Iio s) _).2 (concl hd w s).1) : _ ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) (hU w s)
    rw [sub_sub_sub_cancel_left] at h1
    exact sub_eq_zero.1 (hz s _ ⟨((U w).2.1 s).1.sub ((Up hd w).2.1 s).1, ((U w).2.1 s).2.sub ((Up hd w).2.1 s).2⟩ h1)
  have dnu : ∀ U : Module.End ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)),
      (∀ w s, w.1 (s + 1) - (U w).1 s ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) → U = Dn hd := by
    intro U hU
    refine LinearMap.ext fun w => Subtype.ext (funext fun s => ?_)
    have h1 := Submodule.sub_mem _ (Submodule.mem_sup_right ((hsA (Set.Ici s) _).2 (concl hd w s).2) : _ ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)) (hU w s)
    rw [sub_sub_sub_cancel_left] at h1
    exact sub_eq_zero.1 (hz s _ ⟨((U w).2.1 s).1.sub ((Dn hd w).2.1 s).1, ((U w).2.1 s).2.sub ((Dn hd w).2.1 s).2⟩ h1)
  have dgu : ∀ E : Module.End ℝ (VV bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B)),
      (∀ w s, (E w).1 s = m s • w.1 s) → E = dg m hm := fun E hE =>
    LinearMap.ext fun w => Subtype.ext (funext fun s => hE w s)
  refine ⟨⟨dg m hm, fun w s => rfl, dgu⟩, fun U D E hU hD hE => ?_⟩
  obtain rfl := upu U hU
  obtain rfl := dnu D hD
  obtain rfl := dgu E hE
  have key := det_clock hd hm (G := G) (κ := κ) (fun i j m m' => ?_)
  · rw [← key]
    congr 1
    ext i j
    change SIGNCLK.p m (time χ (a i) (num χ (a i) (a' j))) ((levIdx χ (a' j) : ℤ) + 1) * G i j = _
    unfold SIGNCLK.p
    rw [show time χ (a i) (num χ (a i) (a' j)) = (levIdx χ (a i) : ℤ) + κ i j * ((χ.order : ℤ) + 2) from rfl, SIGNCLK.vbr_per_mul hm]
    rfl
  · rw [hB, eB, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply]
      by_cases hc : m' = m + κ i j
      · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]; simp
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Prod.mk.inj h).2.symm)]; simp
    · intro i' _ hne
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hne (Prod.mk.inj h).1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

end Main

end CLKCHAR

theorem CLKCHAR.unitProof_CLKCHAR : CLKCHAR.UNIT_CLKCHAR :=
  fun _ _ _ _ _ _ _ cs hM χ _ _ ha ha' _ hG _ hm => CLKCHAR.clock_main cs χ hM ha ha' hG hm
