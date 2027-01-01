/-
Source. W. J. Cahill, the paper on doubled cluster fans, the proposition on
sufficiency and its appendix, and the arm recurrences of the section on the test vector. Adapted portions
of Library.Steps.Fanstartall and Fanrad, copyright 2026 W. J. Cahill,
released under Apache 2.0.

Proof in words. Compare the given heights directly with positive scalar
sequences on arms. The Perron vector orients the comparisons. Two arms
pointing at one another would force opposite strict inequalities. At the
minimum height relative to the Perron vector on rows of squared norm at
least three, a simple neighbour supplies more than the largest possible
loss at the other entries if the order exceeds six. This contradicts
the strict row inequality after summation. The resulting bound on the
order gives the scalar estimate for the deformation in Fanstartall.
Apply that deformation to the given height and use the strictness and
polytope criteria. The spectral equivalences then follow from Fano3.

Fidelity. The weights, N, height hypothesis and all four conclusions have
the library normalization. Local row comparisons replace the reflection
count obstruction in Step 13. No choice of a Coxeter type is required.
The final statement spells out the quantifiers over both tight rays.
Lean checks this clause by unfolding FANO3.AllPairs.
-/
module

public import Library.Steps.Fanstartall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace UniformSuff
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight O1 Below)
open FANTIGHT (CondE Common)
open FANTHM2 (Mid ConvexHeight)
open FANO3 (AllPairs)
open FANSTART
open FANRAD

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Application
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)
    {H : B → ℝ} (hH : IsHeight cs ω N H)

include hω hM hk hN hH in
theorem alongPath (hc : 3 ≤ Fintype.card B) (h6 : χ.order ≤ 6) :
    CondE χ H ∧ Mid cs χ ω k H ∧ AllPairs cs χ ω k H ∧ ConvexHeight cs χ ω k H := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have hHs : ∀ j, H (st j) = H j := fun j => by
    obtain ⟨q, hq⟩ : ∃ q, bit χ j = (q + χ.order) % 2 := ⟨bit χ j + χ.order, by have := bit_le χ j; omega⟩
    have h3 := hs2 j q hq
    refine hH.2.1 j (st j) ((xw cs χ q)⁻¹ * xw cs χ (q + χ.order)) ?_
    unfold lv at h3
    rw [F16.Glue.geometricRepresentation_mul_apply, h3, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]
  obtain ⟨κ, l, m, D, V⟩ := ndata hω hM hs1 hs2 hc h6
  have h4 : (4 : ℝ) ≤ χ.order := by exact_mod_cast D.h4
  have h6' : (χ.order : ℝ) ≤ 6 := by exact_mod_cast h6
  have hθ := ang_pos χ
  have hθ2 := ang_mul χ
  have hπ := Real.pi_pos
  have hθ6 : ang χ ≤ Real.pi / 6 := by nlinarith
  have hK : InK χ.order (FANPERRON.Gam M) st κ l (ang χ) H := ⟨hH.1, hHs, fun i => by
    have h1 := (V i).link hω hM hs1 hs2 hN hHs
    have hk1 := D.k1 i
    have hk2 : 2 * (κ i : ℝ) ≤ χ.order := by exact_mod_cast D.k2 i
    have hk0 : (0 : ℝ) ≤ κ i := by positivity
    rw [show κ i - 1 + 1 = κ i by omega] at h1
    rw [← h1]
    refine mul_pos (mul_pos (D.mp i) (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)) (by have := hH.2.2 i; linarith)⟩
  obtain ⟨Hf, e, hcont, hall⟩ := D.path (b := ang χ) (by
      have h1 : ang χ < Real.pi / χ.order := by rw [lt_div_iff₀ (by linarith)]; nlinarith
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le (by rw [div_le_iff₀ (by linarith)]; nlinarith) h1
      linarith) hθ (by nlinarith) (by
      have hs : Real.sin (ang χ) ≤ 1 / 2 := by rw [← Real.sin_pi_div_six]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ6
      have hs0 : 0 ≤ Real.sin (ang χ) := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith)
      have hc0 : 0 < Real.cos (ang χ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hx0 : 0 ≤ (χ.order : ℝ) / 2 - 2 := by linarith
      have hx1 : (χ.order : ℝ) / 2 - 2 ≤ 1 := by linarith
      have h1 : Real.cos (ang χ) ≤ Real.cos (((χ.order : ℝ) / 2 - 2) * ang χ) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
      have h2 := Real.sin_sq_add_cos_sq (ang χ)
      nlinarith [mul_le_mul_of_nonneg_left h1 hc0.le, mul_le_mul_of_nonneg_right hx1 hs0]) hK
  obtain ⟨f, hf, hv, hs⟩ := convex_of_path cs χ hω hM hk hs1 hs2
    ⟨D.stst, D.nn, D.k1, D.k2⟩ V hH.2.1 e hcont hall
  exact ⟨FANO3.o3 hω hM hN hH.1 hH.2.1 hH.2.2, FANO3.polytope hω hM hk hN hH hf hv
    (FANO3.conv hω hM hk hN H hH f hf hv hs)⟩
end Application

section Comparison
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    {v H : B → ℝ} {st : B → B} {N : Matrix B B ℝ} {h : ℕ} {θ ψ : ℝ}
    (G : Dg M v (2 * Real.cos ψ)) (F : Nf M h θ ψ v st N)
    (h7 : 7 ≤ h) (ht : ((h : ℝ) + 2) * θ = Real.pi) (hp : (h : ℝ) * ψ = Real.pi)
    (pos : ∀ i, 0 < H i) (sym : ∀ i, H (st i) = H i)
    (row : ∀ i, ∑ j, N i j * H j < 2 * H i)
    {e : ℕ → B} {m : ℕ}

include F h7 ht pos sym row in
/-- Strict comparison at the last step of any prefix. -/
theorem compareEnd (A : Arm M e m) (hm : 1 ≤ m) (mh : 2 * m ≤ h)
    (y : ℕ → ℝ) (yz : y 0 = 0) (yp : ∀ i, 1 ≤ i → i ≤ m → 0 < y i)
    (yr : ∀ k : ℕ, 2 * Real.sin ((k + 2 : ℝ) * θ) * y (k + 1) ≤
      Real.sin ((k + 1 : ℝ) * θ) * y (k + 2) + Real.sin ((k + 3 : ℝ) * θ) * y k +
        2 * Real.sin θ * y 1) :
    H (e (m + 1)) * y m < H (e m) * y (m + 1) := by
  classical
  have p := ang0 ht
  have sp : ∀ j : ℕ, 1 ≤ j → j ≤ h + 1 → 0 < Real.sin ((j : ℝ) * θ) := by
    intro j h1 h2
    have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ h + 1 := by exact_mod_cast h2
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  obtain ⟨a, ha, lo⟩ := Finset.exists_min_image (Finset.Icc 1 m)
    (fun i => H (e i) / y i) ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩⟩
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp ha
  by_contra! bad
  let t := H (e a) / y a
  have tp : 0 < t := div_pos (pos _) (yp _ a1 (by omega))
  have eq : t * y a = H (e a) := div_mul_cancel₀ _ (yp _ a1 (by omega)).ne'
  have low : ∀ i, 1 ≤ i → i ≤ m + 1 → t * y i ≤ H (e i) := by
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h2 with rfl | hi
    · by_cases z : 0 ≤ y (m + 1)
      · have hlt : t ≤ H (e m) / y m := lo m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
        refine (mul_le_mul_of_nonneg_right hlt z).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (yp m hm le_rfl)]
        exact bad
      · exact (mul_nonpos_of_nonneg_of_nonpos tp.le (not_le.mp z).le).trans (pos _).le
    · rw [← le_div_iff₀ (yp _ h1 (by omega))]
      exact lo i (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
  have R := F.arm e m A a a1 a2 (by omega) H
  rw [sym] at R
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have s0 := sp 1 le_rfl (by omega)
  norm_num at s0
  have s1 := sp (k + 1) (by omega) (by omega)
  have s2 := sp (k + 2) (by omega) (by omega)
  have s3 := sp (k + 3) (by omega) (by omega)
  push_cast at s1 s2 s3 R
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, show (k : ℝ) + 1 + 2 = k + 3 by ring] at R
  have U := mul_lt_mul_of_pos_left (row (e (k+1))) s2
  rw [R] at U
  have P : Real.sin (((k : ℝ) + 3) * θ) * (t * y k) ≤
      if 1 ≤ k then Real.sin (((k : ℝ) + 3) * θ) * H (e k) else 0 := by
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left (low k (by omega) (by omega)) s3.le
    · rw [show k = 0 by omega, yz, mul_zero, mul_zero]
  rw [← eq] at U
  linarith only [U, P, mul_le_mul_of_nonneg_left (low 1 le_rfl (by omega)) s0.le,
    mul_le_mul_of_nonneg_left (low (k+2) (by omega) (by omega)) s1.le,
    mul_le_mul_of_nonneg_left (yr k) tp.le]

include F h7 ht hp pos sym row in
theorem slope (A : Arm M e m) (hm : 1 ≤ m) (mh : 2 * m ≤ h) :
    H (e (m + 1)) * pv h θ m < H (e m) * pv h θ (m + 1) := by
  refine compareEnd F h7 ht pos sym row A hm mh _ (pv_zero h θ) (fun i hi hi' => ?_) (fun k => ?_)
  · exact pv_pos ht hi (by omega)
  · rw [pv_rec]
    linarith only [pv_one (by omega : 6 ≤ h) ht hp]


include G h7 hp in
theorem edgeRatio (A : Arm M e m) (hm : 1 ≤ m) :
    v (e m) * Real.sin ((m + 1 : ℝ) * ψ) = v (e (m+1)) * Real.sin (m * ψ) := by
  have hh : (7 : ℝ) ≤ h := by exact_mod_cast h7
  have pe : ψ = Real.pi / h := by field_simp; linarith
  have p : 0 < ψ := by rw [pe]; positivity
  have sp : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi p (by nlinarith)
  have a := A.sin G (h := h) (by rw [pe]) m hm (by omega)
  have b := A.sin G (h := h) (by rw [pe]) (m+1) (by omega) le_rfl
  rw [← pe] at a b
  push_cast at b
  refine mul_right_cancel₀ sp.ne' ?_
  linear_combination Real.sin ((m+1 : ℝ) * ψ) * a - Real.sin (m * ψ) * b

include G h7 hp in
theorem risingLength (A : Arm M e m) (hm : 1 ≤ m)
    (inc : ∀ k, 1 ≤ k → k < m → v (e k) < v (e (k+1))) : 2 * m ≤ h := by
  by_contra! bad
  have hh : (7 : ℝ) ≤ h := by exact_mod_cast h7
  have pe : ψ = Real.pi / h := by field_simp; linarith
  have p : 0 < ψ := by rw [pe]; positivity
  have mlt := A.lt G (by omega : 2 ≤ h) (by rw [pe])
  have i := inc (m-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hm] at i
  have si := mul_lt_mul_of_pos_right i (Real.sin_pos_of_pos_of_lt_pi p (by nlinarith))
  have a := A.sin G (h := h) (by rw [pe]) (m-1) (by omega) (by omega)
  have b := A.sin G (h := h) (by rw [pe]) m hm (by omega)
  rw [← pe, Nat.cast_sub hm, Nat.cast_one] at a
  rw [← pe] at b
  rw [a,b] at si
  have ss := sub_pos.mpr (lt_of_mul_lt_mul_left si (G.pos _).le)
  rw [Real.sin_sub_sin] at ss
  have m1 : (h : ℝ) + 1 ≤ 2 * m := by exact_mod_cast (by omega : h + 1 ≤ 2*m)
  have m2 : (m : ℝ) < h := by exact_mod_cast (by omega : m < h)
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2)
    (by nlinarith : ((m : ℝ)*ψ + (m-1 : ℝ)*ψ)/2 ≤ Real.pi) (by nlinarith)
  rw [Real.cos_pi_div_two] at c
  have s := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith : 0 ≤ ((m : ℝ)*ψ - (m-1 : ℝ)*ψ)/2) (by nlinarith)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg c s]

include G h7 hp in
theorem oppositeLength (A : Arm M e m) (hm : 1 ≤ m) (mh : 2*m ≤ h)
    {d : ℕ → B} {n : ℕ} (D : Arm M d n) (hn : 1 ≤ n) (nh : 2*n ≤ h)
    (di : d (n+1) = e m) (dj : d n = e (m+1)) : m + n + 1 = h := by
  have a := edgeRatio G h7 hp A hm
  have b := edgeRatio G h7 hp D hn
  rw [di,dj] at b
  have eq : Real.sin ((m+1 : ℝ)*ψ) * Real.sin ((n+1 : ℝ)*ψ) -
      Real.sin (m*ψ) * Real.sin (n*ψ) = 0 := by
    apply mul_left_cancel₀ (G.pos (e m)).ne'
    linear_combination Real.sin ((n+1 : ℝ)*ψ) * a + Real.sin (m*ψ) * b
  have id : Real.sin (((m : ℝ)+n+1)*ψ) * Real.sin ψ = 0 := by
    rw [show ((m : ℝ)+n+1)*ψ = ((m : ℝ)+1)*ψ + n*ψ by ring, Real.sin_add]
    conv_rhs => rw [← eq]
    rw [show ((m : ℝ)+1)*ψ = m*ψ + ψ by ring, show ((n : ℝ)+1)*ψ = n*ψ + ψ by ring,
      Real.sin_add, Real.cos_add, Real.sin_add]
    linear_combination -(Real.sin (m * ψ) * Real.sin (n * ψ)) * (Real.sin_sq_add_cos_sq ψ)
  have hh : (7 : ℝ) ≤ h := by exact_mod_cast h7
  have p : 0 < ψ := (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < h)).mp (hp.symm ▸ Real.pi_pos)
  have z := (mul_eq_zero.mp id).resolve_right (Real.sin_pos_of_pos_of_lt_pi p (by nlinarith)).ne'
  have l : (m : ℝ)+n+1 ≤ h+1 := by exact_mod_cast (by omega : m+n+1 ≤ h+1)
  have t : Real.sin (((m : ℝ)+n+1)*ψ - Real.pi) = 0 := by
    rw [Real.sin_sub,z,Real.sin_pi]
    ring
  have e := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith [show 0 < ((m : ℝ)+n+1)*ψ by positivity] :
      -Real.pi < ((m : ℝ)+n+1)*ψ - Real.pi) (by nlinarith)).mp t
  have u : (m : ℝ)+n+1 = h := mul_right_cancel₀ p.ne' (by linarith)
  exact_mod_cast u

include G F h7 ht hp pos sym row in
/-- Every small simple row has a neighbour with greater Perron coordinate. -/
theorem higher {i : B} (hi : ¬ Big M i) (si : Simp M i) :
    ∃ j, Gm M i j = 1 ∧ v i < v j := by
  obtain ⟨e,m,hm,A,rfl',inc⟩ := G.arm hi si
  subst i
  have mh := risingLength G h7 hp A hm inc
  have ij := A.one G hm le_rfl
  refine ⟨_, ij, ?_⟩
  by_contra! bad
  have ji := (G.symm _ _).trans ij
  have hj : ¬ Big M (e (m+1)) := fun hB => absurd (G.big_lt hB (Or.inl ji)) (not_lt.mpr bad)
  obtain ⟨d,n,hn,D,dj,inc'⟩ := G.arm hj (G.simp_of hj ji)
  have nh := risingLength G h7 hp D hn inc'
  have di : d (n+1) = e m := by
    have r := D n hn le_rfl (e m)
    rw [dj, ji] at r
    by_contra hne
    rw [if_neg (Ne.symm hne), zero_add] at r
    split_ifs at r with hx
    · have t := inc' (n-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hn, dj, ← hx.2] at t
      exact absurd t (not_lt.mpr bad)
    · norm_num at r
  have len := oppositeLength G h7 hp A hm mh D hn nh di dj
  have s := slope F h7 ht hp pos sym row A hm mh
  have t := slope F h7 ht hp pos sym row D hn nh
  rw [di,dj, ← pv_symm ht (k := n+1) (by omega), ← pv_symm ht (k := n) (by omega),
    show h - (n+1) = m by omega, show h - n = m+1 by omega] at t
  exact (lt_asymm s t)

variable (up : ∀ i, ¬ Big M i → Simp M i → ∃ j, Gm M i j = 1 ∧ v i < v j)

include G h7 hp up in
theorem short (A : Arm M e m) (hm : 1 ≤ m) (grow : v (e m) < v (e (m+1))) :
    2 * m + 4 ≤ h := by
  have hh : (7 : ℝ) ≤ h := by exact_mod_cast h7
  have pe : ψ = Real.pi / h := by field_simp; linarith
  have kap : 2 * Real.cos ψ = 2 * Real.cos (Real.pi / h) := by rw [pe]
  suffices ∀ n : ℕ, ∀ (e : ℕ → B) (m : ℕ), 1 ≤ m → Arm M e m →
      v (e m) < v (e (m+1)) → h ≤ m + n → 2*m+4 ≤ h from this h e m hm A grow (by omega)
  intro n
  induction n with
  | zero =>
    intro e m hm A _ h1
    have := A.lt G (by omega : 2 ≤ h) kap
    omega
  | succ n ih =>
    intro e m hm A grow h1
    by_cases hb : Big M (e (m+1))
    · exact A.len G (by omega) kap hm hb
    have h2 : Gm M (e (m + 1)) (e m) = 1 := by rw [G.symm]; exact A.one G hm le_rfl
    have hs := G.simp_of hb h2
    obtain ⟨q,hq1,hq2⟩ := up _ hb hs
    have hq : q ≠ e m := fun he => by rw [he] at hq2; linarith
    have nxt : Arm M (Function.update e (m+2) q) (m+1) := by
        intro k h3 hk j
        rcases Nat.lt_or_ge m k with h4 | h4
        · obtain rfl : k = m + 1 := by omega
          rw [Function.update_of_ne (by omega), show m + 1 + 1 = m + 2 from rfl, Function.update_self, Nat.add_sub_cancel, Function.update_of_ne (by omega)]
          by_cases h5 : j = q
          · rw [ite_eq_left h5, h5, hq1, ite_eq_right (fun h => hq h.2)]; norm_num
          · rw [ite_eq_right h5]
            by_cases h6 : j = e m
            · rw [ite_eq_left ⟨by omega, h6⟩, h6, h2]; norm_num
            · rw [ite_eq_right (fun h => h6 h.2), add_zero]
              refine (hs j).resolve_right fun h7 => hb ?_
              have := D3 (M := M) (e (m + 1)) h5 h6 hq
              unfold Big; rw [h7, hq1, h2] at this; linarith
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact A k h3 h4 j
    have bound := ih _ _ (by omega) nxt (by
      rw [show m + 1 + 1 = m+2 from rfl, Function.update_self, Function.update_of_ne (by omega)]
      exact hq2) (by omega)
    omega

include G in
theorem towards {i j : B} (hi : ¬ Big M i) (ij : Gm M i j = 1) (vi : v i < v j) :
    ∃ e m, Arm M e m ∧ 1 ≤ m ∧ e m = i ∧ e (m+1) = j := by
  obtain ⟨e,m,hm,A,ei,inc⟩ := G.arm hi (G.simp_of hi ij)
  refine ⟨e,m,A,hm,ei,?_⟩
  have r := A m hm le_rfl j
  rw [ei,ij] at r
  by_contra hne
  rw [if_neg (Ne.symm hne), zero_add] at r
  split_ifs at r with hx
  · have t := inc (m-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hm, ei, ← hx.2] at t
    exact lt_asymm t vi
  · norm_num at r

include G F h7 ht hp pos sym row up in
theorem gain {i j : B} (hi : ¬ Big M i) (ij : Gm M i j = 1) (vi : v i < v j) :
    ∃ m, 1 ≤ m ∧ 2*m+4 ≤ h ∧
      (gn θ ψ m + v i / v j) * H j < H i ∧
      (m = 1 → ∀ a, a ≠ j → Gm M i a = 0) := by
  obtain ⟨e,m,A,hm,rfl,rfl⟩ := towards G hi ij vi
  have len := short G h7 hp up A hm vi
  have yp : ∀ k, 1 ≤ k → k ≤ m+1 → 0 < bd θ k :=
    fun k hk hl => bd_pos ht hk (by omega)
  have key := compareEnd F h7 ht pos sym row A hm (by omega) (bd θ) (bd_zero θ)
    (fun k hk hl => yp k hk (by omega)) (by
    intro k
    have r := bd_rec θ k
    rw [← bd_one] at r
    linarith only [r])
  have ratio := edgeRatio G h7 hp A hm
  have s := sψ_pos hp (j := m+1) (by omega) (by omega)
  push_cast at s
  have r : v (e m) / v (e (m+1)) = Real.sin ((m:ℝ)*ψ) / Real.sin (((m:ℝ)+1)*ψ) := by
    rw [div_eq_div_iff (G.pos _).ne' s.ne']
    linarith
  refine ⟨m, hm, len, ?_, ?_⟩
  · rw [gn, r, sub_add_cancel, div_mul_eq_mul_div, div_lt_iff₀ (yp (m+1) (by omega) le_rfl)]
    linarith
  · rintro rfl a ha
    rw [A 1 le_rfl le_rfl a, if_neg ha, if_neg (by omega), zero_add]

variable (base : ∀ i, Big M i → v i ≤ H i)

include G F h7 ht hp pos sym row up base in
theorem simpleBound (i : B) (si : Simp M i) : v i ≤ H i := by
  classical
  obtain ⟨a,ha,lo⟩ := Finset.exists_min_image (Finset.univ.filter fun a => Simp M a ∨ Big M a)
    (fun a => H a / v a) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl si⟩⟩
  have amin : Big M a := by
    by_contra hn
    obtain ⟨j,aj,va⟩ := up a hn ((Finset.mem_filter.mp ha).2.resolve_right hn)
    have hj : Simp M j ∨ Big M j := or_iff_not_imp_right.mpr fun h => G.simp_of h ((G.symm _ _).trans aj)
    have le := lo j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    obtain ⟨m,hm,ml,key,-⟩ := gain G F h7 ht hp pos sym row up hn aj va
    have nn := gn_nonneg ht hp (by omega : 6 ≤ h) hm ml
    rw [div_le_div_iff₀ (G.pos _) (G.pos _)] at le
    have l' : v a / v j * H j < H a := by linarith [mul_nonneg nn (pos j).le]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (G.pos _)] at l'
    linarith
  have l := lo i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl si⟩)
  exact (one_le_div (G.pos _)).mp (((one_le_div (G.pos _)).mpr (base a amin)).trans l)


include G h7 hp in
/-- The size of an individual edge gives a lower bound on the Perron eigenvalue. -/
theorem edgeLimit {a b : B} (ab : 2 < Gm M a b ^ 2) :
    Gm M a b ^ 2 ≤ 2.6181 ∧ 10 ≤ h := by
  have gg : Gm M a b ^ 2 = Gm M a b + 1 := by
    rcases G.val a b with r | r | r | r
    · rw [r.1] at ab; norm_num at ab
    · rw [r.1] at ab; norm_num at ab
    · exact absurd r.1 ab.ne'
    · exact r.1
  have g0 := G.nn a b
  have g1 : 1.6 < Gm M a b := by nlinarith
  have g2 : Gm M a b ≤ 1.6181 := by nlinarith
  refine ⟨by linarith, ?_⟩
  have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have s0 := Real.sqrt_nonneg 5
  have l : (1 + √5) / 2 ≤ Gm M a b := by
    by_contra! lt
    have u := mul_pos (sub_pos.mpr lt) (show 0 < Gm M a b + (√5 - 1)/2 by linarith)
    linarith only [u,s5,gg]
  have e := G.sq_lt a b
  rw [mul_pow, Real.cos_sq] at e
  have hh : (7 : ℝ) ≤ h := by exact_mod_cast h7
  have p : 0 < ψ := (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < h)).mp (hp.symm ▸ Real.pi_pos)
  have ang : 2 * ψ ≤ Real.pi / 5 := by
    by_contra! lt
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by nlinarith) lt
    rw [Real.cos_pi_div_five] at hc
    linarith
  have u : (10 : ℝ) ≤ h := le_of_mul_le_mul_right (by linarith) p
  exact_mod_cast u

include G F h7 ht hp pos sym row up base in
/-- Bound the greatest relative shortfall anywhere by applying its own row. -/
theorem deficit {b : B} (eq : H b = v b) (hev : h % 2 = 0) :
    ∃ ε : ℝ, 0 ≤ ε ∧ (∀ j, (1-ε)*v j ≤ H j) ∧
      ε ≤ Real.cos θ * lam θ ψ / Real.cos ψ ∧
      (lam θ ψ / (2 * Real.cos θ * Real.cos ψ) < ε → 10 ≤ h) := by
  classical
  have h6 : 6 ≤ h := by omega
  obtain ⟨-, _, _, _, _, c0, _⟩ := ang_facts h6 ht hp
  obtain ⟨-, C0, -⟩ := more h6 ht hp
  have l0 := lam_nonneg θ ψ
  have e0 : 0 ≤ lam θ ψ / (2 * Real.cos θ * Real.cos ψ) := by positivity
  obtain ⟨q, -, lo⟩ := Finset.exists_min_image Finset.univ (fun j => H j / v j) ⟨b, Finset.mem_univ _⟩
  let ε := 1 - H q / v q
  have E : (1-ε)*v q = H q := by
    rw [show 1-ε = H q / v q by unfold ε; ring, div_mul_cancel₀ _ (G.pos _).ne']
  have low : ∀ j, (1-ε)*v j ≤ H j := fun j => by
    rw [← le_div_iff₀ (G.pos _), show 1-ε = H q / v q by unfold ε; ring]
    exact lo j (Finset.mem_univ _)
  have ep : 0 ≤ ε := by
    have a := low b
    rw [eq] at a
    exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ε * v b) (G.pos b)
  have e1 : 0 < 1 - ε := (mul_pos_iff_of_pos_right (G.pos _)).mp (by rw [E]; exact pos _)
  refine ⟨ε,ep,low,?_⟩
  by_cases ez : ε = 0
  · rw [ez]
    exact ⟨by positivity, fun a => absurd a (not_lt.mpr e0)⟩
  have small : H q < v q := by linarith [mul_pos (lt_of_le_of_ne ep (Ne.symm ez)) (G.pos q)]
  have qb : ¬ Big M q := fun h => absurd small (not_lt.mpr (base q h))
  have qs : ¬ Simp M q := fun h => absurd small (not_lt.mpr (simpleBound G F h7 ht hp pos sym row up base q h))
  obtain ⟨p,hp2,only,pb⟩ := G.leaf qb qs
  have L : (1-ε) * (∑ j, N q j * v j) + ε * (N q p * v p) ≤ ∑ j, N q j * H j := by
    have a : ∑ j, ((1-ε) * (N q j * v j) + if j = p then ε * (N q p * v p) else 0) ≤
        ∑ j, N q j * H j := Finset.sum_le_sum fun j _ => by
      by_cases h : j = p
      · rw [if_pos h, h]
        linarith only [mul_le_mul_of_nonneg_left (base p pb) (F.nn q p)]
      · rw [if_neg h, add_zero]
        linarith only [mul_le_mul_of_nonneg_left (low j) (F.nn q j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ p)] at a
    exact a
  have R : ε * (N q p * v p) ≤ lam θ ψ * v q := by
    have a := mul_le_mul_of_nonneg_left (F.per q) e1.le
    have r := row q
    rw [← E] at r
    have u := mul_nonneg (mul_nonneg ep l0) (G.pos q).le
    unfold FANRAD.lam at u ⊢
    linarith only [L,r,a,u]
  have T : Gm M q p * v p = 2 * Real.cos ψ * v q := by
    rw [← G.eig]; symm; exact Finset.sum_eq_single p (fun j _ hj => by rw [only j hj,zero_mul])
      (fun h => absurd (Finset.mem_univ p) h)
  constructor
  · rw [le_div_iff₀ C0]
    apply le_of_mul_le_mul_right _ (G.pos q)
    have P : Real.cos ψ * v q ≤ Real.cos θ * (N q p * v p) := by
      linarith only [T, mul_le_mul_of_nonneg_right (F.low q p) (G.pos p).le]
    linarith only [mul_le_mul_of_nonneg_left P ep, mul_le_mul_of_nonneg_left R c0.le]
  · intro bad
    suffices 2 < Gm M q p ^ 2 from (edgeLimit G h7 hp this).2
    by_contra! h2
    have cls : ∀ j, F13.OddJoined M q j → j = q := by
      intro j hj
      unfold F13.OddJoined at hj
      induction hj with
      | refl => rfl
      | @tail x z _ hxz ih =>
        rw [ih] at hxz
        by_contra hne
        have h3 := G.odd (Ne.symm hne) hxz
        by_cases hzp : z = p
        · rw [hzp] at h3
          rcases h3 with h3 | h3
          · rw [h3] at hp2; norm_num at hp2
          · have h4 : Gm M q p = 1 := by linarith
            rw [h4] at hp2; norm_num at hp2
        · rw [only z hzp] at h3; norm_num at h3
    have P := mul_le_mul_of_nonneg_right
      ((F.dom hev q (fun j hj => (congrArg v (cls j hj)).le)).2 p) (G.pos p).le
    have t : 2 * Real.cos θ * Real.cos ψ * v q ≤ N q p * v p := by
      linarith only [P, congrArg (fun x => Real.cos θ * x) T]
    rw [div_lt_iff₀ (by positivity)] at bad
    linarith only [mul_lt_mul_of_pos_right bad (G.pos q), mul_le_mul_of_nonneg_left t ep, R]


include ht hp in
/-- Compare the two possible sources of loss to the gain on one arm.
The sharper scalar estimates are invoked by the size of the losses. -/
theorem budget (h8 : 8 ≤ h) (hm : 1 ≤ m) (len : 2*m+4 ≤ h)
    {ε f : ℝ} (low : ε ≤ Real.cos θ * lam θ ψ / Real.cos ψ)
    (cost : lam θ ψ / (2 * Real.cos θ * Real.cos ψ) < ε → 10 ≤ h)
    (f0 : 0 ≤ f) (f1 : f ≤ 2.6181) (f2 : 2 < f → 10 ≤ h) (fl : 0 < f → f ≤ 2 → 2 ≤ m) :
    lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ + Real.cos θ * f / (2 * Real.cos ψ)) <
      Real.cos θ * gn θ ψ m := by
  have h6 : 6 ≤ h := by omega
  obtain ⟨-, _, _, _, s, c, _⟩ := ang_facts h6 ht hp
  obtain ⟨-, C, S, -⟩ := more h6 ht hp
  have l0 := lam_nonneg θ ψ
  by_cases small : ε ≤ lam θ ψ / (2 * Real.cos θ * Real.cos ψ) ∧ f ≤ 2
  · have r := mul_le_mul_of_nonneg_right small.1 (show 0 ≤
        2 * Real.sin θ * Real.sin ψ + Real.cos θ * f / (2 * Real.cos ψ) by positivity)
    apply lt_of_le_of_lt (add_le_add le_rfl r)
    rcases f0.eq_or_lt with z | z
    · rw [← z, mul_zero, zero_div, add_zero]
      exact (n8 ht hp h8).1 m hm len
    · have t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left small.2 c.le)
        (show 0 ≤ 2 * Real.cos ψ by positivity)
      exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl t) (by positivity))) ((n8 ht hp h8).2 m (fl z small.2) len)
  · have hh : 10 ≤ h := by
      push Not at small
      exact (lt_or_ge (lam θ ψ / (2 * Real.cos θ * Real.cos ψ)) ε).elim cost (fun le => f2 (small le))
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right low (by positivity)))
      ((n10 ht hp hh f1 f0).1 m hm len)

include G hp in
theorem leafCost {a b q : B} (h8 : 8 ≤ h) (ha : Gm M b a = 1)
    (ae : ∀ j, j ≠ b → Gm M a j = 0) (hq : Gm M b q ^ 2 = 2)
    (qe : ∀ j, j ≠ b → Gm M q j = 0) : False := by
  have ne : a ≠ q := fun e => by rw [← e,ha] at hq; norm_num at hq
  have only : ∀ j, j ≠ a → j ≠ q → Gm M b j = 0 := by
    intro j ja jq
    by_contra nz
    have d := D3 (M := M) b ne ja.symm jq.symm
    rw [ha,hq] at d
    nlinarith [G.one_le nz,G.D_lt b]
  have r : 2 * Real.cos ψ * v b = v a + Gm M b q * v q := by
    rw [← G.eig, Finset.sum_eq_add a q ne (fun j _ hj => by rw [only j hj.1 hj.2,zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),ha,one_mul]
  have x : 2 * Real.cos ψ * v a = v b := by
    rw [← G.eig, Finset.sum_eq_single b (fun j _ hj => by rw [ae j hj,zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),G.symm a b,ha,one_mul]
  have y : 2 * Real.cos ψ * v q = Gm M b q * v b := by
    rw [← G.eig, Finset.sum_eq_single b (fun j _ hj => by rw [qe j hj,zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),G.symm q b]
  have p : (2 * Real.cos ψ)^2 * v b = 3 * v b := by
    linear_combination (2 * Real.cos ψ) * r + x + Gm M b q * y + v b * hq
  have s := mul_right_cancel₀ (G.pos b).ne' p
  have hh : (8 : ℝ) ≤ h := by exact_mod_cast h8
  have pp : 0 < ψ := (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < h)).mp (hp.symm ▸ Real.pi_pos)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2 * ψ by positivity)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) (by nlinarith)
  rw [Real.cos_pi_div_three] at hcos
  rw [mul_pow,Real.cos_sq] at s
  linarith


include G F h7 ht hp pos sym row up base in
/-- The estimate for the neighbours in the row where equality holds. -/
theorem neighbors {b : B} (hb : Big M b) (eq : H b = v b) (h8 : 8 ≤ h)
    {ε : ℝ} (low : ∀ j, (1-ε)*v j ≤ H j)
    (cost : ε ≤ Real.cos θ * lam θ ψ / Real.cos ψ)
    (large : lam θ ψ / (2 * Real.cos θ * Real.cos ψ) < ε → 10 ≤ h) :
    (lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ)) * v b <
      Real.cos θ * ∑ j, Gm M b j * (H j - v j) := by
  classical
  obtain ⟨a,ha⟩ := G.big_nbr hb
  obtain ⟨m,hm,len,ga,ae⟩ := gain G F h7 ht hp pos sym row up (G.big_simple hb ha)
    ((G.symm _ _).trans ha) (G.big_lt hb (Or.inl ha))
  rw [eq,add_mul,div_mul_cancel₀ _ (G.pos b).ne'] at ga
  let d (j : B) := Gm M b j * (H j - v j)
  have da : gn θ ψ m * v b ≤ d a := by unfold d; rw [ha]; linarith
  have pb := G.pos b
  have c := (ang_facts (by omega : 6 ≤ h) ht hp).2.2.2.2.2.1
  have C := (more (by omega : 6 ≤ h) ht hp).2.1
  have finish : ∀ f : ℝ, 0 ≤ f → f ≤ 2.6181 → (2 < f → 10 ≤ h) →
      (0 < f → f ≤ 2 → 2 ≤ m) →
      gn θ ψ m * v b - ε * (f / (2 * Real.cos ψ) * v b) ≤ ∑ j, d j →
      (lam θ ψ + ε * (2 * Real.sin θ * Real.sin ψ)) * v b <
        Real.cos θ * ∑ j, d j := by
    intro f f0 f1 f2 fm tot
    have r := mul_lt_mul_of_pos_right (budget ht hp h8 hm len cost large f0 f1 f2 fm) pb
    rw [mul_div_assoc] at r
    linarith only [r, mul_le_mul_of_nonneg_left tot c.le]
  have leaf : ∀ j, d j < 0 → 2 ≤ Gm M b j ^ 2 ∧ ∀ i, i ≠ b → Gm M j i = 0 := by
    intro j neg
    have vn : ¬ v j ≤ H j := fun ge => absurd neg (not_lt.mpr
      (mul_nonneg (G.nn b j) (sub_nonneg.mpr ge)))
    obtain ⟨p,pp,sole,-⟩ := G.leaf (i := j) (fun h => vn (base j h))
      (fun h => vn (simpleBound G F h7 ht hp pos sym row up base j h))
    have bp : b = p := by
      by_contra bp
      unfold d at neg
      rw [G.symm,sole b bp,zero_mul] at neg
      exact lt_irrefl _ neg
    subst p
    exact ⟨by rw [G.symm]; exact pp,sole⟩
  by_cases existsNeg : ∃ j, d j < 0
  · obtain ⟨q,nq⟩ := existsNeg
    obtain ⟨q2,qe⟩ := leaf q nq
    have aq : a ≠ q := fun e => by rw [← e,ha] at q2; norm_num at q2
    have rest : ∀ j, j ≠ q → 0 ≤ d j := by
      intro j hj
      by_contra! bad
      have u := (leaf j bad).1
      linarith only [u,q2,D2 (M := M) b hj,G.D_lt b]
    have totd : d a + d q ≤ ∑ j, d j := by
      have t : ∀ j, (if j = a then d a else 0) + (if j = q then d q else 0) ≤ d j := by
        intro j
        split_ifs with h1 h2 h2
        · exact absurd (h1.symm.trans h2) aq
        · rw [h1,add_zero]
        · rw [h2,zero_add]
        · rw [zero_add]; exact rest j h2
      have u := Finset.sum_le_sum (s := Finset.univ) fun j _ => t j
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] using u
    have eg : Gm M b q * v q = Gm M b q ^ 2 / (2 * Real.cos ψ) * v b := by
      have r : 2 * Real.cos ψ * v q = Gm M b q * v b := by
        rw [← G.eig, Finset.sum_eq_single b (fun j _ hj => by rw [qe j hj,zero_mul])
          (fun h => absurd (Finset.mem_univ _) h),G.symm q b]
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      linear_combination Gm M b q * r
    apply finish (Gm M b q ^ 2) (sq_nonneg _)
    · rcases q2.eq_or_lt with he | he
      · linarith
      · exact (edgeLimit G h7 hp he).1
    · exact fun h => (edgeLimit G h7 hp h).2
    · intro _ le
      by_contra! lt
      exact leafCost G hp h8 ha (ae (by omega)) (le_antisymm le q2) qe
    · rw [← eg]
      have dq : -(ε * (Gm M b q * v q)) ≤ d q := by
        unfold d; linarith only [mul_le_mul_of_nonneg_left (low q) (G.nn b q)]
      linarith only [da,totd,dq]
  · push Not at existsNeg
    refine finish 0 le_rfl (by norm_num) (by intro h; norm_num at h) (by intro h; norm_num at h) ?_
    rw [zero_div, zero_mul, mul_zero, sub_zero]
    exact da.trans (Finset.single_le_sum (f := d) (fun j _ => existsNeg j) (Finset.mem_univ _))

include G F h7 ht hp pos sym row up base in
theorem atMinimum {b : B} (hb : Big M b) (eq : H b = v b) : False := by
  have even : h % 2 = 0 := by
    refine F.par b ?_
    rcases G.big_max hb (F.cnj b) with he | lt
    · exact he
    · rw [F.vst] at lt; exact absurd lt (lt_irrefl _)
  have h8 : 8 ≤ h := by omega
  obtain ⟨ε, _, low, cost, large⟩ := deficit G F h7 ht hp pos sym row up base eq even
  have gainB := neighbors G F h7 ht hp pos sym row up base hb eq h8 low cost large
  obtain ⟨per, dom⟩ := F.dom even b fun j hj =>
    (G.big_max hb hj).elim (fun he => (congrArg v he).le) (fun lt => lt.le)
  have rem : 0 ≤ ∑ j, (N b j - Real.cos θ * Gm M b j) * (H j - (1-ε)*v j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (dom j)) (sub_nonneg.mpr (low j))
  have expand : (∑ j, (N b j - Real.cos θ * Gm M b j) * (H j - (1-ε)*v j)) =
      (∑ j, N b j * H j) - (1-ε) * (∑ j, N b j * v j)
      - Real.cos θ * (∑ j, Gm M b j * (H j - v j)) -
      ε * Real.cos θ * ∑ j, Gm M b j * v j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [expand,per,G.eig] at rem
  have lt := row b
  rw [eq] at lt
  unfold FANRAD.lam at gainB
  linarith only [lt,rem,gainB]

include G F h7 ht hp pos sym row in
theorem obstruction : False := by
  classical
  have up := fun i => higher (i := i) G F h7 ht hp pos sym row
  have ne : Nonempty B := Fintype.card_pos_iff.mp (by have := G.card; omega)
  have ex : ∃ i, Big M i := by
    obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    by_contra! no
    have si : Simp M i := by
      by_contra bad
      obtain ⟨p,-,-,bp⟩ := G.leaf (no i) bad
      exact no p bp
    obtain ⟨j,_,vj⟩ := up i (no i) si
    exact absurd vj (not_lt.mpr (mx j (Finset.mem_univ j)))
  obtain ⟨i,bi⟩ := ex
  obtain ⟨b,hb,lo⟩ := Finset.exists_min_image (Finset.univ.filter (Big M)) (fun j => H j / v j)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bi⟩⟩
  let t := H b / v b
  have tp : 0 < t := div_pos (pos _) (G.pos _)
  let K := fun j => H j / t
  have bp : ∀ j, Big M j → v j ≤ K j := by
    intro j bj
    have r : t ≤ H j / v j := lo j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bj⟩)
    rw [le_div_iff₀ (G.pos _)] at r
    exact (le_div_iff₀ tp).mpr (by rwa [mul_comm])
  have tight : K b = v b := by
    apply (div_eq_iff tp.ne').mpr
    rw [mul_comm]; exact (div_mul_cancel₀ _ (G.pos b).ne').symm
  exact atMinimum G F h7 ht hp (H := K) (fun i => div_pos (pos i) tp)
    (fun i => by unfold K; rw [sym]) (fun i => by
      unfold K
      simp only [← mul_div_assoc, ← Finset.sum_div]
      exact div_lt_div_of_pos_right (row i) tp) up bp (Finset.mem_filter.mp hb).2 tight
end Comparison

/-- A necessary numerical bound for *any* strictly feasible height. -/
theorem order_bound {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {ω : B → B →₀ ℝ} {N : Matrix B B ℝ} {H : B → ℝ}
    (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) (hc : 3 ≤ Fintype.card B)
    (hN : IsFanMatrix cs χ ω N) (hH : IsHeight cs ω N H) : χ.order ≤ 6 := by
  by_contra! bad
  have h7 : 7 ≤ χ.order := by omega
  obtain ⟨v,hv,he⟩ := perron cs χ hM
  obtain ⟨st,hs1,hs2⟩ := star_ex cs χ hω hM
  have G := mkDg cs hM hc (ord_two cs χ hω hM) hv he
  have F := mkNf hω hM hN hv he hs1 hs2 (FANO3.N_nn hω hM hN)
  have hp : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have h : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
    field_simp
  refine obstruction G F h7 (ang_mul χ) hp hH.1 (fun j => ?_) hH.2.2
  obtain ⟨q,hq⟩ : ∃ q, bit χ j = (q + χ.order) % 2 :=
    ⟨bit χ j + χ.order, by have := bit_le χ j; omega⟩
  have h3 := hs2 j q hq
  refine hH.2.1 j (st j) ((xw cs χ q)⁻¹ * xw cs χ (q + χ.order)) ?_
  unfold lv at h3
  rw [F16.Glue.geometricRepresentation_mul_apply, h3, map_neg,
      F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]

theorem sufficiency (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N)
    (H : B → ℝ) (hH : IsHeight cs ω N H) :
    CondE χ H ∧ Mid cs χ ω k H ∧
    (∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L →
      ∀ (i j : B) (g g' : W) (n n' : ℤ),
        L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i →
        L (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = H j →
        Common cs χ ω k
          (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i)))
          (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j)))) ∧
    ConvexHeight cs χ ω k H := by
  obtain ⟨hE, hMid, hPairs, hConvex⟩ :=
    alongPath hω hM hk hN hH hc (order_bound hω hM hc hN hH)
  refine ⟨hE, hMid, ?_, hConvex⟩
  intro L hL i j g g' n n' ti tj
  exact hPairs L hL i j g g' n n' ti tj

/-- Consequences independent of the choice of height. -/
theorem criterion (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N) :
    O1 cs χ ω N ∧
    ((∃ H, IsHeight cs ω N H) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ P, IsNormalFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ P, IsFaceFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔
      spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) := by
  have main := sufficiency B W M cs hM hc χ ω hω k hk N hN
  have eqs := FANO3.equivs hω hM hk hN (FANO3.conv hω hM hk hN)
  have seed := eqs.1.mpr (fun H hH => (main H hH).2.2.2)
  exact ⟨FANO3.o1_of_mid hω hM hk (fun H hH => (main H hH).2.1),
    ⟨fun ⟨_, hH⟩ => FANO3.rho_of_height hω hM hN hH, FANO3.height_ex hω hM hN⟩,
    eqs.2.1.mp seed, eqs.2.2.1.mp seed, eqs.2.2.2.1.mp seed⟩

#print axioms alongPath
#print axioms compareEnd
#print axioms slope
#print axioms edgeRatio
#print axioms risingLength
#print axioms oppositeLength
#print axioms higher
#print axioms short
#print axioms towards
#print axioms gain
#print axioms simpleBound
#print axioms edgeLimit
#print axioms deficit
#print axioms budget
#print axioms leafCost
#print axioms neighbors
#print axioms atMinimum
#print axioms obstruction
#print axioms order_bound
#print axioms sufficiency
#print axioms criterion
end UniformSuff
