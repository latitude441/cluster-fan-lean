/-
Source. The place and Perron identities of the paper on doubled cluster fans,
Sections 2 and 4.
We use the uniform diagram and row lemmas of Library.Steps.Fanrad.
The local projection, frame and descent arguments adapt Fanrad and
Fanrho. The chamber and spectral arguments use the general proofs in
Fanthm3 and Fano3 as models. The path lemmas adapt the general arm
injectivity and terminal sine arguments in Fussarm and Fandelta3.
Library sources copyright (c) 2026 W. J. Cahill, Apache 2.0.

Proof in words. Below order six the Perron bound on squared row lengths
excludes big vertices. A full arm covers the diagram, bounding rank by
order minus one. Parity comes from counting reflections. These two facts
give the product criterion, including the strict complementary ranges.
For the diagram version, a simple path accounts for all vertices when
there is no big vertex. A big vertex forces order at least six, so the
rank bound leaves only its two neighbours. The squared edge weights
are then forced by the two-step bound. In either situation the diagram
is a numbered path with a bound on the sum of squared edge weights.
The sine recurrence at the end of a path gives the converse and its
order. The edge weights recover every off-diagonal Coxeter entry.
For the positive rows we increase the Perron weights of simple leaves
by a factor of 46/45. The arm formula handles a leaf. At every other
node the Perron coordinate is maximal in its odd component, by the
two-step bound and descent. Thus the carrier times lie within half
a step of the centre. The sine projection bounds the carrier mass,
and the number of leaf neighbours plus the possible leaf contribution
from the carrier is at most seven minus the order. The Perron row
identity and two scalar estimates give strictness. Opposition preserves
the weights, and the maximum row ratio bounds the spectral radius.
Existence and uniqueness of the matrix, its independence of colouring,
and uniqueness of fundamental weights give one vector for all choices.
Negating the path equivalence gives the complementary reflection test.

Fidelity. The translation is between the product, order and reflection
criteria for every positive level.
EndPath uses an actual bijection, and diagram supplies the full upper
triangle of the Coxeter matrix and the order. No type list is needed.
The positive matrix assertion uses
the library's actual first-level matrix, both colours, and the rank
and reflection bounds alone. No negative estimate or sufficiency
theorem is needed for this direction.
-/
module

public import Library.Steps.Fanrad
public import Library.Steps.Fantight
public import Library.Steps.Fanrowcert

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace UniformFan
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO FANRAD
open Real (cos sin pi)
open scoped ENNReal

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {N : Matrix B B ℝ} {v : B → ℝ} {h : ℕ}

noncomputable def kap (h : ℕ) := 2 * cos (pi / (h : ℝ))


theorem kap_mono {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) : kap r < kap s := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrs' : (r : ℝ) < s := by exact_mod_cast hrs
  have hp := Real.pi_pos
  unfold kap
  apply mul_lt_mul_of_pos_left _ two_pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (div_le_self hp.le hr')
    (div_lt_div_of_pos_left hp (by linarith) hrs')

theorem k4 : kap 4 ^ 2 = 2 := by
  norm_num [kap, Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem k6 : kap 6 ^ 2 = 3 := by
  norm_num [kap, Real.cos_pi_div_six]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma full_path (G : Dg M v (kap h)) (h2 : 2 ≤ h) (noBig : ∀ i, ¬ Big M i) :
    ∃ f r, 1 ≤ r ∧ Full M f r := by
  obtain ⟨i⟩ : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  have si : Simp M i := by
    by_contra hs
    obtain ⟨p, -, -, hp⟩ := G.leaf (noBig i) hs
    exact noBig p hp
  obtain ⟨e, m, hm, A, -, -⟩ := G.arm (noBig i) si
  obtain ⟨f, r, hr, -, -, hf⟩ := Arm.up G h2 rfl h e m hm A (by omega)
  have P := hf.resolve_left (noBig _)
  exact ⟨f,r,by omega,P⟩

theorem short_rank (G : Dg M v (kap h)) (h2 : 2 ≤ h) (hu : h < 6) :
    Fintype.card B + 1 ≤ h := by
  have kb : kap h ^ 2 < 3 := by
    have := kap_mono (by omega : 1 ≤ h) hu
    nlinarith [G.k0, k6]
  have noBig (i : B) : ¬ Big M i := not_le.mpr ((G.D_le i).trans_lt kb)
  obtain ⟨f,r,hr,P⟩ := full_path G h2 noBig
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have ho := P.order (ψ := pi / h) G h2 (by field_simp) (by omega)
  have cov : (Finset.univ : Finset B) ⊆ (Finset.Icc 1 (r+1)).image f := by
    intro j _
    obtain ⟨k, a, b, c⟩ := P.all G (by omega) j
    exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨a,b⟩, c⟩
  have := (Finset.card_le_card cov).trans Finset.card_image_le
  rw [Finset.card_univ, Nat.card_Icc] at this
  omega

theorem rank_order (G : Dg M v (kap h)) (h2 : 2 ≤ h) : 4 ≤ h := by
  by_contra ha
  have := short_rank G h2 (by omega)
  have := G.card
  omega

theorem numeric {n m r : ℕ} (hm : 1 ≤ m) (count : 2*r = n*h)
    (bd : 3 ≤ n → 4 ≤ h ∧ (h < 6 → n+1 ≤ h)) :
    (m * (n-2) * (h-4) ≤ 2 ↔ n ≤ 2 ∨ (m = 1 ∧ n*h ≤ 20) ∨ h = 4) ∧
    (2 < m * (n-2) * (h-4) ↔ 3 ≤ n ∧ ((m = 1 ∧ 10 < r) ∨ (2 ≤ m ∧ 4 < h))) := by
  by_cases hn : n ≤ 2
  · simp [Nat.sub_eq_zero_of_le hn, hn, show ¬ 3 ≤ n by omega]
  obtain ⟨hl,hs⟩ := bd (by omega)
  have e : m * (n-2) * (h-4) ≤ 2 ↔ (m = 1 ∧ n*h ≤ 20) ∨ h = 4 := by
    by_cases he : h = 4
    · simp [he]
    have hd : 2 ≤ (n-2) * (h-4) := by
      by_cases hh : h < 6
      · have := hs hh
        rw [show h = 5 by omega] at count ⊢
        omega
      · exact le_trans (by decide : 2 ≤ 1*2) (Nat.mul_le_mul (by omega) (by omega))
    rw [mul_assoc]
    by_cases hm1 : m = 1
    · rw [hm1, one_mul]
      by_cases hh : h < 6
      · have := hs hh
        rw [show h = 5 by omega] at count ⊢
        omega
      · by_cases hn3 : n = 3
        · rw [hn3]; omega
        have h1 := Nat.mul_le_mul (by omega : 4 ≤ n) (by omega : 6 ≤ h)
        have h2 := Nat.mul_le_mul (by omega : 2 ≤ n-2) (by omega : 2 ≤ h-4)
        omega
    · have := Nat.mul_le_mul (by omega : 2 ≤ m) hd
      omega
  have h4 : h = 4 → n*h ≤ 20 := by
    intro he
    have := hs (by omega)
    rw [he]
    omega
  exact ⟨by omega, by omega⟩

theorem criterion (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    (m * (Fintype.card B - 2) * (χ.order - 4) ≤ 2 ↔
      Fintype.card B ≤ 2 ∨ (m = 1 ∧ Fintype.card B * χ.order ≤ 20) ∨ χ.order = 4) ∧
    (2 < m * (Fintype.card B - 2) * (χ.order - 4) ↔
      3 ≤ Fintype.card B ∧ ((m = 1 ∧ 10 < Nat.card {t : W // cs.IsReflection t}) ∨
        (2 ≤ m ∧ 4 < χ.order))) := by
  refine numeric hm (refl_count cs χ hM) fun hc => ?_
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  have h2 := ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  have G := mkDg cs hM hc h2 hv he
  exact ⟨rank_order G h2, short_rank G h2⟩


section Scalar
variable {r x y : ℝ}

lemma sin_lower {a b z : ℝ} (hz : 0 ≤ z) (hu : z ≤ b) (h : b^2 ≤ 6*(1-a)) :
    a*z ≤ sin z := by
  have := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hz hu 2).trans h) hz
  linarith only [this, Real.sin_ge_sub_cube hz]

lemma leaf_margin (l : 4 ≤ r) (u : r ≤ 6) (hx : (r+2)*x = pi) (hy : r*y = pi) :
    45 * (2*cos y) + 92 < 184 * cos x := by
  have hp := Real.pi_pos
  have ht := Real.pi_lt_d2
  have xp := (mul_pos_iff_of_pos_left (by linarith : 0 < r+2)).mp (hx.symm ▸ hp : 0 < (r+2)*x)
  have yp := (mul_pos_iff_of_pos_left (by linarith : 0 < r)).mp (hy.symm ▸ hp : 0 < r*y)
  have x0 : pi/8 ≤ x := by nlinarith
  have x1 : x ≤ pi/6 := by nlinarith
  have y0 : pi/6 ≤ y := by nlinarith
  have y1 : y ≤ pi/4 := by nlinarith
  have d : 4*x ≤ 3*y := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r+2)
    nlinarith
  have d' : 32*x ≤ 18*y + pi := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r+2)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    linarith only [congrArg (fun t => r*t) hx, congrArg (fun t => (r+2)*t) hy,
      mul_nonneg hp.le (sq_nonneg (r-6))]
  have ax := mul_le_mul (Real.sin_le (by linarith : 0 ≤ (x+pi/8)/2) |>.trans
      (show (x+pi/8)/2 ≤ 3/4*((y+pi/6)/2) by linarith))
    (Real.sin_le (by linarith : 0 ≤ (x-pi/8)/2) |>.trans
      (show (x-pi/8)/2 ≤ 9/16*((y-pi/6)/2) by linarith))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (by linarith)
  have ay := mul_le_mul
    (sin_lower (a := 0.89) (b := 0.8) (by linarith : 0 ≤ (y+pi/6)/2) (by linarith) (by norm_num))
    (sin_lower (a := 0.99) (b := 0.14) (by linarith : 0 ≤ (y-pi/6)/2) (by linarith) (by norm_num))
    (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have e : 184 * (cos x - cos (pi/8)) ≥ 90 * (cos y - cos (pi/6)) := by
    rw [Real.cos_sub_cos, Real.cos_sub_cos]
    linarith only [ax, ay, mul_nonneg (by linarith : 0 ≤ y+pi/6) (by linarith : 0 ≤ y-pi/6)]
  rw [Real.cos_pi_div_eight, Real.cos_pi_div_six] at e
  have h2 : 1.414 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h4 : 1.8475 < √(2+√2) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  linarith

lemma chord (l : 4 ≤ r) (u : r ≤ 6) (hy : r*y = pi) :
    0.158*(r+4) ≤ 0.99*(2*cos y) - 1/8 := by
  have hp := Real.pi_pos
  have H := strictConcaveOn_cos_Icc.concaveOn.2
    (show pi/4 ∈ Set.Icc (-(pi/2)) (pi/2) from ⟨by linarith, by linarith⟩)
    (show pi/6 ∈ Set.Icc (-(pi/2)) (pi/2) from ⟨by linarith, by linarith⟩)
    (show 0 ≤ (6-r)/2 by linarith) (show 0 ≤ (r-4)/2 by linarith) (by ring)
  simp only [smul_eq_mul, Real.cos_pi_div_four, Real.cos_pi_div_six] at H
  have e : y ≤ (6-r)/2*(pi/4)+(r-4)/2*(pi/6) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    linarith only [hy, mul_nonneg hp.le (mul_nonneg (by linarith : 0 ≤ 6-r) (by linarith : 0 ≤ r-4))]
  have H' := H.trans (Real.cos_le_cos_of_nonneg_of_le_pi
    ((mul_pos_iff_of_pos_left (by linarith : 0 < r)).mp (by rw [hy]; exact hp)).le
    (by nlinarith) e)
  have h2 : 1.41 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : 1.73 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [H', l, u, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 6-r),
    mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ r-4)]

lemma poly_bound (l : 4 ≤ r) (_u : r ≤ 6) :
    (7-r) * (r*(r+2))^2 < 280*(r+4) := by
  let z := r - 5
  have zl : -1 ≤ z := by dsimp [z]; linarith
  have zp : 0 ≤ 412+166*z+22*z^2+z^3-245 := by
    nlinarith [mul_nonneg (sq_nonneg z) (by linarith : 0 ≤ z+1)]
  have := mul_nonneg (sq_nonneg z) zp
  have hr : r = z+5 := by dsimp [z]; ring
  rw [hr]
  linarith only [this, sq_nonneg (14*z-5)]

lemma inner_margin (l : 4 ≤ r) (u : r ≤ 6) (hx : (r+2)*x = pi) (hy : r*y = pi)
    (k : 0 < 2*cos y) :
    1-cos ((y-x)/2) + (7-r)/45 < (2*cos y) * (2-2*cos (y-x)) := by
  let D := r*(r+2)
  have d : 24 ≤ D := by dsimp [D]; nlinarith
  have e : D*(y-x) = 2*pi := by
    dsimp [D]
    linarith only [congrArg (fun t => (r+2)*t) hy, congrArg (fun t => r*t) hx]
  have ep : 0 < y-x := (mul_pos_iff_of_pos_left (by linarith : 0 < D)).mp (by rw [e]; positivity)
  have eb : (y-x)/2 ≤ 1/6 := by nlinarith [Real.pi_lt_d2]
  have s := sin_lower (a := 0.995) (by linarith : 0 ≤ (y-x)/2) eb (by norm_num)
  have loss : 0.99*(y-x)^2 ≤ 2-2*cos (y-x) := by
    have eq := Real.cos_two_mul' ((y-x)/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at eq
    linarith only [eq, Real.sin_sq_add_cos_sq ((y-x)/2), pow_le_pow_left₀ (by linarith) s 2, sq_nonneg (y-x)]
  have low : 39.4 < D^2 * (y-x)^2 := by
    rw [← mul_pow, e]
    nlinarith [Real.pi_gt_d2]
  have a : (7-r)/45 < 0.158*(r+4)*(y-x)^2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ D^2)
    have p : (7-r)*D^2 < 280*(r+4) := poly_bound l u
    linarith only [p, mul_lt_mul_of_pos_left low (by linarith : 0 < r+4), l]
  linarith only [a, Real.one_sub_sq_div_two_le_cos (x := (y-x)/2),
    mul_le_mul_of_nonneg_left loss k.le,
    mul_le_mul_of_nonneg_right (chord l u hy) (sq_nonneg (y-x))]

end Scalar


section Diagram
variable {i a b j : B} {κ : ℝ}

def Tip (M : CoxeterMatrix B) (a : B) : Prop :=
  ∃ i, ∀ j, Gm M a j = if j = i then 1 else 0

lemma tip_edge (G : Dg M v κ) (ha : Tip M a) (e : Gm M i a ≠ 0) :
    Gm M i a = 1 ∧ (∀ j, j ≠ i → Gm M a j = 0) ∧ κ * v a = v i := by
  obtain ⟨p,hp⟩ := ha
  rw [G.symm, hp] at e
  obtain rfl : i = p := by by_contra h; simp [h] at e
  refine ⟨by rw [G.symm, hp, ite_eq_left rfl], fun j hj => by rw [hp, ite_eq_right hj], ?_⟩
  rw [← G.eig]
  simp [hp]

lemma not_tip (G : Dg M v κ) (hi : ¬ Tip M i) : 2 ≤ Dq M i := by
  obtain ⟨p, -, -, hp⟩ := G.third i i
  have ep : Gm M i p ≠ 0 := by tauto
  by_contra! h
  have hp' : Gm M i p = 1 := (G.cases ep).resolve_right (by have := D1 (M := M) i p; linarith)
  apply hi
  refine ⟨p, fun j => ?_⟩
  split_ifs with hj
  · rwa [hj]
  by_contra h1
  have := D2 (M := M) i hj
  nlinarith [G.one_le h1]

lemma third_of_card (c : Fintype.card B ≤ 3) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b)
    (x : B) : x = i ∨ x = a ∨ x = b := by
  have eq : ({i,a,b} : Finset B) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [ia, ib, ab] using c
  have : x ∈ ({i,a,b} : Finset B) := eq.symm ▸ Finset.mem_univ x
  simpa using this

lemma degree_two (G : Dg M v (kap h)) (hl : 4 ≤ h) (hs : Fintype.card B * h ≤ 20)
    (ab : a ≠ b) (ea : Gm M i a ≠ 0) (eb : Gm M i b ≠ 0) :
    ∀ x, x ≠ a → x ≠ b → Gm M i x = 0 := by
  intro x xa xb
  by_contra ex
  by_cases hc : Fintype.card B ≤ 3
  · have := third_of_card hc (adj_of_Gm ea).1 (adj_of_Gm eb).1 ab x
    exact (adj_of_Gm ex).1 (by tauto)
  have := Nat.mul_le_mul_right h (by omega : 4 ≤ Fintype.card B)
  have ku := kap_mono (by omega : 1 ≤ h) (by omega : h < 6)
  have kk : kap h ^ 2 < 3 := by nlinarith [k6, G.k0]
  have := D3 (M := M) i xa xb ab
  nlinarith [G.one_le ex, G.one_le ea, G.one_le eb, G.D_le i]

lemma fork_order (G : Dg M v (kap h)) (hl : 4 ≤ h) (hs : Fintype.card B * h ≤ 20)
    (ab : a ≠ b) (ea : Gm M i a ≠ 0) (eb : Gm M i b ≠ 0)
    (ta : Tip M a) (tb : Tip M b) : h = 4 := by
  obtain ⟨e1, -, a1⟩ := tip_edge G ta ea
  obtain ⟨e2, -, a2⟩ := tip_edge G tb eb
  have e := G.eig i
  have tz := degree_two G hl hs ab ea eb
  rw [Finset.sum_eq_add a b ab (fun j _ hj => by rw [tz j hj.1 hj.2, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), e1, e2] at e
  have k : kap h ^ 2 = 2 := by
    apply mul_right_cancel₀ (G.pos i).ne'
    linarith only [a1, a2, congrArg (fun t => kap h * t) e]
  by_contra h4
  have k' := kap_mono (by decide : 1 ≤ 4) (by omega : 4 < h)
  have k0 : 0 < kap 4 := by norm_num [kap,Real.cos_pi_div_four]
  nlinarith [k4]

lemma adjacent_bit (χ : Bicolouring cs) (e : Gm M i j ≠ 0) :
    bit χ i + bit χ j = 1 := bit_adj χ (adj_of_Gm e).1 (adj_of_Gm e).2

lemma two_edges (χ : Bicolouring cs) (G : Dg M v (kap h)) (hl : 4 ≤ h)
    (hs : Fintype.card B*h ≤ 20) (ab : a ≠ b) (ea : Gm M i a = 1)
    (eb : Gm M i b = 1) : h ≤ 5 := by
  by_contra! hh
  have c : Fintype.card B ≤ 3 := by
    have := Nat.mul_le_mul_left (Fintype.card B) (by omega : 6 ≤ h)
    omega
  have ta (x y : B) (xy : x ≠ y) (ex : Gm M i x = 1) (ey : Gm M i y = 1) : Tip M x := by
    have ex' := ex.trans_ne one_ne_zero
    have ey' := ey.trans_ne one_ne_zero
    refine ⟨i, fun j => ?_⟩
    split_ifs with hj
    · rw [hj, G.symm, ex]
    by_contra e
    have t := third_of_card c (adj_of_Gm ex').1 (adj_of_Gm ey').1 xy j
    have jy : j = y := by have := (adj_of_Gm e).1; tauto
    subst j
    have := adjacent_bit χ ex'
    have := adjacent_bit χ ey'
    have := adjacent_bit χ e
    omega
  have := fork_order G hl hs ab (ea.trans_ne one_ne_zero) (eb.trans_ne one_ne_zero)
    (ta a b ab ea eb) (ta b a ab.symm eb ea)
  omega

lemma unique_tip (G : Dg M v (kap h)) (hu : 6 ≤ h) (hs : Fintype.card B*h ≤ 20)
    (ta : Tip M a) (tb : Tip M b) : a = b := by
  by_contra ab
  have c : Fintype.card B ≤ 3 := by
    have := Nat.mul_le_mul_left (Fintype.card B) hu
    omega
  obtain ⟨i,ei⟩ := ta
  have ea : Gm M i a ≠ 0 := by rw [G.symm, ei, ite_eq_left rfl]; exact one_ne_zero
  have ib : i ≠ b := by
    rintro rfl
    obtain ⟨x,xi,xa,o⟩ := G.third i a
    rcases o with o|o
    · exact o ((tip_edge G tb (by rw [G.symm]; exact ea : Gm M a i ≠ 0)).2.1 x xa)
    · exact o (by rw [ei, ite_eq_right xi])
  obtain ⟨x,xi,xa,o⟩ := G.third i a
  have xb : x = b := by have := third_of_card c (adj_of_Gm ea).1 ib ab x; tauto
  subst x
  have eb := o.resolve_right (by rw [ei, ite_eq_right xi]; simp)
  have := fork_order G (by omega) hs ab ea eb ⟨i,ei⟩ tb
  omega

lemma small_k (G : Dg M v (kap h)) (hl : 4 ≤ h) (hu : h ≤ 5) :
    kap h ^ 2 ≤ kap h + 1 := by
  have k : kap h ≤ kap 5 := by
    rcases hu.eq_or_lt with e | e
    · rw [e]
    · exact (kap_mono (by omega) e).le
  have t : kap 5 ^ 2 = kap 5 + 1 := by
    norm_num [kap, Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  nlinarith [G.k1, mul_nonneg (sub_nonneg.mpr k) (by linarith [G.k1] : 0 ≤ kap 5 + kap h - 1)]

lemma local_peak (χ : Bicolouring cs) (G : Dg M v (kap h)) (hl : 4 ≤ h) (hu : h ≤ 6)
    (hs : Fintype.card B*h ≤ 20) (hi : ¬ Tip M i) (ij : i ≠ j) (o : Odd (M i j)) :
    v j ≤ v i := by
  by_cases hb : Big M i
  · exact (G.big_lt hb (G.odd ij o)).le
  have ku : kap h ^ 2 ≤ 3 := by
    rcases hu.eq_or_lt with rfl|u
    · exact k6.le
    · have := kap_mono (by omega : 1 ≤ h) u
      nlinarith [G.k0,k6]
  have e : Gm M i j = 1 := by
    rcases G.odd ij o with e|e
    · exact e
    · nlinarith [G.sq_lt i j, G.nn i j]
  have si := G.simp_of hb e
  have other : ∃ b, j ≠ b ∧ Gm M i b = 1 := by
    by_contra! hh
    apply hi
    refine ⟨j, fun b => ?_⟩
    split_ifs with h
    · rwa [h]
    exact (si b).resolve_right (hh b (Ne.symm h))
  obtain ⟨b,jb,eb⟩ := other
  have k := small_k G hl (two_edges χ G hl hs jb e eb)
  have cap := G.cap1 i j
  rw [e] at cap
  apply le_of_mul_le_mul_left _ G.k0
  linarith only [cap, mul_le_mul_of_nonneg_right k (G.pos i).le,
    mul_le_mul_of_nonneg_right (not_tip G hi) (G.pos i).le]

lemma weak_step (G : Dg M v κ) {x p y : B} (h : v x ≤ v p) (hp : Gm M x p ≠ 0)
    (hy : Gm M x y ≠ 0) (hyp : y ≠ p) : v y ≤ v x := by
  have z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p,y} : Finset B))
    (fun j _ _ => mul_nonneg (G.nn x j) (G.pos j).le)
  rw [Finset.sum_pair hyp.symm, G.eig] at z
  linarith only [z, h, mul_lt_mul_of_pos_right G.k2 (G.pos x),
    mul_le_mul_of_nonneg_right (G.one_le hp) (G.pos p).le,
    mul_le_mul_of_nonneg_right (G.one_le hy) (G.pos y).le]

inductive Down (M : CoxeterMatrix B) (v : B → ℝ) (i : B) : B → Prop
  | root : Down M v i i
  | step {p x : B} (prev : Down M v i p) (edge : Gm M x p ≠ 0) (le : v x ≤ v p) : Down M v i x

lemma Down.le (d : Down M v i j) : v j ≤ v i := by
  induction d with
  | root => exact le_rfl
  | step _ _ h t => exact h.trans t

lemma peak (χ : Bicolouring cs) (G : Dg M v (kap h)) (hl : 4 ≤ h) (hu : h ≤ 6)
    (hs : Fintype.card B*h ≤ 20) (hi : ¬ Tip M i) (o : F13.OddJoined M i j) : v j ≤ v i := by
  suffices t : Down M v i j from t.le
  unfold F13.OddJoined at o
  induction o with
  | refl => exact .root
  | @tail x y _ xy ih =>
    by_cases e : x = y
    · rwa [← e]
    have ex : Gm M x y ≠ 0 := by
      intro h0
      have := G.odd e xy
      rw [h0] at this
      norm_num at this
    have ey : Gm M y x ≠ 0 := by rwa [G.symm]
    cases ih with
    | root => exact .step .root ey (local_peak χ G hl hu hs hi e xy)
    | @step p _ d hp vp =>
      by_cases e' : y = p
      · rwa [e']
      exact .step (.step d hp vp) ey (weak_step G vp hp ex e')

end Diagram


open Classical in
noncomputable def tips (M : CoxeterMatrix B) (i : B) : Finset B :=
  Finset.univ.filter fun j => Gm M i j ≠ 0 ∧ Tip M j

open Classical in
noncomputable def extra (M : CoxeterMatrix B) (X : Finset (ℕ × B)) : ℕ :=
  if ∃ x ∈ X, Tip M x.2 then 1 else 0

open Classical in
noncomputable def part (M : CoxeterMatrix B) (v : B → ℝ) (i : B) : ℝ :=
  if Tip M i then v i else 0

noncomputable def weight (M : CoxeterMatrix B) (v : B → ℝ) (i : B) : ℝ :=
  v i + part M v i / 45

variable {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ}

lemma mem_tips {j : B} : j ∈ tips M i ↔ Gm M i j ≠ 0 ∧ Tip M j := by
  classical
  simp [tips]

def Central (h s : ℕ) (X : Finset (ℕ × B)) : Prop :=
  ∀ x ∈ X, h < 2 * (s + 2 - x.1) ∧ 2 * s < 2 * x.1 + h

lemma count_tips (G : Dg M v (kap χ.order)) (hl : 4 ≤ χ.order) (hu : χ.order ≤ 6)
    (hs : Fintype.card B * χ.order ≤ 20) (C : CarrierAt cs χ ω (s+1) i X b)
    (hi : bit χ i = s % 2) (cen : Central χ.order s X) :
    (tips M i).card + extra M X + χ.order ≤ 7 := by
  classical
  have two : (tips M i).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp h
    exact (mem_tips.mp hc).1 (degree_two G hl hs ab (mem_tips.mp ha).1
      (mem_tips.mp hb).1 c ac.symm bc.symm)
  have fork : 1 < (tips M i).card → χ.order = 4 := by
    intro h
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
    obtain ⟨ea,ta⟩ := mem_tips.mp ha
    obtain ⟨eb,tb⟩ := mem_tips.mp hb
    exact fork_order G hl hs ab ea eb ta tb
  unfold extra
  split_ifs with e
  · by_contra! h
    obtain ⟨x,hx,tx⟩ := e
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < (tips M i).card)
    obtain ⟨ea,ta⟩ := mem_tips.mp ha
    have eq := unique_tip G (by omega) hs ta tx
    have bitA := adjacent_bit χ ea
    rw [eq, C.plc x hx, hi] at bitA
    have := cen x hx
    omega
  · omega

lemma frame_mass {κ : ℝ} (G : Dg M v κ) {p : B → ℝ} (bound : ∀ j, p j ≤ Gm M i j) :
    κ * (∑ j, p j * part M v j) ≤ ((tips M i).card : ℝ) * v i := by
  classical
  have e : ((tips M i).card : ℝ) * v i =
      ∑ j, if Gm M i j ≠ 0 ∧ Tip M j then v i else 0 := by
    rw [← Finset.sum_filter]
    simp [tips]
  rw [e, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have pos : 0 ≤ part M v j := by unfold part; split <;> simp [le_of_lt (G.pos j)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bound j) pos) G.k0.le).trans ?_
  by_cases ej : Gm M i j = 0
  · simp [ej]
  by_cases tj : Tip M j
  · obtain ⟨e1, -, e2⟩ := tip_edge G tj ej
    simp [part,tj,e1,e2]
  · simp [part,tj]

lemma extra_bound {x : ℕ × B} (hx : x ∈ X) (hv : ∀ j, 0 < v j) :
    part M v x.2 ≤ (extra M X : ℝ) * v x.2 := by
  classical
  by_cases t : Tip M x.2
  · have : ∃ y ∈ X, Tip M y.2 := ⟨x,hx,t⟩
    simp [part,t,extra,this]
  · simp only [part,ite_eq_right t]
    exact mul_nonneg (Nat.cast_nonneg _) (hv _).le


lemma sin_inside {a y : ℝ} (a0 : 0 ≤ a) (l : a ≤ y) (u : y + a ≤ pi) :
    sin a ≤ sin y := by
  rw [← sub_nonneg, Real.sin_sub_sin]
  exact mul_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith))) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

lemma sine_bounds {r t p k : ℝ} (l : 4 ≤ r) (t0 : 0 < t) (p0 : 0 < p)
    (ht : (r+2)*t = pi) (hp : r*p = pi) (k2 : 2 ≤ k) (kr : k+2 ≤ r)
    (kl : r ≤ 2*k+1) (ku : 2*k ≤ r+1) :
    sin ((k+1)*t - t) ≤ sin ((k+1)*t) ∧
    2 * sin t ≤ sin ((k+1)*t) ∧
    2 * cos p * sin p ≤ sin (k*p) ∧
    1 - cos ((k+1)*t - k*p) ≤ 1 - cos ((p-t)/2) := by
  have ti : 6*t ≤ pi := by nlinarith
  have pt : t ≤ p := by nlinarith
  have b1 : 0 ≤ (k+1)*t - t := by nlinarith
  refine ⟨sin_inside b1 (by linarith) (by nlinarith), ?_, ?_, ?_⟩
  · have st : 0 ≤ sin t := Real.sin_nonneg_of_nonneg_of_le_pi t0.le (by linarith)
    have st' : sin t ≤ 1/2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    refine le_trans ?_ (sin_inside (a := 3*t) (by linarith) (by nlinarith) (by nlinarith))
    rw [Real.sin_three_mul]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ st st' 2) st]
  · rw [mul_assoc, mul_comm (cos p), ← mul_assoc, ← Real.sin_two_mul]
    exact sin_inside (by linarith) (by nlinarith) (by nlinarith)
  · rw [sub_le_sub_iff_left, ← Real.cos_abs ((k+1)*t-k*p)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith only [ht, hp, mul_le_mul_of_nonneg_right ku (sub_nonneg.mpr pt)]
    · linarith only [ht, hp, mul_le_mul_of_nonneg_right kl (sub_nonneg.mpr pt)]

noncomputable def lag (s : ℕ) (x : ℕ × B) : ℝ := (s : ℝ)+1-x.1

noncomputable def psi (χ : Bicolouring cs) : ℝ := pi / χ.order

lemma psi_mul (χ : Bicolouring cs) : (χ.order : ℝ) * psi χ = pi := by
  have h0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by have := ord_pos cs χ; omega : χ.order ≠ 0)
  unfold psi
  field_simp

lemma central_bounds (l : 4 ≤ χ.order) (cen : Central χ.order s X)
    (x : ℕ × B) (hx : x ∈ X) :
    sin (ta χ (s+1) x - ang χ) ≤ sin (ta χ (s+1) x) ∧
    2 * sin (ang χ) ≤ sin (ta χ (s+1) x) ∧
    kap χ.order * sin (psi χ) ≤ sin (lag s x * psi χ) ∧
    1 - cos (ta χ (s+1) x - lag s x * psi χ) ≤ 1 - cos ((psi χ-ang χ)/2) := by
  have H := cen x hx
  have p0 : 0 < psi χ := by have h0 := ord_pos cs χ; unfold psi; positivity
  have l' : (4 : ℝ) ≤ χ.order := by exact_mod_cast l
  have e : ta χ (s+1) x = (lag s x+1)*ang χ := by unfold lag ta; push_cast; ring
  rw [e]
  have a : (x.1 : ℝ)+1 ≤ s := by exact_mod_cast (by omega : x.1+1 ≤ s)
  have b : (s : ℝ)+3 ≤ χ.order + (x.1 : ℝ) := by exact_mod_cast (by omega : s+3 ≤ χ.order+x.1)
  have c : (χ.order : ℝ) + 2*x.1 ≤ 2*(s : ℝ)+3 := by
    exact_mod_cast (by omega : χ.order + 2*x.1 ≤ 2*s+3)
  have d : 2*(s : ℝ)+1 ≤ χ.order+2*(x.1 : ℝ) := by
    exact_mod_cast (by omega : 2*s+1 ≤ χ.order+2*x.1)
  exact sine_bounds (k := lag s x) l' (ang_pos χ) p0 (ang_mul χ) (psi_mul χ)
    (by unfold lag; linarith) (by unfold lag; linarith) (by unfold lag; linarith) (by unfold lag; linarith)

local notation "⟪" u ", " w "⟫" => F16.CoxeterMatrix.geometricForm M u w

section Rows
variable (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
    (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = cos (pi / χ.order) * v i)
    (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2)
    (hs : s ≤ χ.order) (hs' : χ.order ≤ s+1)

include hω hM C hi hs hs' in
lemma frame_le (hl : 4 ≤ χ.order) (cen : Central χ.order s X) (j : B) :
    pc χ ω s X b i j ≤ Gm M i j := by
  have ht := C.times hω hM hi hs hs'
  by_cases hj : bit χ j = s % 2
  · rw [(C.pc_eq hω hM hi hs hs' j).1 hj]
    exact Gm_nonneg cs _ _
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  have g : Gm M i j = ∑ x ∈ X, b x * ⟪rt cs χ (s+1,j), lv cs χ ω x⟫ := by
    rw [C.pair hω hi, ← Gm_form (M := M), ite_eq_right ij]
  have e : pc χ ω s X b i j = ∑ x ∈ X, b x * ⟪rt cs χ (s+1,j), lv cs χ ω x⟫ *
      (sin (ta χ (s+1) x - ang χ) / sin (ta χ (s+1) x)) := by
    unfold pc wv
    rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul, Gm_form, g]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have st := (sin_ta (χ := χ) (ht x hx).1 (ht x hx).2).1
    rw [map_smul, smul_eq_mul, Real.sin_sub, Real.cot_eq_cos_div_sin]
    field_simp
  rw [e,g]
  refine Finset.sum_le_sum fun x hx => mul_le_of_le_one_right ?_ ?_
  · have hx' := ht x hx
    have := bit_le χ j
    exact mul_nonneg (C.pos x hx).le (sgn cs χ hω hM (x := (s+1,j)) (y := x)
      (by show bit χ j = (s+1)%2; omega) (C.plc x hx) (by show x.1 < s+1; omega) (by show s+1+1 ≤ _; omega))
  · exact (div_le_one (sin_ta (χ := χ) (ht x hx).1 (ht x hx).2).1).mpr (central_bounds hl cen x hx).1

include hω he C hi in
lemma projection :
    ∑ x ∈ X, b x * (v x.2 * sin (lag s x * psi χ)) = 2 * sin (psi χ) * v i := by
  obtain ⟨_, Q, hQ⟩ := per_fun hω he (((s:ℝ)+1)*psi χ)
  have q1 := (hQ s i hi).2
  have q2 := (hQ (s+2) i (by omega)).2
  change Q _ = v i * sin ((s:ℝ)*psi χ - (s+1)*psi χ) at q1
  change Q _ = v i * sin (((s+2:ℕ):ℝ)*psi χ - (s+1)*psi χ) at q2
  push_cast at q2
  rw [show (s:ℝ)*psi χ - (s+1)*psi χ = -psi χ by ring, Real.sin_neg] at q1
  rw [show ((s:ℝ)+2)*psi χ - (s+1)*psi χ = psi χ by ring] at q2
  have h1 := congrArg Q C.eq
  rw [Nat.add_sub_cancel, map_sub, q1, show s+1+1=s+2 from rfl, q2, map_sum] at h1
  have h2 : ∑ x ∈ X, Q (b x • lv cs χ ω x) = -∑ x ∈ X, b x * (v x.2 * sin (lag s x * psi χ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul, smul_eq_mul, show lv cs χ ω x = lv cs χ ω (x.1,x.2) from rfl,
        (hQ x.1 x.2 (C.plc x hx)).2]
    unfold psi lag
    rw [show (x.1:ℝ) * (pi / χ.order) - (s+1)*(pi / χ.order) =
      -(((s:ℝ)+1-x.1)*(pi / χ.order)) by ring, Real.sin_neg]
    ring
  rw [h2] at h1
  linarith

end Rows


noncomputable def q (χ : Bicolouring cs) (s : ℕ) (b : ℕ × B → ℝ) (x : ℕ × B) : ℝ :=
  sin (ang χ) * b x / sin (ta χ (s+1) x)

noncomputable def err (χ : Bicolouring cs) (s : ℕ) (x : ℕ × B) : ℝ :=
  1 - cos (ta χ (s+1) x - lag s x * psi χ)

section Rows
variable (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
    (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = cos (pi / χ.order) * v i)
    (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2)
    (hs : s ≤ χ.order) (hs' : χ.order ≤ s+1)

include hω hM C hi hs hs' in
lemma q_nonneg (x : ℕ × B) (hx : x ∈ X) : 0 ≤ q χ s b x := by
  have ht := C.times hω hM hi hs hs' x hx
  exact div_nonneg (mul_nonneg (ang_range (χ := χ) hω hM).1.le (C.pos x hx).le)
    (sin_ta (χ := χ) ht.1 ht.2).1.le

include hω hM C hi hs hs' hv he in
lemma q_mass (G : Dg M v (kap χ.order)) (hl : 4 ≤ χ.order) (cen : Central χ.order s X) :
    kap χ.order * (∑ x ∈ X, q χ s b x * v x.2) ≤ v i := by
  have p0 : 0 < psi χ := by unfold psi; positivity
  have l : (4:ℝ) ≤ χ.order := by exact_mod_cast hl
  have ps : 0 < sin (psi χ) :=
    Real.sin_pos_of_pos_of_lt_pi p0 (by nlinarith [psi_mul χ])
  apply le_of_mul_le_mul_left _ (mul_pos two_pos ps)
  rw [← projection hω he C hi, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨_, a, c, _⟩ := central_bounds hl cen x hx
  have ht := C.times hω hM hi hs hs' x hx
  have qt : 2 * q χ s b x ≤ b x := by
    unfold q
    rw [← mul_div_assoc, div_le_iff₀ (sin_ta (χ := χ) ht.1 ht.2).1]
    linarith only [mul_le_mul_of_nonneg_right a (C.pos x hx).le]
  calc
    _ = (2*q χ s b x) * (v x.2 * (kap χ.order * sin (psi χ))) := by ring
    _ ≤ b x * (v x.2 * sin (lag s x * psi χ)) :=
      mul_le_mul qt (mul_le_mul_of_nonneg_left c (hv _).le)
        (mul_nonneg (hv _).le (mul_nonneg G.k0.le ps.le)) (C.pos x hx).le

include hω hM C hi hs hs' hv he in
lemma nonleaf_row (G : Dg M v (kap χ.order)) (hl : 4 ≤ χ.order) (hu : χ.order ≤ 6)
    (small : Fintype.card B * χ.order ≤ 20) (nt : ¬ Tip M i) :
    ∑ j, ent cs χ ω (s+1) X b i j * weight M v j < 2 * weight M v i := by
  classical
  have cen : Central χ.order s X := dom_times hω hM hv he C hi hs hs'
    fun j hj => peak χ G hl hu small nt (orbit_odd (cs := cs) hj)
  have fm := frame_mass G (frame_le hω hM C hi hs hs' hl cen)
  have qm := q_mass hω hM hv he C hi hs hs' G hl cen
  have q0 := q_nonneg hω hM C hi hs hs'
  have cost := count_tips G hl hu small C hi cen
  have cost' : ((tips M i).card : ℝ) + extra M X + χ.order ≤ 7 := by exact_mod_cast cost
  let k := kap χ.order
  let A := ent cs χ ω (s+1) X b i
  have pp : k * (∑ j, A j * part M v j) ≤ (7-(χ.order:ℝ)) * v i := by
    have e : ∑ j, A j * part M v j =
        (∑ j, pc χ ω s X b i j * part M v j) + ∑ x ∈ X, q χ s b x * part M v x.2 :=
      row_sum hω hM C hi hs hs' (part M v)
    have d : (∑ x ∈ X, q χ s b x * part M v x.2) ≤
        (extra M X : ℝ) * ∑ x ∈ X, q χ s b x * v x.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [mul_left_comm (extra M X : ℝ)]
      exact mul_le_mul_of_nonneg_left (extra_bound hx hv) (q0 x hx)
    rw [e]
    unfold k
    linarith only [fm, mul_le_mul_of_nonneg_left d G.k0.le,
      mul_le_mul_of_nonneg_left qm (Nat.cast_nonneg (α := ℝ) (extra M X)),
      mul_le_mul_of_nonneg_right cost' (hv i).le]
  let z := 1 - cos ((psi χ-ang χ)/2)
  have vz : k * (∑ j, A j * v j) ≤ k * (2*cos (psi χ-ang χ)*v i) + z * v i := by
    have e : ∑ j, A j * v j =
        2*cos (psi χ-ang χ)*v i + ∑ x ∈ X, q χ s b x * v x.2 * err χ s x := by
      unfold A
      rw [row_perron hω hM hv he C hi hs hs', Real.cos_sub]
      congr 1
      unfold psi
      ring
    have z0 : 0 ≤ z := sub_nonneg.mpr (Real.cos_le_one _)
    have d : (∑ x ∈ X, q χ s b x * v x.2 * err χ s x) ≤
        (∑ x ∈ X, q χ s b x * v x.2) * z := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (central_bounds hl cen x hx).2.2.2 (mul_nonneg (q0 x hx) (hv _).le)
    rw [e]
    unfold k
    linarith only [mul_le_mul_of_nonneg_left d G.k0.le, mul_le_mul_of_nonneg_right qm z0]
  have gap : z + (7-χ.order)/45 < k * (2-2*cos (psi χ-ang χ)) :=
    inner_margin (by exact_mod_cast hl) (by exact_mod_cast hu) (ang_mul χ) (psi_mul χ) G.k0
  have ew : weight M v i = v i := by simp [weight,part,nt]
  rw [ew]
  change ∑ j, A j * (v j + part M v j / 45) < _
  simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ k from G.k0.le)
  linarith only [pp, vz, mul_lt_mul_of_pos_right gap (hv i)]

end Rows


section Positive
variable {st : B → B} {θ ψ : ℝ}
  (F : Nf M h θ ψ v st N)

include F in
lemma weight_star (a : B) : weight M v (st a) = weight M v a := by
  classical
  have t (j : B) (hj : Tip M j) : Tip M (st j) := by
    obtain ⟨p,hp⟩ := hj
    refine ⟨st p, fun k => ?_⟩
    have e : Gm M (st j) k = Gm M j (st k) := by rw [← F.star j (st k), F.stst]
    have eq : st k = p ↔ k = st p := ⟨fun h => by rw [← h, F.stst], fun h => by rw [h,F.stst]⟩
    rw [e, hp]
    simp only [eq]
  have iff : Tip M (st a) ↔ Tip M a := ⟨fun h => by simpa only [F.stst] using t _ h, t a⟩
  simp only [weight, part, iff, F.vst]

lemma tip_row (G : Dg M v (kap χ.order)) (F : Nf M χ.order (ang χ) (psi χ) v st N)
    (hl : 4 ≤ χ.order) (hu : χ.order ≤ 6) (ti : Tip M i) :
    ∑ j, N i j * weight M v j < 2 * weight M v i := by
  classical
  obtain ⟨a,ha⟩ := ti
  have e : Gm M i a ≠ 0 := by rw [ha, ite_eq_left rfl]; exact one_ne_zero
  have eq := (tip_edge G (i := a) (a := i) ⟨a,ha⟩ (by rwa [G.symm])).2.2
  have nt : ¬ Tip M a := by
    intro t
    obtain ⟨x, xi, xa, hx⟩ := G.third i a
    rcases hx with h|h
    · exact h (by rw [ha, ite_eq_right xa])
    · exact h ((tip_edge G t e).2.1 x xi)
  let f : ℕ → B := fun k => if k = 1 then i else a
  have A : Arm M f 1 := by
    intro k k1 k2 j
    obtain rfl : k = 1 := by omega
    simp [f,ha]
  have r := F.arm f 1 A 1 le_rfl le_rfl (by omega) (weight M v)
  rw [weight_star F] at r
  have wi : weight M v i = v i + v i/45 := by simp [weight,part,show Tip M i from ⟨a,ha⟩]
  have wa : weight M v a = v a := by simp [weight,part,nt]
  simp only [f, ite_true, show (2:ℕ) ≠ 1 by decide, ite_false, Nat.cast_one,
    one_mul, one_add_one_eq_two, Real.sin_two_mul, add_zero, wa, wi, ← eq,
    show ¬ (2:ℕ) ≤ 1 by decide] at r
  have t0 := ang_pos χ
  have t1 := ang_mul χ
  have l : (4:ℝ) ≤ χ.order := by exact_mod_cast hl
  have u : (χ.order:ℝ) ≤ 6 := by exact_mod_cast hu
  have s0 : 0 < sin (ang χ) := Real.sin_pos_of_pos_of_lt_pi t0 (by nlinarith)
  have c0 : 0 < cos (ang χ) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have gap : 45*kap χ.order + 92 < 184*cos (ang χ) :=
    leaf_margin l u (ang_mul χ) (psi_mul χ)
  rw [wi]
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos two_pos s0) c0).le
  linarith only [r, mul_lt_mul_of_pos_right gap (mul_pos s0 (G.pos i))]

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

lemma weight_invariant (hω : IsFundamentalWeights M ω)
    (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
    (F : Nf M χ.order (ang χ) (psi χ) v st N)
    (i i' : B) (g : W) (h : ω i' = -ϱ g (ω i)) : weight M v i' = weight M v i := by
  obtain ⟨u, hu⟩ : ∃ u, bit χ i = (u + χ.order) % 2 :=
    ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
  have t : ϱ (xw cs χ (u + χ.order)) (ω i) = -ϱ (xw cs χ u) (ω (st i)) := hs2 i u hu
  have ei : ω i = -ϱ ((xw cs χ (u + χ.order))⁻¹ * xw cs χ u) (ω (st i)) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← map_neg, ← t,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  have e : ω i' = ϱ (g * ((xw cs χ (u + χ.order))⁻¹ * xw cs χ u)) (ω (st i)) := by
    rw [h]
    conv_lhs => rw [ei]
    rw [map_neg, neg_neg, ← F16.Glue.geometricRepresentation_mul_apply]
  have ew : ω (st i) = ω i' := by
    rw [e]
    refine (FANTIGHT.dom_eq hω ?_).symm
    rw [← e]
    intro l
    show 0 ≤ ⟪simpleRoot l, ω i'⟫
    rw [hω i' l]
    split_ifs <;> norm_num
  rw [← wt_inj (M := M) hω ew, weight_star F]

lemma strict_radius (hB : Nonempty B) (nn : ∀ i j, 0 ≤ N i j)
    {f : B → ℝ} (hp : ∀ i, 0 < f i) (hf : ∀ i, ∑ j, N i j * f j < 2 * f i) :
    spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (Finset.univ : Finset B)
    (fun i => (∑ j, N i j * f j) / f i) Finset.univ_nonempty
  have c0 : 0 ≤ (∑ j, N a j * f j) / f a := div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (nn a j) (hp j).le) (hp a).le
  refine lt_of_le_of_lt (rho_le nn hp c0 fun i =>
    (div_le_iff₀ (hp i)).1 (ha i (Finset.mem_univ i))) ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ((div_lt_iff₀ (hp a)).2 (hf a))

theorem positive (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hω : IsFundamentalWeights M ω) (hN : IsFanMatrix cs χ ω N)
    (hc : 3 ≤ Fintype.card B) (hs : Fintype.card B * χ.order ≤ 20) :
    (∃ v : B → ℝ, (∀ i, 0 < v i) ∧
      (∀ i, ∑ j, Gm M i j * v j = kap χ.order * v i) ∧
      FANROWCERT.IsHeight cs ω N (weight M v)) ∧
    spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 := by
  classical
  have h2 := ord_two cs χ hω hM
  obtain ⟨v,hv,he⟩ := perron cs χ hM
  obtain ⟨st,hs1,hs2⟩ := star_ex cs χ hω hM
  have G : Dg M v (kap χ.order) := mkDg cs hM hc h2 hv he
  have nn : ∀ i j, 0 ≤ N i j := by
    intro i j
    obtain ⟨s,X,b,hi,h1,h3,C,e⟩ := N_data hM hN i
    rw [e]
    exact (C.ent_nonneg hω hM hi h1 h3 j).1
  have F := mkNf hω hM hN hv he hs1 hs2 nn
  have hl := rank_order G h2
  have hu : χ.order ≤ 6 := by have := Nat.mul_le_mul_right χ.order hc; omega
  have hp (i : B) : 0 < weight M v i := by
    have := hv i
    unfold weight part
    split <;> linarith
  have row (i : B) : ∑ j, N i j * weight M v j < 2 * weight M v i := by
    by_cases t : Tip M i
    · exact tip_row G F hl hu t
    obtain ⟨s,X,b,hi,h1,h3,C,e⟩ := N_data hM hN i
    simp_rw [e]
    exact nonleaf_row hω hM hv he C hi h1 h3 G hl hu hs t
  exact ⟨⟨v,hv,G.eig,hp,weight_invariant hω hs2 F,row⟩, strict_radius hM.1 nn hp row⟩

end Positive


section Paths
variable {r d : ℕ} {e : ℕ → B}

/-- A path numbered 1 through r+2. The last edge has squared weight 1+d.
The row equations specify all edges including zeros. -/
structure EndPath (M : CoxeterMatrix B) (r d : ℕ) (e : ℕ → B) : Prop where
  length : 1 ≤ r
  size : Fintype.card B = r+2
  numbering : Set.BijOn e (Set.Icc 1 (r+2)) Set.univ
  initial : FANRAD.Arm M e r
  last : Gm M (e (r+1)) (e (r+2)) ^ 2 = 1 + (d : ℝ)
  middle : ∀ j, j ≠ e r → j ≠ e (r+2) → Gm M (e (r+1)) j = 0
  terminal : ∀ j, j ≠ e (r+1) → Gm M (e (r+2)) j = 0

lemma arm_inj {κ : ℝ} (G : Dg M v κ) (A : FANRAD.Arm M e r) :
    Set.InjOn e (Set.Icc 1 (r+1)) := by
  have ne : ∀ b, b ≤ r+1 → ∀ a, 1 ≤ a → a < b → e a ≠ e b := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro hb a ha hab h
      by_cases adj : b = a+1
      · subst b
        exact (adj_of_Gm (A.next ha (by omega))).1 h
      have edge := A.next (k := b-1) (by omega) (by omega)
      rw [show b-1+1=b by omega, ← h, G.symm, A a ha (by omega)] at edge
      by_cases nxt : e (b-1) = e (a+1)
      · by_cases near : b = a+2
        · subst b
          exact (A.ne2 G (k := a+1) (by omega) (by omega)) h.symm
        exact ih (b-1) (by omega) (by omega) (a+1) (by omega) (by omega) nxt.symm
      rw [ite_eq_right nxt, zero_add] at edge
      split_ifs at edge with back
      · exact ih (b-1) (by omega) (by omega) (a-1) (by omega) (by omega) back.2.symm
      exact edge rfl
  rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩ eq
  exact le_antisymm (le_of_not_gt fun h => ne a ha' b hb h eq.symm)
    (le_of_not_gt fun h => ne b hb' a ha h eq)

lemma numbered {k : ℕ} (size : Fintype.card B = k)
    (cover : ∀ j : B, ∃ a, 1 ≤ a ∧ a ≤ k ∧ e a = j) :
    Set.BijOn e (Set.Icc 1 k) Set.univ := by
  have all : (Finset.Icc 1 k).image e = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨a,h1,h2,h3⟩ := cover j
    exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨h1,h2⟩,h3⟩
  have h : ((Finset.Icc 1 k).image e).card = (Finset.Icc 1 k).card := by
    rw [all, Finset.card_univ, size, Nat.card_Icc]; omega
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · simpa using Finset.card_image_iff.mp h
  · intro j _
    obtain ⟨a,h1,h2,h3⟩ := cover j
    exact ⟨a,⟨h1,h2⟩,h3⟩

lemma full_numbering {κ : ℝ} (G : Dg M v κ) (P : Full M e r) (hr : 1 ≤ r) :
    Fintype.card B = r+1 ∧ Set.BijOn e (Set.Icc 1 (r+1)) Set.univ := by
  have all : (Finset.Icc 1 (r+1)).image e = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨a,h1,h2,h3⟩ := P.all G hr j
    exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨h1,h2⟩,h3⟩
  have eq : Fintype.card B = r+1 := by
    rw [← Finset.card_univ, ← all, Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · simpa using arm_inj G P.1
  exact ⟨eq, numbered eq (P.all G hr)⟩

lemma from_full {κ : ℝ} (G : Dg M v κ) (P : Full M e (r+1)) (hr : 1 ≤ r) :
    EndPath M r 0 e := by
  obtain ⟨c,t⟩ := full_numbering G P (by omega)
  refine ⟨hr,c,t,fun k h1 hk => P.1 k h1 (by omega), ?_, ?_, ?_⟩
  · rw [P.1.one G (by omega : 1 ≤ r+1) le_rfl]; norm_num
  · intro j j1 j2
    rw [P.1 (r+1) (by omega) le_rfl j, Nat.add_sub_cancel, ite_eq_right j2,
      ite_eq_right (fun h => j1 h.2), zero_add]
  · intro j hj
    rw [P.2, ite_eq_right hj]

lemma simple_end {κ : ℝ} (G : Dg M v κ) (P : EndPath M r 0 e) : Full M e (r+1) := by
  have hr := P.length
  have e1 : Gm M (e (r+1)) (e (r+2)) = 1 := by
    have := P.last
    rw [Nat.cast_zero,add_zero] at this
    nlinarith [G.nn (e (r+1)) (e (r+2))]
  have ne : e r ≠ e (r+2) := fun h =>
    absurd (P.numbering.2.1 ⟨hr,by omega⟩ ⟨by omega,le_rfl⟩ h) (by omega)
  constructor
  · intro k h1 hk j
    by_cases sk : k ≤ r
    · exact P.initial k h1 sk j
    obtain rfl : k = r+1 := by omega
    rw [Nat.add_sub_cancel]
    by_cases a : j = e r
    · rw [ite_eq_right (by rwa [a] : j ≠ e (r+1+1)), ite_eq_left ⟨by omega,a⟩,
        a, G.symm, P.initial.one G hr le_rfl, zero_add]
    rw [ite_eq_right (fun h : 2 ≤ r+1 ∧ j = e r => a h.2), add_zero]
    split_ifs with b
    · rw [b,e1]
    exact P.middle j a b
  · intro j
    split_ifs with a
    · rw [a,G.symm,e1]
    exact P.terminal j a

lemma weighted_end (G : Dg M v (kap h)) (h2 : 2 ≤ h) (P : EndPath M r 1 e) :
    h = 2*r+4 := by
  have hr := P.length
  have ne : e r ≠ e (r+2) := fun h =>
    absurd (P.numbering.2.1 ⟨hr,by omega⟩ ⟨by omega,le_rfl⟩ h) (by omega)
  have g1 := P.initial.one G hr le_rfl
  have g2 : Gm M (e (r+1)) (e (r+2)) ^ 2 = 2 := by simpa [one_add_one_eq_two] using P.last
  have big : Big M (e (r+1)) := by
    have t := D2 (M := M) (e (r+1)) ne
    rw [g2,G.symm _ (e r),g1] at t
    unfold Big
    linarith
  have len := P.initial.len G h2 rfl hr big
  have a1 := P.initial.sin G rfl r hr (by omega)
  have a2 := P.initial.sin G rfl (r+1) (by omega) le_rfl
  have mid := G.eig (e (r+1))
  rw [Finset.sum_eq_add _ _ ne (fun j _ hj => by rw [P.middle j hj.1 hj.2,zero_mul])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    G.symm _ (e r), g1, one_mul] at mid
  have tip := G.eig (e (r+2))
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (e (r+1)))
    (fun j _ hj => by rw [P.terminal j hj,zero_mul]), G.symm (e (r+2))] at tip
  let p := pi/(h:ℝ)
  have p0 : 0 < p := by unfold p; positivity
  have hp : (h:ℝ)*p = pi := by unfold p; field_simp
  have hh : (2:ℝ) ≤ h := by exact_mod_cast h2
  have s0 := Real.sin_pos_of_pos_of_lt_pi p0 (by nlinarith)
  have recu : kap h * v (e r) = (kap h ^ 2 - 2) * v (e (r+1)) := by
    linear_combination kap h * mid + Gm M (e (r+1)) (e (r+2)) * tip - v (e (r+1)) * g2
  have f : 2*cos p * sin (r*p) = ((2*cos p)^2-2) * sin (((r:ℝ)+1)*p) := by
    apply mul_left_cancel₀ (G.pos (e 1)).ne'
    push_cast at a2
    unfold p
    unfold kap at recu
    linear_combination sin (pi/h) * recu - 2*cos (pi/h) * a1 + ((2*cos (pi/h))^2-2) * a2
  have sub := Real.sin_sub (((r:ℝ)+1)*p) p
  rw [show ((r:ℝ)+1)*p-p = r*p by ring] at sub
  have zero : cos (((r:ℝ)+2)*p) = 0 := by
    apply mul_left_cancel₀ s0.ne'
    rw [mul_zero, show ((r:ℝ)+2)*p = ((r:ℝ)+1)*p+p by ring,Real.cos_add]
    rw [sub] at f
    linear_combination (-1/2)*f - sin (((r:ℝ)+1)*p)*Real.sin_sq_add_cos_sq p
  by_contra hn
  have hi : 2*(r:ℝ)+5 ≤ h := by exact_mod_cast (by omega : 2*r+5 ≤ h)
  exact absurd zero (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) r],
    by nlinarith⟩).ne'

lemma path_order (G : Dg M v (kap h)) (h2 : 2 ≤ h) (P : EndPath M r d e) (hd : d ≤ 1) :
    h = r+3 + d*(r+1) := by
  have hr := P.length
  rcases Nat.eq_zero_or_pos d with hd'|hd'
  · subst d
    have t := (simple_end G P).order (ψ := pi/h) G h2 (by field_simp) (by omega)
    omega
  · obtain rfl : d = 1 := by omega
    have t := weighted_end G h2 P
    omega

end Paths


section Shape

lemma outside_zero {i a b : B} (χ : Bicolouring cs) (hc : Fintype.card B ≤ 3)
    (ab : a ≠ b) (ea : Gm M i a ≠ 0) (eb : Gm M i b ≠ 0) (j : B) (hj : j ≠ i) :
    Gm M a j = 0 := by
  by_contra e
  have hh := third_of_card hc (adj_of_Gm ea).1 (adj_of_Gm eb).1 ab j
  have jb : j = b := by have := (adj_of_Gm e).1; tauto
  subst j
  have := adjacent_bit χ ea
  have := adjacent_bit χ eb
  have := adjacent_bit χ e
  omega

lemma from_big (χ : Bicolouring cs) (G : Dg M v (kap h)) (hl : 4 ≤ h)
    (hs : Fintype.card B * h ≤ 20) (hb : Big M i) :
    ∃ e, EndPath M 1 1 e := by
  have h6 : 6 ≤ h := by
    by_contra! lt
    have := kap_mono (by omega : 1 ≤ h) lt
    unfold Big at hb
    nlinarith [G.k0, G.D_le i, k6]
  have hc : Fintype.card B ≤ 3 := by
    have := Nat.mul_le_mul_left (Fintype.card B) h6
    omega
  have he : h = 6 := by have := Nat.mul_le_mul_right h G.card; omega
  obtain ⟨a,ha⟩ := G.big_nbr hb
  have ea := ha.trans_ne one_ne_zero
  obtain ⟨b,ab,eb⟩ : ∃ b, a ≠ b ∧ Gm M i b ≠ 0 := by
    by_contra! hn
    unfold Big Dq at hb
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
      (fun j _ hj => by rw [hn j hj.symm]; norm_num), ha] at hb
    norm_num at hb
  have mid := degree_two G hl hs ab ea eb
  have de : Dq M i = 1 + Gm M i b ^ 2 := by
    unfold Dq
    rw [Finset.sum_eq_add a b ab (fun j _ hj => by rw [mid j hj.1 hj.2]; norm_num)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ha, one_pow]
  have ee : Gm M i b ^ 2 = 2 := by
    have up := G.D_le i
    unfold Big at hb
    rw [he,k6] at up
    linarith
  let e := fun k : ℕ => if k = 1 then a else if k = 2 then i else b
  have c : Fintype.card B = 1+2 := by have := G.card; omega
  have num : Set.BijOn e (Set.Icc 1 (1+2)) Set.univ := by
    apply numbered c
    intro j
    rcases third_of_card hc (adj_of_Gm ea).1 (adj_of_Gm eb).1 ab j with rfl | rfl | rfl
    · exact ⟨2, by decide, by decide, rfl⟩
    · exact ⟨1, by decide, by decide, rfl⟩
    · exact ⟨3, by decide, by decide, rfl⟩
  refine ⟨e, le_rfl, c, num, ?_, ?_, mid, outside_zero χ hc ab.symm eb ea⟩
  · intro k hk hk' j
    obtain rfl : k = 1 := by omega
    have h : Gm M a j = if j = i then 1 else 0 := by
      split_ifs with h
      · rw [h,G.symm,ha]
      exact outside_zero χ hc ab ea eb j h
    simpa [e] using h
  · change Gm M i b ^ 2 = 1 + ((1:ℕ):ℝ)
    norm_num [ee]

lemma path_exists (χ : Bicolouring cs) (G : Dg M v (kap h)) (h2 : 2 ≤ h)
    (hs : Fintype.card B * h ≤ 20) :
    ∃ r d e, EndPath M r d e ∧ r+d ≤ 2 := by
  have hl := rank_order G h2
  by_cases hb : ∃ i, Big M i
  · obtain ⟨i,hb⟩ := hb
    obtain ⟨e,P⟩ := from_big χ G hl hs hb
    exact ⟨1,1,e,P,le_rfl⟩
  obtain ⟨e,r,hr,P⟩ := full_path G h2 (fun i h => hb ⟨i,h⟩)
  have c := (full_numbering G P hr).1
  have o := P.order (ψ := pi/h) G h2 (by field_simp) hr
  have b : r ≤ 3 := by
    by_contra! b
    have := Nat.mul_le_mul (by omega : 5 ≤ Fintype.card B) (by omega : 6 ≤ h)
    omega
  have := G.card
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  exact ⟨s,0,e,from_full G P (by omega),by omega⟩


lemma label_of_square {κ : ℝ} (G : Dg M v κ) {i j : B} (ne : i ≠ j)
    {z : ℕ} (hz : z ≤ 2) (sq : Gm M i j ^ 2 = z) : M i j = 2 + z := by
  have ub : (z:ℝ) ≤ 2 := by exact_mod_cast hz
  rcases G.val i j with ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,_⟩
  · rw [e,zero_pow (by decide : 2 ≠ 0)] at sq
    have t : 0 = z := by exact_mod_cast sq
    rw [h.resolve_left ne, ← t, add_zero]
  · rw [e,one_pow] at sq
    have t : 1 = z := by exact_mod_cast sq
    rw [h, ← t]
  · have t : 2 = z := by exact_mod_cast (e.symm.trans sq)
    rw [h, ← t]
  · have a : Gm M i j ≤ 1 := by linarith
    nlinarith [G.nn i j]

lemma path_labels {κ : ℝ} (G : Dg M v κ) {r d : ℕ} {e : ℕ → B} (P : EndPath M r d e)
    (hd : d ≤ 1) (k l : ℕ) (hk : 1 ≤ k) (kl : k < l) (hl : l ≤ r+2) :
    M (e k) (e l) = if l = k+1 then 3 + (if k = r+1 then d else 0) else 2 := by
  have ne (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ r+2) : e a ≠ e b := by
    intro eq
    have : a = b := P.numbering.2.1 ⟨ha,by omega⟩ ⟨by omega,hb⟩ eq
    omega
  have n := ne k l hk kl hl
  by_cases kr : k ≤ r
  · rw [ite_eq_right (by omega : k ≠ r+1), add_zero]
    split_ifs with h
    · apply label_of_square G n (z := 1) (by decide)
      rw [h,P.initial.one G hk kr]
      norm_num
    · apply label_of_square G n (z := 0) (by decide)
      have dif : e l ≠ e (k+1) := (ne _ _ (by omega) (by omega : k+1 < l) hl).symm
      have dif' : ¬ (2 ≤ k ∧ e l = e (k-1)) :=
        fun t => ne (k-1) l (by omega) (by omega) hl t.2.symm
      rw [P.initial k hk kr,ite_eq_right dif,ite_eq_right dif']
      norm_num
  · obtain rfl : k = r+1 := by omega
    obtain rfl : l = r+2 := by omega
    rw [ite_eq_left rfl,ite_eq_left rfl,show 3+d = 2+(1+d) by omega]
    exact label_of_square G n (by omega) (by push_cast; exact P.last)

/-- Equivalence at rank at least three. The cardinality restriction, the
path and its order are all conclusions of the forward implication. -/
theorem diagram (hM : IsIrreducible M) (χ : Bicolouring cs) (hc : 3 ≤ Fintype.card B) :
    (Nat.card {t : W // cs.IsReflection t} ≤ 10 ↔
      ∃ r d e, EndPath M r d e ∧ r+d ≤ 2) ∧
    (∀ r d e, EndPath M r d e → d ≤ 1 → χ.order = r+3+d*(r+1) ∧
      ∀ k l, 1 ≤ k → k < l → l ≤ r+2 →
        M (e k) (e l) = if l = k+1 then 3 + (if k = r+1 then d else 0) else 2) := by
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨v,hv,he⟩ := perron cs χ hM
  have h2 := ord_two cs χ hω hM
  have G : Dg M v (kap χ.order) := mkDg cs hM hc h2 hv he
  have count := refl_count cs χ hM
  refine ⟨⟨fun h => path_exists χ G h2 (by omega), ?_⟩, fun _ _ _ P hd => ⟨path_order G h2 P hd, path_labels G P hd⟩⟩
  rintro ⟨r,d,e,P,b⟩
  have hr := P.length
  have n := P.size
  have o := path_order G h2 P (by omega)
  have hh : χ.order ≤ 6 := by
    nlinarith [Nat.mul_le_mul_right (r+1) b]
  by_cases hc' : Fintype.card B ≤ 3
  · have := Nat.mul_le_mul hc' hh
    omega
  have hd : d = 0 := by omega
  rw [hd,zero_mul] at o
  have := Nat.mul_le_mul (by omega : Fintype.card B ≤ 4) (by omega : χ.order ≤ 5)
  omega

/-- The same path description at any positive level, without any
reference to the Coxeter number on the right. -/
theorem path_criterion (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    m * (Fintype.card B - 2) * (χ.order - 4) ≤ 2 ↔
      Fintype.card B ≤ 2 ∨ ∃ r d e, EndPath M r d e ∧ m * (r+d-1) ≤ 1 := by
  by_cases hc : Fintype.card B ≤ 2
  · simp [hc,Nat.sub_eq_zero_of_le hc]
  obtain ⟨di,ord⟩ := diagram hM χ (by omega)
  have count := refl_count cs χ hM
  rw [(criterion hM χ hm).1, or_iff_right hc, or_iff_right hc]
  have order4 (h4 : χ.order = 4) : Nat.card {t : W // cs.IsReflection t} ≤ 10 := by
    have h := (criterion hM χ (m := 1) le_rfl).2
    rw [h4] at h count
    omega
  constructor
  · intro hp
    obtain ⟨r,d,e,P,b⟩ := di.mp (by have := order4; omega)
    have hr := P.length
    have o := (ord r d e P (by omega)).1
    refine ⟨r,d,e,P,?_⟩
    rcases hp with ⟨one,_⟩ | h4
    · rw [one]; omega
    have s : r+d = 1 := by nlinarith
    have h : r+d-1 = 0 := by omega
    rw [h, mul_zero]; omega
  · rintro ⟨r,d,e,P,b⟩
    have hr := P.length
    have rd : r+d ≤ 2 := by have := Nat.mul_le_mul_right (r+d-1) hm; omega
    by_cases h1 : m = 1
    · have := di.mpr ⟨r,d,e,P,rd⟩
      exact Or.inl ⟨h1,by omega⟩
    have := Nat.mul_le_mul_right (r+d-1) (by omega : 2 ≤ m)
    have hd : d = 0 := by omega
    have o := (ord r d e P (by omega)).1
    rw [hd, zero_mul] at o
    right; omega

end Shape

/-- A single vector for the unique matrix, simultaneously for every colouring. -/
theorem common_vector (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (hr : Nat.card {t : W // cs.IsReflection t} ≤ 10) :
    ∃ (N : Matrix B B ℝ) (f : B → ℝ),
      (∀ i, 0 < f i) ∧ (∀ i, ∑ j, N i j * f j < 2 * f i) ∧
      spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 ∧
      ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω →
        (∀ A, IsFanMatrix cs χ ω A ↔ A = N) ∧ FANROWCERT.IsHeight cs ω N f := by
  obtain ⟨χ,ω,_,N,hω,_,hN⟩ := FANRHO.data_exist B W M cs hM
  have hs : Fintype.card B * χ.order ≤ 20 := by
    rw [← refl_count cs χ hM]
    omega
  obtain ⟨⟨v,_,_,height⟩,radius⟩ := positive hM χ hω hN hc hs
  refine ⟨N,weight M v,height.1,height.2.2,radius,?_⟩
  intro χ' ω' hω'
  have hw : ω' = ω := by
    funext j
    rw [FANREAL.expand cs hω (ω' j), Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [hω' j j, ite_eq_left rfl, one_smul]
    · intro i _ hij
      rw [hω' j i, ite_eq_right hij, zero_smul]
  subst ω'
  have matrix := FANRHO.col_indep hω hM hN χ' hω
  have uniq := (FANRHO.unitProof_FANRHO B W M cs hM χ' ω hω).2.1
  exact ⟨fun A => ⟨fun h => uniq.unique h matrix, fun e => e.symm ▸ matrix⟩,height⟩

/-- The exact complementary first-level reflection test. -/
theorem many (cs : CoxeterSystem M W) (hM : IsIrreducible M) :
    (¬ (Fintype.card B ≤ 2 ∨ ∃ r d e, EndPath M r d e ∧ r+d ≤ 2)) ↔
      3 ≤ Fintype.card B ∧ 10 < Nat.card {t : W // cs.IsReflection t} := by
  by_cases small : Fintype.card B ≤ 2
  · simp [small, show ¬ 3 ≤ Fintype.card B by omega]
  obtain ⟨χ,_,_,_,_,_,_⟩ := FANRHO.data_exist B W M cs hM
  rw [← (diagram hM χ (by omega)).1]
  omega

#print axioms kap_mono
#print axioms k4
#print axioms k6
#print axioms full_path
#print axioms short_rank
#print axioms rank_order
#print axioms numeric
#print axioms criterion
#print axioms sin_lower
#print axioms leaf_margin
#print axioms chord
#print axioms poly_bound
#print axioms inner_margin
#print axioms tip_edge
#print axioms not_tip
#print axioms third_of_card
#print axioms degree_two
#print axioms fork_order
#print axioms adjacent_bit
#print axioms two_edges
#print axioms unique_tip
#print axioms small_k
#print axioms local_peak
#print axioms weak_step
#print axioms Down.le
#print axioms peak
#print axioms mem_tips
#print axioms count_tips
#print axioms frame_mass
#print axioms extra_bound
#print axioms sin_inside
#print axioms sine_bounds
#print axioms psi_mul
#print axioms central_bounds
#print axioms frame_le
#print axioms projection
#print axioms q_nonneg
#print axioms q_mass
#print axioms nonleaf_row
#print axioms weight_star
#print axioms tip_row
#print axioms weight_invariant
#print axioms strict_radius
#print axioms positive
#print axioms arm_inj
#print axioms numbered
#print axioms full_numbering
#print axioms from_full
#print axioms simple_end
#print axioms weighted_end
#print axioms path_order
#print axioms outside_zero
#print axioms from_big
#print axioms path_exists
#print axioms label_of_square
#print axioms path_labels
#print axioms diagram
#print axioms path_criterion
#print axioms common_vector
#print axioms many
end UniformFan
