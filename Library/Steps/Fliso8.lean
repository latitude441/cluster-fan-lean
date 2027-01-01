/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fliso3
public import Library.Steps.Clbelt
public import Library.Steps.Fanplace
public import Library.Steps.Viii10c
public import Library.Steps.Hola1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section
set_option linter.all false
open Topology Filter
namespace FLHALF8
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE CLHREAL
local notation "σ" => F16.CoxeterSystem.geometricRepresentation

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the positive roots `b ≠ α_k` -/
def Oth (k : B) : Set (B →₀ ℝ) := {b | b ∈ roots cs ∧ IsNonneg b ∧ b ≠ simpleRoot k}

/-- `N_k^+` for `s = 1` and `N_k^-` for `s = -1` -/
def Nk (s : ℝ) (k : B) : Set (B → ℂ) := {x | (∀ b ∈ Oth cs k, 0 < (pr M b x).re) ∧ 0 < s * (pr M (simpleRoot k) x).im}

/-- `s_k N_0`, with `N_0 = V_+ + iV` -/
noncomputable def sN (k : B) : Set (B → ℂ) := wC cs (cs.simple k) '' tube M

/-- `N_0 ∪ N_k^± ∪ s_k N_0` -/
noncomputable def Un (s : ℝ) (k : B) : Set (B → ℂ) := tube M ∪ Nk cs s k ∪ sN cs k

/-- `F` is the continuation of `f` from `N_0` through `N_k^±` to `s_k N_0` -/
def IsCont (s : ℝ) (k : B) (f F : (B → ℂ) → ℂ) : Prop := DifferentiableOn ℂ F (Un cs s k) ∧ Set.EqOn F f (tube M)

/-- `g` is the half turn `t_k f` (`s = 1`) or `t_k^- f` (`s = -1`) -/
def IsHT (s : ℝ) (k : B) (f g : (B → ℂ) → ℂ) : Prop := ∃ F, IsCont cs s k f F ∧ ∀ y ∈ tube M, g y = F (wC cs (cs.simple k) y)

/-- the text on the half turns before Proposition VI.10 -/
def HalfAll : Prop :=
  ∀ (k : B) (s : ℝ), s = 1 ∨ s = -1 →
    -- the sets are open and convex, and they contain no point of a reflection hyperplane
    (∀ N ∈ ({tube M, Nk cs s k, sN cs k} : Set (Set (B → ℂ))), IsOpen N ∧ Convex ℝ N ∧ ∀ x ∈ N, ∀ b ∈ roots cs, pr M b x ≠ 0) ∧
    (∀ x, x ∈ tube M ↔ ∀ b ∈ roots cs, IsNonneg b → 0 < (pr M b x).re) ∧
    -- `s_k` permutes the positive roots `b ≠ α_k`
    Set.BijOn (σ cs (cs.simple k)) (Oth cs k) (Oth cs k) ∧
    sN cs k = {x | (pr M (simpleRoot k) x).re < 0 ∧ ∀ b ∈ Oth cs k, 0 < (pr M b x).re} ∧
    -- (formula (VI.14))
    wC cs (cs.simple k) '' Nk cs s k = Nk cs (-s) k ∧
    -- the points of the intersections
    (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p : B →₀ ℝ, p = ∑ i, (1 / 2 : ℝ) • ω i → cv p + (s * Complex.I) • cv p ∈ tube M ∩ Nk cs s k ∧
      wC cs (cs.simple k) (cv p) + (s * Complex.I) • cv p ∈ sN cs k ∩ Nk cs s k) ∧
    Convex ℝ (tube M ∩ Nk cs s k) ∧ (tube M ∩ Nk cs s k).Nonempty ∧ Convex ℝ (Nk cs s k ∩ sN cs k) ∧ (Nk cs s k ∩ sN cs k).Nonempty ∧
    tube M ∩ sN cs k = ∅ ∧
    -- a continuation in two steps is one holomorphic function on the union
    (∀ f F₁ F₂ : (B → ℂ) → ℂ, DifferentiableOn ℂ f (tube M) → DifferentiableOn ℂ F₁ (Nk cs s k) → DifferentiableOn ℂ F₂ (sN cs k) →
      Set.EqOn F₁ f (tube M ∩ Nk cs s k) → Set.EqOn F₂ F₁ (Nk cs s k ∩ sN cs k) → ∃ F, IsCont cs s k f F ∧ Set.EqOn F F₁ (Nk cs s k) ∧ Set.EqOn F F₂ (sN cs k)) ∧
    -- there is at most one continuation, and the half turn is holomorphic on `N_0`
    (∀ f F F', IsCont cs s k f F → IsCont cs s k f F' → Set.EqOn F F' (Un cs s k)) ∧
    (∀ f g, IsHT cs s k f g → DifferentiableOn ℂ g (tube M)) ∧
    (∀ f g g', IsHT cs s k f g → IsHT cs s k f g' → Set.EqOn g g' (tube M)) ∧
    -- each period function has a half turn, and this is a period function
    (∀ f, (∀ x ∈ tube M, IsSol cs χ f x) → (∃ g, IsHT cs s k f g) ∧ ∀ g, IsHT cs s k f g → ∀ x ∈ tube M, IsSol cs χ g x) ∧
    -- (formula (VI.15)), for each positive multiple of the root
    ∀ c : ℝ, 0 < c → (∀ x ∈ tube M, |(Complex.log (c * pr M (simpleRoot k) x)).im| < Real.pi / 2) ∧
      IsHT cs s k (fun x => Complex.log (c * pr M (simpleRoot k) x)) fun x => Complex.log (c * pr M (simpleRoot k) x) + Complex.I * (s * Real.pi)
end St

section Pf
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem oth_iff {k : B} {b : B →₀ ℝ} : b ∈ Oth cs k ↔ b ∈ PR cs ∧ b ≠ simpleRoot k := by
  rw [mem_PR]; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem Nk_eq (s : ℝ) (k : B) : Nk cs s k = Dj cs s k := by
  ext x; rw [mem_Dj]
  exact and_congr ⟨fun h b hb hne => h b ((oth_iff cs).2 ⟨hb, hne⟩), fun h b hb => h b ((oth_iff cs).1 hb).1 ((oth_iff cs).1 hb).2⟩ Iff.rfl

theorem sN_pre (k : B) : sN cs k = pre cs (cs.simple k) (tube M) := by
  ext x; exact ⟨fun ⟨y, hy, h⟩ => by show wC cs (cs.simple k) x ∈ tube M; rw [← h, wC_sj]; exact hy, fun h => ⟨_, h, wC_sj cs k x⟩⟩

theorem noM_root {N : Set (B → ℂ)} (h : CLSOL.NoMirror cs N) {x : B → ℂ} (hx : x ∈ N) {b : B →₀ ℝ} (hb : b ∈ roots cs) : pr M b x ≠ 0 := by
  have h1 := (noM_iff cs).1 h x hx _ (pb_mem cs hb)
  rcases pb_or b with h3 | h3
  · rwa [h3] at h1
  · rw [h3, pr_neg] at h1; exact fun h => h1 (by rw [h, neg_zero])

theorem perm (k : B) : Set.BijOn (σ cs (cs.simple k)) (Oth cs k) (Oth cs k) := by
  have hinv : ∀ b, σ cs (cs.simple k) (σ cs (cs.simple k) b) = b := fun b => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  have hmap : Set.MapsTo (σ cs (cs.simple k)) (Oth cs k) (Oth cs k) := fun b hb => by
    obtain ⟨h1, h2⟩ := (oth_iff cs).1 hb
    refine (oth_iff cs).2 ⟨sj_PR cs k h1 h2, fun h => ?_⟩
    have h3 : b = -simpleRoot k := by rw [← hinv b, h, F16.Glue.geometricRepresentation_simple_simpleRoot]
    have h4 := hb.2.1 k
    rw [h3] at h4; simp [simpleRoot] at h4; linarith
  exact ⟨hmap, fun a _ b _ h => by rw [← hinv a, h, hinv], fun b hb => ⟨_, hmap hb, hinv b⟩⟩

theorem tube_root {x : B → ℂ} : x ∈ tube M ↔ ∀ b ∈ roots cs, IsNonneg b → 0 < (pr M b x).re :=
  ⟨fun h b hb hn => re_pos cs ((mem_PR cs).2 ⟨hb, hn⟩) h, fun h j => h _ ((mem_PR cs).1 (simple_PR cs j)).1 ((mem_PR cs).1 (simple_PR cs j)).2⟩

theorem sN_eq (k : B) : sN cs k = {x | (pr M (simpleRoot k) x).re < 0 ∧ ∀ b ∈ Oth cs k, 0 < (pr M b x).re} := by
  have hinv : ∀ b, σ cs (cs.simple k) (σ cs (cs.simple k) b) = b := fun b => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  rw [sN_pre]
  ext x
  constructor
  · intro h
    have h' : ∀ b ∈ PR cs, 0 < (pr M b (wC cs (cs.simple k) x)).re := fun b hb => re_pos cs hb h
    refine ⟨?_, fun b hb => ?_⟩
    · have := h' _ (simple_PR cs k); rw [pr_sj_self, Complex.neg_re] at this; linarith
    · have := h' _ ((oth_iff cs).1 ((perm cs k).mapsTo hb)).1; rwa [pr_sj, hinv] at this
  · rintro ⟨h1, h2⟩
    refine (tube_root cs).2 fun b hb hn => ?_
    by_cases hbk : b = simpleRoot k
    · rw [hbk, pr_sj_self, Complex.neg_re]; linarith
    · rw [pr_sj]; exact h2 _ ((perm cs k).mapsTo ⟨hb, hn, hbk⟩)

theorem swap (s : ℝ) (k : B) : wC cs (cs.simple k) '' Nk cs s k = Nk cs (-s) k := by
  have key : ∀ (s : ℝ) x, x ∈ Nk cs s k → wC cs (cs.simple k) x ∈ Nk cs (-s) k := fun s x hx =>
    ⟨fun b hb => by rw [pr_sj]; exact hx.1 _ ((perm cs k).mapsTo hb), by rw [pr_sj_self, Complex.neg_im]; have := hx.2; linarith⟩
  ext x
  refine ⟨fun ⟨y, hy, h⟩ => h ▸ key s y hy, fun h => ⟨_, ?_, wC_sj cs k x⟩⟩
  have := key (-s) x h; rwa [neg_neg] at this

section Glue
variable {s : ℝ} (hs : s = 1 ∨ s = -1) (k : B)

theorem op_N0 : IsOpen (tube M) := OBEDGE.isOpen_tube
theorem op_Nk (s : ℝ) : IsOpen (Nk cs s k) := by rw [Nk_eq]; exact isOpen_Dj cs s k
theorem op_sN : IsOpen (sN cs k) := by rw [sN_pre]; exact isOpen_pre cs _ OBEDGE.isOpen_tube
theorem cx_Nk (s : ℝ) : Convex ℝ (Nk cs s k) := by rw [Nk_eq]; exact convex_Dj cs s k
theorem cx_sN : Convex ℝ (sN cs k) := by rw [sN_pre]; exact convex_pre cs _ OBEDGE.convex_tube
theorem op_Un (s : ℝ) : IsOpen (Un cs s k) := (OBEDGE.isOpen_tube.union (op_Nk cs k s)).union (op_sN cs k)

theorem disj : tube M ∩ sN cs k = ∅ := by
  rw [sN_eq]; ext x
  exact ⟨fun h => absurd (h.1 k) (not_lt.2 h.2.1.le), fun h => h.elim⟩

theorem glue2 {f F₁ F₂ : (B → ℂ) → ℂ} (h0 : DifferentiableOn ℂ f (tube M)) (h1 : DifferentiableOn ℂ F₁ (Nk cs s k)) (h2 : DifferentiableOn ℂ F₂ (sN cs k))
    (e1 : Set.EqOn F₁ f (tube M ∩ Nk cs s k)) (e2 : Set.EqOn F₂ F₁ (Nk cs s k ∩ sN cs k)) : ∃ F, IsCont cs s k f F ∧ Set.EqOn F F₁ (Nk cs s k) ∧ Set.EqOn F F₂ (sN cs k) := by
  classical
  let F : (B → ℂ) → ℂ := fun x => if x ∈ tube M then f x else if x ∈ Nk cs s k then F₁ x else F₂ x
  have a0 : Set.EqOn F f (tube M) := fun x hx => if_pos hx
  have a1 : Set.EqOn F F₁ (Nk cs s k) := fun x hx => by
    by_cases h : x ∈ tube M
    · rw [a0 h, e1 ⟨h, hx⟩]
    · show (if _ then _ else _) = _; rw [if_neg h, if_pos hx]
  have a2 : Set.EqOn F F₂ (sN cs k) := fun x hx => by
    have h : x ∉ tube M := fun h => by have : x ∈ tube M ∩ sN cs k := ⟨h, hx⟩; rw [disj] at this; exact this
    by_cases h' : x ∈ Nk cs s k
    · rw [a1 h', e2 ⟨h', hx⟩]
    · show (if _ then _ else _) = _; rw [if_neg h, if_neg h']
  refine ⟨F, ⟨?_, a0⟩, a1, a2⟩
  have hd : ∀ {N : Set (B → ℂ)} {G : (B → ℂ) → ℂ}, IsOpen N → DifferentiableOn ℂ G N → Set.EqOn F G N → ∀ x ∈ N, DifferentiableAt ℂ F x := fun hN hG he x hx =>
    (hG.differentiableAt (hN.mem_nhds hx)).congr_of_eventuallyEq (he.eventuallyEq_of_mem (hN.mem_nhds hx))
  rintro x ((hx | hx) | hx)
  · exact (hd OBEDGE.isOpen_tube h0 a0 x hx).differentiableWithinAt
  · exact (hd (op_Nk cs k s) h1 a1 x hx).differentiableWithinAt
  · exact (hd (op_sN cs k) h2 a2 x hx).differentiableWithinAt

include hs in
theorem ne1 : (tube M ∩ Nk cs s k).Nonempty := by
  obtain ⟨r, hr⟩ := rho_ex cs
  exact ⟨_, pt_tube hs hr _, by rw [Nk_eq]; exact pt_Dj cs hs hr⟩

include hs in
theorem ne2 : (Nk cs s k ∩ sN cs k).Nonempty := by
  obtain ⟨r, hr⟩ := rho_ex cs
  exact ⟨_, by rw [Nk_eq]; exact pt_pre cs hs hr, _, pt_tube hs hr _, rfl⟩

theorem eq_cx {N : Set (B → ℂ)} (hN : IsOpen N) (hc : Convex ℝ N) {F F' : (B → ℂ) → ℂ} (h : DifferentiableOn ℂ F N) (h' : DifferentiableOn ℂ F' N) {V : Set (B → ℂ)} (hV : IsOpen V) (hne : (V ∩ N).Nonempty)
    (e : Set.EqOn F F' V) : Set.EqOn F F' N := by
  obtain ⟨x, hx, hx'⟩ := hne
  exact (CLSOL.AN.analyticOnNhd_fd h hN).eqOn_of_preconnected_of_eventuallyEq (CLSOL.AN.analyticOnNhd_fd h' hN) hc.isPreconnected hx' (e.eventuallyEq_of_mem (hV.mem_nhds hx))

include hs in
theorem cont_uniq {f F F' : (B → ℂ) → ℂ} (h : IsCont cs s k f F) (h' : IsCont cs s k f F') : Set.EqOn F F' (Un cs s k) := by
  have e0 : Set.EqOn F F' (tube M) := fun x hx => (h.2 hx).trans (h'.2 hx).symm
  have e1 : Set.EqOn F F' (Nk cs s k) := eq_cx (op_Nk cs k s) (cx_Nk cs k s) (h.1.mono fun x hx => Or.inl (Or.inr hx)) (h'.1.mono fun x hx => Or.inl (Or.inr hx)) OBEDGE.isOpen_tube (ne1 cs hs k) e0
  have e2 : Set.EqOn F F' (sN cs k) := eq_cx (op_sN cs k) (cx_sN cs k) (h.1.mono fun x hx => Or.inr hx) (h'.1.mono fun x hx => Or.inr hx) (op_Nk cs k s) (ne2 cs hs k) e1
  rintro x ((hx | hx) | hx)
  exacts [e0 hx, e1 hx, e2 hx]

include hs in
theorem ht_uniq {f g g' : (B → ℂ) → ℂ} (h : IsHT cs s k f g) (h' : IsHT cs s k f g') : Set.EqOn g g' (tube M) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨F', h1', h2'⟩ := h'
  exact fun y hy => by rw [h2 y hy, h2' y hy]; exact cont_uniq cs hs k h1 h1' (Or.inr ⟨y, hy, rfl⟩)

theorem ht_diff {f g : (B → ℂ) → ℂ} (h : IsHT cs s k f g) : DifferentiableOn ℂ g (tube M) := by
  obtain ⟨F, h1, h2⟩ := h
  exact ((h1.1.mono fun x hx => Or.inr hx).comp (t := sN cs k) (wC cs (cs.simple k)).differentiable.differentiableOn fun y hy => ⟨y, hy, rfl⟩).congr h2

include hs in
theorem per_ht (hM : IsIrreducible M) {f : (B → ℂ) → ℂ} (hf : ∀ x ∈ tube M, IsSol cs χ f x) : ∃ g, IsHT cs s k f g ∧ ∀ x ∈ tube M, IsSol cs χ g x := by
  obtain ⟨g, hg, F₁, h1, h2, h3⟩ := turn_ex cs χ hs (j := k) hM hf
  have hd : ∀ {N : Set (B → ℂ)} {G : (B → ℂ) → ℂ}, (∀ x ∈ N, IsSol cs χ G x) → DifferentiableOn ℂ G N := fun h x hx => (h x hx).1.differentiableAt.differentiableWithinAt
  obtain ⟨F, h4, -, h5⟩ := glue2 cs k (s := s) (F₂ := fun x => g (wC cs (cs.simple k) x)) (hd hf) (hd fun x hx => h1 x (by rw [← Nk_eq]; exact hx))
    (hd (N := sN cs k) fun x hx => sol_act cs χ _ (hg _ (by rw [sN_pre] at hx; exact hx))) (fun x hx => h2 x hx.1 (by rw [← Nk_eq]; exact hx.2)) fun x hx => by
      have hy : wC cs (cs.simple k) x ∈ tube M := by have := hx.2; rw [sN_pre] at this; exact this
      have := h3 _ hy (by rw [wa_eq, wC_sj, ← Nk_eq]; exact hx.1)
      rw [wa_eq, wC_sj] at this; exact this
  exact ⟨g, ⟨F, h4, fun y hy => by rw [h5 ⟨y, hy, rfl⟩]; show g y = g _; rw [wC_sj]⟩, hg⟩

include hs in
theorem log_ht {c : ℝ} (hc : 0 < c) : IsHT cs s k (fun x => Complex.log (c * pr M (simpleRoot k) x)) fun x => Complex.log (c * pr M (simpleRoot k) x) + Complex.I * (s * Real.pi) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- `log α = log(-s i α) + s i π/2` for `Re α > 0`
  have key : ∀ a : ℂ, 0 < a.re → Complex.log (-(s * Complex.I) * a) + Complex.I * (s * (Real.pi / 2)) = Complex.log a ∧ Complex.log (s * Complex.I * a) - Complex.I * (s * (Real.pi / 2)) = Complex.log a := fun a ha => by
    have ha0 : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ ha
    have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
    have hpi := Real.pi_pos
    rcases hs with rfl | rfl
    · constructor
      · rw [Complex.ofReal_one, one_mul, Complex.log_mul (neg_ne_zero.2 Complex.I_ne_zero) ha0 (by rw [Complex.arg_neg_I]; constructor <;> linarith), Complex.log_neg_I]; ring
      · rw [Complex.ofReal_one, one_mul, Complex.log_mul Complex.I_ne_zero ha0 (by rw [Complex.arg_I]; constructor <;> linarith), Complex.log_I]; ring
    · constructor
      · rw [Complex.ofReal_neg, Complex.ofReal_one, show -(-1 * Complex.I) * a = Complex.I * a by ring, Complex.log_mul Complex.I_ne_zero ha0 (by rw [Complex.arg_I]; constructor <;> linarith), Complex.log_I]; ring
      · rw [Complex.ofReal_neg, Complex.ofReal_one, show -1 * Complex.I * a = -Complex.I * a by ring, Complex.log_mul (neg_ne_zero.2 Complex.I_ne_zero) ha0 (by rw [Complex.arg_neg_I]; constructor <;> linarith), Complex.log_neg_I]; ring
  refine ⟨fun x => Complex.log (-(s * Complex.I) * (c * pr M (simpleRoot k) x)) + Complex.I * (s * (Real.pi / 2)), ⟨?_, fun x hx => (key _ ?_).1⟩, fun y hy => ?_⟩
  · refine DifferentiableOn.add_const _ (DifferentiableOn.clog ?_ fun x hx => ?_)
    · exact ((pr M (simpleRoot k)).differentiable.const_mul _ |>.const_mul _).differentiableOn
    · have hre : (-(s * Complex.I) * (c * pr M (simpleRoot k) x)).re = c * (s * (pr M (simpleRoot k) x).im) := by simp; ring
      have him : (-(s * Complex.I) * (c * pr M (simpleRoot k) x)).im = -(c * s * (pr M (simpleRoot k) x).re) := by simp; ring
      have hs0 : s ≠ 0 := fun h => by rw [h] at hss; norm_num at hss
      rcases hx with (hx | hx) | hx
      · exact Or.inr (by rw [him]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hc.ne' hs0) (hx k).ne'))
      · exact Or.inl (by rw [hre]; exact mul_pos hc hx.2)
      · rw [sN_eq] at hx
        exact Or.inr (by rw [him]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hc.ne' hs0) hx.1.ne))
  · rw [Complex.re_ofReal_mul]; exact mul_pos hc (hx k)
  · show Complex.log (c * pr M (simpleRoot k) y) + Complex.I * (s * Real.pi) = Complex.log (-(s * Complex.I) * (c * pr M (simpleRoot k) (wC cs (cs.simple k) y))) + _
    rw [pr_sj_self, show -(s * Complex.I) * (c * -pr M (simpleRoot k) y) = s * Complex.I * (c * pr M (simpleRoot k) y) by ring, ← (key (c * pr M (simpleRoot k) y) (by rw [Complex.re_ofReal_mul]; exact mul_pos hc (hy k))).2]
    ring
end Glue

theorem cone_tube {c : ℝ} (hc : 0 < c) {x : B → ℂ} (hx : x ∈ tube M) : (c : ℂ) • x ∈ tube M := fun j => by
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos hc (hx j)
theorem cone_Nk {c s : ℝ} {k : B} (hc : 0 < c) {x : B → ℂ} (hx : x ∈ Nk cs s k) : (c : ℂ) • x ∈ Nk cs s k :=
  ⟨fun b hb => by rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos hc (hx.1 b hb), by
    rw [map_smul, smul_eq_mul, Complex.im_ofReal_mul]; have := mul_pos hc hx.2; linarith⟩

theorem half_text (hM : IsIrreducible M) : HalfAll cs χ := fun k s hs => by
  refine ⟨?_, fun x => tube_root cs, perm cs k, sN_eq cs k, swap cs s k, fun ω hω p hp => ?_, OBEDGE.convex_tube.inter (cx_Nk cs k s), ne1 cs hs k, (cx_Nk cs k s).inter (cx_sN cs k), ne2 cs hs k, disj cs k,
    fun f F₁ F₂ h0 h1 h2 e1 e2 => glue2 cs k h0 h1 h2 e1 e2, fun f F F' => cont_uniq cs hs k, fun f g => ht_diff cs k, fun f g g' => ht_uniq cs hs k, fun f hf => ?_, fun c hc => ⟨fun x hx => ?_, log_ht cs hs k hc⟩⟩
  · rintro N (rfl | rfl | rfl)
    · exact ⟨OBEDGE.isOpen_tube, OBEDGE.convex_tube, fun x hx b hb => noM_root cs (OBEDGE.noMirror_tube cs) hx hb⟩
    · exact ⟨op_Nk cs k s, cx_Nk cs k s, fun x hx b hb => noM_root cs (noM_Dj cs s k) (by rw [← Nk_eq]; exact hx) hb⟩
    · exact ⟨op_sN cs k, cx_sN cs k, fun x hx b hb => noM_root cs (noM_pre cs (cs.simple k) (OBEDGE.noMirror_tube cs)) (by rw [← sN_pre]; exact hx) hb⟩
  · subst hp
    have hr : ∀ i : B, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (∑ i, ω i) = (1 : ℝ) := fun i => by
      rw [map_sum, Finset.sum_eq_single i (fun j _ hj => (hω j i).trans (if_neg (Ne.symm hj))) (fun h => absurd (Finset.mem_univ i) h)]; exact (hω i i).trans (if_pos rfl)
    have e0 : cv (∑ i, (1 / 2 : ℝ) • ω i) = ((1 / 2 : ℝ) : ℂ) • cv (∑ i, ω i) := by rw [← Finset.smul_sum, cv_smul]
    have e : ∀ x : B →₀ ℝ, (s * Complex.I) • cv x = Complex.I • cv (s • x) := fun x => by rw [cv_smul, smul_smul, mul_comm]
    have e1 : cv (∑ i, (1 / 2 : ℝ) • ω i) + (s * Complex.I) • cv (∑ i, (1 / 2 : ℝ) • ω i) = ((1 / 2 : ℝ) : ℂ) • ptt (∑ i, ω i) (s • ∑ i, ω i) := by
      rw [e0, smul_comm, ← smul_add, e]; rfl
    have e2 : wC cs (cs.simple k) (cv (∑ i, (1 / 2 : ℝ) • ω i)) + (s * Complex.I) • cv (∑ i, (1 / 2 : ℝ) • ω i) =
        ((1 / 2 : ℝ) : ℂ) • wC cs (cs.simple k) (ptt (∑ i, ω i) (s • σ cs (cs.simple k) (∑ i, ω i))) := by
      rw [e0, map_smul, smul_comm (s * Complex.I : ℂ), ← smul_add, e, wC_ptt, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply, wC_cv]; rfl
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    refine ⟨⟨by rw [e1]; exact cone_tube hh (pt_tube hs hr _), by rw [e1]; exact cone_Nk cs hh (by rw [Nk_eq]; exact pt_Dj cs hs hr)⟩, ?_, by rw [e2]; exact cone_Nk cs hh (by rw [Nk_eq]; exact pt_pre cs hs hr)⟩
    exact ⟨_, cone_tube hh (pt_tube hs hr _), (map_smul _ _ _).trans e2.symm⟩
  · obtain ⟨g, h1, h2⟩ := per_ht cs χ hs k hM hf
    refine ⟨⟨g, h1⟩, fun g' h' x hx => CLSOL.isSol_congr cs χ ((ht_uniq cs hs k h1 h').eventuallyEq_of_mem (OBEDGE.isOpen_tube.mem_nhds hx)) (h2 x hx)⟩
  · rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [Complex.re_ofReal_mul]; exact mul_pos hc (hx k)))
end Pf
end FLHALF8
end

section
set_option linter.all false
namespace FLTWIST8
open F1 F16 F18 F74 FANCHAR CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLBELT

/-- `x⁺ = (t + 2, i)` for `x = (t, i)` -/
def pls {B : Type} (x : ℤ × B) : ℤ × B := (x.1 + 2, x.2)
/-- the shift `sh(t, i) = (t + h + 2, i*)` -/
def shp {B : Type} (h : ℕ) (st : B → B) (x : ℤ × B) : ℤ × B := (x.1 + h + 2, st x.2)

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the text before Lemma VI.29, and Lemma VI.29 -/
def TwistAll : Prop :=
  -- `x ↦ x⁺` on the places: it commutes with `sh`, and `d_{x⁺} = γ d_x`, `l_{x⁺} = γ l_x`
  (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
    (∀ x, FANPLACE.Pl χ x → FANPLACE.Pl χ (pls x) ∧ FANPLACE.Pl χ (shp χ.order st x) ∧ pls (shp χ.order st x) = shp χ.order st (pls x) ∧
      FANPLACE.dd χ (pls x) = F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ) (FANPLACE.dd χ x) ∧
      FANPLACE.ll χ ω (pls x) = F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ) (FANPLACE.ll χ ω x)) ∧
    -- `Rphi` is the map `x ↦ x⁺` on the labels: the label of `x` is the root `c_0 d_x` for the lift `x` with `0 ≤ t_x ≤ h + 1`
    ∀ x, FANPLACE.Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → ∃ y, FANPLACE.Pl χ y ∧ 0 ≤ y.1 ∧ y.1 ≤ χ.order + 1 ∧ (y = pls x ∨ shp χ.order st y = pls x) ∧
      Rphi χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FANPLACE.dd χ x)) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FANPLACE.dd χ y)) ∧
  -- a bijection on the labels that keeps the compatibility, and `C⁺` is a cluster
  Set.BijOn (Rphi χ) (aPos cs) (aPos cs) ∧ (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b)) ∧
  (∀ C : B → B →₀ ℝ, Lists χ C → Lists χ fun i => Rphi χ (C i)) ∧
  -- Lemma VI.29
  ∀ (C D : B → B →₀ ℝ) (hC : Lists χ C) (hD : Lists χ D) (K G G' : B → Lbl cs → ℝ), FLISO3.IsK χ C K → IsG χ (fun i => Rphi χ (C i)) G → IsG χ D G' →
    (∀ i j, K i (lab hD j) = -G i (lab hD j)) ∧
    (Matrix.of fun i j => G' i (lab hC j)) * (Matrix.of fun i j => -G i (lab hD j)) = 1 ∧ (Matrix.of fun i j => -G i (lab hD j)) * (Matrix.of fun i j => G' i (lab hC j)) = 1 ∧
    (Matrix.of fun i j => G' i (lab hC j))⁻¹ = Matrix.of (fun i j => -G i (lab hD j)) ∧
    ∀ i, ((∀ j, 0 ≤ -G i (lab hD j)) ∨ ∀ j, -G i (lab hD j) ≤ 0) ∧ ∃ j, -G i (lab hD j) ≠ 0
end St

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem twist (hM : IsIrreducible M) : TwistAll cs χ := by
  refine ⟨fun ω hω st hst => ⟨fun x hx => ?_, fun x hx h0 h1 => ?_⟩, F47.Shared.rphi_bijOn cs χ, fun a ha b hb hab => F44.Bridge.compat_rphi cs hM χ ha hb hab, fun C hC => RR_list hM hC, fun C D hC hD K G G' hK hG hG' => ?_⟩
  · have h1 := FANPLACE.nota B W M cs hM χ ω hω st hst
    have h2 := (h1.2.2.2.2.2.2 x.1 x.2 hx)
    exact ⟨h2.1, h2.2.2, Prod.ext (by simp only [pls, shp]; ring) rfl, FANPLACE.dd_2 cs χ x, FANPLACE.ll_2 cs χ x⟩
  · have h2 := (FANPLACE.roots B W M cs hM χ ω hω st hst _ (fun x => rfl)).2.1 x hx h0 h1
    have h3 := FANPLACE.nota B W M cs hM χ ω hω st hst
    by_cases hx1 : x.1 ≤ χ.order - 1
    · exact ⟨pls x, (h3.2.2.2.2.2.2 x.1 x.2 hx).1, by simp only [pls]; omega, by simp only [pls]; omega, Or.inl rfl, h2.2.2.1 hx1⟩
    · have hx2 : (χ.order : ℤ) ≤ x.1 := by omega
      exact ⟨(x.1 - χ.order, st x.2), FANPLACE.pl_hb cs χ hM hst hx, by simp only; omega, by simp only; omega, Or.inr (h2.2.2.2 hx2).2, (h2.2.2.2 hx2).1⟩
  · obtain rfl := (FLISO3.isK_GG hM hC K).1 hK
    obtain rfl := (isG_GG cs χ hM (RR_list hM hC)).1 hG
    obtain rfl := (isG_GG cs χ hM hD).1 hG'
    have a1 : Gm cs χ D C * Gm cs (QGFan.op χ) C D = 1 := Gm_op cs χ hM hD hC
    have a2 : Gm cs χ D C = -(Gm cs χ (RR χ C) D)⁻¹ := Gm_sh hM hC hD
    have a3 : (Gm cs χ (RR χ C) D)⁻¹ * Gm cs χ (RR χ C) D = 1 := CLCROSS.Gm_l hM (RR_list hM hC) hD
    have a4 : Gm cs χ D C * -Gm cs χ (RR χ C) D = 1 := by rw [a2, neg_mul_neg, a3]
    have a5 : Gm cs (QGFan.op χ) C D = -Gm cs χ (RR χ C) D := by
      rw [← Matrix.one_mul (Gm cs (QGFan.op χ) C D), ← mul_eq_one_comm.1 a4, Matrix.mul_assoc, a1, Matrix.mul_one]
    have e : (Matrix.of fun i j => -GG cs χ (RR χ C) i (lab hD j)) = -Gm cs χ (RR χ C) D := rfl
    refine ⟨fun i j => congrFun (congrFun a5 i) j, a4, mul_eq_one_comm.1 a4, Matrix.inv_eq_right_inv a4, fun i => ⟨?_, ?_⟩⟩
    · rcases row_one cs χ hM (RR_list hM hC) hD i with h | h
      · exact Or.inr fun j => neg_nonpos.2 (h j)
      · exact Or.inl fun j => neg_nonneg.2 (h j)
    · by_contra hc
      push Not at hc
      exact row_ne cs χ hM (RR_list hM hC) hD i fun j => neg_eq_zero.1 (hc j)
end FLTWIST8
end

section
set_option linter.all false
namespace FLMIR8
open F1 F16 F18 F74 FANCHAR CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- formula (formula (VI.89)) -/
theorem mirror (hM : IsIrreducible M) (z : TT χ × TT χ) :
    z ∉ CS χ ↔ ∃ (C : B → B →₀ ℝ) (hC : Lists χ C), (∀ b : Lbl cs, z.2.1 b ≠ 0 → ∃ i, C i = b.1) ∧ ∃ x, z.2.1 (lab hC x) = 0 ∧ q χ C z.1.1 x = 0 := by
  classical
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  obtain ⟨e, rfl⟩ := PP_surj cs χ hM hω hk hp z
  obtain ⟨P, hP, -⟩ := VIII10C.pi_exists cs χ hM hω hk
  have hG : ∀ (c b : B → B →₀ ℝ), Lists χ c → Lists χ b → ∃ G : Matrix B B ℝ, IsWindow χ c b G := fun c b hc hb => (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 c b hc hb).1).exists
  have hpe : p e = (Q cs χ O (P e).1.1, Q cs χ O (P e).2.1) := by
    obtain ⟨g, c, b, r, y, x, hc, hb, hr, hy, hx, h⟩ := cover_pt cs χ hM hω hk ((toVC cs).symm e)
    have hz : e = toVC cs (CLSTAB.act cs g (pt cs χ k c b r y x)) := by rw [← h, LinearEquiv.apply_symm_apply]
    have hφ : (P e).1.1 = vec b x := by rw [hz]; exact (hP g c b r y x hc hb hr hy hx).1
    have hψ : (P e).2.1 = vec c y := by rw [hz]; exact (hP g c b r y x hc hb hr hy hx).2
    obtain ⟨G, hG1⟩ := hG _ b (lists_O cs χ) hb
    obtain ⟨H, hH1⟩ := hG _ c (lists_O cs χ) hc
    conv_lhs => rw [hz]
    rw [hp g c b r y x G H hc hb hr hy hx hG1 hH1]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show _ = Q cs χ O (P e).1.1 i
      rw [hφ, Q_vec]; exact Finset.sum_congr rfl fun j _ => by rw [col_win cs χ hM (lists_O cs χ) hb hG1, mul_comm]
    · show _ = Q cs χ O (P e).2.1 i
      rw [hψ, Q_vec]; exact Finset.sum_congr rfl fun j _ => by rw [col_win cs χ hM (lists_O cs χ) hc hH1, mul_comm]
  have hT : ∀ φ : TT χ, Trop cs χ (ofF cs φ.1) := fun φ => by obtain ⟨d, hd, h⟩ := TT_list cs χ φ.2; exact trop_ofF cs χ hd h
  have hpq := (PP_eq cs χ hM p e).symm.trans hpe
  have e1 : (P e).1.1 = ofF cs (PP cs χ hM p e).1.1 := (CLSTAB.bij cs χ hM (lists_O cs χ)).1 _ _ (P e).1.2 (hT _) (by rw [Q_ofF]; exact (congrArg Prod.fst hpq).symm)
  have e2 : (P e).2.1 = ofF cs (PP cs χ hM p e).2.1 := (CLSTAB.bij cs χ hM (lists_O cs χ)).1 _ _ (P e).2.2 (hT _) (by rw [Q_ofF]; exact (congrArg Prod.snd hpq).symm)
  have h1 : PP cs χ hM p e ∉ CS χ ↔ VIII10C.Mir1 cs e := by
    rw [PP_reg cs χ hM hω hk hp]
    unfold VIII10C.Mir1 Reg
    simp only [Set.mem_ofPred_eq, not_forall, not_not, exists_prop, ne_eq]
  rw [h1, (VIII10C.mirror cs χ hM hω hk hP e).1, e1, e2]
  constructor
  · rintro ⟨C, hC, h, x, hx, hq⟩
    refine ⟨C, hC, fun b hb => h _ (Finsupp.mem_support_iff.2 (by rw [ofF_apply]; exact hb)), x, ?_, ?_⟩
    · have := Finsupp.notMem_support_iff.1 hx; rwa [show C x = (lab hC x).1 from rfl, ofF_apply] at this
    · rw [VIII10C.qC_eq, Q_ofF] at hq; exact hq
  · rintro ⟨C, hC, h, x, hx, hq⟩
    refine ⟨C, hC, fun y hy => ?_, x, Finsupp.notMem_support_iff.2 ((ofF_apply cs _ (lab hC x)).trans hx), by rw [VIII10C.qC_eq, Q_ofF]; exact hq⟩
    have hy' := Finsupp.mem_support_iff.1 hy
    by_cases ha : y ∈ aPos cs
    · exact h ⟨y, ha⟩ (by rwa [ofF_apply cs _ ⟨y, ha⟩] at hy')
    · exact absurd (ofF_out cs _ ha) hy'
end FLMIR8
end

section
set_option linter.all false
open Topology Filter
namespace FLRANK8
open F1 F16 F18 F74 FANCHAR CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- Lemma VI.44 -/
theorem rankOne (h1 : Fintype.card B = 1) (k : B) :
    ∃ Ω : CS χ ≃ₜ {w : ℂ // w ≠ 0}, (∀ (β : Finset B) (s : CS χ), (Ω s).1 = wm χ (⟨O, lists_O cs χ⟩, β) s.1 k) ∧
      ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ (b : B →₀ ℝ), b ∈ roots cs → ∀ e : Reg cs, ∃ h : (2 * pr M b (vc cs e.1)) ^ 2 ≠ 0, Φ (oc cs e) = Ω.symm ⟨(2 * pr M b (vc cs e.1)) ^ 2, h⟩ := by
  classical
  have hs : Subsingleton B := Fintype.card_le_one_iff_subsingleton.1 h1.le
  have h2 : ∀ i j : B, i ≠ j → M i j = 2 := fun i j h => absurd (Subsingleton.elim i j) h
  letI : Unique B := ⟨⟨k⟩, fun i => Subsingleton.elim i k⟩
  have hO : (O k : B →₀ ℝ) k = -1 := by simp [O, simpleRoot]
  let E : (TT χ × TT χ) ≃ₜ ℂ := ((HOLA1.TC cs χ h2).trans (Homeomorph.funUnique B ℂ)).trans (Homeomorph.neg ℂ)
  have hE0 : ∀ z, E z = -HOLA1.TC cs χ h2 z k := fun z => rfl
  have hE : ∀ (β : Finset B) z, E z = wm χ (⟨O, lists_O cs χ⟩, β) z k := fun β z => by
    rw [HOLA1.wm_two cs χ h2, Fintype.sum_unique, hE0]
    show _ = ((O k k : ℝ) : ℂ) * _
    rw [hO]; push_cast; ring_nf; rfl
  have hS : ∀ z, z ∈ CS χ ↔ E z ≠ 0 := fun z => by
    rw [HOLA1.CS_two cs χ h2, hE0]
    exact ⟨fun h h' => h k (neg_eq_zero.1 h'), fun h j h' => h (by rw [← Subsingleton.elim j k, h', neg_zero])⟩
  let Ω : CS χ ≃ₜ {w : ℂ // w ≠ 0} := E.subtype hS
  have hΩ : ∀ (β : Finset B) (s : CS χ), (Ω s).1 = wm χ (⟨O, lists_O cs χ⟩, β) s.1 k := fun β s => hE β s.1
  obtain ⟨Φ, hΦ, hf⟩ := ((HOLA1.unitProof_HOLA1 B W M cs χ).2.1 h1).1 (-4) (by norm_num)
  refine ⟨Ω, hΩ, Φ, hΦ, fun b hb e => ?_⟩
  have hb1 : pr M b (vc cs e.1) ^ 2 = vc cs e.1 k ^ 2 := by
    have hb2 : b k ^ 2 = 1 := by
      have h3 := F73.RootApi.form_root_self cs hb
      have h4 : b = b k • simpleRoot k := Finsupp.ext fun i => by
        rw [Subsingleton.elim i k]; simp [simpleRoot]
      rw [h4] at h3
      simp only [map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one] at h3
      nlinarith
    have h5 : pr M b (vc cs e.1) = (b k : ℂ) * vc cs e.1 k := by
      have h4 : b = b k • simpleRoot k := Finsupp.ext fun i => by
        rw [Subsingleton.elim i k]; simp [simpleRoot]
      rw [← HOLA1.pr_two h2 k (vc cs e.1)]
      conv_lhs => rw [h4]
      simp only [pr_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
    rw [h5, mul_pow, ← Complex.ofReal_pow, hb2, Complex.ofReal_one, one_mul]
  have key : (Ω (Φ (oc cs e))).1 = (2 * pr M b (vc cs e.1)) ^ 2 := by
    rw [hΩ ∅, hf e (⟨O, lists_O cs χ⟩, ∅) k, mul_pow, hb1]
    show ((O k k : ℝ) : ℂ) * _ = _
    rw [hO]; push_cast; ring
  exact ⟨by rw [← key]; exact (Ω _).2, by rw [Homeomorph.eq_symm_apply]; exact Subtype.ext key⟩
end FLRANK8
end

section
set_option linter.all false
namespace FLISO8
open F1 F16 F18 F74 FANCHAR CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP OBEDGE

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- formula (formula (VI.89)): `z = (φ, ψ)` is not in `S_W` iff there are a cluster `C` that contains the support of `ψ` and a label `x` of `C` outside this support with `q_C(φ)_x = 0` -/
def MirrorAll : Prop :=
  ∀ z : TT χ × TT χ, z ∉ CS χ ↔ ∃ (C : B → B →₀ ℝ) (hC : Lists χ C), (∀ b : Lbl cs, z.2.1 b ≠ 0 → ∃ i, C i = b.1) ∧ ∃ x, z.2.1 (lab hC x) = 0 ∧ q χ C z.1.1 x = 0

/-- Lemma VI.44, for a group with one simple reflection: `Ω` is `w_O`, and `[x] ↦ w_O⁻¹(b(x)²)` is a period map -/
def RankOneAll : Prop :=
  ∀ k : B, ∃ Ω : CS χ ≃ₜ {w : ℂ // w ≠ 0}, (∀ (β : Finset B) (s : CS χ), (Ω s).1 = wm χ (⟨O, lists_O cs χ⟩, β) s.1 k) ∧
    ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ (b : B →₀ ℝ), b ∈ roots cs → ∀ e : Reg cs, ∃ h : (2 * pr M b (vc cs e.1)) ^ 2 ≠ 0, Φ (oc cs e) = Ω.symm ⟨(2 * pr M b (vc cs e.1)) ^ 2, h⟩
end St

/-- the half turn text with (formula (VI.14)) and (formula (VI.15)), the text before Lemma VI.29, Lemma VI.29, (formula (VI.89)), Lemma VI.44 -/
def UNIT_FLISO8 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    (IsIrreducible M → FLHALF8.HalfAll cs χ ∧ FLTWIST8.TwistAll cs χ ∧ MirrorAll cs χ) ∧ (Fintype.card B = 1 → RankOneAll cs χ)

/-- Source: Lemma B.1 and Lemma B.7 of the paper on the geometry; the other clauses are formulas of the
text around them.

Hand proof: Lemma B.1. Let C and D be clusters, and let C^+ be the image of C under x -> x^+, the
shift of the times by 2. This map keeps compatibility, so C^+ is a cluster. The matrix K for (C,D)
is the window matrix for the other colouring, and it satisfies G^DC K = 1. By the relation between
the matrices of a cluster and of its shift, G^DC is minus the inverse of the matrix G for (C^+,D).
Hence K = - G^(C^+ D), and this is the inverse of G^DC. By the sign rule for the rows of a window
matrix, the entries of a row have one sign; no row is zero because the matrix is invertible. The
formula for the mirrors: each pair (phi,psi) is the image of a point e of V_C, and the pair is not
in S_W if and only if a reflection fixes e; Lemma 7.3 of the paper on the geometry describes these
points by a cluster C that contains supp psi and a label x outside it with q_C(phi)_x = 0. Half
turns: a solution on the tube N_0 is continued through the convex set N_k^+ or N_k^- to s_k N_0; the
sets are open and convex and their intersections are not empty, so the continuation exists and is
unique, and for log(c alpha_k) it adds + i pi or - i pi. Lemma B.7. For n = 1 the map w_O on the
tropical pairs is a homeomorphism onto C, and a pair is in S_W if and only if its value is not 0. So
w_O is a homeomorphism from S_W onto C without 0. The theorem for rank one gives a period map with
[x] -> a multiple of the square of the coordinate of x. As b = +1 or -1 times the simple root, the
square of b(x) does not depend on the sign, and [x] -> w_O^(-1)(b(x)^2) is this period map.

Fidelity: Lemma B.1 is the printed one. The formal route gets K = -G from the two inverses, not from
the expansion of the root d_b as in print. In Lemma B.7 the number (b,x) appears with the factor 2,
because the roots of the code have length 1. The formal statement gives homeomorphisms and the
property of a period map in the sense of the library; the word biholomorphic is not in the clause
itself. -/
theorem unitProof_FLISO8 : UNIT_FLISO8 := fun B W _ _ M _ _ cs χ =>
  ⟨fun hM => ⟨FLHALF8.half_text cs χ hM, FLTWIST8.twist cs χ hM, FLMIR8.mirror cs χ hM⟩, fun h1 k => FLRANK8.rankOne cs χ h1 k⟩
end FLISO8
end
