/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussi2poly
public import Library.Steps.Fanone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace FUSSA1P

open F1 F16 F74 FUSS P1OF ROTCM FUSSRAY FUSSRED FUSSI2P

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/--
**The Fuss fan of rank one is polytopal at every level.** Let `W` be a finite irreducible Coxeter group with one node (type `A_1`, `W = {1, s}`), `χ` a colouring of the node, and `m ≥ 1`. There is exactly one complete
simplicial fan `Φ` in `V ⊕ iV = ℝ²` on the ray vectors of the two copies of the vertices of `CPF^(m)(W)` that induces `CPF^(m)(W)` on each copy (`FANONE.IsFan`), and it has all properties of `PolyAtRays`: a function `f`
that is linear on each cone, convex, strictly convex on the fan and `1` at each ray vector; the hull `P` of the finitely many ray vectors is `{f ≤ 1}`; `Φ` is the fan of the faces of `P`; the vertices of `P` are exactly
the ray vectors; `Φ` is the normal fan of the hull of a finite set of linear functions; all ray vectors have one length. For `m ≥ 2` the same holds for the fan of all linked pairs of facets (`FUSSNP.IsClusterFan`).
Last clause: the ray vectors are the `4m + 4` different vectors `ζ^j ω`, `ζ = exp(πi/(2m+2))`, `ω ≠ 0`; so `P` is a regular polygon with `4m + 4` vertices.

Source. The case of rank one of the statement `FUSSI2P.UNIT_FUSSI2POLY` (rank two). The positions of the rays: `FANONE.RANKONE` of the library.

Hand proof. (1) In the coordinate of the one simple root the form on `V` is the product of real numbers, so the form on `V ⊕ iV` is the usual scalar product of the plane. The library theorem `FANONE.rankone` gives the ray
vectors `ζ^j ω`, `0 ≤ j < 4m + 4`, all different; each has the square length `r = (ω, ω) = 1/4`.
(2) Let `a, b` be the two rays of a maximal cone `c` and `l` the linear form with the value 1 at `a` and `b`. Let `v = x a + y b` be another ray vector. If `x, y ≥ 0`, then `v` is in the cones of `c` and of `{v}`, which meet
only in `0`; but `v ≠ 0`. So one number is negative, say `y < 0`. Suppose `l(v) = x + y ≥ 1`. Then `x > 0`, `x y < 0`, and `(a, b) < r` as `a ≠ b` have one length; so
`r = (v, v) = (x² + y²) r + 2 x y (a, b) > (x + y)² r ≥ r`, which is false. So `l(v) < 1`.
(3) Let `z` be in a maximal cone `d`, `z = ∑ t_v v` with `t_v ≥ 0`. By (2) `l_c(z) ≤ ∑ t_v = l_d(z)`, with equality only if `t_v = 0` for all `v` not in `c`, and then `z` is in the cone of `c`.
(4) By (3) `f = max_c l_c` is `l_c` on the cone of `c`, and is strictly convex on the fan. The general step `FTDIH.hull_data` gives the hull, the faces and the vertices. The `l_c` span the polytope with the normal fan `Φ`.

Fidelity. The sentence is that of the rank two theorem with `Fintype.card B = 1` in the place of `Fintype.card B = 2`; the fan, the ray vectors and `PolyAtRays` are the same definitions. With one node "irreducible" is
automatic; it is kept so that the two sentences have one form, and `TYPEA1` below has no hypothesis. The last clause (regular polygon) is added. `ROTCM.rotL B θ` is the multiplication by `exp(iθ)` on `V ⊕ iV`. As in rank two, the clause on linked pairs is for `m ≥ 2` only,
because the library has the uniqueness of that fan only there. -/
def UNIT_FUSSA1POLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 1 →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∃! Φ, FANONE.IsFan cs χ m Φ) ∧ (∀ Φ, FANONE.IsFan cs χ m Φ → PolyAtRays cs χ m Φ) ∧
      (2 ≤ m → (∃! Φ, FUSSNP.IsClusterFan cs χ m Φ) ∧ ∀ Φ, FUSSNP.IsClusterFan cs χ m Φ → PolyAtRays cs χ m Φ) ∧
      (rayset cs χ m).ncard = 4 * m + 4 ∧
      ∃ ω : B →₀ ℝ, ω ≠ 0 ∧ rayset cs χ m = {z | ∃ j : ℤ, z = rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω, 0)}

/--
**For every `m ≥ 1` the Fuss fan of type `A_1` is polytopal.** Each group `W` with a Coxeter system of the matrix of `A_1` is finite, of order 2; it has a two-colouring; for each two-colouring the Coxeter number is 2, and for
each `m ≥ 1` the fan exists and has all properties of `PolyAtRays`.

Hand proof. One generator `s` with `s² = 1`, `s ≠ 1`, gives `W = {1, s}`. A graph with one node is connected. The rest is `UNIT_FUSSA1POLY`.

Fidelity. `CoxeterMatrix.A 1` is Mathlib's matrix of `A_1`. No hypothesis is left. The form is that of `FUSSI2P.DIHEDRAL`. -/
def TYPEA1 : Prop :=
  ∀ (W : Type) [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 1) W), ∃ _ : Finite W, Nat.card W = 2 ∧ Nonempty (Bicolouring cs) ∧
    ∀ χ : Bicolouring cs, χ.order = 2 ∧ ∀ m : ℕ, 1 ≤ m → ∃ Φ, FANONE.IsFan cs χ m Φ ∧ PolyAtRays cs χ m Φ

/-- step (2) of the hand proof, in coordinates -/
theorem plane {p q s t r x y : ℝ} (h1 : p * p + q * q = r) (h2 : s * s + t * t = r) (hne : ¬(p = s ∧ q = t))
    (h3 : (x * p + y * s) * (x * p + y * s) + (x * q + y * t) * (x * q + y * t) = r) (hy : y < 0) : x + y < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hr : 0 ≤ r := by rw [← h1]; exact add_nonneg (mul_self_nonneg p) (mul_self_nonneg q)
  have hC : p * s + q * t < r := by
    have : 0 < (p - s) ^ 2 + (q - t) ^ 2 := by
      rcases not_and_or.1 hne with h | h
      · have := sub_ne_zero.2 h; positivity
      · have := sub_ne_zero.2 h; positivity
    nlinarith
  have hx : 0 < x := by linarith
  have h4 : 0 < (x * -y) * (r - (p * s + q * t)) := mul_pos (mul_pos hx (by linarith)) (by linarith)
  have h5 : r = (x + y) ^ 2 * r + 2 * ((x * -y) * (r - (p * s + q * t))) := by linear_combination -h3 + x ^ 2 * h1 + y ^ 2 * h2
  have h6 : r ≤ (x + y) ^ 2 * r := le_mul_of_one_le_left hr (by nlinarith)
  linarith

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

omit [DecidableEq B] in
theorem gf_one (hB : Fintype.card B = 1) (i : B) (x y : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M x y = x i * y i := by
  have hs : ∀ j : B, j = i := fun j => (Fintype.card_le_one_iff.1 hB.le) j i
  have hx : ∀ x : B →₀ ℝ, x = x i • simpleRoot i := fun x => by
    ext j; rw [hs j]; simp [simpleRoot]
  have e : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 := F16.Glue.geometricForm_simpleRoot_self i
  conv_lhs => rw [hx x, hx y]
  rw [map_smul, map_smul, LinearMap.smul_apply, e]
  simp only [smul_eq_mul]; ring

/-- the ray vectors are the vertices of a regular polygon -/
theorem polygon (hirr : IsIrreducible M) (hB : Fintype.card B = 1) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    (rayset cs χ m).ncard = 4 * m + 4 ∧ (∃ ω : B →₀ ℝ, ω ≠ 0 ∧ rayset cs χ m = {z | ∃ j : ℤ, z = rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω, 0)}) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ rayset cs χ m, F16.CoxeterMatrix.geometricForm M z.1 z.1 + F16.CoxeterMatrix.geometricForm M z.2 z.2 = r := by
  obtain ⟨i⟩ : Nonempty B := hirr.1
  have hii : (simpleRoot i : B →₀ ℝ) i = 1 := by simp [simpleRoot]
  set ω : B →₀ ℝ := (1 / 2 : ℝ) • simpleRoot i with hωd
  have hωi : ω i = 1 / 2 := by rw [hωd, Finsupp.smul_apply, hii]; norm_num
  have hω0 : ω ≠ 0 := fun h => by rw [h] at hωi; norm_num at hωi
  obtain ⟨-, -, -, ⟨hinj, hper⟩, hbij, -⟩ := FANONE.rankone B W M cs hirr hB χ m hm i ω (by rw [gf_one hB i, hii, hωi]; norm_num)
    (fun j => rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω, 0)) (fun _ => rfl) _ rfl
  set z : ℤ → (B →₀ ℝ) × (B →₀ ℝ) := fun j => rotL B (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2)) (ω, 0) with hz
  have hP : (0 : ℤ) < 4 * m + 4 := by positivity
  have hmod : ∀ j, z (j % (4 * m + 4)) = z j := fun j => by
    have h := (show Function.Periodic z (4 * (m : ℤ) + 4) from hper).int_mul (j / (4 * m + 4)) (j % (4 * m + 4))
    rw [← h]; congr 1
    rw [Int.cast_id, mul_comm (j / (4 * (m : ℤ) + 4))]
    exact Int.emod_add_mul_ediv j (4 * m + 4)
  have hset : rayset cs χ m = z '' {j | 0 ≤ j ∧ j < 4 * m + 4} := by
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, h0, h1, -, h2⟩ := (hbij a.cp).mapsTo ha
      exact ⟨j, ⟨h0, h1⟩, h2.symm⟩
    · rintro ⟨j, ⟨h0, h1⟩, rfl⟩
      set e : ℤ := if χ.colour i then (m : ℤ) else 0
      have hb : ∃ b : Bool, j % 2 = (e + if b then 1 else 0) % 2 := by
        rcases Int.emod_two_eq_zero_or_one (j - e) with h | h
        · exact ⟨false, by simp; omega⟩
        · exact ⟨true, by simp; omega⟩
      obtain ⟨b, hb⟩ := hb
      obtain ⟨v, hv, h2⟩ := (hbij b).surjOn ⟨j, h0, h1, hb, rfl⟩
      exact ⟨⟨b, v⟩, hv, h2.symm⟩
  refine ⟨?_, ⟨ω, hω0, ?_⟩, 1 / 4, by norm_num, ?_⟩
  · rw [hset, hinj.ncard_image, show {j : ℤ | 0 ≤ j ∧ j < 4 * m + 4} = ((Finset.Ico (0 : ℤ) (4 * m + 4) : Finset ℤ) : Set ℤ) by ext; simp, Set.ncard_coe_finset, Int.card_Ico]
    omega
  · rw [hset]; ext y; constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j % (4 * m + 4), ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩, hmod j⟩
  · rw [hset]; rintro _ ⟨j, -, rfl⟩
    rw [gf_one hB i, gf_one hB i, hz]
    simp only [rotL_apply, smul_zero, sub_zero, add_zero, Finsupp.smul_apply, smul_eq_mul, hωi]
    linear_combination (1 / 4 : ℝ) * Real.cos_sq_add_sin_sq (Real.pi * (j : ℝ) / (2 * (m : ℝ) + 2))

theorem poly_of (hirr : IsIrreducible M) (hB : Fintype.card B = 1) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) :
    PolyAtRays cs χ m Φ := by
  obtain ⟨-, -, hnorm⟩ := polygon cs hirr hB χ hm
  obtain ⟨i⟩ : Nonempty B := hirr.1
  obtain ⟨hF, hcop⟩ := hΦ
  change F75.IsCompleteFan ⊤ (FUSSNP.rays χ m) Φ at hF
  have hin : ∀ {c}, c ∈ facets Φ → c ∈ Φ := fun h => (Finset.mem_filter.1 h).1
  have hdim : Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 := by rw [Module.finrank_prod, Module.finrank_finsupp_self, hB]
  have hcard : ∀ c ∈ facets Φ, c.card = 2 := fun c hc => (FANUNIQ.fan_card hF hc).trans hdim
  have hmono : ∀ c d : Finset (Cop Bool (FussVtx B)), c ⊆ d → F75.coneOf (FUSSNP.rays χ m) c ⊆ F75.coneOf (FUSSNP.rays χ m) d := fun c d h => FTDIH.cone_mono h
  have hpt : ∀ z, ∃ c ∈ facets Φ, z ∈ F75.coneOf (FUSSNP.rays χ m) c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, hd, hcd⟩ := facet_over hc
    exact ⟨d, hd, hmono c d hcd hz⟩
  have hsing : ∀ a : Cop Bool (FussVtx B), {a} ∈ Φ ↔ a.vx ∈ verts (cpfL cs χ m) := fun a => by
    rw [FANUNIQ.vert_iff, ← hcop a.cp {a.vx}, Finset.image_singleton]
  have hne : (facets Φ).Nonempty := by obtain ⟨c, hc, -⟩ := hpt 0; exact ⟨c, hc⟩
  have hcne : ∀ c ∈ facets Φ, c.Nonempty := fun c hc => Finset.card_pos.1 (by rw [hcard c hc]; norm_num)
  have hvΦ : ∀ c ∈ facets Φ, ∀ v ∈ c, {v} ∈ Φ := fun c hc v hv => hF.1.2 c (hin hc) _ (Finset.singleton_subset_iff.2 hv)
  obtain ⟨L, hL, -⟩ := FTDIH.forms (ρ := FUSSNP.rays χ m) (Φ := facets Φ) (fun c hc => hF.2.2.1 c (hin hc)) (fun c hc => by rw [hcard c hc, hdim]) hcne
  -- step (2)
  have hlt : ∀ c ∈ facets Φ, ∀ v, {v} ∈ Φ → v ∉ c → L c (FUSSNP.rays χ m v) < 1 := by
    intro c hc v hv hvc
    obtain ⟨r, r0, hr⟩ := hnorm
    have hr' : ∀ w, {w} ∈ Φ → (FUSSNP.rays χ m w).1 i * (FUSSNP.rays χ m w).1 i + (FUSSNP.rays χ m w).2 i * (FUSSNP.rays χ m w).2 i = r := fun w hw => by
      have := hr _ ⟨w, (hsing w).1 hw, rfl⟩
      rwa [gf_one hB i, gf_one hB i] at this
    obtain ⟨a, b, hab, hcab⟩ := Finset.card_eq_two.1 (hcard c hc)
    have ha : a ∈ c := by rw [hcab]; simp
    have hb : b ∈ c := by rw [hcab]; simp
    have hli : LinearIndependent ℝ ![FUSSNP.rays χ m a, FUSSNP.rays χ m b] := by
      have h := (hF.2.2.1 c (hin hc)).comp (![⟨a, ha⟩, ⟨b, hb⟩] : Fin 2 → c) (by
        intro x y h; fin_cases x <;> fin_cases y <;> simp_all)
      convert h using 1
      ext x : 1; fin_cases x <;> rfl
    have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [hdim]; simp)
    have hmem : FUSSNP.rays χ m v ∈ Submodule.span ℝ (Set.range ![FUSSNP.rays χ m a, FUSSNP.rays χ m b]) := by rw [hsp]; trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at hmem
    obtain ⟨x, y, hxy⟩ := hmem
    have hneab : ¬((FUSSNP.rays χ m a).1 i = (FUSSNP.rays χ m b).1 i ∧ (FUSSNP.rays χ m a).2 i = (FUSSNP.rays χ m b).2 i) := by
      rintro ⟨h1, h2⟩
      have hs : ∀ j : B, j = i := fun j => (Fintype.card_le_one_iff.1 hB.le) j i
      have e : FUSSNP.rays χ m a = FUSSNP.rays χ m b := Prod.ext (by ext j; rw [hs j, h1]) (by ext j; rw [hs j, h2])
      have := (LinearIndependent.pair_iff.1 hli) 1 (-1) (by rw [e]; module)
      exact one_ne_zero this.1
    have ea := hr' a (hvΦ c hc a ha)
    have eb := hr' b (hvΦ c hc b hb)
    have ev := hr' v hv
    rw [← hxy] at ev
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at ev
    rw [← hxy, map_add, map_smul, map_smul, hL c hc a ha, hL c hc b hb, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rcases lt_or_ge y 0 with hy | hy
    · exact plane ea eb hneab ev hy
    rcases lt_or_ge x 0 with hx | hx
    · rw [add_comm]
      exact plane eb ea (fun h => hneab ⟨h.1.symm, h.2.symm⟩) (by rw [← ev]; ring) hx
    exfalso
    have m1 : FUSSNP.rays χ m v ∈ F75.coneOf (FUSSNP.rays χ m) c := by
      refine ⟨fun w => if w = a then x else y, fun w _ => ?_, ?_⟩
      · dsimp only; split_ifs <;> assumption
      · rw [hcab, Finset.sum_pair hab]; dsimp only; rw [ite_eq_left rfl, ite_eq_right hab.symm, hxy]
    have m2 : FUSSNP.rays χ m v ∈ F75.coneOf (FUSSNP.rays χ m) {v} := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
    have m3 : FUSSNP.rays χ m v ∈ F75.coneOf (FUSSNP.rays χ m) (c ∩ {v}) := by rw [← hF.2.2.2.1 c (hin hc) {v} hv]; exact ⟨m1, m2⟩
    rw [Finset.inter_singleton_of_notMem hvc] at m3
    obtain ⟨l, -, hl⟩ := m3
    rw [Finset.sum_empty] at hl
    have := hr' v hv
    rw [hl] at this
    simp at this
    exact r0.ne this
  -- step (3)
  have hstrict : ∀ c0 ∈ facets Φ, ∀ x ∈ F75.coneOf (FUSSNP.rays χ m) c0, ∀ c ∈ facets Φ, L c x ≤ L c0 x ∧ (L c x = L c0 x → x ∈ F75.coneOf (FUSSNP.rays χ m) c) := by
    rintro d hd x ⟨l, hl, rfl⟩ c hc
    have e1 : L d (∑ a ∈ d, l a • FUSSNP.rays χ m a) = ∑ a ∈ d, l a := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hL d hd a ha, smul_eq_mul, mul_one]
    have e2 : L c (∑ a ∈ d, l a • FUSSNP.rays χ m a) = ∑ a ∈ d, l a * L c (FUSSNP.rays χ m a) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    have hle1 : ∀ a ∈ d, L c (FUSSNP.rays χ m a) ≤ 1 := fun a ha => by
      by_cases h : a ∈ c
      · exact (hL c hc a h).le
      · exact (hlt c hc a (hvΦ d hd a ha) h).le
    have hle : ∀ a ∈ d, l a * L c (FUSSNP.rays χ m a) ≤ l a := fun a ha => mul_le_of_le_one_right (hl a ha) (hle1 a ha)
    rw [e1, e2]
    refine ⟨Finset.sum_le_sum hle, fun h => ?_⟩
    have h' := (Finset.sum_eq_sum_iff_of_le hle).1 h
    refine hmono (d ∩ c) c Finset.inter_subset_right ⟨l, fun a ha => hl a (Finset.mem_inter.1 ha).1, (Finset.sum_subset Finset.inter_subset_left fun a ha hn => ?_).symm⟩
    have hac : a ∉ c := fun h => hn (Finset.mem_inter.2 ⟨ha, h⟩)
    have h1 := hlt c hc a (hvΦ d hd a ha) hac
    have h2 : l a * (1 - L c (FUSSNP.rays χ m a)) = 0 := by linarith [h' a ha]
    rw [(mul_eq_zero.1 h2).resolve_right (by linarith), zero_smul]
  -- step (4)
  obtain ⟨f, f1, f2, f3, f4, f5, f6, f7⟩ := FTDIH.hull_data (ρ := FUSSNP.rays χ m) hne hcne (fun c hc => hF.2.2.1 c (hin hc)) hL hstrict hpt
    (R := rayset cs χ m) (fun c hc v hv => ⟨v, (hsing v).1 (hvΦ c hc v hv), rfl⟩) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, hc, hvc⟩ := facet_over ((hsing v).2 hv)
      exact ⟨c, hc, v, Finset.singleton_subset_iff.1 hvc, rfl⟩)
  have hLf : ∀ c ∈ facets Φ, ∀ z, L c z ≤ f z := fun c hc z => by
    obtain ⟨d, hd, hz⟩ := hpt z
    rw [f1 d hd z hz]; exact (hstrict d hd z hz c hc).1
  refine ⟨⟨f, fun c hc => ?_, ⟨convex_univ, ?_⟩, ⟨f2, fun z z' h => ?_⟩, f4, f5⟩, ?_, fun c hc => ⟨L c, f6 c hc⟩, f7, ⟨L '' (facets Φ : Set _), (Finset.finite_toSet _).image _, fun c hc => ?_⟩, hnorm⟩
  · obtain ⟨d, hd, hcd⟩ := facet_over hc
    exact ⟨L d, fun z hz => f1 d hd z (hmono c d hcd hz)⟩
  · intro x _ y _ a b ha hb _
    obtain ⟨c, hc, hz⟩ := hpt (a • x + b • y)
    rw [f1 c hc _ hz, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hLf c hc x) ha) (mul_le_mul_of_nonneg_left (hLf c hc y) hb)
  · obtain ⟨c, hc, g⟩ := f3 z z' h
    exact ⟨c, hin hc, g⟩
  · have : rayset cs χ m ⊆ ⋃ c ∈ Φ, (FUSSNP.rays χ m) '' (c : Set _) := by
      rintro _ ⟨a, ha, rfl⟩
      exact Set.mem_biUnion ((hsing a).2 ha) ⟨a, by simp, rfl⟩
    exact ((Finset.finite_toSet Φ).biUnion fun c _ => (Finset.finite_toSet c).image _).subset this
  · refine ⟨L c, subset_convexHull ℝ _ ⟨c, hc, rfl⟩, Set.Subset.antisymm (fun z hz q hq => ?_) fun z hz => ?_⟩
    · have hcv : Convex ℝ {q : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ | q z ≤ L c z} := by
        intro p hp q hq a b ha hb hab
        change (a • p + b • q) z ≤ L c z
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        have h1 : p z ≤ L c z := hp
        have h2 : q z ≤ L c z := hq
        calc a * p z + b * q z ≤ a * L c z + b * L c z := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
          _ = L c z := by rw [← add_mul, hab, one_mul]
      refine convexHull_min ?_ hcv hq
      rintro _ ⟨d, hd, rfl⟩
      exact (hstrict c hc z hz d hd).1
    · obtain ⟨d, hd, hz'⟩ := hpt z
      exact (hstrict d hd z hz' c hc).2 (le_antisymm (hstrict d hd z hz' c hc).1 (hz _ (subset_convexHull ℝ _ ⟨d, hd, rfl⟩)))

theorem unitProof_FUSSA1POLY : UNIT_FUSSA1POLY := by
  intro B W _ _ M _ _ cs hirr hB χ m hm
  obtain ⟨p1, p2, -⟩ := polygon cs hirr hB χ hm
  refine ⟨(FANONE.exactlyone B W M cs hirr χ m hm).1, fun Φ h => poly_of cs hirr hB χ hm h, fun hm2 => ?_, p1, p2⟩
  obtain ⟨g1, g2⟩ := (FUSSNP.unitProof_FUSSNP B W M cs hirr χ).2 m hm2
  exact ⟨g1, fun Φ h => poly_of cs hirr hB χ hm ⟨(g2 Φ h).1.1.1, (g2 Φ h).1.1.2.1⟩⟩

theorem typeA1 : TYPEA1 := by
  intro W _ cs
  have hu : ({1, cs.simple 0} : Set W) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    refine cs.simple_induction_left (p := fun w => w ∈ ({1, cs.simple 0} : Set W)) w (Or.inl rfl) ?_
    rintro w i (rfl | h)
    · right; rw [mul_one, Subsingleton.elim i 0]; rfl
    · left; rw [Set.mem_singleton_iff.1 h, Subsingleton.elim i 0]; exact cs.simple_mul_simple_self 0
  have hs : (1 : W) ≠ cs.simple 0 := fun h => by
    have := cs.length_simple 0
    rw [← h, cs.length_one] at this; exact zero_ne_one this
  have hW : Finite W := Set.finite_univ_iff.1 (hu ▸ Set.toFinite _)
  have hirr : IsIrreducible (CoxeterMatrix.A 1) := ⟨⟨0⟩, { preconnected := fun u v => by rw [Subsingleton.elim u v], nonempty := ⟨0⟩ }⟩
  have hB : Fintype.card (Fin 1) = 1 := by simp
  refine ⟨hW, Nat.card_eq_two_iff.2 ⟨1, cs.simple 0, hs, hu⟩, ⟨⟨fun _ => true, fun i j _ => by rw [Subsingleton.elim i j]⟩⟩, fun χ => ⟨?_, fun m hm => ?_⟩⟩
  · exact (FANONE.rankone (Fin 1) W _ cs hirr hB χ 1 le_rfl 0 ((1 / 2 : ℝ) • simpleRoot 0) (by rw [gf_one hB 0]; simp [simpleRoot]) _ (fun _ => rfl) _ rfl).1
  · obtain ⟨⟨Φ, h1, -⟩, h2, -⟩ := unitProof_FUSSA1POLY (Fin 1) W _ cs hirr hB χ m hm
    exact ⟨Φ, h1, h2 Φ h1⟩

end Main

end FUSSA1P
