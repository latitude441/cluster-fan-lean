/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic
public import Library.StepsL1l.M006

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM1

/-- Vectors of `ℤ^n`. -/
abbrev Vec (n : ℕ) := Fin n → ℤ

def ev (n i : ℕ) : Vec n := fun j => if j.val = i then 1 else 0

/-- The simple root `α_i`: `e_i - e_{i+1}` for `i ≤ n - 2`, `e_{n-2} + e_{n-1}` otherwise. -/
def alpha (n i : ℕ) : Vec n :=
  if i + 2 ≤ n then ev n i - ev n (i + 1) else ev n (n - 2) + ev n (n - 1)

/-- The colour of the node `i` (`0` black, `1` white): `i mod 2` for `i ≤ n - 2`, `(n - 2) mod 2` for `i = n - 1`. -/
def col (n i : ℕ) : ℕ := if i + 2 ≤ n then i % 2 else (n - 2) % 2

/-- The standard inner product `⟨u, v⟩ = Σ_j u_j v_j`. -/
def dot {n : ℕ} (u v : Vec n) : ℤ := ∑ j, u j * v j

/-- The reflection `t_a v = v - ⟨a, v⟩ a` of a root `a` (`⟨a, a⟩ = 2`). -/
def refl {n : ℕ} (a v : Vec n) : Vec n :=
  let d := dot a v
  fun j => v j - d * a j

/-- The product of the simple reflections `t_{α_i}` of colour `k`, `i = 0, ..., n - 1` (they commute). -/
def cCol (n k : ℕ) (v : Vec n) : Vec n :=
  (List.range n).foldr (fun i w => if col n i = k then refl (alpha n i) w else w) v

/-- The Coxeter element `c = c_black c_white` (`c_white` applied first). -/
def cox (n : ℕ) (v : Vec n) : Vec n := cCol n 0 (cCol n 1 v)

/-- The positive roots `e_i + e_j` and `e_i - e_j`, `i < j`. -/
def posRoots (n : ℕ) : Finset (Vec n) :=
  ((Finset.univ : Finset (Fin n × Fin n × Bool)).filter fun p => p.1 < p.2.1).image fun p =>
    ev n p.1.val + (if p.2.2 then ev n p.2.1.val else -ev n p.2.1.val)

/-- The almost positive roots `Φ_{≥-1}`: the positive roots and the negative simple roots. -/
def aPos (n : ℕ) : Finset (Vec n) :=
  posRoots n ∪ (Finset.range n).image fun i => -alpha n i

/-- `a ∈ Π_white ∪ -Π_black`. -/
def special (n : ℕ) (a : Vec n) : Bool :=
  (List.range n).any fun i =>
    (decide (col n i = 1) && decide (a = alpha n i)) || (decide (col n i = 0) && decide (a = -alpha n i))

/-- The map `R`: `R a = -a` on `Π_white ∪ -Π_black`, `R a = c a` otherwise. -/
def Rmap (n : ℕ) (a : Vec n) : Vec n := if special n a then -a else cox n a

/-- The elements of the `2n`-gon: the chord pair `P(v, L)` and the diameter `D(v, col)` (numbers as given; the
valid ones are listed by `polyElems`). -/
inductive PE where
  | P (v L : ℕ)
  | D (v c : ℕ)
  deriving DecidableEq, Repr

/-- The `n^2` elements: `P(v, L)` with `0 ≤ v < n`, `2 ≤ L ≤ n - 1`, and `D(v, col)` with `0 ≤ v < n`, `col < 2`. -/
def polyElems (n : ℕ) : Finset PE :=
  ((Finset.range n ×ˢ Finset.Icc 2 (n - 1)).image fun p => PE.P p.1 p.2) ∪
    ((Finset.range n ×ˢ Finset.range 2).image fun p => PE.D p.1 p.2)

/-- The rotation `ρ` by one step: `P(v, L) ↦ P(v + 1, L)`, `D(v, col) ↦ D(v + 1, 1 - col)` (`v` mod `n`). -/
def rho (n : ℕ) : PE → PE
  | .P v L => .P ((v + 1) % n) L
  | .D v c => .D ((v + 1) % n) (1 - c)

/-- The length `L` of an element (`n` for a diameter). -/
def plen (n : ℕ) : PE → ℕ
  | .P _ L => L
  | .D _ _ => n

/-- The position `v` of an element. -/
def ppos : PE → ℕ
  | .P v _ => v
  | .D v _ => v

/-- The window representative: the integer `x ≡ v (mod n)` with `1 < x + L/2 ≤ n + 1`, i.e.
`x = lo + ((v - lo) mod n)` with `lo = 2 - ⌈L/2⌉`. -/
def wrep (n : ℕ) (E : PE) : ℤ :=
  let lo : ℤ := 2 - (((plen n E + 1) / 2 : ℕ) : ℤ)
  lo + Int.emod ((ppos E : ℤ) - lo) (n : ℤ)

/-- `κ` on `Q`: `κ(0) = 0`, `κ(q) = 2q - 1` (`q ≥ 1`), `κ(q) = -2q` (`q ≤ -1`). -/
def kap (q : ℤ) : ℕ := if q = 0 then 0 else if 0 < q then (2 * q - 1).toNat else (-2 * q).toNat

/-- `u_p` (`p ∈ ℤ`, read mod `N = 2n - 2`): `e_{κ(r)}` for the representative `r ∈ Q`, and `-e_{κ(r - (n - 1))}`
for `r ∈ Q + (n - 1)`; `Q = [-⌊(n-2)/2⌋, ⌈(n-2)/2⌉]`. -/
def uvec (n : ℕ) (p : ℤ) : Vec n :=
  let loQ : ℤ := -(((n - 2) / 2 : ℕ) : ℤ)
  let r : ℤ := loQ + Int.emod (p - loQ) (2 * (n : ℤ) - 2)
  if r ≤ (((n - 1) / 2 : ℕ) : ℤ) then ev n (kap r) else -ev n (kap (r - ((n : ℤ) - 1)))

/-- The dictionary `Θ`: `Θ(P(v, L)) = u_{x-1} - u_{x+L-2}`, `Θ(D(v, col)) = u_{x-1} + (-1)^col e_{n-1}`, `x` the
window representative. -/
def Theta (n : ℕ) (E : PE) : Vec n :=
  match E with
  | .P _ L => uvec n (wrep n E - 1) - uvec n (wrep n E + (L : ℤ) - 2)
  | .D _ c => uvec n (wrep n E - 1) + (if c = 0 then ev n (n - 1) else -ev n (n - 1))

/-- **BIJ.** For every `n ≥ 4`: `Θ` maps the polygon elements onto `Φ_{≥-1}`, injectively, and `R Θ = Θ ρ`. -/
def BIJ : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (polyElems n).image (Theta n) = aPos n ∧ Set.InjOn (Theta n) ↑(polyElems n) ∧
      ∀ E ∈ polyElems n, Rmap n (Theta n E) = Theta n (rho n E)

end DNM1

namespace DNM1Aux

open DNM1

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.deprecated false

abbrev m (n : ℕ) : ℤ := (n : ℤ) - 1
abbrev lo (n : ℕ) : ℤ := -(((n - 2) / 2 : ℕ) : ℤ)
abbrev hi (n : ℕ) : ℤ := (((n - 1) / 2 : ℕ) : ℤ)

theorem spanQ {n : ℕ} (hn : 4 ≤ n) : hi n + 1 = lo n + m n := by
  unfold hi lo m
  omega

private def evalQ (n : ℕ) (r : ℤ) : Vec n :=
  if r ≤ hi n then ev n (kap r) else -ev n (kap (r-m n))

private theorem u_formula (n : ℕ) (p : ℤ) :
    uvec n p = evalQ n (lo n + (p-lo n)%(2*(n : ℤ)-2)) := rfl

theorem u_period (n : ℕ) (p : ℤ) :
    uvec n (p + 2 * m n) = uvec n p := by
  simp only [u_formula]
  rw [show p + 2 * m n - lo n = (p - lo n) + (2 * (n : ℤ) - 2) by unfold m; ring,
    Int.add_emod (p-lo n)]
  simp

theorem u_base {n : ℕ} (hn : 4 ≤ n) {p : ℤ} (h₁ : lo n ≤ p)
    (h₂ : p ≤ hi n) : uvec n p = ev n (kap p) := by
  have h := spanQ hn
  have hr : (p - lo n) % (2 * (n : ℤ) - 2) = p - lo n :=
    Int.emod_eq_of_lt (by omega) (by unfold m at h; omega)
  rw [u_formula,hr,show lo n + (p-lo n) = p by ring,evalQ,if_pos h₂]

theorem u_upper {n : ℕ} (hn : 4 ≤ n) {p : ℤ} (h₁ : lo n ≤ p)
    (h₂ : p ≤ hi n) : uvec n (p + m n) = -ev n (kap p) := by
  have h := spanQ hn
  have hr : (p + m n - lo n) % (2 * (n : ℤ) - 2) = p + m n - lo n :=
    Int.emod_eq_of_lt (by dsimp [m] at *; omega) (by dsimp [m] at *; omega)
  have hgt : ¬ p + m n ≤ hi n := by omega
  rw [u_formula,hr,show lo n+(p+m n-lo n) = p+m n by ring,evalQ,if_neg hgt,add_sub_cancel_right]

theorem u_anti {n : ℕ} (hn : 4 ≤ n) (p : ℤ) :
    uvec n (p + m n) = -uvec n p := by
  have h := spanQ hn
  let z := (p - lo n) % (2 * (n : ℤ) - 2)
  have hz : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hlt : z < 2 * (n : ℤ) - 2 := Int.emod_lt_of_pos _ (by omega)
  have red : uvec n p = uvec n (lo n + z) := by
    simp only [u_formula,show lo n+z-lo n=z by ring,z,Int.emod_emod]
  have red' : uvec n (p + m n) = uvec n (lo n + z + m n) := by
    have eqmod : (p+m n-lo n) % (2*(n : ℤ)-2) =
        (lo n+z+m n-lo n) % (2*(n : ℤ)-2) := by
      rw [show p + m n - lo n = (p - lo n) + m n by ring,
        show lo n + z + m n - lo n = z + m n by ring, Int.add_emod, Int.add_emod z]
      simp [z]
    simp only [u_formula]
    rw [eqmod]
  rw [red, red']
  by_cases ht : lo n + z ≤ hi n
  · rw [u_base hn (by omega) ht, u_upper hn (by omega) ht]
  · let t := lo n + z - m n
    have ht₁ : lo n ≤ t := by dsimp [t]; omega
    have ht₂ : t ≤ hi n := by dsimp [t, m] at *; omega
    rw [show lo n + z + m n = t + 2 * m n by dsimp [t]; ring, u_period,
      show lo n + z = t + m n by dsimp [t]; ring, u_base hn ht₁ ht₂, u_upper hn ht₁ ht₂,
      neg_neg]

theorem p_mem {n v L : ℕ} : PE.P v L ∈ polyElems n ↔ v < n ∧ 2 ≤ L ∧ L ≤ n - 1 := by
  simp [polyElems]

theorem d_mem {n v c : ℕ} : PE.D v c ∈ polyElems n ↔ v < n ∧ c < 2 := by
  simp [polyElems]

abbrev lower (L : ℕ) : ℤ := 2 - (((L + 1) / 2 : ℕ) : ℤ)

theorem rep_bounds {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    3 ≤ 2 * wrep n E + (plen n E : ℤ) ∧ 2 * wrep n E + (plen n E : ℤ) ≤ 2*n+2 := by
  have h₁ := Int.emod_nonneg ((ppos E : ℤ) - lower (plen n E)) (show (n : ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos ((ppos E : ℤ) - lower (plen n E)) (show (0 : ℤ) < n by omega)
  change 3 ≤ 2*(lower (plen n E)+(((ppos E : ℤ)-lower (plen n E))%n)) + (plen n E : ℤ) ∧ _
  change _ ∧ 2*(lower (plen n E)+(((ppos E : ℤ)-lower (plen n E))%n)) + (plen n E : ℤ) ≤ 2*n+2
  unfold lower at *
  omega

theorem rep_mod (n : ℕ) (E : PE) : wrep n E % n = (ppos E : ℤ) % n := by
  change (lower (plen n E) + (((ppos E : ℤ) - _) % _)) % _ = _
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel]

/-- The two branches of the graph of κ, expressed in linear integer arithmetic. -/
def K (p : ℤ) (i : ℕ) : Prop :=
  (p ≤ 0 ∧ (i : ℤ) = -2 * p) ∨ (1 ≤ p ∧ (i : ℤ) = 2 * p - 1)

theorem kap_spec (p : ℤ) : K p (kap p) := by
  unfold K kap
  split_ifs <;> omega

def loc (n : ℕ) (p : ℤ) (i : ℕ) (s : ℤ) : Prop :=
  (s = 1 ∧ K p i) ∨ (s = -1 ∧ K (p - m n) i)

def one (n i : ℕ) (s : ℤ) : Vec n := fun k => if k.val = i then s else 0
def two (n i : ℕ) (s : ℤ) (j : ℕ) (t : ℤ) : Vec n :=
  one n i s + one n j t

theorem one_pos (n i : ℕ) : one n i 1 = ev n i := rfl
theorem one_neg (n i : ℕ) (s : ℤ) : -one n i s = one n i (-s) := by
  funext k
  simp [one, apply_ite Neg.neg]

theorem kap_le {n : ℕ} {p : ℤ} (h₁ : lo n ≤ p) (h₂ : p ≤ hi n) (hn : 4 ≤ n) :
    kap p ≤ n - 2 := by
  have h := kap_spec p
  dsimp [lo, hi, K] at *
  omega

theorem locate {n : ℕ} (hn : 4 ≤ n) {p : ℤ} (hp : lo n ≤ p)
    (hp' : p ≤ hi n + m n) :
    ∃ i s, i ≤ n - 2 ∧ loc n p i s ∧ uvec n p = one n i s := by
  by_cases h : p ≤ hi n
  · exact ⟨_, 1, kap_le hp h hn, Or.inl ⟨rfl, kap_spec p⟩, u_base hn hp h⟩
  · have hh := spanQ hn
    have h₁ : lo n ≤ p - m n := by omega
    have h₂ : p - m n ≤ hi n := by omega
    refine ⟨_, -1, kap_le h₁ h₂ hn, Or.inr ⟨rfl, kap_spec _⟩, ?_⟩
    simpa only [sub_add_cancel, ← one_pos, one_neg] using u_upper hn h₁ h₂

theorem two_neg (n i j : ℕ) (s t : ℤ) :
    -two n i s j t = two n i (-s) j (-t) := by
  simp [two, neg_add, one_neg, add_comm]

theorem two_swap (n i j : ℕ) (s t : ℤ) :
    two n i s j t = two n j t i s := add_comm _ _

theorem two_eq {n i j I J : ℕ} {s t S T : ℤ}
    (hi' : i < n) (hj : j < n) (hd : i ≠ j) (hD : I ≠ J) (hs : s ≠ 0) (ht : t ≠ 0)
    (he : two n i s j t = two n I S J T) :
    (i = I ∧ j = J ∧ s = S ∧ t = T) ∨ (i = J ∧ j = I ∧ s = T ∧ t = S) := by
  have h₁ := congrFun he ⟨i, hi'⟩
  have h₂ := congrFun he ⟨j, hj⟩
  simp only [two, Pi.add_apply, one, if_pos rfl, if_neg hd, if_neg (Ne.symm hd),
    zero_add, add_zero] at h₁ h₂
  split_ifs at h₁ h₂ <;> simp_all

/-- The chord length fixes the endpoint difference. The window bounds the endpoint sum. -/
def Ch (n L : ℕ) (p q : ℤ) : Prop :=
  1 ≤ q - p ∧ q - p = (L : ℤ) - 1 ∧ q - p ≤ n - 2 ∧
    0 ≤ p + q ∧ p + q ≤ 2*(n : ℤ)-1

theorem chord_coords {n v L : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) :
    Ch n L (wrep n (.P v L)-1) (wrep n (.P v L)+L-2) := by
  obtain ⟨_, h₁, h₂⟩ := p_mem.mp hE
  have h := rep_bounds hn (.P v L)
  simp only [plen] at h
  unfold Ch
  omega

private theorem ch_dist {n L i : ℕ} {p q s t : ℤ} (hc : Ch n L p q)
    (hs : loc n p i s) (ht : loc n q i t) : False := by
  dsimp [Ch, loc, K, m] at *
  omega

theorem chord_data {n v L : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) :
    ∃ i s j t, i ≤ n - 2 ∧ j ≤ n - 2 ∧ i ≠ j ∧
      loc n (wrep n (.P v L)-1) i s ∧ loc n (wrep n (.P v L)+L-2) j t ∧
      Theta n (.P v L) = two n i s j (-t) := by
  have hc := chord_coords hn hE
  dsimp [Ch] at hc
  obtain ⟨i,s,hi',hs,he⟩ := locate hn (p := wrep n (.P v L)-1)
    (by dsimp [lo]; omega) (by dsimp [hi,m]; omega)
  obtain ⟨j,t,hj,ht,hf⟩ := locate hn (p := wrep n (.P v L)+L-2)
    (by dsimp [lo]; omega) (by dsimp [hi,m]; omega)
  refine ⟨i,s,j,t,hi',hj,?_,hs,ht,?_⟩
  · rintro rfl
    exact ch_dist (chord_coords hn hE) hs ht
  · rw [Theta, he, hf, sub_eq_add_neg, one_neg, two]

/-- A diameter can also use the position immediately before the lower end of Q. -/
def Dl (n : ℕ) (p : ℤ) (i : ℕ) (s : ℤ) : Prop :=
  loc n p i s ∨ (s = -1 ∧ K (p + m n) i)

theorem d_bounds {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) :
    let p := wrep n (.D v c)-1
    1-(n : ℤ) ≤ 2*p ∧ 2*p ≤ n := by
  have h := rep_bounds hn (.D v c)
  simp only [plen] at h
  dsimp; omega

def colorSign (c : ℕ) : ℤ := if c = 0 then 1 else -1

theorem diameter_data {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) :
    ∃ i s, i ≤ n - 2 ∧ Dl n (wrep n (.D v c)-1) i s ∧
      Theta n (.D v c) = two n i s (n-1) (colorSign c) := by
  let p := wrep n (.D v c)-1
  have hp : 1-(n : ℤ) ≤ 2*p ∧ 2*p ≤ n := d_bounds hn v c
  suffices ∃ i s, i ≤ n - 2 ∧ Dl n p i s ∧ uvec n p = one n i s by
    obtain ⟨i,s,hi',hs,he⟩ := this
    refine ⟨i,s,hi',hs,?_⟩
    change uvec n p + _ = _
    by_cases h : c = 0 <;> simp [two, he, colorSign, h, ← one_pos, one_neg]
  by_cases h : lo n ≤ p
  · obtain ⟨i,s,hi',hs,he⟩ := locate hn h (by dsimp [hi,m]; omega)
    exact ⟨i,s,hi',Or.inl hs,he⟩
  · have h₁ : lo n ≤ p + m n := by dsimp [lo,m] at *; omega
    have h₂ : p + m n ≤ hi n := by dsimp [lo,hi,m] at *; omega
    refine ⟨_, -1, kap_le h₁ h₂ hn, Or.inr ⟨rfl,kap_spec _⟩, ?_⟩
    have he := u_anti hn p
    rw [u_base hn h₁ h₂] at he
    simpa [← one_pos, one_neg] using congrArg Neg.neg he.symm

theorem loc_sign {n i : ℕ} {p s : ℤ} (h : loc n p i s) : s = 1 ∨ s = -1 := by
  rcases h with h|h <;> simp [h.1]
theorem dl_sign {n i : ℕ} {p s : ℤ} (h : Dl n p i s) : s = 1 ∨ s = -1 := by
  rcases h with h|h
  · exact loc_sign h
  · exact Or.inr h.1

theorem pos_two {n i j : ℕ} {t : ℤ} (hi' : i < j) (hj : j < n) (ht : t = 1 ∨ t = -1) :
    two n i 1 j t ∈ aPos n := by
  apply Finset.mem_union_left
  rcases ht with rfl|rfl
  · exact Finset.mem_image.mpr ⟨(⟨i,by omega⟩,⟨j,hj⟩,true), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi'⟩,rfl⟩
  · refine Finset.mem_image.mpr ⟨(⟨i,by omega⟩,⟨j,hj⟩,false), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi'⟩,?_⟩
    simp [two, ← one_pos, one_neg]

theorem chain_alpha {n i : ℕ} (h : i+2 ≤ n) :
    alpha n i = two n i 1 (i+1) (-1) := by
  simp [alpha,h,two,sub_eq_add_neg,← one_pos,one_neg]

theorem fork_alpha {n : ℕ} (hn : 4 ≤ n) :
    alpha n (n-1) = two n (n-2) 1 (n-1) 1 := by
  simp [alpha,show ¬ n-1+2 ≤ n by omega,two,one_pos]

theorem neg_simple {n i : ℕ} (h : i < n) : -alpha n i ∈ aPos n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr h,rfl⟩)

private theorem chord_root {n v L : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) :
    Theta n (.P v L) ∈ aPos n := by
  obtain ⟨i,s,j,t,hi',hj,hd,hs,ht,he⟩ := chord_data hn hE
  have hc := chord_coords hn hE
  rw [he]
  have hcases : (i < j ∧ s = 1) ∨ (j < i ∧ t = -1) ∨
      (j = i+1 ∧ s = -1 ∧ t = -1) ∨ (i = j+1 ∧ s = 1 ∧ t = 1) := by
    dsimp [Ch,K,loc,m] at *
    omega
  have hs' := loc_sign hs
  have ht' := loc_sign ht
  rcases hcases with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact pos_two h (by omega) (by omega)
  · rw [two_swap]
    exact pos_two h (by omega) hs'
  · simpa [chain_alpha (n := n) (i := i) (by omega), two_neg] using
      neg_simple (n := n) (i := i) (by omega)
  · rw [two_swap]
    simpa [chain_alpha (n := n) (i := j) (by omega), two_neg] using
      neg_simple (n := n) (i := j) (by omega)

private theorem diameter_root {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) :
    Theta n (.D v c) ∈ aPos n := by
  obtain ⟨i,s,hi',hs,he⟩ := diameter_data hn v c
  have hp := d_bounds hn v c
  rw [he]
  rcases dl_sign hs with rfl|rfl
  · exact pos_two (by omega) (by omega) (by unfold colorSign; split <;> simp)
  have hh : i = n-2 := by dsimp [Dl,loc,K,m] at hs; dsimp at hp; omega
  subst i
  by_cases h : c = 0
  · simpa [chain_alpha (n := n) (i := n-2) (by omega), two_neg, colorSign,h,
      show n-2+1=n-1 by omega] using neg_simple (n := n) (i := n-2) (by omega)
  · simpa [fork_alpha hn,two_neg,colorSign,h] using neg_simple (n := n) (i := n-1) (by omega)

theorem same_pos {n : ℕ} {E F : PE} (he : ppos E < n) (hf : ppos F < n)
    (hx : wrep n E = wrep n F) : ppos E = ppos F := by
  have h := congrArg (fun x : ℤ => x % n) hx
  change wrep n E % n = wrep n F % n at h
  rw [rep_mod,rep_mod,Int.emod_eq_of_lt (by positivity) (show (ppos E : ℤ) < n by exact_mod_cast he),
    Int.emod_eq_of_lt (by positivity) (show (ppos F : ℤ) < n by exact_mod_cast hf)] at h
  exact_mod_cast h

private theorem ch_inj {n L M i j : ℕ} {a b p q s t : ℤ} (hc : Ch n L a b)
    (hC : Ch n M p q) (ha : loc n a i s) (hb : loc n b j t)
    (hz : (loc n p i s ∧ loc n q j t) ∨ (loc n p j (-t) ∧ loc n q i (-s))) :
    a = p ∧ L = M := by
  dsimp [Ch,loc,K,m] at *
  omega

private theorem pp_inj {n v L w M : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n)
    (hF : PE.P w M ∈ polyElems n) (heq : Theta n (.P v L) = Theta n (.P w M)) :
    PE.P v L = .P w M := by
  obtain ⟨i,s,j,t,hi',hj,hd,hs,ht,he⟩ := chord_data hn hE
  obtain ⟨I,S,J,T,hI,hJ,hD,hS,hT,hf⟩ := chord_data hn hF
  rw [he,hf] at heq
  have h₁ := loc_sign hs
  have h₂ := loc_sign ht
  have hh := two_eq (by omega) (by omega) hd hD (by omega) (by omega) heq
  have hr := ch_inj (chord_coords hn hE) (chord_coords hn hF) hs ht (by
    rcases hh with ⟨rfl,rfl,rfl,h⟩ | ⟨rfl,rfl,h,g⟩
    · exact Or.inl ⟨hS, by simpa [show t = T by omega] using hT⟩
    · exact Or.inr ⟨by simpa [g] using hS, by simpa [show -s = T by omega] using hT⟩)
  have hv := same_pos (E := .P v L) (F := .P w M) (p_mem.mp hE).1 (p_mem.mp hF).1
    (by omega)
  exact congrArg₂ PE.P hv hr.2

private theorem pd_ne {n v L w c : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) :
    Theta n (.P v L) ≠ Theta n (.D w c) := by
  obtain ⟨i,s,j,t,hi',hj,hd,hs,ht,he⟩ := chord_data hn hE
  obtain ⟨I,S,hI,hS,hf⟩ := diameter_data hn w c
  rw [he,hf]
  intro heq
  have h₁ := loc_sign hs
  have h₂ := loc_sign ht
  have hh := two_eq (by omega) (by omega) hd (by omega) (by omega) (by omega) heq
  omega

private theorem dd_inj {n v c w d : ℕ} (hn : 4 ≤ n) (hE : PE.D v c ∈ polyElems n)
    (hF : PE.D w d ∈ polyElems n) (heq : Theta n (.D v c) = Theta n (.D w d)) :
    PE.D v c = .D w d := by
  obtain ⟨i,s,hi',hs,he⟩ := diameter_data hn v c
  obtain ⟨I,S,hI,hS,hf⟩ := diameter_data hn w d
  rw [he,hf] at heq
  have h₁ := dl_sign hs
  have hh := two_eq (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold colorSign; split <;> omega) heq
  obtain ⟨rfl,_,rfl,h⟩ := hh.resolve_right (by intro h; omega)
  have hp := d_bounds hn v c
  have hq := d_bounds hn w d
  have hx : wrep n (.D v c) = wrep n (.D w d) := by
    dsimp [Dl,loc,K,m] at hs hS
    dsimp at hp hq
    omega
  have hv := same_pos (E := .D v c) (F := .D w d) (d_mem.mp hE).1 (d_mem.mp hF).1 hx
  have hc := (d_mem.mp hE).2
  have hd := (d_mem.mp hF).2
  exact congrArg₂ PE.D hv (by unfold colorSign at h; split_ifs at h <;> omega)

theorem theta_inj {n : ℕ} (hn : 4 ≤ n) : Set.InjOn (Theta n) ↑(polyElems n) := by
  intro E hE F hF he
  cases E <;> cases F
  · exact pp_inj hn hE hF he
  · exact (pd_ne hn hE he).elim
  · exact (pd_ne hn hF he.symm).elim
  · exact dd_inj hn hE hF he

private theorem poly_card {n : ℕ} (hn : 4 ≤ n) : (polyElems n).card = n*n := by
  unfold polyElems
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨⟨v,L⟩,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨w,c⟩,_,h⟩ := Finset.mem_image.mp hy
    cases h)]
  rw [Finset.card_image_of_injective _ (by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h),
      Finset.card_image_of_injective _ (by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h)]
  simp only [Finset.card_product,Finset.card_range,Nat.card_Icc]
  rw [← Nat.mul_add]
  congr 1
  omega

/-- The two triangular halves of the square encode the positive roots.
The diagonal encodes the negative simple roots. -/
def decode (n : ℕ) (p : Fin n × Fin n) : Vec n :=
  if p.1 < p.2 then ev n p.1 + ev n p.2 else if p.2 < p.1 then ev n p.2 - ev n p.1
  else -alpha n p.1

private theorem apos_card {n : ℕ} : (aPos n).card ≤ n*n := by
  have h : aPos n ⊆ Finset.univ.image (decode n) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨⟨i,j,c⟩,hm,rfl⟩ := Finset.mem_image.mp h
      have hij : i < j := (Finset.mem_filter.mp hm).2
      cases c
      · exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,
          by simp [decode,hij,not_lt_of_ge hij.le,sub_eq_add_neg]⟩
      · exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,by simp [decode,hij]⟩
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      let i : Fin n := ⟨k,Finset.mem_range.mp hk⟩
      exact Finset.mem_image.mpr ⟨(i,i),Finset.mem_univ _,by simp [decode,i]⟩
  simpa using (Finset.card_le_card h).trans Finset.card_image_le

private theorem theta_onto {n : ℕ} (hn : 4 ≤ n) : (polyElems n).image (Theta n) = aPos n := by
  apply Finset.eq_of_subset_of_card_le
  · intro x h
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp h
    cases E with
    | P v L => exact chord_root hn hE
    | D v c => exact diameter_root hn v c
  · rw [Finset.card_image_of_injOn (theta_inj hn),poly_card hn]
    exact apos_card

private theorem dot_one {n j : ℕ} (hj : j < n) (a : Vec n) (s : ℤ) :
    dot a (one n j s) = a ⟨j,hj⟩ * s := by
  unfold dot
  rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin n)]
  · simp [one]
  · intro b _ h
    simp [one,show b.val ≠ j from fun he => h (Fin.ext he)]
  · simp

theorem swap_one {n i j : ℕ} (hi' : i+2 ≤ n) (hj : j < n) (s : ℤ) :
    refl (alpha n i) (one n j s) =
      one n (if j=i then i+1 else if j=i+1 then i else j) s := by
  funext k
  simp only [DNM1.refl,dot_one hj,alpha,if_pos hi',Pi.sub_apply,ev,one]
  split_ifs <;> omega

theorem fork_one {n j : ℕ} (hn : 4 ≤ n) (hj : j < n) (s : ℤ) :
    refl (alpha n (n-1)) (one n j s) =
      (if j=n-2 then one n (n-1) (-s) else if j=n-1 then one n (n-2) (-s) else one n j s) := by
  funext k
  simp only [DNM1.refl,dot_one hj,alpha,if_neg (show ¬ n-1+2 ≤ n by omega),Pi.add_apply,ev,one,
    apply_ite (fun v : Vec n => v k)]
  split_ifs <;> omega

private def partialCol (n k t : ℕ) (v : Vec n) :=
  (List.range t).foldr (fun i w => if col n i = k then refl (alpha n i) w else w) v

private theorem partial_succ (n k t : ℕ) (v : Vec n) :
    partialCol n k (t+1) v = partialCol n k t (if col n t = k then refl (alpha n t) v else v) := by
  simp [partialCol,List.range_succ,List.foldr_append]

/-- Effect on the index j of the ordinary swaps of colour k with left endpoint below t. -/
def moved (k t j : ℕ) : ℕ :=
  if j < t ∧ j%2=k then j+1 else if 0 < j ∧ j ≤ t ∧ (j-1)%2=k then j-1 else j

private theorem partial_basis {n : ℕ} (k t : ℕ) (ht : t ≤ n-2) (hn : 4 ≤ n)
    (j : ℕ) (hj : j < n) (s : ℤ) :
    partialCol n k t (one n j s) = one n (moved k t j) s := by
  induction t generalizing j with
  | zero => simp [partialCol,moved,show ¬ (0 < j ∧ j=0 ∧ (j-1)%2=k) by omega]
  | succ t ih =>
    rw [partial_succ]
    have htt : t+2 ≤ n := by omega
    simp only [col,if_pos htt]
    split
    · rw [swap_one htt hj,ih (by omega) _ (by split_ifs <;> omega)]
      congr 1
      unfold moved
      split_ifs <;> omega
    · rw [ih (by omega) _ hj]
      congr 1
      unfold moved
      split_ifs <;> omega

theorem color_basis {n : ℕ} (hn : 4 ≤ n) (k j : ℕ) (hj : j < n) (s : ℤ) :
    cCol n k (one n j s) =
      one n (moved k (n-2) j) (if k=(n-2)%2 ∧ n-2 ≤ j then -s else s) := by
  change partialCol n k n _ = _
  conv_lhs => arg 3; rw [show n = (n-2+1)+1 by omega]
  rw [partial_succ,partial_succ]
  have he : n-2+1=n-1 := by omega
  rw [he]
  simp only [col,if_neg (show ¬ n-1+2 ≤ n by omega),if_pos (show n-2+2 ≤ n by omega)]
  by_cases hc : (n-2)%2=k
  · simp only [if_pos hc,fork_one hn hj]
    by_cases h : j=n-2
    · subst j
      simp only [if_pos rfl,swap_one (show n-2+2 ≤ n by omega) (show n-1<n by omega),
        if_neg (show n-1 ≠ n-2 by omega),he,partial_basis _ _ (le_refl _) hn _ (by omega),
        hc,le_refl,and_self,if_true]
    · by_cases h' : j=n-1
      · subst j
        simp [h,swap_one (show n-2+2 ≤ n by omega) (show n-2<n by omega), he,
          partial_basis _ _ (le_refl _) hn _ (show n-1<n by omega),hc,show n-2 ≤ n-1 by omega]
      · simp [h,h',swap_one (show n-2+2 ≤ n by omega) hj,he,partial_basis _ _ (le_refl _) hn _ hj,
          show ¬ n-2 ≤ j by omega]
  · simp [hc,Ne.symm hc,partial_basis _ _ (le_refl _) hn _ hj]

theorem moved_lt {n : ℕ} (hn : 4 ≤ n) {i : ℕ} (hi' : i < n) (k : ℕ) :
    moved k (n-2) i < n := by unfold moved; split_ifs <;> omega

private theorem cox_base {n : ℕ} (hn : 4 ≤ n) {p : ℤ} (hp : lo n ≤ p) (hp' : p ≤ hi n) (s : ℤ) :
    cox n (one n (kap p) s) =
      if p < hi n then one n (kap (p+1)) s else one n (kap (lo n)) (-s) := by
  have hk := kap_le hp hp' hn
  rw [cox,color_basis hn 1 _ (by omega),color_basis hn 0 _ (moved_lt hn (by omega) 1)]
  have h₁ := kap_spec p
  have h₂ := kap_spec (p+1)
  have h₃ := kap_spec (lo n)
  unfold K at h₁ h₂ h₃
  simp only [moved] at *
  split_ifs <;> first | (exfalso; dsimp [hi,lo] at *; omega) |
    (congr 1 <;> dsimp [hi,lo] at * <;> omega)

theorem cox_last {n : ℕ} (hn : 4 ≤ n) (s : ℤ) :
    cox n (one n (n-1) s) = one n (n-1) (-s) := by
  rw [cox,color_basis hn 1 _ (by omega),color_basis hn 0 _ (moved_lt hn (by omega) 1)]
  unfold moved
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem refl_add' {n : ℕ} (a v w : Vec n) :
    refl a (v+w) = refl a v + refl a w := by
  funext k
  simp [DNM1.refl,dot,mul_add,Finset.sum_add_distrib,add_mul]
  <;> ring

theorem partial_add (n k t : ℕ) (v w : Vec n) :
    partialCol n k t (v+w) = partialCol n k t v + partialCol n k t w := by
  induction t generalizing v w with
  | zero => rfl
  | succ t ih => simp only [partial_succ]; split <;> simp [ih,refl_add']

theorem cox_add (n : ℕ) (v w : Vec n) :
    cox n (v+w) = cox n v + cox n w := by
  change partialCol n 0 n (partialCol n 1 n (v+w)) = _
  rw [partial_add,partial_add]
  rfl

private theorem cox_neg (n : ℕ) (v : Vec n) : cox n (-v) = -cox n v := by
  have hz := cox_add n (0 : Vec n) 0
  have h := cox_add n v (-v)
  have z : cox n 0 = 0 := by
    simp only [add_zero] at hz
    nth_rw 1 [← zero_add (cox n 0)] at hz
    exact (add_right_cancel hz).symm
  rw [add_neg_cancel,z] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem cox_uQ {n : ℕ} (hn : 4 ≤ n) {p : ℤ} (hp : lo n ≤ p) (hq : p ≤ hi n) :
    cox n (uvec n p) = uvec n (p+1) := by
  rw [u_base hn hp hq, ← one_pos, cox_base hn hp hq]
  split
  · exact (u_base hn (by omega) (by omega)).symm
  · have he : p+1 = lo n + m n := by have := spanQ hn; omega
    rw [he,u_upper hn (le_refl _) (by dsimp [lo,hi]; omega), ← one_pos, one_neg]

private theorem u_reduce (n : ℕ) (p d : ℤ) :
    uvec n (p+d) = uvec n (lo n + (p-lo n)%(2*(n : ℤ)-2) + d) := by
  have h : (p+d-lo n)%(2*(n : ℤ)-2) =
      (lo n+(p-lo n)%(2*(n : ℤ)-2)+d-lo n)%(2*(n : ℤ)-2) := by
    rw [show p+d-lo n = (p-lo n)+d by ring, show lo n+(p-lo n)%(2*(n : ℤ)-2)+d-lo n
        = (p-lo n)%(2*(n : ℤ)-2)+d by ring, Int.add_emod, Int.add_emod ((p-lo n)%(2*(n : ℤ)-2))]
    simp
  simp only [u_formula]
  rw [h]

theorem cox_u {n : ℕ} (hn : 4 ≤ n) (p : ℤ) :
    cox n (uvec n p) = uvec n (p+1) := by
  let z := (p-lo n)%(2*(n : ℤ)-2)
  have hz : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hz' : z < 2*(n : ℤ)-2 := Int.emod_lt_of_pos _ (by omega)
  have h := spanQ hn
  rw [show uvec n p = uvec n (lo n + z) by simpa [z] using u_reduce n p 0,u_reduce n p 1]
  change cox n (uvec n (lo n+z)) = uvec n (lo n+z+1)
  by_cases hh : lo n+z ≤ hi n
  · exact cox_uQ hn (by omega) hh
  · let r := lo n+z-m n
    have hr : lo n ≤ r := by dsimp [r]; omega
    have hr' : r ≤ hi n := by dsimp [r,m] at *; omega
    rw [show lo n+z=r+m n by dsimp [r]; ring,
      show r+m n+1 = (r+1)+m n by ring,u_anti hn,u_anti hn,cox_neg,cox_uQ hn hr hr']

private def nodeSign (k : ℕ) : ℤ := if k%2=1 then 1 else -1
def marked (n k : ℕ) : Vec n :=
  if k+2 ≤ n then two n k (nodeSign k) (k+1) (-(nodeSign k))
  else two n (n-2) (nodeSign (n-2)) (n-1) (nodeSign (n-2))

theorem special_iff {n : ℕ} (hn : 4 ≤ n) (a : Vec n) :
    special n a = true ↔ ∃ k < n, a = marked n k := by
  simp only [special,List.any_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  by_cases h : k+2 ≤ n
  · simp only [col,h,if_true,marked,chain_alpha h,two_neg,neg_neg,nodeSign]
    split <;> rename_i he <;> simp [he,show k%2=0 ∨ k%2=1 by omega] <;> omega
  · have he : k=n-1 := by omega
    subst k
    simp only [col,h,if_false,marked,fork_alpha hn,two_neg,nodeSign]
    split <;> rename_i he <;> simp [he] <;> omega

theorem marked_chord {n v L : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) :
    special n (Theta n (.P v L)) = true ↔ 2*(n : ℤ) < 2*wrep n (.P v L)+L := by
  obtain ⟨i,s,j,t,hi',hj,hd,hs,ht,he⟩ := chord_data hn hE
  have hc := chord_coords hn hE
  have hL := p_mem.mp hE
  have h₁ := loc_sign hs
  have h₂ := loc_sign ht
  rw [special_iff hn,he]
  constructor
  · rintro ⟨k,hk,h⟩
    unfold marked at h
    split at h
    · have hh := two_eq (by omega) (by omega) hd (by omega) (by omega) (by omega) h
      dsimp [Ch,loc,K,m,nodeSign] at *
      split_ifs at hh <;> omega
    · have hh := two_eq (by omega) (by omega) hd (by omega) (by omega) (by omega) h
      omega
  · intro hu
    refine ⟨L-2,by omega,?_⟩
    simp only [marked,if_pos (show L-2+2 ≤ n by omega)]
    suffices (i=L-2 ∧ j=L-2+1 ∧ s=nodeSign (L-2) ∧ -t= -nodeSign (L-2)) ∨
        (j=L-2 ∧ i=L-2+1 ∧ -t=nodeSign (L-2) ∧ s= -nodeSign (L-2)) by
      rcases this with ⟨rfl,rfl,hs',ht'⟩|⟨rfl,rfl,ht',hs'⟩
      · rw [hs',ht']
      · rw [two_swap,hs',ht']
    dsimp [Ch,loc,K,m,nodeSign] at *
    split_ifs <;> omega

theorem marked_diam {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) :
    special n (Theta n (.D v c)) = true ↔ 2*(n : ℤ) < 2*wrep n (.D v c)+n := by
  obtain ⟨i,s,hi',hs,he⟩ := diameter_data hn v c
  have hp := d_bounds hn v c
  dsimp at hp
  have h₁ := dl_sign hs
  have h₂ : colorSign c = 1 ∨ colorSign c = -1 := by unfold colorSign; split <;> simp
  rw [special_iff hn,he]
  constructor
  · rintro ⟨k,hk,h⟩
    unfold marked at h
    split at h
    · have hh := two_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
      dsimp [Dl,loc,K,m,nodeSign] at hs hh
      split_ifs at hh <;> omega
    · have hh := two_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
      dsimp [Dl,loc,K,m,nodeSign] at hs hh
      split_ifs at hh <;> omega
  · intro hu
    have hh : i=n-2 ∧ s=nodeSign (n-2) := by
      dsimp [Dl,loc,K,m,nodeSign] at *
      split_ifs <;> omega
    rw [hh.1,hh.2]
    by_cases heq : colorSign c = nodeSign (n-2)
    · exact ⟨n-1,by omega,by simp [marked,show ¬ n-1+2 ≤ n by omega,heq]⟩
    · have ht : colorSign c = -nodeSign (n-2) := by unfold nodeSign at *; split_ifs at * <;> omega
      exact ⟨n-2,by omega,by simp [marked,show n-2+2 ≤ n by omega,show n-2+1=n-1 by omega,ht]⟩

theorem rho_len (n : ℕ) (E : PE) : plen n (rho n E) = plen n E := by cases E <;> rfl
private theorem rho_pos (n : ℕ) (E : PE) : ppos (rho n E) = (ppos E+1)%n := by cases E <;> rfl

private theorem shift_rep {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    wrep n (rho n E) = wrep n E + 1 -
      (if 2*(n : ℤ) < 2*wrep n E + plen n E then (n : ℤ) else 0) := by
  let l := lower (plen n E)
  let r := ((ppos E : ℤ)-l)%n
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < n := Int.emod_lt_of_pos _ (by omega)
  have he : wrep n E = l+r := rfl
  have hrot : wrep n (rho n E) = l+(r+1)%(n : ℤ) := by
    simp only [wrep,rho_len,rho_pos,Int.natCast_emod,Nat.cast_add,Nat.cast_one]
    change l+((((ppos E : ℤ)+1)%n-l)%n) = _
    congr 1
    calc
      _ = ((ppos E : ℤ)+1-l)%n := by rw [Int.sub_emod,Int.emod_emod,← Int.sub_emod]
      _ = (((ppos E : ℤ)-l)+1)%n := by congr 1; ring
      _ = _ := by rw [Int.add_emod,Int.add_emod r]; simp [r]
  rw [hrot,he]
  split
  · have hh : r+1=n := by dsimp [l,lower] at *; omega
    rw [hh,Int.emod_self]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by dsimp [l,lower] at *; omega)]
    omega

theorem u_back {n : ℕ} (hn : 4 ≤ n) (p : ℤ) :
    uvec n (p+1-n) = -uvec n p := by
  have h := u_anti hn (p+1-n)
  rw [show p+1-n+m n = p by unfold m; ring] at h
  rw [h,neg_neg]

theorem shift_top {n : ℕ} (hn : 4 ≤ n) (E : PE)
    (h : 2*(n : ℤ) < 2*wrep n E + plen n E) :
    wrep n (rho n E) = wrep n E+1-n := by rw [shift_rep hn E,if_pos h]

theorem shift_inside {n : ℕ} (hn : 4 ≤ n) (E : PE)
    (h : ¬ 2*(n : ℤ) < 2*wrep n E + plen n E) :
    wrep n (rho n E) = wrep n E+1 := by rw [shift_rep hn E,if_neg h,sub_zero]

theorem cox_sub (n : ℕ) (a b : Vec n) : cox n (a-b) = cox n a - cox n b := by
  rw [sub_eq_add_neg,cox_add,cox_neg,sub_eq_add_neg]

private theorem rotate_chord {n v L : ℕ} (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) :
    Rmap n (Theta n (.P v L)) = Theta n (rho n (.P v L)) := by
  let x := wrep n (.P v L)
  simp only [rho]
  by_cases h : 2*(n : ℤ) < 2*x+L
  · have hs := (marked_chord hn hE).2 h
    rw [Rmap,if_pos hs]
    have hr := shift_top hn (.P v L) h
    simp only [rho] at hr
    simp only [Theta,hr]
    change -(uvec n (x-1) - uvec n (x+L-2)) = uvec n (x+1-n-1) - uvec n (x+1-n+L-2)
    rw [show x+1-n-1=(x-1)+1-n by ring,show x+1-n+L-2=(x+L-2)+1-n by ring,u_back hn,u_back hn]
    abel
  · have hs := mt (marked_chord hn hE).1 h
    rw [Rmap,if_neg hs]
    have hr := shift_inside hn (.P v L) h
    simp only [rho] at hr
    simp only [Theta,hr,cox_sub,cox_u hn]
    change uvec n (x-1+1) - uvec n (x+L-2+1) = uvec n (x+1-1) - uvec n (x+1+L-2)
    rw [show x-1+1=x+1-1 by ring,show x+L-2+1=x+1+L-2 by ring]

private theorem rotate_diam {n v c : ℕ} (hn : 4 ≤ n) (hE : PE.D v c ∈ polyElems n) :
    Rmap n (Theta n (.D v c)) = Theta n (rho n (.D v c)) := by
  let x := wrep n (.D v c)
  have hh := (d_mem.mp hE).2
  simp only [rho]
  have hsign (d : ℕ) : (if d=0 then ev n (n-1) else -ev n (n-1)) = one n (n-1) (colorSign d) := by
    unfold colorSign; split <;> simp [← one_pos,one_neg]
  have hflip : colorSign (1-c) = -colorSign c := by
    unfold colorSign; split_ifs <;> omega
  by_cases h : 2*(n : ℤ) < 2*x+n
  · have hs := (marked_diam hn v c).2 h
    rw [Rmap,if_pos hs]
    have hr := shift_top hn (.D v c) h
    simp only [rho] at hr
    simp only [Theta,hr,hsign,hflip]
    change -(uvec n (x-1) + one n (n-1) (colorSign c)) =
      uvec n (x+1-n-1) + one n (n-1) (-colorSign c)
    rw [show x+1-n-1=(x-1)+1-n by ring,u_back hn,← one_neg]
    abel
  · have hs := mt (marked_diam hn v c).1 h
    rw [Rmap,if_neg hs]
    have hr := shift_inside hn (.D v c) h
    simp only [rho] at hr
    simp only [Theta,hr,hsign,hflip,cox_add,cox_last hn,cox_u hn]
    change uvec n (x-1+1) + _ = uvec n (x+1-1) + _
    rw [show x-1+1=x+1-1 by ring]

end DNM1Aux

theorem unitProof_BIJ : DNM1.BIJ := by
  intro n hn
  refine ⟨DNM1Aux.theta_onto hn,DNM1Aux.theta_inj hn,?_⟩
  intro E hE
  cases E with
  | P v L => exact DNM1Aux.rotate_chord hn hE
  | D v c => exact DNM1Aux.rotate_diam hn hE
