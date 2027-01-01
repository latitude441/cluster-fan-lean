/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg5br
public import Library.Steps.P4c45d
public import Library.Steps.Sg4br
public import Library.Steps.P4p47

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4DMEX

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- A D_n model exists, with either colouring, and it realises every even signed permutation. -/
def DPART : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ c : Bool,
    ∃ (Q : CoxFactor) (T : (Q.B →₀ ℝ) ≃ₗ[ℝ] LCDNE.Vec n),
      SG5BR.IsDModel Q n T ∧
      P4C45D.IsTypeD Q ∧
      (∃ (i : Q.B) (j k : Fin n), j.val = 0 ∧ k.val = 1 ∧
        T (simpleRoot i) = Pi.single j (1 : ℝ) - Pi.single k (1 : ℝ) ∧ Q.chi.colour i = c) ∧
      (∃ b : Q.B, DIMC.Br Q b) ∧
      (∀ b : Q.B, DIMC.Br Q b → Q.chi.colour b = if Odd n then c else !c) ∧
      (∀ v : LCDNE.SPerm n, LCDNE.InD v →
        ∃ w : Q.G, ∀ x, T (CoxeterSystem.geometricRepresentation Q.cs w x) = LCDNE.act v (T x))

/-- A symmetric-group model of type A_n exists, with either colouring. -/
def SPART : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ c : Bool,
    ∃ (Q : CoxFactor) (ψ : Q.G ≃* Equiv.Perm (Fin (n + 1))) (e : Fin n ≃ Q.B),
      SG4BR.IsSymModel Q (n + 1) ψ ∧
      (∀ k : Fin n, ψ (Q.cs.simple (e k)) = Equiv.swap k.castSucc k.succ) ∧
      ∀ k : Fin n, k.val = 0 → Q.chi.colour (e k) = c

/-- An odd dihedral factor exists for every odd k >= 3, with either colouring. -/
def IPART : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k → ∀ c : Bool,
    ∃ (Q : CoxFactor) (e : Fin 2 ≃ Q.B), P4P47.IsOddDihedral Q k ∧ Q.chi.colour (e 0) = c

/-- the three model premises are met. -/
def UNIT_P4DMEX : Prop := DPART ∧ SPART ∧ IPART

end P4DMEX

namespace HXP4DMEXAux

open F16 F18
open scoped BigOperators

noncomputable section

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private def colourFromMatrix {B G : Type} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (colour : B → Bool)
    (h : ∀ i j, i ≠ j → colour i = colour j → M i j = 2) : Bicolouring cs where
  colour := colour
  comm i j hc := by
    by_cases hij : i = j
    · subst j
      exact Commute.refl _
    have hr := cs.simple_mul_simple_pow i j
    rw [h i j hij hc, pow_two] at hr
    change cs.simple i * cs.simple j = cs.simple j * cs.simple i
    calc
      _ = (cs.simple i * cs.simple j)⁻¹ := (inv_eq_of_mul_eq_one_left hr).symm
      _ = _ := by rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]

private theorem irreducibleFrom {B : Type} {M : CoxeterMatrix B} (o : B)
    (h : ∀ i, (coxeterGraph M).Reachable o i) : IsIrreducible M := by
  exact ⟨⟨o⟩, { preconnected := fun i j => (h i).symm.trans (h j), nonempty := ⟨o⟩ }⟩

private theorem finiteRankTwo {M : CoxeterMatrix (Fin 2)} {k : ℕ} (hk : 0 < k)
    (hm : M 0 1 = k) : Finite M.Group := by
  let cs := M.toCoxeterSystem
  let s := cs.simple 0
  let t := cs.simple 1
  let r := s * t
  have hs : s * s = 1 := cs.simple_mul_simple_self 0
  have hr : orderOf r = k := (F16.Glue.orderOf_simple_mul_simple cs 0 1).trans hm
  have hst : s * r = t := by simp [r, ← mul_assoc, hs]
  have hback : t * s = r ^ (k - 1) := by
    calc
      t * s = r⁻¹ := by simp [r, s, t, mul_inv_rev, cs.inv_simple]
      _ = r ^ (k - 1) := by
        apply inv_eq_of_mul_eq_one_left
        rw [← pow_succ, show k - 1 + 1 = k by omega, ← hr, pow_orderOf_eq_one]
  have hnormal (w : M.Group) : ∃ m : ℕ, w = r ^ m ∨ w = s * r ^ m := by
    refine cs.simple_induction_left (p := fun w => ∃ m : ℕ, w = r ^ m ∨ w = s * r ^ m)
      w ⟨0, Or.inl (pow_zero _).symm⟩ ?_
    intro w i hw
    obtain ⟨m, rfl | rfl⟩ := hw
    · fin_cases i
      · exact ⟨m, Or.inr rfl⟩
      · refine ⟨m + 1, Or.inr ?_⟩
        change t * r ^ m = s * r ^ (m + 1)
        rw [pow_succ', ← mul_assoc, hst]
    · fin_cases i
      · refine ⟨m, Or.inl ?_⟩
        change s * (s * r ^ m) = r ^ m
        rw [← mul_assoc, hs, one_mul]
      · refine ⟨k - 1 + m, Or.inl ?_⟩
        change t * (s * r ^ m) = r ^ (k - 1 + m)
        rw [← mul_assoc, hback, ← pow_add]
  let f : Fin k × Bool → M.Group := fun p => if p.2 then s * r ^ p.1.val else r ^ p.1.val
  refine Finite.of_surjective f ?_
  intro w
  obtain ⟨m, hw⟩ := hnormal w
  let j : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
  have hp : r ^ j.val = r ^ m := by
    change r ^ (m % k) = r ^ m
    rw [← hr, pow_mod_orderOf]
  rcases hw with rfl | rfl
  · exact ⟨(j, false), hp⟩
  · exact ⟨(j, true), congrArg (s * ·) hp⟩

theorem ipart : P4DMEX.IPART := by
  intro k hk hkodd c
  let M := CoxeterMatrix.I (k - 2)
  have hentry (i j : Fin 2) (hij : i ≠ j) : M i j = k := by
    change (if i = j then 1 else k - 2 + 2) = k
    simp [hij, Nat.sub_add_cancel (show 2 ≤ k by omega)]
  let colour : Fin 2 → Bool := fun i => if i = 0 then c else !c
  have hcolour (i j : Fin 2) (hij : i ≠ j) (hc : colour i = colour j) : M i j = 2 := by
    exfalso
    fin_cases i <;> fin_cases j <;> cases c <;> simp_all [colour]
  let inst : Finite M.Group := finiteRankTwo (by omega) (hentry 0 1 (by decide))
  have hirr : IsIrreducible M := by
    refine irreducibleFrom 0 ?_
    intro i
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      change (0 : Fin 2) ≠ 1 ∧ (M 0 1 ≠ 2 ∨ M 1 0 ≠ 2)
      exact ⟨by decide, Or.inl (by rw [hentry 0 1 (by decide)]; omega)⟩
  let Q : CoxFactor :=
    { B := Fin 2
      M := M
      G := M.Group
      instFinite := inst
      cs := M.toCoxeterSystem
      chi := colourFromMatrix M.toCoxeterSystem colour hcolour
      irr := hirr }
  exact ⟨Q, Equiv.refl _, ⟨by change Fintype.card (Fin 2) = 2; simp, hk, hkodd, hentry⟩,
    by change colour 0 = c; simp [colour]⟩

private def parityColour (c : Bool) (d : ℕ) : Bool := if d % 2 = 0 then c else !c

private theorem parityColour_ne (c : Bool) {a b : ℕ} (h : a % 2 ≠ b % 2) :
    parityColour c a ≠ parityColour c b := by
  cases c <;> by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
    simp_all [parityColour]

private theorem reachAlong {n b : ℕ} (G : SimpleGraph (Fin n)) (o : Fin n) (ho : o.val = 0)
    (step : ∀ i j : Fin n, i.val + 1 = j.val → j.val ≤ b → G.Adj i j)
    (j : Fin n) (hj : j.val ≤ b) : G.Reachable o j := by
  have h : ∀ (v : ℕ) (hv : v < n), v ≤ b → G.Reachable o ⟨v, hv⟩ := by
    intro v
    induction v with
    | zero =>
        intro hv _
        have he : (⟨0, hv⟩ : Fin n) = o := Fin.ext ho.symm
        rw [he]
    | succ v ih =>
        intro hv hb
        have hv' : v < n := by omega
        exact (ih hv' (by omega)).trans (step ⟨v, hv'⟩ ⟨v + 1, hv⟩ rfl hb).reachable
  exact h j.val j.isLt hj

private theorem scalarSimple {B : Type} (i : B) (a : ℝ) :
    Finsupp.single i a = a • F16.simpleRoot i := by
  simp [F16.simpleRoot, Finsupp.smul_single, smul_eq_mul]

private theorem extendGram {B : Type} {m : ℕ} {M : CoxeterMatrix B}
    (L : (B →₀ ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (h : ∀ i j, dotProduct (L (F16.simpleRoot i)) (L (F16.simpleRoot j)) =
      2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j))
    (i : B) (x : B →₀ ℝ) :
    dotProduct (L (F16.simpleRoot i)) (L x) =
      2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single j a =>
      rw [scalarSimple, map_smul, dotProduct_smul, h, map_smul]
      simp only [smul_eq_mul]
      ring

private theorem transportedSimple {B W : Type} [Group W] {m : ℕ} {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : (B →₀ ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (h : ∀ i x, dotProduct (L (F16.simpleRoot i)) (L x) =
      2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x)
    (i : B) (x : B →₀ ℝ) :
    L (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x) =
      L x - dotProduct (L (F16.simpleRoot i)) (L x) • L (F16.simpleRoot i) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, h]

private def permute {m : ℕ} (p : Equiv.Perm (Fin m)) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j => x (p.symm j)

@[simp] private theorem permute_one {m : ℕ} (x : Fin m → ℝ) : permute 1 x = x := rfl

private theorem permute_mul {m : ℕ} (p q : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    permute (p * q) x = permute p (permute q x) := rfl

private theorem permute_sub {m : ℕ} (p : Equiv.Perm (Fin m)) (x y : Fin m → ℝ) :
    permute p (x - y) = permute p x - permute p y := rfl

private theorem permute_single {m : ℕ} (p : Equiv.Perm (Fin m)) (a : Fin m) :
    permute p (Pi.single a (1 : ℝ)) = Pi.single (p a) 1 := by
  funext j
  simp [permute, Pi.single_apply, p.symm_apply_eq]

private theorem reflectDifference {m : ℕ} (a b : Fin m) (hab : a ≠ b) (x : Fin m → ℝ) :
    x - dotProduct (Pi.single a 1 - Pi.single b 1) x •
      (Pi.single a 1 - Pi.single b 1) = permute (Equiv.swap a b) x := by
  funext j
  by_cases ha : j = a
  · subst j
    simp [permute, hab]
  · by_cases hb : j = b
    · subst j
      simp [permute, hab.symm]
    · simp [permute, ha, hb, Equiv.swap_apply_of_ne_of_ne]

private def pathRoot {n : ℕ} (i : Fin n) : Fin (n + 1) → ℝ :=
  Pi.single i.castSucc 1 - Pi.single i.succ 1

private def pathMap (n : ℕ) : (Fin n →₀ ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  Finsupp.linearCombination ℝ pathRoot

private theorem pathMap_simple {n : ℕ} (i : Fin n) :
    pathMap n (F16.simpleRoot i) = pathRoot i := by
  simp [pathMap, F16.simpleRoot]

private theorem pathGram {n : ℕ} (i j : Fin n) :
    dotProduct (pathRoot i) (pathRoot j) =
      2 * F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A n) (F16.simpleRoot i) (F16.simpleRoot j) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  change _ = 2 * -Real.cos (Real.pi / ↑(if i = j then 1 else
    if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 : ℕ))
  simp only [pathRoot, sub_dotProduct, dotProduct_sub, single_dotProduct, one_mul,
    Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three] <;> omega

/-- The sum of the coordinates through node `i` recovers the coefficient of its root. -/
private theorem pathMap_injective (n : ℕ) : Function.Injective (pathMap n) := by
  have h (i : Fin n) (x : Fin n →₀ ℝ) :
      dotProduct (pathMap n x) (fun j => if j.val ≤ i.val then 1 else 0) = x i := by
    classical
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single j a =>
        rw [scalarSimple, map_smul, pathMap_simple, smul_dotProduct]
        simp only [pathRoot, sub_dotProduct, single_dotProduct, one_mul,
          Fin.val_castSucc, Fin.val_succ, smul_eq_mul]
        rcases lt_trichotomy j.val i.val with hlt | he | hgt
        · have hne : i ≠ j := by intro e; cases e; omega
          simp [show j.val ≤ i.val by omega, show j.val + 1 ≤ i.val by omega,
            F16.simpleRoot, Finsupp.single_eq_of_ne hne]
        · have hj : j = i := Fin.ext he
          subst j
          simp [show ¬ i.val + 1 ≤ i.val by omega, F16.simpleRoot]
        · have hne : i ≠ j := by intro e; cases e; omega
          simp [show ¬ j.val ≤ i.val by omega, show ¬ j.val + 1 ≤ i.val by omega,
            F16.simpleRoot, Finsupp.single_eq_of_ne hne]
  intro x y he
  ext i
  rw [← h i x, ← h i y, he]

private theorem difference_eq_one {m : ℕ} {a b : Fin m} (hab : a ≠ b) (j : Fin m) :
    (Pi.single a 1 - Pi.single b 1 : Fin m → ℝ) j = 1 ↔ j = a := by
  rcases eq_or_ne j a with rfl | ha
  · simp [hab]
  · rcases eq_or_ne j b with rfl | hb
    · norm_num [ha]
    · simp [ha, hb]

private theorem difference_inj {m : ℕ} {a b d e : Fin m} (hab : a ≠ b) (hde : d ≠ e)
    (h : (Pi.single a 1 : Fin m → ℝ) - Pi.single b 1 = Pi.single d 1 - Pi.single e 1) :
    a = d ∧ b = e := by
  have h' : (Pi.single b 1 : Fin m → ℝ) - Pi.single a 1 = Pi.single e 1 - Pi.single d 1 := by
    simpa only [neg_sub] using congrArg Neg.neg h
  have ha := (difference_eq_one hab a).mpr rfl
  have hb := (difference_eq_one hab.symm b).mpr rfl
  rw [h] at ha
  rw [h'] at hb
  exact ⟨(difference_eq_one hde a).mp ha, (difference_eq_one hde.symm b).mp hb⟩

private theorem castSucc_ne_succ {n : ℕ} (i : Fin n) : i.castSucc ≠ i.succ := by
  intro h
  have := congrArg Fin.val h
  simp at this

private theorem permute_path_faithful {n : ℕ} (hn : 1 ≤ n) {p q : Equiv.Perm (Fin (n + 1))}
    (h : ∀ x, permute p (pathMap n x) = permute q (pathMap n x)) : p = q := by
  have ends (i : Fin n) : p i.castSucc = q i.castSucc ∧ p i.succ = q i.succ := by
    have hi := h (F16.simpleRoot i)
    simp only [pathMap_simple, pathRoot, permute_sub, permute_single] at hi
    exact difference_inj (p.injective.ne (castSucc_ne_succ i))
      (q.injective.ne (castSucc_ne_succ i)) hi
  apply Equiv.ext
  intro j
  refine Fin.cases ?_ (fun i => (ends i).2) j
  exact (ends ⟨0, by omega⟩).1

theorem spart : P4DMEX.SPART := by
  intro n hn c
  classical
  let M := CoxeterMatrix.A n
  let cs := M.toCoxeterSystem
  let L := pathMap n
  let a : Fin n → Equiv.Perm (Fin (n + 1)) := fun i => Equiv.swap i.castSucc i.succ
  have hs (i : Fin n) (x : Fin n →₀ ℝ) :
      L (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x) = permute (a i) (L x) := by
    rw [transportedSimple cs L (extendGram L (fun i j => by simpa [L, pathMap_simple] using pathGram i j))]
    simpa [L, a, pathMap_simple, pathRoot] using reflectDifference i.castSucc i.succ (castSucc_ne_succ i) (L x)
  have hex (w : M.Group) : ∃ p : Equiv.Perm (Fin (n + 1)), ∀ x,
      L (F16.CoxeterSystem.geometricRepresentation cs w x) = permute p (L x) := by
    refine cs.simple_induction_left (p := fun w => ∃ p : Equiv.Perm (Fin (n + 1)), ∀ x,
      L (F16.CoxeterSystem.geometricRepresentation cs w x) = permute p (L x)) w ?_ ?_
    · exact ⟨1, fun x => by simp⟩
    · rintro w i ⟨p, hp⟩
      refine ⟨a i * p, fun x => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, hs, hp, permute_mul]
  let p (w : M.Group) := (hex w).choose
  have hp (w : M.Group) : ∀ x,
      L (F16.CoxeterSystem.geometricRepresentation cs w x) = permute (p w) (L x) := (hex w).choose_spec
  have unique (w : M.Group) (q : Equiv.Perm (Fin (n + 1)))
      (hq : ∀ x, L (F16.CoxeterSystem.geometricRepresentation cs w x) = permute q (L x)) : p w = q :=
    permute_path_faithful hn (fun x => (hp w x).symm.trans (hq x))
  let f : M.Group →* Equiv.Perm (Fin (n + 1)) :=
    { toFun := p
      map_one' := unique 1 1 (fun x => by simp)
      map_mul' := fun u v => unique (u * v) (p u * p v) (fun x => by
        rw [F16.Glue.geometricRepresentation_mul_apply, hp u, hp v, permute_mul]) }
  have hf (i : Fin n) : f (cs.simple i) = a i := unique _ _ (hs i)
  have hinj : Function.Injective f := by
    intro u v huv
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply pathMap_injective n
    exact (hp u x).trans ((congrArg (fun q => permute q (L x)) huv).trans (hp v x).symm)
  have hsurj : Function.Surjective f := by
    apply MonoidHom.mrange_eq_top.mp
    apply top_unique
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨cs.simple i, hf i⟩
  let ψ := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  let colour : Fin n → Bool := fun i => parityColour c i.val
  have hentry (i j : Fin n) : M i j = if i = j then 1 else
      if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := rfl
  have hc (i j : Fin n) (hne : i ≠ j) (he : colour i = colour j) : M i j = 2 := by
    have hno : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by
      intro h
      exact parityColour_ne c (show i.val % 2 ≠ j.val % 2 by omega) he
    simp [hentry, hne, hno]
  let o : Fin n := ⟨0, by omega⟩
  have hirr : IsIrreducible M := by
    refine irreducibleFrom o (fun i => reachAlong (b := n) _ o rfl ?_ i (Nat.le_of_lt i.isLt))
    intro i j hij _
    have hne : i ≠ j := by intro h; subst j; omega
    apply F19.Glue.coxeterGraph_adj_iff.mpr
    exact ⟨hne, by simp [hentry, hne, hij]⟩
  let Q : CoxFactor :=
    { B := Fin n
      M := M
      G := M.Group
      instFinite := Finite.of_injective f hinj
      cs := cs
      chi := colourFromMatrix cs colour hc
      irr := hirr }
  refine ⟨Q, ψ, Equiv.refl _, ?_, hf, ?_⟩
  · intro i
    change (f (cs.simple i)).IsSwap
    rw [hf]
    exact ⟨i.castSucc, i.succ, castSucc_ne_succ i, rfl⟩
  · intro i hi
    change parityColour c i.val = c
    simp [hi, parityColour]

private def signedOn {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : LCDNE.SPerm n :=
  ⟨p, fun j => if j ∈ s then -1 else 1, fun j => by split_ifs <;> simp⟩

private theorem signedOn_even {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (hs : Even s.card) : LCDNE.InD (signedOn p s) := by
  have he : Finset.univ.filter (fun j => (signedOn p s).ε j = -1) = s := by
    ext j
    by_cases hj : j ∈ s <;> simp [signedOn, hj]
  simpa only [LCDNE.InD, he] using hs

private def signedCompose {n : ℕ} (p q : LCDNE.SPerm n) : LCDNE.SPerm n :=
  ⟨p.σ * q.σ, fun j => p.ε (q.σ j) * q.ε j, fun j => by
    rcases p.hε (q.σ j) with h | h <;> rcases q.hε j with g | g <;> simp [h, g]⟩

private theorem signedCompose_act {n : ℕ} (p q : LCDNE.SPerm n) (x : LCDNE.Vec n) :
    LCDNE.act (signedCompose p q) x = LCDNE.act p (LCDNE.act q x) := by
  funext j
  change ((p.ε (q.σ (q.σ.symm (p.σ.symm j))) * q.ε (q.σ.symm (p.σ.symm j)) : ℤ) : ℝ) *
      x (q.σ.symm (p.σ.symm j)) =
    (p.ε (p.σ.symm j) : ℝ) * ((q.ε (q.σ.symm (p.σ.symm j)) : ℝ) * x (q.σ.symm (p.σ.symm j)))
  rw [Equiv.apply_symm_apply, Int.cast_mul, mul_assoc]

private theorem inD_iff_signProduct {n : ℕ} (v : LCDNE.SPerm n) :
    LCDNE.InD v ↔ (∏ j, v.ε j) = 1 := by
  let s := Finset.univ.filter (fun j => v.ε j = -1)
  have hall : (∏ j ∈ s, v.ε j) = ∏ j, v.ε j := by
    apply Finset.prod_filter_of_ne
    intro j _ hj
    exact (v.hε j).resolve_left hj
  have hprod : (∏ j ∈ s, v.ε j) = (-1 : ℤ) ^ s.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
  change Even s.card ↔ _
  rw [← hall, hprod, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)]

private theorem signedCompose_even {n : ℕ} {p q : LCDNE.SPerm n}
    (hp : LCDNE.InD p) (hq : LCDNE.InD q) : LCDNE.InD (signedCompose p q) := by
  rw [inD_iff_signProduct] at hp hq ⊢
  change (∏ j, p.ε (q.σ j) * q.ε j) = 1
  rw [Finset.prod_mul_distrib, Equiv.prod_comp q.σ p.ε, hp, hq, mul_one]

private theorem signedPermutationFinite (n : ℕ) : Finite (LCDNE.SPerm n) := by
  let encode (v : LCDNE.SPerm n) : Equiv.Perm (Fin n) × (Fin n → Bool) :=
    (v.σ, fun j => decide (v.ε j = -1))
  apply Finite.of_injective encode
  rintro ⟨p, ep, hp⟩ ⟨q, eq, hq⟩ he
  have hpq : p = q := congrArg Prod.fst he
  have heq : ep = eq := by
    funext j
    have hj := congrFun (congrArg Prod.snd he) j
    change decide (ep j = -1) = decide (eq j = -1) at hj
    rcases hp j with h | h <;> rcases hq j with g | g <;> simp_all
  subst q
  subst eq
  rfl

private theorem signedOn_empty {n : ℕ} (p : Equiv.Perm (Fin n)) (x : LCDNE.Vec n) :
    LCDNE.act (signedOn p ∅) x = permute p x := by
  funext j
  simp [LCDNE.act, signedOn, permute]

private theorem reflectSum {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : LCDNE.Vec n) :
    x - dotProduct (Pi.single a 1 + Pi.single b 1) x • (Pi.single a 1 + Pi.single b 1) =
      LCDNE.act (signedOn (Equiv.swap a b) {a, b}) x := by
  funext j
  by_cases ha : j = a
  · subst j
    simp [LCDNE.act, signedOn, hab]
  · by_cases hb : j = b
    · subst j
      simp [LCDNE.act, signedOn, hab.symm]
    · simp [LCDNE.act, signedOn, ha, hb, Equiv.swap_apply_of_ne_of_ne]

private theorem dAdj_symm {n : ℕ} (i j : Fin n) :
    P4L31E.DAdj n i j ↔ P4L31E.DAdj n j i := by
  unfold P4L31E.DAdj
  omega

private theorem dAdj_ne {n : ℕ} {i j : Fin n} (h : P4L31E.DAdj n i j) : i ≠ j := by
  intro he
  subst j
  unfold P4L31E.DAdj at h
  omega

open Classical

private theorem existsDMatrix (n : ℕ) : ∃ M : CoxeterMatrix (Fin n), ∀ i j,
    M i j = if i = j then 1 else if P4L31E.DAdj n i j then 3 else 2 := by
  classical
  let M : CoxeterMatrix (Fin n) :=
    { M := Matrix.of fun i j => if i = j then 1 else if P4L31E.DAdj n i j then 3 else 2
      isSymm := Matrix.IsSymm.ext fun i j => by
        simp only [Matrix.of_apply]
        rcases eq_or_ne i j with rfl | hij
        · rfl
        · simp only [ite_eq_right hij, ite_eq_right hij.symm, dAdj_symm j i]
      diagonal := fun i => by simp
      off_diagonal := fun i j h => by
        simp only [Matrix.of_apply, ite_eq_right h]
        split_ifs <;> decide }
  exact ⟨M, fun _ _ => rfl⟩

private theorem geometricDGram {n : ℕ} {M : CoxeterMatrix (Fin n)}
    (hM : ∀ i j, M i j = if i = j then 1 else if P4L31E.DAdj n i j then 3 else 2)
    (i j : Fin n) : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j) =
      P4L31E.DGram n i j := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
  unfold P4L31E.DGram
  split_ifs <;> norm_num [Real.cos_pi, Real.cos_pi_div_two, Real.cos_pi_div_three]

set_option maxHeartbeats 1200000 in
private theorem dRoot_dot {n : ℕ} (hn : 4 ≤ n) (r : Fin n → LCDNE.Vec n)
    (hchain : ∀ i (h : i.val + 1 < n), r i = Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1)
    (hfork : r ⟨n - 1, by omega⟩ = Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1)
    (i j : Fin n) : dotProduct (r i) (r j) = 2 * P4L31E.DGram n i j := by
  have hlast (i : Fin n) (hi : ¬ i.val + 1 < n) :
      r i = Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1 := by
    have he : i = (⟨n - 1, by omega⟩ : Fin n) := by
      apply Fin.ext
      change i.val = n - 1
      have := i.isLt
      omega
    exact (congrArg r he).trans hfork
  have hi' := i.isLt
  have hj' := j.isLt
  by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
  all_goals
    first | rw [hchain i hi] | rw [hlast i hi]
    first | rw [hchain j hj] | rw [hlast j hj]
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, single_dotProduct,
      one_mul, Pi.single_apply, P4L31E.DGram, P4L31E.DAdj, Fin.ext_iff]
    split_ifs <;> norm_num <;> omega

private theorem surjectiveFromForkRoots {n : ℕ} (hn : 4 ≤ n)
    (L : (Fin n →₀ ℝ) →ₗ[ℝ] LCDNE.Vec n)
    (hchain : ∀ i (h : i.val + 1 < n), L (F16.simpleRoot i) =
      Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1)
    (hfork : L (F16.simpleRoot ⟨n - 1, by omega⟩) =
      Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1) : Function.Surjective L := by
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hb' : a.val + 1 < n := by dsimp [a]; omega
  have hab' : (⟨a.val + 1, hb'⟩ : Fin n) = b := Fin.ext (by dsimp [a, b]; omega)
  let S := L.range
  have hdiff (i : Fin n) (h : i.val + 1 < n) :
      (Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1 : LCDNE.Vec n) ∈ S :=
    ⟨F16.simpleRoot i, hchain i h⟩
  have hab : (Pi.single a 1 - Pi.single b 1 : LCDNE.Vec n) ∈ S := by
    simpa only [hab'] using hdiff a hb'
  have hsum : (Pi.single a 1 + Pi.single b 1 : LCDNE.Vec n) ∈ S := ⟨F16.simpleRoot b, hfork⟩
  have hlast : (Pi.single b 1 : LCDNE.Vec n) ∈ S := by
    have he : (1 / 2 : ℝ) • ((Pi.single a 1 + Pi.single b 1 : LCDNE.Vec n) -
        (Pi.single a 1 - Pi.single b 1)) = Pi.single b 1 := by module
    rw [← he]
    exact S.smul_mem _ (S.sub_mem hsum hab)
  have haxes : ∀ (d : ℕ) (i : Fin n), n - 1 - i.val = d →
      (Pi.single i 1 : LCDNE.Vec n) ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro i hi
        have hin := i.isLt
        by_cases h : i.val + 1 < n
        · let j : Fin n := ⟨i.val + 1, h⟩
          have hj : n - 1 - j.val < d := by dsimp [j]; omega
          simpa [j] using S.add_mem (hdiff i h) (ih _ hj j rfl)
        · have he : i = b := Fin.ext (by dsimp [b]; omega)
          simpa only [he] using hlast
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro x _
  change x ∈ S
  have hx : ∑ i : Fin n, x i • (Pi.single i 1 : LCDNE.Vec n) = x := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr x
  rw [← hx]
  exact S.sum_mem (fun i _ => S.smul_mem _ (haxes _ i rfl))

private theorem dNeighbour_iff {n : ℕ} (i j : Fin n) :
    j ≠ i ∧ P4L31E.DGram n i j ≠ 0 ↔ P4L31E.DAdj n i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp [show ¬ P4L31E.DAdj n i i from fun h => dAdj_ne h rfl]
  · by_cases h : P4L31E.DAdj n i j <;> norm_num [P4L31E.DGram, hij, hij.symm, h]

private theorem dBranch_iff {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    {j : Fin n | P4L31E.DAdj n i j}.ncard = 3 ↔ i.val + 3 = n := by
  let S := Fin.val '' {j : Fin n | P4L31E.DAdj n i j}
  rw [← Set.ncard_image_of_injective _ Fin.val_injective]
  change S.ncard = 3 ↔ _
  constructor
  · intro hc
    by_contra hi
    by_cases hl : i.val + 1 = n
    · have hS : S ⊆ {n - 3} := by
        rintro _ ⟨j, hj, rfl⟩
        have hj' : P4L31E.DAdj n i j := hj
        simp only [P4L31E.DAdj] at hj'
        simp only [Set.mem_singleton_iff]
        omega
      have := Set.ncard_le_ncard hS
      simp [hc] at this
    · have hS : S ⊆ {i.val - 1, i.val + 1} := by
        rintro _ ⟨j, hj, rfl⟩
        have hj' : P4L31E.DAdj n i j := hj
        simp only [P4L31E.DAdj] at hj'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      have hle := Set.ncard_le_ncard hS
      rw [hc, Set.ncard_pair (show i.val - 1 ≠ i.val + 1 by omega)] at hle
      omega
  · intro hi
    refine Set.ncard_eq_three.mpr ⟨n - 4, n - 2, n - 1,
      by omega, by omega, by omega, ?_⟩
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : P4L31E.DAdj n i j := hj
      simp only [P4L31E.DAdj] at hj'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      refine ⟨⟨v, by omega⟩, ?_, rfl⟩
      change P4L31E.DAdj n i (⟨v, by omega⟩ : Fin n)
      unfold P4L31E.DAdj
      dsimp only [Fin.val_mk]
      omega

open private gram_congr from Library.Steps.P4c45d
open private realizes_signed from Library.Steps.Sg5br

set_option maxHeartbeats 1200000 in
theorem dpart : P4DMEX.DPART := by
  intro n hn c
  classical
  obtain ⟨M, hM⟩ := existsDMatrix n
  let cs := M.toCoxeterSystem
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let o : Fin n := ⟨0, by omega⟩
  let branch : Fin n := ⟨n - 3, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  let r (i : Fin n) : LCDNE.Vec n :=
    if h : i.val + 1 < n then Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1
    else Pi.single a 1 + Pi.single b 1
  have hchain (i : Fin n) (h : i.val + 1 < n) :
      r i = Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1 := by simp [r, h]
  have hfork : r b = Pi.single a 1 + Pi.single b 1 := by
    simp [r, show ¬ b.val + 1 < n by dsimp [b]; omega]
  let L : (Fin n →₀ ℝ) →ₗ[ℝ] LCDNE.Vec n := Finsupp.linearCombination ℝ r
  have hL (i : Fin n) : L (F16.simpleRoot i) = r i := by simp [L, F16.simpleRoot]
  have hsurj : Function.Surjective L :=
    surjectiveFromForkRoots hn L (fun i hi => (hL i).trans (hchain i hi)) ((hL b).trans hfork)
  have hdims := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).finrank_eq
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdims).mpr hsurj
  let T := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have hgram := extendGram L (M := M) (fun i j => by
    rw [hL, hL, geometricDGram hM]
    exact dRoot_dot hn r hchain hfork i j)
  have hsimple (i : Fin n) : ∃ v : LCDNE.SPerm n, LCDNE.InD v ∧ ∀ x,
      L (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x) = LCDNE.act v (L x) := by
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hi⟩
      have hij : i ≠ j := Fin.ne_of_val_ne (by dsimp [j]; omega)
      refine ⟨signedOn (Equiv.swap i j) ∅, signedOn_even _ _ (by simp), fun x => ?_⟩
      rw [transportedSimple cs L hgram, hL, hchain i hi, signedOn_empty]
      exact reflectDifference i j hij (L x)
    · have he : i = b := Fin.ext (by have := i.isLt; dsimp [b]; omega)
      subst i
      refine ⟨signedOn (Equiv.swap a b) {a, b}, signedOn_even _ _ ?_, fun x => ?_⟩
      · simp [hab]
      · rw [transportedSimple cs L hgram, hL, hfork]
        exact reflectSum a b hab (L x)
  have hact (w : M.Group) : ∃ v : LCDNE.SPerm n, LCDNE.InD v ∧ ∀ x,
      L (F16.CoxeterSystem.geometricRepresentation cs w x) = LCDNE.act v (L x) := by
    refine cs.simple_induction_left (p := fun w => ∃ v : LCDNE.SPerm n, LCDNE.InD v ∧ ∀ x,
      L (F16.CoxeterSystem.geometricRepresentation cs w x) = LCDNE.act v (L x)) w ?_ ?_
    · exact ⟨signedOn 1 ∅, signedOn_even _ _ (by simp), fun x => by simp [signedOn_empty]⟩
    · rintro w i ⟨v, hv, h⟩
      obtain ⟨s, hs, hsi⟩ := hsimple i
      refine ⟨signedCompose s v, signedCompose_even hs hv, fun x => ?_⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, hsi, h, signedCompose_act]
  have inst : Finite M.Group := by
    have : Finite (LCDNE.SPerm n) := signedPermutationFinite n
    let f (w : M.Group) := (hact w).choose
    have hf (w : M.Group) := (hact w).choose_spec.2
    refine Finite.of_injective f ?_
    intro u v huv
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply hinj
    exact (hf u x).trans ((congrArg (fun s => LCDNE.act s (L x)) huv).trans (hf v x).symm)
  have hAdj (i j : Fin n) : (coxeterGraph M).Adj i j ↔ P4L31E.DAdj n i j := by
    rw [show (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 from F19.Glue.coxeterGraph_adj_iff, hM]
    rcases eq_or_ne i j with rfl | hij
    · simp [show ¬ P4L31E.DAdj n i i from fun h => dAdj_ne h rfl]
    · by_cases h : P4L31E.DAdj n i j <;> simp [hij, h]
  have hirr : IsIrreducible M := by
    have hreach (i : Fin n) (hi : i.val ≤ n - 2) : (coxeterGraph M).Reachable o i := by
      refine reachAlong (b := n - 2) _ o rfl ?_ i hi
      intro i j hh hj
      exact (hAdj i j).mpr (Or.inl ⟨hh, by omega⟩)
    refine irreducibleFrom o (fun i => ?_)
    by_cases hi : i.val ≤ n - 2
    · exact hreach i hi
    · have hij : P4L31E.DAdj n branch i := by
        have := i.isLt
        exact Or.inr (Or.inr (Or.inl ⟨by dsimp [branch]; omega, by omega⟩))
      exact (hreach branch (by dsimp [branch]; omega)).trans ((hAdj _ _).mpr hij).reachable
  let depth (i : Fin n) := if i.val + 1 = n then n - 2 else i.val
  let colour (i : Fin n) := parityColour c (depth i)
  have hc (i j : Fin n) (hne : i ≠ j) (he : colour i = colour j) : M i j = 2 := by
    have hno : ¬ P4L31E.DAdj n i j := by
      intro h
      apply parityColour_ne c _ he
      unfold depth
      unfold P4L31E.DAdj at h
      split_ifs <;> omega
    simp [hM, hne, hno]
  let Q : CoxFactor :=
    { B := Fin n
      M := M
      G := M.Group
      instFinite := inst
      cs := cs
      chi := colourFromMatrix cs colour hc
      irr := hirr }
  have hmodel : SG5BR.IsDModel Q n T := by
    refine ⟨fun i => ?_, hact⟩
    change L (F16.simpleRoot i) ∈ SG5BR.DSimple n
    rw [hL]
    by_cases hi : i.val + 1 < n
    · exact Or.inl ⟨i, ⟨i.val + 1, hi⟩, rfl, hchain i hi⟩
    · have he : i = b := Fin.ext (by have := i.isLt; dsimp [b]; omega)
      exact Or.inr ⟨a, b, by dsimp [a]; omega, by dsimp [b]; omega, he.symm ▸ hfork⟩
  have htype : P4C45D.IsTypeD Q := by
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
    refine ⟨e, fun i j => ?_⟩
    change F16.CoxeterMatrix.geometricForm M (F16.simpleRoot (e i)) (F16.simpleRoot (e j)) =
      P4L31E.DGram (Fintype.card (Fin n)) i j
    exact (geometricDGram hM _ _).trans (gram_congr (Fintype.card_fin n) i j)
  have hbr (i : Fin n) : DIMC.Br Q i ↔ i.val + 3 = n := by
    change {j : Fin n | j ≠ i ∧ F16.CoxeterMatrix.geometricForm M
      (F16.simpleRoot i) (F16.simpleRoot j) ≠ 0}.ncard = 3 ↔ _
    simp_rw [geometricDGram hM, dNeighbour_iff]
    exact dBranch_iff hn i
  refine ⟨Q, T, hmodel, htype, ?_, ⟨branch, (hbr branch).mpr (by dsimp [branch]; omega)⟩, ?_, ?_⟩
  · have ho : o.val + 1 < n := by dsimp [o]; omega
    refine ⟨o, o, ⟨1, by omega⟩, rfl, rfl, ?_, ?_⟩
    · change L (F16.simpleRoot o) = _
      exact (hL o).trans (hchain o ho)
    · change colour o = c
      simp [colour, depth, o, parityColour, show 1 ≠ n by omega]
  · intro i hi
    have hbi := (hbr i).mp hi
    have hne : i.val + 1 ≠ n := by omega
    change parityColour c (depth i) = if Odd n then c else !c
    simp only [depth, hne, ite_false, parityColour, Nat.odd_iff]
    split_ifs <;> first | rfl | omega
  · intro v hv
    exact realizes_signed hn hmodel v hv

end

end HXP4DMEXAux

theorem P4DMEX.unitProof_P4DMEX : P4DMEX.UNIT_P4DMEX := by
  exact ⟨HXP4DMEXAux.dpart, HXP4DMEXAux.spart, HXP4DMEXAux.ipart⟩
