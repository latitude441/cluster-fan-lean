/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Base016.Basic
import Library.Base049.Basic
import Library.StepsL3s.L3split
import Library.Steps.P1fc1p
import Library.Steps.Hxfussb
import Library.Steps.O1b

namespace P1SIGN

open F1 F16 FUSS P1OF

/-- **Lemma 7.2 of the earlier paper on shellings**: -/
def L72 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      P1FCP.SIGN cs χ m ρ (fun _ => 1)

/-- Lemma 7.2 of the earlier paper on shellings. -/
def UNIT_P1SIGN : Prop := L72

end P1SIGN

namespace HXP1SIGNAux

open F1 F16 FUSS P1OF

/-- Two finite sets of naturals that differ in one element: the one with the smaller element comes first in LEX of
their increasing lists. -/
theorem lex_insert_lt : ∀ (n : ℕ) (T : Finset ℕ), T.card = n → ∀ x y : ℕ, x ∉ T → y ∉ T → x < y →
    List.Lex (· < ·) ((insert x T).sort (· ≤ ·)) ((insert y T).sort (· ≤ ·)) := by
  intro n
  induction n with
  | zero =>
    intro T hT x y _ _ hxy
    rw [Finset.card_eq_zero.mp hT]
    rw [LawfulSingleton.insert_empty_eq, LawfulSingleton.insert_empty_eq, Finset.sort_singleton, Finset.sort_singleton]
    exact List.Lex.rel hxy
  | succ n ih =>
    intro T hT x y hx hy hxy
    have hne : T.Nonempty := by
      rw [← Finset.card_pos, hT]
      omega
    obtain ⟨a, haT, hamin⟩ : ∃ a ∈ T, ∀ b ∈ T, a ≤ b :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun b hb => Finset.min'_le T b hb⟩
    have hmin : ∀ b ∈ T.erase a, a ≤ b := fun b hb => hamin b (Finset.mem_of_mem_erase hb)
    have hcard : (T.erase a).card = n := by
      rw [Finset.card_erase_of_mem haT, hT]
      rfl
    have hxa : x ≠ a := fun h => hx (h ▸ haT)
    have hya : y ≠ a := fun h => hy (h ▸ haT)
    have hsplit : ∀ u, u ≠ a → insert u T = insert a (insert u (T.erase a)) := by
      intro u hu
      ext b
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hb : b = a
      · simp [hb, haT]
      · simp [hb]
    have hlow : ∀ u, u ≠ a → u ∉ T → a < u → ∀ b ∈ insert u (T.erase a), a ≤ b := by
      intro u _ _ hau b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact le_of_lt hau
      · exact hmin b hb'
    have hnot : ∀ u, u ≠ a → a ∉ insert u (T.erase a) := by
      intro u hu h
      rcases Finset.mem_insert.mp h with h | h
      · exact hu h.symm
      · simp at h
    have hbelow : ∀ u, u ∉ T → u < a → ∀ b ∈ T, u ≤ b :=
      fun u _ hua b hb => le_of_lt (lt_of_lt_of_le hua (hamin b hb))
    rcases lt_or_gt_of_ne hxa with hxa' | hxa'
    · rw [Finset.sort_insert (r := (· ≤ ·)) (hbelow x hx hxa') hx]
      rcases lt_or_gt_of_ne hya with hya' | hya'
      · rw [Finset.sort_insert (r := (· ≤ ·)) (hbelow y hy hya') hy]
        exact List.Lex.rel hxy
      · rw [hsplit y hya, Finset.sort_insert (r := (· ≤ ·)) (hlow y hya hy hya') (hnot y hya)]
        exact List.Lex.rel hxa'
    · have hya' : a < y := lt_trans hxa' hxy
      rw [hsplit x hxa, Finset.sort_insert (r := (· ≤ ·)) (hlow x hxa hx hxa') (hnot x hxa),
        hsplit y hya, Finset.sort_insert (r := (· ≤ ·)) (hlow y hya hy hya') (hnot y hya)]
      refine List.Lex.cons (ih (T.erase a) hcard x y ?_ ?_ hxy)
      · intro h; exact hx (Finset.mem_of_mem_erase h)
      · intro h; exact hy (Finset.mem_of_mem_erase h)

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- LEX on clusters: exchanging a label `k` for a label `l` with `ρ l < ρ k` gives an earlier set (`ρ` injective on the
labels involved). -/
theorem lexLt_exchange (ρ : (B →₀ ℝ) × ℕ → ℕ) (S : Finset ((B →₀ ℝ) × ℕ)) (l k : (B →₀ ℝ) × ℕ)
    (hl : l ∉ S) (hk : k ∉ S) (hinj : Set.InjOn ρ ↑(insert l (insert k S))) (hlt : ρ l < ρ k) :
    lexLt ρ (insert l S) (insert k S) := by
  unfold lexLt
  rw [Finset.image_insert, Finset.image_insert]
  have hnot : ∀ u, u ∈ insert l (insert k S) → u ∉ S → ρ u ∉ S.image ρ := by
    intro u hu huS h
    obtain ⟨s, hs, hsu⟩ := Finset.mem_image.mp h
    have hsI : s ∈ insert l (insert k S) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
    have := hinj hsI hu hsu
    exact huS (this ▸ hs)
  exact lex_insert_lt _ _ rfl _ _ (hnot l (Finset.mem_insert_self l _) hl)
    (hnot k (Finset.mem_insert_of_mem (Finset.mem_insert_self k S)) hk) hlt

open Classical in
/-- A cluster is a set of labels. -/
theorem cl_sub_labels [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) : C ⊆ labelsM cs m := by
  have h := hC.1
  unfold gammaP at h
  rw [Finset.mem_filter, Finset.mem_powerset] at h
  exact h.1

open Classical in
/-- A lower-position replacement of a free label cannot be a cluster. -/
theorem no_earlier_exchange [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a l : (B →₀ ℝ) × ℕ}
    (ha : a ∈ C) (hfree : a ∉ Dset χ m ρ C) (hl : l ∈ labelsM cs m)
    (hlt : pos χ m l < pos χ m a) : ¬ IsCl χ m (insert l (C.erase a)) := by
  classical
  intro hcl
  have hsub := cl_sub_labels χ m hC
  have hl' : l ∉ C.erase a := by
    intro h
    have hcard := hcl.2
    rw [Finset.insert_eq_of_mem h, Finset.card_erase_of_mem ha, ← hC.2] at hcard
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hinj : Set.InjOn ρ ↑(insert l (insert a (C.erase a))) := by
    rw [Finset.insert_erase ha]
    exact hρ.1.mono (Finset.coe_subset.mpr (Finset.insert_subset hl hsub))
  have he := lexLt_exchange ρ _ l a hl' (Finset.notMem_erase a C) hinj
    (hρ.2 l hl a (hsub ha) hlt)
  rw [Finset.insert_erase ha] at he
  exact hfree (Finset.mem_filter.mpr ⟨ha, _, hcl, Finset.subset_insert _ _, he⟩)

section Form

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W)

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

omit [Fintype B] in
private theorem gram_symm (u v : B →₀ ℝ) : G u v = G v u :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M u v

omit [Fintype B] [Finite W] in
private theorem simple_action (i : B) (x : B →₀ ℝ) :
    σ (cs.simple i) x = x - (2 * G (simpleRoot i) x) • simpleRoot i := by
  unfold F16.CoxeterSystem.geometricRepresentation
  rw [cs.lift_apply_simple]
  simp [F16.CoxeterMatrix.geometricReflection, F16.simpleRoot, two_mul]

omit [Fintype B] [Finite W] in
/-- Averaging the geometric representation kills every simple root. -/
private theorem orbit_sum_zero [Fintype W] (i : B) :
    ∑ w : W, σ w (simpleRoot i) = 0 := by
  classical
  have hs : σ (cs.simple i) (simpleRoot i) = -simpleRoot i := by
    change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple i) _ = _
    rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple]
    exact F2.CoxGeom.CoxeterMatrix.geometricReflection_apply_single_self M i
  have hneg : -(∑ w : W, σ w (simpleRoot i)) = ∑ w : W, σ w (simpleRoot i) := by
    calc
      _ = ∑ w : W, σ (w * cs.simple i) (simpleRoot i) := by
        simp only [map_mul, Module.End.mul_apply, hs, map_neg, Finset.sum_neg_distrib]
      _ = _ := Equiv.sum_comp (Equiv.mulRight (cs.simple i)) (fun w => σ w (simpleRoot i))
  ext j
  have h := congrArg (fun v : B →₀ ℝ => v j) hneg
  simp only [Finsupp.neg_apply, Finsupp.zero_apply] at h ⊢
  linarith

include cs in
/-- A radical vector is fixed by every simple reflection. Averaging then kills it
because the simple roots span, while averaging a fixed vector multiplies it by the group order. -/
private theorem gram_separates (x : B →₀ ℝ) (hx : ∀ i : B, G (simpleRoot i) x = 0) : x = 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have hfix (w : W) : σ w x = x := by
    induction w using cs.simple_induction_left with
    | one => simp
    | mul_simple_left w i hw =>
      rw [map_mul, Module.End.mul_apply, hw, simple_action, hx]
      simp
  have havg (v : B →₀ ℝ) : ∑ w : W, σ w v = 0 := by
    have he : v = ∑ i : B, v i • simpleRoot i := by
      ext j
      simp [simpleRoot]
    conv_lhs => arg 2; ext w; rw [he]; rw [map_sum]
    rw [Finset.sum_comm]
    simp only [map_smul, ← Finset.smul_sum, orbit_sum_zero cs, smul_zero, Finset.sum_const_zero]
  have h := havg x
  simp only [hfix, Finset.sum_const, Finset.card_univ] at h
  have hc : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left hc

include cs in
open Classical in
theorem weight_spec (i j : B) :
    2 * G (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun k => G (simpleRoot k)
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact gram_separates cs x fun k => congrFun hx k
  let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let f := L.comp e.symm.toLinearMap
  have hf : Function.Injective f := hi.comp e.symm.injective
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hf (fun k => if k = i then (1 / 2 : ℝ) else 0)
  have hex : ∃ x : B →₀ ℝ, ∀ k : B, TWM.corootPair M x k = if k = i then 1 else 0 := by
    refine ⟨e.symm v, fun k => ?_⟩
    have hk : G (simpleRoot k) (e.symm v) = if k = i then 1 / 2 else 0 := congrFun hv k
    rw [TWM.corootPair, gram_symm, hk]
    have hkk : G (simpleRoot k) (simpleRoot k) = 1 := F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M k
    rw [hkk, div_one]
    split <;> norm_num
  have h := Classical.epsilon_spec hex j
  change TWM.corootPair M (TWM.fundW M i) j = _ at h
  have hjj : G (simpleRoot j) (simpleRoot j) = 1 := F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M j
  rw [TWM.corootPair, gram_symm, hjj, div_one] at h
  exact h

theorem simple_lam_pair (χ : Bicolouring cs) (x : B →₀ ℝ) (j : B) :
    2 * G (simpleRoot j) (TWU.lamV χ x) = x j * TWU.epsCol χ j := by
  classical
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * G (simpleRoot j) (TWM.fundW M i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [weight_spec cs]

end Form

end HXP1SIGNAux

namespace HXP1SIGNAux.Foundation

section
namespace F20

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

export _root_.F26 (longest)

noncomputable def opp (cs : CoxeterSystem M W) (K : Set B) (i : B) : B :=
  @Classical.epsilon B ⟨i⟩ (fun j : B => longest cs K * cs.simple i * longest cs K = cs.simple j)

abbrev Bicolouring (cs : CoxeterSystem M W) := _root_.F26.Bicolouring cs

noncomputable abbrev Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  _root_.F16.Bicolouring.prod (cs := cs) ⟨χ.colour, χ.comm⟩ b

noncomputable def Bicolouring.order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  orderOf (χ.prod true * χ.prod false)

end Coxeter

section CoxeterAW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end CoxeterAW

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

export _root_.F9 (positiveRoots)

end Roots

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (IsIrreducible)

end NewDefs

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) : Finset (B →₀ ℝ) :=
  letI : Fintype W := Fintype.ofFinite W
  ((Finset.univ : Finset (W × B)).image
      (fun p => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))).filter IsNonneg ∪
    (Finset.univ : Finset B).image (fun i => -simpleRoot i)

open Classical in
noncomputable def Rphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, χ.colour i = false ∧ a = simpleRoot i then -a
  else if ∃ i, χ.colour i = true ∧ a = -simpleRoot i then -a
  else CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a

theorem Rphi_bridge [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    HXP1SIGNAux.Foundation.F20.Rphi χ = _root_.F16.Rphi (cs := cs) ⟨χ.colour, χ.comm⟩ := rfl

open Classical in
noncomputable def Sphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, χ.colour i = false ∧ a = -simpleRoot i then a
  else if ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i) then -a
  else CoxeterSystem.geometricRepresentation cs (χ.prod true) a

theorem Sphi_bridge [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    HXP1SIGNAux.Foundation.F20.Sphi χ = _root_.F16.Sphi (cs := cs) ⟨χ.colour, χ.comm⟩ := rfl

noncomputable abbrev xv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  _root_.F16.xv (cs := cs) ⟨χ.colour, χ.comm⟩ a

end CPF

section NewF20

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i then a
  else CoxeterSystem.geometricRepresentation cs (χ.prod e) a

noncomputable def qWalk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) : ℕ → B →₀ ℝ
  | 0 => -simpleRoot t
  | k + 1 => tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k)

noncomputable def tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Set (B →₀ ℝ) :=
  {b | ∃ l : List Bool, l.foldr (tauC χ) a = b}

noncomputable def classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = e)).toList

noncomputable def awList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bool → ℕ → List B
  | _, 0 => []
  | e, k + 1 => classList χ e ++ awList χ (!e) k

theorem awList_bridge [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    HXP1SIGNAux.Foundation.F20.awList χ e k = _root_.F26.awList χ e k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => exact congrArg (classList χ e ++ ·) (ih (!e))

end NewF20

end F20
end

section
namespace F8

open F1

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Parabolic

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

def IsLongest (cs : CoxeterSystem M W) (K : Set B) (u : W) : Prop :=
  u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u

end Parabolic

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

def IsNonpos (v : B →₀ ℝ) : Prop :=
  ∀ i, v i ≤ 0

export _root_.F9 (positiveRoots)

def negativeRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonpos β}

end Roots

section Chambers

variable {B : Type*}

def closedChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) x}

def openChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x}

def wallIndices (M : CoxeterMatrix B) (x : B →₀ ℝ) : Set B :=
  {i | CoxeterMatrix.geometricForm M (simpleRoot i) x = 0}

end Chambers

section Graphs

def coxeterGraph {B : Type*} (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

def supportGraph {n : Type*} (N : Matrix n n ℝ) : SimpleGraph n :=
  SimpleGraph.fromRel fun i j => N i j ≠ 0

end Graphs

end F8
end

section
namespace F2.CoxParabolic

variable {B N : Type*} [Monoid N]

theorem prod_map_alternatingWord (f : B → N) (i i' : B) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i i' m).map f).prod
      = (if Even m then 1 else f i') * (f i * f i') ^ (m / 2) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    by_cases hm : Even m
    · have h₁ : ¬ Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 := Nat.succ_div_of_not_dvd <| by rwa [← even_iff_two_dvd]
      simp [hm, h₁, h₂]
    · have h₁ : Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 + 1 := Nat.succ_div_of_dvd h₁.two_dvd
      simp [hm, h₁, h₂, ← pow_succ', ← mul_assoc]

private theorem alternatingWord_two_mul_succ (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = i :: i' :: CoxeterSystem.alternatingWord i i' (2 * m) := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
  simp

private theorem alternatingWord_two_mul_succ' (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = CoxeterSystem.alternatingWord i i' (2 * m) ++ [i, i'] := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
  simp

theorem reverse_alternatingWord_two_mul (i i' : B) (m : ℕ) :
    (CoxeterSystem.alternatingWord i i' (2 * m)).reverse
      = CoxeterSystem.alternatingWord i' i (2 * m) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [alternatingWord_two_mul_succ' i i' m, alternatingWord_two_mul_succ i' i m]
    simp [ih]

end F2.CoxParabolic
end

section
namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "ℓ " => cs.length
local prefix:100 "π " => cs.wordProd
local prefix:100 "ris " => cs.rightInvSeq
local prefix:100 "lis " => cs.leftInvSeq

section Reduced

variable {cs}

theorem IsReduced.isChain_ne {ω : List B} (hω : cs.IsReduced ω) : ω.IsChain (· ≠ ·) := by
  revert hω
  induction ω with
  | nil => intro _; simp
  | cons a ρ ih =>
      cases ρ with
      | nil => intro _; simp
      | cons b τ =>
          intro hω
          have hρ : cs.IsReduced (b :: τ) := by simpa using hω.drop 1
          refine List.isChain_cons_cons.mpr ⟨?_, ih hρ⟩
          rintro rfl
          have hprod : π (a :: a :: τ) = π τ := by
            rw [cs.wordProd_cons, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
          have hle := cs.length_wordProd_le τ
          have heq := hω.eq
          rw [hprod] at heq
          simp only [List.length_cons] at heq
          omega

end Reduced

theorem simple_conj_conj (i : B) (w : W) :
    cs.simple i * (cs.simple i * w * cs.simple i) * cs.simple i = w := by
  rw [mul_assoc (cs.simple i) w, cs.simple_mul_simple_cancel_left,
    cs.simple_mul_simple_cancel_right]

theorem simple_conj_eq_simple_iff (i : B) (w : W) :
    cs.simple i * w * cs.simple i = cs.simple i ↔ w = cs.simple i := by
  constructor
  · intro h
    have h' := congrArg (fun x ↦ cs.simple i * x * cs.simple i) h
    simpa [simple_conj_conj cs i w, cs.simple_mul_simple_self i] using h'
  · rintro rfl
    rw [cs.simple_mul_simple_self, one_mul]

theorem leftInvSeq_alternatingWord_two_mul (i i' : B) {m : ℕ}
    (hm : (cs.simple i * cs.simple i') ^ m = 1) :
    lis (CoxeterSystem.alternatingWord i' i (2 * m))
      = ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k)
        ++ ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k) := by
  have hlen : (lis (CoxeterSystem.alternatingWord i' i (2 * m))).length = 2 * m := by
    rw [cs.length_leftInvSeq, CoxeterSystem.length_alternatingWord]
  have hentry : ∀ n : ℕ, π (CoxeterSystem.alternatingWord i i' (2 * n + 1))
      = cs.simple i' * (cs.simple i * cs.simple i') ^ n := by
    intro n
    have hodd : ¬ Even (2 * n + 1) := by simp
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [cs.prod_alternatingWord_eq_mul_pow]
    simp [hodd, hdiv]
  refine List.ext_getElem (by rw [hlen]; simp; omega) fun k h₁ h₂ ↦ ?_
  rw [hlen] at h₁
  rw [cs.getElem_leftInvSeq_alternatingWord i' i m k h₁, hentry k]
  rcases lt_or_ge k m with hk | hk
  · rw [List.getElem_append_left (by simpa using hk)]
    simp
  · have hk' : k = (k - m) + m := by omega
    have hpow : (cs.simple i * cs.simple i') ^ (k - m) = (cs.simple i * cs.simple i') ^ k := by
      conv_rhs => rw [hk']
      rw [pow_add, hm, mul_one]
    rw [List.getElem_append_right (by simpa using hk)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [hpow]

section Cocycle

variable [DecidableEq W]

def reflectionSwapFun (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

theorem reflectionSwapFun_involutive (i : B) :
    Function.Involutive (reflectionSwapFun cs i) := by
  rintro ⟨w, e⟩
  have hz : ∀ e x : ZMod 2, e + x + x = e := by decide
  simp only [reflectionSwapFun, simple_conj_eq_simple_iff cs i w, simple_conj_conj cs i w,
    Prod.mk.injEq, true_and]
  exact hz _ _

def reflectionSwap (i : B) : Equiv.Perm (W × ZMod 2) :=
  (reflectionSwapFun_involutive cs i).toPerm _

theorem reflectionSwap_apply (i : B) (p : W × ZMod 2) :
    reflectionSwap cs i p
      = (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0) := (rfl)

theorem prod_map_reflectionSwap_apply (ω : List B) (w : W) (e : ZMod 2) :
    (ω.map (reflectionSwap cs)).prod (w, e)
      = (π ω * w * (π ω)⁻¹, e + (((ris ω).count w : ℕ) : ZMod 2)) := by
  induction ω generalizing w e with
  | nil => simp
  | cons i ω ih =>
    have hris : ris (i :: ω) = ((π ω)⁻¹ * cs.simple i * π ω) :: ris ω := by
      simp [CoxeterSystem.rightInvSeq]
    have hiff : (π ω * w * (π ω)⁻¹ = cs.simple i) ↔ ((π ω)⁻¹ * cs.simple i * π ω = w) := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflectionSwap_apply, hris]
    refine Prod.ext ?_ ?_
    · simp only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
      group
    · simp only [List.count_cons, beq_iff_eq, Nat.cast_add,
        apply_ite ((↑) : ℕ → ZMod 2), Nat.cast_one, Nat.cast_zero, hiff]
      ring

theorem isLiftable_reflectionSwap : M.IsLiftable (reflectionSwap cs) := by
  intro i i'
  have hm : (cs.simple i * cs.simple i') ^ M i i' = 1 := cs.simple_mul_simple_pow i i'
  have hprod : ((CoxeterSystem.alternatingWord i i' (2 * M i i')).map
      (reflectionSwap cs)).prod = (reflectionSwap cs i * reflectionSwap cs i') ^ M i i' := by
    simp [prod_map_alternatingWord]
  have hword : π (CoxeterSystem.alternatingWord i i' (2 * M i i')) = 1 := by
    rw [CoxeterSystem.wordProd]
    simp [prod_map_alternatingWord, hm]
  have hseq : ris (CoxeterSystem.alternatingWord i i' (2 * M i i'))
      = (lis (CoxeterSystem.alternatingWord i' i (2 * M i i'))).reverse := by
    rw [← cs.rightInvSeq_reverse, reverse_alternatingWord_two_mul]
  refine Equiv.ext fun p ↦ ?_
  obtain ⟨w, e⟩ := p
  rw [← hprod, prod_map_reflectionSwap_apply, hword, hseq, List.count_reverse,
    leftInvSeq_alternatingWord_two_mul cs i i' hm, List.count_append, Nat.cast_add,
    CharTwo.add_self_eq_zero]
  simp

noncomputable def reflectionSwapHom : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨reflectionSwap cs, isLiftable_reflectionSwap cs⟩

noncomputable def reflectionParity (v t : W) : ZMod 2 :=
  (reflectionSwapHom cs v (t, 0)).2

theorem reflectionSwapHom_wordProd (ω : List B) :
    reflectionSwapHom cs (π ω) = (ω.map (reflectionSwap cs)).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ cs.lift_apply_simple _ i)

theorem reflectionParity_wordProd (ω : List B) (t : W) :
    reflectionParity cs (π ω) t = (((ris ω).count t : ℕ) : ZMod 2) := by
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionSwapHom_apply (v : W) (p : W × ZMod 2) :
    reflectionSwapHom cs v p = (v * p.1 * v⁻¹, p.2 + reflectionParity cs v p.1) := by
  obtain ⟨w, e⟩ := p
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced v
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionParity_one (t : W) : reflectionParity cs 1 t = 0 := by
  simp [reflectionParity]

theorem reflectionParity_mul (u v t : W) :
    reflectionParity cs (u * v) t
      = reflectionParity cs u (v * t * v⁻¹) + reflectionParity cs v t := by
  have h : reflectionSwapHom cs (u * v) (t, 0)
      = reflectionSwapHom cs u (reflectionSwapHom cs v (t, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  have h2 := congrArg Prod.snd h
  rw [reflectionSwapHom_apply cs (u * v) (t, 0), reflectionSwapHom_apply cs v (t, 0),
    reflectionSwapHom_apply cs u] at h2
  simpa [add_comm] using h2

theorem reflectionParity_inv (v t : W) :
    reflectionParity cs v⁻¹ (v * t * v⁻¹) = reflectionParity cs v t := by
  have h : reflectionParity cs (v⁻¹ * v) t = 0 := by rw [inv_mul_cancel, reflectionParity_one]
  rw [reflectionParity_mul] at h
  have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h2 _ _ h

theorem reflectionParity_simple_self (i : B) :
    reflectionParity cs (cs.simple i) (cs.simple i) = 1 := by
  rw [reflectionParity, reflectionSwapHom, cs.lift_apply_simple, reflectionSwap_apply]
  simp

theorem reflectionParity_self_of_isReflection {t : W} (ht : cs.IsReflection t) :
    reflectionParity cs t t = 1 := by
  obtain ⟨v, i, rfl⟩ := ht
  have hsplit : v * (cs.simple i * v⁻¹) = v * cs.simple i * v⁻¹ := by group
  have hconj : cs.simple i * v⁻¹ * (v * cs.simple i * v⁻¹) * (cs.simple i * v⁻¹)⁻¹
      = cs.simple i := by group
  have hconj' : v⁻¹ * (v * cs.simple i * v⁻¹) * v⁻¹⁻¹ = cs.simple i := by group
  have key1 := reflectionParity_mul cs v (cs.simple i * v⁻¹) (v * cs.simple i * v⁻¹)
  rw [hsplit, hconj] at key1
  have key2 := reflectionParity_mul cs (cs.simple i) v⁻¹ (v * cs.simple i * v⁻¹)
  rw [hconj', reflectionParity_simple_self, reflectionParity_inv] at key2
  rw [key1, key2]
  generalize reflectionParity cs v (cs.simple i) = x
  revert x
  decide

theorem isRightInversion_of_reflectionParity {v t : W}
    (h : reflectionParity cs v t = 1) : cs.IsRightInversion v t := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  rw [reflectionParity_wordProd] at h
  refine cs.isRightInversion_of_mem_rightInvSeq hω ?_
  by_contra hmem
  rw [List.count_eq_zero.mpr hmem, Nat.cast_zero] at h
  exact zero_ne_one h

theorem reflectionParity_of_isRightInversion {v t : W}
    (h : cs.IsRightInversion v t) : reflectionParity cs v t = 1 := by
  by_contra hne
  have h0 : reflectionParity cs v t = 0 := by
    revert hne
    generalize reflectionParity cs v t = x
    revert x
    decide
  have he : t * t * t⁻¹ = t := by rw [h.1.mul_self, one_mul, h.1.inv]
  have hvt : reflectionParity cs (v * t) t = 1 := by
    rw [reflectionParity_mul, he, h0, reflectionParity_self_of_isReflection cs h.1, zero_add]
  exact h.1.not_isRightInversion_mul_left_iff.mpr h (isRightInversion_of_reflectionParity cs hvt)

end Cocycle

theorem mem_rightInvSeq_of_isRightInversion (ω : List B) {t : W}
    (ht : cs.IsRightInversion (π ω) t) : t ∈ ris ω := by
  classical
  by_contra hmem
  have hp := reflectionParity_of_isRightInversion cs ht
  rw [reflectionParity_wordProd, List.count_eq_zero.mpr hmem, Nat.cast_zero] at hp
  exact zero_ne_one hp

theorem mem_leftInvSeq_of_isLeftInversion (ω : List B) {t : W}
    (ht : cs.IsLeftInversion (π ω) t) : t ∈ lis ω := by
  rw [← List.mem_reverse, ← cs.rightInvSeq_reverse]
  refine mem_rightInvSeq_of_isRightInversion cs _ ?_
  rwa [cs.wordProd_reverse, CoxeterSystem.isRightInversion_inv_iff]

@[simp]
theorem mem_rightInvSeq_iff_isRightInversion {ω : List B} (hω : cs.IsReduced ω) {t : W} :
    t ∈ ris ω ↔ cs.IsRightInversion (π ω) t :=
  ⟨cs.isRightInversion_of_mem_rightInvSeq hω, mem_rightInvSeq_of_isRightInversion cs ω⟩

theorem strongExchange {ω : List B} {t : W} (ht : cs.IsLeftInversion (π ω) t) :
    ∃ j < ω.length, t * π ω = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_leftInvSeq_of_isLeftInversion cs ω ht)
  rw [cs.length_leftInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem (lis ω) 1 (by rw [cs.length_leftInvSeq]; exact hj),
    cs.getD_leftInvSeq_mul_wordProd]

theorem strongExchange_right {ω : List B} {t : W} (ht : cs.IsRightInversion (π ω) t) :
    ∃ j < ω.length, π ω * t = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_rightInvSeq_of_isRightInversion cs ω ht)
  rw [cs.length_rightInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem (ris ω) 1 (by rw [cs.length_rightInvSeq]; exact hj),
    cs.wordProd_mul_getD_rightInvSeq]

theorem exchangeCondition {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsLeftDescent (π ω) i) :
    ∃ j < ω.length, cs.simple i * π ω = π (ω.eraseIdx j) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange cs ((cs.isLeftInversion_simple_iff_isLeftDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : ℓ (π (ω.eraseIdx j)) + 1 = ω.length := by
    rw [← hje, cs.isLeftDescent_iff.mp hi, hω.eq]
  exact show ℓ (π (ω.eraseIdx j)) = (ω.eraseIdx j).length from by omega

theorem exchangeCondition_right {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsRightDescent (π ω) i) :
    ∃ j < ω.length, π ω * cs.simple i = π (ω.eraseIdx j) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange_right cs ((cs.isRightInversion_simple_iff_isRightDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : ℓ (π (ω.eraseIdx j)) + 1 = ω.length := by
    rw [← hje, cs.isRightDescent_iff.mp hi, hω.eq]
  exact show ℓ (π (ω.eraseIdx j)) = (ω.eraseIdx j).length from by omega

theorem deletionCondition {ω : List B} (hω : ¬ cs.IsReduced ω) :
    ∃ j k, j < k ∧ k < ω.length ∧ π ω = π ((ω.eraseIdx k).eraseIdx j) := by
  classical
  have hex : ∃ k, ¬ cs.IsReduced (List.take (k + 1) ω) :=
    ⟨ω.length, by rwa [List.take_of_length_le (by omega)]⟩
  set k := Nat.find hex
  have hk : ¬ cs.IsReduced (List.take (k + 1) ω) := Nat.find_spec hex
  have hred : cs.IsReduced (List.take k ω) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]
      simp [CoxeterSystem.IsReduced]
    · have h := Nat.find_min hex (m := k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [not_not, hk1] at h
      exact h
  have hklt : k < ω.length := by
    by_contra hcon
    rw [List.take_of_length_le (by omega)] at hred
    exact hω hred
  have hlenk : (List.take k ω).length = k := by rw [List.length_take]; omega
  have hlen1 : (List.take (k + 1) ω).length = k + 1 := by rw [List.length_take]; omega
  have hprod : π (List.take (k + 1) ω) = π (List.take k ω) * cs.simple ω[k] := by
    rw [← List.take_concat_get hklt, List.concat_eq_append, cs.wordProd_append,
      cs.wordProd_singleton]
  have hdesc : cs.IsRightDescent (π (List.take k ω)) ω[k] := by
    by_contra hcon
    rw [cs.not_isRightDescent_iff] at hcon
    exact hk (show ℓ (π (List.take (k + 1) ω)) = (List.take (k + 1) ω).length from by
      rw [hprod, hcon, hred.eq, hlenk, hlen1])
  obtain ⟨j, hj, hje, -⟩ := exchangeCondition_right cs hred hdesc
  rw [hlenk] at hj
  refine ⟨j, k, hj, hklt, ?_⟩
  have hera : (ω.eraseIdx k).eraseIdx j
      = ((List.take k ω).eraseIdx j) ++ List.drop (k + 1) ω := by
    rw [List.eraseIdx_eq_take_drop_succ ω k,
      List.eraseIdx_append_of_lt_length (by rw [hlenk]; exact hj)]
  rw [hera, cs.wordProd_append, ← hje, ← hprod, ← cs.wordProd_append, List.take_append_drop]

theorem exists_isReduced_sublist (ω : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω := by
  suffices H : ∀ n : ℕ, ∀ ω : List B, ω.length ≤ n →
      ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω from H ω.length ω le_rfl
  intro n
  induction n with
  | zero =>
    intro ω hω
    obtain rfl : ω = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hω)
    exact ⟨[], List.Sublist.refl [], by simp [CoxeterSystem.IsReduced], rfl⟩
  | succ n ih =>
    intro ω hω
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    obtain ⟨j, k, -, hk, hprod⟩ := deletionCondition cs hred
    have hlen : ((ω.eraseIdx k).eraseIdx j).length ≤ n := by
      have h₁ := (List.eraseIdx_sublist (ω.eraseIdx k) j).length_le
      have h₂ := List.length_eraseIdx_add_one hk
      omega
    obtain ⟨σ, hσ, hσred, hσprod⟩ := ih ((ω.eraseIdx k).eraseIdx j) hlen
    exact ⟨σ, hσ.trans ((List.eraseIdx_sublist (ω.eraseIdx k) j).trans
      (List.eraseIdx_sublist ω k)), hσred, by rw [hσprod, ← hprod]⟩

end F2.CoxParabolic
end

section
namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

def parabolic (J : Set B) : Subgroup W := Subgroup.closure (cs.simple '' J)

theorem simple_mem_parabolic {J : Set B} {i : B} (hi : i ∈ J) : s i ∈ parabolic cs J :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

@[simp]
theorem parabolic_empty : parabolic cs (∅ : Set B) = ⊥ := by
  rw [parabolic, Set.image_empty, Subgroup.closure_empty]

theorem wordProd_mem_parabolic {J : Set B} {ω : List B} (hω : ∀ i ∈ ω, i ∈ J) :
    π ω ∈ parabolic cs J := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons]
    exact mul_mem (simple_mem_parabolic cs (hω a (by simp)))
      (ih fun i hi => hω i (List.mem_cons_of_mem a hi))

@[simp]
theorem parabolic_univ : parabolic cs (Set.univ : Set B) = ⊤ := by
  refine le_antisymm le_top fun w _ => ?_
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  exact wordProd_mem_parabolic cs fun i _ => Set.mem_univ i

theorem exists_wordProd_eq_of_mem_parabolic {J : Set B} {w : W} (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ π ω = w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, cs.wordProd_singleton i⟩
  | one => exact ⟨[], by simp, cs.wordProd_nil⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ω₁, h₁, rfl⟩ := ihx
    obtain ⟨ω₂, h₂, rfl⟩ := ihy
    refine ⟨ω₁ ++ ω₂, fun i hi => ?_, cs.wordProd_append ω₁ ω₂⟩
    rcases List.mem_append.mp hi with hi | hi
    exacts [h₁ i hi, h₂ i hi]
  | inv x _ ih =>
    obtain ⟨ω, h, rfl⟩ := ih
    exact ⟨ω.reverse, fun i hi => h i (by simpa using hi), cs.wordProd_reverse ω⟩

theorem exists_isReduced_wordProd_eq_of_mem_parabolic {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ π ω = w := by
  obtain ⟨ω, hωJ, rfl⟩ := exists_wordProd_eq_of_mem_parabolic cs hw
  obtain ⟨σ, hsub, hred, hprod⟩ := exists_isReduced_sublist cs ω
  exact ⟨σ, hred, fun i hi => hωJ i (hsub.subset hi), hprod⟩

theorem simple_mem_parabolic_of_isLeftDescent {J : Set B} {w : W} (hw : w ∈ parabolic cs J)
    {i : B} (hi : cs.IsLeftDescent w i) : s i ∈ parabolic cs J := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs hw
  obtain ⟨k, -, hke, -⟩ := exchangeCondition cs hred hi
  have h : s i = π (ω.eraseIdx k) * (π ω)⁻¹ := by
    rw [← hke, mul_assoc, mul_inv_cancel, mul_one]
  rw [h]
  exact mul_mem
    (wordProd_mem_parabolic cs fun a ha => hωJ a (List.mem_of_mem_eraseIdx ha)) (inv_mem hw)

theorem simple_mem_parabolic_of_isReduced {J : Set B} :
    ∀ ω : List B, cs.IsReduced ω → π ω ∈ parabolic cs J → ∀ i ∈ ω, s i ∈ parabolic cs J := by
  intro ω
  induction ω with
  | nil => simp
  | cons a ω ih =>
    intro hred hw
    have hlen : ℓ (π (a :: ω)) = ω.length + 1 := by simpa using hred.eq
    have hcancel : π ω = s a * π (a :: ω) := by
      rw [cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
    have hredω : cs.IsReduced ω := by simpa using hred.drop 1
    have hdesc : cs.IsLeftDescent (π (a :: ω)) a :=
      cs.isLeftDescent_iff.mpr (by rw [← hcancel, hlen, hredω.eq])
    have hsa : s a ∈ parabolic cs J := simple_mem_parabolic_of_isLeftDescent cs hw hdesc
    have hωmem : π ω ∈ parabolic cs J := by rw [hcancel]; exact mul_mem hsa hw
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hsa
    · exact ih hredω hωmem i hi

theorem exists_rightDescent_mem_of_mem_parabolic_of_ne_one {J : Set B} {v : W}
    (hv : v ∈ parabolic cs J) (hv₁ : v ≠ 1) : ∃ i ∈ J, cs.IsRightDescent v i := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs hv
  obtain rfl | ⟨ω', i, rfl⟩ := List.eq_nil_or_concat' ω
  · exact absurd cs.wordProd_nil hv₁
  refine ⟨i, hωJ i (by simp), ?_⟩
  rw [IsRightDescent, hred.eq, cs.wordProd_append, cs.wordProd_singleton,
    cs.simple_mul_simple_cancel_right, List.length_append, List.length_singleton]
  exact Nat.lt_succ_of_le (cs.length_wordProd_le ω')

def IsMinimalCosetRep (J : Set B) (u : W) : Prop := ∀ v ∈ parabolic cs J, ℓ u ≤ ℓ (u * v)

theorem exists_isMinimalCosetRep (J : Set B) (w : W) :
    ∃ v ∈ parabolic cs J, IsMinimalCosetRep cs J (w * v) := by
  classical
  have hex : ∃ n : ℕ, ∃ v, v ∈ parabolic cs J ∧ ℓ (w * v) = n :=
    ⟨ℓ (w * 1), 1, one_mem _, rfl⟩
  obtain ⟨v₀, hv₀mem, hv₀⟩ := Nat.find_spec hex
  refine ⟨v₀, hv₀mem, fun v hv => ?_⟩
  rw [hv₀, mul_assoc]
  exact Nat.find_le ⟨v₀ * v, mul_mem hv₀mem hv, rfl⟩

private theorem not_isRightDescent_mul_of_isMinimalCosetRep_aux {J : Set B} {u : W}
    (hu : IsMinimalCosetRep cs J u) {v : W} (hv : v ∈ parabolic cs J) (huv : ℓ (u * v) = ℓ u + ℓ v)
    {i : B} (hi : s i ∈ parabolic cs J) (hvi : ¬ cs.IsRightDescent v i) :
    ¬ cs.IsRightDescent (u * v) i := by
  intro hdesc
  obtain ⟨α, hαred, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω, hωred, rfl⟩ := cs.exists_isReduced v
  rw [← cs.wordProd_append] at huv hdesc
  have hcat : cs.IsReduced (α ++ ω) :=
    show ℓ (π (α ++ ω)) = (α ++ ω).length by rw [huv, hαred.eq, hωred.eq, List.length_append]
  obtain ⟨k, hk, hke, -⟩ := exchangeCondition_right cs hcat hdesc
  rw [List.length_append] at hk
  rcases Nat.lt_or_ge k α.length with hkα | hkα
  ·
    rw [List.eraseIdx_append_of_lt_length hkα, cs.wordProd_append, cs.wordProd_append] at hke
    have hmin := hu _ (mul_mem (mul_mem hv hi) (inv_mem hv))
    rw [← mul_assoc, ← mul_assoc, hke, mul_inv_cancel_right, hαred.eq] at hmin
    have := cs.length_wordProd_le (α.eraseIdx k)
    have := List.length_eraseIdx_add_one hkα
    omega
  ·
    rw [List.eraseIdx_append_of_length_le hkα, cs.wordProd_append, cs.wordProd_append,
      mul_assoc] at hke
    have hle := cs.length_wordProd_le (ω.eraseIdx (k - α.length))
    rw [← mul_left_cancel hke, cs.not_isRightDescent_iff.mp hvi, hωred.eq] at hle
    have := List.length_eraseIdx_add_one (by omega : k - α.length < ω.length)
    omega

theorem length_mul_of_isMinimalCosetRep {J : Set B} {u : W} (hu : IsMinimalCosetRep cs J u)
    {v : W} (hv : v ∈ parabolic cs J) : ℓ (u * v) = ℓ u + ℓ v := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ v = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => simp [cs.length_eq_zero_iff.mp hn]
  | succ n ih =>
    obtain ⟨j, hj, hdesc⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hv fun h => by
      simp [h] at hn
    have hlen := cs.isRightDescent_iff.mp hdesc
    have hvj : v * s j ∈ parabolic cs J := mul_mem hv (simple_mem_parabolic cs hj)
    have hIH := ih hvj (by omega)
    have h := cs.not_isRightDescent_iff.mp <|
      not_isRightDescent_mul_of_isMinimalCosetRep_aux cs hu hvj hIH (simple_mem_parabolic cs hj)
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hdesc)
    rw [hIH, ← mul_assoc, cs.simple_mul_simple_cancel_right] at h
    omega

@[simp]
theorem isMinimalCosetRep_iff {J : Set B} {u : W} :
    IsMinimalCosetRep cs J u ↔ ∀ i ∈ J, ¬ cs.IsRightDescent u i := by
  refine ⟨fun hu i hi hdesc => (hu _ (simple_mem_parabolic cs hi)).not_gt ?_, fun hu => ?_⟩
  · rwa [IsRightDescent] at hdesc
  obtain ⟨v₀, hv₀, hmin⟩ := exists_isMinimalCosetRep cs J u
  obtain ⟨m, y, hy, hm, rfl⟩ : ∃ m y, y ∈ parabolic cs J ∧ IsMinimalCosetRep cs J m ∧ u = m * y :=
    ⟨u * v₀, v₀⁻¹, inv_mem hv₀, hmin, (mul_inv_cancel_right u v₀).symm⟩
  rcases eq_or_ne y 1 with rfl | hy₁
  · rwa [mul_one]
  obtain ⟨i, hiJ, hdesc⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hy hy₁
  refine absurd (cs.isRightDescent_iff.mpr ?_) (hu i hiJ)
  rw [mul_assoc, length_mul_of_isMinimalCosetRep cs hm (mul_mem hy (simple_mem_parabolic cs hiJ)),
    length_mul_of_isMinimalCosetRep cs hm hy, ← cs.isRightDescent_iff.mp hdesc, add_assoc]

end F2.CoxParabolic
end

section
namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

theorem simple_mem_parabolic_iff (hinj : Function.Injective cs.simple) {J : Set B} {i : B} :
    s i ∈ parabolic cs J ↔ i ∈ J := by
  refine ⟨fun h => ?_, simple_mem_parabolic cs⟩
  obtain ⟨ω, hred, hωJ, hω⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs h
  have hlen : ω.length = 1 := by
    have h1 : ℓ (π ω) = ω.length := hred.eq
    rw [hω, cs.length_simple] at h1
    omega
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hj : s j = s i := by rw [← cs.wordProd_singleton, hω]
  rw [← hinj hj]
  exact hωJ j (by simp)

theorem reflectionParity_eq_one_iff [DecidableEq W] (v t : W) :
    reflectionParity cs v t = 1 ↔ cs.IsRightInversion v t :=
  ⟨isRightInversion_of_reflectionParity cs, reflectionParity_of_isRightInversion cs⟩

theorem isRightInversion_mul_iff_not (x v t : W) (h : cs.IsRightInversion x (v * t * v⁻¹)) :
    cs.IsRightInversion (x * v) t ↔ ¬ cs.IsRightInversion v t := by
  classical
  rw [← reflectionParity_eq_one_iff, ← reflectionParity_eq_one_iff, reflectionParity_mul,
    (reflectionParity_eq_one_iff cs _ _).mpr h]
  generalize reflectionParity cs v t = a
  revert a
  decide

theorem exists_maxLength [Finite W] (K : Set B) :
    ∃ x ∈ parabolic cs K, ∀ y ∈ parabolic cs K, ℓ y ≤ ℓ x := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ parabolic cs K)) cs.length
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2,
    fun y hy => hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩

theorem isRightInversion_of_maxLength {K : Set B} {x : W} (hx : x ∈ parabolic cs K)
    (hmax : ∀ y ∈ parabolic cs K, ℓ y ≤ ℓ x) {t : W} (ht : cs.IsReflection t)
    (htK : t ∈ parabolic cs K) : cs.IsRightInversion x t :=
  ⟨ht, lt_of_le_of_ne (hmax _ (mul_mem hx htK)) (ht.length_mul_left_ne x)⟩

theorem eq_of_maxLength_of_forall_isRightDescent {K : Set B} {x u : W} (hx : x ∈ parabolic cs K)
    (hmax : ∀ y ∈ parabolic cs K, ℓ y ≤ ℓ x) (hu : u ∈ parabolic cs K)
    (hdesc : ∀ i ∈ K, cs.IsRightDescent u i) : u = x := by
  have hvK : x⁻¹ * u ∈ parabolic cs K := mul_mem (inv_mem hx) hu
  have hxv : x * (x⁻¹ * u) = u := mul_inv_cancel_left x u
  by_contra hne
  have hv1 : x⁻¹ * u ≠ 1 := by
    intro h
    apply hne
    rw [← hxv, h, mul_one]
  obtain ⟨i, hiK, hvi⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hvK hv1
  have hconj : cs.IsRightInversion x ((x⁻¹ * u) * s i * (x⁻¹ * u)⁻¹) :=
    isRightInversion_of_maxLength cs hx hmax ((cs.isReflection_simple i).conj (x⁻¹ * u))
      (mul_mem (mul_mem hvK (simple_mem_parabolic cs hiK)) (inv_mem hvK))
  have h1 := (isRightInversion_mul_iff_not cs x (x⁻¹ * u) (s i) hconj).mp
  rw [hxv] at h1
  exact h1 ((cs.isRightInversion_simple_iff_isRightDescent u i).mpr (hdesc i hiK))
    ((cs.isRightInversion_simple_iff_isRightDescent (x⁻¹ * u) i).mpr hvi)

theorem existsUnique_isRightDescent_of_finite [Finite W] (K : Set B) :
    ∃! u : W, u ∈ parabolic cs K ∧ ∀ i ∈ K, ℓ (u * s i) < ℓ u := by
  obtain ⟨x, hx, hmax⟩ := exists_maxLength cs K
  refine ⟨x, ⟨hx, fun i hi => ?_⟩, fun u hu => eq_of_maxLength_of_forall_isRightDescent cs hx hmax hu.1 hu.2⟩
  exact (cs.isRightInversion_simple_iff_isRightDescent x i).mp
    (isRightInversion_of_maxLength cs hx hmax (cs.isReflection_simple i) (simple_mem_parabolic cs hi))

end F2.CoxParabolic
end

section
namespace F8.Bridge

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_single M i j a b

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M u v

theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) := by
  rw [simpleRoot, simpleRoot, geometricForm_single_single, one_mul, one_mul]

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) := by
  rw [map_mul, Module.End.mul_apply]

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one, Module.End.one_apply]

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v := by
  rw [← geometricRepresentation_mul_apply, inv_mul_cancel, geometricRepresentation_one_apply]

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v := by
  rw [← geometricRepresentation_mul_apply, mul_inv_cancel, geometricRepresentation_one_apply]

theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) := fun u v h => by
  rw [← geometricRepresentation_inv_apply_apply cs w u, h, geometricRepresentation_inv_apply_apply]

theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  rw [geometricRepresentation_mul_apply, geometricRepresentation_simple_simpleRoot, map_neg]

theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 := by
  rw [geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := by
  simp [simpleRoot]

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot] at this

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  ⟨1, i, geometricRepresentation_one_apply cs _⟩

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  intro h
  apply simpleRoot_ne_zero i
  have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
  rwa [geometricRepresentation_inv_apply_apply, map_zero] at this

theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs := by
  obtain ⟨u, i, rfl⟩ := hβ
  exact ⟨w * u, i, geometricRepresentation_mul_apply cs w u _⟩

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F2.CoxGeom.CoxeterSystem.simple_injective cs

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j

theorem finite_index [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  Finite.of_injective cs.simple (simple_injective cs)

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F2.CoxParabolic.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F2.CoxParabolic.simple_mem_parabolic_iff cs (simple_injective cs)

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F2.CoxParabolic.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F2.CoxParabolic.parabolic_univ cs

theorem existsUnique_isLongest [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    ∃! u : W, IsLongest cs K u :=
  F2.CoxParabolic.existsUnique_isRightDescent_of_finite cs K

theorem length_le_of_isLongest_univ [Finite W] (cs : CoxeterSystem M W) {w₀ : W}
    (hw₀ : IsLongest cs Set.univ w₀) (w : W) : cs.length w ≤ cs.length w₀ := by
  obtain ⟨x, hx, hmax⟩ := F2.CoxParabolic.exists_maxLength cs (Set.univ : Set B)
  have hdesc : ∀ i ∈ (Set.univ : Set B), cs.IsRightDescent w₀ i := fun i hi => hw₀.2 i hi
  have hx0 : w₀ = x := F2.CoxParabolic.eq_of_maxLength_of_forall_isRightDescent cs hx hmax hw₀.1 hdesc
  rw [hx0]
  exact hmax w (by rw [F2.CoxParabolic.parabolic_univ]; exact Subgroup.mem_top w)

end F8.Bridge
end

section
namespace F8

section Interfaces

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def DihFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (i j : B), i ≠ j → ∀ (ω : List B), cs.IsReduced ω → cs.wordProd ω ∈ parabolic cs {i, j} →
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length) ∧
  (∀ (i j : B), i ≠ j → ∀ (k : ℕ),
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j))

def TitsFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β))

def PDFacts (M : CoxeterMatrix B) : Prop :=
  ∀ v : B →₀ ℝ, v ≠ 0 → 0 < CoxeterMatrix.geometricForm M v v

def LongestSimpleFacts (cs : CoxeterSystem M W) (w₀ : W) : Prop :=
  ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j

end Interfaces

end F8
end

section
namespace F8.Tits

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

noncomputable def dihCoeff (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * dihCoeff c (n + 1) - dihCoeff c n

theorem dihCoeff_zero (c : ℝ) : dihCoeff c 0 = 0 := rfl

theorem dihCoeff_one (c : ℝ) : dihCoeff c 1 = 1 := rfl

theorem dihCoeff_add_two (c : ℝ) (n : ℕ) :
    dihCoeff c (n + 1 + 1) = 2 * c * dihCoeff c (n + 1) - dihCoeff c n := rfl

theorem dihCoeff_cos_zero (n : ℕ) :
    dihCoeff 1 n = n ∧ dihCoeff 1 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
    rw [dihCoeff_add_two, ih.1, ih.2, Nat.cast_succ]
    ring

theorem dihCoeff_mul_sin (θ : ℝ) (n : ℕ) :
    dihCoeff (cos θ) n * sin θ = sin ((n : ℝ) * θ) ∧
      dihCoeff (cos θ) (n + 1) * sin θ = sin (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have key : sin (((n + 1 + 1 : ℕ) : ℝ) * θ) =
        2 * cos θ * sin (((n + 1 : ℕ) : ℝ) * θ) - sin ((n : ℝ) * θ) := by
      have e1 : (((n + 1 + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ + θ := by push_cast; ring
      have e2 : (((n + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ := by push_cast; ring
      have e3 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
      rw [e1, e2, e3, sin_add, sin_sub]
      ring
    rw [key, dihCoeff_add_two, ← ih.1, ← ih.2]
    ring

theorem dihCoeff_nonneg {m : ℕ} (hm : m ≠ 1) {n : ℕ} (h : m = 0 ∨ n ≤ m) :
    0 ≤ dihCoeff (cos (π / (m : ℝ))) n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [Nat.cast_zero, div_zero, cos_zero]
    rw [(dihCoeff_cos_zero n).1]
    positivity
  · have hn : n ≤ m := h.resolve_left (by omega)
    have hm2' : 2 ≤ m := by omega
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2'
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hθ0 : 0 < π / (m : ℝ) := div_pos pi_pos hmpos
    have hθπ : π / (m : ℝ) < π := by
      rw [div_lt_iff₀ hmpos]
      nlinarith [pi_pos]
    have hsin : 0 < sin (π / (m : ℝ)) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hnθ : (n : ℝ) * (π / (m : ℝ)) ≤ π := by
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
      calc (n : ℝ) * (π / (m : ℝ)) ≤ (m : ℝ) * (π / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hnm hθ0.le
        _ = π := by field_simp
    have hs : 0 ≤ sin ((n : ℝ) * (π / (m : ℝ))) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) hnθ
    have hx := (dihCoeff_mul_sin (π / (m : ℝ)) n).1
    by_contra hneg
    rw [not_le] at hneg
    have : dihCoeff (cos (π / (m : ℝ))) n * sin (π / (m : ℝ)) < 0 := mul_neg_of_neg_of_pos hneg hsin
    linarith

theorem simple_apply_pair_right (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (p • simpleRoot i + q • simpleRoot j) =
      p • simpleRoot i + (2 * cos (π / (M i j : ℝ)) * p - q) • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) j i,
    Bridge.geometricForm_simpleRoot_self (M := M) j, M.symmetric j i]
  simp only [smul_eq_mul]
  module

theorem simple_apply_pair_left (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (p • simpleRoot i + q • simpleRoot j) =
      (2 * cos (π / (M i j : ℝ)) * q - p) • simpleRoot i + q • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j,
    Bridge.geometricForm_simpleRoot_self (M := M) i]
  simp only [smul_eq_mul]
  module

theorem alternatingWord_apply (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (CoxeterSystem.alternatingWord i j k))
        (simpleRoot i) =
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) (k + 1)
        else dihCoeff (cos (π / (M i j : ℝ))) k) • simpleRoot i +
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) k
        else dihCoeff (cos (π / (M i j : ℝ))) (k + 1)) • simpleRoot j := by
  induction k with
  | zero =>
    simp [CoxeterSystem.alternatingWord, dihCoeff_zero, dihCoeff_one]
  | succ k ih =>
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons,
      Bridge.geometricRepresentation_mul_apply, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hk)
      rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_right hk1, ite_eq_right hk1,
        simple_apply_pair_right, dihCoeff_add_two]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, ite_eq_left hk1, ite_eq_left hk1,
        simple_apply_pair_left, dihCoeff_add_two]

theorem isNonneg_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : B →₀ ℝ} (hx : IsNonneg x)
    (hy : IsNonneg y) : IsNonneg (a • x + b • y) := by
  intro l
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

theorem key_lemma (cs : CoxeterSystem M W) (hD : DihFacts cs) :
    ∀ (n : ℕ) (w : W), cs.length w = n → ∀ i : B, cs.length w < cs.length (w * cs.simple i) →
      IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwn i hwi
  by_cases hw1 : w = 1
  · classical
    subst hw1
    rw [Bridge.geometricRepresentation_one_apply]
    intro l
    rw [simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
  have hj' : cs.length (w * cs.simple j) < cs.length w := hj
  have hij : i ≠ j := by
    rintro rfl
    omega
  obtain ⟨y, hyJ, hmin⟩ := F2.CoxParabolic.exists_isMinimalCosetRep cs ({i, j} : Set B) w
  obtain ⟨v, hv⟩ : ∃ v, v = w * y := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = y⁻¹ := ⟨_, rfl⟩
  rw [← hv] at hmin
  have huJ : u ∈ F2.CoxParabolic.parabolic cs ({i, j} : Set B) := by
    rw [hu]; exact inv_mem hyJ
  have hw : w = v * u := by rw [hv, hu, mul_inv_cancel_right]
  have hlen : cs.length w = cs.length v + cs.length u := by
    rw [hw]; exact F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin huJ
  have hvdesc := (F2.CoxParabolic.isMinimalCosetRep_iff cs).1 hmin
  have hnd : ∀ k ∈ ({i, j} : Set B), cs.length v < cs.length (v * cs.simple k) := by
    intro k hk
    have h1 := hvdesc k hk
    have h2 := cs.length_mul_simple_ne v k
    unfold CoxeterSystem.IsRightDescent at h1
    omega
  have hu1 : u ≠ 1 := by
    intro h
    have hwv : w = v := by rw [hw, h, mul_one]
    have := hnd j (by simp)
    rw [← hwv] at this
    omega
  have hulen : 0 < cs.length u := by
    rcases Nat.eq_zero_or_pos (cs.length u) with h | h
    · exact absurd ((cs.length_eq_zero_iff).1 h) hu1
    · exact h
  have hvlt : cs.length v < n := by omega
  have hvi := ih _ hvlt v rfl i (hnd i (by simp))
  have hvj := ih _ hvlt v rfl j (hnd j (by simp))
  have hsi : cs.simple i ∈ F2.CoxParabolic.parabolic cs ({i, j} : Set B) :=
    F2.CoxParabolic.simple_mem_parabolic cs (by simp)
  have hui : cs.length u < cs.length (u * cs.simple i) := by
    have h1 : cs.length (w * cs.simple i) = cs.length v + cs.length (u * cs.simple i) := by
      rw [hw, mul_assoc]
      exact F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin (mul_mem huJ hsi)
    omega
  obtain ⟨ω, hωred, hωu⟩ := cs.exists_isReduced u
  have hωlen : ω.length = cs.length u := by
    rw [hωu]; exact (hωred : cs.length (cs.wordProd ω) = ω.length).symm
  have hωJ : cs.wordProd ω ∈ parabolic cs ({i, j} : Set B) := by rw [← hωu]; exact huJ
  rcases hD.1 i j hij ω hωred hωJ with hω | hω
  ·
    have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (ω.length + 1)) := by
      unfold CoxeterSystem.IsReduced
      rw [CoxeterSystem.length_alternatingWord, CoxeterSystem.alternatingWord_succ, ← hω,
        cs.wordProd_concat, ← hωu]
      rcases cs.length_mul_simple u i with h | h <;> omega
    have hM := (hD.2 j i hij.symm (ω.length + 1)).1 hred
    rw [M.symmetric j i] at hM
    have hoff : M i j ≠ 1 := M.off_diagonal i j hij
    have hx0 : 0 ≤ dihCoeff (cos (π / (M i j : ℝ))) ω.length :=
      dihCoeff_nonneg hoff (hM.imp id (fun h => by omega))
    have hx1 : 0 ≤ dihCoeff (cos (π / (M i j : ℝ))) (ω.length + 1) :=
      dihCoeff_nonneg hoff hM
    have hσu := alternatingWord_apply cs i j ω.length
    rw [← hω, ← hωu] at hσu
    rw [hw, Bridge.geometricRepresentation_mul_apply, hσu, map_add, map_smul, map_smul]
    apply isNonneg_add_smul _ _ hvi hvj
    · split_ifs <;> assumption
    · split_ifs <;> assumption
  ·
    exfalso
    obtain ⟨k', hk'⟩ : ∃ k', ω.length = k' + 1 := ⟨ω.length - 1, by omega⟩
    rw [hk', CoxeterSystem.alternatingWord_succ] at hω
    have hus : u * cs.simple i = cs.wordProd (CoxeterSystem.alternatingWord i j k') := by
      rw [hωu, hω, cs.wordProd_concat, cs.simple_mul_simple_cancel_right]
    have h3 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k')
    rw [CoxeterSystem.length_alternatingWord, ← hus] at h3
    omega

theorem titsFacts' (cs : CoxeterSystem M W) (hD : DihFacts cs) : TitsFacts cs := by
  have h1 : ∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
      IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
    fun w i h => key_lemma cs hD _ w rfl i h
  have h2 : ∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
      IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
    intro w i h
    have h' : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [cs.simple_mul_simple_cancel_right]; exact h
    have hn := h1 _ _ h'
    rw [Bridge.geometricRepresentation_mul_simple_simpleRoot] at hn
    intro l
    have hl := hn l
    rw [Finsupp.neg_apply] at hl
    linarith
  refine ⟨h1, h2, ?_⟩
  rintro β ⟨w, i, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases cs.length_mul_simple w i with h | h
    · exact Or.inl (h1 w i (by omega))
    · exact Or.inr (h2 w i (by omega))
  · rintro ⟨hn, hp⟩
    apply Bridge.root_ne_zero cs ⟨w, i, rfl⟩
    ext l
    rw [Finsupp.zero_apply]
    exact le_antisymm (hp l) (hn l)

theorem neg_mem_roots_iff' (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs := by
  constructor
  · rintro ⟨w, i, h⟩
    exact ⟨w * cs.simple i, i, by rw [Bridge.geometricRepresentation_mul_simple_simpleRoot, h, neg_neg]⟩
  · rintro ⟨w, i, h⟩
    exact ⟨w * cs.simple i, i, by rw [Bridge.geometricRepresentation_mul_simple_simpleRoot, h]⟩

end F8.Tits
end

section
namespace F8.PF

variable {n : Type*} [Fintype n]

def qf (N : Matrix n n ℝ) (x : n → ℝ) : ℝ := ∑ i, ∑ j, x i * N i j * x j

def nsq (x : n → ℝ) : ℝ := ∑ i, x i ^ 2

lemma nsq_nonneg (x : n → ℝ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma eq_zero_of_nsq_eq_zero {x : n → ℝ} (h : nsq x = 0) : x = 0 := by
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 h i
    (Finset.mem_univ i)
  exact (pow_eq_zero_iff two_ne_zero).1 h'

lemma nsq_pos {x : n → ℝ} (h : x ≠ 0) : 0 < nsq x :=
  lt_of_le_of_ne (nsq_nonneg x) (fun h' => h (eq_zero_of_nsq_eq_zero h'.symm))

lemma qf_smul (N : Matrix n n ℝ) (t : ℝ) (x : n → ℝ) : qf N (t • x) = t ^ 2 * qf N x := by
  simp only [qf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma nsq_smul (t : ℝ) (x : n → ℝ) : nsq (t • x) = t ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nsq_abs (x : n → ℝ) : nsq (fun i => |x i|) = nsq x := by
  simp only [nsq, sq_abs]

lemma mulVec_apply' (N : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    N.mulVec x i = ∑ j, N i j * x j := rfl

lemma sum_mul_mulVec (N : Matrix n n ℝ) (x : n → ℝ) : ∑ i, x i * N.mulVec x i = qf N x := by
  simp only [mulVec_apply', qf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma qf_of_eigen (N : Matrix n n ℝ) {lam : ℝ} {x : n → ℝ} (h : N.mulVec x = lam • x) :
    qf N x = lam * nsq x := by
  rw [← sum_mul_mulVec, h]
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma abs_qf_le_qf_abs (N : Matrix n n ℝ) (hnn : ∀ i j, 0 ≤ N i j) (x : n → ℝ) :
    |qf N x| ≤ qf N (fun i => |x i|) := by
  unfold qf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j)]

lemma qf_le_qf_abs (N : Matrix n n ℝ) (hnn : ∀ i j, 0 ≤ N i j) (x : n → ℝ) :
    qf N x ≤ qf N (fun i => |x i|) :=
  (le_abs_self _).trans (abs_qf_le_qf_abs N hnn x)

lemma exists_max [Nonempty n] (N : Matrix n n ℝ) :
    ∃ z : n → ℝ, nsq z = 1 ∧ ∀ y, nsq y = 1 → qf N y ≤ qf N z := by
  classical
  have hcont_nsq : Continuous (fun x : n → ℝ => nsq x) := by
    unfold nsq
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hcont_q : Continuous (fun x : n → ℝ => qf N x) := by
    unfold qf
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  have hclosed : IsClosed {x : n → ℝ | nsq x = 1} := isClosed_eq hcont_nsq continuous_const
  have hsub : {x : n → ℝ | nsq x = 1} ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
    intro x hx i _
    have hle : x i ^ 2 ≤ nsq x :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hx1 : nsq x = 1 := hx
    rw [hx1] at hle
    constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]
  have hcpt : IsCompact {x : n → ℝ | nsq x = 1} :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hne : ({x : n → ℝ | nsq x = 1}).Nonempty := by
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
    show nsq _ = 1
    simp [nsq]
  obtain ⟨z, hz, hmax⟩ := hcpt.exists_isMaxOn hne hcont_q.continuousOn
  exact ⟨z, hz, fun y hy => (isMaxOn_iff.1 hmax) y hy⟩

lemma qf_le_of_max (N : Matrix n n ℝ) {μ : ℝ} (hmax : ∀ y, nsq y = 1 → qf N y ≤ μ)
    (x : n → ℝ) : qf N x ≤ μ * nsq x := by
  by_cases hx : x = 0
  · subst hx
    simp [qf, nsq]
  · have hs := nsq_pos hx
    have ht2 : (Real.sqrt (nsq x))⁻¹ ^ 2 * nsq x = 1 := by
      rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
    have h1 := hmax ((Real.sqrt (nsq x))⁻¹ • x) (by rw [nsq_smul, ht2])
    rw [qf_smul] at h1
    have h2 : (Real.sqrt (nsq x))⁻¹ ^ 2 * qf N x * nsq x ≤ μ * nsq x :=
      mul_le_mul_of_nonneg_right h1 hs.le
    calc qf N x = (Real.sqrt (nsq x))⁻¹ ^ 2 * nsq x * qf N x := by rw [ht2, one_mul]
      _ = (Real.sqrt (nsq x))⁻¹ ^ 2 * qf N x * nsq x := by ring
      _ ≤ μ * nsq x := h2

lemma qf_add_smul (N : Matrix n n ℝ) (hsymm : N.IsSymm) (x y : n → ℝ) (t : ℝ) :
    qf N (x + t • y) = qf N x + t * (2 * ∑ i, y i * N.mulVec x i) + t ^ 2 * qf N y := by
  have hc : ∑ i, ∑ j, x i * N i j * y j = ∑ i, ∑ j, y i * N i j * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm.apply i j]
    ring
  have hm : ∑ i, y i * N.mulVec x i = ∑ i, ∑ j, y i * N i j * x j := by
    simp only [mulVec_apply', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he : qf N (x + t • y) = qf N x + t * (∑ i, ∑ j, x i * N i j * y j)
      + t * (∑ i, ∑ j, y i * N i j * x j) + t ^ 2 * qf N y := by
    simp only [qf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he, hm, hc]
  ring

lemma nsq_add_smul (x y : n → ℝ) (t : ℝ) :
    nsq (x + t • y) = nsq x + t * (2 * ∑ i, y i * x i) + t ^ 2 * nsq y := by
  simp only [nsq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma eq_zero_of_quad {a c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ t * (2 * a) + t ^ 2 * c) :
    a = 0 := by
  have hc1 : c + 1 ≠ 0 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -a / (c + 1) := ⟨_, rfl⟩
  have htc : t * (c + 1) = -a := by rw [ht]; exact div_mul_cancel₀ _ hc1
  have ha : a = -(t * (c + 1)) := by rw [htc, neg_neg]
  have h1 := h t
  rw [ha] at h1
  have h2 : t ^ 2 * (c + 2) ≤ 0 := by nlinarith
  have h3 : t ^ 2 ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < t ^ 2 := lt_of_not_ge hpos
    have : 0 < t ^ 2 * (c + 2) := mul_pos hpos' (by linarith)
    linarith
  have h4 : t = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
  rw [ha, h4, zero_mul, neg_zero]

lemma mulVec_eq_of_qf_eq (N : Matrix n n ℝ) (hsymm : N.IsSymm) {μ : ℝ}
    (hG : ∀ y, qf N y ≤ μ * nsq y) {x : n → ℝ} (hx : qf N x = μ * nsq x) :
    N.mulVec x = μ • x := by
  obtain ⟨r, hr⟩ : ∃ r : n → ℝ, r = μ • x - N.mulVec x := ⟨_, rfl⟩
  have hdot : μ * ∑ i, r i * x i - ∑ i, r i * N.mulVec x i = nsq r := by
    simp only [nsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri : r i = μ * x i - N.mulVec x i := by
      rw [hr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hri]
    ring
  have key : ∀ t : ℝ, 0 ≤ t * (2 * nsq r) + t ^ 2 * (μ * nsq r - qf N r) := by
    intro t
    have h1 := hG (x + t • r)
    rw [qf_add_smul N hsymm, nsq_add_smul] at h1
    have e : t * (2 * nsq r) + t ^ 2 * (μ * nsq r - qf N r)
        = μ * (nsq x + t * (2 * ∑ i, r i * x i) + t ^ 2 * nsq r)
          - (qf N x + t * (2 * ∑ i, r i * N.mulVec x i) + t ^ 2 * qf N r) := by
      linear_combination (-2 * t) * hdot + hx
    rw [e]
    linarith
  have hr0 : nsq r = 0 := eq_zero_of_quad (by linarith [hG r]) key
  have hr0' := eq_zero_of_nsq_eq_zero hr0
  rw [hr] at hr0'
  exact (sub_eq_zero.1 hr0').symm

lemma pos_of_eigen (N : Matrix n n ℝ) (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j)
    (hirr : (supportGraph N).Connected) {μ : ℝ} {x : n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0)
    (hev : N.mulVec x = μ • x) : ∀ i, 0 < x i := by
  have hprop : ∀ i j, (supportGraph N).Adj i j → x i = 0 → x j = 0 := by
    intro i j hadj hi
    have hsum : ∑ k, N i k * x k = 0 := by
      have h := congrFun hev i
      rw [mulVec_apply', Pi.smul_apply, smul_eq_mul, hi, mul_zero] at h
      exact h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hnn i k) (hx0 k))).1 hsum j (Finset.mem_univ j)
    have hadj' : i ≠ j ∧ (N i j ≠ 0 ∨ N j i ≠ 0) := hadj
    have hNij : N i j ≠ 0 := by
      rcases hadj'.2 with h | h
      · exact h
      · rwa [hsymm.apply i j] at h
    exact (mul_eq_zero.1 hall).resolve_left hNij
  have hwalk : ∀ {i j : n} (p : (supportGraph N).Walk i j), x i = 0 → x j = 0 := by
    intro i j p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hi => ih (hprop _ _ h hi)
  intro i
  rcases (hx0 i).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hx
    funext j
    obtain ⟨p⟩ := hirr.preconnected i j
    exact hwalk p h.symm

theorem perronFrobenius_symm' [Nonempty n] (N : Matrix n n ℝ)
    (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j) (hirr : (supportGraph N).Connected) :
    ∃ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
      (∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ) ∧
      ∀ u : n → ℝ, N.mulVec u = μ • u → ∃ c : ℝ, u = c • v := by
  obtain ⟨z, hz1, hzmax⟩ := exists_max N
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = qf N z := ⟨_, rfl⟩
  have hG : ∀ y, qf N y ≤ μ * nsq y := qf_le_of_max N (fun y hy => by rw [hμ]; exact hzmax y hy)
  obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v = fun i => |z i| := ⟨_, rfl⟩
  have hv1 : nsq v = 1 := by rw [hv, nsq_abs, hz1]
  have hqv : qf N v = μ * nsq v := by
    apply le_antisymm (hG v)
    rw [hv1, mul_one, hμ, hv]
    exact qf_le_qf_abs N hnn z
  have hev : N.mulVec v = μ • v := mulVec_eq_of_qf_eq N hsymm hG hqv
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hv1
    simp [nsq] at hv1
  have hvpos : ∀ i, 0 < v i :=
    pos_of_eigen N hsymm hnn hirr (fun i => by rw [hv]; exact abs_nonneg (z i)) hv0 hev
  refine ⟨μ, v, hvpos, hev, ?_, ?_⟩
  · intro lam u hu hlu
    have h2 : |lam| * nsq u ≤ μ * nsq u := by
      calc |lam| * nsq u = |qf N u| := by
            rw [qf_of_eigen N hlu, abs_mul, abs_of_nonneg (nsq_nonneg u)]
        _ ≤ qf N (fun i => |u i|) := abs_qf_le_qf_abs N hnn u
        _ ≤ μ * nsq (fun i => |u i|) := hG _
        _ = μ * nsq u := by rw [nsq_abs]
    exact le_of_mul_le_mul_right h2 (nsq_pos hu)
  · intro u hu
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨u i₀ / v i₀, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w : n → ℝ, w = u - (u i₀ / v i₀) • v := ⟨_, rfl⟩
    have hwev : N.mulVec w = μ • w := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hev]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hwi : w i₀ = 0 := by
      rw [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hvpos i₀).ne',
        sub_self]
    by_contra hne
    have hw0 : w ≠ 0 := by
      intro h
      rw [hw] at h
      exact hne (sub_eq_zero.1 h)
    have hqw : qf N w = μ * nsq w := qf_of_eigen N hwev
    have hqaw : qf N (fun i => |w i|) = μ * nsq (fun i => |w i|) := by
      apply le_antisymm (hG _)
      rw [nsq_abs, ← hqw]
      exact qf_le_qf_abs N hnn w
    have hevaw := mulVec_eq_of_qf_eq N hsymm hG hqaw
    have haw0 : (fun i => |w i|) ≠ 0 := by
      intro h
      apply hw0
      funext i
      have hi := congrFun h i
      simpa using hi
    have hpos := pos_of_eigen N hsymm hnn hirr (fun i => abs_nonneg (w i)) haw0 hevaw i₀
    simp [hwi] at hpos

end F8.PF
end

section
namespace F8.Dih.Port

open _root_.CoxeterSystem F2.CoxParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

private theorem eq_alternatingWord_aux :
    ∀ (n : ℕ) (i i' : B) (ω : List B), ω.length = n → (∀ j ∈ ω, j = i ∨ j = i') →
      ω.IsChain (· ≠ ·) → (∀ j ∈ ω.getLast?, j = i') → ω = alternatingWord i i' n := by
  intro n
  induction n with
  | zero =>
      intro i i' ω hlen _ _ _
      rw [List.length_eq_zero_iff] at hlen
      simp [hlen, alternatingWord]
  | succ n ih =>
      intro i i' ω hlen hmem hchain hlast
      obtain rfl | ⟨σ, a, rfl⟩ := List.eq_nil_or_concat' ω
      · simp at hlen
      have ha : i' = a := (hlast a (by simp)).symm
      subst ha
      have hσlen : σ.length = n := by simpa using hlen
      obtain ⟨hσchain, -, hjoin⟩ := List.isChain_append.mp hchain
      have hσ : σ = alternatingWord i' i n := by
        refine ih i' i σ hσlen (fun j hj => (hmem j (by simp [hj])).symm) hσchain ?_
        intro j hj
        have hjne : j ≠ i' := hjoin j hj i' (by simp)
        have hjmem : j ∈ σ := List.mem_of_mem_getLast? hj
        exact (hmem j (by simp [hjmem])).resolve_right hjne
      rw [alternatingWord_succ, hσ]
      simp

theorem eq_alternatingWord_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·))
    (hlast : ∀ j ∈ ω.getLast?, j = i') : ω = alternatingWord i i' ω.length :=
  eq_alternatingWord_aux ω.length i i' ω rfl hmem hchain hlast

theorem eq_alternatingWord_or_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·)) :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length := by
  rcases hgl : ω.getLast? with - | a
  · have hnil : ω = [] := List.getLast?_eq_none_iff.mp hgl
    subst hnil
    exact Or.inl (by simp [alternatingWord])
  · have hamem : a ∈ ω.getLast? := by simp [hgl]
    have hlast : ∀ j ∈ ω.getLast?, j = a := by
      intro j hj
      rw [hgl, Option.mem_some_iff] at hj
      exact hj.symm
    rcases hmem a (List.mem_of_mem_getLast? hamem) with rfl | rfl
    · exact Or.inr (eq_alternatingWord_of_forall_mem_pair (fun j hj => (hmem j hj).symm) hchain
        hlast)
    · exact Or.inl (eq_alternatingWord_of_forall_mem_pair hmem hchain hlast)

theorem eq_alternatingWord_or_of_isReduced {i i' : B} {ω : List B} (hω : cs.IsReduced ω)
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length :=
  eq_alternatingWord_or_of_forall_mem_pair hmem (F2.CoxParabolic.IsReduced.isChain_ne hω)

end F8.Dih.Port
end

section
namespace F8.Dih

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_alternatingWord {i j a : B} :
    ∀ {k : ℕ}, a ∈ CoxeterSystem.alternatingWord i j k → a = i ∨ a = j := by
  intro k
  induction k generalizing i j with
  | zero => intro h; simp [CoxeterSystem.alternatingWord] at h
  | succ k ih =>
    intro h
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h
    rcases h with h | h
    · exact (ih h).symm
    · exact Or.inr h

theorem length_wordProd_mod_two (cs : CoxeterSystem M W) (ω : List B) :
    cs.length (cs.wordProd ω) % 2 = ω.length % 2 := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons, cs.length_mul_mod_two, cs.length_simple, List.length_cons]
    omega

theorem simple_mul_simple_inv (cs : CoxeterSystem M W) (i j : B) :
    (cs.simple i * cs.simple j)⁻¹ = cs.simple j * cs.simple i := by
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]

theorem pow_eq_one_of_wordProd_alternatingWord_eq (cs : CoxeterSystem M W) (i j : B) {k l : ℕ}
    (hpar : k % 2 = l % 2) (hlt : l < k)
    (h : cs.wordProd (CoxeterSystem.alternatingWord i j k) =
      cs.wordProd (CoxeterSystem.alternatingWord i j l)) :
    (cs.simple i * cs.simple j) ^ (k / 2 - l / 2) = 1 := by
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow] at h
  have hev : Even k ↔ Even l := by
    simp only [Nat.even_iff]
    omega
  have hε : (if Even k then (1 : W) else cs.simple j) = (if Even l then 1 else cs.simple j) := by
    simp only [hev]
  rw [hε] at h
  have h' := mul_left_cancel h
  have hkl : k / 2 = l / 2 + (k / 2 - l / 2) := by omega
  rw [hkl, pow_add] at h'
  exact mul_eq_left.mp h'

theorem pow_eq_one_of_wordProd_alternatingWord_eq_swap (cs : CoxeterSystem M W) (i j : B)
    {k l : ℕ} (hpar : k % 2 = l % 2)
    (h : cs.wordProd (CoxeterSystem.alternatingWord i j k) =
      cs.wordProd (CoxeterSystem.alternatingWord j i l)) :
    (cs.simple i * cs.simple j) ^ ((k + l) / 2) = 1 := by
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow,
    ← simple_mul_simple_inv cs i j, inv_pow] at h
  rcases Nat.even_or_odd k with hk | hk
  · have hl : Even l := by
      rw [Nat.even_iff] at hk ⊢
      omega
    simp only [hk, hl, ↓reduceIte, one_mul] at h
    have hkl : (k + l) / 2 = k / 2 + l / 2 := by
      rw [Nat.even_iff] at hk hl
      omega
    rw [hkl, pow_add, h, inv_mul_cancel]
  · have hl : ¬ Even l := by
      rw [Nat.not_even_iff_odd]
      rw [Nat.odd_iff] at hk ⊢
      omega
    have hk' : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    simp only [hk', hl, ↓reduceIte] at h
    have hkl : (k + l) / 2 = k / 2 + l / 2 + 1 := by
      rw [Nat.odd_iff] at hk
      rw [Nat.not_even_iff_odd, Nat.odd_iff] at hl
      omega
    calc (cs.simple i * cs.simple j) ^ ((k + l) / 2)
        = cs.simple i * (cs.simple j * (cs.simple i * cs.simple j) ^ (k / 2)) *
            (cs.simple i * cs.simple j) ^ (l / 2) := by
          rw [hkl, pow_succ', pow_add]
          simp only [mul_assoc]
      _ = cs.simple i * (cs.simple i * ((cs.simple i * cs.simple j) ^ (l / 2))⁻¹) *
            (cs.simple i * cs.simple j) ^ (l / 2) := by rw [h]
      _ = 1 := by rw [cs.simple_mul_simple_cancel_left, inv_mul_cancel]

theorem rotation_pow_ne_one (cs : CoxeterSystem M W) (i j : B) {n : ℕ} (hn : 0 < n)
    (hm : M i j = 0 ∨ n < M i j) : (cs.simple i * cs.simple j) ^ n ≠ 1 := by
  intro h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [Bridge.orderOf_simple_mul_simple] at hd
  rcases hm with h0 | hlt
  · rw [h0, zero_dvd_iff] at hd
    omega
  · have := Nat.le_of_dvd hn hd
    omega

theorem isReduced_alternatingWord_of (cs : CoxeterSystem M W) {i j : B} (_hij : i ≠ j) (k : ℕ)
    (hk : M i j = 0 ∨ k ≤ M i j) : cs.IsReduced (CoxeterSystem.alternatingWord i j k) := by
  by_contra hred
  obtain ⟨σ, hsub, hσred, hσprod⟩ :=
    F2.CoxParabolic.exists_isReduced_sublist cs (CoxeterSystem.alternatingWord i j k)
  have hmem : ∀ a ∈ σ, a = i ∨ a = j := fun a ha => mem_alternatingWord (hsub.subset ha)
  have hlt : σ.length < k := by
    have h1 := hσred.eq
    have h2 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k)
    rw [CoxeterSystem.length_alternatingWord] at h2
    have h3 : cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j k)) ≠ k := by
      intro h
      apply hred
      rw [CoxeterSystem.IsReduced, CoxeterSystem.length_alternatingWord]
      exact h
    rw [hσprod] at h1
    omega
  have hpar : k % 2 = σ.length % 2 := by
    have h := length_wordProd_mod_two cs (CoxeterSystem.alternatingWord i j k)
    rw [CoxeterSystem.length_alternatingWord, ← hσprod, hσred.eq] at h
    omega
  have hne : ∀ n : ℕ, 0 < n → n < k → (cs.simple i * cs.simple j) ^ n ≠ 1 := by
    intro n hn hnk
    refine rotation_pow_ne_one cs i j hn ?_
    rcases hk with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (by omega)
  rcases Port.eq_alternatingWord_or_of_isReduced cs hσred hmem with hσ | hσ
  · have h := pow_eq_one_of_wordProd_alternatingWord_eq cs i j hpar hlt
      (hσprod.symm.trans (congrArg cs.wordProd hσ))
    exact hne _ (by omega) (by omega) h
  · have h := pow_eq_one_of_wordProd_alternatingWord_eq_swap cs i j hpar
      (hσprod.symm.trans (congrArg cs.wordProd hσ))
    exact hne _ (by omega) (by omega) h

theorem reducedWord_eq_alternatingWord' (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    {ω : List B} (hω : cs.IsReduced ω) (hW : cs.wordProd ω ∈ parabolic cs {i, j}) :
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length := by
  have hmem : ∀ a ∈ ω, a = i ∨ a = j := by
    intro a ha
    have h1 := F2.CoxParabolic.simple_mem_parabolic_of_isReduced cs ω hω hW a ha
    have h2 : a ∈ ({i, j} : Set B) := (Bridge.simple_mem_parabolic_iff cs).mp h1
    simpa using h2
  exact Port.eq_alternatingWord_or_of_isReduced cs hω hmem

theorem isReduced_alternatingWord_iff' (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (k : ℕ) :
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j) := by
  refine ⟨fun hred => ?_, isReduced_alternatingWord_of cs hij k⟩
  by_cases hM : M i j = 0
  · exact Or.inl hM
  · refine Or.inr (Nat.le_of_not_lt fun hk => ?_)
    exact cs.not_isReduced_alternatingWord i j hM hk hred

end F8.Dih
end

section
namespace F8.CH

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

theorem form_nonpos_of_isNonpos {v x : B →₀ ℝ} (hv : IsNonpos v) (hx : x ∈ closedChamber M) :
    CoxeterMatrix.geometricForm M v x ≤ 0 := by
  rw [form_eq_sum]
  refine Finset.sum_nonpos fun k _ => ?_
  have h1 := hv k
  have h2 := hx k
  nlinarith

theorem eq_zero_of_form_simpleRoot_eq_zero (hPD : PDFacts M) {x : B →₀ ℝ}
    (hx : ∀ j, CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) : x = 0 := by
  by_contra hne
  have hpos := hPD x hne
  rw [form_eq_sum] at hpos
  simp only [hx, mul_zero, Finset.sum_const_zero] at hpos
  exact lt_irrefl _ hpos

theorem simple_apply_of_form_eq_zero (cs : CoxeterSystem M W) {i : B} {x : B →₀ ℝ}
    (h : CoxeterMatrix.geometricForm M (simpleRoot i) x = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) x = x := by
  rw [Bridge.geometricRepresentation_simple_apply, h, mul_zero, zero_smul, sub_zero]

theorem steinberg (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    ∀ (n : ℕ) (w : W), cs.length w = n → ∀ {x : B →₀ ℝ}, x ∈ closedChamber M →
      CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M →
      CoxeterSystem.geometricRepresentation cs w x = x ∧ w ∈ parabolic cs (wallIndices M x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn x hx hwx
  by_cases hw1 : w = 1
  · subst hw1
    exact ⟨Bridge.geometricRepresentation_one_apply cs x, Subgroup.one_mem _⟩
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  have hneg : IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
    hT.2.1 w i hi
  have h0 : CoxeterMatrix.geometricForm M (simpleRoot i) x = 0 := by
    have h1 := hx i
    have h2 : CoxeterMatrix.geometricForm M (simpleRoot i) x ≤ 0 := by
      rw [← Bridge.geometricForm_geometricRepresentation cs w (simpleRoot i) x]
      exact form_nonpos_of_isNonpos hneg hwx
    exact le_antisymm h2 h1
  have hfix : CoxeterSystem.geometricRepresentation cs (cs.simple i) x = x :=
    simple_apply_of_form_eq_zero cs h0
  have hw' : CoxeterSystem.geometricRepresentation cs (w * cs.simple i) x =
      CoxeterSystem.geometricRepresentation cs w x := by
    rw [Bridge.geometricRepresentation_mul_apply, hfix]
  have hlt : cs.length (w * cs.simple i) < n := by
    rw [← hn]
    exact hi
  have hwx' : CoxeterSystem.geometricRepresentation cs (w * cs.simple i) x ∈ closedChamber M := by
    rw [hw']
    exact hwx
  obtain ⟨h1, h2⟩ := ih _ hlt (w * cs.simple i) rfl hx hwx'
  refine ⟨by rw [← hw']; exact h1, ?_⟩
  have hw : w = w * cs.simple i * cs.simple i := (cs.simple_mul_simple_cancel_right i).symm
  rw [hw]
  exact Subgroup.mul_mem _ h2 (Bridge.simple_mem_parabolic cs h0)

theorem isLongest_inv [Finite W] (cs : CoxeterSystem M W) {w₀ : W}
    (hw₀ : IsLongest cs Set.univ w₀) : IsLongest cs Set.univ w₀⁻¹ := by
  refine ⟨?_, fun s _ => ?_⟩
  · rw [Bridge.parabolic_univ]
    exact Subgroup.mem_top _
  · have h1 := Bridge.length_le_of_isLongest_univ cs hw₀ (w₀⁻¹ * cs.simple s)
    have h2 := cs.length_mul_simple_ne w₀⁻¹ s
    rw [cs.length_inv] at h2 ⊢
    omega

theorem eq_one_of_mem_openChamber' [Finite W] (cs : CoxeterSystem M W) (hT : TitsFacts cs)
    {x : B →₀ ℝ} {w : W} (hx : x ∈ openChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ openChamber M) : w = 1 := by
  have hxc : x ∈ closedChamber M := fun i => le_of_lt (hx i)
  have hwxc : CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M :=
    fun i => le_of_lt (hwx i)
  have hmem := (steinberg cs hT _ w rfl hxc hwxc).2
  have hJ : wallIndices M x = ∅ := by
    ext i
    simp only [wallIndices, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact (hx i).ne'
  rw [hJ, Bridge.parabolic_empty] at hmem
  exact Subgroup.mem_bot.1 hmem

theorem longest_openChamber' [Finite W] (cs : CoxeterSystem M W)
    (hL : ∀ u : W, IsLongest cs Set.univ u → LongestSimpleFacts cs u) (w₀ : W)
    (hw₀ : IsLongest cs Set.univ w₀) :
    (fun x => CoxeterSystem.geometricRepresentation cs w₀ x) '' openChamber M =
      {y | -y ∈ openChamber M} := by
  have hL0 := hL w₀ hw₀
  have hL1 := hL w₀⁻¹ (isLongest_inv cs hw₀)
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    obtain ⟨j, hj⟩ := hL1 i
    have h : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w₀ x) =
          -CoxeterMatrix.geometricForm M (simpleRoot j) x := by
      rw [← Bridge.geometricForm_geometricRepresentation cs w₀⁻¹ (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w₀ x),
        Bridge.geometricRepresentation_inv_apply_apply, hj, map_neg, LinearMap.neg_apply]
    rw [map_neg, h, neg_neg]
    exact hx j
  · intro hy
    refine ⟨CoxeterSystem.geometricRepresentation cs w₀⁻¹ y, fun i => ?_,
      Bridge.geometricRepresentation_apply_inv_apply cs w₀ y⟩
    obtain ⟨j, hj⟩ := hL0 i
    rw [← Bridge.geometricForm_geometricRepresentation cs w₀ (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w₀⁻¹ y),
      Bridge.geometricRepresentation_apply_inv_apply, hj, map_neg, LinearMap.neg_apply]
    have h := hy j
    rw [map_neg] at h
    exact h

end F8.CH
end

section
namespace F8.PD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

theorem gram_of_eq_zero {k l : B} (h : M k l = 0) : -cos (π / M k l) = -1 := by
  rw [h, Nat.cast_zero, div_zero, cos_zero]

theorem gram_diag (k : B) : -cos (π / M k k) = 1 := by
  rw [M.diagonal, Nat.cast_one, div_one, cos_pi, neg_neg]

theorem geometricForm_sum_sum (S : Finset B) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) =
      ∑ k ∈ S, ∑ l ∈ S, -cos (π / M k l) := by
  simp only [map_sum, LinearMap.sum_apply, Bridge.geometricForm_simpleRoot_simpleRoot]
  exact Finset.sum_comm

theorem sum_simpleRoot_ne_zero {S : Finset B} {k : B} (hk : k ∈ S) :
    (∑ l ∈ S, simpleRoot l) ≠ 0 := by
  classical
  intro h
  have h' := congrArg (fun v : B →₀ ℝ => v k) h
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply, simpleRoot,
    Finsupp.single_apply] at h'
  simp [hk] at h'

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 := by
  rw [coxeterGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hkl, h | h⟩
    · exact ⟨hkl, h⟩
    · exact ⟨hkl, by rwa [M.symmetric]⟩
  · rintro ⟨hkl, h⟩
    exact ⟨hkl, Or.inl h⟩

section InvForm

theorem bilin_expand [Fintype B] (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (v y : B →₀ ℝ) :
    β v y = ∑ a : B, v a * β (simpleRoot a) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

variable [Fintype W] [Fintype B]

noncomputable def invForm (cs : CoxeterSystem M W) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  ∑ w : W, ∑ k : B, (LinearMap.mul ℝ ℝ).compl₁₂
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))

theorem invForm_apply (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = ∑ w : W, ∑ k : B,
      CoxeterSystem.geometricRepresentation cs w u k *
        CoxeterSystem.geometricRepresentation cs w v k := by
  simp only [invForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply]

theorem invForm_comm (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = invForm cs v u := by
  rw [invForm_apply, invForm_apply]
  simp_rw [mul_comm]

theorem invForm_self_pos (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < invForm cs v v := by
  rw [invForm_apply]
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Finsupp.ext h)
  have hterm : ∀ (w : W) (a : B), 0 ≤ CoxeterSystem.geometricRepresentation cs w v a *
      CoxeterSystem.geometricRepresentation cs w v a := fun _ _ => mul_self_nonneg _
  calc (0 : ℝ) < v k * v k := mul_self_pos.mpr hk
    _ = CoxeterSystem.geometricRepresentation cs 1 v k *
          CoxeterSystem.geometricRepresentation cs 1 v k := by
        rw [Bridge.geometricRepresentation_one_apply]
    _ ≤ ∑ a : B, CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a :=
        Finset.single_le_sum (f := fun a => CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a) (fun a _ => hterm 1 a)
          (Finset.mem_univ k)
    _ ≤ ∑ w : W, ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a :=
        Finset.single_le_sum (f := fun w => ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a)
          (fun w _ => Finset.sum_nonneg fun a _ => hterm w a) (Finset.mem_univ 1)

theorem invForm_invariant (cs : CoxeterSystem M W) (g : W) (u v : B →₀ ℝ) :
    invForm cs (CoxeterSystem.geometricRepresentation cs g u)
        (CoxeterSystem.geometricRepresentation cs g v) = invForm cs u v := by
  rw [invForm_apply, invForm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => ?_
  simp only [Equiv.coe_mulRight, Bridge.geometricRepresentation_mul_apply]

end InvForm

theorem psd_radical {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, φ x y = φ y x) (hpsd : ∀ x, 0 ≤ φ x x) {u : V} (hu : φ u u = 0) (y : V) :
    φ u y = 0 := by
  have h : ∀ t : ℝ, 0 ≤ φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
    intro t
    have hexp : φ (u + t • y) (u + t • y) = φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm y u]
      ring
    rw [← hexp]
    exact hpsd _
  have hd := discrim_le_zero h
  rw [discrim, hu, mul_zero, sub_zero] at hd
  have h2 : (2 * φ u y) ^ 2 = 0 := le_antisymm hd (sq_nonneg _)
  have h3 : 2 * φ u y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  linarith

section Minimise

noncomputable def coordEquiv [Finite B] : (B → ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm

variable [Fintype B]

theorem continuous_quad (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) :
    Continuous fun x : B → ℝ => β (coordEquiv x) (coordEquiv x) := by
  have h : (fun x : B → ℝ => β (coordEquiv x) (coordEquiv x)) =
      fun x => ∑ a : B, x a * ((β (simpleRoot a)).comp (coordEquiv (B := B)).toLinearMap) x := by
    funext x
    rw [bilin_expand β]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun a _ => (continuous_apply a).mul ?_
  change Continuous fun x : B → ℝ => β (simpleRoot a) (coordEquiv x)
  have hex (x : B → ℝ) : β (simpleRoot a) (coordEquiv x) =
      ∑ b : B, x b * β (simpleRoot a) (simpleRoot b) :=
    bilin_expand β.flip (coordEquiv x) (simpleRoot a)
  simp_rw [hex]
  exact continuous_finsetSum _ fun b _ => (continuous_apply b).mul continuous_const

theorem quad_smul (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (c : ℝ) (x : B → ℝ) :
    β (coordEquiv (c • x)) (coordEquiv (c • x)) = c * c * β (coordEquiv x) (coordEquiv x) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

variable [Fintype W]

theorem exists_min_ratio [Nonempty B] (cs : CoxeterSystem M W) :
    ∃ (lam : ℝ) (u : B →₀ ℝ), u ≠ 0 ∧
      (∀ v : B →₀ ℝ, lam * invForm cs v v ≤ CoxeterMatrix.geometricForm M v v) ∧
      CoxeterMatrix.geometricForm M u u = lam * invForm cs u u := by
  set F : (B → ℝ) → ℝ := fun x =>
    CoxeterMatrix.geometricForm M (coordEquiv x) (coordEquiv x) with hF
  set G : (B → ℝ) → ℝ := fun x => invForm cs (coordEquiv x) (coordEquiv x) with hG
  have hGpos : ∀ x : B → ℝ, x ≠ 0 → 0 < G x := fun x hx =>
    invForm_self_pos cs _ ((LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx)
  have hsph : ∀ x ∈ Metric.sphere (0 : B → ℝ) 1, x ≠ 0 := by
    intro x hx h
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx
    exact zero_ne_one hx
  have hK : IsCompact (Metric.sphere (0 : B → ℝ) 1) := isCompact_sphere 0 1
  have hKne : (Metric.sphere (0 : B → ℝ) 1).Nonempty :=
    ⟨fun _ => 1, by rw [mem_sphere_zero_iff_norm, pi_norm_const]; norm_num⟩
  have hcont : ContinuousOn (fun x => F x / G x) (Metric.sphere (0 : B → ℝ) 1) :=
    (continuous_quad _).continuousOn.div (continuous_quad _).continuousOn
      fun x hx => (hGpos x (hsph x hx)).ne'
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hx₀ne := hsph x₀ hx₀
  refine ⟨F x₀ / G x₀, coordEquiv x₀, (LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx₀ne,
    fun v => ?_, ?_⟩
  · set x : B → ℝ := (coordEquiv (B := B)).symm v with hx
    have hv : coordEquiv x = v := by rw [hx, LinearEquiv.apply_symm_apply]
    rw [← hv]
    by_cases hx0 : x = 0
    · rw [hx0]
      simp
    have hc : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx0)
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : B → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have h1 := isMinOn_iff.mp hmin _ hy
    simp only [hF, hG, quad_smul] at h1
    rw [mul_div_mul_left _ _ (mul_ne_zero hc hc)] at h1
    exact (le_div_iff₀ (hGpos x hx0)).mp h1
  · exact (div_mul_cancel₀ _ (hGpos x₀ hx₀ne).ne').symm

theorem pd_of_fintype (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact absurd (Finsupp.ext fun a => isEmptyElim a) hv
  obtain ⟨lam, u, hu0, hle, heq⟩ := exists_min_ratio cs
  let φ : LinearMap.BilinForm ℝ (B →₀ ℝ) := CoxeterMatrix.geometricForm M - lam • invForm cs
  have hφapp : ∀ x y, φ x y =
      CoxeterMatrix.geometricForm M x y - lam * invForm cs x y := fun x y => by
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hφsymm : ∀ x y, φ x y = φ y x := by
    intro x y
    rw [hφapp, hφapp, Bridge.geometricForm_comm, invForm_comm]
  have hφpsd : ∀ x, 0 ≤ φ x x := fun x => by
    rw [hφapp]
    linarith [hle x]
  have hφu : φ u u = 0 := by
    rw [hφapp, heq]
    ring
  have hrad : ∀ y, φ u y = 0 := psd_radical φ hφsymm hφpsd hφu
  have hφinv : ∀ (g : W) (x y : B →₀ ℝ), φ (CoxeterSystem.geometricRepresentation cs g x)
      (CoxeterSystem.geometricRepresentation cs g y) = φ x y := by
    intro g x y
    rw [hφapp, hφapp, Bridge.geometricForm_geometricRepresentation, invForm_invariant]
  obtain ⟨i, hi⟩ : ∃ i, CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply (invForm_self_pos cs u hu0).ne'
    have hfix : ∀ k, CoxeterSystem.geometricRepresentation cs (cs.simple k) u = u := fun k => by
      rw [Bridge.geometricRepresentation_simple_apply, hcon k, mul_zero, zero_smul, sub_zero]
    have hQk : ∀ k, invForm cs u (simpleRoot k) = 0 := by
      intro k
      have h1 := invForm_invariant cs (cs.simple k) u (simpleRoot k)
      rw [hfix k, Bridge.geometricRepresentation_simple_simpleRoot, map_neg] at h1
      linarith
    rw [bilin_expand (invForm cs) u u]
    exact Finset.sum_eq_zero fun a _ => by rw [invForm_comm, hQk, mul_zero]
  have hrad' : ∀ y, φ (CoxeterSystem.geometricRepresentation cs (cs.simple i) u) y = 0 := by
    intro y
    have h1 := hφinv (cs.simple i) u
      (CoxeterSystem.geometricRepresentation cs (cs.simple i)⁻¹ y)
    rw [Bridge.geometricRepresentation_apply_inv_apply] at h1
    rw [h1, hrad]
  have hαrad : φ (simpleRoot i) (simpleRoot i) = 0 := by
    have h1 := hrad (simpleRoot i)
    have h2 := hrad' (simpleRoot i)
    rw [Bridge.geometricRepresentation_simple_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, h1] at h2
    have hc : 2 * CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 :=
      mul_ne_zero two_ne_zero hi
    have h3 : (2 * CoxeterMatrix.geometricForm M (simpleRoot i) u) *
        φ (simpleRoot i) (simpleRoot i) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hc
  have hlam : 0 < lam := by
    rw [hφapp, Bridge.geometricForm_simpleRoot_self] at hαrad
    have hQ := invForm_self_pos cs (simpleRoot i) (Bridge.simpleRoot_ne_zero i)
    by_contra h
    push Not at h
    nlinarith
  calc 0 < lam * invForm cs v v := mul_pos hlam (invForm_self_pos cs v hv)
    _ ≤ CoxeterMatrix.geometricForm M v v := hle v

end Minimise

theorem geometricForm_pos' [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  have : Finite B := Bridge.finite_index cs
  have : Fintype W := Fintype.ofFinite W
  have : Fintype B := Fintype.ofFinite B
  exact pd_of_fintype cs v hv

theorem coxeterMatrix_ne_zero' (hPD : PDFacts M) (i j : B) : M i j ≠ 0 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal]
    exact one_ne_zero
  · intro h0
    classical
    have hne := sum_simpleRoot_ne_zero (S := {i, j}) (k := i) (Finset.mem_insert_self i {j})
    have hpos := hPD _ hne
    rw [geometricForm_sum_sum] at hpos
    simp only [Finset.sum_pair hij] at hpos
    rw [gram_diag, gram_diag, M.symmetric j i, gram_of_eq_zero h0] at hpos
    norm_num at hpos

end F8.PD
end

section
namespace F8.Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  have hB : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w⁻¹ v) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v := by
    rw [← Bridge.geometricForm_geometricRepresentation cs w (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w⁻¹ v), Bridge.geometricRepresentation_apply_inv_apply]
  rw [Bridge.geometricRepresentation_mul_apply, Bridge.geometricRepresentation_mul_apply,
    Bridge.geometricRepresentation_simple_apply, map_sub, map_smul,
    Bridge.geometricRepresentation_apply_inv_apply, hB]

theorem injective (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have h1 := hT.2.1 w i hi
  rw [hw, Module.End.one_apply] at h1
  have h2 := h1 i
  rw [Bridge.simpleRoot_apply_self] at h2
  linarith

theorem conj_eq (cs : CoxeterSystem M W) (hT : TitsFacts cs) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ := by
  apply injective cs hT
  apply LinearMap.ext
  intro v
  rw [conj_apply, conj_apply, h]

theorem form_self_of_mem_roots (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) :
    CoxeterMatrix.geometricForm M β β = 1 := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact Bridge.geometricForm_root_self cs w i

theorem eq_one_or_eq_neg_one_of_eq_smul (cs : CoxeterSystem M W) {β γ : B →₀ ℝ}
    (hβ : β ∈ roots cs) (hγ : γ ∈ roots cs) {c : ℝ} (h : β = c • γ) : c = 1 ∨ c = -1 := by
  have h1 := form_self_of_mem_roots cs hβ
  have hγ1 := form_self_of_mem_roots cs hγ
  rw [h] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hγ1, mul_one] at h1
  exact mul_self_eq_one_iff.mp h1

theorem simpleRoot_apply_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := by
  rw [simpleRoot, Finsupp.single_eq_of_ne h]

theorem apply_coord_eq_sum (f : Module.End ℝ (B →₀ ℝ)) (v : B →₀ ℝ) (l : B) :
    f v l = ∑ k ∈ v.support, v k * f (simpleRoot k) l := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, simpleRoot]

theorem isNonpos_apply_of_isNonneg (f : Module.End ℝ (B →₀ ℝ))
    (hf : ∀ k, IsNonpos (f (simpleRoot k))) {v : B →₀ ℝ} (hv : IsNonneg v) : IsNonpos (f v) := by
  intro l
  rw [apply_coord_eq_sum]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hv k) (hf k l)

theorem inv_eq_of_isLongest_univ [Finite W] (cs : CoxeterSystem M W) {w₀ : W}
    (hw₀ : IsLongest cs Set.univ w₀) : w₀⁻¹ = w₀ := by
  have hinvL : IsLongest cs Set.univ w₀⁻¹ := by
    refine ⟨by rw [Bridge.parabolic_univ]; exact Subgroup.mem_top _, fun s _ => ?_⟩
    have h1 := Bridge.length_le_of_isLongest_univ cs hw₀ (w₀⁻¹ * cs.simple s)
    have h2 := cs.length_mul_simple_ne w₀⁻¹ s
    rw [cs.length_inv] at h2 ⊢
    omega
  exact (Bridge.existsUnique_isLongest cs Set.univ).unique hinvL hw₀

theorem conj_eq_of_root_eq' (cs : CoxeterSystem M W) (hT : TitsFacts cs) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ := by
  exact conj_eq cs hT h

theorem longest_roots' [Finite W] (cs : CoxeterSystem M W) (hT : TitsFacts cs) (w₀ : W)
    (hw₀ : IsLongest cs Set.univ w₀) :
    (fun β => CoxeterSystem.geometricRepresentation cs w₀ β) '' positiveRoots cs = negativeRoots cs ∧
      ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j := by
  have hneg : ∀ k, IsNonpos (CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k)) :=
    fun k => hT.2.1 w₀ k (hw₀.2 k (Set.mem_univ k))
  have hsq : ∀ v, CoxeterSystem.geometricRepresentation cs w₀
      (CoxeterSystem.geometricRepresentation cs w₀ v) = v := by
    intro v
    have := Bridge.geometricRepresentation_inv_apply_apply cs w₀ v
    rwa [inv_eq_of_isLongest_univ cs hw₀] at this
  have hnp : ∀ v, IsNonneg v → IsNonpos (CoxeterSystem.geometricRepresentation cs w₀ v) :=
    fun v hv => isNonpos_apply_of_isNonneg _ hneg hv
  refine ⟨?_, fun i => ?_⟩
  · ext γ
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨Bridge.geometricRepresentation_mem_roots cs w₀ hβ.1, hnp β hβ.2⟩
    · intro hγ
      refine ⟨CoxeterSystem.geometricRepresentation cs w₀ γ,
        ⟨Bridge.geometricRepresentation_mem_roots cs w₀ hγ.1, fun l => ?_⟩, hsq γ⟩
      have h1 := hnp (-γ) (fun k => by rw [Finsupp.neg_apply]; linarith [hγ.2 k]) l
      rw [map_neg, Finsupp.neg_apply] at h1
      linarith
  ·
    set d : B →₀ ℝ := -CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) with hd
    have hd0 : d ≠ 0 := by
      rw [hd, neg_ne_zero]
      exact Bridge.root_ne_zero cs (Bridge.geometricRepresentation_mem_roots cs w₀
        (Bridge.simpleRoot_mem_roots cs i))
    have hdnn : ∀ k, 0 ≤ d k := fun k => by
      rw [hd, Finsupp.neg_apply]; linarith [hneg i k]
    have hσd : CoxeterSystem.geometricRepresentation cs w₀ d = -simpleRoot i := by
      rw [hd, map_neg, hsq]
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hdk : 0 < d k := lt_of_le_of_ne (hdnn k) (Ne.symm (Finsupp.mem_support_iff.mp hk))
    have hzero : ∀ l, l ≠ i →
        CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) l = 0 := by
      intro l hl
      have hsum := apply_coord_eq_sum (CoxeterSystem.geometricRepresentation cs w₀) d l
      rw [hσd, Finsupp.neg_apply, simpleRoot_apply_ne hl, neg_zero] at hsum
      have hterms : ∀ m ∈ d.support,
          0 ≤ -(d m * CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot m) l) := by
        intro m _
        have := mul_nonpos_of_nonneg_of_nonpos (hdnn m) (hneg m l)
        linarith
      have hsum' : ∑ m ∈ d.support,
          -(d m * CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot m) l) = 0 := by
        rw [Finset.sum_neg_distrib, ← hsum, neg_zero]
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum' k hk
      rw [neg_eq_zero, mul_eq_zero] at hk0
      exact hk0.resolve_left hdk.ne'
    have hsm : CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) =
        (CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) i) • simpleRoot i := by
      ext l
      by_cases hl : l = i
      · rw [hl, Finsupp.smul_apply, smul_eq_mul, Bridge.simpleRoot_apply_self, mul_one]
      · rw [Finsupp.smul_apply, smul_eq_mul, simpleRoot_apply_ne hl, mul_zero]
        exact hzero l hl
    have hc := eq_one_or_eq_neg_one_of_eq_smul cs
      (Bridge.geometricRepresentation_mem_roots cs w₀ (Bridge.simpleRoot_mem_roots cs k))
      (Bridge.simpleRoot_mem_roots cs i) hsm
    have hcle := hneg k i
    have hcm : CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot k) i = -1 := by
      rcases hc with hc | hc
      · rw [hc] at hcle; norm_num at hcle
      · exact hc
    rw [hcm, neg_one_smul] at hsm
    refine ⟨k, ?_⟩
    have := congrArg (CoxeterSystem.geometricRepresentation cs w₀) hsm
    rw [hsq, map_neg] at this
    rw [this, neg_neg]

end F8.Roots
end

section
namespace F8

open F1

attribute [local instance high] Finset.decidableDforallFinset

section DIH

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem reducedWord_eq_alternatingWord (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    {ω : List B} (hω : cs.IsReduced ω) (hW : cs.wordProd ω ∈ parabolic cs {i, j}) :
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length := by
  exact Dih.reducedWord_eq_alternatingWord' cs hij hω hW

theorem isReduced_alternatingWord_iff (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (k : ℕ) :
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j) := by
  exact Dih.isReduced_alternatingWord_iff' cs hij k

end DIH

section ROOT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).2.2

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs := by
  exact Tits.neg_mem_roots_iff' cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).1 w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).2.1 w i h

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ := by
  exact Roots.conj_eq_of_root_eq' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ h

theorem longest_roots [Finite W] (cs : CoxeterSystem M W) (w₀ : W) (hw₀ : IsLongest cs Set.univ w₀) :
    (fun β => CoxeterSystem.geometricRepresentation cs w₀ β) '' positiveRoots cs = negativeRoots cs ∧
      ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j := by
  exact Roots.longest_roots' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ w₀ hw₀

end ROOT

section PDFOR

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  exact PD.geometricForm_pos' cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 := by
  exact PD.coxeterMatrix_ne_zero' (fun v hv => geometricForm_pos cs v hv) i j

end PDFOR

section CH

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ openChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ openChamber M) : w = 1 := by
  exact CH.eq_one_of_mem_openChamber' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ hx hwx

theorem longest_openChamber [Finite W] (cs : CoxeterSystem M W) (w₀ : W)
    (hw₀ : IsLongest cs Set.univ w₀) :
    (fun x => CoxeterSystem.geometricRepresentation cs w₀ x) '' openChamber M =
      {y | -y ∈ openChamber M} := by
  exact CH.longest_openChamber' cs (fun u hu => (longest_roots cs u hu).2) w₀ hw₀

end CH

section PF

theorem perronFrobenius_symm {n : Type*} [Fintype n] [Nonempty n] (N : Matrix n n ℝ)
    (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j) (hirr : (supportGraph N).Connected) :
    ∃ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
      (∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ) ∧
      ∀ u : n → ℝ, N.mulVec u = μ • u → ∃ c : ℝ, u = c • v := by
  exact PF.perronFrobenius_symm' N hsymm hnn hirr

end PF

end F8
end

section
namespace F9

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

export _root_.F26 (longest)

noncomputable def opp (cs : CoxeterSystem M W) (K : Set B) (i : B) : B :=
  @Classical.epsilon B ⟨i⟩ (fun j : B => longest cs K * cs.simple i * longest cs K = cs.simple j)

abbrev Bicolouring (cs : CoxeterSystem M W) := _root_.F26.Bicolouring cs

noncomputable abbrev Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  _root_.F16.Bicolouring.prod (cs := cs) ⟨χ.colour, χ.comm⟩ b

noncomputable def Bicolouring.order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  orderOf (χ.prod true * χ.prod false)

end Coxeter

export _root_.F9 (altProd)

section CoxeterAW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def Bicolouring.AWWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
    altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ

def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end CoxeterAW

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

export _root_.F9 (positiveRoots)

end Roots

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (IsIrreducible)

noncomputable def cosMatrix [DecidableEq B] (M : CoxeterMatrix B) : Matrix B B ℝ :=
  Matrix.of fun i j => if i = j then 0 else Real.cos (Real.pi / (M i j : ℝ))

def IsPerronValue {n : Type*} [Fintype n] (N : Matrix n n ℝ) (μ : ℝ) : Prop :=
  ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
    ∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ

end NewDefs

end F9
end

section
namespace F7

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

def maxParabolic (cs : CoxeterSystem M W) (s : B) : Subgroup W :=
  parabolic cs {s}ᶜ

export _root_.F26 (longest)

noncomputable def opp (cs : CoxeterSystem M W) (K : Set B) (i : B) : B :=
  @Classical.epsilon B ⟨i⟩ (fun j : B => longest cs K * cs.simple i * longest cs K = cs.simple j)

abbrev Bicolouring (cs : CoxeterSystem M W) := _root_.F26.Bicolouring cs

noncomputable abbrev Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  _root_.F16.Bicolouring.prod (cs := cs) ⟨χ.colour, χ.comm⟩ b

noncomputable def Bicolouring.order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  orderOf (χ.prod true * χ.prod false)

end Coxeter

export _root_.F9 (altProd)

section CoxeterAW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def Bicolouring.AWWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
    altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ

end CoxeterAW

end F7
end

section
namespace F7.Bridge

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Coxeter

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem parabolic_eq_port (cs : CoxeterSystem M W) (J : Set B) :
    parabolic cs J = F2.CoxParabolic.parabolic cs J := rfl

theorem longest_spec_of_exists (cs : CoxeterSystem M W) (K : Set B)
    (h : ∃ u : W, u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u) :
    longest cs K ∈ parabolic cs K ∧
      ∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K) :=
  Classical.epsilon_spec h

theorem opp_spec_of_exists (cs : CoxeterSystem M W) (K : Set B) (i : B)
    (h : ∃ j, longest cs K * cs.simple i * longest cs K = cs.simple j) :
    longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i) := by
  unfold opp
  exact Classical.epsilon_spec h

end Coxeter

theorem altProd_two_mul {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (2 * k) = (x * y) ^ k := by
  induction k with
  | zero => simp [altProd]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [altProd, ih, pow_succ', mul_assoc]

theorem altProd_two_mul_add_one {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (2 * k + 1) = x * (y * x) ^ k := by
  show x * altProd y x (2 * k) = _
  rw [altProd_two_mul]

end F7.Bridge
end

section
namespace F7

open F1

attribute [local instance high] Finset.decidableDforallFinset

section CoxeterProps

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def LongestFacts (cs : CoxeterSystem M W) (K : Set B) : Prop :=
  longest cs K ∈ parabolic cs K ∧
    (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
    (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
    cs.length (longest cs K) =
      Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
    longest cs K * longest cs K = 1 ∧
    (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
    (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K)

def OppFacts (cs : CoxeterSystem M W) (K : Set B) : Prop :=
  (∀ i ∈ K, opp cs K i ∈ K ∧
      longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
    (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
    (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j)

def LongestUnivFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
    cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
    longest cs Set.univ * longest cs Set.univ = 1 ∧
    (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
    (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ)

def OppUnivFacts (cs : CoxeterSystem M W) : Prop :=
  Function.Involutive (opp cs Set.univ) ∧
    (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
      cs.simple (opp cs Set.univ i)) ∧
    (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j)

end CoxeterProps

def BipCardProp (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G), (∀ v, φ (φ v) = v) → (∀ v, c (φ v) ≠ c v) →
    Even (Fintype.card V)

end F7
end

section
namespace F2.CoxGeom

open _root_.F2 F2

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple := by
  exact F2.CoxGeom.CoxeterSystem.simple_injective cs

end F2.CoxGeom
end

section
namespace F7.W0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_maxLength_of_finite (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    ∃ x ∈ parabolic cs K, ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x := by
  have : Nonempty (parabolic cs K) := ⟨1⟩
  obtain ⟨x, hx⟩ := Finite.exists_max (fun y : parabolic cs K => cs.length (y : W))
  exact ⟨x, x.2, fun y hy => hx ⟨y, hy⟩⟩

theorem length_mul_simple_lt_of_maxLength (cs : CoxeterSystem M W) {K : Set B} {x : W}
    (hx : x ∈ parabolic cs K) (hmax : ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x) :
    ∀ s ∈ K, cs.length (x * cs.simple s) < cs.length x := fun s hs =>
  (F2.CoxParabolic.isRightInversion_of_maxLength cs hx hmax (cs.isReflection_simple s)
    (F2.CoxParabolic.simple_mem_parabolic cs hs)).2

theorem longest_eq_of_maxLength (cs : CoxeterSystem M W) {K : Set B} {x : W}
    (hx : x ∈ parabolic cs K) (hmax : ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x) :
    longest cs K = x := by
  obtain ⟨h1, h2⟩ := F7.Bridge.longest_spec_of_exists cs K
    ⟨x, hx, length_mul_simple_lt_of_maxLength cs hx hmax⟩
  exact F2.CoxParabolic.eq_of_maxLength_of_forall_isRightDescent cs hx hmax h1 h2

theorem length_mul_add_of_maxLength (cs : CoxeterSystem M W) {K : Set B} {x : W}
    (hx : x ∈ parabolic cs K) (hmax : ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x) (n : ℕ) :
    ∀ v ∈ parabolic cs K, cs.length v = n → cs.length (x * v) + cs.length v = cs.length x := by
  induction n with
  | zero =>
    intro v _ hn
    rw [cs.length_eq_zero_iff] at hn
    subst hn
    simp
  | succ n ih =>
    intro v hv hn
    have hv1 : v ≠ 1 := by
      rintro rfl
      simp at hn
    obtain ⟨i, hiK, hdesc⟩ :=
      F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hv hv1
    have hsi : cs.simple i ∈ parabolic cs K := F2.CoxParabolic.simple_mem_parabolic cs hiK
    have hdesc' : cs.length (v * cs.simple i) + 1 = cs.length v := (cs.isRightDescent_iff).mp hdesc
    have hv'K : v * cs.simple i ∈ parabolic cs K := mul_mem hv hsi
    have hlen' : cs.length (v * cs.simple i) = n := by omega
    have ih' := ih (v * cs.simple i) hv'K hlen'
    have hback : v * cs.simple i * cs.simple i = v := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hconj : cs.IsRightInversion x
        (v * cs.simple i * cs.simple i * (v * cs.simple i)⁻¹) :=
      F2.CoxParabolic.isRightInversion_of_maxLength cs hx hmax
        ((cs.isReflection_simple i).conj (v * cs.simple i))
        (mul_mem (mul_mem hv'K hsi) (inv_mem hv'K))
    have hnot : ¬ cs.IsRightInversion (v * cs.simple i) (cs.simple i) := by
      rw [cs.isRightInversion_simple_iff_isRightDescent, cs.isRightDescent_iff, hback]
      omega
    have hinv : cs.IsRightInversion (x * (v * cs.simple i)) (cs.simple i) :=
      (F2.CoxParabolic.isRightInversion_mul_iff_not cs x (v * cs.simple i) (cs.simple i) hconj).mpr hnot
    have h2 : cs.length (x * (v * cs.simple i) * cs.simple i) + 1 = cs.length (x * (v * cs.simple i)) :=
      (cs.isRightDescent_iff).mp ((cs.isRightInversion_simple_iff_isRightDescent _ _).mp hinv)
    have hxv : x * (v * cs.simple i) * cs.simple i = x * v := by
      rw [mul_assoc, hback]
    rw [hxv] at h2
    omega

theorem exists_conj_of_mem_rightInvSeq (cs : CoxeterSystem M W) {K : Set B} (ω : List B)
    (hω : ∀ i ∈ ω, i ∈ K) {t : W} (ht : t ∈ cs.rightInvSeq ω) :
    ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹ := by
  induction ω with
  | nil => simp at ht
  | cons i ω ih =>
    have hω' : ∀ j ∈ ω, j ∈ K := fun j hj => hω j (List.mem_cons_of_mem i hj)
    have hi : i ∈ K := hω i (by simp)
    simp only [CoxeterSystem.rightInvSeq, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨(cs.wordProd ω)⁻¹, inv_mem (F2.CoxParabolic.wordProd_mem_parabolic cs hω'), i, hi,
        by rw [inv_inv]⟩
    · exact ih hω' ht

theorem isRightInversion_longest_iff (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) (t : W) :
    cs.IsRightInversion (longest cs K) t ↔ ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹ := by
  obtain ⟨x, hx, hmax⟩ := exists_maxLength_of_finite cs K hK
  rw [longest_eq_of_maxLength cs hx hmax]
  constructor
  · intro ht
    obtain ⟨ω, hred, hωK, hω⟩ := F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hx
    rw [← hω, ← F2.CoxParabolic.mem_rightInvSeq_iff_isRightInversion cs hred] at ht
    exact exists_conj_of_mem_rightInvSeq cs ω hωK ht
  · rintro ⟨w, hw, i, hi, rfl⟩
    exact F2.CoxParabolic.isRightInversion_of_maxLength cs hx hmax ((cs.isReflection_simple i).conj w)
      (mul_mem (mul_mem hw (F2.CoxParabolic.simple_mem_parabolic cs hi)) (inv_mem hw))

theorem longest_spec' (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    LongestFacts cs K := by
  obtain ⟨x, hx, hmax⟩ := exists_maxLength_of_finite cs K hK
  have hlx : longest cs K = x := longest_eq_of_maxLength cs hx hmax
  have hadd : ∀ v ∈ parabolic cs K, cs.length (x * v) + cs.length v = cs.length x :=
    fun v hv => length_mul_add_of_maxLength cs hx hmax _ v hv rfl
  have hsq : x * x = 1 := by
    have h := hadd x hx
    have h0 : cs.length (x * x) = 0 := by omega
    exact cs.length_eq_zero_iff.mp h0
  have hcount : cs.length x =
      Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} := by
    classical
    obtain ⟨ω, hred, hωK, hω⟩ := F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hx
    have hmem : ∀ t : W, t ∈ (cs.rightInvSeq ω).toFinset ↔
        ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹ := by
      intro t
      rw [List.mem_toFinset, F2.CoxParabolic.mem_rightInvSeq_iff_isRightInversion cs hred, hω,
        ← isRightInversion_longest_iff cs K hK t, hlx]
    have hcard : Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} =
        (cs.rightInvSeq ω).toFinset.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun t => (hmem t).symm)
    rw [hcard, List.toFinset_card_of_nodup (CoxeterSystem.IsReduced.nodup_rightInvSeq cs hred),
      cs.length_rightInvSeq, ← hω]
    exact hred.eq
  unfold LongestFacts
  rw [hlx]
  refine ⟨hx, length_mul_simple_lt_of_maxLength cs hx hmax, hadd, hcount, hsq, hmax, ?_⟩
  intro v hv hlv
  have h := hadd v hv
  have h0 : cs.length (x * v) = 0 := by omega
  have hxv : x * v = 1 := cs.length_eq_zero_iff.mp h0
  calc v = x⁻¹ := eq_inv_of_mul_eq_one_right hxv
    _ = x := inv_eq_of_mul_eq_one_right hsq

theorem opp_spec' (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K))
    (hL : LongestFacts cs K) : OppFacts cs K := by
  obtain ⟨hmem, -, hadd, -, hsq, -, -⟩ := hL
  have hinv : (longest cs K)⁻¹ = longest cs K := inv_eq_of_mul_eq_one_right hsq
  have hconj : ∀ i ∈ K, ∃ j, longest cs K * cs.simple i * longest cs K = cs.simple j := by
    intro i hi
    have hsi : cs.simple i ∈ parabolic cs K := F2.CoxParabolic.simple_mem_parabolic cs hi
    have h1 := hadd (cs.simple i) hsi
    rw [cs.length_simple] at h1
    have h2 := hadd _ (mul_mem hsi hmem)
    have h3 : cs.length (cs.simple i * longest cs K) = cs.length (longest cs K * cs.simple i) := by
      rw [← cs.length_inv, mul_inv_rev, hinv, cs.inv_simple]
    rw [h3, ← mul_assoc] at h2
    have h4 : cs.length (longest cs K * cs.simple i * longest cs K) = 1 := by omega
    exact cs.length_eq_one_iff.mp h4
  have hopp : ∀ i ∈ K, longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i) :=
    fun i hi => F7.Bridge.opp_spec_of_exists cs K i (hconj i hi)
  have hoppK : ∀ i ∈ K, opp cs K i ∈ K := by
    intro i hi
    have h : cs.simple (opp cs K i) ∈ parabolic cs K := by
      rw [← hopp i hi]
      exact mul_mem (mul_mem hmem (F2.CoxParabolic.simple_mem_parabolic cs hi)) hmem
    exact (F2.CoxParabolic.simple_mem_parabolic_iff cs (F2.CoxGeom.simple_injective cs)).mp h
  refine ⟨fun i hi => ⟨hoppK i hi, hopp i hi⟩, ?_, ?_⟩
  · intro i hi
    apply F2.CoxGeom.simple_injective cs
    rw [← hopp _ (hoppK i hi), ← hopp i hi]
    calc longest cs K * (longest cs K * cs.simple i * longest cs K) * longest cs K
        = (longest cs K * longest cs K) * cs.simple i * (longest cs K * longest cs K) := by
          simp only [mul_assoc]
      _ = cs.simple i := by rw [hsq, one_mul, mul_one]
  · intro i hi j hj
    rw [← F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs (opp cs K i) (opp cs K j),
      ← F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j, ← hopp i hi, ← hopp j hj]
    have hc : longest cs K * cs.simple i * longest cs K * (longest cs K * cs.simple j * longest cs K) =
        MulAut.conj (longest cs K) (cs.simple i * cs.simple j) := by
      rw [MulAut.conj_apply, hinv]
      calc longest cs K * cs.simple i * longest cs K * (longest cs K * cs.simple j * longest cs K)
          = longest cs K * cs.simple i * (longest cs K * longest cs K) * cs.simple j * longest cs K := by
            simp only [mul_assoc]
        _ = longest cs K * (cs.simple i * cs.simple j) * longest cs K := by
            rw [hsq, mul_one]; simp only [mul_assoc]
    rw [hc, MulEquiv.orderOf_eq]

theorem longest_univ_spec' [Finite W] (cs : CoxeterSystem M W) (hL : LongestFacts cs Set.univ) :
    LongestUnivFacts cs := by
  obtain ⟨-, -, hadd, hcount, hsq, hmax, huniq⟩ := hL
  have htop : ∀ v : W, v ∈ parabolic cs Set.univ := fun v => by
    rw [F7.Bridge.parabolic_eq_port, F2.CoxParabolic.parabolic_univ]
    exact Subgroup.mem_top v
  refine ⟨fun v => hadd v (htop v), ?_, hsq, fun v => hmax v (htop v), fun v => huniq v (htop v)⟩
  rw [hcount]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
  constructor
  · rintro ⟨w, -, i, -, rfl⟩
    exact ⟨w, i, rfl⟩
  · rintro ⟨w, i, rfl⟩
    exact ⟨w, htop w, i, Set.mem_univ i, rfl⟩

theorem opp_univ_spec' [Finite W] (cs : CoxeterSystem M W) (hL : LongestFacts cs Set.univ) :
    OppUnivFacts cs := by
  obtain ⟨h1, h2, h3⟩ := opp_spec' cs Set.univ inferInstance hL
  exact ⟨fun i => h2 i (Set.mem_univ i), fun i => (h1 i (Set.mem_univ i)).2,
    fun i j => h3 i (Set.mem_univ i) j (Set.mem_univ j)⟩

end F7.W0
end

section
namespace F7.CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem noncommProd_mul_self_of_forall {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f)) (hf : ∀ i ∈ s, f i * f i = 1) :
    s.noncommProd f comm * s.noncommProd f comm = 1 := by
  rw [← Finset.noncommProd_mul_distrib f f comm comm comm,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun x hx => by simpa using hf x hx), one_pow]

theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold Bicolouring.prod
  exact noncommProd_mul_self_of_forall _ _ _ (fun i _ => cs.simple_mul_simple_self i)

theorem noncommProd_not_mem_maxParabolic (cs : CoxeterSystem M W) (X : Finset B) (f : B → B)
    (hX : (X : Set B).Pairwise fun i j => Commute (cs.simple (f i)) (cs.simple (f j)))
    (hf : Set.InjOn f X) (i₀ : B) (hi₀ : i₀ ∈ X) :
    X.noncommProd (fun i => cs.simple (f i)) hX ∉ maxParabolic cs (f i₀) := by
  classical
  intro hmem
  rw [← Finset.noncommProd_erase_mul X hi₀ (fun i => cs.simple (f i)) hX] at hmem
  have hrest : ∀ c, (X.erase i₀).noncommProd (fun i => cs.simple (f i)) c ∈ maxParabolic cs (f i₀) := by
    intro c
    refine Subgroup.noncommProd_mem _ c (fun i hi => ?_)
    have hne : f i ≠ f i₀ := fun h =>
      Finset.ne_of_mem_erase hi (hf (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hi))
        (Finset.mem_coe.mpr hi₀) h)
    exact F2.CoxParabolic.simple_mem_parabolic cs (show f i ∈ ({f i₀}ᶜ : Set B) from hne)
  have hlast : cs.simple (f i₀) ∈ maxParabolic cs (f i₀) :=
    (Subgroup.mul_mem_cancel_left _ (hrest _)).mp hmem
  exact ((F2.CoxParabolic.simple_mem_parabolic_iff cs (F2.CoxGeom.simple_injective cs)).mp hlast)
    (Set.mem_singleton _)

theorem prod_mem_maxParabolic [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) (a : B)
    (ha : χ.colour a ≠ b) : χ.prod b ∈ maxParabolic cs a := by
  unfold Bicolouring.prod
  refine Subgroup.noncommProd_mem _ _ (fun j hj => ?_)
  have hjb : χ.colour j = b := (Finset.mem_filter.mp hj).2
  have hne : j ≠ a := fun h => ha (h ▸ hjb)
  exact F2.CoxParabolic.simple_mem_parabolic cs (show j ∈ ({a}ᶜ : Set B) from hne)

theorem conj_prod_not_mem [Fintype B] (cs : CoxeterSystem M W) (hL : LongestUnivFacts cs)
    (hO : OppUnivFacts cs) (χ : Bicolouring cs) (b : Bool) (i : B) (hi : χ.colour i = b) :
    longest cs Set.univ * χ.prod b * longest cs Set.univ ∉ maxParabolic cs (opp cs Set.univ i) := by
  have hw : (longest cs Set.univ)⁻¹ = longest cs Set.univ := inv_eq_of_mul_eq_one_left hL.2.2.1
  have hc : longest cs Set.univ * χ.prod b * longest cs Set.univ =
      MulAut.conj (longest cs Set.univ) (χ.prod b) := by
    rw [MulAut.conj_apply, hw]
  have hcomm : ((Finset.univ.filter (fun i => χ.colour i = b) : Finset B) : Set B).Pairwise
      (Function.onFun Commute cs.simple) := fun i hi j hj _ =>
    χ.comm i j ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm)
  have hP : χ.prod b = (Finset.univ.filter (fun i => χ.colour i = b)).noncommProd cs.simple hcomm := rfl
  have hs : ∀ j ∈ Finset.univ.filter (fun i => χ.colour i = b),
      MulAut.conj (longest cs Set.univ) (cs.simple j) = cs.simple (opp cs Set.univ j) := by
    intro j _
    rw [MulAut.conj_apply, hw]
    exact hO.2.1 j
  have hcomm' : ((Finset.univ.filter (fun i => χ.colour i = b) : Finset B) : Set B).Pairwise
      fun i j => Commute (cs.simple (opp cs Set.univ i)) (cs.simple (opp cs Set.univ j)) := by
    intro i hi j hj hij
    have hij' := (show Commute (cs.simple i) (cs.simple j) from hcomm hi hj hij).map
      (MulAut.conj (longest cs Set.univ))
    rwa [hs i hi, hs j hj] at hij'
  have hconj : MulAut.conj (longest cs Set.univ)
      ((Finset.univ.filter (fun i => χ.colour i = b)).noncommProd cs.simple hcomm) =
      (Finset.univ.filter (fun i => χ.colour i = b)).noncommProd
        (fun j => cs.simple (opp cs Set.univ j)) hcomm' :=
    (Finset.map_noncommProd _ _ hcomm _).trans (Finset.noncommProd_congr rfl hs _)
  rw [hc, hP, hconj]
  exact noncommProd_not_mem_maxParabolic cs _ _ hcomm' hO.1.injective.injOn i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

theorem colour_opp_of_conj [Fintype B] (cs : CoxeterSystem M W) (hL : LongestUnivFacts cs)
    (hO : OppUnivFacts cs) (χ : Bicolouring cs) (b b' : Bool)
    (h : longest cs Set.univ * χ.prod b * longest cs Set.univ = χ.prod b') (i : B) (hi : χ.colour i = b) :
    χ.colour (opp cs Set.univ i) = b' := by
  by_contra hne
  have hnot := conj_prod_not_mem cs hL hO χ b i hi
  rw [h] at hnot
  exact hnot (prod_mem_maxParabolic χ b' (opp cs Set.univ i) hne)

theorem pow_mul_eq_mul_pow {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    (x * y) ^ k * x = x * (y * x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (x * y) ^ (k + 1) * x = (x * y) ^ k * x * (y * x) := by rw [pow_succ]; simp only [mul_assoc]
      _ = x * (y * x) ^ k * (y * x) := by rw [ih]
      _ = x * (y * x) ^ (k + 1) := by rw [pow_succ]; simp only [mul_assoc]

theorem conj_eq_of_even {G : Type*} [Group G] (x y w : G) (k : ℕ) (h1 : (x * y) ^ k = w)
    (h2 : (y * x) ^ k = w) (hw : w * w = 1) : w * x * w = x := by
  calc w * x * w = (x * y) ^ k * x * w := by rw [h1]
    _ = x * (y * x) ^ k * w := by rw [pow_mul_eq_mul_pow]
    _ = x * w * w := by rw [h2]
    _ = x := by rw [mul_assoc, hw, mul_one]

theorem conj_eq_of_odd {G : Type*} [Group G] (x y w : G) (k : ℕ) (hx : x * x = 1) (hy : y * y = 1)
    (h1 : x * (y * x) ^ k = w) (h2 : y * (x * y) ^ k = w) : w * y * w = x := by
  have hinv : y * x = (x * y)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_assoc, ← mul_assoc x x y, hx, one_mul, hy])
  calc w * y * w = x * (y * x) ^ k * y * (y * (x * y) ^ k) := by rw [h1, h2]
    _ = x * ((y * x) ^ k * (y * y) * (x * y) ^ k) := by simp only [mul_assoc]
    _ = x * ((y * x) ^ k * (x * y) ^ k) := by rw [hy, mul_one]
    _ = x := by rw [hinv, inv_pow, inv_mul_cancel, mul_one]

theorem cc_of_awWord' [Fintype B] [Nonempty B] [Finite W] (cs : CoxeterSystem M W)
    (hBip : BipCardProp B) (hL : LongestUnivFacts cs) (hO : OppUnivFacts cs)
    (χ : Bicolouring cs) (hAW : χ.AWWord) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  obtain ⟨hA1, hA2⟩ := hAW
  have hcb := prod_mul_self χ true
  have hcw := prod_mul_self χ false
  have hw0 : longest cs Set.univ * longest cs Set.univ = 1 := hL.2.2.1
  have hpres : Even χ.order → ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i := by
    rintro ⟨k, hk⟩ i
    have hk2 : χ.order = 2 * k := by omega
    rw [hk2, F7.Bridge.altProd_two_mul] at hA1 hA2
    have hb : longest cs Set.univ * χ.prod true * longest cs Set.univ = χ.prod true :=
      conj_eq_of_even _ _ _ k hA1 hA2 hw0
    have hw : longest cs Set.univ * χ.prod false * longest cs Set.univ = χ.prod false :=
      conj_eq_of_even _ _ _ k hA2 hA1 hw0
    cases hci : χ.colour i
    · exact colour_opp_of_conj cs hL hO χ false false hw i hci
    · exact colour_opp_of_conj cs hL hO χ true true hb i hci
  have hswap : Odd χ.order → ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i := by
    rintro ⟨k, hk⟩ i
    rw [hk, F7.Bridge.altProd_two_mul_add_one] at hA1 hA2
    have hb : longest cs Set.univ * χ.prod false * longest cs Set.univ = χ.prod true :=
      conj_eq_of_odd _ _ _ k hcb hcw hA1 hA2
    have hw : longest cs Set.univ * χ.prod true * longest cs Set.univ = χ.prod false :=
      conj_eq_of_odd _ _ _ k hcw hcb hA2 hA1
    cases hci : χ.colour i
    · rw [colour_opp_of_conj cs hL hO χ false true hb i hci]
      exact fun h => Bool.noConfusion h
    · rw [colour_opp_of_conj cs hL hO χ true false hw i hci]
      exact fun h => Bool.noConfusion h
  have hexcl : ¬ ((∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i)) := by
    rintro ⟨hp, hs⟩
    obtain ⟨i⟩ := (inferInstance : Nonempty B)
    exact hs i (hp i)
  refine ⟨⟨hpres, fun hp => ?_⟩, ⟨hswap, fun hs => ?_⟩, ?_, ?_⟩
  · rcases Nat.even_or_odd χ.order with he | ho
    · exact he
    · exact (hexcl ⟨hp, hswap ho⟩).elim
  · rcases Nat.even_or_odd χ.order with he | ho
    · exact (hexcl ⟨hpres he, hs⟩).elim
    · exact ho
  · intro ho i hfix
    have := hswap ho i
    rw [hfix] at this
    exact this rfl
  · intro ho
    let φ : (⊥ : SimpleGraph B) ≃g (⊥ : SimpleGraph B) :=
      { toEquiv := Function.Involutive.toPerm _ hO.1
        map_rel_iff' := by simp }
    exact hBip ⊥ χ.colour φ (fun v => hO.1 v) (fun v => hswap ho v)

end F7.CC
end

section
namespace F7.Bip

variable {V : Type*}

theorem bip_swap_card_even' [Fintype V] (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hinv : ∀ v, φ (φ v) = v) (hswap : ∀ v, c (φ v) ≠ c v) :
    Even (Fintype.card V) := by
  classical
  have hXY : (Finset.univ.filter fun v => c v = true).card
      = (Finset.univ.filter fun v => ¬ c v = true).card := by
    apply Finset.card_nbij' (fun v => φ v) (fun v => φ v)
    · intro v hv
      have hv' : c v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hs := hswap v
      rw [hv'] at hs
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · intro v hv
      have hv' : ¬ c v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hs := hswap v
      rw [Bool.not_eq_true] at hv'
      rw [hv', ne_eq, Bool.not_eq_false] at hs
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · intro v _
      exact hinv v
    · intro v _
      exact hinv v
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => c v = true)
  rw [Finset.card_univ] at hsum
  exact ⟨(Finset.univ.filter fun v => c v = true).card, by omega⟩

end F7.Bip
end

section
namespace F7

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Longest

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K ∈ parabolic cs K ∧
      (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
      cs.length (longest cs K) =
        Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
      longest cs K * longest cs K = 1 ∧
      (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K) := by
  exact W0.longest_spec' cs K hK

theorem longest_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
      cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
      longest cs Set.univ * longest cs Set.univ = 1 ∧
      (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
      (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ) := by
  exact W0.longest_univ_spec' cs (longest_spec cs Set.univ inferInstance)

theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) := by
  exact W0.opp_univ_spec' cs (longest_spec cs Set.univ inferInstance)

end Longest

section Bipartite

variable {V : Type*}

theorem bip_swap_card_even [Fintype V] (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hinv : ∀ v, φ (φ v) = v) (hswap : ∀ v, c (φ v) ≠ c v) :
    Even (Fintype.card V) := by
  exact Bip.bip_swap_card_even' G c φ hinv hswap

end Bipartite

section CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem cc_of_awWord [Fintype B] [Nonempty B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hAW : χ.AWWord) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  exact CC.cc_of_awWord' cs (fun G c φ hinv hswap => bip_swap_card_even G c φ hinv hswap)
    (longest_univ_spec cs) (opp_univ_spec cs) χ hAW

end CC

end F7
end

section
namespace F9

open Real

section F8Defs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def IsLongest (cs : CoxeterSystem M W) (K : Set B) (u : W) : Prop :=
  u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u

def IsNonpos (v : B →₀ ℝ) : Prop :=
  ∀ i, v i ≤ 0

def negativeRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonpos β}

end F8Defs

section Chambers

variable {B : Type*}

def openChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x}

end Chambers

def supportGraph {n : Type*} (N : Matrix n n ℝ) : SimpleGraph n :=
  SimpleGraph.fromRel fun i j => N i j ≠ 0

namespace Glue

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem altProd_eq_F7 {G : Type*} [Monoid G] (x y : G) (k : ℕ) : altProd x y k = F7.altProd x y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [altProd, F7.altProd, ih]

@[simp] theorem altProd_zero {G : Type*} [Monoid G] (x y : G) : altProd x y 0 = 1 := rfl

theorem altProd_succ {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (k + 1) = x * altProd y x k := rfl

def toF7 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F7.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem awWord_iff_F7 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.AWWord ↔ (toF7 χ).AWWord := by
  unfold Bicolouring.AWWord F7.Bicolouring.AWWord
  rw [altProd_eq_F7, altProd_eq_F7]
  exact Iff.rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_simpleRoot cs i

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F8.Bridge.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F8.Bridge.geometricRepresentation_apply_inv_apply cs w v

theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F8.Bridge.geometricRepresentation_apply_injective cs w

theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.Bridge.geometricRepresentation_mul_simple_simpleRoot cs w i

theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F8.Bridge.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F8.Bridge.simpleRoot_apply_self i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F8.Bridge.simpleRoot_mem_roots cs i

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F8.Bridge.geometricRepresentation_mem_roots cs w hβ

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F8.Bridge.simple_injective cs

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F8.Bridge.orderOf_simple_mul_simple cs i j

theorem orderOf_simple (cs : CoxeterSystem M W) (i : B) : orderOf (cs.simple i) = 2 :=
  F2.CoxGeom.CoxeterSystem.orderOf_simple cs i

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F8.Bridge.parabolic_univ cs

theorem existsUnique_isLongest [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    ∃! u : W, IsLongest cs K u :=
  F8.Bridge.existsUnique_isLongest cs K

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β) :=
  F8.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F8.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F8.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F8.nonpos_of_length_gt cs w i h

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F8.conj_eq_of_root_eq cs h

theorem longest_roots [Finite W] (cs : CoxeterSystem M W) (w₀ : W) (hw₀ : IsLongest cs Set.univ w₀) :
    (fun β => CoxeterSystem.geometricRepresentation cs w₀ β) '' positiveRoots cs = negativeRoots cs ∧
      ∀ i : B, ∃ j : B, CoxeterSystem.geometricRepresentation cs w₀ (simpleRoot i) = -simpleRoot j :=
  F8.longest_roots cs w₀ hw₀

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F8.geometricForm_pos cs v hv

theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F8.coxeterMatrix_ne_zero cs i j

theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : x ∈ openChamber M)
    (hwx : CoxeterSystem.geometricRepresentation cs w x ∈ openChamber M) : w = 1 :=
  F8.eq_one_of_mem_openChamber cs hx hwx

theorem longest_openChamber [Finite W] (cs : CoxeterSystem M W) (w₀ : W)
    (hw₀ : IsLongest cs Set.univ w₀) :
    (fun x => CoxeterSystem.geometricRepresentation cs w₀ x) '' openChamber M =
      {y | -y ∈ openChamber M} :=
  F8.longest_openChamber cs w₀ hw₀

theorem perronFrobenius_symm {n : Type*} [Fintype n] [Nonempty n] (N : Matrix n n ℝ)
    (hsymm : N.IsSymm) (hnn : ∀ i j, 0 ≤ N i j) (hirr : (supportGraph N).Connected) :
    ∃ (μ : ℝ) (v : n → ℝ), (∀ i, 0 < v i) ∧ N.mulVec v = μ • v ∧
      (∀ (lam : ℝ) (u : n → ℝ), u ≠ 0 → N.mulVec u = lam • u → |lam| ≤ μ) ∧
      ∀ u : n → ℝ, N.mulVec u = μ • u → ∃ c : ℝ, u = c • v :=
  F8.perronFrobenius_symm N hsymm hnn hirr

end F8Lemmas

section F7Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
      cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
      longest cs Set.univ * longest cs Set.univ = 1 ∧
      (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
      (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ) :=
  F7.longest_univ_spec cs

theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) :=
  F7.opp_univ_spec cs

theorem cc_of_awWord [Fintype B] [Nonempty B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hAW : χ.AWWord) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F7.cc_of_awWord cs (toF7 χ) ((awWord_iff_F7 χ).1 hAW)

end F7Lemmas

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem isLongest_longest [Finite W] (cs : CoxeterSystem M W) :
    IsLongest cs Set.univ (longest cs Set.univ) := by
  unfold IsLongest
  refine ⟨?_, fun s _ => ?_⟩
  · rw [parabolic_univ cs]
    exact Subgroup.mem_top _
  · have h := (longest_univ_spec cs).1 (cs.simple s)
    rw [cs.length_simple] at h
    omega

theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) :
    longest cs Set.univ * longest cs Set.univ = 1 :=
  (longest_univ_spec cs).2.2.1

theorem longest_inv [Finite W] (cs : CoxeterSystem M W) :
    (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  inv_eq_of_mul_eq_one_right (longest_mul_self cs)

theorem longest_roots_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs =
        negativeRoots cs ∧
      ∀ i : B, ∃ j : B,
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot j :=
  longest_roots cs _ (isLongest_longest cs)

theorem longest_openChamber_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun x => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) x) '' openChamber M =
      {y | -y ∈ openChamber M} :=
  longest_openChamber cs _ (isLongest_longest cs)

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [(χ.comm i j h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd : M i j ∣ 2 := by
    rw [← orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact absurd h1 (M.off_diagonal i j hij)
  · exact h1

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, coxeterMatrix_eq_two_of_colour_eq χ hij h]
  simp [Real.cos_pi_div_two]

theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j := by
  intro hc
  have hij : i ≠ j := (coxeterGraph M).ne_of_adj h
  have h2 := coxeterMatrix_eq_two_of_colour_eq χ hij hc
  rcases (SimpleGraph.fromRel_adj _ i j).mp h with ⟨-, h' | h'⟩
  · exact h' h2
  · exact h' (by rw [M.symmetric]; exact h2)

end New

end Glue

end F9
end

section
namespace F9

section Interfaces

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def planeSeq (μ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * μ * planeSeq μ (k + 1) - planeSeq μ k

structure IsPlane [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) (μ : ℝ) :
    Prop where
  mu_pos : 0 < μ
  mu_lt_one : μ < 1
  indep : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0
  form_aa : CoxeterMatrix.geometricForm M a a = 1
  form_bb : CoxeterMatrix.geometricForm M b b = 1
  form_ab : CoxeterMatrix.geometricForm M a b = -μ
  black_a : CoxeterSystem.geometricRepresentation cs (χ.prod true) a = -a
  black_b : CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b + (2 * μ) • a
  white_b : CoxeterSystem.geometricRepresentation cs (χ.prod false) b = -b
  white_a : CoxeterSystem.geometricRepresentation cs (χ.prod false) a = a + (2 * μ) • b
  chamber : ∀ s t : ℝ, s • a + t • b ∈ openChamber M ↔ (μ * t < s ∧ μ * s < t)

end Interfaces

end F9
end

section
namespace F9.PlaneAlg

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem planeSeq_zero (μ : ℝ) : planeSeq μ 0 = 0 := rfl

theorem planeSeq_one (μ : ℝ) : planeSeq μ 1 = 1 := rfl

theorem planeSeq_add_two (μ : ℝ) (k : ℕ) :
    planeSeq μ (k + 2) = 2 * μ * planeSeq μ (k + 1) - planeSeq μ k := rfl

theorem sin_add_two_mul (θ : ℝ) (k : ℕ) :
    Real.sin (((k + 2 : ℕ) : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by
  have e1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have e2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]
  ring

theorem planeSeq_mul_sin' (θ : ℝ) (k : ℕ) :
    planeSeq (Real.cos θ) k * Real.sin θ = Real.sin (k * θ) := by
  have key : ∀ n : ℕ, planeSeq (Real.cos θ) n * Real.sin θ = Real.sin ((n : ℝ) * θ) ∧
      planeSeq (Real.cos θ) (n + 1) * Real.sin θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [planeSeq_zero, Nat.cast_zero, zero_mul, zero_mul, Real.sin_zero]
      · rw [zero_add, planeSeq_one, Nat.cast_one, one_mul, one_mul]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [planeSeq_add_two, sin_add_two_mul, ← ih.1, ← ih.2]
      ring
  exact (key k).1

theorem ite_even_succ {α : Sort*} (k : ℕ) (x y : α) :
    (if Even (k + 1) then x else y) = (if Even k then y else x) := by
  by_cases hk : Even k
  · rw [ite_eq_left hk, ite_eq_right (fun h => (Nat.even_add_one.mp h) hk)]
  · rw [ite_eq_right hk, ite_eq_left (Nat.even_add_one.mpr hk)]

theorem altProd_apply_both [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) k)
        (if Even k then a else b) =
      planeSeq μ (k + 1) • a + planeSeq μ k • b ∧
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) k)
        (if Even k then b else a) =
      planeSeq μ k • a + planeSeq μ (k + 1) • b := by
  induction k with
  | zero =>
    rw [ite_eq_left Even.zero, ite_eq_left Even.zero, Glue.altProd_zero, Glue.altProd_zero,
      Glue.geometricRepresentation_one_apply, Glue.geometricRepresentation_one_apply, zero_add,
      planeSeq_one, planeSeq_zero, one_smul, zero_smul, one_smul, zero_smul, add_zero, zero_add]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ihb, ihw⟩ := ih
    rw [ite_even_succ k a b, ite_even_succ k b a, Glue.altProd_succ, Glue.altProd_succ,
      Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, ihb, ihw,
      planeSeq_add_two]
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hP.black_a, hP.black_b]
      module
    · rw [map_add, map_smul, map_smul, hP.white_a, hP.white_b]
      module

theorem altProd_apply_black' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) k)
        (if Even k then a else b) =
      planeSeq μ (k + 1) • a + planeSeq μ k • b := by
  exact (altProd_apply_both cs χ hP k).1

theorem altProd_apply_white' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) k)
        (if Even k then b else a) =
      planeSeq μ k • a + planeSeq μ (k + 1) • b := by
  exact (altProd_apply_both cs χ hP k).2

end F9.PlaneAlg
end

section
namespace F9.Angle

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem altProd_succ_right {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (k + 1) = altProd x y k * (if Even k then x else y) := by
  induction k generalizing x y with
  | zero =>
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    rw [Glue.altProd_succ, Glue.altProd_zero, Glue.altProd_zero, ite_eq_left h0, mul_one, one_mul]
  | succ k ih =>
    rw [Glue.altProd_succ x y (k + 1), ih y x, Glue.altProd_succ x y k, mul_assoc]
    congr 2
    by_cases h : Even k
    · have h' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      rw [ite_eq_left h, ite_eq_right h']
    · have h' : Even (k + 1) := by rw [Nat.even_add_one]; exact h
      rw [ite_eq_right h, ite_eq_left h']

theorem planeSeq_add_two (μ : ℝ) (k : ℕ) :
    planeSeq μ (k + 2) = 2 * μ * planeSeq μ (k + 1) - planeSeq μ k := rfl

theorem altProd_apply_black_other [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (k + 1))
        (if Even k then a else b) =
      -(planeSeq μ (k + 1) • a + planeSeq μ k • b) := by
  have hk := PlaneAlg.altProd_apply_black' cs χ hP k
  rw [altProd_succ_right, Glue.geometricRepresentation_mul_apply]
  by_cases h : Even k
  · rw [ite_eq_left h] at hk ⊢
    rw [ite_eq_left h, hP.black_a, map_neg, hk]
  · rw [ite_eq_right h] at hk ⊢
    rw [ite_eq_right h, hP.white_b, map_neg, hk]

theorem altProd_apply_white_other [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) (k + 1))
        (if Even k then b else a) =
      -(planeSeq μ k • a + planeSeq μ (k + 1) • b) := by
  have hk := PlaneAlg.altProd_apply_white' cs χ hP k
  rw [altProd_succ_right, Glue.geometricRepresentation_mul_apply]
  by_cases h : Even k
  · rw [ite_eq_left h] at hk ⊢
    rw [ite_eq_left h, hP.white_b, map_neg, hk]
  · rw [ite_eq_right h] at hk ⊢
    rw [ite_eq_right h, hP.black_a, map_neg, hk]

theorem black_fix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true) (μ • a + b) = μ • a + b := by
  rw [map_add, map_smul, hP.black_a, hP.black_b]
  module

theorem false_of_neg_mem_openChamber [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (Z : W)
    (hZ : -CoxeterSystem.geometricRepresentation cs Z (μ • a + b) ∈ openChamber M) : False := by
  set σ := CoxeterSystem.geometricRepresentation cs with hσ
  have hfix : σ (Z * χ.prod true * Z⁻¹) (-σ Z (μ • a + b)) = -σ Z (μ • a + b) := by
    rw [hσ, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, map_neg,
      Glue.geometricRepresentation_inv_apply_apply, map_neg, black_fix cs χ hP, map_neg]
  have hR : Z * χ.prod true * Z⁻¹ = 1 :=
    Glue.eq_one_of_mem_openChamber cs hZ (by rw [hfix]; exact hZ)
  have hcb : χ.prod true = 1 := by
    have h1 : Z * χ.prod true = Z := mul_inv_eq_one.mp hR
    exact mul_eq_left.mp h1
  have ha : a = -a := by
    have h := hP.black_a
    rw [hcb, Glue.geometricRepresentation_one_apply] at h
    exact h
  have h2 : (2 : ℝ) • a + (0 : ℝ) • b = 0 := by
    rw [two_smul, zero_smul, add_zero]
    nth_rewrite 2 [ha]
    exact add_neg_cancel a
  exact two_ne_zero (hP.indep 2 0 h2).1

theorem false_of_sign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) (q : ℕ)
    (h1 : 0 < planeSeq μ (q + 1)) (h2 : planeSeq μ (q + 2) < 0) : False := by
  have hrec := planeSeq_add_two μ q
  have hμ0 := hP.mu_pos
  have hμ1 := hP.mu_lt_one
  have hμ2 : 0 < 1 - μ ^ 2 := by nlinarith
  by_cases hq : Even q
  ·
    have hq1 : ¬ Even (q + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hq
    have hA := PlaneAlg.altProd_apply_white' cs χ hP (q + 1)
    rw [ite_eq_right hq1] at hA
    have hB := altProd_apply_white_other cs χ hP q
    rw [ite_eq_left hq] at hB
    refine false_of_neg_mem_openChamber cs χ hP (altProd (χ.prod false) (χ.prod true) (q + 1)) ?_
    have hx : -CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) (q + 1))
        (μ • a + b) =
        (planeSeq μ q - μ * planeSeq μ (q + 1)) • a +
          (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) • b := by
      rw [map_add, map_smul, hA, hB]
      module
    rw [hx, hP.chamber]
    constructor
    · have : (planeSeq μ q - μ * planeSeq μ (q + 1)) -
          μ * (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) = (1 - μ ^ 2) * (-planeSeq μ (q + 2)) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 (neg_pos.mpr h2)]
    · have : (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) -
          μ * (planeSeq μ q - μ * planeSeq μ (q + 1)) = (1 - μ ^ 2) * planeSeq μ (q + 1) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 h1]
  ·
    have hq1 : Even (q + 1) := by rw [Nat.even_add_one]; exact hq
    have hA := PlaneAlg.altProd_apply_black' cs χ hP (q + 1)
    rw [ite_eq_left hq1] at hA
    have hB := altProd_apply_black_other cs χ hP q
    rw [ite_eq_right hq] at hB
    refine false_of_neg_mem_openChamber cs χ hP (altProd (χ.prod true) (χ.prod false) (q + 1)) ?_
    have hx : -CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (q + 1))
        (μ • a + b) =
        (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) • a +
          (planeSeq μ q - μ * planeSeq μ (q + 1)) • b := by
      rw [map_add, map_smul, hA, hB]
      module
    rw [hx, hP.chamber]
    constructor
    · have : (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) -
          μ * (planeSeq μ q - μ * planeSeq μ (q + 1)) = (1 - μ ^ 2) * planeSeq μ (q + 1) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 h1]
    · have : (planeSeq μ q - μ * planeSeq μ (q + 1)) -
          μ * (planeSeq μ (q + 1) - μ * planeSeq μ (q + 2)) = (1 - μ ^ 2) * (-planeSeq μ (q + 2)) := by
        rw [hrec]; ring
      nlinarith [mul_pos hμ2 (neg_pos.mpr h2)]

theorem trig_cases {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (∃ p : ℕ, 2 ≤ p ∧ μ = Real.cos (Real.pi / p)) ∨
      ∃ q : ℕ, 0 < planeSeq μ (q + 1) ∧ planeSeq μ (q + 2) < 0 := by
  obtain ⟨θ, hθ, hcos⟩ := Real.surjOn_cos (show μ ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, hμ1.le⟩)
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 (by
    intro he
    rw [← he, Real.cos_zero] at hcos
    linarith)
  have hθ1 : θ < Real.pi / 2 := by
    by_contra! hge
    have hmid : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hanti := Real.antitoneOn_cos hmid hθ hge
    rw [Real.cos_pi_div_two, hcos] at hanti
    linarith
  have hpi := Real.pi_pos
  have hdiv0 : 0 ≤ Real.pi / θ := (div_pos hpi hθ0).le
  set p := ⌊Real.pi / θ⌋₊ with hpdef
  have hp_le : (p : ℝ) * θ ≤ Real.pi := (le_div_iff₀ hθ0).mp (Nat.floor_le hdiv0)
  have hp_lt : Real.pi < ((p : ℝ) + 1) * θ := (div_lt_iff₀ hθ0).mp (Nat.lt_floor_add_one _)
  have hp2 : 2 ≤ p := by
    apply Nat.le_floor
    rw [le_div_iff₀ hθ0]
    push_cast
    linarith
  rcases eq_or_lt_of_le hp_le with heq | hlt
  · left
    refine ⟨p, hp2, ?_⟩
    have hpne : (p : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    rw [← hcos]
    congr 1
    rw [eq_div_iff hpne, mul_comm]
    exact heq
  · right
    obtain ⟨q, hq⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
    refine ⟨q, ?_, ?_⟩
    · have hs := PlaneAlg.planeSeq_mul_sin' θ (q + 1)
      rw [hcos] at hs
      have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hpθ : 0 < ((q + 1 : ℕ) : ℝ) * θ := by
        apply mul_pos _ hθ0
        exact_mod_cast Nat.succ_pos q
      have hsin : 0 < Real.sin (((q + 1 : ℕ) : ℝ) * θ) := by
        apply Real.sin_pos_of_pos_of_lt_pi hpθ
        rw [← hq]
        exact hlt
      rw [← hs] at hsin
      exact pos_of_mul_pos_left hsin hsinθ.le
    · have hs := PlaneAlg.planeSeq_mul_sin' θ (q + 2)
      rw [hcos] at hs
      have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hcast : ((q + 2 : ℕ) : ℝ) * θ = ((p : ℝ) + 1) * θ := by
        rw [hq]; push_cast; ring
      have hx0 : 0 < ((q + 2 : ℕ) : ℝ) * θ - Real.pi := by rw [hcast]; linarith
      have hx1 : ((q + 2 : ℕ) : ℝ) * θ - Real.pi < Real.pi := by
        rw [hcast]
        nlinarith
      have hsub := Real.sin_pos_of_pos_of_lt_pi hx0 hx1
      rw [Real.sin_sub_pi, ← hs] at hsub
      have hneg : planeSeq μ (q + 2) * Real.sin θ < 0 := by linarith
      exact neg_of_mul_neg_left hneg hsinθ.le

theorem angle' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) :
    ∃ p : ℕ, 2 ≤ p ∧ μ = Real.cos (Real.pi / p) := by
  rcases trig_cases hP.mu_pos hP.mu_lt_one with h | ⟨q, h1, h2⟩
  · exact h
  · exact (false_of_sign cs χ hP q h1 h2).elim

end F9.Angle
end

section
namespace F9.Bic

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem noncommProd_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (S : Finset B) (hS : ∀ i ∈ S, χ.colour i = b)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Glue.geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have hS' : ∀ i ∈ S, χ.colour i = b := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h0 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have hcol : χ.colour a = χ.colour i :=
        (hS a (Finset.mem_insert_self a S)).trans (hS i (Finset.mem_insert_of_mem hi)).symm
      rw [map_smul, Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hai hcol, smul_zero]
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) =
          CoxeterMatrix.geometricForm M (simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, Glue.geometricRepresentation_mul_apply,
      ih hS', Glue.geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

theorem prod_mul_self' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  exact F7.CC.prod_mul_self (Glue.toF7 χ) b

theorem prod_apply' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  unfold Bicolouring.prod
  exact noncommProd_apply cs χ b v _ (fun i hi => (Finset.mem_filter.mp hi).2) _

end F9.Bic
end

section
namespace F9.Plane

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

section Matrix

theorem cosMatrix_apply [DecidableEq B] (i j : B) :
    cosMatrix M i j = if i = j then 0 else Real.cos (Real.pi / (M i j : ℝ)) := rfl

theorem cos_pi_div_two_nat : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by
  rw [Nat.cast_ofNat, Real.cos_pi_div_two]

theorem two_le_of_ne [Finite W] (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) : 2 ≤ M i j := by
  have h0 := Glue.coxeterMatrix_ne_zero cs i j
  have h1 := M.off_diagonal i j hij
  omega

theorem cos_pi_div_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  apply Real.cos_nonneg_of_mem_Icc
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have h0 : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le hpos.le
  constructor
  · linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ hpos two_pos]
    nlinarith [Real.pi_pos]

theorem cos_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Real.cos (Real.pi / (m : ℝ)) := by
  apply Real.cos_pos_of_mem_Ioo
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have h0 : 0 < Real.pi / m := div_pos Real.pi_pos hpos
  constructor
  · linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hpos two_pos]
    nlinarith [Real.pi_pos]

theorem cosMatrix_nonneg [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (i j : B) :
    0 ≤ cosMatrix M i j := by
  rw [cosMatrix_apply]
  split_ifs with h
  · exact le_rfl
  · exact cos_pi_div_nonneg (two_le_of_ne cs h)

theorem cosMatrix_isSymm [DecidableEq B] : (cosMatrix M).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [cosMatrix_apply, cosMatrix_apply, M.symmetric j i]
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem cosMatrix_ne_zero_iff [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (hij : i ≠ j) : cosMatrix M i j ≠ 0 ↔ M i j ≠ 2 := by
  rw [cosMatrix_apply, ite_eq_right hij]
  constructor
  · intro h h2
    apply h
    rw [h2, cos_pi_div_two_nat]
  · intro h2
    have h3 : 3 ≤ M i j := by
      have := two_le_of_ne cs hij
      omega
    exact (cos_pi_div_pos h3).ne'

theorem supportGraph_cosMatrix [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    supportGraph (cosMatrix M) = coxeterGraph M := by
  ext i j
  simp only [supportGraph, coxeterGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, Or.inl ((cosMatrix_ne_zero_iff cs hij).1 h)⟩
    · exact ⟨hij, Or.inr ((cosMatrix_ne_zero_iff cs (Ne.symm hij)).1 h)⟩
  · rintro ⟨hij, h | h⟩
    · exact ⟨hij, Or.inl ((cosMatrix_ne_zero_iff cs hij).2 h)⟩
    · exact ⟨hij, Or.inr ((cosMatrix_ne_zero_iff cs (Ne.symm hij)).2 h)⟩

theorem cosMatrix_pos_of_adj [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (h : (coxeterGraph M).Adj i j) : 0 < cosMatrix M i j := by
  have hij : i ≠ j := (coxeterGraph M).ne_of_adj h
  have hne : cosMatrix M i j ≠ 0 := by
    rw [← supportGraph_cosMatrix cs] at h
    rcases (SimpleGraph.fromRel_adj _ i j).mp h with ⟨-, h' | h'⟩
    · exact h'
    · rwa [cosMatrix_isSymm.apply i j] at h'
  exact lt_of_le_of_ne (cosMatrix_nonneg cs i j) (Ne.symm hne)

theorem cosMatrix_eq_zero_of_colour_eq [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (h : χ.colour i = χ.colour j) : cosMatrix M i j = 0 := by
  rw [cosMatrix_apply]
  split_ifs with hij
  · rfl
  · rw [Glue.coxeterMatrix_eq_two_of_colour_eq χ hij h, cos_pi_div_two_nat]

theorem form_simpleRoot_of_ne [DecidableEq B] {i j : B} (hij : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cosMatrix M i j := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, cosMatrix_apply, ite_eq_right hij]

theorem mulVec_apply' {n : Type*} [Fintype n] (N : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    N.mulVec x i = ∑ j, N i j * x j := rfl

theorem bool_eq_of_ne_of_ne {x y c : Bool} (hx : x ≠ c) (hy : y ≠ c) : x = y := by
  cases x <;> cases y <;> cases c <;> simp_all

theorem mulVec_eq_sum_class [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (z : B → ℝ) (c : Bool) (k : B) (hk : χ.colour k ≠ c) :
    (cosMatrix M).mulVec z k =
      ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c), cosMatrix M k i * z i := by
  rw [mulVec_apply', ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => χ.colour i = c)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ χ.colour i = c), cosMatrix M k i * z i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [cosMatrix_eq_zero_of_colour_eq χ (bool_eq_of_ne_of_ne hk hi.2), zero_mul]
  rw [h0, add_zero]

end Matrix

section Plane

noncomputable def classVec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : B → ℝ)
    (c : Bool) : B →₀ ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c), z i • simpleRoot i

noncomputable def sqSum [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : B → ℝ)
    (c : Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c), z i * z i

theorem classVec_apply [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (z : B → ℝ) (c : Bool) (k : B) :
    classVec χ z c k = if χ.colour k = c then z k else 0 := by
  rw [classVec, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem form_simpleRoot_classVec [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) (c : Bool)
    (k : B) :
    CoxeterMatrix.geometricForm M (simpleRoot k) (classVec χ z c) =
      if χ.colour k = c then z k else -(μ * z k) := by
  rw [classVec, map_sum]
  simp only [map_smul, smul_eq_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · rw [Glue.geometricForm_simpleRoot_self, mul_one]
    · intro i hi hik
      rw [Finset.mem_filter] at hi
      rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hik) (hk.trans hi.2.symm),
        mul_zero]
    · intro hk'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) hk'
  · have h1 := congrFun hNz k
    rw [Pi.smul_apply, smul_eq_mul, mulVec_eq_sum_class χ z c k hk] at h1
    rw [← h1, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    have hki : k ≠ i := fun h => hk (h ▸ hi.2)
    rw [form_simpleRoot_of_ne hki]
    ring

theorem form_classVec_left [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : B → ℝ)
    (c : Bool) (y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (classVec χ z c) y =
      ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
        z i * CoxeterMatrix.geometricForm M (simpleRoot i) y := by
  rw [classVec, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem form_classVec_classVec [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) (c d : Bool) :
    CoxeterMatrix.geometricForm M (classVec χ z c) (classVec χ z d) =
      (if c = d then 1 else -μ) * sqSum χ z c := by
  rw [form_classVec_left, sqSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [form_simpleRoot_classVec χ hNz, hi.2]
  split_ifs <;> ring

theorem prod_apply_classVec_self [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) (c : Bool)
    (r : ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod c) (r • classVec χ z c) =
      -(r • classVec χ z c) := by
  rw [Bic.prod_apply']
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
      (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (r • classVec χ z c)) • simpleRoot i =
      (2 * r) • classVec χ z c := by
    conv_rhs => rw [classVec, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz, ite_eq_left hi.2, smul_smul]
    congr 1
    ring
  rw [hsum]
  module

theorem prod_apply_classVec_other [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hNz : (cosMatrix M).mulVec z = μ • z) {c d : Bool}
    (hdc : d ≠ c) (r : ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod c) (r • classVec χ z d) =
      r • classVec χ z d + (2 * μ) • (r • classVec χ z c) := by
  rw [Bic.prod_apply']
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = c),
      (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (r • classVec χ z d)) • simpleRoot i =
      (-(2 * μ * r)) • classVec χ z c := by
    conv_rhs => rw [classVec, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    have hid : χ.colour i ≠ d := fun h => hdc (h.symm.trans hi.2)
    rw [map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz, ite_eq_right hid, smul_smul]
    congr 1
    ring
  rw [hsum]
  module

theorem sqSum_pos [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {z : B → ℝ}
    (hz : ∀ i, 0 < z i) {c : Bool} {i0 : B} (hi0 : χ.colour i0 = c) : 0 < sqSum χ z c := by
  have hmem : i0 ∈ Finset.univ.filter (fun i => χ.colour i = c) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i0, hi0⟩
  have hle : z i0 * z i0 ≤ sqSum χ z c :=
    Finset.single_le_sum (f := fun i => z i * z i) (fun i _ => mul_self_nonneg (z i)) hmem
  have := mul_pos (hz i0) (hz i0)
  linarith

theorem isPlane_of_perron [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {z : B → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i)
    (hNz : (cosMatrix M).mulVec z = μ • z) {ib iw : B} (hb : χ.colour ib = true)
    (hw : χ.colour iw = false) (hadj : (coxeterGraph M).Adj ib iw) :
    ∃ a b : B →₀ ℝ, IsPlane cs χ a b μ := by
  have hμ : 0 < μ := by
    have h1 := congrFun hNz ib
    rw [Pi.smul_apply, smul_eq_mul, mulVec_apply'] at h1
    have hle : cosMatrix M ib iw * z iw ≤ ∑ j, cosMatrix M ib j * z j :=
      Finset.single_le_sum (f := fun j => cosMatrix M ib j * z j)
        (fun j _ => mul_nonneg (cosMatrix_nonneg cs ib j) (hz j).le) (Finset.mem_univ iw)
    have hp : 0 < cosMatrix M ib iw * z iw := mul_pos (cosMatrix_pos_of_adj cs hadj) (hz iw)
    have hpos : 0 < μ * z ib := by linarith
    exact pos_of_mul_pos_left hpos (hz ib).le
  have hS : 0 < sqSum χ z true := sqSum_pos χ hz hb
  have hSS : sqSum χ z false = sqSum χ z true := by
    have h1 := form_classVec_classVec χ hNz true false
    have h2 := form_classVec_classVec χ hNz false true
    rw [Glue.geometricForm_comm, h2] at h1
    simp only [Bool.false_eq_true, ite_false, Bool.true_eq_false] at h1
    have hμ' : -μ ≠ 0 := neg_ne_zero.2 hμ.ne'
    exact mul_left_cancel₀ hμ' h1
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = Real.sqrt (sqSum χ z true) := ⟨_, rfl⟩
  have hν : 0 < ν := by
    rw [hνdef]
    exact Real.sqrt_pos.2 hS
  have hνν : ν * ν = sqSum χ z true := by
    rw [hνdef]
    exact Real.mul_self_sqrt hS.le
  have hνi : 0 < ν⁻¹ := inv_pos.2 hν
  obtain ⟨a, ha⟩ : ∃ a : B →₀ ℝ, a = ν⁻¹ • classVec χ z true := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : B →₀ ℝ, b = ν⁻¹ • classVec χ z false := ⟨_, rfl⟩
  have hfa : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) a =
      ν⁻¹ * (if χ.colour k = true then z k else -(μ * z k)) := by
    intro k
    rw [ha, map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz]
  have hfb : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) b =
      ν⁻¹ * (if χ.colour k = false then z k else -(μ * z k)) := by
    intro k
    rw [hb', map_smul, smul_eq_mul, form_simpleRoot_classVec χ hNz]
  have hlin : ∀ s t k, CoxeterMatrix.geometricForm M (simpleRoot k) (s • a + t • b) =
      if χ.colour k = true then ν⁻¹ * z k * (s - μ * t) else ν⁻¹ * z k * (t - μ * s) := by
    intro s t k
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfa, hfb]
    cases χ.colour k
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      ring
    · simp only [Bool.true_eq_false, ite_false, ite_true]
      ring
  have hca : ∀ k, a k = ν⁻¹ * (if χ.colour k = true then z k else 0) := by
    intro k
    rw [ha, Finsupp.smul_apply, smul_eq_mul, classVec_apply]
  have hcb : ∀ k, b k = ν⁻¹ * (if χ.colour k = false then z k else 0) := by
    intro k
    rw [hb', Finsupp.smul_apply, smul_eq_mul, classVec_apply]
  have hcab : ∀ s t k, (s • a + t • b) k =
      if χ.colour k = true then s * (ν⁻¹ * z k) else t * (ν⁻¹ * z k) := by
    intro s t k
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hca, hcb]
    cases χ.colour k
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      ring
    · simp only [Bool.true_eq_false, ite_false, ite_true]
      ring
  have hform : ∀ c d : Bool, CoxeterMatrix.geometricForm M (ν⁻¹ • classVec χ z c)
      (ν⁻¹ • classVec χ z d) = ν⁻¹ * ν⁻¹ * ((if c = d then 1 else -μ) * sqSum χ z c) := by
    intro c d
    rw [map_smul, map_smul, LinearMap.smul_apply, form_classVec_classVec χ hNz, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
  have hνS : ν⁻¹ * ν⁻¹ * sqSum χ z true = 1 := by
    rw [← hνν]
    field_simp
  have haa : CoxeterMatrix.geometricForm M a a = 1 := by
    rw [ha, hform]
    simp only [ite_true, one_mul]
    exact hνS
  have hbb : CoxeterMatrix.geometricForm M b b = 1 := by
    rw [hb', hform]
    simp only [ite_true, one_mul]
    rw [hSS]
    exact hνS
  have hab : CoxeterMatrix.geometricForm M a b = -μ := by
    rw [ha, hb', hform]
    simp only [Bool.true_eq_false, ite_false]
    calc ν⁻¹ * ν⁻¹ * (-μ * sqSum χ z true) = -μ * (ν⁻¹ * ν⁻¹ * sqSum χ z true) := by ring
      _ = -μ := by rw [hνS, mul_one]
  have hne : a + b ≠ 0 := by
    intro h
    have h1 := hcab 1 1 ib
    rw [one_smul, one_smul, h, Finsupp.zero_apply, hb, ite_eq_left rfl, one_mul] at h1
    exact (mul_pos hνi (hz ib)).ne' h1.symm
  have hμ1 : μ < 1 := by
    have hp := Glue.geometricForm_pos cs (a + b) hne
    have hexp : CoxeterMatrix.geometricForm M (a + b) (a + b) =
        CoxeterMatrix.geometricForm M a a + CoxeterMatrix.geometricForm M a b +
          (CoxeterMatrix.geometricForm M b a + CoxeterMatrix.geometricForm M b b) := by
      simp only [map_add, LinearMap.add_apply]
      ring
    rw [hexp, haa, hbb, hab, Glue.geometricForm_comm b a, hab] at hp
    linarith
  refine ⟨a, b, ?_⟩
  exact
    { mu_pos := hμ
      mu_lt_one := hμ1
      indep := by
        intro s t h
        have h1 := hcab s t ib
        have h2 := hcab s t iw
        rw [h, Finsupp.zero_apply, hb, ite_eq_left rfl] at h1
        rw [h, Finsupp.zero_apply, hw, ite_eq_right Bool.false_ne_true] at h2
        have hpb : ν⁻¹ * z ib ≠ 0 := (mul_pos hνi (hz ib)).ne'
        have hpw : ν⁻¹ * z iw ≠ 0 := (mul_pos hνi (hz iw)).ne'
        exact ⟨(mul_eq_zero.1 h1.symm).resolve_right hpb, (mul_eq_zero.1 h2.symm).resolve_right hpw⟩
      form_aa := haa
      form_bb := hbb
      form_ab := hab
      black_a := by
        rw [ha]
        exact prod_apply_classVec_self cs χ hNz true ν⁻¹
      black_b := by
        rw [ha, hb']
        exact prod_apply_classVec_other cs χ hNz (c := true) (d := false) Bool.false_ne_true ν⁻¹
      white_b := by
        rw [hb']
        exact prod_apply_classVec_self cs χ hNz false ν⁻¹
      white_a := by
        rw [ha, hb']
        exact prod_apply_classVec_other cs χ hNz (c := false) (d := true) Bool.false_ne_true.symm ν⁻¹
      chamber := by
        intro s t
        show (∀ k, 0 < CoxeterMatrix.geometricForm M (simpleRoot k) (s • a + t • b)) ↔ _
        simp only [hlin]
        constructor
        · intro h
          have h1 := h ib
          have h2 := h iw
          rw [hb, ite_eq_left rfl] at h1
          rw [hw, ite_eq_right Bool.false_ne_true] at h2
          have hs := pos_of_mul_pos_right h1 (mul_pos hνi (hz ib)).le
          have ht := pos_of_mul_pos_right h2 (mul_pos hνi (hz iw)).le
          constructor <;> linarith
        · rintro ⟨h1, h2⟩ k
          split_ifs
          · exact mul_pos (mul_pos hνi (hz k)) (by linarith)
          · exact mul_pos (mul_pos hνi (hz k)) (by linarith) }

end Plane

theorem exists_plane' [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∃ i : B, ∀ j : B, j = i) ∨
      ∃ (a b : B →₀ ℝ) (μ : ℝ), IsPlane cs χ a b μ ∧ IsPerronValue (cosMatrix M) μ := by
  by_cases h1 : ∃ i : B, ∀ j : B, j = i
  · exact Or.inl h1
  right
  have : Nonempty B := hirr.1
  obtain ⟨i⟩ := hirr.1
  obtain ⟨j, hji⟩ : ∃ j : B, j ≠ i := by
    by_contra h
    exact h1 ⟨i, fun j => Classical.byContradiction fun hj => h ⟨j, hj⟩⟩
  obtain ⟨i0, j0, hadj⟩ : ∃ i0 j0 : B, (coxeterGraph M).Adj i0 j0 := by
    obtain ⟨w⟩ := hirr.2.preconnected i j
    cases w with
    | nil => exact absurd rfl hji
    | cons h _ => exact ⟨_, _, h⟩
  obtain ⟨ib, iw, hb, hw, hadj'⟩ : ∃ ib iw : B, χ.colour ib = true ∧ χ.colour iw = false ∧
      (coxeterGraph M).Adj ib iw := by
    have hne := Glue.colour_ne_of_adj χ hadj
    cases h : χ.colour i0
    · rw [h] at hne
      exact ⟨j0, i0, by simpa using hne.symm, h, hadj.symm⟩
    · rw [h] at hne
      exact ⟨i0, j0, h, by simpa using hne.symm, hadj⟩
  have hconn : (supportGraph (cosMatrix M)).Connected := by
    rw [supportGraph_cosMatrix cs]
    exact hirr.2
  obtain ⟨μ, z, hz, hNz, hmax, -⟩ :=
    Glue.perronFrobenius_symm (cosMatrix M) cosMatrix_isSymm (cosMatrix_nonneg cs) hconn
  obtain ⟨a, b, hP⟩ := isPlane_of_perron cs χ hz hNz hb hw hadj'
  exact ⟨a, b, μ, hP, z, hz, hNz, hmax⟩

end F9.Plane
end

section
namespace F9.Word

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem altProd_one {G : Type*} [Monoid G] (x y : G) : altProd x y 1 = x := mul_one x

theorem altProd_two {G : Type*} [Monoid G] (x y : G) : altProd x y 2 = x * y := by
  show x * (y * 1) = x * y
  rw [mul_one]

theorem altProd_add {G : Type*} [Monoid G] (x y : G) (m n : ℕ) :
    altProd x y (m + n) =
      altProd x y m * altProd (if Even m then x else y) (if Even m then y else x) n := by
  induction m generalizing x y with
  | zero =>
    rw [zero_add, Glue.altProd_zero, one_mul, ite_eq_left Even.zero, ite_eq_left Even.zero]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, Glue.altProd_succ, ih, Glue.altProd_succ, mul_assoc,
      PlaneAlg.ite_even_succ, PlaneAlg.ite_even_succ]

theorem altProd_succ_right {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (k + 1) = altProd x y k * (if Even k then x else y) := by
  rw [altProd_add x y k 1, altProd_one]

theorem altProd_two_mul {G : Type*} [Monoid G] (x y : G) (m : ℕ) :
    altProd x y (2 * m) = (x * y) ^ m := by
  induction m with
  | zero => rw [mul_zero, Glue.altProd_zero, pow_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Glue.altProd_succ, Glue.altProd_succ, ih, pow_succ',
      mul_assoc]

theorem prod_eq_of_unique [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B}
    (hi : ∀ j : B, j = i) (b : Bool) :
    χ.prod b = if χ.colour i = b then cs.simple i else 1 := by
  unfold Bicolouring.prod
  by_cases hb : χ.colour i = b
  · rw [ite_eq_left hb]
    have hs : Finset.univ.filter (fun j => χ.colour j = b) = {i} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩, fun x _ => hi x⟩
    refine (Finset.noncommProd_congr (g := cs.simple) hs (fun _ _ => rfl) _).trans ?_
    exact Finset.noncommProd_singleton _ _
  · rw [ite_eq_right hb]
    have hs : Finset.univ.filter (fun j => χ.colour j = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      rw [hi x] at hx
      exact hb hx
    refine (Finset.noncommProd_congr (g := cs.simple) hs (fun _ _ => rfl) _).trans ?_
    exact Finset.noncommProd_empty _ _

theorem longest_eq_simple [Finite W] (cs : CoxeterSystem M W) {i : B} (hi : ∀ j : B, j = i) :
    longest cs Set.univ = cs.simple i := by
  have hL : IsLongest cs Set.univ (cs.simple i) := by
    unfold IsLongest
    refine ⟨?_, fun s _ => ?_⟩
    · rw [Glue.parabolic_univ cs]
      exact Subgroup.mem_top _
    · rw [hi s, cs.simple_mul_simple_self, CoxeterSystem.length_one, cs.length_simple]
      exact Nat.one_pos
  exact (Glue.existsUnique_isLongest cs Set.univ).unique (Glue.isLongest_longest cs) hL

theorem awWord_rank_one' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (h : ∃ i : B, ∀ j : B, j = i) :
    χ.AWWord ∧ χ.order = 2 := by
  obtain ⟨i, hi⟩ := h
  have hw0 := longest_eq_simple cs hi
  have hc : χ.prod true * χ.prod false = cs.simple i ∧ χ.prod false * χ.prod true = cs.simple i := by
    rw [prod_eq_of_unique cs χ hi true, prod_eq_of_unique cs χ hi false]
    cases χ.colour i <;> simp
  have hord : χ.order = 2 := by
    unfold Bicolouring.order
    rw [hc.1]
    exact Glue.orderOf_simple cs i
  refine ⟨?_, hord⟩
  unfold Bicolouring.AWWord
  rw [hord, altProd_two, altProd_two, hc.1, hc.2, hw0]
  exact ⟨rfl, rfl⟩

theorem three_le_of_isPlane [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {p : ℕ} (hP : IsPlane cs χ a b (Real.cos (Real.pi / p))) : 3 ≤ p := by
  by_contra hlt
  have h3 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · have h := hP.mu_lt_one
    rw [Nat.cast_zero, div_zero, Real.cos_zero] at h
    exact lt_irrefl _ h
  · have h := hP.mu_pos
    rw [Nat.cast_one, div_one, Real.cos_pi] at h
    linarith
  · have h := hP.mu_pos
    rw [Nat.cast_ofNat, Real.cos_pi_div_two] at h
    exact lt_irrefl _ h

theorem planeSeq_values (q : ℕ) (hq : 1 ≤ q) :
    planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) q = 1 ∧
      planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (q + 1) = 0 ∧
      planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (q + 1 + 1) = -1 := by
  set θ := Real.pi / ((q + 1 : ℕ) : ℝ) with hθ
  have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hq1 : (1 : ℝ) < ((q + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    push_cast
    linarith
  have hθpos : 0 < θ := div_pos Real.pi_pos hpos
  have hθlt : θ < Real.pi := by
    rw [hθ]
    exact div_lt_self Real.pi_pos hq1
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hpθ : ((q + 1 : ℕ) : ℝ) * θ = Real.pi := by
    rw [hθ]
    field_simp
  have hqθ : (q : ℝ) * θ = Real.pi - θ := by
    have e : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
    rw [e] at hpθ
    linarith
  have hq2θ : ((q + 1 + 1 : ℕ) : ℝ) * θ = Real.pi + θ := by
    have e : ((q + 1 + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e, add_mul, hpθ, one_mul]
  have e0 := PlaneAlg.planeSeq_mul_sin' θ q
  have e1 := PlaneAlg.planeSeq_mul_sin' θ (q + 1)
  have e2 := PlaneAlg.planeSeq_mul_sin' θ (q + 1 + 1)
  rw [hqθ, Real.sin_pi_sub] at e0
  rw [hpθ, Real.sin_pi] at e1
  rw [hq2θ, Real.sin_add, Real.sin_pi, Real.cos_pi] at e2
  refine ⟨?_, ?_, ?_⟩
  · exact mul_right_cancel₀ hs.ne' (e0.trans (one_mul _).symm)
  · exact (mul_eq_zero.mp e1).resolve_right hs.ne'
  · exact mul_right_cancel₀ hs.ne' (by rw [e2]; ring)

theorem planeSeq_not_period (q m : ℕ) (hm0 : 0 < m) (hm : m < q + 1) :
    ¬ (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) = 0 ∧
      planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) = 1) := by
  rintro ⟨h0, h1⟩
  set θ := Real.pi / ((q + 1 : ℕ) : ℝ) with hθ
  have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hq1 : (1 : ℝ) < ((q + 1 : ℕ) : ℝ) := by
    have h1q : 1 ≤ q := by omega
    have : (1 : ℝ) ≤ q := by exact_mod_cast h1q
    push_cast
    linarith
  have hθpos : 0 < θ := div_pos Real.pi_pos hpos
  have hθlt : θ < Real.pi := by
    rw [hθ]
    exact div_lt_self Real.pi_pos hq1
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have e0 := PlaneAlg.planeSeq_mul_sin' θ (2 * m)
  have e1 := PlaneAlg.planeSeq_mul_sin' θ (2 * m + 1)
  rw [h0, zero_mul] at e0
  rw [h1, one_mul] at e1
  have hcast : ((2 * m + 1 : ℕ) : ℝ) * θ = ((2 * m : ℕ) : ℝ) * θ + θ := by push_cast; ring
  rw [hcast, Real.sin_add, ← e0, zero_mul, zero_add] at e1
  have hc : Real.cos (((2 * m : ℕ) : ℝ) * θ) = 1 :=
    mul_right_cancel₀ hs.ne' (e1.symm.trans (one_mul _).symm)
  have hxpos : 0 < ((2 * m : ℕ) : ℝ) * θ := by
    have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    exact mul_pos this hθpos
  have hxlt : ((2 * m : ℕ) : ℝ) * θ < 2 * Real.pi := by
    have hmr : (m : ℝ) < (q : ℝ) + 1 := by exact_mod_cast hm
    rw [hθ, ← mul_div_assoc, div_lt_iff₀ hpos]
    push_cast
    nlinarith [Real.pi_pos]
  have hx0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hxlt).mp hc
  linarith

theorem add_mem_openChamber [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) : a + b ∈ openChamber M := by
  have h := (hP.chamber 1 1).mpr ⟨by linarith [hP.mu_lt_one], by linarith [hP.mu_lt_one]⟩
  rwa [one_smul, one_smul] at h

theorem eq_longest_of_apply_neg [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ openChamber M) {w : W} (hw : CoxeterSystem.geometricRepresentation cs w x = -x) :
    w = longest cs Set.univ := by
  have h1 := Set.mem_image_of_mem
    (fun y => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) y) hx
  rw [Glue.longest_openChamber_univ cs] at h1
  have h2 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w) x ∈ openChamber M := by
    rw [Glue.geometricRepresentation_mul_apply, hw, map_neg]
    exact h1
  have h3 := Glue.eq_one_of_mem_openChamber cs hx h2
  rw [eq_inv_of_mul_eq_one_right h3, Glue.longest_inv]

theorem black_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) {q : ℕ}
    (h0 : planeSeq μ q = 1) (h1 : planeSeq μ (q + 1) = 0) (h2 : planeSeq μ (q + 1 + 1) = -1) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (q + 1)) (a + b) =
      -(a + b) := by
  have hB := PlaneAlg.altProd_apply_black' cs χ hP (q + 1)
  have hB' := PlaneAlg.altProd_apply_black' cs χ hP q
  rw [h1, h2] at hB
  rw [h0, h1] at hB'
  rw [PlaneAlg.ite_even_succ] at hB
  by_cases hq : Even q
  · rw [ite_eq_left hq] at hB hB'
    have ha : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod true) (χ.prod false) (q + 1)) a = -b := by
      rw [altProd_succ_right, ite_eq_left hq, Glue.geometricRepresentation_mul_apply, hP.black_a, map_neg,
        hB']
      module
    rw [map_add, ha, hB]
    module
  · rw [ite_eq_right hq] at hB hB'
    have hb : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod true) (χ.prod false) (q + 1)) b = -b := by
      rw [altProd_succ_right, ite_eq_right hq, Glue.geometricRepresentation_mul_apply, hP.white_b, map_neg,
        hB']
      module
    rw [map_add, hB, hb]
    module

theorem white_neg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {μ : ℝ} (hP : IsPlane cs χ a b μ) {q : ℕ}
    (h0 : planeSeq μ q = 1) (h1 : planeSeq μ (q + 1) = 0) (h2 : planeSeq μ (q + 1 + 1) = -1) :
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod false) (χ.prod true) (q + 1)) (a + b) =
      -(a + b) := by
  have hW := PlaneAlg.altProd_apply_white' cs χ hP (q + 1)
  have hW' := PlaneAlg.altProd_apply_white' cs χ hP q
  rw [h1, h2] at hW
  rw [h0, h1] at hW'
  rw [PlaneAlg.ite_even_succ] at hW
  by_cases hq : Even q
  · rw [ite_eq_left hq] at hW hW'
    have hb : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod false) (χ.prod true) (q + 1)) b = -a := by
      rw [altProd_succ_right, ite_eq_left hq, Glue.geometricRepresentation_mul_apply, hP.white_b, map_neg,
        hW']
      module
    rw [map_add, hW, hb]
    module
  · rw [ite_eq_right hq] at hW hW'
    have ha : CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod false) (χ.prod true) (q + 1)) a = -a := by
      rw [altProd_succ_right, ite_eq_right hq, Glue.geometricRepresentation_mul_apply, hP.black_a, map_neg,
        hW']
      module
    rw [map_add, ha, hW]
    module

theorem order_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {q : ℕ} (hP : IsPlane cs χ a b (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))))
    (hX : altProd (χ.prod true) (χ.prod false) (q + 1) = longest cs Set.univ)
    (hY : altProd (χ.prod false) (χ.prod true) (q + 1) = longest cs Set.univ) :
    χ.order = q + 1 := by
  unfold Bicolouring.order
  rw [orderOf_eq_iff (Nat.succ_pos q)]
  refine ⟨?_, fun m hm hm0 hcm => ?_⟩
  · rw [← altProd_two_mul, two_mul, altProd_add]
    by_cases he : Even (q + 1)
    · rw [ite_eq_left he, ite_eq_left he, hX, Glue.longest_mul_self]
    · rw [ite_eq_right he, ite_eq_right he, hX, hY, Glue.longest_mul_self]
  · rw [← altProd_two_mul] at hcm
    have hB := PlaneAlg.altProd_apply_black' cs χ hP (2 * m)
    rw [ite_eq_left (even_two_mul m), hcm, Glue.geometricRepresentation_one_apply] at hB
    have hz : (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) - 1) • a +
        planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) • b = 0 := by
      have e : (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) - 1) • a +
          planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) • b =
          (planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m + 1) • a +
            planeSeq (Real.cos (Real.pi / ((q + 1 : ℕ) : ℝ))) (2 * m) • b) - a := by
        module
      rw [e, ← hB, sub_self]
    obtain ⟨hs, ht⟩ := hP.indep _ _ hz
    exact planeSeq_not_period q m hm0 hm ⟨ht, by linarith⟩

theorem awWord_of_plane' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} {p : ℕ} (hP : IsPlane cs χ a b (Real.cos (Real.pi / p))) :
    χ.AWWord ∧ χ.order = p := by
  have hp3 := three_le_of_isPlane cs χ hP
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨h0, h1, h2⟩ := planeSeq_values q (by omega)
  have hC := add_mem_openChamber cs χ hP
  have hX := eq_longest_of_apply_neg cs hC (black_neg cs χ hP h0 h1 h2)
  have hY := eq_longest_of_apply_neg cs hC (white_neg cs χ hP h0 h1 h2)
  have hord := order_eq cs χ hP hX hY
  refine ⟨?_, hord⟩
  unfold Bicolouring.AWWord
  rw [hord]
  exact ⟨hX, hY⟩

end F9.Word
end

section
namespace F9.Iota

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot' [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) := by
  obtain ⟨j, hj⟩ := (Glue.longest_roots_univ cs).2 i
  have h1 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot j) := by
    rw [hj, Glue.geometricRepresentation_simple_simpleRoot]
  have h2 := Glue.conj_eq_of_root_eq cs h1
  rw [Glue.longest_inv, (Glue.opp_univ_spec cs).2.1 i, CoxeterSystem.inv_simple,
    CoxeterSystem.simple_mul_simple_self, one_mul] at h2
  rw [hj, Glue.simple_injective cs h2]

theorem opp_univ_involutive' [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j := by
  exact ⟨(Glue.opp_univ_spec cs).1, (Glue.opp_univ_spec cs).2.2⟩

end F9.Iota
end

section
namespace F9.L0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem sum_smul_simpleRoot_apply [DecidableEq B] (S : Finset B) (c : B → ℝ) (k : B) :
    (∑ i ∈ S, c i • simpleRoot i) k = if k ∈ S then c k else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

theorem lemma0_fix' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) :
    v = 0 := by
  classical
  have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod false) v =
      CoxeterSystem.geometricRepresentation cs (χ.prod true) v := by
    have h := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod true)) hv
    rw [← Glue.geometricRepresentation_mul_apply, ← mul_assoc, Bic.prod_mul_self', one_mul] at h
    exact h
  rw [Bic.prod_apply', Bic.prod_apply', sub_right_inj] at h1
  have hk : ∀ k, CoxeterMatrix.geometricForm M (simpleRoot k) v = 0 := by
    intro k
    have h2 := congrArg (fun f : B →₀ ℝ => f k) h1
    rw [sum_smul_simpleRoot_apply, sum_smul_simpleRoot_apply] at h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    cases hc : χ.colour k
    · have hn : ¬ χ.colour k = true := by simp [hc]
      rw [ite_eq_left hc, ite_eq_right hn] at h2
      linarith
    · have hn : ¬ χ.colour k = false := by simp [hc]
      rw [ite_eq_right hn, ite_eq_left hc] at h2
      linarith
  exact F8.CH.eq_zero_of_form_simpleRoot_eq_zero (fun u hu => Glue.geometricForm_pos cs u hu) hk

end F9.L0
end

section
namespace F9

attribute [local instance high] Finset.decidableDforallFinset

section IOTA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) := by
  exact Iota.longest_simpleRoot' cs i

theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j := by
  exact Iota.opp_univ_involutive' cs

end IOTA

section L0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) :
    v = 0 := by
  exact L0.lemma0_fix' cs χ v hv

end L0

section AW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) : χ.AWWord := by
  classical
  rcases Plane.exists_plane' cs hirr χ with h1 | ⟨a, b, μ, hP, -⟩
  · exact (Word.awWord_rank_one' cs χ h1).1
  · obtain ⟨p, -, rfl⟩ := Angle.angle' cs χ hP
    exact (Word.awWord_of_plane' cs χ hP).1

end AW

section CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  have := hirr.1
  exact Glue.cc_of_awWord cs χ (lemmaAW_word cs hirr χ)

end CC

end F9
end

section
namespace F16

open _root_.F16

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F9.Glue.geometricForm_comm (M := M) u v

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F9.Glue.geometricForm_simpleRoot_self (M := M) i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Glue.geometricRepresentation_simple_apply cs i v

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F9.Glue.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F9.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F9.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F9.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F9.Glue.geometricRepresentation_apply_inv_apply cs w v

theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F9.Glue.geometricRepresentation_apply_injective cs w

theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F9.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 :=
  F9.Glue.geometricForm_root_self cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F9.Glue.simpleRoot_apply_self i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F9.Glue.simpleRoot_mem_roots cs i

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F9.Glue.root_ne_zero cs hβ

theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F9.Glue.geometricRepresentation_mem_roots cs w hβ

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F9.Glue.neg_mem_roots_iff cs β

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F9.Glue.nonneg_of_length_lt cs w i h

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F9.Glue.conj_eq_of_root_eq cs h

theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F9.Glue.geometricForm_pos cs v hv

end F8Lemmas

section F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem lemma0_fix [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v = v) : v = 0 :=
  F9.lemma0_fix cs (toF9 χ) v hv

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

end F9Lemmas

end Glue

end F16
end

section
namespace F16

open _root_.F16

namespace CpfApi

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] AtomOf.linearOrder

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i := by
  unfold aPos positiveRoots roots
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨⟨w, i, rfl⟩, hn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hn⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨⟨w, i, rfl⟩, hn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hn⟩
    · exact Or.inr ⟨i, rfl⟩

end Exports

end CpfApi

end F16
end

section
namespace F16

open _root_.F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] AtomOf.linearOrder

section API

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i := by
  exact CpfApi.mem_aPos cs a

end API

end F16
end

section
namespace F16

open _root_.F16

namespace Opt

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] AtomOf.linearOrder

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  have hinj : Function.Injective
      ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact Glue.lemma0_fix cs χ v hv.symm
  have hsurj : Function.Surjective
      ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) :=
    LinearMap.injective_iff_surjective.1 hinj
  refine ⟨⟨hinj, hsurj⟩, fun a => ?_⟩
  obtain ⟨x, hx⟩ := hsurj a
  rw [LinearMap.sub_apply, LinearMap.id_apply] at hx
  exact Classical.epsilon_spec (p := fun x : B →₀ ℝ =>
    x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) ⟨x, hx⟩

end Exports

end Opt

end F16
end

section
namespace F16

open _root_.F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] AtomOf.linearOrder

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  exact Opt.one_sub_cox_bijective cs χ

end OPT

end F16
end

section
namespace F20

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

def ofF16 {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F16.Glue.geometricForm_comm (M := M) u v

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F16.Glue.geometricForm_simpleRoot_self (M := M) i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F16.Glue.geometricRepresentation_simple_apply cs i v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F16.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F16.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F16.Glue.geometricRepresentation_apply_inv_apply cs w v

theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F16.Glue.geometricRepresentation_apply_injective cs w

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F16.Glue.simpleRoot_apply_self i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F16.Glue.simpleRoot_mem_roots cs i

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F16.Glue.root_ne_zero cs hβ

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F9.Glue.root_nonneg_or_nonpos cs

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F16.Glue.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ l, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) l ≤ 0 :=
  F9.Glue.nonpos_of_length_gt cs w i h

theorem conj_eq_of_root_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ :=
  F16.Glue.conj_eq_of_root_eq cs h

theorem longest_inv [Finite W] (cs : CoxeterSystem M W) :
    (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  F9.Glue.longest_inv cs

theorem longest_roots_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs =
        {β | β ∈ roots cs ∧ ∀ i, β i ≤ 0} ∧
      ∀ i : B, ∃ j : B,
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot j :=
  F9.Glue.longest_roots_univ cs

end F8Lemmas

section F9Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
      -simpleRoot (opp cs Set.univ i) :=
  F9.longest_simpleRoot cs i

theorem opp_univ_involutive [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      ∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j :=
  F9.opp_univ_involutive cs

theorem lemmaCC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) :=
  F9.lemmaCC cs hirr (F16.Glue.toF9 (toF16 χ))

theorem lemmaAW_word [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    F9.altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
      F9.altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ :=
  F9.lemmaAW_word cs hirr (F16.Glue.toF9 (toF16 χ))

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF16 χ) hij h

theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 (toF16 χ)) b v

theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' cs (F16.Glue.toF9 (toF16 χ)) b

end F9Lemmas

section F16Lemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i :=
  F16.mem_aPos cs a

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  F16.one_sub_cox_bijective cs (toF16 χ)

theorem xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (one_sub_cox_bijective cs χ).2 a

theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a := by
  constructor
  · rintro rfl
    exact xv_sub cs χ a
  · intro h
    apply (one_sub_cox_bijective cs χ).1.1
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [xv_sub cs χ a, h]

end F16Lemmas

section NewLemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem wordProd_classList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    cs.wordProd (classList χ e) = χ.prod e := by
  have key : ∀ (X : Multiset W) (l : List W) (hX : X = (l : Multiset W))
      (comm : {x | x ∈ X}.Pairwise Commute), X.noncommProd comm = l.prod := by
    intro X l hX comm
    subst hX
    exact Multiset.noncommProd_coe l comm
  unfold classList Bicolouring.prod _root_.F16.Bicolouring.prod Finset.noncommProd
  exact (key _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _).symm

theorem wordProd_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    cs.wordProd (awList χ e k) = F9.altProd (χ.prod e) (χ.prod (!e)) k := by
  induction k generalizing e with
  | zero =>
    simp only [awList, CoxeterSystem.wordProd_nil]
    rfl
  | succ k ih =>
    simp only [awList, CoxeterSystem.wordProd_append, wordProd_classList, ih, F9.Glue.altProd_succ,
      Bool.not_not]

theorem wordProd_awList_order [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (e : Bool) : cs.wordProd (awList χ e χ.order) = longest cs Set.univ := by
  rw [wordProd_awList]
  cases e
  · exact (lemmaAW_word cs hirr χ).2
  · exact (lemmaAW_word cs hirr χ).1

end NewLemmas

end Glue

end F20
end

section
namespace F26

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

abbrev Bicolouring (cs : CoxeterSystem M W) := _root_.F26.Bicolouring cs

noncomputable abbrev Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  _root_.F16.Bicolouring.prod (cs := cs) ⟨χ.colour, χ.comm⟩ b

noncomputable def Bicolouring.order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  orderOf (χ.prod true * χ.prod false)

end Coxeter

section CoxeterAW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end CoxeterAW

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

export _root_.F9 (positiveRoots)

end Roots

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (IsIrreducible)

end NewDefs

section NewF20

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = e)).toList

export _root_.F26 (awList)

end NewF20

end F26
end

section
namespace F44

namespace Bridge

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def to20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem xv_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a :=
  (F16.one_sub_cox_bijective cs χ).2 a

theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a :=
  F20.Glue.xv_eq_iff cs (to20 χ) a y

end Bridge

end F44
end

section
namespace F44

namespace Orth

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem xv_add [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    xv χ (a + b) = xv χ a + xv χ b := by
  have ha := Bridge.xv_sub cs χ a
  have hb := Bridge.xv_sub cs χ b
  have key : ∀ x y z w : B →₀ ℝ, x + y - (z + w) = (x - z) + (y - w) := fun x y z w => by abel
  rw [Bridge.xv_eq_iff, map_add, key, ha, hb]

theorem xv_smul [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r : ℝ) (a : B →₀ ℝ) :
    xv χ (r • a) = r • xv χ a := by
  rw [Bridge.xv_eq_iff, map_smul, ← smul_sub, Bridge.xv_sub]

end Orth

end F44
end

section
namespace F50

namespace LemmaD

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Internal

open Classical

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : Bicolouring cs)

theorem prod_mul_self_eq (b : Bool) : χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' _ (F16.Glue.toF9 χ) b

end Internal

end LemmaD

end F50
end

section
namespace F19

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F8.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

export _root_.F9 (positiveRoots)

end Roots

section Graphs

def coxeterGraph {B : Type*} (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end Graphs

end F19
end

section
namespace F8.Inv

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  Finsupp.single_eq_of_ne h

theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := by
  intro l
  by_cases h : l = i
  · subst h
    rw [Bridge.simpleRoot_apply_self]
    exact zero_le_one
  · rw [simpleRoot_apply_of_ne h]

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  ⟨Bridge.simpleRoot_mem_roots cs i, isNonneg_simpleRoot i⟩

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have := h i
  rw [Finsupp.neg_apply, Bridge.simpleRoot_apply_self] at this
  linarith

theorem neg_cos_diag (i : B) : -Real.cos (Real.pi / M i i) = 1 := by
  have h := Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i i
  rw [Bridge.geometricForm_simpleRoot_self] at h
  exact h.symm

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i := by
  have hβeq : β = Finsupp.single i (β i) := by
    ext l
    by_cases h : l = i
    · subst h
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h, hsupp l h]
  have hform : CoxeterMatrix.geometricForm M β β = 1 := by
    obtain ⟨w, j, hw⟩ := hβ
    rw [← hw]
    exact Bridge.geometricForm_root_self cs w j
  rw [hβeq, Bridge.geometricForm_single_single, neg_cos_diag, mul_one] at hform
  have h0 : 0 ≤ β i := hnn i
  have h1 : β i = 1 := by nlinarith
  rw [hβeq, h1]
  rfl

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v := by
  rw [← Bridge.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    Bridge.geometricRepresentation_one_apply]

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l := by
  rw [Bridge.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    simpleRoot_apply_of_ne h, smul_eq_mul, mul_zero, sub_zero]

theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (hT : TitsFacts cs) (i : B)
    {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i := by
  obtain ⟨hroot, hnn⟩ := hβ
  have hex : ∃ l, l ≠ i ∧ β l ≠ 0 := by
    by_contra hcon
    refine hne (eq_simpleRoot_of_support cs hroot hnn i fun l hl => ?_)
    by_contra hl0
    exact hcon ⟨l, hl, hl0⟩
  obtain ⟨l, hli, hl0⟩ := hex
  have hlpos : 0 < β l := lt_of_le_of_ne (hnn l) (Ne.symm hl0)
  have hroot' := Bridge.geometricRepresentation_mem_roots cs (cs.simple i) hroot
  have hcoord : 0 < CoxeterSystem.geometricRepresentation cs (cs.simple i) β l := by
    rw [simple_apply_apply_of_ne cs i β hli]
    exact hlpos
  have hnn' : IsNonneg (CoxeterSystem.geometricRepresentation cs (cs.simple i) β) := by
    rcases (hT.2.2 _ hroot').1 with h | h
    · exact h
    · exact absurd (h l) (not_le.mpr hcoord)
  refine ⟨⟨hroot', hnn'⟩, ?_⟩
  intro heq
  have hβ' : β = -simpleRoot i := by
    have := congrArg (CoxeterSystem.geometricRepresentation cs (cs.simple i)) heq
    rw [simple_apply_simple_apply, Bridge.geometricRepresentation_simple_simpleRoot] at this
    exact this
  rw [hβ'] at hnn
  exact not_isNonneg_neg_simpleRoot i hnn

end F8.Inv
end

section
namespace F19.Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

end Bridges

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F8.Bridge.geometricRepresentation_inv_apply_apply cs w v

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F8.Bridge.simpleRoot_apply_self i

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F8.Bridge.geometricRepresentation_mem_roots cs w hβ

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F8.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F8.neg_mem_roots_iff cs β

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i :=
  F8.Inv.eq_simpleRoot_of_support cs hβ hnn i hsupp

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F8.Inv.simple_apply_apply_of_ne cs i v h

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F8.Inv.simpleRoot_mem_positiveRoots cs i

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F8.CH.form_eq_sum (M := M) v x

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  F8.PD.coxeterGraph_adj_iff

end F8Lemmas

section New

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  rw [geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot_apply_self,
    smul_eq_mul, mul_one]

theorem mem_positiveRoots_of_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : 0 < β i) : β ∈ positiveRoots cs := by
  refine ⟨hβ, ?_⟩
  rcases (root_nonneg_or_nonpos cs β hβ).1 with h | h
  · exact h
  · exact absurd (h i) (not_le.mpr hi)

theorem neg_mem_positiveRoots_of_neg (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : β i < 0) : -β ∈ positiveRoots cs := by
  refine mem_positiveRoots_of_pos cs ((neg_mem_roots_iff cs β).mpr hβ) (i := i) ?_
  rw [Finsupp.neg_apply]
  linarith

theorem geometricForm_simpleRoot_of_eq_two {i j : B} (h : M i j = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  simp [Real.cos_pi_div_two]

theorem eq_two_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) : M i j = 2 := by
  by_contra h2
  exact h (coxeterGraph_adj_iff.mpr ⟨hij, h2⟩)

theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (eq_two_of_not_adj hij h)

end New

end F19.Glue
end

section
namespace F19

namespace Supp

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem neg_mem_positiveRoots_of_nonpos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnp : ∀ i, β i ≤ 0) : -β ∈ positiveRoots cs := by
  refine ⟨(Glue.neg_mem_roots_iff cs β).mpr hβ, ?_⟩
  intro i
  rw [Finsupp.neg_apply]
  linarith [hnp i]

theorem form_simpleRoot_eq_apply_of_indep {β : B →₀ ℝ} {j : B} (hj : β j ≠ 0)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot j) β = β j := by
  rw [Glue.geometricForm_comm, Glue.form_eq_sum, Finset.sum_eq_single j]
  · rw [Glue.geometricForm_simpleRoot_self, mul_one]
  · intro k hk hkj
    rw [Glue.geometricForm_simpleRoot_of_not_adj hkj
      (hind k j (Finsupp.mem_support_iff.mp hk) hj), mul_zero]
  · intro hj'
    exact absurd (Finsupp.mem_support_iff.mpr hj) hj'

theorem supp_c_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    ∃ k, β = simpleRoot k := by
  obtain ⟨hroot, hnn⟩ := (Glue.mem_positiveRoots_iff cs β).mp hβ
  have hne0 : β ≠ 0 := Glue.root_ne_zero cs hroot
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (by ext a; simp [h a])
  have hjpos : 0 < β j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
  have hγroot : CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ roots cs :=
    Glue.geometricRepresentation_mem_roots cs _ hroot
  have hγj : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j = -β j := by
    rw [Glue.simple_apply_apply_self, form_simpleRoot_eq_apply_of_indep hj hind]
    ring
  have hγneg : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j < 0 := by
    rw [hγj]
    linarith
  have hneg : -CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs :=
    Glue.neg_mem_positiveRoots_of_neg cs hγroot hγneg
  refine ⟨j, Glue.eq_simpleRoot_of_support cs hroot hnn j ?_⟩
  intro l hl
  have h1 : 0 ≤ (-CoxeterSystem.geometricRepresentation cs (cs.simple j) β) l :=
    ((Glue.mem_positiveRoots_iff cs _).mp hneg).2 l
  rw [Finsupp.neg_apply, Glue.simple_apply_apply_of_ne cs j β hl] at h1
  linarith [hnn l]

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem supp_c (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  intro β hβ hind
  rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · obtain ⟨k, hk⟩ := supp_c_pos cs ((Glue.mem_positiveRoots_iff cs β).mpr ⟨hβ, hnn⟩) hind
    exact ⟨k, Or.inl hk⟩
  · have hind' : ∀ i j, (-β) i ≠ 0 → (-β) j ≠ 0 → ¬ (coxeterGraph M).Adj i j := by
      intro i j hi hj
      rw [Finsupp.neg_apply, neg_ne_zero] at hi hj
      exact hind i j hi hj
    obtain ⟨k, hk⟩ := supp_c_pos cs (neg_mem_positiveRoots_of_nonpos cs hβ hnp) hind'
    refine ⟨k, Or.inr ?_⟩
    rw [← hk, neg_neg]

end Exports

end Supp

end F19
end

section
namespace F19

section SUPPD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem supp_c [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  exact F19.Supp.supp_c cs

end SUPPD

end F19
end

section
namespace F26

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

theorem apply_simpleRoot_mem_roots (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs := ⟨w, i, rfl⟩

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

end Bridges

section NonRfl

theorem noncommProd_eq_prod_toList {α β : Type*} [Monoid β] (s : Finset α) (f : α → β) (comm) :
    s.noncommProd f comm = (s.toList.map f).prod := by
  have key : ∀ (m : Multiset β) (h : {x | x ∈ m}.Pairwise Commute), m = ↑(s.toList.map f) →
      m.noncommProd h = (s.toList.map f).prod := by
    intro m h e
    subst e
    exact Multiset.noncommProd_coe _ _
  exact key _ _ (by rw [← Finset.coe_toList s]; rfl)

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    χ.prod e * χ.prod e = 1 :=
  F9.Bic.prod_mul_self' cs (toF9 χ) e

theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (toF9 χ) e v

end NonRfl

section NonRflType

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prod_eq_wordProd_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    χ.prod e = cs.wordProd (classList χ e) := by
  unfold Bicolouring.prod classList
  exact noncommProd_eq_prod_toList _ _ _

end NonRflType

section Words

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem nodup_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    (classList χ e).Nodup :=
  Finset.nodup_toList _

theorem awList_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    awList χ e 0 = [] := rfl

theorem awList_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    awList χ e (k + 1) = classList χ e ++ awList χ (!e) k := rfl

end Words

section Restated

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F19.Glue.geometricForm_simpleRoot_self (M := M) i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F19.Glue.geometricRepresentation_simple_apply cs i v

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F19.Glue.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F19.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F19.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F19.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F19.Glue.root_nonneg_or_nonpos cs

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F8.nonneg_of_length_lt cs w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ l, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) l ≤ 0 :=
  F8.nonpos_of_length_gt cs w i h

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F19.Glue.simpleRoot_mem_positiveRoots cs i

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F19.Glue.form_eq_sum (M := M) v x

theorem simple_apply_simpleRoot_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : j ≠ i) (h : χ.colour j = χ.colour i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot i) = simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij h, mul_zero,
    zero_smul, sub_zero]

theorem prod_apply_simpleRoot_of_colour_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot i) = -simpleRoot i := by
  rw [prod_apply, Finset.sum_eq_single i]
  · rw [geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro j hj hji
    rw [geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji ((Finset.mem_filter.mp hj).2.trans hi.symm), mul_zero,
      zero_smul]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h

end Restated

section AltProd

theorem altProd_inv {G : Type*} [Group G] (x y : G) (hx : x * x = 1) (hy : y * y = 1) (k : ℕ) :
    (F9.altProd x y k)⁻¹ = F9.altProd (if Even k then y else x) (if Even k then x else y) k := by
  induction k generalizing x y with
  | zero => exact inv_one
  | succ k ih =>
    show (x * F9.altProd y x k)⁻¹ = _
    rw [mul_inv_rev, ih y x hy hx, inv_eq_of_mul_eq_one_right hx]
    rcases Nat.even_or_odd k with hk | hk
    · have h1 : ¬ Even (k + 1) := fun h => (Nat.even_add_one.mp h) hk
      rw [if_pos hk, if_pos hk, if_neg h1, if_neg h1, F9.Word.altProd_succ_right, if_pos hk]
    · have h0 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      have h1 : Even (k + 1) := Nat.even_add_one.mpr h0
      rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, F9.Word.altProd_succ_right, if_neg h0]

end AltProd

end Glue

end F26
end

section
namespace F26

namespace Crit

section Steps

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem wordProd_take_succ (cs : CoxeterSystem M W) (l : List B) (j : ℕ) (hj : j < l.length) :
    cs.wordProd (l.take (j + 1)) = cs.wordProd (l.take j) * cs.simple l[j] := by
  rw [← List.take_concat_get' l j hj, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_nil, mul_one]

theorem length_take_of_le (l : List B) (j : ℕ) (hj : j ≤ l.length) : (l.take j).length = j := by
  rw [List.length_take, min_eq_left hj]

end Steps

section Forward

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_positiveRoots_of_isReduced (cs : CoxeterSystem M W) (l : List B) (hred : cs.IsReduced l)
    (j : ℕ) (hj : j < l.length) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
      positiveRoots cs := by
  have h1 : cs.length (cs.wordProd (l.take (j + 1))) = (l.take (j + 1)).length := hred.take (j + 1)
  rw [length_take_of_le l (j + 1) (Nat.succ_le_of_lt hj), wordProd_take_succ cs l j hj] at h1
  have h2 : cs.length (cs.wordProd (l.take j)) ≤ (l.take j).length := cs.length_wordProd_le (l.take j)
  rw [length_take_of_le l j (Nat.le_of_lt hj)] at h2
  have hlt : cs.length (cs.wordProd (l.take j)) < cs.length (cs.wordProd (l.take j) * cs.simple l[j]) := by
    omega
  exact (Glue.mem_positiveRoots_iff cs _).2
    ⟨Glue.apply_simpleRoot_mem_roots cs _ _, Glue.nonneg_of_length_lt cs _ _ hlt⟩

end Forward

section Backward

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem length_wordProd_take_of_pos (cs : CoxeterSystem M W) (l : List B)
    (hpos : ∀ j (hj : j < l.length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
        positiveRoots cs) :
    ∀ j, j ≤ l.length → cs.length (cs.wordProd (l.take j)) = j := by
  intro j
  induction j with
  | zero =>
    intro _
    show cs.length (cs.wordProd []) = 0
    rw [CoxeterSystem.wordProd_nil, CoxeterSystem.length_one]
  | succ j ih =>
    intro hj1
    have hj : j < l.length := Nat.lt_of_succ_le hj1
    have ihj : cs.length (cs.wordProd (l.take j)) = j := ih (Nat.le_of_lt hj)
    rw [wordProd_take_succ cs l j hj]
    rcases cs.length_mul_simple (cs.wordProd (l.take j)) l[j] with h | h
    · rw [h, ihj]
    · exfalso
      have hgt : cs.length (cs.wordProd (l.take j) * cs.simple l[j]) <
          cs.length (cs.wordProd (l.take j)) := by
        omega
      have hnp := Glue.nonpos_of_length_gt cs _ _ hgt
      have hnn := ((Glue.mem_positiveRoots_iff cs _).1 (hpos j hj)).2
      exact (Glue.root_nonneg_or_nonpos cs _ (Glue.apply_simpleRoot_mem_roots cs _ _)).2 ⟨hnn, hnp⟩

end Backward

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem reduced_iff (cs : CoxeterSystem M W) (l : List B) :
    cs.IsReduced l ↔ ∀ j (hj : j < l.length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
        positiveRoots cs := by
  constructor
  · intro hred j hj
    exact mem_positiveRoots_of_isReduced cs l hred j hj
  · intro hpos
    have h : cs.length (cs.wordProd (l.take l.length)) = l.length :=
      length_wordProd_take_of_pos cs l hpos l.length (Nat.le_refl _)
    rw [List.take_length] at h
    exact h

end Exports

end Crit

end F26
end

section
namespace F26

namespace Defs

section PlaneDefs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def PlanePos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (e : Bool) (k : ℕ), k < χ.order → ∀ i : B, χ.colour i = (if Even k then e else !e) →
    CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k) (simpleRoot i) ∈
      positiveRoots cs

def SeqPos : Prop :=
  ∀ p k : ℕ, 3 ≤ p → k < p →
    0 < F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) k + F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) (k + 1)

def PairPos (cs : CoxeterSystem M W) : Prop :=
  ∀ β ∈ roots cs, ∀ x : B →₀ ℝ, (∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x) →
    0 < CoxeterMatrix.geometricForm M β x → β ∈ positiveRoots cs

end PlaneDefs

end Defs

end F26
end

section
namespace F26

namespace Seq

section SinSigns

theorem sin_natMul_pi_div_pos {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) :
    0 < Real.sin ((m : ℝ) * (Real.pi / (p : ℝ))) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le m) hmp)
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hmp' : (m : ℝ) < (p : ℝ) := by exact_mod_cast hmp
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos hm (div_pos Real.pi_pos hp0)
  · rw [mul_div_assoc', div_lt_iff₀ hp0]
    nlinarith [Real.pi_pos]

theorem sin_natMul_pi_div_nonneg {p m : ℕ} (hp : 0 < p) (hmp : m ≤ p) :
    0 ≤ Real.sin ((m : ℝ) * (Real.pi / (p : ℝ))) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmp' : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmp
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (Nat.cast_nonneg m) (div_pos Real.pi_pos hp0).le
  · rw [mul_div_assoc', div_le_iff₀ hp0]
    nlinarith [Real.pi_pos]

end SinSigns

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem seqPos : Defs.SeqPos := by
  intro p k hp hk
  have hp0 : 0 < p := by omega
  have hsin : 0 < Real.sin (Real.pi / (p : ℝ)) := by
    have h := sin_natMul_pi_div_pos (p := p) (m := 1) Nat.one_pos (by omega)
    rwa [Nat.cast_one, one_mul] at h
  have h1 := F9.PlaneAlg.planeSeq_mul_sin' (Real.pi / (p : ℝ)) k
  have h2 := F9.PlaneAlg.planeSeq_mul_sin' (Real.pi / (p : ℝ)) (k + 1)
  have hs1 := sin_natMul_pi_div_nonneg (m := k) hp0 hk.le
  have hs2 := sin_natMul_pi_div_nonneg (m := k + 1) hp0 hk
  have hsum : 0 < Real.sin ((k : ℝ) * (Real.pi / (p : ℝ))) +
      Real.sin (((k + 1 : ℕ) : ℝ) * (Real.pi / (p : ℝ))) := by
    rcases Nat.eq_zero_or_pos k with h0 | hkpos
    · have h := sin_natMul_pi_div_pos (p := p) (m := k + 1) (Nat.succ_pos k) (by omega)
      linarith
    · have h := sin_natMul_pi_div_pos (p := p) (m := k) hkpos hk
      linarith
  have hprod : 0 < (F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) k +
      F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) (k + 1)) * Real.sin (Real.pi / (p : ℝ)) := by
    rw [add_mul, h1, h2]
    exact hsum
  by_contra hneg
  have hle : F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) k +
      F9.planeSeq (Real.cos (Real.pi / (p : ℝ))) (k + 1) ≤ 0 := not_lt.mp hneg
  have h3 := mul_le_mul_of_nonneg_right hle hsin.le
  rw [zero_mul] at h3
  linarith

theorem pairPos (cs : CoxeterSystem M W) : Defs.PairPos cs := by
  intro β hβ x hx hpos
  rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · exact (Glue.mem_positiveRoots_iff cs β).2 ⟨hβ, hnn⟩
  · exfalso
    rw [Glue.form_eq_sum (M := M) β x] at hpos
    have hle : ∑ k ∈ β.support, β k * CoxeterMatrix.geometricForm M (simpleRoot k) x ≤ 0 :=
      Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hnp k) (hx k).le
    exact absurd hpos (not_lt.mpr hle)

end Exports

end Seq

end F26
end

section
namespace F26

namespace PlanePos

section Common

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem form_apply_eq_form_inv (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u) v =
      CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs w⁻¹ v) := by
  have h := Glue.geometricForm_geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w u) v
  rw [Glue.geometricRepresentation_inv_apply_apply] at h
  exact h.symm

theorem altProd_inv_colour [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : ℕ)
    (d : Bool) (hd : d = if Even k then e else !e) :
    (F9.altProd (χ.prod e) (χ.prod (!e)) k)⁻¹ = F9.altProd (χ.prod (!d)) (χ.prod d) k := by
  subst hd
  rw [Glue.altProd_inv _ _ (Glue.prod_mul_self cs χ e) (Glue.prod_mul_self cs χ (!e)) k]
  by_cases hk : Even k
  · simp only [ite_eq_left hk]
  · simp only [ite_eq_right hk, Bool.not_not]

end Common

section RankOne

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem planePos_rankOne [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (h1 : ∃ i0 : B, ∀ j : B, j = i0) : Defs.PlanePos cs χ := by
  have hord : χ.order = 2 := (F9.Word.awWord_rank_one' cs (Glue.toF9 χ) h1).2
  obtain ⟨i0, hi0⟩ := h1
  intro e k hk i hcol
  rw [hord] at hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply]
    exact Glue.simpleRoot_mem_positiveRoots cs i
  · have hodd : ¬ Even (1 : ℕ) := Nat.not_even_one
    rw [ite_eq_right hodd] at hcol
    have hpe : χ.prod e = 1 := by
      have h : χ.prod e = if χ.colour i0 = e then cs.simple i0 else 1 :=
        F9.Word.prod_eq_of_unique cs (Glue.toF9 χ) hi0 e
      have hne : ¬ χ.colour i0 = e := by
        rw [← hi0 i, hcol]
        cases e <;> simp
      rw [h, ite_eq_right hne]
    rw [F9.Word.altProd_one, hpe, Glue.geometricRepresentation_one_apply]
    exact Glue.simpleRoot_mem_positiveRoots cs i

end RankOne

section Plane

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem form_b_of_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = true) :
    CoxeterMatrix.geometricForm M (simpleRoot i) b = -μ * CoxeterMatrix.geometricForm M (simpleRoot i) a := by
  have hbb : CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b + (2 * μ) • a := hP.black_b
  have h1 := Glue.geometricForm_geometricRepresentation cs (χ.prod true) (simpleRoot i) b
  rw [Glue.prod_apply_simpleRoot_of_colour_eq cs χ hi, hbb] at h1
  simp only [map_neg, LinearMap.neg_apply, map_add, map_smul, smul_eq_mul] at h1
  linarith

theorem form_a_of_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = false) :
    CoxeterMatrix.geometricForm M (simpleRoot i) a = -μ * CoxeterMatrix.geometricForm M (simpleRoot i) b := by
  have hwa : CoxeterSystem.geometricRepresentation cs (χ.prod false) a = a + (2 * μ) • b := hP.white_a
  have h1 := Glue.geometricForm_geometricRepresentation cs (χ.prod false) (simpleRoot i) a
  rw [Glue.prod_apply_simpleRoot_of_colour_eq cs χ hi, hwa] at h1
  simp only [map_neg, LinearMap.neg_apply, map_add, map_smul, smul_eq_mul] at h1
  linarith

theorem form_add_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) :
    ∀ j : B, 0 < CoxeterMatrix.geometricForm M (simpleRoot j) (a + b) :=
  F9.Word.add_mem_openChamber cs (Glue.toF9 χ) hP

theorem kappa_pos_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = true) :
    0 < CoxeterMatrix.geometricForm M (simpleRoot i) a := by
  have hch := form_add_pos cs χ hP i
  rw [map_add, form_b_of_black cs χ hP hi] at hch
  have hμ : μ < 1 := hP.mu_lt_one
  nlinarith

theorem kappa_pos_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = false) :
    0 < CoxeterMatrix.geometricForm M (simpleRoot i) b := by
  have hch := form_add_pos cs χ hP i
  rw [map_add, form_a_of_white cs χ hP hi] at hch
  have hμ : μ < 1 := hP.mu_lt_one
  nlinarith

theorem white_first_apply_add [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ}
    {μ : ℝ} (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) k) (a + b) =
      ((1 - 2 * μ) * F9.planeSeq μ k + F9.planeSeq μ (k + 1)) • a +
        (F9.planeSeq μ (k + 1) - F9.planeSeq μ k) • b := by
  cases k with
  | zero =>
    rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply, zero_add, F9.PlaneAlg.planeSeq_zero,
      F9.PlaneAlg.planeSeq_one]
    module
  | succ k =>
    have hA : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) (k + 1))
        (if Even (k + 1) then b else a) = F9.planeSeq μ (k + 1) • a + F9.planeSeq μ (k + 1 + 1) • b :=
      F9.PlaneAlg.altProd_apply_white' cs (Glue.toF9 χ) hP (k + 1)
    have hB : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) (k + 1))
        (if Even k then b else a) = -(F9.planeSeq μ k • a + F9.planeSeq μ (k + 1) • b) :=
      F9.Angle.altProd_apply_white_other cs (Glue.toF9 χ) hP k
    rw [F9.PlaneAlg.ite_even_succ] at hA
    have hrec : F9.planeSeq μ (k + 1 + 1) = 2 * μ * F9.planeSeq μ (k + 1) - F9.planeSeq μ k :=
      F9.PlaneAlg.planeSeq_add_two μ k
    have hab : a + b = (if Even k then a else b) + (if Even k then b else a) := by
      split_ifs
      · rfl
      · exact add_comm a b
    rw [hab, map_add, hA, hB, hrec]
    module

theorem black_first_apply_add [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ}
    {μ : ℝ} (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) k) (a + b) =
      (F9.planeSeq μ (k + 1) - F9.planeSeq μ k) • a +
        ((1 - 2 * μ) * F9.planeSeq μ k + F9.planeSeq μ (k + 1)) • b := by
  cases k with
  | zero =>
    rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply, zero_add, F9.PlaneAlg.planeSeq_zero,
      F9.PlaneAlg.planeSeq_one]
    module
  | succ k =>
    have hA : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) (k + 1))
        (if Even (k + 1) then a else b) = F9.planeSeq μ (k + 1 + 1) • a + F9.planeSeq μ (k + 1) • b :=
      F9.PlaneAlg.altProd_apply_black' cs (Glue.toF9 χ) hP (k + 1)
    have hB : CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) (k + 1))
        (if Even k then a else b) = -(F9.planeSeq μ (k + 1) • a + F9.planeSeq μ k • b) :=
      F9.Angle.altProd_apply_black_other cs (Glue.toF9 χ) hP k
    rw [F9.PlaneAlg.ite_even_succ] at hA
    have hrec : F9.planeSeq μ (k + 1 + 1) = 2 * μ * F9.planeSeq μ (k + 1) - F9.planeSeq μ k :=
      F9.PlaneAlg.planeSeq_add_two μ k
    have hab : a + b = (if Even k then b else a) + (if Even k then a else b) := by
      split_ifs
      · exact add_comm a b
      · rfl
    rw [hab, map_add, hA, hB, hrec]
    module

theorem pair_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = true) (k : ℕ) :
    CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod false) (χ.prod true) k) (a + b)) =
      CoxeterMatrix.geometricForm M (simpleRoot i) a * (1 - μ) *
        (F9.planeSeq μ k + F9.planeSeq μ (k + 1)) := by
  rw [white_first_apply_add cs χ hP k, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    form_b_of_black cs χ hP hi]
  ring

theorem pair_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) {i : B} (hi : χ.colour i = false) (k : ℕ) :
    CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod true) (χ.prod false) k) (a + b)) =
      CoxeterMatrix.geometricForm M (simpleRoot i) b * (1 - μ) *
        (F9.planeSeq μ k + F9.planeSeq μ (k + 1)) := by
  rw [black_first_apply_add cs χ hP k, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    form_a_of_white cs χ hP hi]
  ring

theorem planePos_plane [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hS : Defs.SeqPos) (hQ : Defs.PairPos cs) {a b : B →₀ ℝ} {μ : ℝ}
    (hP : F9.IsPlane cs (Glue.toF9 χ) a b μ) : Defs.PlanePos cs χ := by
  obtain ⟨p, -, rfl⟩ := F9.Angle.angle' cs (Glue.toF9 χ) hP
  have hord : χ.order = p := (F9.Word.awWord_of_plane' cs (Glue.toF9 χ) hP).2
  have hp3 : 3 ≤ p := F9.Word.three_le_of_isPlane cs (Glue.toF9 χ) hP
  have hμ1 : Real.cos (Real.pi / p) < 1 := hP.mu_lt_one
  intro e k hk i hcol
  rw [hord] at hk
  have hu := hS p k hp3 hk
  refine hQ _ (Glue.apply_simpleRoot_mem_roots cs _ i) (a + b) (form_add_pos cs χ hP) ?_
  rw [form_apply_eq_form_inv cs, altProd_inv_colour cs χ e k (χ.colour i) hcol]
  cases hd : χ.colour i
  · rw [Bool.not_false, pair_white cs χ hP hd k]
    exact mul_pos (mul_pos (kappa_pos_white cs χ hP hd) (by linarith)) hu
  · rw [Bool.not_true, pair_black cs χ hP hd k]
    exact mul_pos (mul_pos (kappa_pos_black cs χ hP hd) (by linarith)) hu

end Plane

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem planePos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hS : Defs.SeqPos) (hQ : Defs.PairPos cs) : Defs.PlanePos cs χ := by
  classical
  rcases F9.Plane.exists_plane' cs hirr (Glue.toF9 χ) with h1 | ⟨a, b, μ, hP, -⟩
  · exact planePos_rankOne cs χ h1
  · exact planePos_plane cs χ hS hQ hP

end Exports

end PlanePos

end F26
end

section
namespace F26

namespace Word

section SameCol

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem wordProd_apply_simpleRoot_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ (l : List B) (i : B), (∀ j ∈ l, j ≠ i ∧ χ.colour j = χ.colour i) →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot i) = simpleRoot i := by
  intro l
  induction l with
  | nil =>
    intro i _
    rw [CoxeterSystem.wordProd_nil]
    exact Glue.geometricRepresentation_one_apply cs _
  | cons a l ih =>
    intro i hl
    have ha := hl a List.mem_cons_self
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      ih i (fun j hj => hl j (List.mem_cons_of_mem a hj))]
    exact Glue.simple_apply_simpleRoot_of_colour_eq χ ha.1 ha.2

end SameCol

section Prefix

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem classList_take_apply [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (j : ℕ)
    (hj : j < (classList χ e).length) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd ((classList χ e).take j))
        (simpleRoot (classList χ e)[j]) =
      simpleRoot (classList χ e)[j] := by
  apply wordProd_apply_simpleRoot_of_colour_eq χ
  intro a ha
  obtain ⟨j', hj', rfl⟩ := List.mem_take_iff_getElem.1 ha
  have hj'L : j' < (classList χ e).length := lt_of_lt_of_le hj' (min_le_right _ _)
  have hj'j : j' < j := lt_of_lt_of_le hj' (min_le_left _ _)
  refine ⟨fun h => ?_, ?_⟩
  · have h' : j' = j := (List.Nodup.getElem_inj_iff (Glue.nodup_classList χ e)).1 h
    omega
  · exact ((Glue.mem_classList χ e _).1 (List.getElem_mem hj'L)).trans
      ((Glue.mem_classList χ e _).1 (List.getElem_mem hj)).symm

end Prefix

section WordInd

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem invRoot_aux [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : ℕ) :
    ∀ (e : Bool) (l : List B), l = awList χ e K → ∀ (j : ℕ) (hj : j < l.length), ∃ k < K, ∃ i : B,
      χ.colour i = (if Even k then e else !e) ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) =
        CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k) (simpleRoot i) := by
  induction K with
  | zero =>
    intro e l hl j hj
    rw [Glue.awList_zero] at hl
    subst hl
    exact absurd hj (by simp)
  | succ K ih =>
    intro e l hl j hj
    rw [Glue.awList_succ] at hl
    subst hl
    by_cases hjL : j < (classList χ e).length
    ·
      rw [List.take_append_of_le_length hjL.le, List.getElem_append_left hjL]
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      refine ⟨0, Nat.succ_pos K, (classList χ e)[j], ?_, ?_⟩
      · rw [ite_eq_left h0]
        exact (Glue.mem_classList χ e _).1 (List.getElem_mem hjL)
      · rw [F9.Glue.altProd_zero, Glue.geometricRepresentation_one_apply]
        exact classList_take_apply χ e j hjL
    ·
      have hle : (classList χ e).length ≤ j := Nat.le_of_not_lt hjL
      have hj' : j - (classList χ e).length < (awList χ (!e) K).length := by
        have h1 : (classList χ e ++ awList χ (!e) K).length =
            (classList χ e).length + (awList χ (!e) K).length := List.length_append
        omega
      obtain ⟨k, hk, i, hcol, heq⟩ := ih (!e) (awList χ (!e) K) rfl (j - (classList χ e).length) hj'
      rw [Bool.not_not] at hcol heq
      rw [List.take_append, List.take_of_length_le hle, List.getElem_append_right hle,
        CoxeterSystem.wordProd_append, Glue.geometricRepresentation_mul_apply,
        ← Glue.prod_eq_wordProd_classList, heq]
      refine ⟨k + 1, Nat.succ_lt_succ hk, i, ?_, ?_⟩
      · rw [F9.PlaneAlg.ite_even_succ]
        exact hcol
      · rw [F9.Glue.altProd_succ, Glue.geometricRepresentation_mul_apply]

end WordInd

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem invRoot_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ (e : Bool) (K j : ℕ) (hj : j < (awList χ e K).length), ∃ k < K, ∃ i : B,
      χ.colour i = (if Even k then e else !e) ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ((awList χ e K).take j))
          (simpleRoot (awList χ e K)[j]) =
        CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k) (simpleRoot i) := by
  intro e K j hj
  exact invRoot_aux cs χ K e (awList χ e K) rfl j hj

theorem awList_inv_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hP : Defs.PlanePos cs χ) :
    ∀ e, ∀ j (hj : j < (awList χ e χ.order).length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ((awList χ e χ.order).take j))
        (simpleRoot (awList χ e χ.order)[j]) ∈ positiveRoots cs := by
  intro e j hj
  obtain ⟨k, hk, i, hcol, heq⟩ := invRoot_awList cs χ e χ.order j hj
  rw [heq]
  exact hP e k hk i hcol

end Exports

end Word

end F26
end

section
namespace F26

attribute [local instance high] Finset.decidableDforallFinset

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem hsc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  exact F19.supp_c cs

theorem reduced_iff (cs : CoxeterSystem M W) (l : List B) :
    cs.IsReduced l ↔ ∀ j (hj : j < l.length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
        positiveRoots cs := by
  exact Crit.reduced_iff cs l

theorem awList_inv_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ e, ∀ j (hj : j < (awList χ e χ.order).length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ((awList χ e χ.order).take j))
        (simpleRoot (awList χ e χ.order)[j]) ∈ positiveRoots cs := by
  exact Word.awList_inv_pos cs χ (PlanePos.planePos cs hirr χ Seq.seqPos (Seq.pairPos cs))

export _root_.F26 (hred)

end CORE

end F26
end

section
namespace F20

namespace TauApi

attribute [local instance high] Finset.decidableDforallFinset

namespace TauInt

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem b_ne_true {b : Bool} (h : b = false) : b ≠ true := by
  rw [h]
  decide

theorem b_ne_false {b : Bool} (h : b = true) : b ≠ false := by
  rw [h]
  decide

theorem b_eq_false {b : Bool} (h : b ≠ true) : b = false := by
  revert h
  cases b <;> decide

theorem b_eq_true {b : Bool} (h : b ≠ false) : b = true := by
  revert h
  cases b <;> decide

theorem simpleRoot_apply_of_ne {i j : B} (h : j ≠ i) : simpleRoot i j = 0 :=
  Finsupp.single_eq_of_ne h

theorem neg_simpleRoot_apply_self (i : B) : (-simpleRoot i) i = -1 := by
  rw [Finsupp.neg_apply, Glue.simpleRoot_apply_self]

theorem neg_simpleRoot_apply_of_ne {i j : B} (h : j ≠ i) : (-simpleRoot i) j = 0 := by
  rw [Finsupp.neg_apply, simpleRoot_apply_of_ne h, neg_zero]

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have h1 := h i
  rw [neg_simpleRoot_apply_self] at h1
  norm_num at h1

theorem neg_simpleRoot_inj {i j : B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  by_contra hij
  have h1 : (-simpleRoot i) i = (-simpleRoot j) i := by rw [h]
  rw [neg_simpleRoot_apply_self, neg_simpleRoot_apply_of_ne hij] at h1
  norm_num at h1

theorem simpleRoot_nonneg (i : B) : IsNonneg (simpleRoot i) := by
  intro j
  by_cases h : j = i
  · subst h
    rw [Glue.simpleRoot_apply_self]
    norm_num
  · rw [simpleRoot_apply_of_ne h]

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  ⟨Glue.simpleRoot_mem_roots cs i, simpleRoot_nonneg i⟩

theorem neg_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs :=
  (Glue.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

theorem mem_aPos_of_positiveRoots [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ positiveRoots cs) : a ∈ aPos cs :=
  (Glue.mem_aPos cs _).2 (Or.inl ha)

theorem prod_apply_of_colour_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) {j : B} (hj : χ.colour j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v j = v j := by
  rw [Glue.prod_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hie : χ.colour i = e := (Finset.mem_filter.mp hi).2
  have hji : j ≠ i := by
    rintro rfl
    exact hj hie
  rw [Finsupp.smul_apply, simpleRoot_apply_of_ne hji, smul_zero]

theorem prod_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot t) = -simpleRoot t := by
  subst ht
  rw [Glue.prod_apply, Finset.sum_eq_single t]
  · rw [Glue.geometricForm_simpleRoot_self]
    module
  · intro i hi hit
    rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hit (Finset.mem_filter.mp hi).2, mul_zero,
      zero_smul]
  · intro ht
    exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)).elim

theorem prod_neg_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool}
    {t : B} (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (-simpleRoot t) = simpleRoot t := by
  rw [map_neg, prod_simpleRoot_self cs χ ht, neg_neg]

theorem prod_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e)
      (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, Glue.prod_mul_self, Glue.geometricRepresentation_one_apply]

theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F8.Inv.simple_apply_mem_positiveRoots cs
    ⟨F8.nonneg_of_length_lt cs, F8.nonpos_of_length_gt cs, F8.root_nonneg_or_nonpos cs⟩ i hβ hne

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (a : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple a)
      (CoxeterSystem.geometricRepresentation cs (cs.simple a) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    Glue.geometricRepresentation_one_apply]

theorem simple_apply_simpleRoot_of_orth (cs : CoxeterSystem M W) {a i : B}
    (h : CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot i) = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot i) = simpleRoot i := by
  rw [Glue.geometricRepresentation_simple_apply, h, mul_zero, zero_smul, sub_zero]

theorem wordProd_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (l : List B) (hl : ∀ a ∈ l, χ.colour a = e) (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs)
    (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β ∈ positiveRoots cs ∧
      ∀ i, χ.colour i = e → CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β ≠ simpleRoot i := by
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
    exact ⟨hβ, hne⟩
  | cons a l ih =>
    have ha : χ.colour a = e := hl a (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨hδ, hδne⟩ := ih (fun x hx => hl x (List.mem_cons.2 (Or.inr hx)))
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply]
    obtain ⟨h1, h2⟩ := simple_apply_mem_positiveRoots cs a hδ (hδne a ha)
    refine ⟨h1, fun i hi heq => ?_⟩
    by_cases hia : i = a
    · subst hia
      exact h2 heq
    · apply hδne i hi
      have h3 : CoxeterSystem.geometricRepresentation cs (cs.simple a)
          (CoxeterSystem.geometricRepresentation cs (cs.simple a)
            (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β)) =
          CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot i) := by
        rw [heq]
      rw [simple_apply_simple_apply, simple_apply_simpleRoot_of_orth cs
        (Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hia) (ha.trans hi.symm))] at h3
      exact h3

theorem prod_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) β ∈ positiveRoots cs := by
  rw [← Glue.wordProd_classList cs χ e]
  refine (wordProd_mem_positiveRoots cs χ e (classList χ e) (fun a ha => ?_) β hβ hne).1
  unfold classList at ha
  rw [Finset.mem_toList, Finset.mem_filter] at ha
  exact ha.2

theorem tauC_of_not [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {e : Bool}
    {a : B →₀ ℝ} (h : ¬ ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  unfold tauC
  rw [ite_eq_right h]

theorem tauC_of_nonneg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (a : B →₀ ℝ) (ha : IsNonneg a) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  apply tauC_of_not χ
  rintro ⟨i, -, rfl⟩
  exact not_isNonneg_neg_simpleRoot i ha

theorem tauC_neg_simpleRoot_of_ne [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i ≠ e) : tauC χ e (-simpleRoot i) = -simpleRoot i := by
  unfold tauC
  rw [ite_eq_left ⟨i, hi, rfl⟩]

theorem tauC_neg_simpleRoot_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i = e) : tauC χ e (-simpleRoot i) = simpleRoot i := by
  rw [tauC_of_not χ, prod_neg_simpleRoot_self cs χ hi]
  rintro ⟨j, hj, hij⟩
  have hij' := neg_simpleRoot_inj hij
  subst hij'
  exact hj hi

theorem tauC_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : tauC χ e a ∈ aPos cs := by
  rcases (Glue.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
  · rw [tauC_of_nonneg cs χ e a hpos.2]
    by_cases hs : ∃ i, χ.colour i = e ∧ a = simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [prod_simpleRoot_self cs χ hi]
      exact neg_simpleRoot_mem_aPos cs i
    · refine mem_aPos_of_positiveRoots cs (prod_mem_positiveRoots cs χ e a hpos ?_)
      intro i hi hai
      exact hs ⟨i, hi, hai⟩
  · by_cases hi : χ.colour i = e
    · rw [tauC_neg_simpleRoot_self χ hi]
      exact mem_aPos_of_positiveRoots cs (simpleRoot_mem_positiveRoots cs i)
    · rw [tauC_neg_simpleRoot_of_ne χ hi]
      exact ha

theorem tauC_tauC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : tauC χ e (tauC χ e a) = a := by
  rcases (Glue.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
  · rw [tauC_of_nonneg cs χ e a hpos.2, tauC_of_not χ, prod_prod_apply]
    rintro ⟨j, hj, hj'⟩
    have h1 := prod_apply_of_colour_ne cs χ e a hj
    rw [hj', neg_simpleRoot_apply_self] at h1
    have h2 := hpos.2 j
    linarith
  · by_cases hi : χ.colour i = e
    · rw [tauC_neg_simpleRoot_self χ hi, tauC_of_nonneg cs χ e _ (simpleRoot_nonneg i),
        prod_simpleRoot_self cs χ hi]
    · rw [tauC_neg_simpleRoot_of_ne χ hi, tauC_neg_simpleRoot_of_ne χ hi]

theorem Sphi_eq_tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = tauC χ true a := by
  unfold Sphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [ite_eq_left h1]
    obtain ⟨i, hi, rfl⟩ := h1
    rw [tauC_neg_simpleRoot_of_ne χ (b_ne_true hi)]
  · rw [ite_eq_right h1]
    have h1' : ¬ ∃ i, χ.colour i ≠ true ∧ a = -simpleRoot i := by
      rintro ⟨i, hi, hai⟩
      exact h1 ⟨i, b_eq_false hi, hai⟩
    rw [tauC_of_not χ h1']
    by_cases h2 : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · rw [ite_eq_left h2]
      obtain ⟨i, hi, rfl | rfl⟩ := h2
      · rw [prod_simpleRoot_self cs χ hi]
      · rw [prod_neg_simpleRoot_self cs χ hi, neg_neg]
    · rw [ite_eq_right h2]

theorem Rphi_eq_tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = tauC χ true (tauC χ false a) := by
  unfold Rphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · rw [ite_eq_left h1]
    obtain ⟨i, hi, rfl⟩ := h1
    rw [tauC_of_nonneg cs χ false _ (simpleRoot_nonneg i), prod_simpleRoot_self cs χ hi,
      tauC_neg_simpleRoot_of_ne χ (b_ne_true hi)]
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [ite_eq_left h2]
      obtain ⟨i, hi, rfl⟩ := h2
      rw [tauC_neg_simpleRoot_of_ne χ (b_ne_false hi), tauC_neg_simpleRoot_self χ hi, neg_neg]
    · rw [ite_eq_right h2]
      have hw : ¬ ∃ i, χ.colour i ≠ false ∧ a = -simpleRoot i := by
        rintro ⟨i, hi, hai⟩
        exact h2 ⟨i, b_eq_true hi, hai⟩
      have hb : ¬ ∃ i, χ.colour i ≠ true ∧
          CoxeterSystem.geometricRepresentation cs (χ.prod false) a = -simpleRoot i := by
        rintro ⟨i, hi, hai⟩
        apply h1
        refine ⟨i, b_eq_false hi, ?_⟩
        have h3 : CoxeterSystem.geometricRepresentation cs (χ.prod false)
            (CoxeterSystem.geometricRepresentation cs (χ.prod false) a) =
            CoxeterSystem.geometricRepresentation cs (χ.prod false) (-simpleRoot i) := by
          rw [hai]
        rwa [prod_prod_apply, prod_neg_simpleRoot_self cs χ (b_eq_false hi)] at h3
      rw [tauC_of_not χ hw, tauC_of_not χ hb, Glue.geometricRepresentation_mul_apply]

theorem tauC_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    Set.BijOn (tauC χ e) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) :=
  Set.InvOn.bijOn
    ⟨fun _ ha => tauC_tauC cs χ e (Finset.mem_coe.1 ha), fun _ ha => tauC_tauC cs χ e (Finset.mem_coe.1 ha)⟩
    (fun _ ha => Finset.mem_coe.2 (tauC_mem_aPos cs χ e (Finset.mem_coe.1 ha)))
    (fun _ ha => Finset.mem_coe.2 (tauC_mem_aPos cs χ e (Finset.mem_coe.1 ha)))

theorem Rphi_bijOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  have h : Rphi χ = tauC χ true ∘ tauC χ false := funext fun a => Rphi_eq_tauC χ a
  rw [h]
  exact (tauC_bijOn cs χ true).comp (tauC_bijOn cs χ false)

theorem qWalk_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ t k, qWalk χ t k ∈ aPos cs := by
  intro t k
  induction k with
  | zero => exact neg_simpleRoot_mem_aPos cs t
  | succ k ih => exact tauC_mem_aPos cs χ _ ih

end Internal

end TauInt

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  refine ⟨fun a => TauInt.Sphi_eq_tauC χ a, fun a => TauInt.Rphi_eq_tauC χ a, fun a ha => ?_,
    fun e a ha => TauInt.tauC_tauC cs χ e ha⟩
  rw [TauInt.Sphi_eq_tauC, TauInt.Rphi_eq_tauC,
    TauInt.tauC_tauC cs χ true (TauInt.tauC_mem_aPos cs χ false ha)]

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact ⟨fun e a ha => TauInt.tauC_mem_aPos cs χ e ha, TauInt.Rphi_bijOn cs χ⟩

theorem tauC_of_nonneg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (a : B →₀ ℝ) (ha : IsNonneg a) :
    tauC χ e a = CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  exact TauInt.tauC_of_nonneg cs χ e a ha

theorem prod_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) β ∈ positiveRoots cs := by
  exact TauInt.prod_mem_positiveRoots cs χ e β hβ hne

theorem qWalk_one [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    qWalk χ t 1 = simpleRoot t := by
  show tauC χ (if 0 % 2 = 0 then χ.colour t else !χ.colour t) (-simpleRoot t) = simpleRoot t
  rw [ite_eq_left (Nat.zero_mod 2)]
  exact TauInt.tauC_neg_simpleRoot_self χ rfl

theorem qWalk_back [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ t k, tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (k + 1)) = qWalk χ t k := by
  intro t k
  exact TauInt.tauC_tauC cs χ _ (TauInt.qWalk_mem_aPos cs χ t k)

end Exports

end TauApi

end F20
end

section
namespace F20

namespace PathApi

attribute [local instance high] Finset.decidableDforallFinset

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem stepColour_succ (b : Bool) (k : ℕ) :
    (if (k + 1) % 2 = 0 then b else !b) = !(if k % 2 = 0 then b else !b) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem stepColour_rev (b b' : Bool) (h i : ℕ) (hi : i ≤ h)
    (hb : (h % 2 = 0 → b' = b) ∧ (h % 2 = 1 → b' = !b)) :
    (if (h - i) % 2 = 0 then b else !b) = (if i % 2 = 0 then b' else !b') := by
  rcases Nat.mod_two_eq_zero_or_one h with hh | hh
  · rw [hb.1 hh]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · have h3 : (h - i) % 2 = 0 := by omega
      simp [h3, hi2]
    · have h3 : (h - i) % 2 = 1 := by omega
      simp [h3, hi2]
  · rw [hb.2 hh]
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · have h3 : (h - i) % 2 = 1 := by omega
      simp [h3, hi2]
    · have h3 : (h - i) % 2 = 0 := by omega
      simp [h3, hi2]

theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  revert h
  cases a <;> cases b <;> decide

theorem awList_succ' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    awList χ e (k + 1) = awList χ e k ++ classList χ (if k % 2 = 0 then e else !e) := by
  induction k generalizing e with
  | zero => simp [awList]
  | succ k ih =>
    have hc : (if k % 2 = 0 then !e else !!e) = (if (k + 1) % 2 = 0 then e else !e) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [h, h1]
    calc awList χ e (k + 1 + 1) = classList χ e ++ awList χ (!e) (k + 1) := rfl
      _ = classList χ e ++ (awList χ (!e) k ++ classList χ (if k % 2 = 0 then !e else !!e)) := by
          rw [ih (!e)]
      _ = (classList χ e ++ awList χ (!e) k) ++ classList χ (if (k + 1) % 2 = 0 then e else !e) := by
          rw [hc, List.append_assoc]
      _ = awList χ e (k + 1) ++ classList χ (if (k + 1) % 2 = 0 then e else !e) := rfl

theorem awList_prefix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) {k n : ℕ}
    (h : k ≤ n) : awList χ e k <+: awList χ e n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rw [awList_succ']
    exact ih.trans (List.prefix_append _ _)

theorem isReduced_of_prefix {cs : CoxeterSystem M W} {l l' : List B} (h : cs.IsReduced l')
    (hp : l <+: l') : cs.IsReduced l := by
  have h2 := h.take l.length
  rwa [← List.prefix_iff_eq_take.mp hp] at h2

theorem mem_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem fix_of_same_colour [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    ∀ l : List B, (∀ j ∈ l, χ.colour j = χ.colour t ∧ j ≠ t) →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot t) = simpleRoot t := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | cons j l ih =>
    intro hl
    have hj := hl j (List.mem_cons.2 (Or.inl rfl))
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      ih (fun i hi => hl i (List.mem_cons.2 (Or.inr hi))), Glue.geometricRepresentation_simple_apply,
      Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hj.2 hj.1, mul_zero, zero_smul, sub_zero]

theorem prefix_nonneg_aux [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (t : B) (e : Bool) (k : ℕ) (hk : k < χ.order)
    (hf : (if k % 2 = 0 then e else !e) = χ.colour t) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k)) (simpleRoot t)) := by
  have htmem : t ∈ classList χ (χ.colour t) := (mem_classList χ _ t).2 rfl
  obtain ⟨s, r, hsr⟩ := List.append_of_mem htmem
  have hnd : (classList χ (χ.colour t)).Nodup := Finset.nodup_toList _
  rw [hsr] at hnd
  have hts : ∀ j ∈ s, χ.colour j = χ.colour t ∧ j ≠ t := by
    intro j hj
    refine ⟨?_, ?_⟩
    · have hj' : j ∈ classList χ (χ.colour t) := by
        rw [hsr]
        exact List.mem_append_left _ hj
      exact (mem_classList χ _ j).1 hj'
    · exact (List.nodup_append.mp hnd).2.2 j hj t (List.mem_cons.2 (Or.inl rfl))
  have hP : awList χ e k ++ (s ++ [t]) <+: awList χ e χ.order := by
    refine List.IsPrefix.trans ?_ (awList_prefix χ e (Nat.succ_le_of_lt hk))
    rw [awList_succ', hf, hsr]
    exact ⟨r, by simp⟩
  have hred := isReduced_of_prefix (hRED e) hP
  have hlen : cs.length (cs.wordProd (awList χ e k ++ s)) <
      cs.length (cs.wordProd (awList χ e k ++ s) * cs.simple t) := by
    have h1 : cs.length (cs.wordProd (awList χ e k ++ (s ++ [t]))) =
        (awList χ e k ++ (s ++ [t])).length := hred
    rw [← List.append_assoc, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton] at h1
    have h3 := cs.length_wordProd_le (awList χ e k ++ s)
    simp only [List.length_append, List.length_singleton] at h1 h3
    omega
  have hnn := Glue.nonneg_of_length_lt cs _ t hlen
  rwa [CoxeterSystem.wordProd_append, Glue.geometricRepresentation_mul_apply,
    fix_of_same_colour cs χ t s hts] at hnn

theorem prefix_nonneg [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (t : B) (k : ℕ) (hk : k < χ.order) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs
      (cs.wordProd (awList χ (if k % 2 = 0 then χ.colour t else !χ.colour t) k)) (simpleRoot t)) := by
  refine prefix_nonneg_aux cs χ hRED t _ k hk ?_
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [h]
  · simp [h]

theorem altProd_two_mul {G : Type*} [Monoid G] (x y : G) (m : ℕ) :
    F9.altProd x y (2 * m) = (x * y) ^ m := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, F9.Glue.altProd_succ, F9.Glue.altProd_succ, ih, pow_succ',
      mul_assoc]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem qWalk_succ_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (t : B) (k : ℕ) (hk : k ≤ χ.order) :
    qWalk χ t (k + 1) = CoxeterSystem.geometricRepresentation cs
      (cs.wordProd (awList χ (if k % 2 = 0 then χ.colour t else !χ.colour t) k)) (simpleRoot t) := by
  induction k with
  | zero =>
    show qWalk χ t 1 = _
    rw [TauApi.qWalk_one]
    show simpleRoot t = CoxeterSystem.geometricRepresentation cs (cs.wordProd []) (simpleRoot t)
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | succ k ih =>
    have hlt : k < χ.order := by omega
    have hstep : qWalk χ t (k + 1 + 1) =
        tauC χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (k + 1)) := rfl
    rw [hstep, ih hlt.le, TauApi.tauC_of_nonneg cs χ _ _ (prefix_nonneg cs χ hRED t k hlt)]
    have hw : awList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) (k + 1) =
        classList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) ++
          awList χ (if k % 2 = 0 then χ.colour t else !χ.colour t) k := by
      rw [show awList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) (k + 1) =
          classList χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) ++
            awList χ (!(if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t)) k from rfl,
        stepColour_succ, Bool.not_not]
    rw [hw, CoxeterSystem.wordProd_append, Glue.wordProd_classList, Glue.geometricRepresentation_mul_apply]

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  refine ⟨?_, ?_⟩
  · intro j hj1 hj2
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hk : k < χ.order := by omega
    rw [show k + 2 - 1 = k + 1 by omega, qWalk_succ_eq cs χ hRED t k hk.le]
    exact ⟨⟨_, t, rfl⟩, prefix_nonneg cs χ hRED t k hk⟩
  · rw [show χ.order + 2 - 1 = χ.order + 1 by omega, qWalk_succ_eq cs χ hRED t χ.order le_rfl,
      Glue.wordProd_awList_order cs hirr χ, Glue.longest_simpleRoot]

theorem path_COR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (Even χ.order → longest cs Set.univ = (χ.prod true * χ.prod false) ^ (χ.order / 2)) ∧
      (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) := by
  have hCC := Glue.lemmaCC cs hirr χ
  refine ⟨?_, hCC.1, hCC.2.2.1, hCC.2.1.mp⟩
  intro heven
  obtain ⟨m, hm⟩ := heven
  rw [← (Glue.lemmaAW_word cs hirr χ).1, hm, show m + m = 2 * m by ring, altProd_two_mul,
    show 2 * m / 2 = m by omega]

theorem twPath_b [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ t j, 1 ≤ j → j ≤ χ.order + 2 →
      qWalk χ t (χ.order + 3 - j - 1) = qWalk χ (opp cs Set.univ t) (j - 1) := by
  have hCC := Glue.lemmaCC cs hirr χ
  intro t
  have hb : (χ.order % 2 = 0 → χ.colour (opp cs Set.univ t) = χ.colour t) ∧
      (χ.order % 2 = 1 → χ.colour (opp cs Set.univ t) = !χ.colour t) :=
    ⟨fun h => hCC.1.mp (Nat.even_iff.mpr h) t,
      fun h => bool_eq_not_of_ne (hCC.2.1.mp (Nat.odd_iff.mpr h) t)⟩
  have key : ∀ i, i ≤ χ.order + 1 →
      qWalk χ t (χ.order + 1 - i) = qWalk χ (opp cs Set.univ t) i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hend := (path_P cs hirr χ hRED hSC t).2
      rw [show χ.order + 2 - 1 = χ.order + 1 by omega] at hend
      rw [Nat.sub_zero, hend]
      rfl
    | succ i ih =>
      intro hi
      have hih := ih (by omega)
      have hback := TauApi.qWalk_back cs χ hSC t (χ.order - i)
      rw [show χ.order - i + 1 = χ.order + 1 - i by omega, hih] at hback
      rw [show χ.order + 1 - (i + 1) = χ.order - i by omega, ← hback,
        stepColour_rev (χ.colour t) (χ.colour (opp cs Set.univ t)) χ.order i (by omega) hb]
      rfl
  intro j hj1 hj2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show χ.order + 3 - (i + 1) - 1 = χ.order + 1 - i by omega, show i + 1 - 1 = i by omega]
  exact key i (by omega)

theorem walk_cover [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a := by
  intro a ha
  rcases (Glue.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
  · classical
    have hPh : CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ true χ.order))⁻¹ a ∉
        positiveRoots cs := by
      intro hmem
      rw [Glue.wordProd_awList_order cs hirr χ true, Glue.longest_inv] at hmem
      have himg : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) a ∈
          {β | β ∈ roots cs ∧ ∀ i, β i ≤ 0} := by
        rw [← (Glue.longest_roots_univ cs).1]
        exact Set.mem_image_of_mem _ hpos
      exact (Glue.root_nonneg_or_nonpos cs _ himg.1).2 ⟨hmem.2, himg.2⟩
    have hP : ∃ m, CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ true m))⁻¹ a ∉
        positiveRoots cs := ⟨χ.order, hPh⟩
    have hspec := Nat.find_spec hP
    have hle : Nat.find hP ≤ χ.order := Nat.find_min' hP hPh
    have hne0 : Nat.find hP ≠ 0 := by
      intro h0
      rw [h0] at hspec
      apply hspec
      show CoxeterSystem.geometricRepresentation cs (cs.wordProd [])⁻¹ a ∈ positiveRoots cs
      rw [CoxeterSystem.wordProd_nil, inv_one, Glue.geometricRepresentation_one_apply]
      exact hpos
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hP = m + 1 := ⟨Nat.find hP - 1, by omega⟩
    have hmin := Nat.find_min hP (show m < Nat.find hP by omega)
    rw [hm] at hspec
    have hx1 : cs.wordProd (awList χ true (m + 1)) =
        cs.wordProd (awList χ true m) * χ.prod (if m % 2 = 0 then true else !true) := by
      rw [awList_succ', CoxeterSystem.wordProd_append, Glue.wordProd_classList]
    have hinv : (χ.prod (if m % 2 = 0 then true else !true))⁻¹ = χ.prod (if m % 2 = 0 then true else !true) :=
      inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ _)
    rw [hx1, mul_inv_rev, hinv, Glue.geometricRepresentation_mul_apply] at hspec
    have hex : ∃ l, χ.colour l = (if m % 2 = 0 then true else !true) ∧
        CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ true m))⁻¹ a = simpleRoot l := by
      by_contra hcon
      exact hspec (TauApi.prod_mem_positiveRoots cs χ _ _ (not_not.mp hmin)
        (fun l hl heq => hcon ⟨l, hl, heq⟩))
    obtain ⟨l, hl, hγ⟩ := hex
    have hcol : (if m % 2 = 0 then χ.colour l else !χ.colour l) = true := by
      rw [hl]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · simp [h]
      · simp [h]
    refine ⟨l, m + 2, by omega, by omega, ?_⟩
    rw [show m + 2 - 1 = m + 1 by omega, qWalk_succ_eq cs χ hRED l m (by omega), hcol, ← hγ,
      Glue.geometricRepresentation_apply_inv_apply]
  · exact ⟨i, 1, le_rfl, by omega, rfl⟩

end Exports

end PathApi

end F20
end

section
namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Lin

variable (Q : CoxFactor)

noncomputable def grp (u : Q.G) : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation Q.cs u

def InJ (F : F16.Refl) (k : Q.B) : Prop :=
  Q.chi.colour k = (match F with | F16.Refl.S => false | F16.Refl.SR => true)

noncomputable def cw : Q.G := Q.chi.prod false

end Lin

section Conv

variable (Q : CoxFactor)

noncomputable def lam (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (cw Q) (xv Q.chi a)

end Conv

noncomputable def cK (Q : CoxFactor) (F : F16.Refl) : Q.G :=
  Q.chi.prod (match F with | F16.Refl.S => true | F16.Refl.SR => false)

noncomputable def cKb (Q : CoxFactor) (F : F16.Refl) (v : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  grp Q (cK Q F) v

noncomputable def bf (Q : CoxFactor) (x y : Q.B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm Q.M x y

def IsPosRoot (Q : CoxFactor) (v : Q.B →₀ ℝ) : Prop :=
  v ∈ roots Q.cs ∧ ∀ i, 0 ≤ v i

def IsOmega (Q : CoxFactor) (m : Q.B) (x : Q.B →₀ ℝ) : Prop :=
  ∀ i, bf Q x (simpleRoot i) = if i = m then 1 else 0

noncomputable def omegaV (Q : CoxFactor) (m : Q.B) : Q.B →₀ ℝ :=
  Classical.epsilon (IsOmega Q m)

def epsJ (F : F16.Refl) : ℝ :=
  match F with | F16.Refl.S => -1 | F16.Refl.SR => 1

def IsNegRoot (Q : CoxFactor) (v : Q.B →₀ ℝ) : Prop :=
  v ∈ roots Q.cs ∧ ∀ i, v i ≤ 0

theorem omegaV_spec (Q : CoxFactor) (m : Q.B) (h : ∃ x, IsOmega Q m x) : IsOmega Q m (omegaV Q m) :=
  Classical.epsilon_spec h

theorem grp_inv_apply (Q : CoxFactor) (z : Q.G) (x : Q.B →₀ ℝ) : grp Q z (grp Q z⁻¹ x) = x := by
  show (grp Q z * grp Q z⁻¹) x = x
  unfold grp
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

theorem root_ne_zero' (Q : CoxFactor) {v : Q.B →₀ ℝ} (hv : v ∈ roots Q.cs) : v ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hv
  intro h
  have h2 : grp Q w⁻¹ (grp Q w (simpleRoot i)) = simpleRoot i := by
    have := grp_inv_apply Q w⁻¹ (simpleRoot i)
    rwa [inv_inv] at this
  have h3 : grp Q w (simpleRoot i) = 0 := h
  rw [h3, map_zero] at h2
  have h4 : (simpleRoot i : Q.B →₀ ℝ) i = 0 := by rw [← h2]; rfl
  simp [simpleRoot] at h4

end HXRF

namespace HXU06

open F1 _root_.F16 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Omega

variable (Q : CoxFactor) (F : F16.Refl)

def jcol : F16.Refl → Bool
  | F16.Refl.S => false
  | F16.Refl.SR => true

end Omega

end HXU06

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

namespace Extreme

open U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

namespace HalfTurn

abbrev V (Q : CoxFactor) := CPFVtx Q.B

end HalfTurn

end Extreme

end U04Aux

end HXRF

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U07Aux

theorem form_invariant (Q : CoxFactor) (w : Q.G) (x y : Q.B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm Q.M (grp Q w x) (grp Q w y) =
      F16.CoxeterMatrix.geometricForm Q.M x y := by
  obtain ⟨l, rfl⟩ := Q.cs.wordProd_surjective w
  induction l with
  | nil => simp [grp]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons]
    change F20.CoxeterMatrix.geometricForm Q.M
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ x)
      (F20.CoxeterSystem.geometricRepresentation Q.cs _ y) = _
    rw [F20.Glue.geometricRepresentation_mul_apply, F20.Glue.geometricRepresentation_mul_apply,
      F20.Glue.geometricRepresentation_simple_apply, F20.Glue.geometricRepresentation_simple_apply]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      F20.Glue.geometricForm_simpleRoot_self, mul_one]
    rw [F20.Glue.geometricForm_comm (F20.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.wordProd l) x)
      (F20.simpleRoot i)]
    convert ih using 1
    ring_nf
    rfl

theorem block_involution (Q : CoxFactor) (e : Bool) (x : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod e) (grp Q (Q.chi.prod e) x) = x := by
  let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have hw : Q.chi.prod e * Q.chi.prod e = 1 := F20.Glue.prod_mul_self Q.cs χ e
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ (F16.CoxeterSystem.geometricRepresentation Q.cs _ x) = x
  rw [← Module.End.mul_apply, ← map_mul, hw, map_one, Module.End.one_apply]

theorem lam_iff (Q : CoxFactor) (a y : Q.B →₀ ℝ) :
    HXRF.lam Q a = y ↔ grp Q (Q.chi.prod false) y - grp Q (Q.chi.prod true) y = a := by
  let t := grp Q (Q.chi.prod false)
  let b := grp Q (Q.chi.prod true)
  have hx (z) : xv Q.chi a = z ↔ z - b (t z) = a := by
    let χ : F20.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
    have he := F20.Glue.xv_eq_iff Q.cs χ a z
    rw [map_mul, Module.End.mul_apply] at he
    exact he
  constructor
  · rintro rfl
    change t (t (xv Q.chi a)) - b (t (xv Q.chi a)) = a
    rw [show t (t (xv Q.chi a)) = xv Q.chi a from block_involution Q false _]
    exact (hx _).mp rfl
  · intro h
    have hz : xv Q.chi a = t y := (hx _).mpr (by
      rw [show t (t y) = y from block_involution Q false y]
      exact h)
    change t (xv Q.chi a) = y
    rw [hz]
    exact block_involution Q false y

theorem lam_block (Q : CoxFactor) (a : Q.B →₀ ℝ) (e : Bool) :
    HXRF.lam Q (grp Q (Q.chi.prod e) a) = -grp Q (Q.chi.prod (!e)) (HXRF.lam Q a) := by
  apply (lam_iff Q _ _).mpr
  have hx := (lam_iff Q a _).mp rfl
  conv_rhs => rw [← hx, map_sub]
  cases e <;> simp only [Bool.not_true, Bool.not_false, map_neg, block_involution] <;> abel

end U07Aux

end HXRF

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U15Aux

abbrev V (Q : CoxFactor) := CPFVtx Q.B

end U15Aux

end HXRF

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U22iAux

namespace SignedMove

open Classical

variable {Q : CoxFactor} {F : F16.Refl} {L T : Finset Q.B} {w : Q.G}

private abbrev V (Q : CoxFactor) := Q.B →₀ ℝ

end SignedMove

end U22iAux

end HXRF

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U22lAux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)

namespace HalfTurn

abbrev V (Q : CoxFactor) := CPFVtx Q.B

end HalfTurn

end U22lAux

end HXRF

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U22tAux

section Charts

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

namespace Extreme

open U22tAux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

namespace HalfTurn

abbrev V (Q : CoxFactor) := CPFVtx Q.B

end HalfTurn

end Extreme

end Charts

end U22tAux

end HXRF

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09b2Aux

open F16.Glue

variable (Q : CoxFactor)

theorem pair_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x :=
  geometricForm_comm _ _

theorem group_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, geometricRepresentation_simple_apply, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [geometricForm_comm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem colour_invol (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  let s := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = d)
  have gen (t : Finset Q.B) (hc : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      t.noncommProd Q.cs.simple hc * t.noncommProd Q.cs.simple hc = 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have ht : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
        fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hc' : Commute (Q.cs.simple i) (t.noncommProd Q.cs.simple ht) := by
        apply Finset.noncommProd_induction
        · exact fun _ _ => Commute.mul_right
        · exact Commute.one_right _
        · exact fun j hj => hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
      calc
        _ = (Q.cs.simple i * Q.cs.simple i) * (t.noncommProd Q.cs.simple ht * t.noncommProd Q.cs.simple ht) := by
          rw [mul_assoc, ← mul_assoc (t.noncommProd _ ht), ← hc'.eq]; group
        _ = 1 := by rw [ih, Q.cs.simple_mul_simple_self, one_mul]
  exact gen s _

theorem lam_pair (a : Q.B →₀ ℝ) (i : Q.B) :
    bf Q (lam Q a) (simpleRoot i) = (if Q.chi.colour i = true then 1 else -1) * a i / 2 := by
  let y := lam Q a
  have hw : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change grp Q _ (grp Q _ _) = _
    rw [← group_mul, cw, colour_invol]; simp [grp]
  have h := congrArg (fun x : Q.B →₀ ℝ => x i) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  change (xv Q.chi a) i - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) i = a i at h
  rw [group_mul] at h
  change (xv Q.chi a) i - grp Q (Q.chi.prod true) y i = a i at h
  rw [← hw, colour_act, colour_act] at h
  change bf Q y _ = _
  cases hi : Q.chi.colour i <;> simp [hi] at h ⊢ <;> linarith

theorem pair_ext {x y : Q.B →₀ ℝ} (h : ∀ i, bf Q x (simpleRoot i) = bf Q y (simpleRoot i)) : x = y := by
  have e : F16.CoxeterMatrix.geometricForm Q.M x = F16.CoxeterMatrix.geometricForm Q.M y :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext h
  by_contra hn
  have hp := geometricForm_pos Q.cs (x - y) (sub_ne_zero.mpr hn)
  rw [show F16.CoxeterMatrix.geometricForm Q.M (x - y) = 0 by rw [map_sub, e, sub_self]] at hp
  exact lt_irrefl 0 hp

theorem omega_exists (m : Q.B) : ∃ x, IsOmega Q m x := by
  refine ⟨((if Q.chi.colour m = true then 2 else -2 : ℝ)) • lam Q (simpleRoot m), ?_⟩
  intro i
  unfold bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ * bf Q _ _ = _
  rw [lam_pair]
  by_cases hi : i = m
  · subst i; cases hc : Q.chi.colour m <;> simp [hc, simpleRoot] <;> norm_num
  · simp [simpleRoot, Finsupp.single_apply, hi, Ne.symm hi]

theorem omega_pair (i : Q.B) (x : Q.B →₀ ℝ) : bf Q x (omegaV Q i) = x i := by
  rw [pair_comm]
  have e : F16.CoxeterMatrix.geometricForm Q.M (omegaV Q i) = Finsupp.lapply (R := ℝ) i := by
    apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
    intro j
    change bf Q (omegaV Q i) (simpleRoot j) = (simpleRoot j : Q.B →₀ ℝ) i
    rw [omegaV_spec Q i (omega_exists Q i) j]
    simp [simpleRoot, Finsupp.single_apply]
  exact LinearMap.congr_fun e x

theorem sign_root {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) :
    (∀ i, 0 ≤ γ i) ∨ (∀ i, γ i ≤ 0) := by
  obtain ⟨w,i,rfl⟩ := hr
  rcases Q.cs.length_mul_simple w i with h | h
  · left; apply nonneg_of_length_lt Q.cs w i; omega
  · right
    have hp := nonneg_of_length_lt Q.cs (w * Q.cs.simple i) i (by
      rw [mul_assoc,Q.cs.simple_mul_simple_self,mul_one]; omega)
    rw [geometricRepresentation_mul_simple_simpleRoot] at hp
    intro j; simpa using hp j

theorem crossing (i : Q.B) {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) (hp : ∀ j, 0 ≤ γ j)
    (hn : ∀ j, grp Q (Q.cs.simple i) γ j ≤ 0) : γ = simpleRoot i := by
  have he : γ = γ i • simpleRoot i := by
    ext j; by_cases hij : i = j
    · subst j; simp [simpleRoot,Finsupp.smul_apply]
    · have h := hn j
      simp [grp,geometricRepresentation_simple_apply,simpleRoot,Finsupp.single_apply,hij,Finsupp.smul_apply] at h ⊢
      exact le_antisymm h (hp j)
  have norm : bf Q γ γ = 1 := by
    obtain ⟨w,k,hk⟩ := hr
    rw [← hk]; exact geometricForm_root_self Q.cs w k
  conv at norm => lhs; rw [he]
  have hn' : γ i * (γ i) = 1 := by
    simpa [bf,smul_eq_mul,geometricForm_simpleRoot_self] using norm
  have h := hp i
  have h1 : γ i = 1 := by nlinarith
  conv_lhs => rw [he,h1,one_smul]

theorem own_colour_neg (i : Q.B) : grp Q (Q.chi.prod (Q.chi.colour i)) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [colour_act]
  by_cases hj : i = j
  · subst j; simp [bf, geometricForm_simpleRoot_self,simpleRoot_apply_self] <;> norm_num
  · by_cases hc : Q.chi.colour j = Q.chi.colour i
    · rw [if_pos hc, show bf Q (simpleRoot i) (simpleRoot j) = 0 from geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hj hc.symm]
      simp [simpleRoot,hj]
    · simp [hc, simpleRoot,Finsupp.single_apply,hj]

theorem product_cross (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (hc : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (s.noncommProd Q.cs.simple hc) r i) :
    ∃ i ∈ s, r = simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (hn (by simpa [grp] using hr.2))
  | @insert i s hi ih =>
    have hc' : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    let w := s.noncommProd Q.cs.simple hc'
    have hs' := fun j (hj : j ∈ s) => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,group_mul] at hn
    have hroot : grp Q w r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs w hr.1
    by_cases hpos : ∀ j, 0 ≤ grp Q w r j
    · have hneg := (sign_root Q (geometricRepresentation_mem_roots Q.cs (Q.cs.simple i) hroot)).resolve_left hn
      have eq := crossing Q i hroot hpos hneg
      have hfix : grp Q w (simpleRoot i) = simpleRoot i := by
        rw [show grp Q w (simpleRoot i) = _ from colour_sum Q d s hs' hc' _]
        have hz (j) (hj : j ∈ s) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun h => hi (h ▸ hj))
            ((hs i (Finset.mem_insert_self ..)).trans (hs' j hj).symm)
        simp [Finset.sum_eq_zero (fun j hj => show (2*bf Q (simpleRoot i) (simpleRoot j)) • simpleRoot j = 0 by rw [hz j hj]; simp)]
      exact ⟨i,Finset.mem_insert_self ..,geometricRepresentation_apply_injective Q.cs w (eq.trans hfix.symm)⟩
    · obtain ⟨j,hj,e⟩ := ih hs' hc' hpos
      exact ⟨j,Finset.mem_insert_of_mem hj,e⟩

theorem colour_cross (d : Bool) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (Q.chi.prod d) r i) : ∃ i, Q.chi.colour i = d ∧ r = simpleRoot i := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  obtain ⟨i,hi,e⟩ := product_cross Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ r hr hn
  exact ⟨i,(Finset.mem_filter.mp hi).2,e⟩

theorem prod_inv (d : Bool) : (Q.chi.prod d)⁻¹ = Q.chi.prod d :=
  inv_eq_of_mul_eq_one_right (colour_invol Q d)

end U09b2Aux

end HXRF

namespace HXRF

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09b3Aux

variable (Q : CoxFactor)

theorem mul_apply (u v : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (u * v) x = grp Q u (grp Q v x) :=
  F16.Glue.geometricRepresentation_mul_apply _ _ _ _

theorem one_apply (x : Q.B →₀ ℝ) : grp Q 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply _ _

noncomputable abbrev col (d : Bool) := grp Q (Q.chi.prod d)

theorem _root_.HXP1SIGNAux.col_bridge : @HXP1SIGNAux.Foundation.HXRF.U09b3Aux.col = @_root_.HXFUSS.col := rfl

theorem prod_sq (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 :=
  F50.LemmaD.prod_mul_self_eq Q.chi d

theorem xv_eqn (x : Q.B →₀ ℝ) :
    xv Q.chi x - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi x) = x :=
  (F16.one_sub_cox_bijective Q.cs Q.chi).2 x

theorem col_col (d : Bool) (x : Q.B →₀ ℝ) : col Q d (col Q d x) = x := by
  rw [← mul_apply, prod_sq, one_apply]

theorem lam_equation (x : Q.B →₀ ℝ) :
    col Q false (lam Q x) - col Q true (lam Q x) = x := by
  unfold lam cw
  rw [col_col]
  simpa only [mul_apply] using xv_eqn Q x

theorem lam_unique (a y : Q.B →₀ ℝ) (h : col Q false y - col Q true y = a) :
    lam Q a = y := by
  have he := (lam_equation Q a).trans h.symm
  let d := lam Q a - y
  have hd : col Q false d = col Q true d := by
    dsimp [d]
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_add_eq_add.mp he |> fun e => by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa [add_comm, add_left_comm, add_assoc] using e
  have hzero := F16.Glue.lemma0_fix Q.cs Q.chi d (by
    change grp Q (_ * _) d = d
    rw [mul_apply, hd, col_col])
  exact sub_eq_zero.mp hzero

theorem lam_cKb (F : Refl) (x : Q.B →₀ ℝ) :
    lam Q (cKb Q F x) = - col Q (match F with | .S => false | .SR => true) (lam Q x) := by
  apply lam_unique
  cases F <;> simp only [cKb, cK, map_neg]
  · change -(col Q false (col Q false _)) - -(col Q true (col Q false _)) = col Q true x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel
  · change -(col Q false (col Q true _)) - -(col Q true (col Q true _)) = col Q false x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel

end U09b3Aux

end HXRF

namespace HXU06

open F1 _root_.F16 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06sAux

lemma lam_neg (Q : CoxFactor) (a : Q.B →₀ ℝ) : lam Q (-a) = -lam Q a := by
  let f := LinearMap.id - grp Q (Q.chi.prod true * Q.chi.prod false)
  have hx (v : Q.B →₀ ℝ) : f (xv Q.chi v) = v := (F16.one_sub_cox_bijective Q.cs Q.chi).2 v
  have hinj : Function.Injective f := (F16.one_sub_cox_bijective Q.cs Q.chi).1.1
  have hn : xv Q.chi (-a) = -xv Q.chi a := hinj (by rw [hx, map_neg, hx])
  simp only [HXRF.lam, hn, map_neg]

end U06sAux

end HXU06

namespace HXU06

open F1 _root_.F16 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06dAux

open scoped BigOperators

open _root_.F16 F16 F18 HXRF

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)

variable {ι : Type*} [Fintype ι]

variable {κ : Type*} [Fintype κ]

noncomputable def lamE : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective
    ({ toFun := lam Q
       map_add' := fun a b => by simp [HXRF.lam, F44.Orth.xv_add Q.cs]
       map_smul' := fun s a => by simp [HXRF.lam, F44.Orth.xv_smul Q.cs] } : V →ₗ[ℝ] V) (by
    constructor
    · intro a b h
      have he := F16.Glue.geometricRepresentation_apply_injective Q.cs (cw Q) h
      change xv Q.chi a = xv Q.chi b at he
      rw [← F44.Bridge.xv_sub Q.cs Q.chi a, he, F44.Bridge.xv_sub]
    · intro y
      let v := grp Q (cw Q)⁻¹ y
      refine ⟨v - grp Q (Q.chi.prod true * Q.chi.prod false) v, ?_⟩
      change grp Q (cw Q) (xv Q.chi _) = y
      have hv : xv Q.chi (v - grp Q (Q.chi.prod true * Q.chi.prod false) v) = v :=
        (F44.Bridge.xv_eq_iff Q.cs Q.chi _ v).mpr rfl
      rw [hv]
      exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs _ y)

end U06dAux

end HXU06

namespace HXU06

open F1 _root_.F16 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06oAux

section RootLevels

variable (Q : CoxFactor)

abbrev colour20 : F20.Bicolouring Q.cs := ⟨Q.chi.colour,Q.chi.comm⟩

abbrev colour26 : F26.Bicolouring Q.cs := ⟨Q.chi.colour,Q.chi.comm⟩

noncomputable def aw (e : Bool) (k : ℕ) := Q.cs.wordProd (F20.awList (colour20 Q) e k)

theorem aw_left (e : Bool) (k : ℕ) : aw Q e (k+1) = Q.chi.prod e * aw Q (!e) k := by
  change Q.cs.wordProd (F20.classList (colour20 Q) e ++ F20.awList (colour20 Q) (!e) k) = _
  rw [CoxeterSystem.wordProd_append,F20.Glue.wordProd_classList]
  rfl

theorem aw_nonneg (e : Bool) (k : ℕ) (hk : k < Q.chi.order) (i : Q.B)
    (hi : (if k % 2 = 0 then e else !e) = Q.chi.colour i) :
    IsNonneg (grp Q (aw Q e k) (simpleRoot i)) := by
  apply F20.PathApi.prefix_nonneg_aux Q.cs (colour20 Q) _ i e k hk hi
  intro b
  have he (k : ℕ) (e : Bool) : F20.awList (colour20 Q) e k = F26.awList (colour26 Q) e k := by
    induction k generalizing e with
    | zero => rfl
    | succ k ih =>
      change F20.classList (colour20 Q) e ++ F20.awList (colour20 Q) (!e) k =
        F26.classList (colour26 Q) e ++ F26.awList (colour26 Q) (!e) k
      rw [ih]
      rfl
  rw [he]
  exact F26.hred Q.cs Q.irr (colour26 Q) b

end RootLevels

end U06oAux

end HXU06

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
  F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace HXRF.LD3AAux

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09b3Aux

variable (Q : CoxFactor)

export _root_.HXFUSS (col)

end U09b3Aux

end HXRF.LD3AAux

namespace HXRF.LD3BAux

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09b3Aux

variable (Q : CoxFactor)

export _root_.HXFUSS (col)

end U09b3Aux

end HXRF.LD3BAux

namespace HXRF.LD4Aux

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09b2Aux

open F16.Glue

variable (Q : CoxFactor)

theorem group_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, geometricRepresentation_simple_apply, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [geometricForm_comm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem colour_invol (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  let s := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = d)
  have gen (t : Finset Q.B) (hc : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      t.noncommProd Q.cs.simple hc * t.noncommProd Q.cs.simple hc = 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have ht : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
        fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hc' : Commute (Q.cs.simple i) (t.noncommProd Q.cs.simple ht) := by
        apply Finset.noncommProd_induction
        · exact fun _ _ => Commute.mul_right
        · exact Commute.one_right _
        · exact fun j hj => hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
      calc
        _ = (Q.cs.simple i * Q.cs.simple i) * (t.noncommProd Q.cs.simple ht * t.noncommProd Q.cs.simple ht) := by
          rw [mul_assoc, ← mul_assoc (t.noncommProd _ ht), ← hc'.eq]; group
        _ = 1 := by rw [ih, Q.cs.simple_mul_simple_self, one_mul]
  exact gen s _

theorem lam_pair (a : Q.B →₀ ℝ) (i : Q.B) :
    bf Q (lam Q a) (simpleRoot i) = (if Q.chi.colour i = true then 1 else -1) * a i / 2 := by
  let y := lam Q a
  have hw : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change grp Q _ (grp Q _ _) = _
    rw [← group_mul, cw, colour_invol]; simp [grp]
  have h := congrArg (fun x : Q.B →₀ ℝ => x i) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  change (xv Q.chi a) i - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) i = a i at h
  rw [group_mul] at h
  change (xv Q.chi a) i - grp Q (Q.chi.prod true) y i = a i at h
  rw [← hw, colour_act, colour_act] at h
  change bf Q y _ = _
  cases hi : Q.chi.colour i <;> simp [hi] at h ⊢ <;> linarith

end U09b2Aux

namespace U09b3Aux

variable (Q : CoxFactor)

export _root_.HXFUSS (col)

end U09b3Aux

end HXRF.LD4Aux
end

section
namespace RSIDE

open F1 _root_.F16 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

noncomputable def alt (Q : CoxFactor) : Bool → ℕ → Q.G
  | _, 0 => 1
  | e, k + 1 => Q.chi.prod e * alt Q (!e) k

noncomputable def xw (Q : CoxFactor) (F : F16.Refl) (s : ℕ) : Q.G := alt Q (!(HXU06.jcol F)) s

noncomputable def uw (Q : CoxFactor) (F : F16.Refl) (s : ℕ) : Q.G := alt Q (HXU06.jcol F) s

def InInv (Q : CoxFactor) (x : Q.G) (g : Q.B →₀ ℝ) : Prop :=
  IsPosRoot Q g ∧ IsNegRoot Q (grp Q x⁻¹ g)

def InSlice (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ) : Prop :=
  (s = 0 ∧ ¬ InJ Q F i ∧ b = -simpleRoot i) ∨
  (1 ≤ s ∧ s ≤ Q.chi.order ∧ (InJ Q F i ↔ s % 2 = 1) ∧ b = grp Q (uw Q F (s - 1)) (simpleRoot i)) ∨
  (s = Q.chi.order + 1 ∧ ∃ j, InJ Q F j ∧ b = -simpleRoot j ∧ i = F16.opp Q.cs Set.univ j)

end RSIDE

namespace SLC

open F1 _root_.F16 F16 F18 HXRF RSIDE

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def SLC_A : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ s t g, s ≤ t → t ≤ Q.chi.order → InInv Q (xw Q F s) g → InInv Q (xw Q F t) g) ∧
    (∀ g, IsPosRoot Q g → InInv Q (xw Q F Q.chi.order) g) ∧
    (∀ b, b ∈ aPos Q.cs ↔ ∃ s i, InSlice Q F s i b) ∧
    (∀ b, IsPosRoot Q b ↔ ∃ s i, 1 ≤ s ∧ s ≤ Q.chi.order ∧ InSlice Q F s i b) ∧
    (∀ b s i t k, InSlice Q F s i b → InSlice Q F t k b → s = t ∧ i = k)

def SLC_B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ), InSlice Q F s i b →
    (s ≤ Q.chi.order → lam Q b = (epsJ F / 2) • grp Q (xw Q F s) (omegaV Q i)) ∧
    (1 ≤ s → lam Q b = (epsJ F / 2) • grp Q (xw Q F (s - 1)) (omegaV Q i))

def SLC_C : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl),
    (∀ k, k ≤ Q.chi.order → uw Q F k * F16.longest Q.cs Set.univ = xw Q F (Q.chi.order - k)) ∧
    (∀ s i b, s ≤ Q.chi.order → InSlice Q F s i b →
      InSlice Q F (Q.chi.order - s) (F16.opp Q.cs Set.univ i) (cKb Q F b)) ∧
    (∀ s i b, 1 ≤ s → InSlice Q F s i b →
      InSlice Q F (Q.chi.order + 2 - s) (F16.opp Q.cs Set.univ i) (grp Q (Q.chi.prod (HXU06.jcol F)) b))

def SLC_D : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (s : ℕ) (i : Q.B) (b g : Q.B →₀ ℝ), InSlice Q F s i b → IsPosRoot Q g →
    (s ≤ Q.chi.order → (InInv Q (xw Q F s) g → epsJ F * bf Q g (lam Q b) ≤ 0) ∧
      (¬ InInv Q (xw Q F s) g → 0 ≤ epsJ F * bf Q g (lam Q b))) ∧
    (s = Q.chi.order + 1 → epsJ F * bf Q g (lam Q b) ≤ 0)

def UNIT_SLC : Prop := SLC_A ∧ SLC_B ∧ SLC_C ∧ SLC_D

end SLC
end

section
namespace HXSLCAux

open F1 _root_.F16 F16 F18 HXRF RSIDE

open HXRF.U09b2Aux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

def phase (e : Bool) (n : ℕ) : Bool := if n % 2 = 0 then e else !e

theorem phase_succ (e : Bool) (n : ℕ) : phase e (n+1) = phase (!e) n := by
  by_cases h : n % 2 = 0
  · simp [phase,h,show (n+1)%2 ≠ 0 by omega]
  · simp [phase,h,show (n+1)%2 = 0 by omega]

theorem phase_flip (e : Bool) (n : ℕ) : phase (!e) n = !(phase e n) := by
  by_cases h : n % 2 = 0 <;> simp [phase,h]

theorem alt_eq_aw (e : Bool) (n : ℕ) : alt Q e n = HXU06.U06oAux.aw Q e n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [alt,HXU06.U06oAux.aw_left,ih]

theorem alt_left (e : Bool) (n : ℕ) : alt Q e (n+1) = Q.chi.prod e * alt Q (!e) n := rfl

theorem alt_right (e : Bool) (n : ℕ) :
    alt Q e (n+1) = alt Q e n * Q.chi.prod (phase e n) := by
  induction n generalizing e with
  | zero => simp [alt,phase]
  | succ n ih =>
    rw [phase_succ,alt_left Q e (n+1),ih (!e),alt_left Q e n,mul_assoc]

theorem alt_long (e : Bool) : alt Q e Q.chi.order = longest Q.cs Set.univ := by
  rw [alt_eq_aw]
  exact F20.Glue.wordProd_awList_order Q.cs Q.irr (HXU06.U06oAux.colour20 Q) e

theorem alt_complement (e : Bool) (n : ℕ) (hn : n ≤ Q.chi.order) :
    alt Q e n * longest Q.cs Set.univ = alt Q (!e) (Q.chi.order-n) := by
  induction n generalizing e with
  | zero => simp [alt,alt_long]
  | succ n ih =>
    have hn' : Q.chi.order-n = (Q.chi.order-(n+1))+1 := by omega
    rw [alt_left Q e n,mul_assoc,ih (!e) (by omega),Bool.not_not,hn',alt_left,
      ← mul_assoc,colour_invol,one_mul]

noncomputable abbrev star (i : Q.B) := F16.opp Q.cs Set.univ i

theorem star_star (i : Q.B) : star Q (star Q i) = i := (F9.opp_univ_involutive Q.cs).1 i

theorem star_colour (i : Q.B) :
    Q.chi.colour (star Q i) = phase (Q.chi.colour i) Q.chi.order := by
  have cc := F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)
  by_cases hp : Q.chi.order % 2 = 0
  · exact (cc.1.mp (Nat.even_iff.mpr hp) i).trans (ite_eq_left hp).symm
  · have h := cc.2.1.mp (Nat.odd_iff.mpr (show Q.chi.order % 2 = 1 by omega)) i
    change Q.chi.colour (star Q i) ≠ Q.chi.colour i at h
    cases h₁ : Q.chi.colour (star Q i) <;> cases h₂ : Q.chi.colour i <;> simp_all [phase]

theorem phase_star (e : Bool) (n t : ℕ) (hp : (n+t)%2 = Q.chi.order%2) (i : Q.B)
    (hi : Q.chi.colour i = phase e n) : Q.chi.colour (star Q i) = phase e t := by
  rw [star_colour,hi]
  by_cases hn : n%2=0 <;> by_cases ht : t%2=0 <;>
    by_cases hh : Q.chi.order%2=0 <;> simp_all [phase] <;> omega

theorem inJ_col (F : Refl) (i : Q.B) : InJ Q F i ↔ Q.chi.colour i = HXU06.jcol F := by
  cases F <;> rfl

theorem slice_zero (F : Refl) (i : Q.B) (b : Q.B →₀ ℝ) :
    InSlice Q F 0 i b ↔ Q.chi.colour i = !(HXU06.jcol F) ∧ b = -simpleRoot i := by
  simp only [InSlice, inJ_col, false_and, true_and,
    Nat.zero_ne_add_one, or_false]
  cases Q.chi.colour i <;> cases HXU06.jcol F <;> simp

theorem slice_succ (F : Refl) (n : ℕ) (i : Q.B) (b : Q.B →₀ ℝ) :
    InSlice Q F (n+1) i b ↔ n ≤ Q.chi.order ∧
      Q.chi.colour i = phase (HXU06.jcol F) n ∧ b = grp Q (uw Q F n) (simpleRoot i) := by
  have hc : (InJ Q F i ↔ (n+1)%2=1) ↔ Q.chi.colour i = phase (HXU06.jcol F) n := by
    rw [inJ_col]
    by_cases h : n%2=0
    · simp [phase,h,show (n+1)%2=1 by omega]
    · cases Q.chi.colour i <;> cases HXU06.jcol F <;> simp [phase,h,show (n+1)%2=0 by omega]
  have hf (j : Q.B) : Q.chi.colour (star Q j) = phase (HXU06.jcol F) Q.chi.order ↔ InJ Q F j := by
    rw [star_colour,inJ_col]
    by_cases h : Q.chi.order%2=0 <;> simp [phase,h]
  have he (j : Q.B) : grp Q (uw Q F Q.chi.order) (simpleRoot j) = -simpleRoot (star Q j) := by
    rw [uw,alt_long]; exact F9.longest_simpleRoot Q.cs j
  simp only [InSlice,Nat.succ_ne_zero,false_and,false_or,Nat.succ_sub_one,
    Nat.succ_le_succ_iff,Nat.zero_le,true_and,hc,Nat.add_right_cancel_iff]
  constructor
  · rintro (⟨hn,hi,hb⟩ | ⟨rfl,j,hj,hb,rfl⟩)
    · exact ⟨by omega,hi,hb⟩
    · exact ⟨le_rfl,(hf _).2 hj,by rw [he,star_star,hb]⟩
  · rintro ⟨hn,hi,hb⟩
    obtain h | rfl := lt_or_eq_of_le hn
    · exact Or.inl ⟨by omega,hi,hb⟩
    · exact Or.inr ⟨rfl,star Q i,(hf _).1 (by rwa [star_star]),hb.trans (he _), (star_star Q i).symm⟩

noncomputable abbrev back (e : Bool) (n : ℕ) (g : Q.B →₀ ℝ) :=
  grp Q (alt Q e n)⁻¹ g

theorem back_succ (e : Bool) (n : ℕ) (g : Q.B →₀ ℝ) :
    back Q e (n+1) g = grp Q (Q.chi.prod (phase e n)) (back Q e n g) := by
  rw [back,alt_right,mul_inv_rev,prod_inv,group_mul]

theorem unback (e : Bool) (n : ℕ) (g v : Q.B →₀ ℝ) :
    back Q e n g = v ↔ g = grp Q (alt Q e n) v := by
  constructor
  · rintro rfl
    exact (F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs _ _).symm
  · rintro rfl; exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs _ _

theorem prefix_pos (e : Bool) {n : ℕ} (hn : n < Q.chi.order) (i : Q.B)
    (hi : Q.chi.colour i = phase e n) :
    IsPosRoot Q (grp Q (alt Q e n) (simpleRoot i)) := by
  refine ⟨⟨_,i,rfl⟩,?_⟩
  rw [alt_eq_aw]
  exact HXU06.U06oAux.aw_nonneg Q e n hn i hi.symm

theorem back_root (e : Bool) (n : ℕ) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) :
    back Q e n g ∈ roots Q.cs := F8.Bridge.geometricRepresentation_mem_roots Q.cs _ hg.1

theorem back_last (e : Bool) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) :
    IsNegRoot Q (back Q e Q.chi.order g) := by
  unfold back
  rw [alt_long,show (longest Q.cs Set.univ)⁻¹ = longest Q.cs Set.univ from F20.Glue.longest_inv Q.cs]
  have h : grp Q (longest Q.cs Set.univ) g ∈
      (fun r => grp Q (longest Q.cs Set.univ) r) '' positiveRoots Q.cs := ⟨_,hg,rfl⟩
  change _ ∈ (fun β => F20.CoxeterSystem.geometricRepresentation Q.cs (F20.longest Q.cs Set.univ) β) '' F20.positiveRoots Q.cs at h
  rw [(F20.Glue.longest_roots_univ Q.cs).1] at h
  exact h

theorem neg_not_pos {g : Q.B →₀ ℝ} (h : IsNegRoot Q g) : ¬ IsNonneg g :=
  fun hp => (F8.root_nonneg_or_nonpos Q.cs g h.1).2 ⟨hp,h.2⟩

theorem persists (e : Bool) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) {s t : ℕ}
    (hst : s ≤ t) (ht : t ≤ Q.chi.order) (hs : IsNegRoot Q (back Q e s g)) :
    IsNegRoot Q (back Q e t g) := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ n _ ih =>
    have hn := ih (by omega)
    have hr := back_root Q e (n+1) hg
    refine ⟨hr,(sign_root Q hr).resolve_left ?_⟩
    intro hnext
    have hp : IsPosRoot Q (-back Q e n g) :=
      ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).2 hn.1,fun j => neg_nonneg.mpr (hn.2 j)⟩
    obtain ⟨i,hi,he⟩ := colour_cross Q (phase e n) _ hp (by
      intro h
      apply root_ne_zero' Q hr
      ext j
      have hj := h j
      rw [map_neg,← back_succ] at hj
      exact le_antisymm (neg_nonneg.mp (by simpa only [Finsupp.neg_apply] using hj)) (hnext j))
    have h := (unback Q e n g _).1 (neg_eq_iff_eq_neg.mp he)
    rw [map_neg] at h
    have p := prefix_pos Q e (by omega : n < Q.chi.order) i hi
    exact root_ne_zero' Q hg.1 (Finsupp.ext fun j => le_antisymm (by rw [h]; exact neg_nonpos.mpr (p.2 j)) (hg.2 j))

theorem cross_of_prefix (e : Bool) (n : ℕ) (i : Q.B) (g : Q.B →₀ ℝ)
    (hi : Q.chi.colour i = phase e n) (he : g = grp Q (alt Q e n) (simpleRoot i)) :
    IsNonneg (back Q e n g) ∧ IsNegRoot Q (back Q e (n+1) g) := by
  have h := (unback Q e n g _).2 he
  rw [back_succ,h,← hi,own_colour_neg]
  constructor
  · intro j; simp [simpleRoot,Finsupp.single_apply,apply_ite]
  · refine ⟨(F16.Glue.neg_mem_roots_iff Q.cs _).2 ⟨1,i,by simp⟩,?_⟩
    intro j; by_cases hj : i = j <;> simp [simpleRoot,hj]

theorem crossing_exists (e : Bool) {g : Q.B →₀ ℝ} (hg : IsPosRoot Q g) :
    ∃ n i, n < Q.chi.order ∧ Q.chi.colour i = phase e n ∧ g = grp Q (alt Q e n) (simpleRoot i) := by
  classical
  have ex : ∃ n, ¬ IsNonneg (back Q e n g) := ⟨_,neg_not_pos Q (back_last Q e hg)⟩
  let m := Nat.find ex
  have hm : ¬ IsNonneg (back Q e m g) := Nat.find_spec ex
  have hle : m ≤ Q.chi.order := Nat.find_min' ex (neg_not_pos Q (back_last Q e hg))
  have h0 : IsNonneg (back Q e 0 g) := by simpa [back,alt,grp] using (show IsNonneg g from hg.2)
  obtain ⟨n,hn⟩ : ∃ n, m = n+1 := Nat.exists_eq_succ_of_ne_zero (fun h => hm (h ▸ h0))
  have hp : IsNonneg (back Q e n g) := by
    by_contra h; have := Nat.find_min' ex h; change m ≤ n at this; omega
  rw [hn,back_succ] at hm
  obtain ⟨i,hi,he⟩ := colour_cross Q _ _ ⟨back_root Q e n hg,hp⟩ hm
  exact ⟨n,i,by omega,hi,(unback Q e n g _).1 he⟩

theorem simple_inj {i j : Q.B} (he : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j) : i = j := by
  by_contra hn
  have := DFunLike.congr_fun he i
  simp [simpleRoot,hn] at this

theorem prefix_unique (e : Bool) {b : Q.B →₀ ℝ} {n m : ℕ} {i j : Q.B}
    (hn : n < Q.chi.order) (hm : m < Q.chi.order)
    (hi : Q.chi.colour i = phase e n) (hj : Q.chi.colour j = phase e m)
    (hb : b = grp Q (alt Q e n) (simpleRoot i)) (hb' : b = grp Q (alt Q e m) (simpleRoot j)) :
    n = m ∧ i = j := by
  have hg : IsPosRoot Q b := hb ▸ prefix_pos Q e hn i hi
  have c := cross_of_prefix Q e n i b hi hb
  have d := cross_of_prefix Q e m j b hj hb'
  have he : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · exact False.elim (neg_not_pos Q (persists Q e hg h hm.le c.2) d.1)
    · exact h
    · exact False.elim (neg_not_pos Q (persists Q e hg h hn.le d.2) c.1)
  subst m
  exact ⟨rfl,simple_inj Q (((unback Q e n b _).2 hb).symm.trans ((unback Q e n b _).2 hb'))⟩

theorem inner_pos (F : Refl) {s : ℕ} {i : Q.B} {b : Q.B →₀ ℝ}
    (hs : 1 ≤ s) (ht : s ≤ Q.chi.order) (hb : InSlice Q F s i b) : IsPosRoot Q b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨_,hc,rfl⟩ := (slice_succ Q F n i b).1 hb
  exact prefix_pos Q _ (by omega) i hc

theorem positive_slices (F : Refl) (b : Q.B →₀ ℝ) :
    IsPosRoot Q b ↔ ∃ s i, 1 ≤ s ∧ s ≤ Q.chi.order ∧ InSlice Q F s i b := by
  constructor
  · intro hb
    obtain ⟨n,i,hn,hi,he⟩ := crossing_exists Q (HXU06.jcol F) hb
    exact ⟨n+1,i,by omega,by omega,(slice_succ Q F n i b).2 ⟨hn.le,hi,he⟩⟩
  · rintro ⟨s,i,hs,ht,hi⟩; exact inner_pos Q F hs ht hi

theorem negative_simple_not_pos (j : Q.B) : ¬ IsPosRoot Q (-simpleRoot j) := by
  intro h; have hj := h.2 j; norm_num [simpleRoot] at hj

theorem slice_label (F : Refl) {b : Q.B →₀ ℝ} {s : ℕ} {i : Q.B} (h : InSlice Q F s i b) :
    b ∈ aPos Q.cs := by
  apply (_root_.F16.mem_aPos Q.cs b).2
  rcases h with ⟨_,_,he⟩ | ⟨hl,hu,hc,he⟩ | ⟨_,j,_,he,_⟩
  · exact Or.inr ⟨_,he⟩
  · exact Or.inl (inner_pos Q F hl hu (Or.inr (Or.inl ⟨hl,hu,hc,he⟩)))
  · exact Or.inr ⟨_,he⟩

theorem neg_slice_cases (F : Refl) {j i : Q.B} {s : ℕ} (h : InSlice Q F s i (-simpleRoot j)) :
    (s = 0 ∧ ¬ InJ Q F j ∧ j = i) ∨
    (s = Q.chi.order+1 ∧ InJ Q F j ∧ i = star Q j) := by
  rcases h with ⟨hs,hi,he⟩ | ⟨hl,hu,hc,he⟩ | ⟨hs,k,hk,he,hi⟩
  · obtain rfl := simple_inj Q (neg_inj.mp he)
    exact Or.inl ⟨hs,hi,rfl⟩
  · exact False.elim (negative_simple_not_pos Q j (inner_pos Q F hl hu (Or.inr (Or.inl ⟨hl,hu,hc,he⟩))))
  · obtain rfl := simple_inj Q (neg_inj.mp he)
    exact Or.inr ⟨hs,hk,hi⟩

theorem pos_slice_bounds (F : Refl) {s : ℕ} {i : Q.B} {b : Q.B →₀ ℝ}
    (hg : IsPosRoot Q b) (h : InSlice Q F s i b) : 1 ≤ s ∧ s ≤ Q.chi.order := by
  rcases h with ⟨_,_,rfl⟩ | ⟨hl,hu,_⟩ | ⟨_,j,_,rfl,_⟩
  · exact False.elim (negative_simple_not_pos Q i hg)
  · exact ⟨hl,hu⟩
  · exact False.elim (negative_simple_not_pos Q j hg)

theorem slices_A : SLC.SLC_A := by
  intro Q F
  refine ⟨?_,?_,?_,positive_slices Q F,?_⟩
  · intro s t g hst ht h
    exact ⟨h.1,persists Q _ h.1 hst ht h.2⟩
  · intro g hg; exact ⟨hg,back_last Q _ hg⟩
  · intro b
    constructor
    · intro h
      rcases (_root_.F16.mem_aPos Q.cs b).1 h with hg | ⟨j,rfl⟩
      · obtain ⟨s,i,_,_,hs⟩ := (positive_slices Q F b).1 hg
        exact ⟨s,i,hs⟩
      · by_cases hj : InJ Q F j
        · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,j,hj,rfl,rfl⟩)⟩
        · exact ⟨0,j,Or.inl ⟨rfl,hj,rfl⟩⟩
    · rintro ⟨s,i,h⟩; exact slice_label Q F h
  · intro b s i t j hs ht
    rcases (_root_.F16.mem_aPos Q.cs b).1 (slice_label Q F hs) with hg | ⟨k,rfl⟩
    · have a := pos_slice_bounds Q F hg hs
      have d := pos_slice_bounds Q F hg ht
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      obtain ⟨_,hi,he⟩ := (slice_succ Q F n i b).1 hs
      obtain ⟨_,hj,hf⟩ := (slice_succ Q F m j b).1 ht
      obtain ⟨rfl,rfl⟩ := prefix_unique Q _ (by omega : n < Q.chi.order) (by omega : m < Q.chi.order) hi hj he hf
      exact ⟨rfl,rfl⟩
    · rcases neg_slice_cases Q F hs with ⟨rfl,h,rfl⟩ | ⟨rfl,h,rfl⟩ <;>
        rcases neg_slice_cases Q F ht with ⟨rfl,h',rfl⟩ | ⟨rfl,h',rfl⟩ <;> simp_all

def weightSign (e : Bool) : ℝ := if e then 1 else -1

theorem sign_flip (e : Bool) : weightSign (!e) = -weightSign e := by
  cases e <;> norm_num [weightSign]

theorem eps_eq (F : Refl) : epsJ F = weightSign (HXU06.jcol F) := by cases F <;> rfl

theorem lam_simple (i : Q.B) :
    lam Q (simpleRoot i) = (weightSign (Q.chi.colour i) / 2) • omegaV Q i := by
  apply pair_ext Q
  intro j
  rw [lam_pair]
  change _ = (F16.CoxeterMatrix.geometricForm Q.M (_ • omegaV Q i)) (simpleRoot j)
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change _ = _ * bf Q (omegaV Q i) (simpleRoot j)
  rw [omegaV_spec Q i (omega_exists Q i) j]
  by_cases he : j = i
  · subst j; simp [weightSign,simpleRoot]
  · simp [simpleRoot,he]

theorem omega_fix (e : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ e) :
    grp Q (Q.chi.prod e) (omegaV Q i) = omegaV Q i := by
  ext j
  rw [colour_act,omegaV_spec Q i (omega_exists Q i) j]
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj]

theorem prefix_lam (e : Bool) (n : ℕ) (i : Q.B) (hi : Q.chi.colour i = phase e n) :
    lam Q (grp Q (alt Q e n) (simpleRoot i)) =
      (weightSign e / 2) • grp Q (alt Q (!e) n) (omegaV Q i) := by
  induction n generalizing e with
  | zero =>
    change Q.chi.colour i = e at hi
    simpa [alt,grp,hi] using lam_simple Q i
  | succ n ih =>
    rw [phase_succ] at hi
    rw [alt_left Q e n,alt_left Q (!e) n,group_mul,group_mul,U07Aux.lam_block,
      ih (!e) hi,map_smul,sign_flip,neg_div,neg_smul,neg_neg]

theorem slices_B : SLC.SLC_B := by
  intro Q F s i b h
  cases s with
  | zero =>
    obtain ⟨hi,rfl⟩ := (slice_zero Q F i b).1 h
    constructor
    · intro _
      rw [HXU06.U06sAux.lam_neg,lam_simple,hi,sign_flip,eps_eq]
      simp [xw,alt,grp,neg_div]
    · omega
  | succ n =>
    obtain ⟨hn,hi,rfl⟩ := (slice_succ Q F n i b).1 h
    have hpre := prefix_lam Q _ n i hi
    rw [← eps_eq] at hpre
    refine ⟨?_,fun _ => hpre⟩
    intro _
    change _ = _ • grp Q (alt Q (!(HXU06.jcol F)) (n+1)) (omegaV Q i)
    rw [alt_right,group_mul,omega_fix]
    · exact hpre
    · rw [hi,phase_flip]; cases phase (HXU06.jcol F) n <;> decide

theorem signed_pair (F : Refl) (w : Q.G) (g : Q.B →₀ ℝ) (i : Q.B) :
    epsJ F * bf Q g ((epsJ F / 2) • grp Q w (omegaV Q i)) =
      (grp Q w⁻¹ g) i / 2 := by
  have hinv := U07Aux.form_invariant Q w (grp Q w⁻¹ g) (omegaV Q i)
  change bf Q (grp Q w (grp Q w⁻¹ g)) (grp Q w (omegaV Q i)) = _ at hinv
  rw [show grp Q w (grp Q w⁻¹ g) = g from F8.Bridge.geometricRepresentation_apply_inv_apply Q.cs w g] at hinv
  change bf Q g (grp Q w (omegaV Q i)) = bf Q (grp Q w⁻¹ g) (omegaV Q i) at hinv
  rw [omega_pair] at hinv
  unfold bf
  rw [map_smul,smul_eq_mul]
  change epsJ F * (_ * bf Q g (grp Q w (omegaV Q i))) = _
  rw [hinv]
  cases F <;> norm_num [epsJ] <;> ring

theorem slices_D : SLC.SLC_D := by
  intro Q F s i b g hs hg
  obtain ⟨hw,hp⟩ := slices_B Q F s i b hs
  constructor
  · intro ht
    rw [hw ht,signed_pair]
    constructor
    · intro h; exact div_nonpos_of_nonpos_of_nonneg (h.2.2 i) (by norm_num)
    · intro h
      have hr := back_root Q (!(HXU06.jcol F)) s hg
      have hn := (sign_root Q hr).resolve_right (fun hn => h ⟨hg,hr,hn⟩)
      exact div_nonneg (hn i) (by norm_num)
  · rintro rfl
    rw [hp (by omega),Nat.add_sub_cancel,signed_pair]
    exact div_nonpos_of_nonpos_of_nonneg ((back_last Q (!(HXU06.jcol F)) hg).2 i) (by norm_num)

theorem slice_signed (F : Refl) (s : ℕ) (i : Q.B) (b : Q.B →₀ ℝ) :
    InSlice Q F s i b ↔ s ≤ Q.chi.order+1 ∧ Q.chi.colour i = phase (!(HXU06.jcol F)) s ∧
      b = -grp Q (alt Q (HXU06.jcol F) s) (simpleRoot i) := by
  cases s with
  | zero => simp [slice_zero,phase,alt,grp]
  | succ n =>
    rw [slice_succ,phase_succ,Bool.not_not,Nat.succ_le_succ_iff]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hi
    rw [alt_right,group_mul,← hi,own_colour_neg,map_neg,neg_neg]
    rfl

theorem complement_root (e : Bool) (n : ℕ) (hn : n ≤ Q.chi.order) (i : Q.B) :
    grp Q (alt Q e n) (simpleRoot i) =
      -grp Q (alt Q (!e) (Q.chi.order-n)) (simpleRoot (star Q i)) := by
  rw [← alt_complement Q e n hn,group_mul,
    show grp Q (longest Q.cs Set.univ) (simpleRoot (star Q i)) = -simpleRoot (star Q (star Q i)) from
      F9.longest_simpleRoot Q.cs _,star_star,map_neg,neg_neg]

theorem slices_C : SLC.SLC_C := by
  intro Q F
  let e := HXU06.jcol F
  refine ⟨fun k hk => alt_complement Q e k hk,?_,?_⟩
  · intro s i b hs hb
    have ⟨_,hi,_⟩ := (slice_signed Q F s i b).1 hb
    apply (slice_signed Q F _ _ _).2
    refine ⟨by omega,phase_star Q (!e) s _ (by omega) i hi,?_⟩
    have he : cKb Q F b = grp Q (alt Q (!e) s) (simpleRoot i) := by
      rw [cKb,show HXRF.cK Q F = Q.chi.prod (!e) by cases F <;> rfl]
      cases s with
      | zero =>
        obtain ⟨hc,rfl⟩ := (slice_zero Q F i b).1 hb
        change Q.chi.colour i = !e at hc
        rw [← hc,map_neg,own_colour_neg,neg_neg]
        simp [alt,grp]
      | succ n =>
        obtain ⟨_,_,rfl⟩ := (slice_succ Q F n i b).1 hb
        rw [alt_left Q (!e) n,Bool.not_not,group_mul]
        rfl
    rw [he,complement_root Q (!e) s hs,Bool.not_not]
  · intro s i b hs hb
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    obtain ⟨hn,hi,_⟩ := (slice_succ Q F n i b).1 hb
    obtain ⟨_,_,he⟩ := (slice_signed Q F (n+1) i b).1 hb
    rw [show Q.chi.order+2-(n+1) = (Q.chi.order-n)+1 by omega,slice_succ]
    refine ⟨by omega,phase_star Q e n _ (by omega) i hi,?_⟩
    rw [he,alt_left Q e n,group_mul,map_neg,U07Aux.block_involution,
      complement_root Q (!e) n hn,Bool.not_not,neg_neg]
    rfl

end HXSLCAux

theorem SLC.unitProof_SLC : SLC.UNIT_SLC := by
  exact ⟨HXSLCAux.slices_A, HXSLCAux.slices_B, HXSLCAux.slices_C, HXSLCAux.slices_D⟩
end

section
namespace F32

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

export _root_.F16.CoxeterMatrix (geometricForm)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

export _root_.F26 (longest)

noncomputable def opp (cs : CoxeterSystem M W) (K : Set B) (i : B) : B :=
  @Classical.epsilon B ⟨i⟩ (fun j : B => longest cs K * cs.simple i * longest cs K = cs.simple j)

abbrev Bicolouring (cs : CoxeterSystem M W) := _root_.F26.Bicolouring cs

noncomputable abbrev Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  _root_.F16.Bicolouring.prod (cs := cs) ⟨χ.colour, χ.comm⟩ b

noncomputable def Bicolouring.order [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ :=
  orderOf (χ.prod true * χ.prod false)

end Coxeter

section CoxeterAW

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end CoxeterAW

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

export _root_.F9 (positiveRoots)

end Roots

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

export _root_.F26 (IsIrreducible)

end NewDefs

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) : Finset (B →₀ ℝ) :=
  letI : Fintype W := Fintype.ofFinite W
  ((Finset.univ : Finset (W × B)).image
      (fun p => CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))).filter IsNonneg ∪
    (Finset.univ : Finset B).image (fun i => -simpleRoot i)

noncomputable abbrev Rphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  _root_.F16.Rphi (cs := cs) ⟨χ.colour, χ.comm⟩ a

end CPF

section NewF20

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def tauC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i then a
  else CoxeterSystem.geometricRepresentation cs (χ.prod e) a

noncomputable def qWalk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) : ℕ → B →₀ ℝ
  | 0 => -simpleRoot t
  | k + 1 => tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k)

noncomputable def tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Set (B →₀ ℝ) :=
  {b | ∃ l : List Bool, l.foldr (tauC χ) a = b}

end NewF20

end F32
end

section
namespace F32

namespace Glue

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def toF20 {cs : CoxeterSystem M W} (χ : F32.Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

section Transport

variable [Fintype B] {cs : CoxeterSystem M W}

theorem qWalk_eq (χ : F32.Bicolouring cs) : F32.qWalk χ = F20.qWalk (toF20 χ) := by
  funext t k
  induction k with
  | zero => rfl
  | succ k ih => simp only [F32.qWalk, F20.qWalk, ih]; rfl

theorem awList20_26 (χ : F20.Bicolouring cs) :
    F20.awList χ = F26.awList (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) := by
  funext e k
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp only [F20.awList, F26.awList, ih]; rfl

end Transport

theorem hsc20 [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ F20.roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (F20.coxeterGraph M).Adj i j) →
      ∃ k, β = F20.simpleRoot k ∨ β = -F20.simpleRoot k :=
  F26.hsc cs

theorem hred20 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F20.IsIrreducible M)
    (χ : F20.Bicolouring cs) : ∀ e, cs.IsReduced (F20.awList χ e χ.order) := by
  rw [awList20_26]
  exact F26.hred cs hirr ⟨χ.colour, χ.comm⟩

end Glue

end F32
end

section
namespace F20

namespace OrbApi

attribute [local instance high] Finset.decidableDforallFinset

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem stepCol_succ (b : Bool) (k : ℕ) :
    (if (k + 1) % 2 = 0 then b else !b) = !(if k % 2 = 0 then b else !b) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : ¬ (k + 1) % 2 = 0 := by omega
    rw [ite_eq_right h1, ite_eq_left h]
  · have h1 : (k + 1) % 2 = 0 := by omega
    have h2 : ¬ k % 2 = 0 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, Bool.not_not]

theorem stepCol_add_two (b : Bool) (k : ℕ) :
    (if (k + 1 + 1) % 2 = 0 then b else !b) = (if k % 2 = 0 then b else !b) := by
  rw [stepCol_succ, stepCol_succ, Bool.not_not]

theorem stepCol_stepCol (b : Bool) (k : ℕ) :
    (if k % 2 = 0 then (if k % 2 = 0 then b else !b) else !(if k % 2 = 0 then b else !b)) = b := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h, ite_eq_left h]
  · have h2 : ¬ k % 2 = 0 := by omega
    rw [ite_eq_right h2, ite_eq_right h2, Bool.not_not]

theorem bool_eq_not_of_ne {b c : Bool} (h : ¬ b = c) : b = !c := by
  revert h
  cases b <;> cases c <;> decide

theorem mem_classList_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem awList_succ_right [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) :
    ∀ e : Bool, awList χ e (k + 1) = awList χ e k ++ classList χ (if k % 2 = 0 then e else !e) := by
  induction k with
  | zero =>
    intro e
    have h0 : (0 : ℕ) % 2 = 0 := rfl
    show classList χ e ++ [] = [] ++ classList χ (if 0 % 2 = 0 then e else !e)
    rw [ite_eq_left h0, List.append_nil, List.nil_append]
  | succ k ih =>
    intro e
    have hc : (if k % 2 = 0 then !e else !!e) = (if (k + 1) % 2 = 0 then e else !e) := by
      rw [stepCol_succ]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [ite_eq_left h, ite_eq_left h]
      · have h2 : ¬ k % 2 = 0 := by omega
        rw [ite_eq_right h2, ite_eq_right h2]
    show classList χ e ++ awList χ (!e) (k + 1) = (classList χ e ++ awList χ (!e) k) ++ _
    rw [ih (!e), hc, List.append_assoc]

theorem awList_prefix [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k n : ℕ)
    (hn : k ≤ n) : ∃ D, awList χ e n = awList χ e k ++ D := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      exact ⟨[], (List.append_nil _).symm⟩
    · obtain ⟨D, hD⟩ := ih h
      exact ⟨D ++ classList χ (if n % 2 = 0 then e else !e), by
        rw [awList_succ_right, hD, List.append_assoc]⟩

theorem awList_split [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k n : ℕ)
    (hn : k < n) :
    ∃ D, awList χ e n = awList χ e k ++ (classList χ (if k % 2 = 0 then e else !e) ++ D) := by
  obtain ⟨D, hD⟩ := awList_prefix χ e (k + 1) n hn
  exact ⟨D, by rw [hD, awList_succ_right, List.append_assoc]⟩

theorem isReduced_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (e : Bool) (k : ℕ) (hk : k ≤ χ.order) :
    cs.length (cs.wordProd (awList χ e k)) = (awList χ e k).length := by
  obtain ⟨D, hD⟩ := awList_prefix χ e k χ.order hk
  have h := (hRED e).take (awList χ e k).length
  rw [hD, List.take_left' rfl] at h
  exact h

theorem commute_simple_wordProd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (l : List B)
    (hl : ∀ j ∈ l, χ.colour j = χ.colour t) : Commute (cs.simple t) (cs.wordProd l) := by
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil]
    exact Commute.one_right _
  | cons a l ih =>
    rw [CoxeterSystem.wordProd_cons]
    have ha : χ.colour a = χ.colour t := hl a (by simp)
    exact (χ.comm t a ha.symm).mul_right (ih fun j hj => hl j (List.mem_cons_of_mem a hj))

theorem classList_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    ∃ l : List B, cs.wordProd (classList χ (χ.colour t)) = cs.simple t * cs.wordProd l ∧
      l.length + 1 = (classList χ (χ.colour t)).length := by
  have ht : t ∈ classList χ (χ.colour t) := (mem_classList_iff χ _ t).2 rfl
  obtain ⟨l1, l2, h12⟩ := List.append_of_mem ht
  have hc : Commute (cs.simple t) (cs.wordProd l1) := by
    apply commute_simple_wordProd cs χ t l1
    intro j hj
    have hj' : j ∈ classList χ (χ.colour t) := by
      rw [h12]
      exact List.mem_append_left _ hj
    exact (mem_classList_iff χ _ j).1 hj'
  refine ⟨l1 ++ l2, ?_, ?_⟩
  · rw [h12]
    simp only [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons]
    calc cs.wordProd l1 * (cs.simple t * cs.wordProd l2)
        = cs.wordProd l1 * cs.simple t * cs.wordProd l2 := (mul_assoc _ _ _).symm
      _ = cs.simple t * cs.wordProd l1 * cs.wordProd l2 := by rw [hc.eq]
      _ = cs.simple t * (cs.wordProd l1 * cs.wordProd l2) := mul_assoc _ _ _
  · rw [h12]
    simp only [List.length_append, List.length_cons]
    omega

theorem length_mul_le_of_root_eq (cs : CoxeterSystem M W) (x z : W) (a b : B)
    (h : CoxeterSystem.geometricRepresentation cs x (simpleRoot a) =
      CoxeterSystem.geometricRepresentation cs (x * cs.simple a * z) (simpleRoot b)) :
    cs.length (x * cs.simple a * z * cs.simple b) ≤ cs.length x + cs.length z := by
  have hc := Glue.conj_eq_of_root_eq cs h
  have key : x * cs.simple a * z * cs.simple b = x * z := by
    have h1 : x * cs.simple a * z * cs.simple b =
        x * cs.simple a * z * cs.simple b * (x * cs.simple a * z)⁻¹ * (x * cs.simple a * z) := by
      rw [inv_mul_cancel_right]
    rw [h1, ← hc]
    calc x * cs.simple a * x⁻¹ * (x * cs.simple a * z)
        = x * (cs.simple a * cs.simple a) * z := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = x * z := by rw [cs.simple_mul_simple_self, mul_one]
  rw [key]
  exact cs.length_mul_le x z

theorem length_le_mul_simple_of_mem (cs : CoxeterSystem M W) (y : W) (b : B)
    (h : CoxeterSystem.geometricRepresentation cs y (simpleRoot b) ∈ positiveRoots cs) :
    cs.length y ≤ cs.length (y * cs.simple b) := by
  rcases Nat.lt_or_ge (cs.length (y * cs.simple b)) (cs.length y) with hlt | hle
  · exfalso
    have h1 := Glue.nonpos_of_length_gt cs y b hlt
    apply Glue.root_ne_zero cs h.1
    ext l
    rw [Finsupp.zero_apply]
    exact le_antisymm (h1 l) (h.2 l)
  · exact hle

theorem awList_root_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order)) (e : Bool) (t t' : B) (k k' : ℕ)
    (hkk : k < k') (hk' : k' ≤ χ.order) (hf : (if k % 2 = 0 then e else !e) = χ.colour t)
    (hpos : CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k')) (simpleRoot t') ∈
      positiveRoots cs) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k)) (simpleRoot t) ≠
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (awList χ e k')) (simpleRoot t') := by
  intro hroot
  obtain ⟨D, hD⟩ := awList_split χ e k k' hkk
  rw [hf] at hD
  obtain ⟨l, hl, hlen⟩ := classList_split cs χ t
  have hy : cs.wordProd (awList χ e k') =
      cs.wordProd (awList χ e k) * cs.simple t * (cs.wordProd l * cs.wordProd D) := by
    rw [hD, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append, hl]
    simp only [mul_assoc]
  have hr : cs.length (cs.wordProd (awList χ e k')) = (awList χ e k').length :=
    isReduced_awList cs χ hRED e k' hk'
  have hlen' : (awList χ e k').length = (awList χ e k).length + (l.length + 1 + D.length) := by
    rw [hD]
    simp only [List.length_append]
    omega
  rw [hy] at hroot hpos hr
  have hA := length_mul_le_of_root_eq cs _ _ t t' hroot
  have hB := length_le_mul_simple_of_mem cs _ t' hpos
  have hlx := cs.length_wordProd_le (awList χ e k)
  have hlz := cs.length_mul_le (cs.wordProd l) (cs.wordProd D)
  have hl1 := cs.length_wordProd_le l
  have hl2 := cs.length_wordProd_le D
  omega

theorem neg_simpleRoot_inj (i j : B) : -simpleRoot i = -simpleRoot j ↔ i = j := by
  rw [neg_inj]
  exact Finsupp.single_left_inj one_ne_zero

theorem neg_simpleRoot_ne_of_nonneg (i : B) (β : B →₀ ℝ) (hβ : IsNonneg β) : -simpleRoot i ≠ β := by
  intro h
  have h1 := hβ i
  rw [← h, Finsupp.neg_apply, Glue.simpleRoot_apply_self] at h1
  norm_num at h1

theorem tauC_neg_simpleRoot_of_ne [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B)
    (hi : χ.colour i ≠ e) : tauC χ e (-simpleRoot i) = -simpleRoot i := by
  unfold tauC
  rw [ite_eq_left ⟨i, hi, rfl⟩]

theorem qWalk_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : k < χ.order) : qWalk χ t (k + 1) ∈ positiveRoots cs := by
  have h := (PathApi.path_P cs hirr χ hRED hSC t).1 (k + 2) (by omega) (by omega)
  have e : k + 2 - 1 = k + 1 := by omega
  rw [e] at h
  exact h

theorem walk_end [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : qWalk χ t (χ.order + 1) = -simpleRoot (opp cs Set.univ t) := by
  have h := (PathApi.path_P cs hirr χ hRED hSC t).2
  have e : χ.order + 2 - 1 = χ.order + 1 := by omega
  rw [e] at h
  exact h

theorem colour_opp_ne_stepCol_end [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) :
    χ.colour (opp cs Set.univ t) ≠ (if (χ.order + 1) % 2 = 0 then χ.colour t else !χ.colour t) := by
  obtain ⟨hev, hod, -, -⟩ := Glue.lemmaCC cs hirr χ
  rcases Nat.even_or_odd χ.order with h | h
  · have hc := hev.1 h t
    obtain ⟨r, hr⟩ := h
    have h1 : ¬ (χ.order + 1) % 2 = 0 := by omega
    rw [ite_eq_right h1, hc]
    cases χ.colour t <;> decide
  · have hc := hod.1 h t
    obtain ⟨r, hr⟩ := h
    have h1 : (χ.order + 1) % 2 = 0 := by omega
    rw [ite_eq_left h1]
    exact hc

theorem walk_end_succ [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : qWalk χ t (χ.order + 1 + 1) = -simpleRoot (opp cs Set.univ t) := by
  show tauC χ (if (χ.order + 1) % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t (χ.order + 1)) = _
  rw [walk_end cs hirr χ hRED hSC t]
  exact tauC_neg_simpleRoot_of_ne χ _ _ (colour_opp_ne_stepCol_end cs hirr χ t)

theorem walk_cases [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : k ≤ χ.order + 1) :
    (k = 0 ∧ qWalk χ t k = -simpleRoot t) ∨
      (k = χ.order + 1 ∧ qWalk χ t k = -simpleRoot (opp cs Set.univ t)) ∨
      (∃ m, k = m + 1 ∧ m < χ.order ∧ qWalk χ t k ∈ positiveRoots cs) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    exact Or.inl ⟨rfl, rfl⟩
  · rcases Nat.lt_or_ge k (χ.order + 1) with hlt | hge
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact Or.inr (Or.inr ⟨m, rfl, by omega, qWalk_pos cs hirr χ hRED hSC t m (by omega)⟩)
    · obtain rfl : k = χ.order + 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, walk_end cs hirr χ hRED hSC t⟩)

theorem walk_same_e [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k < χ.order) (hk' : k' < χ.order)
    (he : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
      (if k' % 2 = 0 then χ.colour t' else !χ.colour t'))
    (hq : qWalk χ t (k + 1) = qWalk χ t' (k' + 1)) : t' = t ∧ k = k' := by
  have hq1 := PathApi.qWalk_succ_eq cs χ hRED t k hk.le
  have hq2 := PathApi.qWalk_succ_eq cs χ hRED t' k' hk'.le
  have hP1 := qWalk_pos cs hirr χ hRED hSC t k hk
  have hP2 := qWalk_pos cs hirr χ hRED hSC t' k' hk'
  rw [hq1] at hP1
  rw [hq2] at hP2
  rw [hq1, hq2] at hq
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · rw [← he] at hP2 hq
    exact absurd hq (awList_root_ne cs χ hRED _ t t' k k' hlt hk'.le (stepCol_stepCol _ k) hP2)
  · rw [← he] at hq
    have h1 := Glue.geometricRepresentation_apply_injective cs _ hq
    exact ⟨((Finsupp.single_left_inj one_ne_zero).1 h1).symm, rfl⟩
  · rw [he] at hP1 hq
    exact absurd hq.symm (awList_root_ne cs χ hRED _ t' t k' k hgt hk.le (stepCol_stepCol _ k') hP1)

theorem stepCol_opp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t : B) (k k'' : ℕ) (hkk : k + k'' + 1 = χ.order) :
    (if k'' % 2 = 0 then χ.colour (opp cs Set.univ t) else !χ.colour (opp cs Set.univ t)) =
      !(if k % 2 = 0 then χ.colour t else !χ.colour t) := by
  obtain ⟨hev, hod, -, -⟩ := Glue.lemmaCC cs hirr χ
  rcases Nat.even_or_odd χ.order with h | h
  · have hc := hev.1 h t
    obtain ⟨r, hr⟩ := h
    rw [hc]
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
    · have h2 : ¬ k'' % 2 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_left h1]
    · have h2 : k'' % 2 = 0 := by omega
      have h3 : ¬ k % 2 = 0 := by omega
      rw [ite_eq_left h2, ite_eq_right h3, Bool.not_not]
  · have hc : χ.colour (opp cs Set.univ t) = !χ.colour t := by
      have := hod.1 h t
      revert this
      cases χ.colour (opp cs Set.univ t) <;> cases χ.colour t <;> decide
    obtain ⟨r, hr⟩ := h
    rw [hc]
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
    · have h2 : k'' % 2 = 0 := by omega
      rw [ite_eq_left h2, ite_eq_left h1]
    · have h2 : ¬ k'' % 2 = 0 := by omega
      have h3 : ¬ k % 2 = 0 := by omega
      rw [ite_eq_right h2, ite_eq_right h3]

theorem walk_pos_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k < χ.order) (hk' : k' < χ.order)
    (hq : qWalk χ t (k + 1) = qWalk χ t' (k' + 1)) :
    (t' = t ∧ k = k') ∨ (t' = opp cs Set.univ t ∧ k + k' + 1 = χ.order) := by
  by_cases he : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
      (if k' % 2 = 0 then χ.colour t' else !χ.colour t')
  · exact Or.inl (walk_same_e cs hirr χ hRED hSC t t' k k' hk hk' he hq)
  · right
    have hinv := (Glue.opp_univ_involutive cs).1
    obtain ⟨k'', hk''⟩ : ∃ k'', k' + k'' + 1 = χ.order := ⟨χ.order - 1 - k', by omega⟩
    have htw := PathApi.twPath_b cs hirr χ hRED hSC (opp cs Set.univ t') (k' + 2) (by omega) (by omega)
    have e1 : χ.order + 3 - (k' + 2) - 1 = k'' + 1 := by omega
    have e2 : k' + 2 - 1 = k' + 1 := by omega
    rw [e1, e2, hinv t'] at htw
    have hq' : qWalk χ t (k + 1) = qWalk χ (opp cs Set.univ t') (k'' + 1) := hq.trans htw.symm
    have he' : (if k % 2 = 0 then χ.colour t else !χ.colour t) =
        (if k'' % 2 = 0 then χ.colour (opp cs Set.univ t') else !χ.colour (opp cs Set.univ t')) := by
      rw [stepCol_opp cs hirr χ t' k' k'' hk'']
      exact bool_eq_not_of_ne he
    obtain ⟨h3, h4⟩ := walk_same_e cs hirr χ hRED hSC t (opp cs Set.univ t') k k'' hk (by omega) he' hq'
    refine ⟨?_, by omega⟩
    rw [← h3, hinv t']

theorem walk_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (k k' : ℕ) (hk : k ≤ χ.order + 1) (hk' : k' ≤ χ.order + 1) :
    qWalk χ t k = qWalk χ t' k' ↔
      (t' = t ∧ k = k') ∨ (t' = opp cs Set.univ t ∧ k + k' = χ.order + 1) := by
  have hinv := (Glue.opp_univ_involutive cs).1
  constructor
  · intro hq
    rcases walk_cases cs hirr χ hRED hSC t k hk with ⟨h0, hv⟩ | ⟨h0, hv⟩ | ⟨m, hm, hmh, hv⟩ <;>
      rcases walk_cases cs hirr χ hRED hSC t' k' hk' with ⟨h0', hv'⟩ | ⟨h0', hv'⟩ | ⟨m', hm', hmh', hv'⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inl ⟨hq.symm, by omega⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      refine Or.inr ⟨?_, by omega⟩
      rw [hq, hinv t']
    · rw [hv] at hq
      exact absurd hq (neg_simpleRoot_ne_of_nonneg _ _ hv'.2)
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inr ⟨hq.symm, by omega⟩
    · rw [hv, hv', neg_simpleRoot_inj] at hq
      exact Or.inl ⟨(hinv.injective hq).symm, by omega⟩
    · rw [hv] at hq
      exact absurd hq (neg_simpleRoot_ne_of_nonneg _ _ hv'.2)
    · rw [hv'] at hq
      exact absurd hq.symm (neg_simpleRoot_ne_of_nonneg _ _ hv.2)
    · rw [hv'] at hq
      exact absurd hq.symm (neg_simpleRoot_ne_of_nonneg _ _ hv.2)
    · subst hm hm'
      rcases walk_pos_eq cs hirr χ hRED hSC t t' m m' hmh hmh' hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hsum⟩)
    · rfl
    · have htw := PathApi.twPath_b cs hirr χ hRED hSC t (k' + 1) (by omega) (by omega)
      have e1 : χ.order + 3 - (k' + 1) - 1 = k := by omega
      have e2 : k' + 1 - 1 = k' := by omega
      rw [e1, e2] at htw
      exact htw

theorem Rphi_eq_tau [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Rphi χ a = tauC χ true (tauC χ false a) :=
  (TauApi.tau_eq cs χ).2.1 a

theorem Rphi_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) (k : ℕ)
    (hk : (if k % 2 = 0 then χ.colour t else !χ.colour t) = false) :
    Rphi χ (qWalk χ t k) = qWalk χ t (k + 1 + 1) := by
  have h2 : (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) = true := by
    rw [stepCol_succ, hk, Bool.not_false]
  rw [Rphi_eq_tau cs χ]
  show tauC χ true (tauC χ false (qWalk χ t k)) =
    tauC χ (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t)
      (tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k))
  rw [h2, hk]

theorem Rphi_bwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (k : ℕ) (hk : (if (k + 1 + 1) % 2 = 0 then χ.colour t else !χ.colour t) = true) :
    Rphi χ (qWalk χ t (k + 1 + 1)) = qWalk χ t k := by
  have h1 : (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) = false := by
    have h := stepCol_succ (χ.colour t) (k + 1)
    rw [hk] at h
    revert h
    cases (if (k + 1) % 2 = 0 then χ.colour t else !χ.colour t) <;> decide
  have h0 : (if k % 2 = 0 then χ.colour t else !χ.colour t) = true :=
    (stepCol_add_two (χ.colour t) k).symm.trans hk
  rw [Rphi_eq_tau cs χ]
  have e1 := TauApi.qWalk_back cs χ hSC t (k + 1)
  rw [h1] at e1
  rw [e1]
  have e0 := TauApi.qWalk_back cs χ hSC t k
  rw [h0] at e0
  exact e0

theorem Rphi_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (ht : χ.colour t = false) : Rphi χ (qWalk χ t 1) = -simpleRoot t := by
  have e0 : tauC χ false (qWalk χ t 1) = qWalk χ t 0 := by
    have h := TauApi.qWalk_back cs χ hSC t 0
    have h00 : (0 : ℕ) % 2 = 0 := rfl
    rw [ite_eq_left h00, ht] at h
    exact h
  rw [Rphi_eq_tau cs χ, e0]
  have hne : χ.colour t ≠ true := by rw [ht]; decide
  exact tauC_neg_simpleRoot_of_ne χ true t hne

theorem lockstep_fwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (d : ℕ) :
    ∀ k, k + d = χ.order + 1 → (if k % 2 = 0 then χ.colour t else !χ.colour t) = false →
      ∃ n, (Rphi χ)^[n] (qWalk χ t k) = -simpleRoot (opp cs Set.univ t) ∧
        (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot (opp cs Set.univ t') := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hkd hk
    have hk' : (if k % 2 = 0 then χ.colour t' else !χ.colour t') = false := by rw [htt']; exact hk
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · rcases Nat.lt_or_ge d 1 with hd1 | hd1
      · obtain rfl : k = χ.order + 1 := by omega
        exact ⟨0, walk_end cs hirr χ hRED hSC t, walk_end cs hirr χ hRED hSC t'⟩
      · obtain rfl : k = χ.order := by omega
        refine ⟨1, ?_, ?_⟩
        · show Rphi χ (qWalk χ t χ.order) = _
          rw [Rphi_fwd cs χ t _ hk]
          exact walk_end_succ cs hirr χ hRED hSC t
        · show Rphi χ (qWalk χ t' χ.order) = _
          rw [Rphi_fwd cs χ t' _ hk']
          exact walk_end_succ cs hirr χ hRED hSC t'
    · have hk2 : (if (k + 1 + 1) % 2 = 0 then χ.colour t else !χ.colour t) = false :=
        (stepCol_add_two (χ.colour t) k).trans hk
      obtain ⟨n, h1, h2⟩ := ih (d - 2) (by omega) (k + 1 + 1) (by omega) hk2
      refine ⟨n + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, Rphi_fwd cs χ t k hk]
        exact h1
      · rw [Function.iterate_succ_apply, Rphi_fwd cs χ t' k hk']
        exact h2

theorem lockstep_bwd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (k : ℕ) :
    (if k % 2 = 0 then χ.colour t else !χ.colour t) = true →
      ∃ n, (Rphi χ)^[n] (qWalk χ t k) = -simpleRoot t ∧ (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot t' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hk' : (if k % 2 = 0 then χ.colour t' else !χ.colour t') = true := by rw [htt']; exact hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk1 | hk1
      · obtain rfl : k = 0 := by omega
        exact ⟨0, rfl, rfl⟩
      · obtain rfl : k = 1 := by omega
        have h10 : ¬ (1 : ℕ) % 2 = 0 := by decide
        have ht : χ.colour t = false := by
          rw [ite_eq_right h10] at hk
          revert hk
          cases χ.colour t <;> decide
        have ht' : χ.colour t' = false := by rw [htt']; exact ht
        exact ⟨1, Rphi_one cs χ hSC t ht, Rphi_one cs χ hSC t' ht'⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by omega⟩
      have hm : (if m % 2 = 0 then χ.colour t else !χ.colour t) = true :=
        (stepCol_add_two (χ.colour t) m).symm.trans hk
      obtain ⟨n, h1, h2⟩ := ih m (by omega) hm
      refine ⟨n + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, Rphi_bwd cs χ hSC t m hk]
        exact h1
      · rw [Function.iterate_succ_apply, Rphi_bwd cs χ hSC t' m hk']
        exact h2

theorem lockstep [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t t' : B) (htt' : χ.colour t' = χ.colour t) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ∃ n, ((Rphi χ)^[n] (qWalk χ t k) = -simpleRoot t ∧ (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot t') ∨
      ((Rphi χ)^[n] (qWalk χ t k) = -simpleRoot (opp cs Set.univ t) ∧
        (Rphi χ)^[n] (qWalk χ t' k) = -simpleRoot (opp cs Set.univ t')) := by
  cases hk0 : (if k % 2 = 0 then χ.colour t else !χ.colour t) with
  | false =>
    obtain ⟨n, h1, h2⟩ :=
      lockstep_fwd cs hirr χ hRED hSC t t' htt' (χ.order + 1 - k) k (by omega) hk0
    exact ⟨n, Or.inr ⟨h1, h2⟩⟩
  | true =>
    obtain ⟨n, h1, h2⟩ := lockstep_bwd cs χ hSC t t' htt' k hk0
    exact ⟨n, Or.inl ⟨h1, h2⟩⟩

theorem qWalk_mem_tauOrbit [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    ∃ l : List Bool, l.foldr (tauC χ) (-simpleRoot t) = qWalk χ t k := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(if k % 2 = 0 then χ.colour t else !χ.colour t) :: l, ?_⟩
    show tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (l.foldr (tauC χ) (-simpleRoot t)) =
      tauC χ (if k % 2 = 0 then χ.colour t else !χ.colour t) (qWalk χ t k)
    rw [hl]

theorem tauC_walk_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) (e : Bool) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ∃ k', k' ≤ χ.order + 1 ∧ qWalk χ t k' = tauC χ e (qWalk χ t k) := by
  by_cases he : e = (if k % 2 = 0 then χ.colour t else !χ.colour t)
  · subst he
    rcases Nat.lt_or_ge k (χ.order + 1) with hlt | hge
    · exact ⟨k + 1, by omega, rfl⟩
    · obtain rfl : k = χ.order + 1 := by omega
      refine ⟨χ.order + 1, le_refl _, ?_⟩
      show qWalk χ t (χ.order + 1) = qWalk χ t (χ.order + 1 + 1)
      rw [walk_end_succ cs hirr χ hRED hSC t, walk_end cs hirr χ hRED hSC t]
  · have he' : e = !(if k % 2 = 0 then χ.colour t else !χ.colour t) := bool_eq_not_of_ne he
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      refine ⟨0, Nat.zero_le _, ?_⟩
      have h00 : (0 : ℕ) % 2 = 0 := rfl
      rw [ite_eq_left h00] at he'
      have hne : χ.colour t ≠ e := by
        rw [he']
        cases χ.colour t <;> decide
      exact (tauC_neg_simpleRoot_of_ne χ e t hne).symm
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      refine ⟨m, by omega, ?_⟩
      rw [he', stepCol_succ, Bool.not_not]
      exact (TauApi.qWalk_back cs χ hSC t m).symm

theorem tauOrbit_eq_walk [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (t : B) : tauOrbit χ (-simpleRoot t) = {b | ∃ k, k ≤ χ.order + 1 ∧ qWalk χ t k = b} := by
  ext b
  simp only [tauOrbit, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact ⟨0, Nat.zero_le _, rfl⟩
    | cons e l ih =>
      obtain ⟨k, hk, hkl⟩ := ih
      rw [List.foldr_cons, ← hkl]
      exact tauC_walk_mem cs hirr χ hRED hSC t e k hk
  · rintro ⟨k, -, rfl⟩
    exact qWalk_mem_tauOrbit χ t k

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  have horb := tauOrbit_eq_walk cs hirr χ hRED hSC t
  constructor
  · intro hne
    constructor
    · intro i hi j hj hij
      have hi' := Set.mem_Icc.mp hi
      have hj' := Set.mem_Icc.mp hj
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', j = k' + 1 := ⟨j - 1, by omega⟩
      have hq : qWalk χ t k = qWalk χ t k' := hij
      rcases (walk_eq_iff cs hirr χ hRED hSC t t k k' (by omega) (by omega)).1 hq with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]
      · exact absurd h.symm hne
    · rw [horb]
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k + 1, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j - 1, by omega, rfl⟩
  · intro hfix
    have heven : Even χ.order := by
      rcases Nat.even_or_odd χ.order with h | h
      · exact h
      · exact absurd hfix ((PathApi.path_COR cs hirr χ).2.2.1 h t)
    have hpos : 0 < χ.order := (isOfFinOrder_of_finite _).orderOf_pos
    obtain ⟨m, hm⟩ := heven
    have hL : (χ.order + 2) / 2 = m + 1 := by omega
    have hfold : ∀ k, k ≤ χ.order + 1 → qWalk χ t (χ.order + 1 - k) = qWalk χ t k := by
      intro k hk
      have h := PathApi.twPath_b cs hirr χ hRED hSC t (k + 1) (by omega) (by omega)
      have e1 : χ.order + 3 - (k + 1) - 1 = χ.order + 1 - k := by omega
      have e2 : k + 1 - 1 = k := by omega
      rw [e1, e2, hfix] at h
      exact h
    refine ⟨⟨m, hm⟩, ?_, ?_, ?_⟩
    · rw [horb, hL]
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_or_ge k (m + 1) with hkm | hkm
        · exact ⟨k + 1, ⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]⟩
        · refine ⟨χ.order + 1 - k + 1, ⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_sub_cancel]
          exact hfold k hk
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨j - 1, by omega, rfl⟩
    · rw [hL]
      exact (PathApi.path_P cs hirr χ hRED hSC t).1 (m + 1) (by omega) (by omega)
    · rw [hL]
      have hcol : (if (m + 1) % 2 = 1 then χ.colour t else !χ.colour t) =
          (if m % 2 = 0 then χ.colour t else !χ.colour t) := by
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · have h1 : (m + 1) % 2 = 1 := by omega
          rw [ite_eq_left h1, ite_eq_left h]
        · have h1 : ¬ (m + 1) % 2 = 1 := by omega
          have h2 : ¬ m % 2 = 0 := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hcol, Nat.add_sub_cancel]
      have h := hfold m (by omega)
      have e : χ.order + 1 - m = m + 1 := by omega
      rw [e] at h
      exact h

theorem Rphi_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  intro a ha
  obtain ⟨t, j, hj1, hj2, rfl⟩ := PathApi.walk_cover cs hirr χ hRED hSC a ha
  obtain ⟨n, h | h⟩ := lockstep cs hirr χ hRED hSC t t rfl (j - 1) (by omega)
  · exact ⟨n, t, h.1⟩
  · exact ⟨n, opp cs Set.univ t, h.1⟩

end Exports

end OrbApi

end F20
end

section
namespace F20

attribute [local instance high] Finset.decidableDforallFinset

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  exact TauApi.tau_eq cs χ

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact TauApi.tau_aPos cs χ hSC

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  exact PathApi.path_P cs hirr χ hRED hSC t

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  exact OrbApi.path_O cs hirr χ hRED hSC t

theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  exact ⟨PathApi.walk_cover cs hirr χ hRED hSC, OrbApi.Rphi_orbit cs hirr χ hRED hSC⟩

end CORE

end F20
end

section
namespace F32

attribute [local instance high] Finset.decidableDforallFinset

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tau_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F20.tau_aPos cs (Glue.toF20 χ) (Glue.hsc20 cs)

theorem path_P [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (∀ j, 2 ≤ j → j ≤ χ.order + 1 → qWalk χ t (j - 1) ∈ positiveRoots cs) ∧
      qWalk χ t (χ.order + 2 - 1) = -simpleRoot (opp cs Set.univ t) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_P cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

theorem path_O [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (t : B) :
    (opp cs Set.univ t ≠ t →
      Set.InjOn (fun j => qWalk χ t (j - 1)) (Set.Icc 1 (χ.order + 2)) ∧
        tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 (χ.order + 2)) ∧
      (opp cs Set.univ t = t →
        Even χ.order ∧
          tauOrbit χ (-simpleRoot t) = (fun j => qWalk χ t (j - 1)) '' Set.Icc 1 ((χ.order + 2) / 2) ∧
          qWalk χ t ((χ.order + 2) / 2 - 1) ∈ positiveRoots cs ∧
          tauC χ (if ((χ.order + 2) / 2) % 2 = 1 then χ.colour t else !χ.colour t)
              (qWalk χ t ((χ.order + 2) / 2 - 1)) = qWalk χ t ((χ.order + 2) / 2 - 1)) := by
  simp only [Glue.qWalk_eq]
  exact F20.path_O cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs) t

theorem path_E [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ t j, 1 ≤ j ∧ j ≤ χ.order + 2 ∧ qWalk χ t (j - 1) = a) ∧
      ∀ a ∈ aPos cs, ∃ k i, (Rphi χ)^[k] a = -simpleRoot i := by
  simp only [Glue.qWalk_eq]
  exact F20.path_E cs hirr (Glue.toF20 χ) (Glue.hred20 cs hirr (Glue.toF20 χ)) (Glue.hsc20 cs)

end CORE

end F32
end

section
namespace F49

open _root_.F49

namespace BaseApi

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tauOrbit_eq32 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    tauOrbit χ = F32.tauOrbit (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) := by
  rfl

theorem tau_eq16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  exact F20.tau_eq cs (F20.Glue.ofF16 χ)

theorem tau_aPos16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F32.tau_aPos cs ⟨χ.colour, χ.comm⟩

end Exports

end BaseApi

end F49
end

section
namespace F49

open _root_.F49

namespace ParaApi

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem foldr_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (l : List Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : l.foldr (tauC χ) a ∈ aPos cs := by
  induction l with
  | nil => exact ha
  | cons x l ih => exact (BaseApi.tau_aPos16 cs χ).1 x _ ih

theorem foldr_reverse_foldr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (l : List Bool) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    l.reverse.foldr (tauC χ) (l.foldr (tauC χ) a) = a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldr_cons]
    rw [(BaseApi.tau_eq16 cs χ).2.2.2 x _ (foldr_mem_aPos cs χ l ha)]
    exact ih

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tauOrbit_eq_of_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∀ b ∈ tauOrbit χ a, tauOrbit χ b = tauOrbit χ a := by
  intro a ha b hb
  obtain ⟨l, rfl⟩ := hb
  ext c
  constructor
  · rintro ⟨l2, rfl⟩
    exact ⟨l2 ++ l, by rw [List.foldr_append]⟩
  · rintro ⟨l3, rfl⟩
    refine ⟨l3 ++ l.reverse, ?_⟩
    rw [List.foldr_append, foldr_reverse_foldr cs χ l ha]

end Exports

end ParaApi

end F49
end

section
namespace F49

open _root_.F49

namespace RotApi

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma negSimple_inj {i j : B} (h : -simpleRoot i = (-simpleRoot j : B →₀ ℝ)) : i = j :=
  Finsupp.single_left_injective one_ne_zero (neg_inj.1 h)

private lemma qWalk_mem [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : B) (k : ℕ) :
    F32.qWalk (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t k ∈ tauOrbit χ (-simpleRoot t) := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨(if k % 2 = 0 then χ.colour t else !χ.colour t) :: l, ?_⟩
    rw [List.foldr_cons, hl]
    rfl

private lemma not_nonneg_negSimple {j : B} {v : B →₀ ℝ} (hv : ∀ i, 0 ≤ v i) : v ≠ -simpleRoot j := by
  intro h
  have := hv j
  rw [h] at this
  norm_num [simpleRoot] at this

private lemma orbit_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (t j : B) :
    -simpleRoot j ∈ tauOrbit χ (-simpleRoot t) ↔ (j = t ∨ j = opp cs Set.univ t) := by
  have hO := F32.path_O cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t
  have hP := F32.path_P cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t
  have hQ : ∀ n, 1 ≤ n → n ≤ χ.order + 2 →
      F32.qWalk (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) t (n - 1) = -simpleRoot j → (j = t ∨ j = opp cs Set.univ t) := by
    intro n h1 h2 hq
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : n = 1 := by omega
      subst this
      left
      have h0 : (-simpleRoot t : B →₀ ℝ) = -simpleRoot j := hq
      exact (negSimple_inj h0).symm
    · rcases Nat.lt_or_ge n (χ.order + 2) with hn2 | hn2
      · exfalso
        have hpos := hP.1 n hn (by change n ≤ χ.order + 1; omega)
        exact not_nonneg_negSimple (fun i => hpos.2 i) hq
      · have : n = χ.order + 2 := by omega
        subst this
        right
        have h4 : (-simpleRoot (opp cs Set.univ t) : B →₀ ℝ) = -simpleRoot j := hP.2.symm.trans hq
        exact (negSimple_inj h4).symm
  rw [BaseApi.tauOrbit_eq32]
  have h0 := qWalk_mem χ t 0
  rw [BaseApi.tauOrbit_eq32] at h0
  constructor
  · intro hmem
    by_cases hι : opp cs Set.univ t = t
    · obtain ⟨_, hO2, _⟩ := hO.2 hι
      obtain ⟨n, hn, hq⟩ := (Set.ext_iff.1 hO2 (-simpleRoot j)).1 hmem
      exact hQ n hn.1 (by have := hn.2; change n ≤ (χ.order + 2) / 2 at this; omega) hq
    · have hO1 := (hO.1 hι).2
      obtain ⟨n, hn, hq⟩ := (Set.ext_iff.1 hO1 (-simpleRoot j)).1 hmem
      exact hQ n hn.1 hn.2 hq
  · rintro (h | h)
    · rw [h]; exact h0
    · by_cases hι : opp cs Set.univ t = t
      · rw [h, hι]; exact h0
      · have hO1 := (hO.1 hι).2
        rw [h]
        exact (Set.ext_iff.1 hO1 (-simpleRoot (opp cs Set.univ t))).2
          ⟨χ.order + 2, ⟨by omega, le_refl _⟩, hP.2⟩

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_neg_orbit [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsIrreducible M → ∀ a ∈ aPos cs, ∃ i, -simpleRoot i ∈ tauOrbit χ a ∧
      ∀ j, -simpleRoot j ∈ tauOrbit χ a ↔ (j = i ∨ j = opp cs Set.univ i) := by
  intro hirr a ha
  obtain ⟨t, j, hj1, hj2, hq⟩ := (F32.path_E cs hirr (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs)).1 a ha
  have hmem : a ∈ tauOrbit χ (-simpleRoot t) := by
    rw [← hq]
    exact qWalk_mem χ t (j - 1)
  have ht : (-simpleRoot t : B →₀ ℝ) ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨t, rfl⟩)
  have heq : tauOrbit χ a = tauOrbit χ (-simpleRoot t) :=
    ParaApi.tauOrbit_eq_of_mem cs χ _ ht a hmem
  refine ⟨t, ?_, ?_⟩
  · rw [heq]; exact (orbit_iff cs hirr χ t t).2 (Or.inl rfl)
  · intro j'
    rw [heq]
    exact orbit_iff cs hirr χ t j'

theorem rot_neg_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsIrreducible M → (∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
      ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a := by
  intro hirr hneg a ha
  have hopp : ∀ i, opp cs Set.univ i = i := by
    intro i
    have h1 : CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) =
        -simpleRoot (opp cs Set.univ i) := F20.Glue.longest_simpleRoot cs i
    rw [hneg] at h1
    exact (negSimple_inj h1).symm
  obtain ⟨i, hi, hall⟩ := rot_neg_orbit cs χ hirr a ha
  refine ⟨i, hi, ?_⟩
  intro j hj
  rcases (hall j).1 hj with h | h
  · exact h
  · rw [h, hopp]

end Exports

end RotApi

end F49
end

section
namespace F49

open _root_.F49

namespace C1Api

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rphi_eq_c [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : B →₀ ℝ)
    (h1 : ¬ ∃ i, χ.colour i = false ∧ x = simpleRoot i)
    (h2 : ¬ ∃ i, χ.colour i = true ∧ x = -simpleRoot i) :
    Rphi χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x := by
  rw [Rphi, ite_eq_right h1, ite_eq_right h2]

theorem rphi_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B)
    (hi : χ.colour i = false) : Rphi χ (simpleRoot i) = -simpleRoot i := by
  have h : ∃ j, χ.colour j = false ∧ simpleRoot i = simpleRoot j := ⟨i, hi, rfl⟩
  rw [Rphi, ite_eq_left h]

theorem iterate_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (k : ℕ) : (Rphi χ)^[k] a ∈ aPos cs :=
  (BaseApi.tau_aPos16 cs χ).2.mapsTo.iterate k ha

theorem iterate_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i)
    (k : ℕ) : (Rphi χ)^[k] a ∈ positiveRoots cs := by
  rcases (F16.mem_aPos cs _).1 (iterate_mem cs χ ha k) with h | ⟨i, hi⟩
  · exact h
  · exact absurd hi (hno k i)

theorem iterate_succ_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i) (k : ℕ) :
    (Rphi χ)^[k + 1] a =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((Rphi χ)^[k] a) := by
  rw [Function.iterate_succ_apply']
  apply rphi_eq_c
  · rintro ⟨j, hj, hx⟩
    apply hno (k + 1) j
    rw [Function.iterate_succ_apply', hx, rphi_white χ j hj]
  · rintro ⟨j, -, hx⟩
    exact hno k j hx

theorem sum_fixed (c : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (f : ℕ → B →₀ ℝ) (n : ℕ)
    (hcf : ∀ m, c (f m) = f (m + 1)) (hfn : f n = f 0) :
    c (∑ m ∈ Finset.range n, f m) = ∑ m ∈ Finset.range n, f m := by
  rw [map_sum]
  simp only [hcf]
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  rw [hfn] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem no_cycle [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) (hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i)
    {p q : ℕ} (hpq : p < q) (heq : (Rphi χ)^[p] a = (Rphi χ)^[q] a) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + p := ⟨q - p, by omega⟩
  have hn : 0 < n := by omega
  have hcf : ∀ m, F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      ((Rphi χ)^[m + p] a) = (Rphi χ)^[(m + 1) + p] a := by
    intro m
    rw [show m + 1 + p = (m + p) + 1 by omega]
    exact (iterate_succ_eq cs χ hno (m + p)).symm
  have hfn : (Rphi χ)^[n + p] a = (Rphi χ)^[0 + p] a := by
    rw [zero_add, ← heq]
  have hcs := sum_fixed (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false))
    (fun m => (Rphi χ)^[m + p] a) n hcf hfn
  have hs0 : (∑ m ∈ Finset.range n, (Rphi χ)^[m + p] a) = 0 := F16.Glue.lemma0_fix cs χ _ hcs
  have hb : (Rphi χ)^[0 + p] a ∈ positiveRoots cs := iterate_pos cs χ ha hno (0 + p)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 (F16.Glue.root_ne_zero cs hb.1)
  have hj0 : ((Rphi χ)^[0 + p] a) j ≠ 0 := by simpa using hj
  have hpos : 0 < ((Rphi χ)^[0 + p] a) j := lt_of_le_of_ne (hb.2 j) (Ne.symm hj0)
  have hsj : 0 < (∑ m ∈ Finset.range n, (Rphi χ)^[m + p] a) j := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun m _ => (iterate_pos cs χ ha hno (m + p)).2 j)
      ⟨0, Finset.mem_range.2 hn, hpos⟩
  rw [hs0] at hsj
  simp at hsj

theorem exists_iterate_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i := by
  by_contra hcon
  have hno : ∀ (k : ℕ) (i : B), (Rphi χ)^[k] a ≠ -simpleRoot i := fun k i h => hcon ⟨k, i, h⟩
  obtain ⟨p, q, hpq, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨(Rphi χ)^[k] a, iterate_mem cs χ ha k⟩ : {x // x ∈ aPos cs}))
  have he' : (Rphi χ)^[p] a = (Rphi χ)^[q] a := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hpq with h | h
  · exact no_cycle cs χ ha hno h he'
  · exact no_cycle cs χ ha hno h he'.symm

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem iterate_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i := by
  intro a ha
  exact exists_iterate_neg cs χ ha

end Exports

end C1Api

end F49
end

section
namespace F49

open _root_.F49

open F1 _root_.F16 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i) ∧
      (IsIrreducible M → ∀ a ∈ aPos cs, ∃ i, -simpleRoot i ∈ tauOrbit χ a ∧
        ∀ j, -simpleRoot j ∈ tauOrbit χ a ↔ (j = i ∨ j = opp cs Set.univ i)) ∧
      (IsIrreducible M → (∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
        ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) := by
  exact ⟨C1Api.iterate_neg cs χ, RotApi.rot_neg_orbit cs χ, RotApi.rot_neg_unique cs χ⟩

end CORE2

end F49
end

section

namespace HXDSORAux

open F1 _root_.F16 F16 F18 HXRF F16.Glue

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable (Q : CoxFactor)

export _root_.HXFUSS (col)

theorem lam_col (d : Bool) (a : Q.B →₀ ℝ) :
    lam Q (col Q d a) = -(col Q (!d) (lam Q a)) := by
  cases d
  · exact U09b3Aux.lam_cKb Q .SR a
  · exact U09b3Aux.lam_cKb Q .S a

end HXDSORAux
end

section
end

end HXP1SIGNAux.Foundation

namespace HXP1SIGNAux.Swap

open F1 F16 FUSS P1OF

section Bridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (filter membership, any decidability instance) -/
theorem mem_filter_any' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

export _root_.P1F1 (swapC)

/-- (the swapped colouring) its class products are those of the other colour. -/
theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in

theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos a, if_pos (h1.2 a)]
  · rw [if_neg a, if_neg (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos b, if_pos (h2.2 b)]
    · rw [if_neg b, if_neg (fun h => b (h2.1 h))]
      rfl

theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem gammaP_eq_gammaM_swap [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (swapC χ) m := by
  have h : CompatP χ m = CompatM (swapC χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [rotP_eq_rotM_swap]
  ext f
  unfold gammaP gammaM
  rw [mem_filter_any', mem_filter_any', h]

end Bridge

end HXP1SIGNAux.Swap

namespace HXP1SIGNAux

open Foundation
open F1 _root_.F16 F18 _root_.HXRF FUSS P1OF

private theorem bool_aux (x : Bool) (P : Prop) [Decidable P] :
    ((!x) = false ↔ P) ↔ x = decide P := by
  cases x <;> by_cases h : P <;> simp [h]

theorem positiveWall : P1SIGN.L72 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  classical
  refine ⟨fun _ => Or.inl rfl, ?_⟩
  intro C hC k hk hfree
  rw [one_smul]
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (Swap.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, HXFUSS.Cod Q m a (HXFUSS.code Q m a) := fun a ha => (HXFUSS.mem_labels Q m hm).1 ha
  -- step (1): clusters and coded faces
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) ∧
      Set.InjOn (HXFUSS.code Q m) ↑D ∧ (D.image (HXFUSS.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [Swap.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (HXFUSS.code Q m) ↑D := by
      intro a ha b hb he
      exact HXFUSS.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [Swap.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (HXFUSS.mem_gamma Q m hm).2 ⟨hl, hF⟩
  -- step (2): positions
  have hord : Q.chi.order = χ.order := by
    show orderOf ((Swap.swapC χ).prod true * (Swap.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [Swap.swapC_prod, Swap.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : HXFUSS.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := Swap.swapC_prod χ e
      rw [h1, h2, h3, ih, Bool.not_not]
  have halt' : ∀ k : ℕ, (RSIDE.alt Q false k : W) = altProd (χ.prod true) (χ.prod false) k := fun k => halt k false
  have hgrp : ∀ (s : ℕ) (i : B), HXRF.grp Q (RSIDE.uw Q F16.Refl.S (s - 1)) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
    intro s i
    show CoxeterSystem.geometricRepresentation cs (RSIDE.alt Q false (s - 1)) (simpleRoot i) = _
    rw [halt']
  have hslAux : ∀ (s : ℕ) (i : B) (b : B →₀ ℝ), 1 ≤ s → s ≤ χ.order →
      (RSIDE.InSlice Q F16.Refl.S s i b ↔ (χ.colour i = decide (s % 2 = 1) ∧
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b)) := by
    intro s i b h1 h2
    unfold RSIDE.InSlice
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, -, hJ, hb⟩ | ⟨h0, -⟩)
      · omega
      · refine ⟨(bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = HXFUSS.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := HXFUSS.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (HXFUSS.Fr true)).2.2.2.2
    have h2' : HXFUSS.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (HXFUSS.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {HXFUSS.slc Q true b} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → P1OF.pos χ m a = HXFUSS.pos Q true (HXFUSS.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => HXFUSS.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos HXFUSS.pos
      rw [if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi), if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi),
        if_neg (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_pos e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := HXFUSS.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [if_neg e1, if_pos e2, if_neg (by omega), HXFUSS.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  obtain ⟨hlabD, hfaceD, hinjD, hcardD⟩ := hclD C hC
  have hmin : HXFUSS.Min Q m true (C.image (HXFUSS.code Q m)) (HXFUSS.code Q m k) := by
    intro l hl hlD hlt hF
    obtain ⟨a, hcl⟩ : ∃ a, HXFUSS.Cod Q m a l := ⟨_, HXFUSS.icode_cod Q m hl⟩
    have hcl' : HXFUSS.code Q m a = l := HXFUSS.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (HXFUSS.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
    have hkL : k ∈ labelsM cs m := hlabD k hk
    have hpa := hposb a (by rw [hcl']; exact hcl)
    have hpk := hposb k (hcodL k hkL)
    have hpos' : P1OF.pos χ m a < P1OF.pos χ m k := by rw [hpa, hpk, hcl']; exact hlt
    have haD : a ∉ C.erase k := fun h =>
      hlD (by rw [← hcl']; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h))
    have hmine : IsCl χ m (insert a (C.erase k)) := by
      refine hclI _ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact haL
        · exact hlabD b (Finset.mem_of_mem_erase hb)
      · have heq : (insert a (C.erase k)).image (HXFUSS.code Q m) =
            insert l ((C.image (HXFUSS.code Q m)).erase (HXFUSS.code Q m k)) := by
          rw [Finset.image_insert, hcl']
          congr 1
          ext y
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨b, ⟨hbk, hb⟩, rfl⟩
            exact ⟨fun h => hbk (hinjD hb hk h), b, hb, rfl⟩
          · rintro ⟨hyk, b, hb, rfl⟩
            exact ⟨b, ⟨fun h => hyk (by rw [h]), hb⟩, rfl⟩
        rw [heq]
        convert hF using 2
      · have hpos : 0 < C.card := Finset.card_pos.2 ⟨k, hk⟩
        have hDc := hC.2
        rw [Finset.card_insert_of_notMem haD, Finset.card_erase_of_mem hk]
        omega
    apply no_earlier_exchange hρ hC hk hfree haL hpos'
    convert hmine
  obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
    rw [HXFUSS.bf_expand Q r (HXRF.lam Q v), HXFUSS.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      exact simple_lam_pair cs χ v i
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [HXFUSS.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  have hpair : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → ∀ r : B →₀ ℝ,
      bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = bf Q r (lamL χ a) := by
    intro a hc r
    have hL (v : B →₀ ℝ) : bf Q r (HXFUSS.L Q true v) = bf Q r (TWU.lamV χ v) := by
      rw [HXFUSS.L, HXFUSS.bf_smul, hlam]
      simp [HXFUSS.sg]
    rcases hc with ⟨hp, h1, h2, he⟩ | ⟨i, hi, ha, he⟩ | ⟨j, hj, ha, he⟩
    · rw [he, HXFUSS.vec, if_pos ⟨h1, h2⟩]
      exact hL _
    · rw [he, ha]
      change bf Q r (if 1 ≤ 0 ∧ 0 ≤ m then HXFUSS.L Q true (simpleRoot i) else -HXFUSS.L Q true (simpleRoot i)) = bf Q r (TWU.lamV χ (-simpleRoot i))
      rw [if_neg (by omega), ← HXFUSS.L_neg, hL]
    · rw [he, ha]
      simp only [HXFUSS.vec, Nat.not_succ_le_self, and_false, if_false, lamL]
      rw [← HXFUSS.L_neg, hL]
  have hperpL (a) (hc : HXFUSS.Cod Q m a (HXFUSS.code Q m a)) (r : B →₀ ℝ) :
      (bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = 0 ↔ bf Q r (lamL χ a) = 0) := by
    rw [hpair a hc]
  have hwall : ∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0 := by
    intro k hk
    obtain ⟨g, hgpos, hgo, _⟩ := HXFUSS.wall Q m hFC (Finset.mem_image_of_mem (HXFUSS.code Q m) hk)
    have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 :=
      ⟨g, hgpos, fun a ha hak => (hperpL a (hcodL a (hlC a ha)) g).1
        (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hk h))⟩
    have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
      Classical.epsilon_spec hex
    refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
    have hz : wallR cs (lamL χ) C k = 0 := by
      refine HXFUSS.perp_full Q m hFC hcC fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
      by_cases hak : a = k
      · rw [hak]; exact h0
      · exact hspec.2 a ha hak
    exact F16.Glue.root_ne_zero cs hspec.1.1 hz
  obtain ⟨hr, horth, hn⟩ := hwall k hk
  let r := wallR cs (lamL χ) C k
  have hval := hpair k (hcodL k (hlC k hk)) r
  change 0 < bf Q r (lamL χ k)
  rw [← hval]
  apply HXFUSS.sign Q m hm _ true _ _ r hFC (Finset.mem_image_of_mem _ hk) rfl hmin hr
  · intro y hy hyk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [hpair b (hcodL b (hlC b hb))]
    exact horth b hb fun e => hyk (e ▸ rfl)
  · rw [hval]
    exact hn

end HXP1SIGNAux

theorem P1SIGN.unitProof_P1SIGN : P1SIGN.UNIT_P1SIGN := by
  exact HXP1SIGNAux.positiveWall
