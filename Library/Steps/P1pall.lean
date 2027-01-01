/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.Brg
public import Library.Steps.Fspl
public import Library.Steps.Jshr
public import Library.Steps.P1listx
public import Library.Steps.P1t51brs
public import Library.Steps.P1t73

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1PALL

open F1 F16 FUSS P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

/-- with a split `p` of the
nodes with no edge between the parts, interval shellings of the two parts' positive parts by facets of `|p|` and `|¬ p|`
vertices give an interval shelling of the positive part of `W` by facets of `|B|` vertices. -/
def PJC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      SHL.IvShell (P1T51B.cpfPos (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (Fintype.card {b // p b}) →
      SHL.IvShell (P1T51B.cpfPos (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m)
          (Fintype.card {b // ¬ p b}) →
      SHL.IvShell (P1T51B.cpfPos cs χ m) (Fintype.card B)

/-- for every finite Coxeter system
(irreducible or not), every colouring `χ` and every `m ≥ 1`, the positive part `CPF^(m),+(W)` has an interval shelling by
facets of `|B|` vertices. -/
def POSALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → SHL.IvShell (P1T51B.cpfPos cs χ m) (Fintype.card B)

/-- reduced to the named premise. -/
def UNIT_P1PALL : Prop := PJC → POSALL

end P1PALL

namespace HXP1PALLAux

open F1 F16 FUSS P1OF HXBRGAux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FussVtx.linearOrder

/-- A face is in the positive part iff it is in the whole complex and all its vertices have positive roots. -/
theorem mem_cpfPos_iff_whole {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (S : Finset (FussVtx B)) :
    S ∈ P1T51B.cpfPos cs χ m ↔ S ∈ cpfL cs χ m ∧ ∀ v ∈ S, v.root ∈ positiveRoots cs := by
  classical
  rw [HXP1T51BAux.mem_cpfPos_iff χ]
  constructor
  · rintro ⟨f, w, hf, hpos, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold cpfL
      exact P1FCP.mem_image_any.mpr ⟨(f, w), Finset.mem_product.mpr ⟨hf, P1FCP.mem_univ_any w⟩, rfl⟩
    · intro v hv
      unfold pf at hv
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hv
      exact hpos a ha
  · rintro ⟨hS, hpos⟩
    unfold cpfL at hS
    obtain ⟨⟨f, z⟩, hfz, rfl⟩ := P1FCP.mem_image_any.mp hS
    refine ⟨f, z, (Finset.mem_product.mp hfz).1, ?_, rfl⟩
    intro a ha
    unfold pf at hpos
    exact hpos _ (P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩)

/-- The empty face lies in the positive part. -/
theorem empty_mem_cpfPos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    (∅ : Finset (FussVtx B)) ∈ P1T51B.cpfPos cs χ m := by
  classical
  rw [HXP1T51BAux.mem_cpfPos_iff χ]
  refine ⟨∅, 1, ?_, fun a ha => absurd ha (Finset.notMem_empty a), ?_⟩
  · rw [HXP1T51BAux.face_iff χ]
    exact ⟨Finset.empty_subset _, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  · unfold pf
    exact Finset.image_empty _

/-- A listing of the facets of the positive part in the order of Theorem 5.1 (B) exists, for every order `ρ` of the
labels by the positions of the colouring `(K, J)`: the pairs (positive `m`-cluster, `w`) sorted by the length of
`w c_K`, then by a numbering of `W`, then by LEX of `(K, J)` on `H C`. -/
theorem posListExists {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) :
    ∃ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W), P1T51B.IsPosList cs χ m ρ N Cs ws := by
  let : Fintype W := Fintype.ofFinite W
  let pairs := (@Finset.filter _ (fun C : Finset ((B →₀ ℝ) × ℕ) =>
      C.card = Fintype.card B ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (fun _ => Classical.propDecidable _) (gammaP χ m)) ×ˢ
    (Finset.univ : Finset W)
  have mem_pairs (q : Finset ((B →₀ ℝ) × ℕ) × W) :
      q ∈ pairs ↔ IsCl χ m q.1 ∧ ∀ a ∈ q.1, a.1 ∈ positiveRoots cs := by
    constructor
    · intro h
      obtain ⟨hg, hc, hp⟩ := P1FCP.mem_filter_any.mp (Finset.mem_product.mp h).1
      exact ⟨⟨hg, hc⟩, hp⟩
    · rintro ⟨⟨hg, hc⟩, hp⟩
      exact Finset.mem_product.mpr ⟨P1FCP.mem_filter_any.mpr ⟨hg, hc, hp⟩, P1FCP.mem_univ_any _⟩
  have sub_labels {C} (hc : IsCl χ m C) : C ⊆ labelsM cs m :=
    Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hc.1).1
  have H_labels {C} (hC : C ⊆ labelsM cs m) : C.image (P1T51B.H χ m) ⊆ labelsM cs m := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact HXP1T51BAux.Half.halfStep_mem_labels χ m hm a (hC ha)
  let ranks (C : Finset ((B →₀ ℝ) × ℕ)) := ((C.image (P1T51B.H χ m)).image ρ).sort (· ≤ ·)
  let number (z : W) := ((Fintype.equivFin W) z).val
  let key (q : Finset ((B →₀ ℝ) × ℕ) × W) := cs.length (q.2 * χ.prod false) :: number q.2 :: ranks q.1
  have hinj : Set.InjOn key ↑pairs := by
    intro q hq q' hq' h
    obtain ⟨hz, hr⟩ := List.cons.inj (List.cons.inj h).2
    have hl := sub_labels ((mem_pairs q).mp hq).1
    have hl' := sub_labels ((mem_pairs q').mp hq').1
    have hH : q.1.image (P1T51B.H χ m) = q'.1.image (P1T51B.H χ m) := by
      apply (Finset.image_eq_image_iff_of_injOn hρ.1 (H_labels hl) (H_labels hl')).mp
      simpa only [ranks, Finset.sort_toFinset] using congrArg List.toFinset hr
    apply Prod.ext
    · exact (Finset.image_eq_image_iff_of_injOn (HXP1T51BAux.halfStep_injOn χ hm) hl hl').mp hH
    · exact (Fintype.equivFin W).injective (Fin.ext hz)
  obtain ⟨N, q, hmem, hcov, huniq, hord⟩ := HXP1LISTXAux.enumerateByKey pairs (∅, 1) key hinj
  refine ⟨N, fun i => (q i).1, fun i => (q i).2, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (mem_pairs (q i)).mp (hmem i hi)
  · intro C w hC hpos
    obtain ⟨i, hi, heq⟩ := hcov (C, w) ((mem_pairs (C, w)).mpr ⟨hC, hpos⟩)
    exact ⟨i, hi, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro i hi j hj hC hz
    exact huniq i hi j hj (Prod.ext hC hz)
  · intro i j hij hj
    have h := hord i j hij hj
    change List.Lex (· < ·) (cs.length ((q i).2 * χ.prod false) :: number (q i).2 :: ranks (q i).1)
      (cs.length ((q j).2 * χ.prod false) :: number (q j).2 :: ranks (q j).1) at h
    refine ⟨List.head_le_of_lt h, ?_⟩
    intro hz
    change (q i).2 = (q j).2 at hz
    rw [hz] at h
    exact List.lex_cons_iff.mp (List.lex_cons_iff.mp h)

/-- The irreducible case: -/
theorem irreducible_case {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
    SHL.IvShell (P1T51B.cpfPos cs χ m) (Fintype.card B) := by
  classical
  obtain ⟨ρ, hρ⟩ := HXP1T73Aux.exists_paper_order cs (P1T51B.swapC χ) m
  obtain ⟨N, Cs, ws, hL⟩ := posListExists cs χ m hm ρ hρ
  obtain ⟨hfac, hcov⟩ := P1T51B.unitProof_P1T51B B W M cs hirr χ m hm ρ hρ N Cs ws hL
  let R (i : ℕ) : Finset (FussVtx B) := if hi : i < N then ((hfac i hi).2).choose else ∅
  refine ⟨N, fun i => pf χ (Cs i) (ws i), R, fun i hi => ?_, hcov⟩
  have hR : R i = ((hfac i hi).2).choose := dite_eq_left hi
  have hs := ((hfac i hi).2).choose_spec
  rw [hR]
  exact ⟨(hfac i hi).1, hs.1, hs.2⟩

/-- The empty system: the positive part has only the empty face. -/
theorem empty_case {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hB : ¬ Nonempty B) :
    SHL.IvShell (P1T51B.cpfPos cs χ m) (Fintype.card B) := by
  have hall : ∀ S ∈ P1T51B.cpfPos cs χ m, S = ∅ := by
    intro S hS
    by_contra hne
    exact hB (HXP1T73Aux.nodes_of_nonempty_face cs χ m ((mem_cpfPos_iff_whole cs χ m S).mp hS).1
      (Finset.nonempty_iff_ne_empty.mpr hne))
  have hcard : Fintype.card B = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hB)
  refine ⟨1, fun _ => ∅, fun _ => ∅, fun i hi => ⟨?_, Finset.Subset.refl _, fun S hS => ?_⟩,
    fun S hS => ⟨0, Nat.one_pos, by rw [hall S hS]⟩⟩
  · rw [hcard]
    rfl
  · have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨fun _ => Finset.Subset.refl _,
      fun _ => ⟨empty_mem_cpfPos cs χ m, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩

/-- Induction on a bound for the rank: -/
theorem posall_of_rank (hJ : P1PALL.PJC) (n : ℕ) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), Fintype.card B ≤ n →
      ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → SHL.IvShell (P1T51B.cpfPos cs χ m) (Fintype.card B) := by
  induction n with
  | zero =>
    intro B W _ _ M _ _ cs hc χ m _
    apply empty_case cs χ m
    intro hB
    have := Fintype.card_pos_iff.mpr hB
    omega
  | succ n ih =>
    intro B W _ _ M _ _ cs hc χ m hm
    classical
    by_cases hB : Nonempty B
    · by_cases hirr : IsIrreducible M
      · exact irreducible_case cs hirr χ m hm
      · obtain ⟨p, hp, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := HXBRGAux.exists_split M hB hirr
        have := HXBRGAux.finite_restr cs hp
        have := HXBRGAux.finite_restr cs hp.neg
        have lt₁ := Fintype.card_subtype_lt (p := p) (x := b₂) hb₂
        have lt₂ := Fintype.card_subtype_lt (p := fun b => ¬ p b) (x := b₁) (not_not_intro hb₁)
        exact hJ B W M cs p hp χ m hm
          (ih _ _ (HXBRGAux.restr M p) (HXBRGAux.restr M p).toCoxeterSystem (by omega)
            (HXBRGAux.chiR cs hp χ) m hm)
          (ih _ _ (HXBRGAux.restr M (fun b => ¬ p b)) (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem
            (by omega) (HXBRGAux.chiR cs hp.neg χ) m hm)
    · exact empty_case cs χ m hB

end HXP1PALLAux

theorem P1PALL.unitProof_P1PALL : P1PALL.UNIT_P1PALL := by
  intro hJ B W _ _ M _ _ cs χ m hm
  exact HXP1PALLAux.posall_of_rank hJ (Fintype.card B) B W M cs le_rfl χ m hm
