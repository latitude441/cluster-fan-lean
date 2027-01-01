/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1c53b
public import Library.Steps.P1c53np

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C52PD

open F1 F16 FUSS P1OF P1T51B

open Classical in
/-- **Corollary 5.2 of the earlier paper on shellings, the positive family**:
`h(CPF^(m),+(W); q) = Σ_{C positive} q^{|D'(HC)|} [W : W'_{D'(HC)}] Des(W'_{D'(HC)}; q)`, the sum over the `m`-clusters
`C` of positive labels, `D'` and `W'`, `Des` taken in the exchanged colouring `(K, J)` with any label order `ρ'` of it, for
every finite irreducible `W`, colouring and `m ≥ 1`. -/
def COR52PD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (swapC χ) m ρ' →
      P1OD3.hX (cpfPos cs χ m) (Fintype.card B) =
        ∑ C ∈ (gammaP χ m).filter (fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs),
          Polynomial.X ^ (Dset (swapC χ) m ρ' (C.image (H χ m))).card *
            (((Nat.card W / (P1C53B.WF cs (swapC χ) (Dset (swapC χ) m ρ' (C.image (H χ m)))).card : ℕ) : Polynomial ℤ) *
              P1C53B.DesF cs (swapC χ) (Dset (swapC χ) m ρ' (C.image (H χ m))))

def UNIT_P1C52PD : Prop := COR52PD

end P1C52PD

namespace HXP1C52PDAux

open F1 F16 FUSS P1OF F16.Glue
open scoped BigOperators
set_option maxHeartbeats 1200000

set_option maxRecDepth 16000

section Sheets

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem shortest_positive (hi : IsIrreducible M)
    (f : Finset ((B →₀ ℝ) × ℕ)) (u : W)
    (least : ∀ w : W, (∀ a ∈ f, σ w (lamL χ a) = σ u (lamL χ a)) →
      cs.length u ≤ cs.length w) :
    ∀ r ∈ PhiP cs χ f, σ u r ∈ positiveRoots cs := by
  intro r hr
  obtain ⟨w, i, e⟩ := hr.1.1
  let Q := F18.CoxFactor.mk B M W cs χ hi
  have root := geometricRepresentation_mem_roots cs u hr.1.1
  refine ⟨root, ?_⟩
  by_contra hn
  have hneg := ((F8.root_nonneg_or_nonpos cs _ root).1).resolve_left hn
  have hp : F8.IsNonneg ((σ w) (simpleRoot i)) := e.symm ▸ hr.1.2
  have hn' : F8.IsNonpos ((σ u) ((σ w) (simpleRoot i))) := e.symm ▸ hneg
  have hshort := HXRF.LD4Aux.U04Aux.reflection_shortens Q u w i hp hn'
  apply (not_lt_of_ge (least (u * (w * cs.simple i * w⁻¹)) ?_)) hshort
  intro a ha
  rw [geometricRepresentation_mul_apply, geometricRepresentation_conj_apply, e, hr.2 a ha]
  simp

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem sheet_sign (f : Finset ((B →₀ ℝ) × ℕ)) (u v : W)
    (hu : ∀ r ∈ PhiP cs χ f, σ u r ∈ positiveRoots cs)
    (hv : ∀ a ∈ f, σ v (lamL χ a) = lamL χ a)
    {r : B →₀ ℝ} (hr : r ∈ PhiP cs χ f) :
    IsNegRoot cs (σ (u * v) r) ↔ IsNegRoot cs (σ v r) := by
  have ho (a) (ha : a ∈ f) :
      F16.CoxeterMatrix.geometricForm M (σ v r) (lamL χ a) = 0 := by
    rw [← hv a ha, geometricForm_geometricRepresentation]
    exact hr.2 a ha
  have him := geometricRepresentation_mem_roots cs v hr.1.1
  rw [geometricRepresentation_mul_apply]
  unfold IsNegRoot
  constructor
  · intro hn
    apply (F73.RootApi.pos_or_neg_mem_positiveRoots cs him).resolve_left
    intro hp
    have hp' := hu _ ⟨hp, ho⟩
    apply root_ne_zero cs hp'.1
    ext i
    exact le_antisymm (by simpa using hn.2 i) (hp'.2 i)
  · intro hn
    have h := hu (-(σ v r)) ⟨hn, fun a ha => by
      rw [map_neg, LinearMap.neg_apply, ho a ha, neg_zero]⟩
    rwa [map_neg] at h

open Classical in
private theorem descent_sum (hi : IsIrreducible M) (f : Finset ((B →₀ ℝ) × ℕ))
    [Fintype W] :
    (∑ w : W, (Polynomial.X : Polynomial ℤ) ^ ((aPos cs).filter fun r =>
      r ∈ PiF cs χ f ∧ IsNegRoot cs (σ w r)).card) =
      ((Nat.card W / (P1C53B.WF cs χ f).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ f := by
  classical
  let G := P1C53B.WF cs χ f
  let key (w : W) (a : ↥f) := σ w (lamL χ a.val)
  let S := Finset.univ.image key
  let fiber (b : ↥f → (B →₀ ℝ)) := Finset.univ.filter (fun w : W => key w = b)
  let weight (w : W) := (Polynomial.X : Polynomial ℤ) ^ ((aPos cs).filter fun r =>
    r ∈ PiF cs χ f ∧ IsNegRoot cs (σ w r)).card
  have hG (v : W) : v ∈ G ↔ ∀ a ∈ f, σ v (lamL χ a) = lamL χ a := by
    simp [G, P1C53B.WF]
  have maps : (↑(Finset.univ : Finset W) : Set W).MapsTo key S :=
    fun _ ha => Finset.mem_image_of_mem key ha
  have per (b) (hb : b ∈ S) : (fiber b).card = G.card ∧
      ∑ w ∈ fiber b, weight w = P1C53B.DesF cs χ f := by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hb
    obtain ⟨u, hu, least⟩ := Set.exists_min_image {w : W | key w = b} cs.length
      (Set.toFinite _) ⟨z, hz⟩
    change key u = b at hu
    have hpos := shortest_positive cs χ hi f u (fun w hw => least w (show key w = b from
      (show key w = key u from funext fun a => hw a.val a.property).trans hu))
    have fibers : fiber b = G.image (fun v => u * v) := by
      ext w
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        refine ⟨u⁻¹ * w, (hG _).2 (fun a ha => ?_), by simp⟩
        have h := congrFun (hw.trans hu.symm) (⟨a, ha⟩ : ↥f)
        change σ w (lamL χ a) = σ u (lamL χ a) at h
        rw [geometricRepresentation_mul_apply, h, geometricRepresentation_inv_apply_apply]
      · rintro ⟨v, hv, rfl⟩
        rw [← hu]
        funext a
        exact (geometricRepresentation_mul_apply cs u v _).trans
          (congrArg (σ u) ((hG v).1 hv a.val a.property))
    rw [fibers, Finset.card_image_of_injective _ (mul_right_injective u),
      Finset.sum_image (fun _ _ _ _ e => mul_left_cancel e)]
    refine ⟨rfl, Finset.sum_congr rfl (fun v hv => ?_)⟩
    dsimp only [weight]
    congr 2
    ext r
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => and_congr_right fun hr =>
      sheet_sign cs χ f u v hpos ((hG _).1 hv) hr.1
  have hcard : Nat.card W = S.card * G.card := calc
    Nat.card W = (Finset.univ : Finset W).card := by simp [Nat.card_eq_fintype_card]
    _ = ∑ b ∈ S, (fiber b).card := Finset.card_eq_sum_card_fiberwise maps
    _ = ∑ _b ∈ S, G.card := Finset.sum_congr rfl (fun b hb => (per b hb).1)
    _ = _ := by simp
  have gpos : 0 < G.card := Finset.card_pos.mpr
    ⟨1, (hG 1).2 (fun a _ => geometricRepresentation_one_apply cs _)⟩
  change (∑ w : W, weight w) = ((Nat.card W / G.card : ℕ) : Polynomial ℤ) * _
  rw [hcard, Nat.mul_div_cancel _ gpos, ← Finset.sum_fiberwise_of_maps_to maps weight]
  calc
    _ = ∑ _b ∈ S, P1C53B.DesF cs χ f :=
      Finset.sum_congr rfl (fun b hb => (per b hb).2)
    _ = _ := by simp [nsmul_eq_mul]

open Classical in
private theorem restriction_card (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (C : Finset ((B →₀ ℝ) × ℕ)) (z : W)
    (walls : (↑((C \ Dset χ m ρ C).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) =
      PiF cs χ (Dset χ m ρ C))
    (inj : Set.InjOn (wallR cs (lamL χ) C) (↑C : Set _)) :
    (Tset cs χ m ρ C z).card = (Dset χ m ρ C).card +
      ((aPos cs).filter fun r => r ∈ PiF cs χ (Dset χ m ρ C) ∧ IsNegRoot cs (σ z r)).card := by
  classical
  let D := Dset χ m ρ C
  let g := wallR cs (lamL χ) C
  let N := (C \ D).filter fun k => IsNegRoot cs (σ z (g k))
  have hu : Tset cs χ m ρ C z = D ∪ N := by
    ext k
    simp only [P1FCP.mem_Tset, N, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, D, g]
    tauto
  have hd : Disjoint D N := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) Finset.disjoint_sdiff
  have himage : N.image g = (aPos cs).filter fun r => r ∈ PiF cs χ D ∧ IsNegRoot cs (σ z r) := by
    ext r
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hkd, hn⟩ := Finset.mem_filter.mp hk
      have hp : g k ∈ PiF cs χ D := walls ▸ Finset.mem_image_of_mem g hkd
      exact ⟨(F16.mem_aPos cs _).2 (Or.inl hp.1.1), hp, hn⟩
    · rintro ⟨_, hp, hn⟩
      have hr : r ∈ (↑((C \ D).image g) : Set _) := by rw [walls]; exact hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩, rfl⟩
  rw [hu, Finset.card_union_of_disjoint hd, ← himage, Finset.card_image_of_injOn]
  exact inj.mono (fun _ hk => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).1)

end Sheets

section Listing

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)

omit [DecidableEq B] in
private theorem listing_exists (hρ : IsLabOrd cs χ m ρ) :
    ∃ N Cs zs, IsPaperList cs χ m ρ N Cs zs := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let K := (gammaP χ m).filter (IsCl χ m)
  let P := K ×ˢ (Finset.univ : Finset W)
  let rank := Fintype.equivFin W
  let code (p : ↥P) := cs.length p.val.2 :: (rank p.val.2).val ::
    (p.val.1.image ρ).sort (· ≤ ·)
  have cluster (p : ↥P) : IsCl χ m p.val.1 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp p.property).1).2
  have labs (p : ↥P) : p.val.1 ∈ (labelsM cs m).powerset :=
    (Finset.mem_filter.mp (cluster p).1).1
  have hinj : Function.Injective code := by
    intro p q he
    obtain ⟨_, es⟩ := List.cons.inj he
    obtain ⟨ew, ec⟩ := List.cons.inj es
    apply Subtype.ext
    apply Prod.ext
    · apply Finset.image_injOn_powerset_of_injOn hρ.1 (labs p) (labs q)
      simpa using congrArg List.toFinset ec
    · exact rank.injective (Fin.ext ew)
  let _ : LinearOrder ↥P := LinearOrder.lift' code hinj
  let N := (Finset.univ : Finset ↥P).card
  let seq := (Finset.univ : Finset ↥P).orderEmbOfFin (k := N) rfl
  let pair (i : ℕ) := if h : i < N then (seq ⟨i, h⟩).val else (∅, 1)
  have get (i : ℕ) (hi : i < N) : pair i = (seq ⟨i, hi⟩).val := by simp [pair, hi]
  refine ⟨N, fun i => (pair i).1, fun i => (pair i).2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change IsCl χ m (pair i).1
    rw [get i hi]
    exact cluster _
  · intro C z hC
    have hp : (C,z) ∈ P := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hC.1, hC⟩, Finset.mem_univ _⟩
    have hp' : (⟨(C,z),hp⟩ : ↥P) ∈ Set.range seq := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_univ _
    obtain ⟨i, ei⟩ := hp'
    exact ⟨i, i.isLt, congrArg Prod.fst ((get i i.isLt).trans (congrArg Subtype.val ei)),
      congrArg Prod.snd ((get i i.isLt).trans (congrArg Subtype.val ei))⟩
  · intro i hi j hj eC ez
    change (pair i).1 = (pair j).1 at eC
    change (pair i).2 = (pair j).2 at ez
    rw [get i hi, get j hj] at eC ez
    exact congrArg Fin.val (seq.injective (Subtype.ext (Prod.ext eC ez)))
  · intro i j hij hj
    have hi := hij.trans hj
    change cs.length (pair i).2 ≤ cs.length (pair j).2 ∧
      ((pair i).2 = (pair j).2 → lexLt ρ (pair i).1 (pair j).1)
    rw [get i hi, get j hj]
    let p := seq ⟨i, hi⟩
    let q := seq ⟨j, hj⟩
    have lt : code p < code q := seq.strictMono (show (⟨i, hi⟩ : Fin N) < ⟨j, hj⟩ from hij)
    have lex : List.Lex (· < ·) (code p) (code q) := List.lex_lt.mpr lt
    change cs.length p.val.2 ≤ cs.length q.val.2 ∧
      (p.val.2 = q.val.2 → lexLt ρ p.val.1 q.val.1)
    constructor
    · have first {a b : ℕ} {s t : List ℕ} (h : List.Lex (· < ·) (a :: s) (b :: t)) :
          a ≤ b := by cases h with | rel h => exact h.le | cons _ => rfl
      exact first lex
    · intro ez
      dsimp only [code] at lex
      rw [ez] at lex
      exact List.lex_cons_iff.mp (List.lex_cons_iff.mp lex)

open Classical in
omit [DecidableEq B] in
private theorem sum_listing [Fintype W] {N Cs zs}
    (hL : IsPaperList cs χ m ρ N Cs zs) (F : Finset ((B →₀ ℝ) × ℕ) → W → Polynomial ℤ) :
    ∑ i ∈ Finset.range N, F (Cs i) (zs i) =
      ∑ C ∈ (gammaP χ m).filter (IsCl χ m), ∑ z : W, F C z := by
  classical
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun i _ => (Cs i, zs i))
  · intro i hi
    have hC := hL.1 i (Finset.mem_range.mp hi)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hC.1, hC⟩, Finset.mem_univ _⟩
  · intro i hi j hj he
    exact hL.2.2.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro ⟨C, z⟩ hp
    obtain ⟨i, hi, eC, ez⟩ := hL.2.1 C z (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    exact ⟨i, Finset.mem_range.mpr hi, Prod.ext eC ez⟩
  · intros
    rfl

end Listing

section ClusterGeometry

open F18 HXRF DIMC
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

private theorem opposite_prod {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (TWC.chiBar χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TWC.chiBar]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in
private theorem faces_in_opposite_frame {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (TWC.chiBar χ) m := by
  have hrot : P1OF.RP χ = Rphi (TWC.chiBar χ) := by
    funext x
    have h1 : (∃ i, (TWC.chiBar χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
      simp [TWC.chiBar]
    have h2 : (∃ i, (TWC.chiBar χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
      simp [TWC.chiBar]
    unfold P1OF.RP Rphi
    rw [opposite_prod, opposite_prod]
    by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
    · rw [ite_eq_left a, ite_eq_left (h1.2 a)]
    · rw [ite_eq_right a, ite_eq_right (fun h => a (h1.1 h))]
      by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
      · rw [ite_eq_left b, ite_eq_left (h2.2 b)]
      · rw [ite_eq_right b, ite_eq_right (fun h => b (h2.1 h))]
        rfl
  have hl : rotP χ m = rotM (TWC.chiBar χ) m := by
    funext a
    unfold rotP rotM
    rw [hrot]
  have h : CompatP χ m = CompatM (TWC.chiBar χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [hl]
  ext f
  unfold gammaP gammaM
  rw [P1FCP.mem_filter_any, P1FCP.mem_filter_any, h]

open Classical in
private theorem no_smaller_exchange {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) (C f : Finset ((B →₀ ℝ) × ℕ))
    (hC : IsCl χ m C) (hD : Dset χ m ρ C ⊆ f) :
    ∀ k ∈ C, k ∉ f → ∀ l ∈ labelsM cs m, ρ l < ρ k → ¬ IsCl χ m (insert l (C.erase k)) := by
  classical
  have sorted_insert : ∀ (n : ℕ) (T : Finset ℕ), T.card = n → ∀ x y : ℕ, x ∉ T → y ∉ T → x < y →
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
  have exchange (ρ : (B →₀ ℝ) × ℕ → ℕ) (S : Finset ((B →₀ ℝ) × ℕ)) (l k : (B →₀ ℝ) × ℕ)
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
    exact sorted_insert _ _ rfl _ _ (hnot l (Finset.mem_insert_self l _) hl)
      (hnot k (Finset.mem_insert_of_mem (Finset.mem_insert_self k S)) hk) hlt
  intro k hk hkf l hl hlt hcl
  apply hkf
  apply hD
  have hlS : l ∉ C.erase k := by
    intro h
    have hc := hcl.2
    rw [Finset.insert_eq_of_mem h, Finset.card_erase_of_mem hk] at hc
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨k, hk⟩
    rw [hC.2] at hpos hc
    omega
  have hkS : k ∉ C.erase k := by simp
  have hCL : C ⊆ labelsM cs m := Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hC.1).1
  have hinj : Set.InjOn ρ ↑(insert l (insert k (C.erase k))) := by
    refine hρ.1.mono (Finset.coe_subset.mpr ?_)
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hl
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hCL hk
    · exact hCL (Finset.mem_of_mem_erase hu)
  have hlex := exchange ρ (C.erase k) l k hlS hkS hinj hlt
  rw [Finset.insert_erase hk] at hlex
  unfold Dset
  rw [Finset.mem_filter]
  refine ⟨hk, insert l (C.erase k), hcl, ?_, hlex⟩
  intro a ha
  apply Finset.mem_insert_of_mem
  simpa only [Finset.mem_erase] using ha

open Classical in
private theorem face_geometry {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) :
    (∀ f ∈ gammaP χ m, ∃ C, IsCl χ m C ∧ f ⊆ C) ∧
    ∀ C f, IsCl χ m C → f ⊆ C → Dset χ m ρ C ⊆ f →
      IsFirst χ m ρ C f ∧
      (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) = PiF cs χ f ∧
      (∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
        F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0) ∧
      (∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
        x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k) := by
  classical
  let Q := F18.CoxFactor.mk B M W cs (TWC.chiBar χ) hirr
  -- Linear forms for the two colour classes.
  let sg (d : Bool) : ℝ := if d = true then -1 else 1
  have sg_not (d : Bool) : sg (!d) = -sg d := by cases d <;> simp [sg]
  let col (d : Bool) := grp Q (Q.chi.prod d)
  let L (d : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := sg d • lam Q a
  have bf_add (x y z : Q.B →₀ ℝ) : bf Q x (y + z) = bf Q x y + bf Q x z := by
    unfold bf; rw [map_add]
  have bf_smul (c : ℝ) (x y : Q.B →₀ ℝ) : bf Q x (c • y) = c * bf Q x y := by
    unfold bf; rw [map_smul, smul_eq_mul]
  have bf_neg (x y : Q.B →₀ ℝ) : bf Q x (-y) = -bf Q x y := by
    unfold bf; rw [map_neg]
  have neg_bf (x y : Q.B →₀ ℝ) : bf Q (-x) y = -bf Q x y := by
    unfold bf; rw [map_neg, LinearMap.neg_apply]
  have bf_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x := U09b2Aux.pair_comm Q x y
  have bf_grp (w : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q w x) (grp Q w y) = bf Q x y :=
    geometricForm_geometricRepresentation Q.cs w x y
  have col_col (d : Bool) (x : Q.B →₀ ℝ) : col d (col d x) = x := U09b3Aux.col_col Q d x
  have bf_col (d : Bool) (x y : Q.B →₀ ℝ) : bf Q (col d x) y = bf Q x (col d y) := by
    rw [← bf_grp (Q.chi.prod d) x, col_col]
  have bf_sum {ι : Type} (s : Finset ι) (f : ι → Q.B →₀ ℝ) (y : Q.B →₀ ℝ) : bf Q (∑ i ∈ s, f i) y = ∑ i ∈ s, bf Q (f i) y := by
    unfold bf; rw [map_sum, LinearMap.sum_apply]
  have smul_bf (c : ℝ) (x y : Q.B →₀ ℝ) : bf Q (c • x) y = c * bf Q x y := by
    rw [bf_comm, bf_smul, bf_comm]
  have bf_expand (x z : Q.B →₀ ℝ) : bf Q x z = ∑ i, x i * bf Q (simpleRoot i) z := by
    have hx : x = ∑ i, x i • simpleRoot i := by
      ext j
      simp [simpleRoot]
    conv_lhs => rw [hx]
    rw [bf_sum]
    exact Finset.sum_congr rfl fun i _ => smul_bf _ _ _
  have L_not (d : Bool) (a : Q.B →₀ ℝ) : L (!d) a = -L d a := by
    unfold L; rw [sg_not, neg_smul]
  have L_neg (d : Bool) (a : Q.B →₀ ℝ) : L d (-a) = -L d a := by
    have h := (HXU06.U06dAux.lamE Q).map_neg a
    change lam Q (-a) = -lam Q a at h
    unfold L
    rw [h, smul_neg]
  have L_pair (d : Bool) (i : Q.B) (a : Q.B →₀ ℝ) :
      bf Q (simpleRoot i) (L d a) = if Q.chi.colour i = d then -(a i / 2) else a i / 2 := by
    unfold L
    rw [bf_smul, bf_comm, LD4Aux.U09b2Aux.lam_pair]
    cases d <;> cases Q.chi.colour i <;> simp [sg] <;> ring
  have L_symm (d : Bool) (x y : Q.B →₀ ℝ) : bf Q x (L d y) = bf Q y (L d x) := by
    rw [bf_expand, bf_expand y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L_pair, L_pair]
    split <;> ring
  have L_simple (d : Bool) (i : Q.B) (g : Q.B →₀ ℝ) :
      bf Q g (L d (simpleRoot i)) = if Q.chi.colour i = d then -(g i / 2) else g i / 2 := by
    rw [L_symm, L_pair]
  have L_col (d : Bool) (a : Q.B →₀ ℝ) : L (!d) (col (!d) a) = col d (L d a) := by
    have h := HXDSORAux.lam_col Q (!d) a
    change lam Q (col (!d) a) = -(col (!!d) (lam Q a)) at h
    unfold L
    rw [h, sg_not, map_smul, Bool.not_not, smul_neg, neg_smul, neg_neg]
  have col_other {d : Bool} {i : Q.B} (hi : Q.chi.colour i ≠ d) (x : Q.B →₀ ℝ) : col d x i = x i := by
    rw [U09b2Aux.colour_act, ite_eq_right hi, sub_zero]
  have col_simple {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : col d (simpleRoot i) = -simpleRoot i := by
    ext k
    rw [U09b2Aux.colour_act]
    by_cases hk : k = i
    · subst hk
      rw [ite_eq_left hi, show bf Q (simpleRoot k) (simpleRoot k) = 1 from geometricForm_simpleRoot_self _]
      simp [simpleRoot]
      norm_num
    · by_cases hkd : Q.chi.colour k = d
      · rw [ite_eq_left hkd, show bf Q (simpleRoot i) (simpleRoot k) = 0 from
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm hk) (hi.trans hkd.symm)]
        simp [simpleRoot, Ne.symm hk]
      · rw [ite_eq_right hkd]
        simp [simpleRoot, Ne.symm hk]
  let E (d : Bool) (a b : Q.B →₀ ℝ) : ℝ := bf Q a (col d (L d b))
  have E_neg (d : Bool) (a b : Q.B →₀ ℝ) : E d a (-b) = -E d a b := by
    unfold E; rw [L_neg, map_neg, bf_neg]
  have neg_E (d : Bool) (a b : Q.B →₀ ℝ) : E d (-a) b = -E d a b := neg_bf _ _
  have E_col (d : Bool) (a b : Q.B →₀ ℝ) : E (!d) (col (!d) a) (col (!d) b) = E d a b := by
    unfold E
    rw [bf_grp, L_col]
  have E_first {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) (b : Q.B →₀ ℝ) : E d b (simpleRoot j) = b j / 2 := by
    unfold E
    rw [← bf_col, L_simple, ite_eq_right hj, col_other hj]
  have E_second {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (b : Q.B →₀ ℝ) : E d (simpleRoot i) b = b i / 2 := by
    unfold E
    rw [← bf_col, col_simple hi, neg_bf, L_pair, ite_eq_left hi, neg_neg]
  have ne_iff {d e : Bool} : e ≠ d ↔ e = !d := by cases d <;> cases e <;> simp
  have E_first' {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) (b : Q.B →₀ ℝ) : E d (simpleRoot j) b = -(col (!d) b j / 2) := by
    have hj' := ne_iff.1 hj
    rw [← E_col, col_simple hj', neg_E, E_second hj']
  let gam (d : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := col d (col (!d) a)
  have E_gam (d : Bool) (a b : Q.B →₀ ℝ) : E d (gam d b) a = -E d a b := by
    unfold E gam
    rw [bf_grp, L_symm, ← neg_neg (L d (col (!d) b)), ← L_not, L_col, bf_neg]
  have E_gam_gam (d : Bool) (a b : Q.B →₀ ℝ) : E d (gam d a) (gam d b) = E d a b := by
    rw [E_gam, E_gam, neg_neg]
  have simple_pos (i : Q.B) : IsPosRoot Q (simpleRoot i) := F8.Inv.simpleRoot_mem_positiveRoots Q.cs i
  have simple_inj {i j : Q.B} (h : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j) : i = j :=
    Finsupp.single_left_injective one_ne_zero h
  have simple_self (i : Q.B) : (simpleRoot i : Q.B →₀ ℝ) i = 1 := by simp [simpleRoot]
  have simple_ne {i j : Q.B} (h : i ≠ j) : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, h]
  have not_both {r : Q.B →₀ ℝ} (h : IsPosRoot Q r) (h' : IsPosRoot Q (-r)) : False := by
    apply root_ne_zero Q.cs h.1
    ext i
    exact le_antisymm (by simpa using h'.2 i) (h.2 i)
  have sign_root {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : IsPosRoot Q r ∨ IsPosRoot Q (-r) := by
    rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr ⟨(F8.neg_mem_roots_iff Q.cs _).2 hr, fun i => neg_nonneg.2 (h i)⟩
  have root_grp {r : Q.B →₀ ℝ} (w : Q.G) (hr : r ∈ roots Q.cs) : grp Q w r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs w hr
  have col_pos {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ∀ j, Q.chi.colour j = d → b ≠ simpleRoot j) : IsPosRoot Q (col d b) := by
    refine ⟨root_grp _ hb.1, ?_⟩
    by_contra hn
    obtain ⟨i, hi, he⟩ := U09b2Aux.product_cross Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ b hb hn
    exact h i (Finset.mem_filter.1 hi).2 he
  -- Half-steps on the coloured labels.
  let Fst (d : Bool) (a : Q.B →₀ ℝ) : Prop := ∃ j, Q.chi.colour j ≠ d ∧ a = simpleRoot j
  let Lab (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : Prop :=
    (IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m) ∨ (x.2 = 0 ∧ ∃ i, Q.chi.colour i = d ∧ x.1 = simpleRoot i) ∨ (x.2 = m + 1 ∧ Fst d x.1)
  let Rel (d : Bool) (x y : (Q.B →₀ ℝ) × ℕ) : Prop :=
    (x.2 < y.2 → E d x.1 y.1 = 0) ∧ (y.2 < x.2 → E d y.1 x.1 = 0) ∧ (x.2 = y.2 → 0 ≤ E d x.1 y.1 ∧ 0 ≤ E d y.1 x.1)
  let H (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
    if x.2 = 0 then (x.1, m + 1) else if Fst d x.1 then (x.1, x.2 - 1) else (col (!d) x.1, x.2)
  let Hi (d : Bool) (y : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
    if y.2 = m + 1 then (y.1, 0) else if Fst d y.1 then (y.1, y.2 + 1) else (col (!d) y.1, y.2)
  have rel_symm {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (h : Rel d x y) : Rel d y x :=
    ⟨h.2.1, h.1, fun he => (h.2.2 he.symm).symm⟩
  have rel_comm {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} : Rel d x y ↔ Rel d y x := ⟨rel_symm, rel_symm⟩
  have rel_signed {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (h1 : E d x.1 y.1 ≤ 0) (h2 : 0 ≤ E d y.1 x.1) :
      Rel d x y ↔ (x.2 ≤ y.2 → E d x.1 y.1 = 0) ∧ (y.2 < x.2 → E d y.1 x.1 = 0) := by
    unfold Rel
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨fun h => ?_, b⟩
      rcases h.lt_or_eq with h | h
      · exact a h
      · exact le_antisymm h1 (c h).1
    · rintro ⟨a, b⟩
      exact ⟨fun h => a h.le, b, fun h => ⟨(a h.le).ge, h2⟩⟩
  have lab_pos {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab d x) : IsPosRoot Q x.1 := by
    rcases h with h | ⟨_, i, _, h⟩ | ⟨_, j, _, h⟩
    · exact h.1
    · rw [h]; exact simple_pos i
    · rw [h]; exact simple_pos j
  have lab_le {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab d x) : x.2 ≤ m + 1 := by
    rcases h with h | h | h <;> omega
  have lab_cases {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab d x) :
      (∃ i, Q.chi.colour i = d ∧ x = (simpleRoot i, 0)) ∨
      (∃ j c, Q.chi.colour j ≠ d ∧ 1 ≤ c ∧ c ≤ m + 1 ∧ x = (simpleRoot j, c)) ∨
      (∃ b c, IsPosRoot Q b ∧ ¬ Fst d b ∧ 1 ≤ c ∧ c ≤ m ∧ x = (b, c)) := by
    obtain ⟨a, k⟩ := x
    rcases h with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, j, hj, h⟩ <;> dsimp only at *
    · by_cases hf : Fst d a
      · obtain ⟨j, hj, rfl⟩ := hf
        exact Or.inr (Or.inl ⟨j, k, hj, h1, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, k, h, hf, h1, h2, rfl⟩)
    · subst h0 h
      exact Or.inl ⟨i, hi, rfl⟩
    · subst h0 h
      exact Or.inr (Or.inl ⟨j, _, hj, by omega, le_rfl, rfl⟩)
  have H_zero (d : Bool) (a : Q.B →₀ ℝ) : H d (a, 0) = (a, m + 1) := ite_eq_left rfl
  have H_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c : ℕ} (hc : 1 ≤ c) : H d (simpleRoot j, c) = (simpleRoot j, c - 1) := by
    unfold H
    rw [ite_eq_right (by dsimp only; omega), ite_eq_left ⟨j, hj, rfl⟩]
  have H_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ Fst d b) {c : ℕ} (hc : 1 ≤ c) : H d (b, c) = (col (!d) b, c) := by
    unfold H
    rw [ite_eq_right (by dsimp only; omega), ite_eq_right hb]
  have ord_pos {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ¬ Fst d b) : IsPosRoot Q (col (!d) b) :=
    col_pos hb fun j hj he => h ⟨j, ne_iff.2 hj, he⟩
  have ord_not {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) : ¬ Fst d (col (!d) b) := by
    rintro ⟨j, hj, he⟩
    have h : b = -simpleRoot j := by rw [← col_col (!d) b, he, col_simple (ne_iff.1 hj)]
    exact not_both (simple_pos j) (h ▸ hb)
  have H_mem {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab d x) : Lab (!d) (H d x) := by
    rcases lab_cases h with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · rw [H_zero]
      exact Or.inr (Or.inr ⟨rfl, i, by cases d <;> simp [hi], rfl⟩)
    · rw [H_fst hj h1]
      by_cases hc : c = 1
      · subst hc
        exact Or.inr (Or.inl ⟨rfl, j, ne_iff.1 hj, rfl⟩)
      · exact Or.inl ⟨simple_pos j, by dsimp only; omega, by dsimp only; omega⟩
    · rw [H_ord hf h1]
      exact Or.inl ⟨ord_pos hb hf, h1, h2⟩
  have Hi_H {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab d x) : Hi d (H d x) = x := by
    rcases lab_cases h with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · rw [H_zero]
      exact ite_eq_left rfl
    · rw [H_fst hj h1]
      unfold Hi
      rw [ite_eq_right (by dsimp only; omega), ite_eq_left ⟨j, hj, rfl⟩]
      exact Prod.ext rfl (by dsimp only; omega)
    · rw [H_ord hf h1]
      unfold Hi
      rw [ite_eq_right (by dsimp only; omega), ite_eq_right (ord_not hb), col_col]
  have Hi_spec {d : Bool} {y : (Q.B →₀ ℝ) × ℕ} (h : Lab (!d) y) : Lab d (Hi d y) ∧ H d (Hi d y) = y := by
    obtain ⟨a, k⟩ := y
    have hp := lab_pos h
    have hk := lab_le h
    dsimp only at hp hk
    by_cases hm : k = m + 1
    · subst hm
      rcases h with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, j, hj, h⟩ <;> dsimp only at h
      · omega
      · omega
      · subst h
        have : Hi d (simpleRoot j, m + 1) = (simpleRoot j, 0) := ite_eq_left rfl
        rw [this]
        exact ⟨Or.inr (Or.inl ⟨rfl, j, by cases d <;> simpa using hj, rfl⟩), H_zero _ _⟩
    · by_cases hf : Fst d a
      · have : Hi d (a, k) = (a, k + 1) := by
          unfold Hi
          rw [ite_eq_right hm, ite_eq_left hf]
        rw [this]
        obtain ⟨j, hj, rfl⟩ := hf
        refine ⟨?_, (H_fst hj (by omega)).trans (by simp)⟩
        by_cases hk' : k = m
        · exact Or.inr (Or.inr ⟨by dsimp only; omega, j, hj, rfl⟩)
        · exact Or.inl ⟨hp, by dsimp only; omega, by dsimp only; omega⟩
      · have : Hi d (a, k) = (col (!d) a, k) := by
          unfold Hi
          rw [ite_eq_right hm, ite_eq_right hf]
        rw [this]
        rcases h with ⟨_, h1, h2⟩ | ⟨_, j, hj, h⟩ | ⟨h, _⟩ <;> dsimp only at *
        · refine ⟨Or.inl ⟨ord_pos hp hf, h1, h2⟩, ?_⟩
          rw [H_ord (ord_not hp) h1, col_col]
        · exact (hf ⟨j, ne_iff.2 hj, h⟩).elim
        · exact (hm h).elim
  have H_inj {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) (hy : Lab d y) (h : H d x = H d y) : x = y := by
    rw [← Hi_H hx, h, Hi_H hy]
  have rel_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {y : (Q.B →₀ ℝ) × ℕ} (hy : Lab d y) (hne : y ≠ (simpleRoot i, 0)) :
      Rel d (simpleRoot i, 0) y ↔ y.1 i = 0 := by
    have e : E d (simpleRoot i) y.1 = y.1 i / 2 := E_second hi _
    by_cases h0 : y.2 = 0
    · rcases hy with ⟨_, h, _⟩ | ⟨_, k, hk, h⟩ | ⟨h, _⟩
      · omega
      · have hki : k ≠ i := fun he => hne (Prod.ext (by rw [h, he]) h0)
        have hz : y.1 i = 0 := by rw [h]; exact simple_ne hki
        refine ⟨fun _ => hz, fun _ => ⟨fun hl => ?_, fun hl => ?_, fun _ => ?_⟩⟩
        · simp [h0] at hl
        · simp [h0] at hl
        · dsimp only
          rw [e, hz, h, E_second hk, simple_ne hki.symm]
          simp
      · omega
    · refine ⟨fun h => ?_, fun h => ⟨fun _ => ?_, fun hl => ?_, fun hl => ?_⟩⟩
      · have := h.1 (by dsimp only; omega)
        dsimp only at this
        linarith
      · dsimp only
        rw [e, h, zero_div]
      · simp at hl
      · exact (h0 hl.symm).elim
  have rel_last {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {y : (Q.B →₀ ℝ) × ℕ} (hy : Lab d y) (hne : y ≠ (simpleRoot j, m + 1)) :
      Rel d (simpleRoot j, m + 1) y ↔ y.1 j = 0 := by
    have e : E d y.1 (simpleRoot j) = y.1 j / 2 := E_first hj _
    have hle := lab_le hy
    by_cases h0 : y.2 = m + 1
    · rcases hy with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, k, hk, h⟩
      · omega
      · omega
      · have hki : k ≠ j := fun he => hne (Prod.ext (by rw [h, he]) h0)
        have hz : y.1 j = 0 := by rw [h]; exact simple_ne hki
        refine ⟨fun _ => hz, fun _ => ⟨fun hl => ?_, fun hl => ?_, fun _ => ?_⟩⟩
        · simp [h0] at hl
        · simp [h0] at hl
        · dsimp only
          rw [e, hz, h, E_first hk, simple_ne hki.symm]
          simp
    · refine ⟨fun h => ?_, fun h => ⟨fun hl => ?_, fun _ => ?_, fun hl => ?_⟩⟩
      · have := h.2.1 (by dsimp only; omega)
        dsimp only at this
        linarith
      · dsimp only at hl
        omega
      · dsimp only
        rw [e, h, zero_div]
      · exact (h0 hl.symm).elim
  have H_ne {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) (hy : Lab d y) (hne : x ≠ y) : H d x ≠ H d y :=
    fun h => hne (H_inj hx hy h)
  have H_coord {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (y : (Q.B →₀ ℝ) × ℕ) : (H d y).1 i = y.1 i := by
    unfold H
    split
    · rfl
    · split
      · rfl
      · exact col_other (by rw [hi]; cases d <;> simp) _
  have H_rel_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {y : (Q.B →₀ ℝ) × ℕ} (hy : Lab d y) (hne : y ≠ (simpleRoot i, 0)) :
      Rel d (simpleRoot i, 0) y ↔ Rel (!d) (H d (simpleRoot i, 0)) (H d y) := by
    have hl : Lab d (simpleRoot i, 0) := Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
    have h2 := H_ne hy hl hne
    rw [H_zero] at h2 ⊢
    rw [rel_zero hi hy hne, rel_last (by rw [hi]; cases d <;> simp) (H_mem hy) h2, H_coord hi]
  have H_rel_fst_ord {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c l : ℕ} {b : Q.B →₀ ℝ} (hc : 1 ≤ c) (hl : 1 ≤ l) (hb : IsPosRoot Q b) (hf : ¬ Fst d b) :
      Rel d (simpleRoot j, c) (b, l) ↔ Rel (!d) (H d (simpleRoot j, c)) (H d (b, l)) := by
    have hj' := ne_iff.1 hj
    rw [H_fst hj hc, H_ord hf hl]
    have e1 : E d (simpleRoot j) b = -(col (!d) b j / 2) := E_first' hj b
    have e2 : E d b (simpleRoot j) = b j / 2 := E_first hj b
    have e3 : E (!d) (simpleRoot j) (col (!d) b) = col (!d) b j / 2 := E_second hj' _
    have e4 : E (!d) (col (!d) b) (simpleRoot j) = -(b j / 2) := by
      have h := E_col d b (simpleRoot j)
      rw [col_simple hj', E_neg, e2] at h
      linarith
    have p1 := hb.2 j
    have p2 := (ord_pos hb hf).2 j
    rw [rel_comm (d := !d), rel_signed (by dsimp only; linarith) (by dsimp only; linarith), rel_signed (by dsimp only; linarith) (by dsimp only; linarith)]
    dsimp only
    rw [e1, e2, e3, e4]
    constructor
    · rintro ⟨u, v⟩
      exact ⟨fun h => by have := v (by omega); linarith, fun h => by have := u (by omega); linarith⟩
    · rintro ⟨u, v⟩
      exact ⟨fun h => by have := v (by omega); linarith, fun h => by have := u (by omega); linarith⟩
  have H_rel {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) (hy : Lab d y) (hne : x ≠ y) :
      Rel d x y ↔ Rel (!d) (H d x) (H d y) := by
    rcases lab_cases hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · exact H_rel_zero hi hy hne.symm
    · rcases lab_cases hy with ⟨i, hi, rfl⟩ | ⟨j', c', hj', h1', h2', rfl⟩ | ⟨b', c', hb', hf', h1', h2', rfl⟩
      · rw [rel_comm, rel_comm (d := !d)]
        exact H_rel_zero hi hx hne
      · rw [H_fst hj h1, H_fst hj' h1']
        unfold Rel
        dsimp only
        rw [E_first hj', E_first hj, E_second (ne_iff.1 hj'), E_second (ne_iff.1 hj)]
        by_cases hjj : j = j'
        · subst hjj
          have hcc : c ≠ c' := fun h => hne (by rw [h])
          rw [simple_self]
          constructor <;> rintro ⟨u, v, _⟩ <;> exfalso
          · rcases lt_or_gt_of_ne hcc with h | h
            · have := u h; norm_num at this
            · have := v h; norm_num at this
          · rcases lt_or_gt_of_ne hcc with h | h
            · have := u (by omega); norm_num at this
            · have := v (by omega); norm_num at this
        · rw [simple_ne hjj, simple_ne (Ne.symm hjj)]
          simp
      · exact H_rel_fst_ord hj h1 h1' hb' hf'
    · rcases lab_cases hy with ⟨i, hi, rfl⟩ | ⟨j', c', hj', h1', h2', rfl⟩ | ⟨b', c', hb', hf', h1', h2', rfl⟩
      · rw [rel_comm, rel_comm (d := !d)]
        exact H_rel_zero hi hx hne
      · rw [rel_comm, rel_comm (d := !d)]
        exact H_rel_fst_ord hj' h1' h1 hb hf
      · rw [H_ord hf h1, H_ord hf' h1']
        unfold Rel
        dsimp only
        rw [E_col, E_col]
  -- The slice of a label and its position under a half-step.
  let Fr (d : Bool) : F16.Refl := if d = true then F16.Refl.S else F16.Refl.SR
  have jcol_Fr (d : Bool) : HXU06.jcol (Fr d) = !d := by cases d <;> rfl
  have inJ_Fr (d : Bool) (i : Q.B) : InJ Q (Fr d) i ↔ Q.chi.colour i ≠ d := by
    cases d <;> unfold InJ Fr <;> simp
  let hh : ℕ := Q.chi.order
  let slc (d : Bool) (b : Q.B →₀ ℝ) : ℕ :=
    if h : ∃ s i, 1 ≤ s ∧ s ≤ hh ∧ RSIDE.InSlice Q (Fr d) s i b then h.choose else 0
  have slc_eq {d : Bool} {b : Q.B →₀ ℝ} {s : ℕ} {i : Q.B} (h1 : 1 ≤ s) (h2 : s ≤ hh) (h : RSIDE.InSlice Q (Fr d) s i b) : slc d b = s := by
    have hex : ∃ s i, 1 ≤ s ∧ s ≤ hh ∧ RSIDE.InSlice Q (Fr d) s i b := ⟨s, i, h1, h2, h⟩
    unfold slc
    rw [dite_eq_left hex]
    obtain ⟨k, _, _, hk⟩ := hex.choose_spec
    exact ((SLC.unitProof_SLC.1 Q (Fr d)).2.2.2.2 b _ _ _ _ hk h).1
  have slc_spec {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (d : Bool) : 1 ≤ slc d b ∧ slc d b ≤ hh ∧ ∃ i, RSIDE.InSlice Q (Fr d) (slc d b) i b := by
    obtain ⟨s, i, h1, h2, h⟩ := ((SLC.unitProof_SLC.1 Q (Fr d)).2.2.2.1 b).1 hb
    rw [slc_eq h1 h2 h]
    exact ⟨h1, h2, i, h⟩
  have hh_pos : 1 ≤ hh := by
    obtain ⟨i⟩ := Q.irr.1
    have := slc_spec (simple_pos i) true
    omega
  have slc_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : slc d (simpleRoot j) = 1 := by
    refine slc_eq (i := j) le_rfl (hh_pos) (Or.inr (Or.inl ⟨le_rfl, hh_pos, by rw [inJ_Fr]; simp [hj], ?_⟩))
    change _ = grp Q (RSIDE.alt Q _ 0) _
    simp [RSIDE.alt, grp]
  have slc_snd {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : slc d (simpleRoot i) = hh := by
    have h0 : RSIDE.InSlice Q (Fr d) 0 i (-simpleRoot i) := Or.inl ⟨rfl, by rw [inJ_Fr]; simp [hi], rfl⟩
    have h := (SLC.unitProof_SLC.2.2.1 Q (Fr d)).2.1 0 i _ (Nat.zero_le _) h0
    have he : HXRF.cKb Q (Fr d) (-simpleRoot i) = simpleRoot i := by
      have : HXRF.cKb Q (Fr d) (-simpleRoot i) = col d (-simpleRoot i) := by cases d <;> rfl
      rw [this, map_neg, col_simple hi, neg_neg]
    rw [he, Nat.sub_zero] at h
    exact slc_eq (hh_pos) le_rfl h
  have slc_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (hf : ¬ Fst d b) : slc (!d) (col (!d) b) + 1 = slc d b := by
    obtain ⟨h1, h2, i, h⟩ := slc_spec hb d
    generalize slc d b = s at h1 h2 h ⊢
    have hh0 : hh = Q.chi.order := rfl
    rcases h with ⟨h, _⟩ | ⟨_, _, hi, h⟩ | ⟨h, _⟩
    · omega
    · rw [inJ_Fr] at hi
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rcases t with _ | t
      · exfalso
        refine hf ⟨i, hi.2 rfl, h.trans ?_⟩
        change grp Q (RSIDE.alt Q _ 0) _ = _
        simp [RSIDE.alt, grp]
      · have e : col (!d) b = grp Q (RSIDE.uw Q (Fr (!d)) t) (simpleRoot i) := by
          rw [h]
          change col (!d) (grp Q (RSIDE.alt Q (HXU06.jcol (Fr d)) (t + 1)) _) = grp Q (RSIDE.alt Q (HXU06.jcol (Fr (!d))) t) _
          rw [jcol_Fr, jcol_Fr, RSIDE.alt, U09b2Aux.group_mul, col_col]
        rw [slc_eq (s := t + 1) (i := i) (by omega) (by omega) (Or.inr (Or.inl ⟨by omega, by omega, ?_, by rw [Nat.add_sub_cancel]; exact e⟩))]
        rw [inJ_Fr]
        have : Q.chi.colour i ≠ !d ↔ ¬ Q.chi.colour i ≠ d := by cases d <;> cases Q.chi.colour i <;> simp
        rw [this, hi]
        omega
    · omega
  let pos (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : ℕ := if x.2 = 0 then 0 else slc d x.1 + (x.2 - 1) * hh
  have pos_H {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) (h0 : x.2 ≠ 0) : pos (!d) (H d x) + 1 = pos d x := by
    rcases lab_cases hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · exact (h0 rfl).elim
    · rw [H_fst hj h1]
      unfold pos
      dsimp only
      rw [ite_eq_right (show ¬ c = 0 by omega), slc_fst hj]
      by_cases hc : c = 1
      · subst hc
        simp
      · rw [ite_eq_right (by omega), slc_snd (ne_iff.1 hj)]
        obtain ⟨t, rfl⟩ : ∃ t, c = t + 2 := ⟨c - 2, by omega⟩
        simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega]
        ring
    · rw [H_ord hf h1]
      unfold pos
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ← slc_ord hb hf]
      ring
  have pos_zero {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) : pos d x = 0 ↔ x.2 = 0 := by
    unfold pos
    split
    · simp [*]
    · have := (slc_spec (lab_pos hx) d).1
      constructor <;> intro h <;> omega
  have pos_last {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) (h : x.2 = m + 1) : pos d x = m * hh + 1 := by
    rcases lab_cases hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩ <;> dsimp only at h
    · omega
    · subst h
      unfold pos
      dsimp only
      rw [ite_eq_right (by omega), slc_fst hj, Nat.add_sub_cancel]
      ring
    · omega
  have pos_mid {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) (h : x.2 ≤ m) : pos d x ≤ m * hh := by
    unfold pos
    split
    · omega
    · have := (slc_spec (lab_pos hx) d).2.1
      obtain ⟨t, ht⟩ : ∃ t, m = x.2 + t := ⟨m - x.2, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, x.2 = c + 1 := ⟨x.2 - 1, by omega⟩
      rw [ht, hc, Nat.add_sub_cancel]
      nlinarith [Nat.zero_le (t * hh)]
  have pos_le {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) : pos d x ≤ m * hh + 1 := by
    rcases (lab_le hx).lt_or_eq with h | h
    · exact (pos_mid hx (by omega)).trans (by omega)
    · exact (pos_last hx h).le
  -- Biorthogonality for the vectors in a face.
  let Face (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop :=
    (∀ x ∈ f, Lab d x) ∧ ∀ x ∈ f, ∀ y ∈ f, x ≠ y → Rel d x y
  have face_sub {d : Bool} {f g : Finset ((Q.B →₀ ℝ) × ℕ)} (h : Face d g) (hs : f ⊆ g) : Face d f :=
    ⟨fun x hx => h.1 x (hs hx), fun x hx y hy hne => h.2 x (hs hx) y (hs hy) hne⟩
  have face_insert {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} (h : Face d f) (hx : Lab d x)
      (hr : ∀ y ∈ f, y ≠ x → Rel d x y) : Face d (insert x f) := by
    refine ⟨fun y hy => ?_, fun y hy z hz hne => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx
      · exact h.1 y hy
    · rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact (hne rfl).elim
      · exact hr z hz' hne.symm
      · exact rel_symm (hr y hy' hne)
      · exact h.2 y hy' z hz' hne
  have mem_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab d x) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) :
      H d x ∈ f.image (H d) ↔ x ∈ f := by
    refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 h
    exact H_inj (hf y hy) hx he ▸ hy
  have face_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab d x) : Face d f ↔ Face (!d) (f.image (H d)) := by
    constructor
    · rintro ⟨_, h⟩
      refine ⟨fun y hy => ?_, fun x' hx' y' hy' hne => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact H_mem (hf x hx)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
        have hne' : x ≠ y := fun he => hne (he ▸ rfl)
        exact (H_rel (hf x hx) (hf y hy) hne').1 (h x hx y hy hne')
    · rintro ⟨_, h⟩
      refine ⟨hf, fun x hx y hy hne => ?_⟩
      exact (H_rel (hf x hx) (hf y hy) hne).2 (h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy) (H_ne (hf x hx) (hf y hy) hne))
  have card_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab d x) : (f.image (H d)).card = f.card :=
    Finset.card_image_of_injOn fun x hx y hy h => H_inj (hf x hx) (hf y hy) h
  have image_H_inj {d : Bool} {f g : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab d x) (hg : ∀ x ∈ g, Lab d x)
      (h : f.image (H d) = g.image (H d)) : f = g := by
    ext x
    constructor
    · intro hx
      exact (mem_H hg (hf x hx)).1 (h ▸ Finset.mem_image_of_mem _ hx)
    · intro hx
      exact (mem_H hf (hg x hx)).1 (h ▸ Finset.mem_image_of_mem _ hx)
  have erase_H {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : ∀ x ∈ C, Lab d x) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) :
      (C.image (H d)).erase (H d x) = (C.erase x).image (H d) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, z, hz, rfl⟩
      exact ⟨z, ⟨fun h => hne (h ▸ rfl), hz⟩, rfl⟩
    · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
      exact ⟨H_ne (hC z hz) (hC x hx) hne, z, hz, rfl⟩
  let vec (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : Q.B →₀ ℝ := if 1 ≤ x.2 ∧ x.2 ≤ m then L d x.1 else -L d x.1
  have vec_perp {d : Bool} (r : Q.B →₀ ℝ) (x : (Q.B →₀ ℝ) × ℕ) : bf Q r (vec d x) = 0 ↔ bf Q r (L d x.1) = 0 := by
    unfold vec
    split
    · rfl
    · rw [bf_neg, neg_eq_zero]
  have simple_vec {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (x : (Q.B →₀ ℝ) × ℕ) : bf Q (simpleRoot i) (vec d x) = 0 ↔ x.1 i = 0 := by
    rw [vec_perp, L_pair, ite_eq_left hi]
    constructor <;> intro h <;> linarith
  have vec_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (g : Q.B →₀ ℝ) : bf Q g (vec d (simpleRoot i, 0)) = g i / 2 := by
    unfold vec
    rw [ite_eq_right (by simp), bf_neg, L_simple, ite_eq_left hi, neg_neg]
  have vec_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ m) (g : Q.B →₀ ℝ) :
      bf Q g (vec d (simpleRoot j, c)) = g j / 2 := by
    unfold vec
    rw [ite_eq_left ⟨h1, h2⟩, L_simple, ite_eq_right hj]
  have zero_lab {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : Lab d (simpleRoot i, 0) := Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
  have add_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face d f)
      (h : ∀ y ∈ f, bf Q (simpleRoot i) (vec d y) = 0) : Face d (insert (simpleRoot i, 0) f) :=
    face_insert hf (zero_lab hi) fun y hy hne => (rel_zero hi (hf.1 y hy) hne).2 ((simple_vec hi y).1 (h y hy))
  have zero_perp {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) (h : (simpleRoot i, 0) ∈ C)
      {y : (Q.B →₀ ℝ) × ℕ} (hy : y ∈ C) (hne : y ≠ (simpleRoot i, 0)) : bf Q (simpleRoot i) (vec d y) = 0 :=
    (simple_vec hi y).2 ((rel_zero hi (hC.1 y hy) hne).1 (hC.2 _ h y hy hne.symm))
  have turn {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) : ∃ w : Q.G, (∀ x, grp Q w (grp Q w x) = x) ∧
      (∀ r, IsPosRoot Q r → (∀ i, Q.chi.colour i = d → r = simpleRoot i → (simpleRoot i, 0) ∈ C) → IsPosRoot Q (grp Q w r)) ∧
      (∀ x ∈ C, vec (!d) (H d x) = grp Q w (vec d x) ∨ vec (!d) (H d x) = -grp Q w (vec d x)) ∧
      (1 ≤ m → ∀ x ∈ C, x.2 ≠ 0 → (x.2 = m + 1 ∨ ¬ Fst d x.1) → vec (!d) (H d x) = grp Q w (vec d x)) := by
    let I := Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ (simpleRoot i, 0) ∉ C
    have hI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = d := (Finset.mem_filter.1 hi).2.1
    have comm : (↑I : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun i hi j hj _ => Q.chi.comm i j ((hI i hi).trans (hI j hj).symm)
    let w := I.noncommProd Q.cs.simple comm
    have act (x : Q.B →₀ ℝ) : grp Q w x = x - ∑ i ∈ I, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
      U09b2Aux.colour_sum Q d I hI comm x
    have orth (i j : Q.B) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij ((hI i hi).trans (hI j hj).symm)
    have flip (x : Q.B →₀ ℝ) (j : Q.B) (hj : j ∈ I) : bf Q (grp Q w x) (simpleRoot j) = -bf Q x (simpleRoot j) := by
      rw [act, sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm _ (∑ i ∈ I, _), bf_sum, Finset.sum_eq_single j]
      · rw [smul_bf, show bf Q (simpleRoot j) (simpleRoot j) = 1 from geometricForm_simpleRoot_self _]
        ring
      · intro i hi hij
        rw [smul_bf, orth i j hi hj hij, mul_zero]
      · exact fun h => (h hj).elim
    have invol (x : Q.B →₀ ℝ) : grp Q w (grp Q w x) = x := by
      rw [act (grp Q w x), Finset.sum_congr rfl (fun j hj => by rw [flip x j hj]), act x]
      simp
    have fixL (y : Q.B →₀ ℝ) (h : ∀ i ∈ I, y i = 0) : grp Q w (L d y) = L d y := by
      rw [act, Finset.sum_eq_zero, sub_zero]
      intro i hi
      rw [bf_comm, L_pair, ite_eq_left (hI i hi), h i hi]
      simp
    have fixFst {j : Q.B} (hj : Q.chi.colour j ≠ d) : grp Q w (L d (simpleRoot j)) = L d (simpleRoot j) :=
      fixL _ fun i hi => simple_ne fun he => hj (he ▸ hI i hi)
    have full {b : Q.B →₀ ℝ} {c : ℕ} (hb : (b, c) ∈ C) (hc : 1 ≤ c) : col d (L d b) = grp Q w (L d b) := by
      have hp : grp Q (Q.chi.prod d) (L d b) = L d b -
          ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q (L d b) (simpleRoot i)) • simpleRoot i :=
        U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
      change grp Q (Q.chi.prod d) (L d b) = _
      rw [hp, act]
      congr 1
      symm
      apply Finset.sum_subset
      · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI i hi⟩
      · intro i hi hiI
        have hid := (Finset.mem_filter.1 hi).2
        have hif : (simpleRoot i, 0) ∈ C := by
          by_contra hn
          exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn⟩)
        have h0 := (vec_perp _ _).1 (zero_perp hid hC hif hb (fun he => by have := congrArg Prod.snd he; dsimp only at this; omega))
        rw [bf_comm, h0]
        simp
    refine ⟨w, invol, ?_, ?_, ?_⟩
    · intro r hr h
      refine ⟨root_grp w hr.1, ?_⟩
      by_contra hneg
      obtain ⟨i, hi, he⟩ := U09b2Aux.product_cross Q d I hI comm r hr hneg
      exact (Finset.mem_filter.1 hi).2.2 (h i (hI i hi) he)
    · intro x hx
      rcases lab_cases (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
      · rw [H_zero]
        have hfix : grp Q w (L d (simpleRoot i)) = L d (simpleRoot i) :=
          fixL _ fun l hl => simple_ne fun he => (Finset.mem_filter.1 hl).2.2 (he ▸ hx)
        right
        unfold vec
        rw [ite_eq_right (by simp), ite_eq_right (by simp), map_neg, hfix, L_not]
      · rw [H_fst hj h1]
        unfold vec
        rw [L_not]
        split <;> split <;> simp [map_neg, fixFst hj]
      · left
        rw [H_ord hf h1]
        unfold vec
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩, L_col, full hx h1]
    · intro hm x hx h0 hord
      rcases lab_cases (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
      · exact (h0 rfl).elim
      · rcases hord with h | h
        · dsimp only at h
          subst h
          rw [H_fst hj h1]
          unfold vec
          rw [Nat.add_sub_cancel, ite_eq_left ⟨hm, le_rfl⟩, ite_eq_right (by simp), L_not, map_neg, fixFst hj]
        · exact (h ⟨j, hj, rfl⟩).elim
      · rw [H_ord hf h1]
        unfold vec
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩, L_col, full hx h1]
  have biorth (N : ℕ) : ∀ (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ), Face d C → x ∈ C → pos d x = N →
      ∃ g ∈ roots Q.cs, (∀ y ∈ C, y ≠ x → bf Q g (vec d y) = 0) ∧ bf Q g (vec d x) ≠ 0 := by
    induction N with
    | zero =>
      intro d C x hC hx h0
      have h2 := (pos_zero (hC.1 x hx)).1 h0
      rcases hC.1 x hx with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
      · omega
      · have he : x = (simpleRoot i, 0) := Prod.ext h h2
        subst he
        refine ⟨simpleRoot i, simpleRoot_mem_roots Q.cs i, fun y hy hne => zero_perp hi hC hx hy hne, ?_⟩
        rw [vec_zero hi, simple_self]
        norm_num
      · omega
    | succ N ih =>
      intro d C x hC hx hN
      have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero (hC.1 x hx)).2 h; omega
      obtain ⟨w, invol, _, hpm, _⟩ := turn hC
      obtain ⟨g, hg, h1, h2⟩ := ih (!d) _ (H d x) ((face_H hC.1).1 hC) (Finset.mem_image_of_mem _ hx) (by
        have := pos_H (hC.1 x hx) h0; omega)
      have key (y) (hy : y ∈ C) : bf Q (grp Q w g) (vec d y) = 0 ↔ bf Q g (vec (!d) (H d y)) = 0 := by
        have e : bf Q (grp Q w g) (vec d y) = bf Q g (grp Q w (vec d y)) := by rw [← bf_grp w g, invol]
        rw [e]
        rcases hpm y hy with h | h
        · rw [h]
        · rw [h, bf_neg, neg_eq_zero]
      refine ⟨grp Q w g, root_grp w hg, fun y hy hne => ?_, fun h => h2 ((key x hx).1 h)⟩
      exact (key y hy).2 (h1 _ (Finset.mem_image_of_mem _ hy) (H_ne (hC.1 y hy) (hC.1 x hx) hne))
  have wall {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) :
      ∃ g, IsPosRoot Q g ∧ (∀ y ∈ C, y ≠ x → bf Q g (vec d y) = 0) ∧ bf Q g (vec d x) ≠ 0 := by
    obtain ⟨g, hg, h1, h2⟩ := biorth _ d C x hC hx rfl
    rcases sign_root hg with h | h
    · exact ⟨g, h, h1, h2⟩
    · exact ⟨-g, h, fun y hy hne => by rw [neg_bf, h1 y hy hne, neg_zero], by rwa [neg_bf, neg_ne_zero]⟩
  let ev (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : (Q.B →₀ ℝ) →ₗ[ℝ] (C → ℝ) :=
    LinearMap.pi fun y => (F16.CoxeterMatrix.geometricForm Q.M).flip (vec d y)
  have ev_apply (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (v : Q.B →₀ ℝ) (y : C) : ev d C v y = bf Q v (vec d y) := rfl
  have ev_onto {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) : Function.Surjective (ev d C) := by
    choose g _ h1 h2 using fun x : C => wall hC x.2
    intro t
    refine ⟨∑ x : C, (t x / bf Q (g x) (vec d x)) • g x, ?_⟩
    funext y
    rw [ev_apply, bf_sum, Finset.sum_eq_single y]
    · rw [smul_bf, div_mul_cancel₀ _ (h2 y)]
    · intro x _ hne
      rw [smul_bf, h1 x y y.2 (fun h => hne (Subtype.ext h.symm)), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have perp_full {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) (hc : C.card = Fintype.card Q.B) {v : Q.B →₀ ℝ}
      (h : ∀ y ∈ C, bf Q v (vec d y) = 0) : v = 0 := by
    have hi : Function.Injective (ev d C) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hc])).2 (ev_onto hC)
    apply hi
    rw [map_zero]
    funext y
    exact h y y.2
  have expand {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) (hc : C.card = Fintype.card Q.B) (g : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ))
      (hg : ∀ x ∈ C, (∀ y ∈ C, y ≠ x → bf Q (g x) (vec d y) = 0) ∧ bf Q (g x) (vec d x) ≠ 0) (v : Q.B →₀ ℝ) :
      v = ∑ x ∈ C, (bf Q v (vec d x) / bf Q (g x) (vec d x)) • g x := by
    rw [← sub_eq_zero]
    refine perp_full hC hc fun y hy => ?_
    rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm _ (∑ x ∈ C, _), bf_sum, Finset.sum_eq_single y]
    · rw [smul_bf, div_mul_cancel₀ _ (hg y hy).2, add_neg_cancel]
    · intro x hx hne
      rw [smul_bf, (hg x hx).1 y hy (Ne.symm hne), mul_zero]
    · exact fun h => (h hy).elim
  let Min (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ) : Prop :=
    ∀ l, Lab d l → l ∉ C → pos d l < pos d x → ¬ Face d (insert l (C.erase x))
  have min_H {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) (h0 : x.2 ≠ 0) (h : Min d C x) :
      Min (!d) (C.image (H d)) (H d x) := by
    intro l' hl' hn hp hF
    obtain ⟨hl, he⟩ := Hi_spec hl'
    generalize Hi d l' = l at hl he
    subst he
    have hxp := pos_H (hC.1 x hx) h0
    have hxl := pos_le (hC.1 x hx)
    have hl0 : l.2 ≠ 0 := by
      intro h0
      have h2 : (H d l).2 = m + 1 := by unfold H; rw [ite_eq_left h0]
      have := pos_last hl' h2
      omega
    have hlp := pos_H hl hl0
    refine h l hl (fun h => hn (Finset.mem_image_of_mem _ h)) (by omega) ?_
    rw [face_H, Finset.image_insert, ← erase_H hC.1 hx]
    · exact hF
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hl
      · exact hC.1 y (Finset.mem_of_mem_erase hy)
  have sign (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ) (g : Q.B →₀ ℝ), Face d C → x ∈ C → pos d x = N →
      Min d C x → IsPosRoot Q g → (∀ y ∈ C, y ≠ x → bf Q g (vec d y) = 0) → bf Q g (vec d x) ≠ 0 → 0 < bf Q g (vec d x) := by
    induction N with
    | zero =>
      intro d C x g hC hx hN _ hg _ hne
      have h2 := (pos_zero (hC.1 x hx)).1 hN
      rcases lab_cases (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩ <;> dsimp only at h2
      · rw [vec_zero hi] at hne ⊢
        have := hg.2 i
        exact lt_of_le_of_ne (by linarith) hne.symm
      · omega
      · omega
    | succ N ih =>
      intro d C x g hC hx hN hmin hg hperp hne
      have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero (hC.1 x hx)).2 h; omega
      by_cases hord : x.2 = m + 1 ∨ ¬ Fst d x.1
      · obtain ⟨w, invol, hpos, hpm, hplus⟩ := turn hC
        have hv := hplus hm x hx h0 hord
        have hw : IsPosRoot Q (grp Q w g) := by
          refine hpos g hg fun i hi he => ?_
          by_contra hn
          refine hmin _ (zero_lab hi) hn ?_ (add_zero hi (face_sub hC (Finset.erase_subset _ _)) fun y hy => ?_)
          · rw [(pos_zero (zero_lab hi)).2 rfl]
            omega
          · rw [← he]
            exact hperp y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
        have e : bf Q (grp Q w g) (vec (!d) (H d x)) = bf Q g (vec d x) := by rw [hv, bf_grp]
        rw [← e]
        refine ih (!d) _ _ (grp Q w g) ((face_H hC.1).1 hC) (Finset.mem_image_of_mem _ hx) (by have := pos_H (hC.1 x hx) h0; omega)
          (min_H hC hx h0 hmin) hw ?_ (by rw [e]; exact hne)
        intro y' hy' hne'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
        have hz := hperp y hy (fun h => hne' (h ▸ rfl))
        rcases hpm y hy with h | h
        · rw [h, bf_grp, hz]
        · rw [h, bf_neg, bf_grp, hz, neg_zero]
      · push Not at hord
        obtain ⟨hlt, hf⟩ := hord
        rcases lab_cases (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hnf, h1, h2, rfl⟩
        · exact (h0 rfl).elim
        · dsimp only at hlt
          rw [vec_fst hj h1 (by omega)] at hne ⊢
          have := hg.2 j
          exact lt_of_le_of_ne (by linarith) hne.symm
        · exact (hnf hf).elim
  have claim (hm : 1 ≤ m) {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) (hc : C.card = Fintype.card Q.B)
      (hmin : ∀ x ∈ C, x ∉ f → Min d C x) {i : Q.B} (hi : Q.chi.colour i = d) (hp : ∀ y ∈ f, bf Q (simpleRoot i) (vec d y) = 0) :
      (simpleRoot i, 0) ∈ C := by
    by_contra hn
    choose! g h0 h1 h2 using fun x (hx : x ∈ C) => wall hC hx
    have he := congrArg (fun v : Q.B →₀ ℝ => v i) (expand hC hc g (fun x hx => ⟨h1 x hx, h2 x hx⟩) (simpleRoot i))
    rw [simple_self, Finsupp.finsetSum_apply] at he
    have hle : ∑ x ∈ C, ((bf Q (simpleRoot i) (vec d x) / bf Q (g x) (vec d x)) • g x) i ≤ 0 := by
      refine Finset.sum_nonpos fun x hx => ?_
      rw [Finsupp.smul_apply, smul_eq_mul]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ ((h0 x hx).2 i)
      by_cases hxf : x ∈ f
      · rw [hp x hxf, zero_div]
      · refine div_nonpos_of_nonpos_of_nonneg ?_ (sign hm _ d C x (g x) hC hx rfl (hmin x hx hxf) (h0 x hx) (h1 x hx) (h2 x hx)).le
        have hxi := (lab_pos (hC.1 x hx)).2 i
        by_cases hmid : 1 ≤ x.2 ∧ x.2 ≤ m
        · unfold vec
          rw [ite_eq_left hmid, L_pair, ite_eq_left hi]
          linarith
        · refine ((simple_vec hi x).2 ?_).le
          rcases hC.1 x hx with ⟨_, h⟩ | ⟨h, k, hk, hx1⟩ | ⟨h, k, hk, hx1⟩
          · exact (hmid h).elim
          · rw [hx1]
            refine simple_ne fun hki => hn ?_
            rw [← hki, ← hx1, ← h]
            exact hx
          · rw [hx1]
            exact simple_ne fun hki => hk (hki ▸ hi)
    linarith
  -- Simple roots and minimal exchanges above a face.
  let Pif (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Set (Q.B →₀ ℝ) := Smp Q (PS Q 1 (RP Q (vec d '' (↑f : Set _))))
  have mem_ps {X : Set (Q.B →₀ ℝ)} {r : Q.B →₀ ℝ} : r ∈ PS Q 1 (RP Q X) ↔ IsPosRoot Q r ∧ ∀ x ∈ X, bf Q r x = 0 := by
    change (r ∈ roots Q.cs ∧ _) ∧ IsPosRoot Q (grp Q (1 : Q.G)⁻¹ r) ↔ _
    rw [inv_one, U09b3Aux.one_apply]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
  have pif_pos {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {s : Q.B →₀ ℝ} (h : s ∈ Pif d f) : IsPosRoot Q s ∧ ∀ y ∈ f, bf Q s (vec d y) = 0 := by
    have := (mem_ps).1 h.1
    exact ⟨this.1, fun y hy => this.2 _ ⟨y, hy, rfl⟩⟩
  have dzer {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) (hc : C.card = Fintype.card Q.B) (hf : f ⊆ C) {i : Q.B} (hi : Q.chi.colour i = d)
      (hv : (simpleRoot i, 0) ∈ C) (hvf : (simpleRoot i, 0) ∉ f) {s : Q.B →₀ ℝ} (hs : s ∈ Pif d f) (hne : s ≠ simpleRoot i) : s i = 0 := by
    by_contra hsi
    set X := vec d '' (↑f : Set ((Q.B →₀ ℝ) × ℕ)) with hX
    have hcut := DSYS.unitProof_DSYS.2.1 Q X 1 (vec d (simpleRoot i, 0)) (fun a ha => by
      rw [vec_zero hi]
      have := (pif_pos (d := d) (f := f) ha).1.2 i
      linarith)
    have hai : simpleRoot i ∈ Pif d f := by
      refine HXDZERAux.simple_mem DSYS.unitProof_DSYS.2.2.1 Q _ i ⟨simpleRoot_mem_roots Q.cs i, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact zero_perp hi hC hv (hf hy) (fun h => hvf (h ▸ hy))
    obtain ⟨u, _, hu⟩ := (DSYS.unitProof_DSYS.2.2.2.1 Q X 1).1 (fun z => if z = s then (1 : ℝ) else 0)
    have hu0 (a) (ha : a ∈ Pif d f) (has : a ≠ s) : bf Q a u = 0 := by rw [hu a ha, ite_eq_right has]
    have hus : bf Q s u = 1 := by rw [hu s hs, ite_eq_left rfl]
    choose! g h0 h1 h2 using fun x (hx : x ∈ C) => wall hC hx
    have hex := expand hC hc (fun x => if x = (simpleRoot i, 0) then simpleRoot i else g x) (fun x hx => by
      by_cases hxv : x = (simpleRoot i, 0)
      · subst hxv
        rw [ite_eq_left rfl]
        refine ⟨fun y hy hy' => zero_perp hi hC hv hy hy', ?_⟩
        rw [vec_zero hi, simple_self]
        norm_num
      · rw [ite_eq_right hxv]
        exact ⟨h1 x hx, h2 x hx⟩) s
    have hz : bf Q s u = 0 := by
      rw [hex, bf_sum]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [smul_bf]
      by_cases hxv : x = (simpleRoot i, 0)
      · rw [ite_eq_left hxv, hu0 _ hai hne.symm, mul_zero]
      rw [ite_eq_right hxv]
      by_cases hxf : x ∈ f
      · rw [(pif_pos hs).2 x hxf, zero_div, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        obtain ⟨t, I0, hI, hexp⟩ := DSYS.unitProof_DSYS.1 Q (insert (vec d (simpleRoot i, 0)) X) 1
        obtain ⟨c, _, he⟩ := hexp (g x) ((mem_ps).2 ⟨h0 x hx, by
          rintro _ (rfl | ⟨y, hy, rfl⟩)
          · exact h1 x hx _ hv (Ne.symm hxv)
          · exact h1 x hx y (hf hy) (fun h => hxf (h ▸ hy))⟩)
        rw [he, bf_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [smul_bf]
        refine mul_eq_zero_of_right _ ?_
        have hk' : grp Q t (simpleRoot k) ∈ Smp Q (PS Q 1 (RP Q (insert (vec d (simpleRoot i, 0)) X))) := by
          rw [hI]
          exact ⟨k, hk, rfl⟩
        rw [hcut] at hk'
        refine hu0 _ hk'.1 fun hks => hsi ?_
        have := hk'.2
        rw [hks, vec_zero hi] at this
        linarith
    linarith
  have wall_pos (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C f : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ) (r : Q.B →₀ ℝ), Face d C → C.card = Fintype.card Q.B → f ⊆ C →
      (∀ y ∈ C, y ∉ f → Min d C y) → x ∈ C → x ∉ f → pos d x = N → IsPosRoot Q r → (∀ y ∈ f, bf Q r (vec d y) = 0) → 0 ≤ bf Q r (vec d x) := by
    induction N with
    | zero =>
      intro d C f x r hC _ _ _ hx _ hN hr _
      have h2 := (pos_zero (hC.1 x hx)).1 hN
      rcases lab_cases (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩ <;> dsimp only at h2
      · rw [vec_zero hi]
        have := hr.2 i
        linarith
      · omega
      · omega
    | succ N ih =>
      intro d C f x r hC hc hf hmin hx hxf hN hr hperp
      have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero (hC.1 x hx)).2 h; omega
      by_cases hord : x.2 = m + 1 ∨ ¬ Fst d x.1
      · have key : ∀ s ∈ Pif d f, 0 ≤ bf Q s (vec d x) := by
          intro s hs
          obtain ⟨hsp, hsf⟩ := pif_pos hs
          by_cases hex : ∃ i, Q.chi.colour i = d ∧ (simpleRoot i, 0) ∈ C ∧ (simpleRoot i, 0) ∉ f ∧ s i ≠ 0
          · obtain ⟨i, hi, hv, hvf, hsi⟩ := hex
            have hse : s = simpleRoot i := by
              by_contra hne
              exact hsi (dzer hC hc hf hi hv hvf hs hne)
            rw [hse]
            exact (zero_perp hi hC hv hx (fun h => h0 (h ▸ rfl))).ge
          · push Not at hex
            obtain ⟨w, invol, hpos, hpm, hplus⟩ := turn hC
            set f1 := C.filter fun y => y ∈ f ∨ y.2 = 0 with hf1
            have hf1C : f1 ⊆ C := Finset.filter_subset _ _
            have hs1 : ∀ y ∈ f1, bf Q s (vec d y) = 0 := by
              intro y hy
              obtain ⟨hyC, hy'⟩ := Finset.mem_filter.1 hy
              by_cases hyf : y ∈ f
              · exact hsf y hyf
              have hy0 := hy'.resolve_left hyf
              rcases hC.1 y hyC with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
              · omega
              · have he : y = (simpleRoot i, 0) := Prod.ext h hy0
                subst he
                rw [vec_zero hi, hex i hi hyC hyf, zero_div]
              · omega
            have hw : IsPosRoot Q (grp Q w s) := by
              refine hpos s hsp fun i hi he => claim hm hC hc hmin hi fun y hy => ?_
              rw [← he]
              exact hsf y hy
            have e : bf Q (grp Q w s) (vec (!d) (H d x)) = bf Q s (vec d x) := by rw [hplus hm x hx h0 hord, bf_grp]
            rw [← e]
            have hf1l : ∀ y ∈ f1, Lab d y := fun y hy => hC.1 y (hf1C hy)
            have hx1 : x ∉ f1 := fun h => by
              rcases (Finset.mem_filter.1 h).2 with h | h
              · exact hxf h
              · exact h0 h
            refine ih (!d) (C.image (H d)) (f1.image (H d)) _ _ ((face_H hC.1).1 hC) ((card_H hC.1).trans hc) (Finset.image_subset_image hf1C) ?_
              (Finset.mem_image_of_mem _ hx) (fun h => hx1 ((mem_H hf1l (hC.1 x hx)).1 h)) (by have := pos_H (hC.1 x hx) h0; omega) hw ?_
            · intro y' hy' hyf
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
              have hy1 : y ∉ f1 := fun h => hyf (Finset.mem_image_of_mem _ h)
              have hyn : ¬ (y ∈ f ∨ y.2 = 0) := fun h => hy1 (Finset.mem_filter.2 ⟨hy, h⟩)
              push Not at hyn
              exact min_H hC hy hyn.2 (hmin y hy hyn.1)
            · intro y' hy'
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
              rcases hpm y (hf1C hy) with h | h
              · rw [h, bf_grp, hs1 y hy]
              · rw [h, bf_neg, bf_grp, hs1 y hy, neg_zero]
        obtain ⟨t, I0, hI, hexp⟩ := DSYS.unitProof_DSYS.1 Q (vec d '' (↑f : Set _)) 1
        obtain ⟨c, hcn, he⟩ := hexp r ((mem_ps).2 ⟨hr, by rintro _ ⟨y, hy, rfl⟩; exact hperp y hy⟩)
        rw [he, bf_sum]
        refine Finset.sum_nonneg fun k hk => ?_
        rw [smul_bf]
        refine mul_nonneg (hcn k) (key _ ?_)
        change _ ∈ Smp Q _
        rw [hI]
        exact ⟨k, hk, rfl⟩
      · push Not at hord
        obtain ⟨hlt, hf'⟩ := hord
        rcases lab_cases (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hnf, h1, h2, rfl⟩
        · exact (h0 rfl).elim
        · dsimp only at hlt
          rw [vec_fst hj h1 (by omega)]
          have := hr.2 j
          linarith
        · exact (hnf hf').elim
  have uniq (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C D f : Finset ((Q.B →₀ ℝ) × ℕ)), Face d C → C.card = Fintype.card Q.B → Face d D → D.card = Fintype.card Q.B →
      f ⊆ C → f ⊆ D → (∀ y ∈ C, y ∉ f → Min d C y) → (∀ y ∈ D, y ∉ f → Min d D y) → (∀ y ∈ C, y ∉ f → pos d y < N) → C = D := by
    induction N with
    | zero =>
      intro d C D f hC hc hD hd hfC hfD _ _ hN
      have hCf : C ⊆ f := fun y hy => by
        by_contra h
        exact absurd (hN y hy h) (Nat.not_lt_zero _)
      exact Finset.eq_of_subset_of_card_le (hCf.trans hfD) (by omega)
    | succ N ih =>
      intro d C D f hC hc hD hd hfC hfD hmC hmD hN
      have zero {A A' : Finset ((Q.B →₀ ℝ) × ℕ)} (hA : Face d A) (hA' : Face d A') (hc' : A'.card = Fintype.card Q.B) (hfA : f ⊆ A) (hfA' : f ⊆ A')
          (hm' : ∀ y ∈ A', y ∉ f → Min d A' y) (y) (hy : y ∈ A) (hy0 : y.2 = 0) : y ∈ A' := by
        by_cases hyf : y ∈ f
        · exact hfA' hyf
        rcases hA.1 y hy with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
        · omega
        · have he : y = (simpleRoot i, 0) := Prod.ext h hy0
          subst he
          exact claim hm hA' hc' hm' hi fun z hz => zero_perp hi hA hy (hfA hz) fun h => hyf (h ▸ hz)
        · omega
      set f1 := C.filter fun y => y ∈ f ∨ y.2 = 0 with hf1
      have hf1C : f1 ⊆ C := Finset.filter_subset _ _
      have hf1D : f1 ⊆ D := by
        intro y hy
        obtain ⟨hyC, h | h⟩ := Finset.mem_filter.1 hy
        · exact hfD h
        · exact zero hC hD hd hfC hfD hmD y hyC h
      have step {A : Finset ((Q.B →₀ ℝ) × ℕ)} (hA : Face d A) (hmA : ∀ y ∈ A, y ∉ f → Min d A y) (hz : ∀ y ∈ A, y.2 = 0 → y ∈ f1) :
          ∀ y' ∈ A.image (H d), y' ∉ f1.image (H d) → ∃ y ∈ A, y ∉ f ∧ y.2 ≠ 0 ∧ y' = H d y := by
        intro y' hy' hn
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
        have hy1 : y ∉ f1 := fun h => hn (Finset.mem_image_of_mem _ h)
        exact ⟨y, hy, fun h => hy1 (Finset.mem_filter.2 ⟨hfC h, Or.inl h⟩), fun h => hy1 (hz y hy h), rfl⟩
      have hzC : ∀ y ∈ C, y.2 = 0 → y ∈ f1 := fun y hy h => Finset.mem_filter.2 ⟨hy, Or.inr h⟩
      have hzD : ∀ y ∈ D, y.2 = 0 → y ∈ f1 := fun y hy h => Finset.mem_filter.2 ⟨zero hD hC hc hfD hfC hmC y hy h, Or.inr h⟩
      refine image_H_inj hC.1 hD.1 (ih (!d) _ _ (f1.image (H d)) ((face_H hC.1).1 hC) ((card_H hC.1).trans hc) ((face_H hD.1).1 hD)
        ((card_H hD.1).trans hd) (Finset.image_subset_image hf1C) (Finset.image_subset_image hf1D) ?_ ?_ ?_)
      · intro y' hy' hn
        obtain ⟨y, hy, hyf, hy0, rfl⟩ := step hC hmC hzC y' hy' hn
        exact min_H hC hy hy0 (hmC y hy hyf)
      · intro y' hy' hn
        obtain ⟨y, hy, hyf, hy0, rfl⟩ := step hD hmD hzD y' hy' hn
        exact min_H hD hy hy0 (hmD y hy hyf)
      · intro y' hy' hn
        obtain ⟨y, hy, hyf, hy0, rfl⟩ := step hC hmC hzC y' hy' hn
        have h1 := pos_H (hC.1 y hy) hy0
        have h2 := hN y hy hyf
        omega
  let key (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : ℕ := ∑ x ∈ C, pos d x
  have exchange {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hc : C.card = Fintype.card Q.B) {x l : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) (hl : l ∉ C) (hp : pos d l < pos d x) :
      (insert l (C.erase x)).card = Fintype.card Q.B ∧ key d (insert l (C.erase x)) < key d C := by
    have hn : l ∉ C.erase x := fun h => hl (Finset.mem_of_mem_erase h)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hx, hc]
    · unfold key
      rw [Finset.sum_insert hn, ← Finset.add_sum_erase C _ hx]
      omega
  have min_of_key {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hc : C.card = Fintype.card Q.B) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C)
      (h : ∀ C', Face d C' → C'.card = Fintype.card Q.B → C.erase x ⊆ C' → key d C ≤ key d C') : Min d C x := by
    intro l _ hl hp hF
    obtain ⟨h1, h2⟩ := exchange hc hx hl hp
    exact absurd h2 (not_lt.2 (h _ hF h1 (Finset.subset_insert _ _)))
  have least {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) (hc : C.card = Fintype.card Q.B) (hf : f ⊆ C) :
      ∃ D, Face d D ∧ D.card = Fintype.card Q.B ∧ f ⊆ D ∧ (∀ D', Face d D' → D'.card = Fintype.card Q.B → f ⊆ D' → key d D ≤ key d D') ∧
        ∀ x ∈ D, x ∉ f → Min d D x := by
    have hex : ∃ n, ∃ D, Face d D ∧ D.card = Fintype.card Q.B ∧ f ⊆ D ∧ key d D = n := ⟨_, C, hC, hc, hf, rfl⟩
    obtain ⟨D, h1, h2, h3, h4⟩ := Nat.find_spec hex
    have hle (D') (hD' : Face d D') (hd' : D'.card = Fintype.card Q.B) (hf' : f ⊆ D') : key d D ≤ key d D' := by
      rw [h4]
      exact Nat.find_min' hex ⟨D', hD', hd', hf', rfl⟩
    refine ⟨D, h1, h2, h3, hle, fun x hx hxf => min_of_key h2 hx fun C' hC' hc' hsub => hle C' hC' hc' fun y hy => ?_⟩
    exact hsub (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hy), h3 hy⟩)
  have negs (d : Bool) : ∃ C, Face d C ∧ C.card = Fintype.card Q.B := by
    refine ⟨Finset.univ.image fun i : Q.B => if Q.chi.colour i = d then ((simpleRoot i : Q.B →₀ ℝ), 0) else (simpleRoot i, m + 1), ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      by_cases hi : Q.chi.colour i = d
      · rw [ite_eq_left hi]
        exact zero_lab hi
      · rw [ite_eq_right hi]
        exact Or.inr (Or.inr ⟨rfl, i, hi, rfl⟩)
    · intro x hx y hy hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
      have hik : k ≠ i := fun h => hne (by rw [h])
      have hl : Lab d (if Q.chi.colour k = d then ((simpleRoot k : Q.B →₀ ℝ), 0) else (simpleRoot k, m + 1)) := by
        split
        · exact zero_lab ‹_›
        · exact Or.inr (Or.inr ⟨rfl, k, ‹_›, rfl⟩)
      have hz : (if Q.chi.colour k = d then ((simpleRoot k : Q.B →₀ ℝ), 0) else (simpleRoot k, m + 1)).1 i = 0 := by
        split <;> exact simple_ne hik
      by_cases hi : Q.chi.colour i = d
      · rw [ite_eq_left hi] at hne ⊢
        exact (rel_zero hi hl hne.symm).2 hz
      · rw [ite_eq_right hi] at hne ⊢
        exact (rel_last hi hl hne.symm).2 hz
    · rw [Finset.card_image_of_injective, Finset.card_univ]
      intro i k h
      have h1 := congrArg Prod.fst h
      dsimp only at h1
      split at h1 <;> split at h1 <;> exact simple_inj h1
  have pure (hm : 1 ≤ m) (k : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)), Face d f → f.card = k → ∃ C, Face d C ∧ C.card = Fintype.card Q.B ∧ f ⊆ C := by
    induction k with
    | zero =>
      intro d f _ hk
      obtain ⟨C, h1, h2⟩ := negs d
      rw [Finset.card_eq_zero.1 hk]
      exact ⟨C, h1, h2, Finset.empty_subset _⟩
    | succ k ih =>
      have main (N : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ), Face d f → f.card = k + 1 → x ∈ f → pos d x = N →
          ∃ C, Face d C ∧ C.card = Fintype.card Q.B ∧ f ⊆ C := by
        induction N with
        | zero =>
          intro d f x hf hk hx hN
          have h2 := (pos_zero (hf.1 x hx)).1 hN
          have hcard : (f.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hk, Nat.add_sub_cancel]
          obtain ⟨C0, hC0, hc0, hs0⟩ := ih d (f.erase x) (face_sub hf (Finset.erase_subset _ _)) hcard
          obtain ⟨C, hC, hc, hs, _, hmin⟩ := least hC0 hc0 hs0
          refine ⟨C, hC, hc, ?_⟩
          have hxC : x ∈ C := by
            rcases hf.1 x hx with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
            · omega
            · have he : x = (simpleRoot i, 0) := Prod.ext h h2
              subst he
              exact claim hm hC hc hmin hi fun y hy => zero_perp hi hf hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
            · omega
          intro y hy
          by_cases hyx : y = x
          · exact hyx ▸ hxC
          · exact hs (Finset.mem_erase.2 ⟨hyx, hy⟩)
        | succ N ihN =>
          intro d f x hf hk hx hN
          have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero (hf.1 x hx)).2 h; omega
          obtain ⟨C, hC, hc, hs⟩ := ihN (!d) (f.image (H d)) (H d x) ((face_H hf.1).1 hf) ((card_H hf.1).trans hk) (Finset.mem_image_of_mem _ hx)
            (by have := pos_H (hf.1 x hx) h0; omega)
          have hl : ∀ y ∈ C.image (Hi d), Lab d y := by
            intro y hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
            exact (Hi_spec (hC.1 z hz)).1
          have he : (C.image (Hi d)).image (H d) = C := by
            rw [Finset.image_image]
            conv_rhs => rw [← Finset.image_id (s := C)]
            exact Finset.image_congr fun z hz => (Hi_spec (hC.1 z hz)).2
          refine ⟨C.image (Hi d), (face_H hl).2 (by rw [he]; exact hC), ?_, ?_⟩
          · rw [← card_H hl, he, hc]
          · intro y hy
            exact Finset.mem_image.2 ⟨H d y, hs (Finset.mem_image_of_mem _ hy), Hi_H (hf.1 y hy)⟩
      intro d f hf hk
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < f.card by omega)
      exact main _ d f x hf hk hx rfl
  have key_lemma (hm : 1 ≤ m) {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face d C) (hc : C.card = Fintype.card Q.B) (hf : f ⊆ C)
      (hmin : ∀ x ∈ C, x ∉ f → Min d C x) :
      (∀ D, Face d D → D.card = Fintype.card Q.B → f ⊆ D → D ≠ C → key d C < key d D) ∧
      ∀ r, IsPosRoot Q r → (∀ y ∈ f, bf Q r (vec d y) = 0) → ∃ (c : (Q.B →₀ ℝ) × ℕ → ℝ) (g : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)),
        (∀ x ∈ C, x ∉ f → 0 ≤ c x ∧ IsPosRoot Q (g x) ∧ ∀ y ∈ C, y ≠ x → bf Q (g x) (vec d y) = 0) ∧ r = ∑ x ∈ C.filter (fun x => x ∉ f), c x • g x := by
    refine ⟨fun D hD hd hfD hne => ?_, fun r hr hp => ?_⟩
    · obtain ⟨A, hA, ha, hfA, hle, hminA⟩ := least hC hc hf
      have hAC : A = C := uniq hm _ d A C f hA ha hC hc hfA hf hminA hmin (fun y hy _ => Nat.lt_succ_of_le (pos_le (hA.1 y hy)))
      subst hAC
      refine lt_of_le_of_ne (hle D hD hd hfD) fun he => hne ?_
      refine uniq hm _ d D A f hD hd hA ha hfD hfA (fun x hx hxf => min_of_key hd hx fun C' hC' hc' hsub => ?_) hminA
        (fun y hy _ => Nat.lt_succ_of_le (pos_le (hD.1 y hy)))
      rw [← he]
      exact hle C' hC' hc' fun y hy => hsub (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hy), hfD hy⟩)
    · choose! g h0 h1 h2 using fun x (hx : x ∈ C) => wall hC hx
      refine ⟨fun x => bf Q r (vec d x) / bf Q (g x) (vec d x), g, fun x hx hxf => ⟨?_, h0 x hx, h1 x hx⟩, ?_⟩
      · exact div_nonneg (wall_pos hm _ d C f x r hC hc hf hmin hx hxf rfl hr hp) (sign hm _ d C x (g x) hC hx rfl (hmin x hx hxf) (h0 x hx) (h1 x hx) (h2 x hx)).le
      · refine (expand hC hc g (fun x hx => ⟨h1 x hx, h2 x hx⟩) r).trans ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        split
        · rfl
        · rename_i h
          rw [hp x (not_not.1 h), zero_div, zero_smul]
  -- Compatibility under the full rotation.
  let Rc (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
    if x.2 < m ∨ (x.2 = m ∧ Fst d x.1) then (x.1, x.2 + 1)
    else if x.2 = m + 1 then (-gam d x.1, 1)
    else if ∃ i, Q.chi.colour i = d ∧ gam d x.1 = -simpleRoot i then (-gam d x.1, 0)
    else (gam d x.1, 1)
  have gam_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : -gam d (simpleRoot j) = col d (simpleRoot j) := by
    unfold gam
    rw [col_simple (ne_iff.1 hj), map_neg, neg_neg]
  have gam_fst_pos {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : IsPosRoot Q (-gam d (simpleRoot j)) := by
    rw [gam_fst hj]
    exact col_pos (simple_pos j) fun i hi h => hj (simple_inj h ▸ hi)
  have gam_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (hf : ¬ Fst d b) :
      (∃ i, Q.chi.colour i = d ∧ gam d b = -simpleRoot i) ∨ IsPosRoot Q (gam d b) := by
    have hp := ord_pos hb hf
    by_cases h : ∃ i, Q.chi.colour i = d ∧ col (!d) b = simpleRoot i
    · obtain ⟨i, hi, he⟩ := h
      refine Or.inl ⟨i, hi, ?_⟩
      unfold gam
      rw [he, col_simple hi]
    · push Not at h
      exact Or.inr (col_pos hp h)
  have gam_inj {d : Bool} {a b : Q.B →₀ ℝ} (h : gam d a = gam d b) : a = b := by
    unfold gam at h
    have h1 : col (!d) a = col (!d) b := by rw [← col_col d (col (!d) a), h, col_col]
    rw [← col_col (!d) a, h1, col_col]
  have rc_cases {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) :
      ((x.2 < m ∨ (x.2 = m ∧ Fst d x.1)) ∧ Rc d x = (x.1, x.2 + 1)) ∨
      (∃ j, Q.chi.colour j ≠ d ∧ x = (simpleRoot j, m + 1) ∧ Rc d x = (-gam d (simpleRoot j), 1)) ∨
      (∃ b, IsPosRoot Q b ∧ ¬ Fst d b ∧ x = (b, m) ∧ ((∃ i, Q.chi.colour i = d ∧ gam d b = -simpleRoot i ∧ Rc d x = (simpleRoot i, 0)) ∨
        (IsPosRoot Q (gam d b) ∧ Rc d x = (gam d b, 1)))) := by
    by_cases h : x.2 < m ∨ (x.2 = m ∧ Fst d x.1)
    · exact Or.inl ⟨h, ite_eq_left h⟩
    right
    have hR : Rc d x = if x.2 = m + 1 then (-gam d x.1, 1) else if ∃ i, Q.chi.colour i = d ∧ gam d x.1 = -simpleRoot i then (-gam d x.1, 0)
        else (gam d x.1, 1) := ite_eq_right h
    by_cases hm1 : x.2 = m + 1
    · left
      rcases hx with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, j, hj, hj1⟩
      · omega
      · omega
      · refine ⟨j, hj, Prod.ext hj1 hm1, ?_⟩
        rw [hR, ite_eq_left hm1, hj1]
    · right
      push Not at h
      have hxm : x.2 = m := by have := lab_le hx; omega
      have hb := lab_pos hx
      have hf := h.2 hxm
      refine ⟨x.1, hb, hf, Prod.ext rfl hxm, ?_⟩
      rw [hR, ite_eq_right hm1]
      by_cases hi : ∃ i, Q.chi.colour i = d ∧ gam d x.1 = -simpleRoot i
      · left
        obtain ⟨i, hi', he⟩ := hi
        refine ⟨i, hi', he, ?_⟩
        rw [ite_eq_left ⟨i, hi', he⟩, he, neg_neg]
      · right
        refine ⟨(gam_ord hb hf).resolve_left hi, ite_eq_right hi⟩
  have rc_shift_last {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} {j : Q.B} (hx : Lab d x) (hj : Q.chi.colour j ≠ d) (hxs : x.2 < m ∨ (x.2 = m ∧ Fst d x.1)) :
      Rel d (simpleRoot j, m + 1) x ↔ Rel d (-gam d (simpleRoot j), 1) (x.1, x.2 + 1) := by
    rw [rel_last hj hx (fun h => by rw [h] at hxs; dsimp only at hxs; omega)]
    have e : E d (-gam d (simpleRoot j)) x.1 = x.1 j / 2 := by rw [neg_E, E_gam, neg_neg, E_first hj]
    by_cases h0 : x.2 = 0
    · rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, hxi⟩ | ⟨h, _⟩
      · omega
      · have hz : x.1 j = 0 := by rw [hxi]; exact simple_ne fun he => hj (he ▸ hi)
        refine ⟨fun _ => ⟨fun h => ?_, fun h => ?_, fun _ => ⟨?_, ?_⟩⟩, fun _ => hz⟩
        · dsimp only at h; omega
        · dsimp only at h; omega
        · dsimp only
          rw [e, hz, zero_div]
        · dsimp only
          rw [hxi, E_second hi]
          have := (gam_fst_pos hj).2 i
          linarith
      · omega
    · constructor
      · intro hz
        refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩
        · dsimp only
          rw [e, hz, zero_div]
        · dsimp only at h; omega
        · dsimp only at h; omega
      · intro h
        have := h.1 (by dsimp only; omega)
        dsimp only at this
        linarith
  have rc_shift_ord (hm : 1 ≤ m) {d : Bool} {x x' : (Q.B →₀ ℝ) × ℕ} {b : Q.B →₀ ℝ} (hx : Lab d x) (hb : IsPosRoot Q b) (hf : ¬ Fst d b)
      (hxs : x.2 < m ∨ (x.2 = m ∧ Fst d x.1))
      (hx' : (∃ i, Q.chi.colour i = d ∧ gam d b = -simpleRoot i ∧ x' = (simpleRoot i, 0)) ∨ (IsPosRoot Q (gam d b) ∧ x' = (gam d b, 1))) :
      Rel d x (b, m) ↔ Rel d (x.1, x.2 + 1) x' := by
    have hz : E d x'.1 x.1 = 0 ↔ E d x.1 b = 0 := by
      rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨_, rfl⟩
      · dsimp only
        rw [← neg_neg (simpleRoot i), ← he, neg_E, E_gam, neg_neg]
      · dsimp only
        rw [E_gam, neg_eq_zero]
    have hl1 : x'.2 ≤ 1 := by rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨_, rfl⟩ <;> simp
    by_cases hlt : x'.2 < x.2 + 1
    · have hnew : Rel d (x.1, x.2 + 1) x' ↔ E d x'.1 x.1 = 0 := by
        constructor
        · exact fun h => h.2.1 hlt
        · exact fun h => ⟨fun h' => by dsimp only at h'; omega, fun _ => h, fun h' => by dsimp only at h'; omega⟩
      rw [hnew, hz]
      rcases hxs with h | ⟨h, j, hj, hxj⟩
      · constructor
        · exact fun h' => h'.1 h
        · exact fun h' => ⟨fun _ => h', fun h'' => by dsimp only at h''; omega, fun h'' => by dsimp only at h''; omega⟩
      · have e1 : E d x.1 b = -(col (!d) b j / 2) := by rw [hxj]; exact E_first' hj b
        have e2 : E d b x.1 = b j / 2 := by rw [hxj]; exact E_first hj b
        have p1 := hb.2 j
        have p2 := (ord_pos hb hf).2 j
        rw [rel_signed (by dsimp only; linarith) (by dsimp only; linarith)]
        dsimp only
        exact ⟨fun h' => h'.1 h.le, fun h' => ⟨fun _ => h', fun h'' => by omega⟩⟩
    · have h0 : x.2 = 0 := by omega
      have h1 : x'.2 = 1 := by omega
      rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨hg, rfl⟩
      · simp at h1
      rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, hxi⟩ | ⟨h, _⟩
      · omega
      · have hxe : x = (simpleRoot i, 0) := Prod.ext hxi h0
        subst hxe
        have e1 : E d (simpleRoot i) b = b i / 2 := E_second hi b
        have e2 : E d (gam d b) (simpleRoot i) = -(b i / 2) := by rw [E_gam, e1]
        have e3 : E d (simpleRoot i) (gam d b) = gam d b i / 2 := E_second hi _
        have p1 := hb.2 i
        have p2 := hg.2 i
        rw [rel_zero hi (Or.inl ⟨hb, hm, le_rfl⟩) (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega), rel_comm,
          rel_signed (by dsimp only; linarith) (by dsimp only; linarith)]
        dsimp only
        rw [e2]
        constructor
        · exact fun h => ⟨fun _ => by rw [h]; simp, fun h' => by omega⟩
        · intro h
          have := h.1 (by omega)
          linarith
      · omega
  have rc_last_ord {d : Bool} {j : Q.B} {x' : (Q.B →₀ ℝ) × ℕ} {b : Q.B →₀ ℝ} (hm : 1 ≤ m) (hj : Q.chi.colour j ≠ d) (hb : IsPosRoot Q b) (hf : ¬ Fst d b)
      (hx' : (∃ i, Q.chi.colour i = d ∧ gam d b = -simpleRoot i ∧ x' = (simpleRoot i, 0)) ∨ (IsPosRoot Q (gam d b) ∧ x' = (gam d b, 1))) :
      Rel d (simpleRoot j, m + 1) (b, m) ↔ Rel d (-gam d (simpleRoot j), 1) x' := by
    rw [rel_last hj (Or.inl ⟨hb, hm, le_rfl⟩) (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega)]
    dsimp only
    have p1 := hb.2 j
    rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨hg, rfl⟩
    · have e : E d (simpleRoot i) (-gam d (simpleRoot j)) = b j / 2 := by
        rw [← neg_neg (simpleRoot i), ← he, neg_E, E_neg, neg_neg, E_gam_gam, E_first hj]
      constructor
      · intro h
        refine ⟨fun h' => by dsimp only at h'; omega, fun _ => ?_, fun h' => by dsimp only at h'; omega⟩
        dsimp only
        rw [e, h, zero_div]
      · intro h
        have := h.2.1 (by dsimp only; omega)
        dsimp only at this
        linarith
    · have e1 : E d (-gam d (simpleRoot j)) (gam d b) = col (!d) b j / 2 := by
        rw [neg_E, E_gam_gam, E_first' hj, neg_neg]
      have e2 : E d (gam d b) (-gam d (simpleRoot j)) = -(b j / 2) := by
        rw [E_neg, E_gam_gam, E_first hj]
      have p2 := (ord_pos hb hf).2 j
      rw [rel_comm, rel_signed (by dsimp only; linarith) (by dsimp only; linarith)]
      dsimp only
      rw [e2]
      constructor
      · exact fun h => ⟨fun _ => by rw [h]; simp, fun h' => by omega⟩
      · intro h
        have := h.1 le_rfl
        linarith
  have rc_rel (hm : 1 ≤ m) {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab d x) (hy : Lab d y) (hne : x ≠ y) :
      Rel d x y ↔ Rel d (Rc d x) (Rc d y) := by
    rcases rc_cases hx with ⟨hxs, hxR⟩ | ⟨j, hj, hxe, hxR⟩ | ⟨b, hb, hf, hxe, hxR⟩ <;>
      rcases rc_cases hy with ⟨hys, hyR⟩ | ⟨j', hj', hye, hyR⟩ | ⟨b', hb', hf', hye, hyR⟩
    · rw [hxR, hyR]
      unfold Rel
      simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    · rw [hxR, hyR, hye, rel_comm, rel_comm (y := (-gam d (simpleRoot j'), 1))]
      exact rc_shift_last hx hj' hxs
    · rw [hxR, hye]
      rw [hye] at hyR
      exact rc_shift_ord hm hx hb' hf' hxs (by simpa using hyR)
    · rw [hxR, hyR, hxe]
      exact rc_shift_last hy hj hys
    · rw [hxR, hyR, hxe, hye]
      have hjj : j ≠ j' := fun h => hne (by rw [hxe, hye, h])
      unfold Rel
      simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
      rw [neg_E, neg_E, E_neg, E_neg, E_gam_gam, E_gam_gam, E_first hj', E_first hj]
      simp
    · rw [hxR, hxe, hye]
      rw [hye] at hyR
      exact rc_last_ord hm hj hb' hf' (by simpa using hyR)
    · rw [hyR, hxe, rel_comm, rel_comm (y := (y.1, y.2 + 1))]
      rw [hxe] at hxR
      exact rc_shift_ord hm hy hb hf hys (by simpa using hxR)
    · rw [hyR, hxe, hye, rel_comm, rel_comm (y := (-gam d (simpleRoot j'), 1))]
      rw [hxe] at hxR
      exact rc_last_ord hm hj' hb hf (by simpa using hxR)
    · have hbb : b ≠ b' := fun h => hne (by rw [hxe, hye, h])
      have mixed {a c : Q.B →₀ ℝ} {i : Q.B} (hi : Q.chi.colour i = d) (ha : gam d a = -simpleRoot i) (hc : IsPosRoot Q c) (hg : IsPosRoot Q (gam d c)) :
          Rel d (a, m) (c, m) ↔ Rel d (simpleRoot i, 0) (gam d c, 1) := by
        have e1 : E d a c = -(gam d c i / 2) := by rw [← E_gam_gam, ha, neg_E, E_second hi]
        have e2 : E d c a = c i / 2 := by rw [← E_gam_gam, ha, E_neg, E_gam, neg_neg, E_second hi]
        have p1 := hc.2 i
        have p2 := hg.2 i
        rw [rel_signed (by dsimp only; linarith) (by dsimp only; linarith)]
        dsimp only
        rw [e1]
        constructor
        · intro h
          have := h.1 le_rfl
          refine ⟨fun _ => ?_, fun h' => by dsimp only at h'; omega, fun h' => by dsimp only at h'; omega⟩
          dsimp only
          rw [E_second hi]
          linarith
        · intro h
          have := h.1 (by dsimp only; omega)
          dsimp only at this
          rw [E_second hi] at this
          exact ⟨fun _ => by linarith, fun h' => by omega⟩
      rcases hxR with ⟨i, hi, he, hxR⟩ | ⟨hg, hxR⟩ <;> rcases hyR with ⟨i', hi', he', hyR⟩ | ⟨hg', hyR⟩ <;> rw [hxR, hyR, hxe, hye]
      · have hii : i ≠ i' := fun h => hbb (gam_inj (he.trans (by rw [he', h])))
        unfold Rel
        simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
        rw [← E_gam_gam d b b', ← E_gam_gam d b' b, he, he', neg_E, neg_E, E_neg, E_neg, neg_neg, neg_neg]
      · exact mixed hi he hb' hg'
      · rw [rel_comm, rel_comm (x := (gam d b, 1))]
        exact mixed hi' he' hb hg
      · unfold Rel
        simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
        rw [E_gam_gam, E_gam_gam]
  -- Comparison with the labels and faces of the Fuss complex.
  let Cod (a x : (Q.B →₀ ℝ) × ℕ) : Prop :=
    (IsPosRoot Q a.1 ∧ 1 ≤ a.2 ∧ a.2 ≤ m ∧ x = a) ∨ (∃ i, Q.chi.colour i = true ∧ a = (-simpleRoot i, 1) ∧ x = (simpleRoot i, 0)) ∨
      (∃ j, Q.chi.colour j ≠ true ∧ a = (-simpleRoot j, 1) ∧ x = (simpleRoot j, m + 1))
  have cod_lab {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) : Lab true x := by
    rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, _, rfl⟩ | ⟨j, hj, _, rfl⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact zero_lab hi
    · exact Or.inr (Or.inr ⟨rfl, j, hj, rfl⟩)
  have neg_not_pos (i : Q.B) : ¬ IsPosRoot Q (-simpleRoot i) := fun h => not_both (simple_pos i) h
  let code (a : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
    if ∃ i, Q.chi.colour i = true ∧ a.1 = -simpleRoot i then (-a.1, 0) else if ∃ i, a.1 = -simpleRoot i then (-a.1, m + 1) else a
  let icode (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ := if 1 ≤ x.2 ∧ x.2 ≤ m then x else (-x.1, 1)
  have cod_code {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) : code a = x := by
    unfold code
    rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rw [ite_eq_right, ite_eq_right]
      · rintro ⟨i, hi⟩
        exact neg_not_pos i (hi ▸ h1)
      · rintro ⟨i, _, hi⟩
        exact neg_not_pos i (hi ▸ h1)
    · rw [ite_eq_left ⟨i, hi, rfl⟩, neg_neg]
    · rw [ite_eq_right, ite_eq_left ⟨j, rfl⟩, neg_neg]
      rintro ⟨i, hi, he⟩
      exact hj (simple_inj (neg_injective he) ▸ hi)
  have cod_icode {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) : icode x = a := by
    unfold icode
    rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · exact ite_eq_left ⟨h2, h3⟩
    · exact ite_eq_right (by simp)
    · exact ite_eq_right (by simp)
  have cod_inj {a b x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) (h' : Cod b x) : a = b := by rw [← cod_icode h, cod_icode h']
  have icode_cod {x : (Q.B →₀ ℝ) × ℕ} (h : Lab true x) : Cod (icode x) x := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h0, i, hi, hx⟩ | ⟨h0, j, hj, hx⟩
    · unfold icode
      rw [ite_eq_left ⟨h2, h3⟩]
      exact Or.inl ⟨h1, h2, h3, rfl⟩
    · unfold icode
      rw [ite_eq_right (by omega)]
      exact Or.inr (Or.inl ⟨i, hi, by rw [hx], Prod.ext hx h0⟩)
    · unfold icode
      rw [ite_eq_right (by omega)]
      exact Or.inr (Or.inr ⟨j, hj, by rw [hx], Prod.ext hx h0⟩)
  have mem_labels (hm : 1 ≤ m) {a : (Q.B →₀ ℝ) × ℕ} : a ∈ labelsM Q.cs m ↔ Cod a (code a) := by
    unfold labelsM
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_aPos]
    constructor
    · rintro ⟨⟨h | ⟨i, hi⟩, h1, h2⟩, h3⟩
      · have hc : Cod a a := Or.inl ⟨h, h1, h2, rfl⟩
        rwa [cod_code hc]
      · have hk : a.2 = 1 := h3.resolve_left fun h => neg_not_pos i (hi ▸ h)
        have ha : a = (-simpleRoot i, 1) := Prod.ext hi hk
        by_cases hc : Q.chi.colour i = true
        · have hc : Cod a (simpleRoot i, 0) := Or.inr (Or.inl ⟨i, hc, ha, rfl⟩)
          rwa [cod_code hc]
        · have hc : Cod a (simpleRoot i, m + 1) := Or.inr (Or.inr ⟨i, hc, ha, rfl⟩)
          rwa [cod_code hc]
    · rintro (⟨h1, h2, h3, _⟩ | ⟨i, hi, ha, _⟩ | ⟨j, hj, ha, _⟩)
      · exact ⟨⟨Or.inl h1, h2, h3⟩, Or.inl h1⟩
      · rw [ha]
        exact ⟨⟨Or.inr ⟨i, rfl⟩, le_rfl, hm⟩, Or.inr rfl⟩
      · rw [ha]
        exact ⟨⟨Or.inr ⟨j, rfl⟩, le_rfl, hm⟩, Or.inr rfl⟩
  have rphi_gam (a : Q.B →₀ ℝ) (h1 : ¬ ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) (h2 : ¬ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i) :
      Rphi Q.chi a = gam true a := by
    unfold Rphi
    rw [ite_eq_right h1, ite_eq_right h2]
    exact U09b2Aux.group_mul Q _ _ a
  have cod_rot (hm : 1 ≤ m) {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) : Cod (rotM Q.chi m a) (Rc true x) := by
    rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · by_cases hlt : x.2 < m
      · have e1 : rotM Q.chi m x = (x.1, x.2 + 1) := ite_eq_left ⟨h1, hlt⟩
        have e2 : Rc true x = (x.1, x.2 + 1) := ite_eq_left (Or.inl hlt)
        rw [e1, e2]
        exact Or.inl ⟨h1, by dsimp only; omega, by dsimp only; omega, rfl⟩
      · have e1 : rotM Q.chi m x = (Rphi Q.chi x.1, 1) := ite_eq_right fun h => hlt h.2
        have hxm : x.2 = m := by omega
        rw [e1]
        by_cases hf : Fst true x.1
        · have e2 : Rc true x = (x.1, x.2 + 1) := ite_eq_left (Or.inr ⟨hxm, hf⟩)
          obtain ⟨j, hj, he⟩ := hf
          have e3 : Rphi Q.chi x.1 = -x.1 := ite_eq_left ⟨j, by simpa using hj, he⟩
          rw [e2, e3, hxm, he]
          exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
        · have e3 : Rphi Q.chi x.1 = gam true x.1 := rphi_gam _ (by
            rintro ⟨i, hi, he⟩
            exact hf ⟨i, by simp [hi], he⟩) (by
            rintro ⟨i, _, he⟩
            exact neg_not_pos i (he ▸ h1))
          rw [e3]
          rcases rc_cases (d := true) (x := x) (Or.inl ⟨h1, h2, h3⟩) with ⟨h, _⟩ | ⟨j, _, hxe, _⟩ | ⟨b, hb, _, hxe, ⟨i, hi, he, hR⟩ | ⟨hg, hR⟩⟩
          · rcases h with h | h
            · exact (hlt h).elim
            · exact (hf h.2).elim
          · rw [hxe] at hxm
            simp at hxm
          · rw [hR]
            rw [hxe]
            dsimp only
            rw [he]
            exact Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)
          · rw [hR]
            rw [hxe]
            exact Or.inl ⟨hg, le_rfl, hm, rfl⟩
    · have e1 : rotM Q.chi m (-simpleRoot i, 1) = (Rphi Q.chi (-simpleRoot i), 1) := ite_eq_right fun h => neg_not_pos i h.1
      have e2 : Rc true (simpleRoot i, 0) = (simpleRoot i, 1) := ite_eq_left (Or.inl hm)
      have e3 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
        unfold Rphi
        rw [ite_eq_right, ite_eq_left ⟨i, hi, rfl⟩, neg_neg]
        rintro ⟨k, _, he⟩
        exact neg_not_pos i (he ▸ simple_pos k)
      rw [e1, e2, e3]
      exact Or.inl ⟨simple_pos i, le_rfl, hm, rfl⟩
    · have e1 : rotM Q.chi m (-simpleRoot j, 1) = (Rphi Q.chi (-simpleRoot j), 1) := ite_eq_right fun h => neg_not_pos j h.1
      have e2 : Rc true (simpleRoot j, m + 1) = (-gam true (simpleRoot j), 1) := by
        unfold Rc
        rw [ite_eq_right (by dsimp only; omega), ite_eq_left rfl]
      have e3 : Rphi Q.chi (-simpleRoot j) = -gam true (simpleRoot j) := by
        rw [rphi_gam]
        · unfold gam
          rw [map_neg, map_neg]
        · rintro ⟨k, _, he⟩
          exact neg_not_pos j (he ▸ simple_pos k)
        · rintro ⟨k, hk, he⟩
          exact hj (simple_inj (neg_injective he) ▸ hk)
      rw [e1, e2, e3]
      exact Or.inl ⟨gam_fst_pos hj, le_rfl, hm, rfl⟩
  have cod_root {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) (i : Q.B) : a.1 i = 0 ↔ x.1 i = 0 := by
    rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rfl
    · simp
    · simp
  have cod_neg {i : Q.B} {x : (Q.B →₀ ℝ) × ℕ} (h : Cod (-simpleRoot i, 1) x) :
      (Q.chi.colour i = true ∧ x = (simpleRoot i, 0)) ∨ (Q.chi.colour i ≠ true ∧ x = (simpleRoot i, m + 1)) := by
    rcases h with ⟨h1, _⟩ | ⟨k, hk, he, rfl⟩ | ⟨k, hk, he, rfl⟩
    · exact (neg_not_pos i h1).elim
    · obtain rfl := simple_inj (neg_injective (congrArg Prod.fst he))
      exact Or.inl ⟨hk, rfl⟩
    · obtain rfl := simple_inj (neg_injective (congrArg Prod.fst he))
      exact Or.inr ⟨hk, rfl⟩
  have cod_aPos {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) : a.1 ∈ aPos Q.cs := by
    rw [mem_aPos]
    rcases h with ⟨h1, _⟩ | ⟨i, _, rfl, _⟩ | ⟨j, _, rfl, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  have rot_inj {a b x y : (Q.B →₀ ℝ) × ℕ} (ha : Cod a x) (hb : Cod b y) (h : rotM Q.chi m a = rotM Q.chi m b) : a = b := by
    have hinj := (F49.BaseApi.tau_aPos16 Q.cs Q.chi).2.injOn
    have col1 {a x : (Q.B →₀ ℝ) × ℕ} (ha : Cod a x) (hn : ¬ (a.1 ∈ positiveRoots Q.cs ∧ a.2 < m)) : (IsPosRoot Q a.1 ∧ a.2 = m) ∨ (¬ IsPosRoot Q a.1 ∧ a.2 = 1) := by
      rcases ha with ⟨h1, h2, h3, _⟩ | ⟨i, _, rfl, _⟩ | ⟨j, _, rfl, _⟩
      · refine Or.inl ⟨h1, ?_⟩
        by_contra hne
        exact hn ⟨h1, by omega⟩
      · exact Or.inr ⟨neg_not_pos i, rfl⟩
      · exact Or.inr ⟨neg_not_pos j, rfl⟩
    have pos1 {a x : (Q.B →₀ ℝ) × ℕ} (ha : Cod a x) (hn : a.1 ∈ positiveRoots Q.cs) : 1 ≤ a.2 := by
      rcases ha with ⟨h1, h2, h3, _⟩ | ⟨i, _, rfl, _⟩ | ⟨j, _, rfl, _⟩
      · exact h2
      · exact le_rfl
      · exact le_rfl
    unfold rotM at h
    split at h <;> split at h
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext h1 (by omega)
    · rename_i hp _
      have h2 := congrArg Prod.snd h
      have := pos1 ha hp.1
      dsimp only at h2
      omega
    · rename_i hp
      have h2 := congrArg Prod.snd h
      have := pos1 hb hp.1
      dsimp only at h2
      omega
    · rename_i hna hnb
      have he : a.1 = b.1 := hinj (cod_aPos ha) (cod_aPos hb) (congrArg Prod.fst h)
      refine Prod.ext he ?_
      rcases col1 ha hna with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases col1 hb hnb with ⟨u', v'⟩ | ⟨u', v'⟩
      · omega
      · exact (u' (he ▸ u)).elim
      · exact (u (he ▸ u')).elim
      · omega
  have reach (hm : 1 ≤ m) {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod a x) : ∃ n i, (rotM Q.chi m)^[n] a = (-simpleRoot i, 1) := by
    have main (k : ℕ) : ∀ a x, Cod a x → ∀ i, (Rphi Q.chi)^[k] a.1 = -simpleRoot i → ∃ n i, (rotM Q.chi m)^[n] a = (-simpleRoot i, 1) := by
      induction k with
      | zero =>
        intro a x h i hi
        rcases h with ⟨h1, _⟩ | ⟨k, _, rfl, _⟩ | ⟨k, _, rfl, _⟩
        · have hi' : a.1 = -simpleRoot i := hi
          exact (neg_not_pos i (hi' ▸ h1)).elim
        · exact ⟨0, k, rfl⟩
        · exact ⟨0, k, rfl⟩
      | succ k ih =>
        intro a x h i hi
        rw [Function.iterate_succ_apply] at hi
        have inner (t : ℕ) : ∀ a x, Cod a x → IsPosRoot Q a.1 → a.2 + t = m → (Rphi Q.chi)^[k] (Rphi Q.chi a.1) = -simpleRoot i →
            ∃ n i, (rotM Q.chi m)^[n] a = (-simpleRoot i, 1) := by
          induction t with
          | zero =>
            intro a x h hp ht hi
            have e : rotM Q.chi m a = (Rphi Q.chi a.1, 1) := ite_eq_right fun h => by omega
            have hc := cod_rot hm h
            obtain ⟨n, l, hn⟩ := ih _ _ hc i (by rw [e]; exact hi)
            exact ⟨n + 1, l, by rw [Function.iterate_succ_apply]; exact hn⟩
          | succ t iht =>
            intro a x h hp ht hi
            have e : rotM Q.chi m a = (a.1, a.2 + 1) := ite_eq_left ⟨hp, by omega⟩
            have hc := cod_rot hm h
            obtain ⟨n, l, hn⟩ := iht _ _ hc (by rw [e]; exact hp) (by rw [e]; dsimp only; omega) (by rw [e]; exact hi)
            exact ⟨n + 1, l, by rw [Function.iterate_succ_apply]; exact hn⟩
        have h' := h
        rcases h with ⟨h1, h2, h3, _⟩ | ⟨k, _, rfl, _⟩ | ⟨k, _, rfl, _⟩
        · exact inner (m - a.2) a x h' h1 (by omega) hi
        · exact ⟨0, k, rfl⟩
        · exact ⟨0, k, rfl⟩
    obtain ⟨k, i, hi⟩ := (F49.rot_neg Q.cs Q.chi).1 a.1 (cod_aPos h)
    exact main k a x h i hi
  have compat_rel (hm : 1 ≤ m) {a b x y : (Q.B →₀ ℝ) × ℕ} (ha : Cod a x) (hb : Cod b y) (hne : a ≠ b) : CompatM Q.chi m a b ↔ Rel true x y := by
    have it (n : ℕ) : Cod ((rotM Q.chi m)^[n] a) ((Rc true)^[n] x) ∧ Cod ((rotM Q.chi m)^[n] b) ((Rc true)^[n] y) ∧
        (rotM Q.chi m)^[n] a ≠ (rotM Q.chi m)^[n] b ∧ (Rel true x y ↔ Rel true ((Rc true)^[n] x) ((Rc true)^[n] y)) := by
      induction n with
      | zero => exact ⟨ha, hb, hne, Iff.rfl⟩
      | succ n ih =>
        obtain ⟨h1, h2, h3, h4⟩ := ih
        simp only [Function.iterate_succ_apply']
        refine ⟨cod_rot hm h1, cod_rot hm h2, fun h => h3 (rot_inj h1 h2 h), h4.trans ?_⟩
        exact rc_rel hm (cod_lab h1) (cod_lab h2) fun h => h3 (cod_inj h1 (h ▸ h2))
    have crit (n : ℕ) (i : Q.B) (hn : (rotM Q.chi m)^[n] a = (-simpleRoot i, 1)) : Rel true x y ↔ ((rotM Q.chi m)^[n] b).1 i = 0 := by
      obtain ⟨h1, h2, h3, h4⟩ := it n
      rw [h4, cod_root h2]
      have hd : (Rc true)^[n] y ≠ (Rc true)^[n] x := fun h => h3 (cod_inj h1 (h ▸ h2))
      have h1' := h1
      rw [hn] at h1'
      rcases cod_neg h1' with ⟨hi, he⟩ | ⟨hi, he⟩
      · rw [he] at hd ⊢
        exact rel_zero hi (cod_lab h2) hd
      · rw [he] at hd ⊢
        exact rel_last hi (cod_lab h2) hd
    constructor
    · rintro ⟨n, i, h1, h2⟩
      exact (crit n i h1).2 h2
    · intro h
      obtain ⟨n, i, hn⟩ := reach hm ha
      exact ⟨n, i, hn, (crit n i hn).1 h⟩
  have mem_gamma (hm : 1 ≤ m) {f : Finset ((Q.B →₀ ℝ) × ℕ)} :
      f ∈ gammaM Q.chi m ↔ (∀ a ∈ f, a ∈ labelsM Q.cs m) ∧ Face true (f.image (code)) := by
    rw [HXII2Aux.mem_gammaM]
    refine and_congr_right fun hl => ?_
    have hc (a) (ha : a ∈ f) := (mem_labels hm).1 (hl ha)
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact cod_lab (hc a ha)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
        have hab : a ≠ b := fun h => hne (h ▸ rfl)
        exact (compat_rel hm (hc a ha) (hc b hb) hab).1 (h a ha b hb hab)
    · intro h a ha b hb hab
      exact (compat_rel hm (hc a ha) (hc b hb) hab).2 (h.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
        fun he => hab (cod_inj (hc a ha) (he ▸ hc b hb)))
  have perp_L (d : Bool) (r a : Q.B →₀ ℝ) : bf Q r (L d a) = 0 ↔ bf Q r (lam Q a) = 0 := by
    unfold L
    rw [bf_smul]
    have : sg d ≠ 0 := by cases d <;> simp [sg]
    simp [this]
  constructor
  · intro f hf
    rw [faces_in_opposite_frame] at hf
    have hf' : f ∈ gammaM Q.chi m := hf
    obtain ⟨hlab, hface⟩ := (mem_gamma hm).1 hf'
    obtain ⟨C', hC', hC'card, hsub⟩ := pure hm _ true _ hface rfl
    have hcod : ∀ x ∈ C', Cod (icode x) x := fun x hx => icode_cod (hC'.1 x hx)
    have hci : ∀ x ∈ C', code (icode x) = x := fun x hx => cod_code (hcod x hx)
    have hinj : Set.InjOn (icode) ↑C' := by
      intro x hx y hy he
      rw [← hci x hx, ← hci y hy, he]
    have himg : (C'.image (icode)).image (code) = C' := by
      rw [Finset.image_image]
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        rw [Function.comp_apply, hci y hy]
        exact hy
      · intro hx
        exact Finset.mem_image.2 ⟨x, hx, by rw [Function.comp_apply, hci x hx]⟩
    refine ⟨C'.image (icode), ⟨?_, ?_⟩, ?_⟩
    · rw [faces_in_opposite_frame]
      show C'.image (icode) ∈ gammaM Q.chi m
      refine (mem_gamma hm).2 ⟨fun a ha => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
        refine (mem_labels hm).2 ?_
        rw [hci x hx]
        exact hcod x hx
      · rw [himg]
        exact hC'
    · rw [Finset.card_image_of_injOn hinj]
      exact hC'card
    · intro a ha
      have hca : Cod a (code a) := (mem_labels hm).1 (hlab a ha)
      have hx : code a ∈ C' := hsub (Finset.mem_image_of_mem _ ha)
      exact Finset.mem_image.2 ⟨_, hx, cod_icode hca⟩
  · intro C f hC hfC hD
    have hMin := no_smaller_exchange χ m ρ hρ C f hC hD
    have bool_aux (x : Bool) (P : Prop) [Decidable P] : ((!x) = false ↔ P) ↔ x = decide P := by
      cases x <;> by_cases h : P <;> simp [h]
    have hcodL : ∀ a ∈ labelsM cs m, Cod a (code a) := fun a ha => (mem_labels hm).1 ha
    -- step (1): clusters and coded faces
    have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ Face true (D.image (code)) ∧
        Set.InjOn (code) ↑D ∧ (D.image (code)).card = Fintype.card Q.B := by
      intro D hD
      have h := hD.1
      rw [faces_in_opposite_frame] at h
      have h' : D ∈ gammaM Q.chi m := h
      obtain ⟨hlab, hface⟩ := (mem_gamma hm).1 h'
      have hinj : Set.InjOn (code) ↑D := by
        intro a ha b hb he
        exact cod_inj (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
      refine ⟨hlab, hface, hinj, ?_⟩
      rw [Finset.card_image_of_injOn hinj]
      exact hD.2
    have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
        Face true (D.image (code)) → D.card = Fintype.card B → IsCl χ m D := by
      intro D hl hF hc
      refine ⟨?_, hc⟩
      rw [faces_in_opposite_frame]
      show D ∈ gammaM Q.chi m
      exact (mem_gamma hm).2 ⟨hl, hF⟩
    -- step (2): positions
    have hord : Q.chi.order = χ.order := by
      show orderOf ((TWC.chiBar χ).prod true * (TWC.chiBar χ).prod false) = orderOf (χ.prod true * χ.prod false)
      rw [opposite_prod, opposite_prod]
      simp only [Bool.not_true, Bool.not_false]
      exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
    have hhh : hh = χ.order := hord
    have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
      intro k
      induction k with
      | zero => intro e; rfl
      | succ k ih =>
        intro e
        have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
        have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
        have h3 : Q.chi.prod e = χ.prod (!e) := opposite_prod χ e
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
    have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = slc true b := by
      intro b hb
      obtain ⟨h1, h2, i, hi⟩ := slc_spec hb true
      have hU := (SLC.unitProof_SLC.1 Q (Fr true)).2.2.2.2
      have h2' : slc true b ≤ χ.order := by rw [← hhh]; exact h2
      have hmem : InSlice χ (slc true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
      have hset : {s | InSlice χ s b} = {slc true b} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs1, hs2, j, hj⟩
          exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
        · rintro rfl
          exact hmem
      unfold sliceOf
      rw [hset, csInf_singleton]
    have hposb : ∀ a, Cod a (code a) → P1OF.pos χ m a = pos true (code a) := by
      intro a ha
      rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
      · rw [hx]
        have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => neg_not_pos i (by rw [← hi]; exact h1)
        unfold P1OF.pos pos
        rw [ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi), ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi),
          ite_eq_right (by omega), hslice a.1 h1, hhh]
      · rw [hx]
        have hχ : χ.colour i = false := by
          have h : (!χ.colour i) = true := hi
          revert h
          cases χ.colour i <;> simp
        have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
        unfold P1OF.pos pos
        dsimp only
        rw [ite_eq_left e1]
        simp
      · rw [hx]
        have hχ : χ.colour j = true := by
          have h : (!χ.colour j) ≠ true := hj
          revert h
          cases χ.colour j <;> simp
        have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
          rintro ⟨i', hi', he⟩
          have hji := simple_inj (neg_injective he)
          rw [hji] at hχ
          simp [hχ] at hi'
        have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
        unfold P1OF.pos pos
        dsimp only
        rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right (by omega), slc_fst hj, hhh, Nat.add_sub_cancel]
        ring
    -- step (3): minimal over `f` in the paper's sense gives minimal in the coded sense
    have hMinT : ∀ D, IsCl χ m D → f ⊆ D → (∀ k ∈ D, k ∉ f → ∀ l ∈ labelsM cs m, ρ l < ρ k → ¬ IsCl χ m (insert l (D.erase k))) →
        ∀ x ∈ D.image (code), x ∉ f.image (code) → Min true (D.image (code)) x := by
      intro D hD hfD hMD x hx hxf l hl hlD hlt hF
      obtain ⟨hlabD, -, hinjD, -⟩ := hclD D hD
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      have hkf : k ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
      obtain ⟨a, hcl⟩ : ∃ a, Cod a l := ⟨_, icode_cod hl⟩
      have hcl' : code a = l := cod_code hcl
      have haL : a ∈ labelsM cs m := (mem_labels hm).2 (by rw [hcl']; exact hcl)
      have hkL : k ∈ labelsM cs m := hlabD k hk
      have hpa := hposb a (by rw [hcl']; exact hcl)
      have hpk := hposb k (hcodL k hkL)
      have hρ' : ρ a < ρ k := hρ.2 a haL k hkL (by rw [hpa, hpk, hcl']; exact hlt)
      have haD : a ∉ D.erase k := fun h =>
        hlD (by rw [← hcl']; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h))
      have hmine : IsCl χ m (insert a (D.erase k)) := by
        refine hclI _ ?_ ?_ ?_
        · intro b hb
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact haL
          · exact hlabD b (Finset.mem_of_mem_erase hb)
        · have heq : (insert a (D.erase k)).image (code) =
              insert l ((D.image (code)).erase (code k)) := by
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
        · have hpos : 0 < D.card := Finset.card_pos.2 ⟨k, hk⟩
          have hDc := hD.2
          rw [Finset.card_insert_of_notMem haD, Finset.card_erase_of_mem hk]
          omega
      apply hMD k hk hkf a haL hρ'
      convert hmine
    -- step (4): the first cluster over `f`
    have hsame : ∀ D, IsCl χ m D → f ⊆ D → (∀ k ∈ D, k ∉ f → ∀ l ∈ labelsM cs m, ρ l < ρ k → ¬ IsCl χ m (insert l (D.erase k))) → D = C := by
      intro D hD hfD hMD
      obtain ⟨hlD, hFD, hiD, hcD⟩ := hclD D hD
      obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
      have he := uniq hm (m * hh + 2) true _ _ (f.image (code)) hFD hcD hFC hcC
        (Finset.image_subset_image hfD) (Finset.image_subset_image hfC) (hMinT D hD hfD hMD) (hMinT C hC hfC hMin)
        (fun y hy _ => by have := pos_le (hFD.1 y hy); omega)
      have hsub : ∀ (E E' : Finset ((B →₀ ℝ) × ℕ)), (∀ a ∈ E, a ∈ labelsM cs m) → (∀ a ∈ E', a ∈ labelsM cs m) →
          E.image (code) = E'.image (code) → E ⊆ E' := by
        intro E E' hE hE' hEE a ha
        have hm' : code a ∈ E'.image (code) := by
          rw [← hEE]
          exact Finset.mem_image_of_mem _ ha
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hm'
        have := cod_inj (hcodL a (hE a ha)) (by rw [← hab]; exact hcodL b (hE' b hb))
        rw [this]
        exact hb
      exact Finset.Subset.antisymm (hsub D C hlD hlC he) (hsub C D hlC hlD he.symm)
    let lk : Finset ((B →₀ ℝ) × ℕ) → List ℕ := fun D => (D.image ρ).sort (· ≤ ·)
    have hleast : ∀ D, IsCl χ m D → f ⊆ D → (∀ D', IsCl χ m D' → f ⊆ D' → lk D ≤ lk D') → D = C := by
      intro D hD hfD hle
      apply hsame D hD hfD
      apply no_smaller_exchange χ m ρ hρ D f hD
      intro k hkD
      by_contra hkf
      unfold P1OF.Dset at hkD
      obtain ⟨hk, C', hC', hsub, hlex⟩ := Finset.mem_filter.1 hkD
      have hfC' : f ⊆ C' := fun a ha => hsub (by convert (Finset.mem_erase.2 ⟨fun h => hkf (h ▸ ha), hfD ha⟩ : a ∈ D.erase k) using 2)
      have h1 := hle C' hC' hfC'
      have h2 : lk C' < lk D := List.lex_lt.1 (by unfold P1OF.lexLt at hlex; exact hlex)
      exact absurd h1 (not_le.2 h2)
    have hne : ((gammaP χ m).filter (fun D => D.card = Fintype.card B ∧ f ⊆ D)).Nonempty :=
      ⟨C, Finset.mem_filter.2 ⟨hC.1, hC.2, hfC⟩⟩
    obtain ⟨A, hA, hAmin⟩ := Finset.exists_min_image _ lk hne
    obtain ⟨hA1, hA2, hA3⟩ := Finset.mem_filter.1 hA
    have hAC : A = C := hleast A ⟨hA1, hA2⟩ hA3 fun D' hD' hfD' => hAmin D' (Finset.mem_filter.2 ⟨hD'.1, hD'.2, hfD'⟩)
    have hfirst : IsFirst χ m ρ C f := by
      refine ⟨hC, hfC, fun D hD hfD hDC => ?_⟩
      have hle : lk C ≤ lk D := by
        rw [← hAC]
        exact hAmin D (Finset.mem_filter.2 ⟨hD.1, hD.2, hfD⟩)
      rcases lt_or_eq_of_le hle with hlt | heq
      · unfold P1OF.lexLt
        exact List.lex_lt.2 hlt
      · exfalso
        apply hDC
        apply hleast D hD hfD
        intro D' hD' hfD'
        rw [← heq, ← hAC]
        exact hAmin D' (Finset.mem_filter.2 ⟨hD'.1, hD'.2, hfD'⟩)
    -- step (5): the walls
    obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
    have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
      intro r v
      rw [bf_expand r (HXRF.lam Q v), bf_expand r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := U09b2Aux.lam_pair Q v i
      have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
        apply LD1Aux.lam_pair
      have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
        change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
        linarith
      rw [bf_comm (simpleRoot i), h1, h2']
      have hc : Q.chi.colour i = !χ.colour i := rfl
      rw [hc]
      unfold TWU.epsCol
      cases χ.colour i <;> simp <;> ring
    have hperpL : ∀ a, Cod a (code a) → ∀ r : B →₀ ℝ,
        (bf Q r (vec true (code a)) = 0 ↔ bf Q r (lamL χ a) = 0) := by
      intro a hc r
      have hx1 : (code a).1 = a.1 ∨ (code a).1 = -a.1 := by
        rw [cod_code hc]
        rcases hc with ⟨_, _, _, hx⟩ | ⟨i, _, ha', hx⟩ | ⟨j, _, ha', hx⟩
        · left; rw [hx]
        · right; rw [hx, ha']; simp
        · right; rw [hx, ha']; simp
      rw [vec_perp r]
      have hL : bf Q r (L true (code a).1) = 0 ↔ bf Q r (L true a.1) = 0 := by
        rcases hx1 with h | h
        · rw [h]
        · rw [h, L_neg true, bf_neg, neg_eq_zero]
      rw [hL, perp_L true r a.1, hlam r a.1, neg_eq_zero]
      rfl
    have hwall : ∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
        F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0 := by
      intro k hk
      obtain ⟨g, hgpos, hgo, _⟩ := wall hFC (Finset.mem_image_of_mem (code) hk)
      have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
          ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 :=
        ⟨g, hgpos, fun a ha hak => (hperpL a (hcodL a (hlC a ha)) g).1
          (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hk h))⟩
      have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
          ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
        Classical.epsilon_spec hex
      refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
      have hz : wallR cs (lamL χ) C k = 0 := by
        refine perp_full hFC hcC fun y hy => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
        by_cases hak : a = k
        · rw [hak]; exact h0
        · exact hspec.2 a ha hak
      exact F16.Glue.root_ne_zero cs hspec.1.1 hz
    have hwuniq : ∀ k ∈ C, ∀ v : B →₀ ℝ, v ∈ positiveRoots cs →
        (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M v (lamL χ a) = 0) → v = wallR cs (lamL χ) C k := by
      intro k hk v hv hvo
      obtain ⟨hwp, hwo, hwk⟩ := hwall k hk
      generalize hw : wallR cs (lamL χ) C k = w at hwp hwo hwk ⊢
      have hu : v - (F16.CoxeterMatrix.geometricForm M v (lamL χ k) / F16.CoxeterMatrix.geometricForm M w (lamL χ k)) • w
          = 0 := by
        refine perp_full hFC hcC fun y hy => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
        show F16.CoxeterMatrix.geometricForm M _ (lamL χ a) = 0
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases hak : a = k
        · rw [hak, div_mul_cancel₀ _ hwk, sub_self]
        · rw [hvo a ha hak, hwo a ha hak, mul_zero, sub_zero]
      generalize ht : F16.CoxeterMatrix.geometricForm M v (lamL χ k) / F16.CoxeterMatrix.geometricForm M w (lamL χ k) = t
        at hu
      have hvt : v = t • w := sub_eq_zero.1 hu
      have hn1 := F73.RootApi.form_root_self cs hv.1
      have hn2 := F73.RootApi.form_root_self cs hwp.1
      rw [hvt] at hn1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hn2, mul_one] at hn1
      rcases mul_self_eq_one_iff.1 hn1 with h | h
      · rw [hvt, h, one_smul]
      · exfalso
        rw [hvt, h, neg_one_smul] at hv
        exact not_both hwp hv
    have hdec : ∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
        x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k := by
      intro x hx
      obtain ⟨c, g, hcg, hxs⟩ := (key_lemma hm hFC hcC (Finset.image_subset_image hfC)
        (hMinT C hC hfC hMin)).2 x hx.1 (fun y hy => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
          exact (hperpL a (hcodL a (hlC a (hfC ha))) x).2 (hx.2 a ha))
      have hkf' : ∀ k ∈ C \ f, code k ∉ f.image (code) := by
        intro k hk h
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
        exact (Finset.mem_sdiff.1 hk).2 (hiC (hfC hb) (Finset.mem_sdiff.1 hk).1 hbe ▸ hb)
      have hgk : ∀ k ∈ C \ f, g (code k) = wallR cs (lamL χ) C k := by
        intro k hk
        obtain ⟨hkC, -⟩ := Finset.mem_sdiff.1 hk
        obtain ⟨-, hgp, hgo⟩ := hcg _ (Finset.mem_image_of_mem _ hkC) (hkf' k hk)
        refine hwuniq k hkC _ hgp fun a ha hak => ?_
        exact (hperpL a (hcodL a (hlC a ha)) _).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hkC h))
      have hS : (C.image (code)).filter (fun y => y ∉ f.image (code)) = (C \ f).image (code) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hy⟩
          exact ⟨k, ⟨hk, fun h => hy ⟨k, h, rfl⟩⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hkf⟩, rfl⟩
          refine ⟨⟨k, hk, rfl⟩, ?_⟩
          rintro ⟨b, hb, hbe⟩
          exact hkf (hiC (hfC hb) hk hbe ▸ hb)
      refine ⟨fun k => c (code k), fun k hk =>
        (hcg _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hk).1) (hkf' k hk)).1, ?_⟩
      rw [hxs, hS, Finset.sum_image (hiC.mono fun z hz => (Finset.mem_sdiff.1 hz).1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hgk k hk]
    have hsign : ∀ x ∈ PhiP cs χ f, ∀ a ∈ C, a ∉ f →
        0 ≤ bf Q x (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a) := by
      intro x hx a ha haf
      obtain ⟨c, hc, hxs⟩ := hdec x hx
      have hval : bf Q x (lamL χ a) = c a * bf Q (wallR cs (lamL χ) C a) (lamL χ a) := by
        rw [hxs, bf_sum, Finset.sum_eq_single_of_mem a (Finset.mem_sdiff.2 ⟨ha, haf⟩)]
        · rw [smul_bf]
        · intro b hb hba
          rw [smul_bf]
          have h0 : bf Q (wallR cs (lamL χ) C b) (lamL χ a) = 0 :=
            (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a ha (Ne.symm hba)
          rw [h0, mul_zero]
      rw [hval, mul_assoc]
      exact mul_nonneg (hc a (Finset.mem_sdiff.2 ⟨ha, haf⟩)) (mul_self_nonneg _)
    have hsub1 : (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) ⊆ PiF cs χ f := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.1 hk
      obtain ⟨hwp, hwo, hwk⟩ := hwall k hkC
      have hPhi : wallR cs (lamL χ) C k ∈ PhiP cs χ f :=
        ⟨hwp, fun a ha => hwo a (hfC ha) fun h => hkf (h ▸ ha)⟩
      refine ⟨hPhi, ?_⟩
      rintro ⟨s, c, hs, hc, hsum⟩
      have hzero : ∀ x ∈ s, c x ≠ 0 → False := by
        intro x hx hcx
        obtain ⟨hxP, hxr⟩ := hs (Finset.mem_coe.2 hx)
        apply hxr
        rw [Set.mem_singleton_iff]
        refine hwuniq k hkC x hxP.1 fun a ha hak => ?_
        by_cases haf : a ∈ f
        · exact hxP.2 a haf
        · have h1 : bf Q (wallR cs (lamL χ) C k) (lamL χ a) = 0 := hwo a ha hak
          have hsum0 : ∑ y ∈ s, c y * (bf Q y (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a)) = 0 := by
            have h2 : bf Q (∑ y ∈ s, c y • y) (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a) = 0 := by
              rw [← hsum, h1, zero_mul]
            rw [← h2, bf_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [smul_bf]
            ring
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
            mul_nonneg (hc y hy) (hsign y (hs (Finset.mem_coe.2 hy)).1 a ha haf)).1 hsum0 x hx
          rcases mul_eq_zero.1 hterm with h | h
          · exact absurd h hcx
          · rcases mul_eq_zero.1 h with h | h
            · exact h
            · exact absurd h (hwall a ha).2.2
      have hz : wallR cs (lamL χ) C k = 0 := by
        rw [hsum]
        refine Finset.sum_eq_zero fun x hx => ?_
        by_cases hcx : c x = 0
        · rw [hcx, zero_smul]
        · exact (hzero x hx hcx).elim
      exact F16.Glue.root_ne_zero cs hwp.1 hz
    have hsub2 : PiF cs χ f ⊆ (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) := by
      intro r hr
      by_contra hni
      obtain ⟨c, hc, hrs⟩ := hdec r hr.1
      have hwinj : Set.InjOn (wallR cs (lamL χ) C) ↑(C \ f) := by
        intro a ha b hb he
        by_contra hab
        exact (hwall a (Finset.mem_sdiff.1 ha).1).2.2
          (by rw [he]; exact (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a (Finset.mem_sdiff.1 ha).1 hab)
      apply hr.2
      refine ⟨(C \ f).image (wallR cs (lamL χ) C),
        fun v => ∑ k ∈ (C \ f).filter (fun k => wallR cs (lamL χ) C k = v), c k, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
        obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.1 hk
        refine ⟨⟨(hwall k hkC).1, fun a ha => (hwall k hkC).2.1 a (hfC ha) fun h => hkf (h ▸ ha)⟩, fun h => hni ?_⟩
        rw [Set.mem_singleton_iff] at h
        rw [← h]
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk)
      · intro v _
        exact Finset.sum_nonneg fun k hk => hc k (Finset.mem_filter.1 hk).1
      · rw [Finset.sum_image hwinj, hrs]
        refine Finset.sum_congr rfl fun k hk => ?_
        have h1 : ∑ k' ∈ (C \ f).filter (fun k' => wallR cs (lamL χ) C k' = wallR cs (lamL χ) C k), c k' = c k :=
          Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨hk, rfl⟩)
            fun b hb hbk => absurd (hwinj (Finset.mem_filter.1 hb).1 hk (Finset.mem_filter.1 hb).2) hbk
        beta_reduce
        rw [h1]
    exact ⟨hfirst, Set.Subset.antisymm hsub1 hsub2, hwall, hdec⟩

end ClusterGeometry

section Lift

open F18 HXRF DIMC

private theorem lift_agreement {B W : Type} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f C : Finset ((B →₀ ℝ) × ℕ)) (z z' : W) :
    pf χ f z ⊆ pf χ C z' ↔ f ⊆ C ∧ ∀ a ∈ f,
      CoxeterSystem.geometricRepresentation cs z' (lamL χ a) =
        CoxeterSystem.geometricRepresentation cs z (lamL χ a) := by
  classical
  constructor
  · intro h
    have key : ∀ a ∈ f, a ∈ C ∧ CoxeterSystem.geometricRepresentation cs z' (lamL χ a) =
        CoxeterSystem.geometricRepresentation cs z (lamL χ a) := by
      intro a ha
      have hv : (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) ∈ pf χ C z' := by
        apply h
        unfold pf
        exact P1FCP.mem_image_any.2 ⟨a, ha, rfl⟩
      unfold pf at hv
      obtain ⟨b, hb, he⟩ := P1FCP.mem_image_any.1 hv
      simp only [FussVtx.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      have hab : b = a := Prod.ext h1 h2
      subst hab
      exact ⟨hb, h3⟩
    exact ⟨fun a ha => (key a ha).1, fun a ha => (key a ha).2⟩
  · rintro ⟨hfC, hz⟩ v hv
    unfold pf at hv ⊢
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hv
    exact P1FCP.mem_image_any.2 ⟨a, hfC ha, by rw [hz a ha]⟩
private theorem unique_positive_sheet {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hi : IsIrreducible M) (χ : Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (u z : W)
    (hu : ∀ r ∈ PhiP cs χ f, CoxeterSystem.geometricRepresentation cs u r ∈ positiveRoots cs)
    (hz : ∀ r ∈ PhiP cs χ f, CoxeterSystem.geometricRepresentation cs z r ∈ positiveRoots cs)
    (agree : ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs u (lamL χ a) =
      CoxeterSystem.geometricRepresentation cs z (lamL χ a)) : u = z := by
  classical
  let Q := F18.CoxFactor.mk B M W cs χ hi
  let X : Set (B →₀ ℝ) := lamL χ '' (↑f : Set _)
  let v0 : Q.B →₀ ℝ := ∑ i, omegaV Q i
  have v0_pos {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) : 0 < bf Q r v0 := by
    classical
    unfold v0 bf
    rw [map_sum]
    have h (i : Q.B) : F16.CoxeterMatrix.geometricForm Q.M r (omegaV Q i) = r i := U09b2Aux.omega_pair Q i r
    simp only [h]
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hr.2 i)
    intro h0
    apply root_ne_zero Q.cs hr.1
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hr.2 i)).1 h0.symm i (Finset.mem_univ i)
  have fix_v0 {g : Q.G} (h : grp Q g v0 = v0) : g = 1 := by
    have hs (i : Q.B) : 0 < bf Q (simpleRoot i) v0 := v0_pos (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i)
    have hp := (F9.Glue.fix_iff_mem_parabolic Q.cs (fun i => (hs i).le) g).1 h
    have he : F9.wallIndices Q.M v0 = (∅ : Set Q.B) := by
      ext j
      change bf Q (simpleRoot j) v0 = 0 ↔ False
      exact ⟨fun h => (hs j).ne' h, False.elim⟩
    rw [he] at hp
    unfold F9.parabolic at hp
    rwa [Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hp
  have huz (x) (hx : x ∈ X) : grp Q u x = grp Q z x := by
    obtain ⟨a, ha, rfl⟩ := hx
    exact agree a ha
  have phi {r} (hr : r ∈ RP Q X) (hp : IsPosRoot Q r) : r ∈ PhiP cs χ f :=
    ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩
  have hg (x) (hx : x ∈ X) : grp Q (z⁻¹ * u) x = x := by
    rw [U09b2Aux.group_mul, huz x hx]
    exact geometricRepresentation_inv_apply_apply Q.cs z x
  have hinv (x) (hx : x ∈ X) : grp Q (z⁻¹ * u)⁻¹ x = x := by
    conv_lhs => rw [← hg x hx]
    exact geometricRepresentation_inv_apply_apply Q.cs _ x
  have hzg (r) : grp Q z (grp Q (z⁻¹ * u) r) = grp Q u r := by
    rw [← U09b2Aux.group_mul]
    simp
  have invariant (w : Q.G) (r v : Q.B →₀ ℝ) : bf Q (grp Q w r) (grp Q w v) = bf Q r v :=
    geometricForm_geometricRepresentation Q.cs w r v
  have pres (r) (hr : r ∈ RP Q X) (hp : IsPosRoot Q r) : grp Q (z⁻¹ * u) r ∈ RP Q X ∧ IsPosRoot Q (grp Q (z⁻¹ * u) r) := by
    have hm : grp Q (z⁻¹ * u) r ∈ RP Q X := by
      refine ⟨geometricRepresentation_mem_roots Q.cs _ hr.1, fun x hx => ?_⟩
      rw [← hg x hx, invariant]
      exact hr.2 x hx
    refine ⟨hm, (F73.RootApi.pos_or_neg_mem_positiveRoots cs hm.1).resolve_right fun hn => ?_⟩
    have hm' : -grp Q (z⁻¹ * u) r ∈ RP Q X := ⟨hn.1, fun x hx => by
      have := hm.2 x hx
      unfold bf at this ⊢
      rw [map_neg, LinearMap.neg_apply, this, neg_zero]⟩
    have h1 := (hz _ (phi hm' hn)).2
    change IsNonneg (grp Q z (-grp Q (z⁻¹ * u) r)) at h1
    rw [map_neg, hzg] at h1
    have h2 : IsPosRoot Q (grp Q u r) := hu r (phi hr hp)
    apply root_ne_zero Q.cs h2.1
    ext i
    change (grp Q u r) i = 0
    exact le_antisymm (neg_nonneg.mp (show 0 ≤ -((grp Q u r) i) from h1 i)) (h2.2 i)
  have hE := (DSYS.unitProof_DSYS.2.2.2.2 Q X 1 (z⁻¹ * u)⁻¹ hinv).1 v0 (fun a ha => ?_) (fun a ha => ?_)
  · -- `g` fixes the strictly dominant vector `v_0`, so it keeps all positive roots positive
    have hone := fix_v0 hE
    rw [inv_eq_one] at hone
    exact (inv_mul_eq_one.1 hone).symm
  · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
    exact (v0_pos hp).le
  · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
    have h := (pres a ha.1.1 hp).2
    have hb : bf Q a (grp Q (z⁻¹ * u)⁻¹ v0) = bf Q (grp Q (z⁻¹ * u) a) v0 := by
      rw [← LD3AAux.pair_inv, inv_inv]
    rw [hb]
    exact (v0_pos h).le

end Lift

open Classical in
private theorem shelling_data {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hi : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ m ρ) :
    (∀ N Cs zs, IsPaperList cs χ m ρ N Cs zs →
      P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
        ∑ i ∈ Finset.range N, Polynomial.X ^ (Tset cs χ m ρ (Cs i) (zs i)).card) ∧
    ∀ C, IsCl χ m C →
      (↑((C \ Dset χ m ρ C).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) =
        PiF cs χ (Dset χ m ρ C) ∧ Set.InjOn (wallR cs (lamL χ) C) (↑C : Set _) := by
  classical
  obtain ⟨extend, geom⟩ := face_geometry cs hi χ m hm ρ hρ
  have subset_cluster (C) : Dset χ m ρ C ⊆ C := by
    intro k hk
    exact (P1FCP.mem_filter_any.mp hk).1
  refine ⟨?_, ?_⟩
  swap
  · intro C hC
    obtain ⟨_, hw, hwalls, _⟩ := geom C (Dset χ m ρ C) hC (subset_cluster C) (subset_refl _)
    refine ⟨hw, ?_⟩
    intro a ha b hb e
    by_contra hab
    exact (hwalls a ha).2.2 (by rw [e]; exact (hwalls b hb).2.1 a ha hab)
  intro N Cs zs hL
  have hTC := fun i => P1FCP.Tset_sub cs χ m ρ (Cs i) (zs i)
  have h1 : ∀ i < N, ∀ f, Tset cs χ m ρ (Cs i) (zs i) ⊆ f → f ⊆ Cs i →
      pf χ f (zs i) ∈ cpfL cs χ m := by
    intro i hi f _ hf
    simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
    exact ⟨f, zs i, P1FCP.gammaP_sub χ m (hL.1 i hi).1 hf, rfl⟩
  have h2 : ∀ S ∈ cpfL cs χ m, ∃ i < N, ∃ f, Tset cs χ m ρ (Cs i) (zs i) ⊆ f ∧
      f ⊆ Cs i ∧ S = pf χ f (zs i) := by
    intro S hS
    simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists] at hS
    obtain ⟨f, z, hf, rfl⟩ := hS
    let candidates := (gammaP χ m).filter (fun C => IsCl χ m C ∧ f ⊆ C)
    let ranks (C : Finset ((B →₀ ℝ) × ℕ)) := (C.image ρ).sort (· ≤ ·)
    obtain ⟨C₀, hC₀, hf₀⟩ := extend f hf
    obtain ⟨C, hC, least⟩ := Finset.exists_min_image candidates ranks
      ⟨C₀, Finset.mem_filter.mpr ⟨hC₀.1, hC₀, hf₀⟩⟩
    obtain ⟨_, hCl, hfC⟩ := Finset.mem_filter.mp hC
    have hD : Dset χ m ρ C ⊆ f := by
      intro k hk
      by_contra hkf
      obtain ⟨_, C', hCl', hsub, earlier⟩ := P1FCP.mem_filter_any.mp hk
      have hf' : f ⊆ C' := by
        intro a ha
        apply hsub
        simp only [Finset.mem_erase]
        exact ⟨fun e => hkf (e ▸ ha), hfC ha⟩
      have hle := least C' (Finset.mem_filter.mpr ⟨hCl'.1, hCl', hf'⟩)
      exact (not_lt_of_ge hle) (List.lex_lt.mp earlier)
    obtain ⟨_, _, walls, _⟩ := geom C f hCl hfC hD
    let A := {w : W | ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs w (lamL χ a) =
      CoxeterSystem.geometricRepresentation cs z (lamL χ a)}
    obtain ⟨u, hu, hmin⟩ := Set.exists_min_image A cs.length (Set.toFinite _) ⟨z, fun _ _ => rfl⟩
    have hpos := shortest_positive cs χ hi f u
      (fun w hw => hmin w (fun a ha => (hw a ha).trans (hu a ha)))
    have hT : Tset cs χ m ρ C u ⊆ f := by
      intro k hk
      rcases (P1FCP.mem_Tset cs χ m ρ C u k).mp hk with hd | ⟨hkC, hn⟩
      · exact hD hd
      · by_contra hkf
        have hp := hpos _ ⟨(walls k hkC).1, fun a ha =>
          (walls k hkC).2.1 a (hfC ha) (fun e => hkf (e ▸ ha))⟩
        apply root_ne_zero cs hp.1
        ext j
        exact le_antisymm (by simpa using hn.2 j) (hp.2 j)
    obtain ⟨i, hiN, eC, ez⟩ := hL.2.1 C u hCl
    refine ⟨i, hiN, f, ?_⟩
    rw [eC, ez]
    exact ⟨hT, hfC, Finset.Subset.antisymm
      ((lift_agreement χ f f z u).2 ⟨subset_refl _, hu⟩)
      ((lift_agreement χ f f u z).2 ⟨subset_refl _, fun a ha => (hu a ha).symm⟩)⟩
  have positive (C z f) (hC : IsCl χ m C) (hT : Tset cs χ m ρ C z ⊆ f) (hf : f ⊆ C) :
      IsFirst χ m ρ C f ∧ ∀ r ∈ PhiP cs χ f,
        CoxeterSystem.geometricRepresentation cs z r ∈ positiveRoots cs := by
    have hD : Dset χ m ρ C ⊆ f := fun k hk => hT ((P1FCP.mem_Tset cs χ m ρ C z k).2 (Or.inl hk))
    obtain ⟨hfirst, _, hwall, hdec⟩ := geom C f hC hf hD
    refine ⟨hfirst, ?_⟩
    intro r hr
    obtain ⟨c, hc, he⟩ := hdec r hr
    refine ⟨geometricRepresentation_mem_roots cs z hr.1.1, ?_⟩
    intro b
    rw [he, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_nonneg
    intro k hk
    obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.mp hk
    have him := geometricRepresentation_mem_roots cs z (hwall k hkC).1.1
    have hp := (F73.RootApi.pos_or_neg_mem_positiveRoots cs him).resolve_right
      (fun hn => hkf (hT ((P1FCP.mem_Tset cs χ m ρ C z k).2 (Or.inr ⟨hkC, hn⟩))))
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc k hk) (hp.2 b)
  have h3 : ∀ i < N, ∀ j < N, ∀ f g, Tset cs χ m ρ (Cs i) (zs i) ⊆ f → f ⊆ Cs i →
      Tset cs χ m ρ (Cs j) (zs j) ⊆ g → g ⊆ Cs j → pf χ f (zs i) = pf χ g (zs j) → i = j ∧ f = g := by
    intro i hiN j hjN f g hTf hf hTg hg e
    obtain ⟨hfg, agree⟩ := (lift_agreement χ f g _ _).1 e.subset
    have hgf := ((lift_agreement χ g f _ _).1 e.symm.subset).1
    obtain rfl := Finset.Subset.antisymm hfg hgf
    obtain ⟨first_i, pos_i⟩ := positive _ _ _ (hL.1 i hiN) hTf hf
    obtain ⟨first_j, pos_j⟩ := positive _ _ _ (hL.1 j hjN) hTg hg
    have eC : Cs i = Cs j := by
      by_contra h
      exact lt_asymm (List.lex_lt.mp (first_i.2.2 _ first_j.1 hg (fun e => h e.symm)))
        (List.lex_lt.mp (first_j.2.2 _ first_i.1 hf h))
    have ez := unique_positive_sheet cs hi χ f (zs j) (zs i) pos_j pos_i agree
    exact ⟨hL.2.2.1 i hiN j hjN eC ez.symm, rfl⟩
  have hU : cpfL cs χ m = (Finset.range N).biUnion (fun i =>
      (((Cs i).powerset.filter (fun f => Tset cs χ m ρ (Cs i) (zs i) ⊆ f)).image (fun f => pf χ f (zs i)))) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hS
      obtain ⟨i, hi, f, hT, hf, rfl⟩ := h2 S hS
      exact ⟨i, hi, f, ⟨hf, hT⟩, rfl⟩
    · rintro ⟨i, hi, f, ⟨hf, hT⟩, rfl⟩
      exact h1 i hi f hT hf
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range N) (fun i =>
      (((Cs i).powerset.filter (fun f => Tset cs χ m ρ (Cs i) (zs i) ⊆ f)).image (fun f => pf χ f (zs i)))) := by
    intro i hi j hj hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hSi hSj
    obtain ⟨f, ⟨hf, hT⟩, rfl⟩ := hSi
    obtain ⟨g, ⟨hg, hTg⟩, he⟩ := hSj
    exact hij (h3 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) f g hT hf hTg hg he.symm).1
  have hXX : (Polynomial.X : Polynomial ℤ) + (1 - Polynomial.X) = 1 := by ring
  have hinner : ∀ i < N, ∑ f ∈ (Cs i).powerset.filter (fun f => Tset cs χ m ρ (Cs i) (zs i) ⊆ f),
      (Polynomial.X : Polynomial ℤ) ^ f.card * (1 - Polynomial.X) ^ (Fintype.card B - f.card) =
      Polynomial.X ^ (Tset cs χ m ρ (Cs i) (zs i)).card := by
    intro i hi
    have hTC' := hTC i
    have hcard : (Cs i).card = Fintype.card B := (hL.1 i hi).2
    generalize Tset cs χ m ρ (Cs i) (zs i) = T at hTC' ⊢
    generalize Cs i = C at hTC' hcard ⊢
    have hset : C.powerset.filter (fun f => T ⊆ f) = (C \ T).powerset.image (fun t => T ∪ t) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hf, hT⟩
        exact ⟨f \ T, Finset.sdiff_subset_sdiff hf (Finset.Subset.refl T), Finset.union_sdiff_of_subset hT⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Finset.union_subset hTC' (fun x hx => (Finset.mem_sdiff.1 (ht hx)).1), Finset.subset_union_left⟩
    have hinj : Set.InjOn (fun t => T ∪ t) ↑((C \ T).powerset) := by
      intro s hs t ht he
      have hs1 : s ⊆ C \ T := Finset.mem_powerset.1 hs
      have ht1 : t ⊆ C \ T := Finset.mem_powerset.1 ht
      have hs' : Disjoint T s := Finset.disjoint_of_subset_right hs1 Finset.disjoint_sdiff
      have ht' : Disjoint T t := Finset.disjoint_of_subset_right ht1 Finset.disjoint_sdiff
      have h := congrArg (fun u => u \ T) he
      simp only at h
      rwa [Finset.union_sdiff_cancel_left hs', Finset.union_sdiff_cancel_left ht'] at h
    rw [hset, Finset.sum_image hinj]
    have hsd := Finset.card_sdiff_add_card_eq_card hTC'
    have hprod := Finset.prod_add (fun _ => (Polynomial.X : Polynomial ℤ)) (fun _ => 1 - Polynomial.X) (C \ T)
    simp only [hXX, Finset.prod_const_one, Finset.prod_const] at hprod
    calc ∑ t ∈ (C \ T).powerset,
          (Polynomial.X : Polynomial ℤ) ^ (T ∪ t).card * (1 - Polynomial.X) ^ (Fintype.card B - (T ∪ t).card)
        = ∑ t ∈ (C \ T).powerset,
          Polynomial.X ^ T.card * (Polynomial.X ^ t.card * (1 - Polynomial.X) ^ ((C \ T) \ t).card) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht1 : t ⊆ C \ T := Finset.mem_powerset.1 ht
          have hdis : Disjoint T t := Finset.disjoint_of_subset_right ht1 Finset.disjoint_sdiff
          have hu := Finset.card_union_of_disjoint hdis
          have h2 := Finset.card_sdiff_add_card_eq_card ht1
          have he : Fintype.card B - (T.card + t.card) = ((C \ T) \ t).card := by omega
          rw [hu, pow_add, mul_assoc, he]
      _ = Polynomial.X ^ T.card := by rw [← Finset.mul_sum, ← hprod, mul_one]
  have h4 : P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
      ∑ i ∈ Finset.range N, Polynomial.X ^ (Tset cs χ m ρ (Cs i) (zs i)).card := by
    unfold P1OD3.hX
    rw [hU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_image]
    · simp only [P1FCP.pf_card]
      exact hinner i (Finset.mem_range.1 hi)
    · intro f hf g hg he
      exact Finset.Subset.antisymm ((P1FCP.pf_sub_iff χ f g (zs i)).1 he.subset)
        ((P1FCP.pf_sub_iff χ g f (zs i)).1 he.symm.subset)
  exact h4

end HXP1C52PDAux

namespace HXP1C52PDAux

open F1 F16 FUSS P1OF P1T51B

section PosListing

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)

/-- A listing of the facets of the positive part in the order of Theorem 4.2 exists. -/
theorem poslisting_exists (hm : 1 ≤ m) (hρ : IsLabOrd cs (swapC χ) m ρ) :
    ∃ N Cs ws, IsPosList cs χ m ρ N Cs ws := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let K := (gammaP χ m).filter (fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs)
  let P := K ×ˢ (Finset.univ : Finset W)
  let rank := Fintype.equivFin W
  let code (p : ↥P) := cs.length (p.val.2 * χ.prod false) :: (rank p.val.2).val ::
    ((p.val.1.image (H χ m)).image ρ).sort (· ≤ ·)
  have memK (p : ↥P) : IsCl χ m p.val.1 ∧ ∀ a ∈ p.val.1, a.1 ∈ positiveRoots cs :=
    (Finset.mem_filter.mp (Finset.mem_product.mp p.property).1).2
  have labs (p : ↥P) : p.val.1 ⊆ labelsM cs m := HXP1T51BAux.P1MIN3.cl_sub_labels (memK p).1
  have hlabs (p : ↥P) : p.val.1.image (H χ m) ∈ (labelsM cs m).powerset := by
    have hc : IsCl (swapC χ) m (p.val.1.image (H χ m)) :=
      (HXP1T51BAux.halfStep_cluster_iff χ hm (labs p)).2 (memK p).1
    exact Finset.mem_powerset.mpr (HXP1T51BAux.P1MIN3.cl_sub_labels hc)
  have hinj : Function.Injective code := by
    intro p q he
    obtain ⟨_, es⟩ := List.cons.inj he
    obtain ⟨ew, ec⟩ := List.cons.inj es
    apply Subtype.ext
    apply Prod.ext
    · have hH : p.val.1.image (H χ m) = q.val.1.image (H χ m) := by
        apply Finset.image_injOn_powerset_of_injOn hρ.1 (hlabs p) (hlabs q)
        simpa using congrArg List.toFinset ec
      exact Finset.image_injOn_powerset_of_injOn (HXP1T51BAux.halfStep_injOn χ hm)
        (Finset.mem_powerset.mpr (labs p)) (Finset.mem_powerset.mpr (labs q)) hH
    · exact rank.injective (Fin.ext ew)
  let _ : LinearOrder ↥P := LinearOrder.lift' code hinj
  let N := (Finset.univ : Finset ↥P).card
  let seq := (Finset.univ : Finset ↥P).orderEmbOfFin (k := N) rfl
  let pair (i : ℕ) := if h : i < N then (seq ⟨i, h⟩).val else (∅, 1)
  have get (i : ℕ) (hi : i < N) : pair i = (seq ⟨i, hi⟩).val := by simp [pair, hi]
  refine ⟨N, fun i => (pair i).1, fun i => (pair i).2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change IsCl χ m (pair i).1 ∧ ∀ a ∈ (pair i).1, a.1 ∈ positiveRoots cs
    rw [get i hi]
    exact memK _
  · intro C z hC hp
    have hp : (C,z) ∈ P := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hC.1, hC, hp⟩, Finset.mem_univ _⟩
    have hp' : (⟨(C,z),hp⟩ : ↥P) ∈ Set.range seq := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_univ _
    obtain ⟨i, ei⟩ := hp'
    exact ⟨i, i.isLt, congrArg Prod.fst ((get i i.isLt).trans (congrArg Subtype.val ei)),
      congrArg Prod.snd ((get i i.isLt).trans (congrArg Subtype.val ei))⟩
  · intro i hi j hj eC ez
    change (pair i).1 = (pair j).1 at eC
    change (pair i).2 = (pair j).2 at ez
    rw [get i hi, get j hj] at eC ez
    exact congrArg Fin.val (seq.injective (Subtype.ext (Prod.ext eC ez)))
  · intro i j hij hj
    have hi := hij.trans hj
    dsimp only
    rw [get i hi, get j hj]
    have lt : code (seq ⟨i, hi⟩) < code (seq ⟨j, hj⟩) :=
      seq.strictMono (show (⟨i, hi⟩ : Fin N) < ⟨j, hj⟩ from hij)
    have lex : List.Lex (· < ·) (code (seq ⟨i, hi⟩)) (code (seq ⟨j, hj⟩)) := List.lex_lt.mpr lt
    have first {a b : ℕ} {s t : List ℕ} (h : List.Lex (· < ·) (a :: s) (b :: t)) :
        a ≤ b := by cases h with | rel h => exact h.le | cons _ => rfl
    refine ⟨first lex, fun ez => ?_⟩
    dsimp only [code] at lex
    rw [ez] at lex
    have := List.lex_cons_iff.mp (List.lex_cons_iff.mp lex)
    unfold lexLt
    convert this using 3
    all_goals (ext x; simp only [Finset.mem_image])

open Classical in
theorem possum_listing [Fintype W] {N Cs ws}
    (hL : IsPosList cs χ m ρ N Cs ws) (F : Finset ((B →₀ ℝ) × ℕ) → W → Polynomial ℤ) :
    ∑ i ∈ Finset.range N, F (Cs i) (ws i) =
      ∑ C ∈ (gammaP χ m).filter (fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs), ∑ z : W, F C z := by
  classical
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun i _ => (Cs i, ws i))
  · intro i hi
    have hC := hL.1 i (Finset.mem_range.mp hi)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hC.1.1, hC⟩, Finset.mem_univ _⟩
  · intro i hi j hj he
    exact hL.2.2.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro ⟨C, z⟩ hp
    have hK := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    obtain ⟨i, hi, eC, ez⟩ := hL.2.1 C z hK.1 hK.2
    exact ⟨i, Finset.mem_range.mpr hi, Prod.ext eC ez⟩
  · intros
    rfl

end PosListing

/-- The restriction face of the `i`-th facet of a positive listing is `[T^+, w]`, `T^+ = H^{-1}(T'(HC, w c_K))`: -/
theorem tplus_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ)
    {N : ℕ} {Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)} {ws : ℕ → W} (hL : IsPosList cs χ m ρ N Cs ws)
    {i : ℕ} (hi : i < N) :
    ∃ R0 : Finset ((B →₀ ℝ) × ℕ), R0 ⊆ Cs i ∧
      R0.card = (Tset cs (swapC χ) m ρ ((Cs i).image (H χ m)) (ws i * χ.prod false)).card ∧
      ∀ S, S ⊆ pf χ (Cs i) (ws i) →
        ((S ∈ cpfPos cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (ws j)) ↔ pf χ R0 (ws i) ⊆ S) := by
  classical
  obtain ⟨hC, hp⟩ := hL.1 i hi
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  let h := P1T51B.H χ m
  let C' := (Cs i).image h
  let T := P1OF.Tset cs (P1T51B.swapC χ) m ρ C' (ws i * χ.prod false)
  let R := (Cs i).filter fun a => h a ∈ T
  have hc' : P1OF.IsCl (P1T51B.swapC χ) m C' :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hTC : T ⊆ C' := P1FCP.Tset_sub cs _ _ _ _ _
  have hRC : R ⊆ Cs i := Finset.filter_subset _ _
  have pull (f : Finset ((B →₀ ℝ) × ℕ)) (hf : f ⊆ Cs i) :
      R ⊆ f ↔ T ⊆ f.image h := by
    constructor
    · intro hs x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hTC hx)
      exact Finset.mem_image_of_mem h (hs (Finset.mem_filter.2 ⟨ha, hx⟩))
    · intro hs a ha
      obtain ⟨haC, haT⟩ := Finset.mem_filter.1 ha
      obtain ⟨b, hb, eq⟩ := Finset.mem_image.1 (hs haT)
      exact HXP1T51BAux.halfStep_injOn χ hm (hCL (hf hb)) (hCL haC) eq ▸ hb
  have himg : R.image h = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 ha).2
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hTC hx)
      exact Finset.mem_image_of_mem h (Finset.mem_filter.2 ⟨ha, hx⟩)
  have hcard : R.card = T.card := by
    rw [← himg, Finset.card_image_of_injOn]
    intro a ha b hb e
    exact HXP1T51BAux.halfStep_injOn χ hm (hCL (hRC ha)) (hCL (hRC hb)) e
  refine ⟨R, hRC, hcard, ?_⟩
  intro S hS
  obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ (Cs i) (ws i) S hS
  have hmem := (HXP1T51BAux.mem_cpfPos_iff χ (m := m)).2
    ⟨f, ws i, P1FCP.gammaP_sub χ m hC.1 hf, fun a ha => hp a (hf ha), rfl⟩
  have hnew : (∀ j < i, ¬ P1OF.pf χ f (ws i) ⊆ P1OF.pf χ (Cs j) (ws j)) ↔ T ⊆ f.image h :=
    (HXP1T51BAux.positive_new_iff χ hirr hm hρ hL hi hf).trans
      (HXP1T51BAux.restriction_criterion (P1T51B.swapC χ) hirr hm hρ hc'
        (Finset.image_subset_image hf) (ws i * χ.prod false))
  constructor
  · rintro ⟨_, hn⟩
    exact (P1FCP.pf_sub_iff χ _ _ _).2 ((pull f hf).2 (hnew.1 hn))
  · intro hs
    exact ⟨hmem, hnew.2 ((pull f hf).1 ((P1FCP.pf_sub_iff χ _ _ _).1 hs))⟩

end HXP1C52PDAux

set_option maxHeartbeats 1600000 in
theorem P1C52PD.unitProof_P1C52PD : P1C52PD.UNIT_P1C52PD := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨N, Cs, ws, hL⟩ := HXP1C52PDAux.poslisting_exists cs χ m ρ hm hρ
  obtain ⟨R, hRint, _, hh⟩ := P1C53NP.unitProof_P1C53NP B W M cs hirr χ m hm ρ hρ N Cs ws hL
  have hRcard : ∀ i < N, (R i).card =
      (P1OF.Tset cs (P1T51B.swapC χ) m ρ ((Cs i).image (P1T51B.H χ m)) (ws i * χ.prod false)).card := by
    intro i hi
    obtain ⟨R0, hR0C, hR0card, hR0⟩ := HXP1C52PDAux.tplus_new cs hirr χ hm hρ hL hi
    obtain ⟨hRsub, hRiff⟩ := hRint i hi
    have hR0sub : P1OF.pf χ R0 (ws i) ⊆ P1OF.pf χ (Cs i) (ws i) := (P1FCP.pf_sub_iff χ _ _ _).2 hR0C
    have e1 : R i ⊆ P1OF.pf χ R0 (ws i) := (hRiff _ hR0sub).1 ((hR0 _ hR0sub).2 le_rfl)
    have e2 : P1OF.pf χ R0 (ws i) ⊆ R i := (hR0 _ hRsub).1 ((hRiff _ hRsub).2 le_rfl)
    rw [le_antisymm e1 e2, P1FCP.pf_card, hR0card]
  rw [hh, Finset.sum_congr rfl (fun i hi => by rw [hRcard i (Finset.mem_range.mp hi)])]
  rw [HXP1C52PDAux.possum_listing cs χ m ρ hL
    (fun C w => (Polynomial.X : Polynomial ℤ) ^
      (P1OF.Tset cs (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)) (w * χ.prod false)).card)]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨hCl, _⟩ := (Finset.mem_filter.mp hC).2
  have hc' : P1OF.IsCl (P1T51B.swapC χ) m (C.image (P1T51B.H χ m)) :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm (HXP1T51BAux.P1MIN3.cl_sub_labels hCl)).2 hCl
  obtain ⟨_, walls⟩ := HXP1C52PDAux.shelling_data cs hirr (P1T51B.swapC χ) m hm ρ hρ
  obtain ⟨hw, hinj⟩ := walls _ hc'
  rw [show (∑ w : W, (Polynomial.X : Polynomial ℤ) ^
      (P1OF.Tset cs (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)) (w * χ.prod false)).card) =
      ∑ z : W, (Polynomial.X : Polynomial ℤ) ^
      (P1OF.Tset cs (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)) z).card from
    Fintype.sum_equiv (Equiv.mulRight (χ.prod false)) _ _ (fun _ => rfl)]
  rw [← HXP1C52PDAux.descent_sum cs (P1T51B.swapC χ) hirr
    (P1OF.Dset (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [HXP1C52PDAux.restriction_card cs (P1T51B.swapC χ) m ρ _ z hw hinj, pow_add]
