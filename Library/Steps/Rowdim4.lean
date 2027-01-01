/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L85rotcm
public import Library.Steps.Sign1fan
public import Library.Steps.Rotcm
public import Library.StepsL3s.Shend
public import Library.Steps.Rowbase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace UniA

open F1 F16 F74 L85ROT

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- a complex that is Cohen-Macaulay over `ℤ`, with at most two points in each face, is pure and shellable

Source. The remark for small dimension in Question 13.4 of "Cluster parking functions and the doubled cluster fan".

Hand proof. Let `K` be Cohen-Macaulay over `Z` with at most two vertices in each face. If no face has two vertices, then `K` is a set of points (or only the empty face), and any order of the points is a
shelling. If there is an edge, then the link of the empty face is `K`, its dimension is 1, and the Cohen-Macaulay property gives reduced `H_0(K) = 0`. So the graph is connected: otherwise let `S` be the
vertices joined to `u` and `v` a vertex outside `S`; the sum of the coefficients on `S` is zero on each boundary of an edge, but it is `-1` on the cycle `v - u`. In a graph of pure dimension 1 that is connected,
order the edges so that each new edge meets the earlier ones. This is a shelling.

Fidelity. The statement is for every abstract finite complex, not only for the orbit complexes of the question. "Dimension at most 1" is written as "at most two vertices in each face". -/
def CMTWO : Prop := ∀ (V : Type) [LinearOrder V] (K : Finset (Finset V)), IsCM K → (∀ s ∈ K, s.card ≤ 2) → SHL.Shellable K

/-- every rotation row with at most two atoms in each face is shellable, for every type, colouring, `j` and `u` -/
def RANK2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (j : ℕ) (u : W),
    (∀ s ∈ rotRow cs χ j u, s.card ≤ 2) → SHL.Shellable (rotRow cs χ j u)

/-- a rotation row whose fixed space `fixIn ⊤ (sigR cs χ j u)` (the fixed space of `exp(2 pi i j/(h+2)) u`, as a real space) has real dimension at most 5
is shellable. No type and no table: -/
def DIM4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (j : ℕ) (u : W),
    Module.finrank ℝ (fixIn ⊤ (sigR cs χ j u)) ≤ 5 → SHL.Shellable (rotRow cs χ j u)

def UNIT_ROWDIM4 : Prop := CMTWO ∧ RANK2 ∧ DIM4

end UniA

namespace UniA

open F1 F16 F18 F74 L85ROT Relation

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Graph
variable {V : Type} [LinearOrder V]

open Classical in
/-- in the boundary of an edge the two ends have opposite signs -/
theorem edge_sum {a b : V} (hab : a < b) (S : Set V) (h : a ∈ S ↔ b ∈ S) :
    (∑ v ∈ ({a, b} : Finset V), if (∃ w ∈ S, ({a, b} : Finset V).erase v = {w}) then sign ({a, b} : Finset V) v else 0) = 0 := by
  classical
  have hne : a ≠ b := hab.ne
  have ea : ({a, b} : Finset V).erase a = {b} := by
    rw [Finset.erase_insert]; simpa using hne
  have eb : ({a, b} : Finset V).erase b = {a} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simpa using hne.symm
  have sa : sign ({a, b} : Finset V) a = 1 := by
    have : ({a, b} : Finset V).filter (fun u => u < a) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, h'⟩
      · exact lt_irrefl _ h'
      · exact lt_asymm h' hab
    simp [sign, this]
  have sb : sign ({a, b} : Finset V) b = -1 := by
    have : ({a, b} : Finset V).filter (fun u => u < b) = {a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h'⟩
        · rfl
        · exact absurd h' (lt_irrefl _)
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩
    simp [sign, this]
  rw [Finset.sum_pair hne, ea, eb, sa, sb]
  have h1 : (∃ w ∈ S, ({b} : Finset V) = {w}) ↔ b ∈ S := by simp [Finset.singleton_inj]
  have h2 : (∃ w ∈ S, ({a} : Finset V) = {w}) ↔ a ∈ S := by simp [Finset.singleton_inj]
  by_cases hb : b ∈ S
  · rw [ite_eq_left (h1.mpr hb), ite_eq_left (h2.mpr (h.mpr hb))]; norm_num
  · rw [ite_eq_right (fun h' => hb (h1.mp h')), ite_eq_right (fun h' => hb (h.mp (h2.mp h')))]; norm_num

/-- **reduced `H_0 = 0` gives a connected graph** -/
theorem connected_of_h0 {K : Finset (Finset V)} (hK : IsComplex K) (h0 : Subsingleton (homology K 0)) (u v : V) (hu : {u} ∈ K) (hv : {v} ∈ K) :
    ReflTransGen (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ K) u v := by
  classical
  by_contra hno
  set r : V → V → Prop := fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ K with hr
  let S : Set V := {w | ReflTransGen r u w}
  have hSu : u ∈ S := ReflTransGen.refl
  have hSv : v ∉ S := hno
  have huv : u ≠ v := fun h => hSv (h ▸ hSu)
  have hclosed : ∀ x y, r x y → (x ∈ S ↔ y ∈ S) := fun x y hxy => ⟨fun h => ReflTransGen.tail h hxy, fun h => ReflTransGen.tail h ⟨hxy.1.symm, by rw [Finset.pair_comm]; exact hxy.2⟩⟩
  have fu : ({u} : Finset V) ∈ faces K 0 := Finset.mem_filter.mpr ⟨hu, by simp⟩
  have fv : ({v} : Finset V) ∈ faces K 0 := Finset.mem_filter.mpr ⟨hv, by simp⟩
  let x : Chains K 0 := Pi.single ⟨{v}, fv⟩ 1 - Pi.single ⟨{u}, fu⟩ 1
  have hx : x ∈ LinearMap.ker (bd K 0 (0 - 1)) := by
    rw [LinearMap.mem_ker]
    funext t
    have ht : (t : Finset V) = ∅ := by
      have := (Finset.mem_filter.mp t.2).2
      exact Finset.card_eq_zero.mp (by omega)
    have key : ∀ w (fw : ({w} : Finset V) ∈ faces K 0), bdMatrix K 0 (0 - 1) t ⟨{w}, fw⟩ = 1 := fun w fw => by
      simp [bdMatrix, ht, sign, Finset.filter_singleton]
    show ((bdMatrix K 0 (0 - 1)).mulVecLin x) t = 0
    rw [show x = Pi.single ⟨{v}, fv⟩ 1 - Pi.single ⟨{u}, fu⟩ 1 from rfl, map_sub]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply]
    rw [key, key]; norm_num
  have h1 : (Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker (bd K 0 (0 - 1))) : homology K 0) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
  obtain ⟨c, hc⟩ := h1
  replace hc : bd K (0 + 1) 0 c = x := hc
  let f : Chains K 0 → ℤ := fun y => ∑ t : faces K 0, if (∃ w ∈ S, (t : Finset V) = {w}) then y t else 0
  have hfx : f x = -1 := by
    have e : ∀ w (fw : ({w} : Finset V) ∈ faces K 0), f (Pi.single ⟨{w}, fw⟩ 1) = if w ∈ S then 1 else 0 := fun w fw => by
      show (∑ t : faces K 0, _) = _
      rw [Finset.sum_eq_single ⟨{w}, fw⟩]
      · simp [Finset.singleton_inj]
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs : f x = f (Pi.single ⟨{v}, fv⟩ 1) - f (Pi.single ⟨{u}, fu⟩ 1) := by
      show (∑ t : faces K 0, _) = (∑ t : faces K 0, _) - (∑ t : faces K 0, _)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp [x]
    rw [hs, e, e, ite_eq_right hSv, ite_eq_left hSu]; norm_num
  have hf0 : f (bd K (0 + 1) 0 c) = 0 := by
    show (∑ t : faces K 0, if (∃ w ∈ S, (t : Finset V) = {w}) then ((bdMatrix K (0 + 1) 0).mulVecLin c) t else 0) = 0
    have e1 : ∀ t : faces K 0, (if (∃ w ∈ S, (t : Finset V) = {w}) then ((bdMatrix K (0 + 1) 0).mulVecLin c) t else 0) =
        ∑ s : faces K (0 + 1), (if (∃ w ∈ S, (t : Finset V) = {w}) then bdMatrix K (0 + 1) 0 t s else 0) * c s := fun t => by
      split_ifs
      · rfl
      · simp
    rw [Finset.sum_congr rfl fun t _ => e1 t, Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.sum_mul]
    have hs2 : (s : Finset V).card = 2 := by have := (Finset.mem_filter.mp s.2).2; omega
    have hsK : (s : Finset V) ∈ K := (Finset.mem_filter.mp s.2).1
    obtain ⟨a, b, hab, hsab⟩ : ∃ a b, a < b ∧ (s : Finset V) = {a, b} := by
      obtain ⟨a, b, hne, h⟩ := Finset.card_eq_two.mp hs2
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact ⟨a, b, h', h⟩
      · exact ⟨b, a, h', by rw [h, Finset.pair_comm]⟩
    have hz := edge_sum hab S (hclosed a b ⟨hab.ne, hsab ▸ hsK⟩)
    have : (∑ t : faces K 0, if (∃ w ∈ S, (t : Finset V) = {w}) then bdMatrix K (0 + 1) 0 t s else 0) = 0 := by
      rw [← hsab] at hz
      refine Eq.trans ?_ hz
      simp only [bdMatrix]
      have e2 : ∀ t : faces K 0, (if (∃ w ∈ S, (t : Finset V) = {w}) then ∑ v ∈ (s : Finset V), (if (s : Finset V).erase v = (t : Finset V) then sign (s : Finset V) v else 0) else 0) =
          ∑ v ∈ (s : Finset V), if (s : Finset V).erase v = (t : Finset V) then (if (∃ w ∈ S, (s : Finset V).erase v = {w}) then sign (s : Finset V) v else 0) else 0 := fun t => by
        by_cases ht : ∃ w ∈ S, (t : Finset V) = {w}
        · rw [ite_eq_left ht]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases he : (s : Finset V).erase v = t
          · rw [ite_eq_left he, ite_eq_left he, ite_eq_left (by rw [he]; exact ht)]
          · rw [ite_eq_right he, ite_eq_right he]
        · rw [ite_eq_right ht]
          refine (Finset.sum_eq_zero fun v _ => ?_).symm
          by_cases he : (s : Finset V).erase v = t
          · rw [ite_eq_left he, ite_eq_right (by rw [he]; exact ht)]
          · rw [ite_eq_right he]
      rw [Finset.sum_congr rfl fun t _ => e2 t, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv' => ?_
      have hm : (s : Finset V).erase v ∈ faces K 0 := Finset.mem_filter.mpr ⟨hK.2 _ hsK _ (Finset.erase_subset _ _), by rw [Finset.card_erase_of_mem hv', hs2]; norm_num⟩
      rw [Finset.sum_eq_single ⟨_, hm⟩]
      · rw [ite_eq_left rfl]
      · intro t _ ht; exact ite_eq_right fun h => ht (Subtype.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, zero_mul]
  rw [hc, hfx] at hf0
  norm_num at hf0

/-- a complex whose faces have at most one point is pure and shellable: its points, in any order -/
theorem points_shellable {K : Finset (Finset V)} (h0 : ∅ ∈ K) (h1 : ∀ s ∈ K, s.card ≤ 1) : SHL.Shellable K := by
  classical
  let P := K.filter fun s => s.card = 1
  have hP : ∀ s, s ∈ P ↔ s ∈ K ∧ s.card = 1 := fun s => Finset.mem_filter
  rcases P.eq_empty_or_nonempty with he | hne
  · have hall : ∀ s, s ∈ K ↔ s = ∅ := fun s => by
      refine ⟨fun hs => ?_, fun hs => hs ▸ h0⟩
      by_contra hs'
      have h : s ∈ P := (hP s).mpr ⟨hs, le_antisymm (h1 s hs) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs'))⟩
      rw [he] at h; exact absurd h (Finset.notMem_empty _)
    have hK : K = {∅} := by ext s; rw [hall, Finset.mem_singleton]
    refine ⟨1, fun _ => ∅, one_pos, fun s => ?_, fun i _ => ?_, fun i j hij hj => by omega⟩
    · rw [hall]; exact ⟨fun h => ⟨0, one_pos, h.subset⟩, fun ⟨_, _, h⟩ => Finset.subset_empty.mp h⟩
    · simp [dim, hK]
  · have hdim : dim K = 0 := by
      have h : K.sup Finset.card = 1 := by
        obtain ⟨s, hs⟩ := hne
        obtain ⟨hs, hc⟩ := (hP s).mp hs
        exact le_antisymm (Finset.sup_le h1) (hc ▸ Finset.le_sup (f := Finset.card) hs)
      unfold dim; rw [h]; norm_num
    let e := P.equivFin
    let F : ℕ → Finset V := fun i => if h : i < P.card then (e.symm ⟨i, h⟩ : Finset V) else ∅
    have hF : ∀ i (h : i < P.card), F i = (e.symm ⟨i, h⟩ : Finset V) := fun i h => dite_eq_left h
    have hFP : ∀ i < P.card, F i ∈ P := fun i h => by rw [hF i h]; exact (e.symm ⟨i, h⟩).2
    refine ⟨P.card, F, Finset.card_pos.mpr hne, fun s => ⟨fun hs => ?_, ?_⟩, fun i hi => ?_, fun i j hij hj => ?_⟩
    · rcases s.eq_empty_or_nonempty with rfl | hs'
      · exact ⟨0, Finset.card_pos.mpr hne, Finset.empty_subset _⟩
      · have hsP : s ∈ P := (hP s).mpr ⟨hs, le_antisymm (h1 s hs) (Finset.card_pos.mpr hs')⟩
        refine ⟨(e ⟨s, hsP⟩).val, (e ⟨s, hsP⟩).2, ?_⟩
        rw [hF _ (e ⟨s, hsP⟩).2]; simp
    · rintro ⟨i, hi, hsi⟩
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · exact h0
      · have hc := ((hP _).mp (hFP i hi)).2
        rw [Finset.eq_of_subset_of_card_le hsi (by rw [hc]; exact Finset.card_pos.mpr hs')]
        exact ((hP _).mp (hFP i hi)).1
    · rw [((hP _).mp (hFP i hi)).2, hdim]; norm_num
    · have hi := hij.trans hj
      have hne' : F i ≠ F j := fun h => by
        rw [hF i hi, hF j hj] at h
        have h' := congrArg Fin.val (e.symm.injective (Subtype.ext h))
        exact hij.ne h'
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((hP _).mp (hFP i hi)).2
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp ((hP _).mp (hFP j hj)).2
      have hab : a ≠ b := fun h => hne' (by rw [ha, hb, h])
      refine ⟨hne', i, hij, Finset.inter_subset_left, b, by rw [hb]; exact Finset.mem_singleton_self b, ?_⟩
      rw [ha, hb]
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨rfl, h⟩; exact absurd h hab
      · rintro ⟨h, h'⟩; exact absurd h' h

/-- **a Cohen-Macaulay complex with at most two vertices in each face is shellable** -/
theorem shellable_of_cm_two {K : Finset (Finset V)} (hK : IsCM K) (h2 : ∀ s ∈ K, s.card ≤ 2) : SHL.Shellable K := by
  classical
  by_cases h1 : ∀ s ∈ K, s.card ≤ 1
  · exact points_shellable hK.1.1 h1
  push Not at h1
  obtain ⟨s, hs, hs1⟩ := h1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (le_antisymm (h2 s hs) hs1)
  have ha : ({a} : Finset V) ∈ K := hK.1.2 _ hs _ (by simp)
  have hb : ({b} : Finset V) ∈ K := hK.1.2 _ hs _ (by simp)
  have hd : (0 : ℤ) < dim K := by
    have : (2 : ℕ) ≤ K.sup Finset.card := le_trans (Finset.card_pair hab).ge (Finset.le_sup (f := Finset.card) hs)
    unfold dim; omega
  have h := hK.2 ∅ hK.1.1 0
  rw [F1.Sphere.link_empty] at h
  exact (RowBase.connected_graph hK.1 h2 ⟨a, b, hab, ha, hb⟩ fun u v hu hv => connected_of_h0 hK.1 (h hd) u v hu hv).1

end Graph

theorem rank2_of (hXI : F74.XI) (hU1 : F74.U1E) : RANK2 := by
  intro B W _ _ M _ _ cs hM χ j u h2
  exact shellable_of_cm_two (unitProof_L85ROTCM hXI hU1 B W M cs hM χ j u).1 h2

section Dim
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem two_of_dim (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (hXI : XIAt cs χ ω k) (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r)
    (hFZ : FZLIAt χ) (hR : XiRotAt cs χ ω k) (j : ℕ) (u : W) (h5 : Module.finrank ℝ (fixIn ⊤ (sigR cs χ j u)) ≤ 5) :
    ∀ s ∈ rotRow cs χ j u, s.card ≤ 2 := by
  classical
  obtain ⟨π, hπ, hFan, -, hind⟩ := trace_rot cs χ ω k hXI hU1 hR (rayRot cs hirr χ ω k hk) j u
  intro s hs
  have hmem : ∃ t ∈ induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) false), t.card = s.card := by
    rw [hind false]; exact ⟨_, Finset.mem_image_of_mem _ hs, Finset.card_map _⟩
  obtain ⟨t, ht, htc⟩ := hmem
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  have hb := class_bound cs χ ω k hFZ hXI hU1 (sigR cs χ j u) (sigR_cJ cs χ j u) π hFan t ht1 false
  rw [Finset.inter_eq_left.mpr ht2] at hb
  omega

theorem dim4_of (hXI : F74.XI) (hU1 : F74.U1E) : DIM4 := by
  intro B W _ _ M _ _ cs hM χ j u h5
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  exact shellable_of_cm_two (unitProof_L85ROTCM hXI hU1 B W M cs hM χ j u).1
    (two_of_dim cs hM χ ω k hk (hXI B W M cs hM χ ω hω k hk) (hU1 B W M cs hM χ ω hω k hk) (fzliAt cs hM χ) (L85XR.xiRot cs hM χ hω k hk) j u h5)

end Dim

end UniA

/-- the premises are discharged: -/
theorem UniA.unitProof_ROWDIM4 : UniA.UNIT_ROWDIM4 :=
  ⟨fun _ _ _ h1 h2 => UniA.shellable_of_cm_two h1 h2, UniA.rank2_of SIGN1FAN.unitProof_SIGN1FAN.2.2.1 ROTCM.u1e, UniA.dim4_of SIGN1FAN.unitProof_SIGN1FAN.2.2.1 ROTCM.u1e⟩
