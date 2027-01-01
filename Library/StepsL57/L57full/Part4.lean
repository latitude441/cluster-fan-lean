/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL57.L57full.Part3
public import Library.Base011.Iso
public import Library.Base002.Main
public import Library.StepsL57.Identc1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open Classical
open TwistedCore
namespace ASTAux
open AST
open Classical
namespace Q19

/-! ## (H-b) by splicing (leanq28): with (U) proved, a completion `F'` of a new face `Q` of a member `F` of `H`, normal at `Q`,
equals the splice `G` = (the vertices of `F` not strictly inside `A`) ∪ (the vertices of `F'` strictly inside `A`): `G` is a facet
of the piece containing `Q`, it lies in `H` (it contains `O`, and `A` carries `{C_*}` in `F'` by the head-label lemma), and it is
normal at `Q` (inside `A` its edges are those of `F'`; outside, by the exterior lemma (E)).  So `F' = G` by (U). -/

section HB2
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
  {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem piece_agreeX {s s' : Finset (AV t (n / 2))} (hs : s ∈ piece n L pos cL cR gX gY)
    (hs' : s' ∈ piece n L pos cL cR gX gY) {u w : AV t (n / 2)} (hu : u ∈ s) (hw : w ∈ s') :
    Agree (fX u) (fX w) := by
  intro C hCu hCw
  obtain ⟨hV, hpL, -, hgX, -⟩ := piece_vertex_props hs hu
  obtain ⟨hV', hpL', -, hgX', -⟩ := piece_vertex_props hs' hw
  by_cases hE : C ∈ setE L pos
  · rw [hgX C hE hCu, hgX' C hE hCw]
  have hleft : ∀ {v : AV t (n / 2)}, ValidVertex n L pos v → fX v C ≠ none → IsLeft (lo v) ∧ C ∈ setP L pos := by
    intro v hv hC
    obtain ⟨hI, -, hKL, hKR, hKB, -, -⟩ := hv
    have hCd := mem_dom hC
    rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
    · rw [(hKL h).2.1] at hCd
      have := (hKL h).1 hCd
      rw [Finset.mem_union] at this
      exact ⟨h, this.resolve_right hE⟩
    · rw [(hKR h).2.1] at hCd
      exact absurd hCd (Finset.notMem_empty _)
    · rw [(hKB h).2.1] at hCd
      exact absurd ((hKB h).1 hCd) hE
  obtain ⟨hul, hCP⟩ := hleft hV hCu
  obtain ⟨hwl, -⟩ := hleft hV' hCw
  obtain ⟨j, hj⟩ := hpL hul
  obtain ⟨j', hj'⟩ := hpL' hwl
  have e1 : restr (setP L pos) (fX u) C = fX u C := by unfold restr; rw [if_pos hCP]
  have e2 : restr (setP L pos) (fX w) C = fX w C := by unfold restr; rw [if_pos hCP]
  rcases le_total j j' with h | h
  · have hjC : cL.mem j C ≠ none := by rw [hj, e1]; exact hCu
    have := cL.mono j j' h C hjC
    rw [← e1, ← e2, ← hj, ← hj', this]
  · have hjC : cL.mem j' C ≠ none := by rw [hj', e2]; exact hCw
    have := cL.mono j' j h C hjC
    rw [← e1, ← e2, ← hj, ← hj', this]

theorem piece_agreeY {s s' : Finset (AV t (n / 2))} (hs : s ∈ piece n L pos cL cR gX gY)
    (hs' : s' ∈ piece n L pos cL cR gX gY) {u w : AV t (n / 2)} (hu : u ∈ s) (hw : w ∈ s') :
    Agree (fY u) (fY w) := by
  intro C hCu hCw
  obtain ⟨hV, -, hpR, -, hgY⟩ := piece_vertex_props hs hu
  obtain ⟨hV', -, hpR', -, hgY'⟩ := piece_vertex_props hs' hw
  by_cases hE : C ∈ setE L pos
  · rw [hgY C hE hCu, hgY' C hE hCw]
  have hright : ∀ {v : AV t (n / 2)}, ValidVertex n L pos v → fY v C ≠ none →
      IsRight (n / 2) (hi v) ∧ C ∈ setM L pos := by
    intro v hv hC
    obtain ⟨hI, -, hKL, hKR, hKB, -, -⟩ := hv
    have hCd := mem_dom hC
    rcases kinds _ _ _ hI with h | ⟨-, h⟩ | h
    · rw [(hKL h).2.2] at hCd
      exact absurd hCd (Finset.notMem_empty _)
    · rw [(hKR h).2.2] at hCd
      have := (hKR h).1 hCd
      rw [Finset.mem_union] at this
      exact ⟨h, this.resolve_right hE⟩
    · rw [(hKB h).2.2] at hCd
      exact absurd ((hKB h).1 hCd) hE
  obtain ⟨hur, hCM⟩ := hright hV hCu
  obtain ⟨hwr, -⟩ := hright hV' hCw
  obtain ⟨j, hj⟩ := hpR hur
  obtain ⟨j', hj'⟩ := hpR' hwr
  have e1 : restr (setM L pos) (fY u) C = fY u C := by unfold restr; rw [if_pos hCM]
  have e2 : restr (setM L pos) (fY w) C = fY w C := by unfold restr; rw [if_pos hCM]
  rcases le_total j j' with h | h
  · have hjC : cR.mem j C ≠ none := by rw [hj, e1]; exact hCu
    have := cR.mono j j' h C hjC
    rw [← e1, ← e2, ← hj, ← hj', this]
  · have hjC : cR.mem j' C ≠ none := by rw [hj', e2]; exact hCw
    have := cR.mono j' j h C hjC
    rw [← e1, ← e2, ← hj, ← hj', this]

theorem compat_symm {m : ℕ} {v u : AV t m} (h : Compatible v u) : Compatible u v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun e => h1 e.symm, ?_, fun hp => (h3 ?_).symm, h5, h4, ?_, ?_⟩
  · unfold Lam Perp AST.Sub at h2 ⊢
    omega
  · unfold Perp at hp ⊢
    omega
  · intro C a b; exact (h6 C b a).symm
  · intro C a b; exact (h7 C b a).symm

/-- Mixed compatibility: `x` not strictly inside `A` (from a face containing `A`) and `u` strictly inside `A` (from another face
containing `A`), both faces in one piece, are compatible. -/
theorem mixed_compat {F F' : Finset (AV t (n / 2))} (hFp : F ∈ piece n L pos cL cR gX gY)
    (hF'p : F' ∈ piece n L pos cL cR gX gY) (hF : IsAllocFace n L pos F) (hF' : IsAllocFace n L pos F')
    {a x u : AV t (n / 2)} (ha : a ∈ F) (ha' : a ∈ F') (hx : x ∈ F) (hu : u ∈ F')
    (hxo : ¬ Inside (lo x, hi x) (lo a, hi a)) (hui : Inside (lo u, hi u) (lo a, hi a)) : Compatible x u := by
  have hpa : prim u ⊆ prim a := prim_sub hF' ha' hu ⟨hui.2.1, hui.2.2⟩
  have ui1 : lo a ≤ lo u := hui.2.1
  have ui2 : hi u ≤ hi a := hui.2.2
  have hne_ua : lo u ≠ lo a ∨ hi u ≠ hi a := by
    by_contra h
    push_neg at h
    exact hui.1 (Prod.ext h.1 h.2)
  have hub := (hF'.1 u hu).1
  unfold IsInterval at hub
  have hxb := (hF.1 x hx).1
  unfold IsInterval at hxb
  have hAX := piece_agreeX hFp hF'p hx hu
  have hAY := piece_agreeY hFp hF'p hx hu
  by_cases hxa : x = a
  · subst hxa
    refine ⟨fun e => hui.1 e.symm, ?_, ?_, ?_, fun _ => hpa, hAX, hAY⟩
    · unfold Lam Perp AST.Sub; omega
    · intro hp; unfold Perp at hp; omega
    · intro hs; unfold AST.Sub at hs; omega
  have hc := hF.2 x hx a ha hxa
  have hl := hc.2.1
  unfold Lam at hl
  rcases hl with hp | hs | hs
  · have hd := hc.2.2.1 hp
    unfold Perp at hp
    refine ⟨?_, ?_, fun _ => Finset.disjoint_of_subset_right hpa hd, ?_, ?_, hAX, hAY⟩
    · intro e
      have e1 : lo x = lo u := congrArg Prod.fst e
      have e2 : hi x = hi u := congrArg Prod.snd e
      omega
    · unfold Lam Perp; omega
    · intro hs; unfold AST.Sub at hs; omega
    · intro hs; unfold AST.Sub at hs; omega
  · -- `a ⊆ x`
    have hpx : prim a ⊆ prim x := hc.2.2.2.2.1 hs
    unfold AST.Sub at hs
    refine ⟨?_, ?_, ?_, ?_, fun _ => hpa.trans hpx, hAX, hAY⟩
    · intro e
      have e1 : lo x = lo u := congrArg Prod.fst e
      have e2 : hi x = hi u := congrArg Prod.snd e
      omega
    · unfold Lam AST.Sub; right; left; omega
    · intro hp; unfold Perp at hp; omega
    · intro hs'; unfold AST.Sub at hs'; omega
  · -- `x ⊆ a`: then `x` is strictly inside `A`
    exfalso
    unfold AST.Sub at hs
    exact hxo ⟨hc.1, hs.1, hs.2⟩

/-- The splice of `F` (outside the interior of `A`) and `F'` (inside it). -/
noncomputable def splice {m : ℕ} (F F' : Finset (AV t m)) (Aiv : ℕ × ℕ) : Finset (AV t m) :=
  F.filter (fun v => ¬ Inside (lo v, hi v) Aiv) ∪ F'.filter (fun v => Inside (lo v, hi v) Aiv)

theorem mem_splice {m : ℕ} {F F' : Finset (AV t m)} {Aiv : ℕ × ℕ} {v : AV t m} :
    v ∈ splice F F' Aiv ↔ (v ∈ F ∧ ¬ Inside (lo v, hi v) Aiv) ∨ (v ∈ F' ∧ Inside (lo v, hi v) Aiv) := by
  unfold splice
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]

theorem piece_cond {s : Finset (AV t (n / 2))} (hs : s ∈ piece n L pos cL cR gX gY) {v : AV t (n / 2)} (hv : v ∈ s) :
    (IsLeft (lo v) → restr (setP L pos) (fX v) ∈ Set.range cL.mem) ∧
    (IsRight (n / 2) (hi v) → restr (setM L pos) (fY v) ∈ Set.range cR.mem) ∧
    (∀ C ∈ setE L pos, fX v C ≠ none → fX v C = some (gX C)) ∧
    (∀ C ∈ setE L pos, fY v C ≠ none → fY v C = some (gY C)) :=
  (piece_vertex_props hs hv).2

theorem piece_face {s : Finset (AV t (n / 2))} (hs : s ∈ piece n L pos cL cR gX gY) : IsAllocFace n L pos s := by
  have h1 := hs
  simp only [piece, Finset.mem_filter] at h1
  have h2 := h1.1
  simp only [alloc, Finset.mem_filter] at h2
  exact h2.2

/-- A set of vertices of the piece that is a face lies in the piece. -/
theorem piece_of {s : Finset (AV t (n / 2))} (hval : ∀ v ∈ s, ∃ r ∈ piece n L pos cL cR gX gY, v ∈ r)
    (hcomp : ∀ v ∈ s, ∀ u ∈ s, v ≠ u → Compatible v u) : s ∈ piece n L pos cL cR gX gY := by
  simp only [piece, alloc, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, fun v hv => ?_, hcomp⟩, fun v hv => ?_⟩
  · obtain ⟨r, hr, hvr⟩ := hval v hv
    exact (piece_vertex_props hr hvr).1
  · obtain ⟨r, hr, hvr⟩ := hval v hv
    exact piece_cond hr hvr

variable {F F' : Finset (AV t (n / 2))} {a : AV t (n / 2)}

theorem splice_piece (hFf : IsPieceFacet n L pos cL cR gX gY F) (hF'f : IsPieceFacet n L pos cL cR gX gY F')
    (ha : a ∈ F) (ha' : a ∈ F') : splice F F' (lo a, hi a) ∈ piece n L pos cL cR gX gY := by
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  apply piece_of
  · intro v hv
    rcases mem_splice.1 hv with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨F, hFf.1, h⟩
    · exact ⟨F', hF'f.1, h⟩
  · intro v hv u hu hvu
    rcases mem_splice.1 hv with ⟨hvF, hvo⟩ | ⟨hvF', hvi⟩ <;> rcases mem_splice.1 hu with ⟨huF, huo⟩ | ⟨huF', hui⟩
    · exact hF.2 v hvF u huF hvu
    · exact mixed_compat hFf.1 hF'f.1 hF hF' ha ha' hvF huF' hvo hui
    · exact compat_symm (mixed_compat hFf.1 hF'f.1 hF hF' ha ha' huF hvF' huo hvi)
    · exact hF'.2 v hvF' u huF' hvu

theorem insert_piece {s r : Finset (AV t (n / 2))} (hs : s ∈ piece n L pos cL cR gX gY)
    (hr : r ∈ piece n L pos cL cR gX gY) {u : AV t (n / 2)} (hu : u ∈ r)
    (hcomp : ∀ w ∈ s, w ≠ u → Compatible u w ∧ Compatible w u) : insert u s ∈ piece n L pos cL cR gX gY := by
  have hsA : IsAllocFace n L pos s := piece_face hs
  apply piece_of
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | h
    · exact ⟨r, hr, hu⟩
    · exact ⟨s, hs, h⟩
  · intro v hv w hw hvw
    rcases Finset.mem_insert.1 hv with rfl | hv' <;> rcases Finset.mem_insert.1 hw with rfl | hw'
    · exact absurd rfl hvw
    · exact (hcomp w hw' (fun e => hvw e.symm)).1
    · exact (hcomp v hv' hvw).2
    · exact hsA.2 v hv' w hw' hvw

theorem splice_facet (hFf : IsPieceFacet n L pos cL cR gX gY F) (hF'f : IsPieceFacet n L pos cL cR gX gY F')
    (ha : a ∈ F) (ha' : a ∈ F') : IsPieceFacet n L pos cL cR gX gY (splice F F' (lo a, hi a)) := by
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  have hGp := splice_piece hFf hF'f ha ha'
  have haG : a ∈ splice F F' (lo a, hi a) := mem_splice.2 (Or.inl ⟨ha, fun h => h.1 rfl⟩)
  refine ⟨hGp, fun r hr hGr => ?_⟩
  have hrA : IsAllocFace n L pos r := piece_face hr
  have har := hGr haG
  apply Finset.Subset.antisymm _ hGr
  intro u hu
  by_contra huG
  by_cases hui : Inside (lo u, hi u) (lo a, hi a)
  · have huF' : u ∉ F' := fun h => huG (mem_splice.2 (Or.inr ⟨h, hui⟩))
    have hins : insert u F' ∈ piece n L pos cL cR gX gY := by
      apply insert_piece hF'f.1 hr hu
      intro w hw hwu
      by_cases hwi : Inside (lo w, hi w) (lo a, hi a)
      · have hwr := hGr (mem_splice.2 (Or.inr ⟨hw, hwi⟩))
        exact ⟨hrA.2 u hu w hwr (fun e => hwu e.symm), hrA.2 w hwr u hu hwu⟩
      · have h := mixed_compat hF'f.1 hr hF' hrA ha' har hw hu hwi hui
        exact ⟨compat_symm h, h⟩
    have := hF'f.2 _ hins (Finset.subset_insert _ _)
    exact huF' (this ▸ Finset.mem_insert_self u F')
  · have huF : u ∉ F := fun h => huG (mem_splice.2 (Or.inl ⟨h, hui⟩))
    have hins : insert u F ∈ piece n L pos cL cR gX gY := by
      apply insert_piece hFf.1 hr hu
      intro w hw hwu
      by_cases hwi : Inside (lo w, hi w) (lo a, hi a)
      · have h := mixed_compat hr hFf.1 hrA hF har ha hu hw hui hwi
        exact ⟨h, compat_symm h⟩
      · have hwr := hGr (mem_splice.2 (Or.inl ⟨hw, hwi⟩))
        exact ⟨hrA.2 u hu w hwr (fun e => hwu e.symm), hrA.2 w hwr u hu hwu⟩
    have := hFf.2 _ hins (Finset.subset_insert _ _)
    exact huF (this ▸ Finset.mem_insert_self u F)

/-- Inside `A` the splice has the intervals of `F'`. -/
theorem splice_ivs_in (hF : IsAllocFace n L pos F) (hF' : IsAllocFace n L pos F') (ha : a ∈ F) (ha' : a ∈ F')
    {K : ℕ × ℕ} (hK : K = (lo a, hi a) ∨ Inside K (lo a, hi a)) :
    K ∈ ivs (splice F F' (lo a, hi a)) ↔ K ∈ ivs F' := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := nr_ivs_cases h
    rcases mem_splice.1 hv with ⟨hvF, hvo⟩ | ⟨hvF', -⟩
    · rcases hK with hK | hK
      · rw [eq_of_iv hF hvF ha hK]; exact mem_ivs ha'
      · exact absurd hK hvo
    · exact mem_ivs hvF'
  · intro h
    obtain ⟨v, hv, rfl⟩ := nr_ivs_cases h
    rcases hK with hK | hK
    · rw [eq_of_iv hF' hv ha' hK]
      exact mem_ivs (mem_splice.2 (Or.inl ⟨ha, fun h => h.1 rfl⟩))
    · exact mem_ivs (mem_splice.2 (Or.inr ⟨hv, hK⟩))

theorem inside_A_of {K I A : ℕ × ℕ} (hKI : Inside K I) (hI : I = A ∨ Inside I A) : Inside K A := by
  rcases hI with rfl | hI
  · exact hKI
  · exact inside_trans hKI hI

theorem splice_resid (hF : IsAllocFace n L pos F) (hF' : IsAllocFace n L pos F') (ha : a ∈ F) (ha' : a ∈ F')
    {I : ℕ × ℕ} (hI : I = (lo a, hi a) ∨ Inside I (lo a, hi a)) :
    resid (splice F F' (lo a, hi a)) I = resid F' I := by
  have h1 : (splice F F' (lo a, hi a)).filter (fun v => (lo v, hi v) = I) = F'.filter (fun v => (lo v, hi v) = I) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hvI⟩
      rcases mem_splice.1 hv with ⟨hvF, hvo⟩ | ⟨hvF', -⟩
      · rcases hI with hI | hI
        · rw [eq_of_iv hF hvF ha (hvI.trans hI)]; exact ⟨ha', hI ▸ hvI ▸ rfl⟩
        · exact absurd (hvI ▸ hI) hvo
      · exact ⟨hvF', hvI⟩
    · rintro ⟨hv, hvI⟩
      refine ⟨?_, hvI⟩
      rcases hI with hI | hI
      · rw [eq_of_iv hF' hv ha' (hvI.trans hI)]
        exact mem_splice.2 (Or.inl ⟨ha, fun h => h.1 rfl⟩)
      · exact mem_splice.2 (Or.inr ⟨hv, hvI ▸ hI⟩)
  have h2 : (splice F F' (lo a, hi a)).filter (fun v => Inside (lo v, hi v) I) =
      F'.filter (fun v => Inside (lo v, hi v) I) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hvI⟩
      rcases mem_splice.1 hv with ⟨hvF, hvo⟩ | ⟨hvF', -⟩
      · exact absurd (inside_A_of hvI hI) hvo
      · exact ⟨hvF', hvI⟩
    · rintro ⟨hv, hvI⟩
      exact ⟨mem_splice.2 (Or.inr ⟨hv, inside_A_of hvI hI⟩), hvI⟩
  unfold resid
  rw [h1, h2]

theorem splice_own (hF : IsAllocFace n L pos F) (hF' : IsAllocFace n L pos F') (ha : a ∈ F) (ha' : a ∈ F')
    {I : ℕ × ℕ} (hI : I = (lo a, hi a) ∨ Inside I (lo a, hi a)) :
    ownCells (splice F F' (lo a, hi a)) I = ownCells F' I := by
  unfold ownCells
  apply Finset.filter_congr
  intro c _
  constructor
  · intro h J hJ hJI
    exact h J ((splice_ivs_in hF hF' ha ha' (Or.inr (inside_A_of hJI hI))).2 hJ) hJI
  · intro h J hJ hJI
    exact h J ((splice_ivs_in hF hF' ha ha' (Or.inr (inside_A_of hJI hI))).1 hJ) hJI

theorem splice_normal (hC1 : ClaimC1) (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O)
    {Q : Finset (AV t (n / 2))} (hnew : IsNew n L pos cL cR BL BR BX BY Q)
    (hFf : IsPieceFacet n L pos cL cR gX gY F) (hF'f : IsPieceFacet n L pos cL cR gX gY F')
    (ha : a ∈ F) (ha' : a ∈ F') (haiv : (lo a, hi a) = Aiv)
    (hGH : InH n L pos cL cR gX gY Cstar Aiv O (splice F F' (lo a, hi a))) (hQG : Q ⊆ splice F F' (lo a, hi a))
    (hN' : NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F') :
    NormalAt L pos cL cR BL BR BX BY (some Cstar) Q (splice F F' (lo a, hi a)) := by
  have hF := facet_face hFf
  have hF' := facet_face hF'f
  have hGf := splice_facet hFf hF'f ha ha'
  have hG := facet_face hGf
  have hLG := nodesLam_of_face hG
  have hex := exterior_all (gX := gX) (gY := gY) hC1 hA hB hS Q hnew
  intro v hv hvQ I hP
  by_cases hvi : Inside (lo v, hi v) (lo a, hi a)
  · have hvF' : v ∈ F' := by
      rcases mem_splice.1 hv with ⟨-, hvo⟩ | ⟨h, -⟩
      · exact absurd hvi hvo
      · exact h
    have haG : a ∈ splice F F' (lo a, hi a) := mem_splice.2 (Or.inl ⟨ha, fun h => h.1 rfl⟩)
    have hAn : (lo a, hi a) ∈ nodes (splice F F' (lo a, hi a)) := nr_ivs_nodes (mem_ivs haG)
    have hI : I = (lo a, hi a) ∨ Inside I (lo a, hi a) := parent_sub hLG hP hAn hvi
    have hJ : (lo v, hi v) = (lo a, hi a) ∨ Inside (lo v, hi v) (lo a, hi a) := Or.inr hvi
    have hP' : IsParent F' I (lo v, hi v) := by
      refine ⟨?_, mem_ivs hvF', hP.2.2.1, ?_⟩
      · rcases hI with hI | hI
        · rw [hI]; exact nr_ivs_nodes (mem_ivs ha')
        · exact nr_ivs_nodes ((splice_ivs_in hF hF' ha ha' (Or.inr hI)).1
            (inside_node_ivs hLG hP.1 hI hAn))
      · intro K hK hJK hKI
        exact hP.2.2.2 K ((splice_ivs_in hF hF' ha ha' (Or.inr (inside_A_of hKI hI))).2 hK) hJK hKI
    obtain ⟨hl, hpu⟩ := hN' v hvF' hvQ I hP'
    have hrI := splice_resid hF hF' ha ha' hI
    have hrJ := splice_resid hF hF' ha ha' hJ
    have hown := splice_own hF hF' ha ha' hI
    refine ⟨?_, ?_⟩
    · unfold LiftApplies at hl ⊢
      rw [hrI, hrJ]
      exact hl
    · unfold PullApplies at hpu ⊢
      have hs : slotOf (splice F F' (lo a, hi a)) I (lo v, hi v) = slotOf F' I (lo v, hi v) := by
        unfold slotOf; rw [hown]
      have hpr : pref (splice F F' (lo a, hi a)) I = pref F' I := by
        simp only [pref, Forbidden, width, hown]
      rw [hrJ, hs, hpr]
      exact hpu
  · exact hex _ hGH hQG v hv hvQ I hP (by rw [← haiv]; exact hvi)

theorem chain_ne {S : Finset (Fin t)} (c : MaxChainOn S) (i : Fin ((S.card + 1) / 2)) : ∃ x, x ∈ dom (c.mem i) :=
  Finset.card_pos.1 (by rw [c.card_dom i]; omega)

theorem self_not_inside {v : AV t (n / 2)} {Aiv : ℕ × ℕ} (h : (lo v, hi v) = Aiv) : ¬ Inside (lo v, hi v) Aiv := by
  intro hin; rw [h] at hin; exact hin.1 rfl

/-- The vertices of a member of `H` recording the triples of `O` are not strictly inside `A`. -/
theorem O_notin {Cstar : Fin t} {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))}
    (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O) {M : Finset (AV t (n / 2))}
    (hM : InH n L pos cL cR gX gY Cstar Aiv O M) :
    ∀ s ∈ O, ∀ v ∈ M, (lo v, hi v, prim v) = s → ¬ Inside (lo v, hi v) Aiv := by
  have hF := facet_face hM.1
  rcases hS with ⟨l', r', E', hRC, ⟨_, _, _, hAiv, hO⟩ | ⟨_, _, _, _, hAiv, hO⟩⟩ |
      ⟨_, _, _, _, _, jr, _, hAiv, hO⟩
  · obtain ⟨a, ha, has⟩ := hM.2.1 (1, 1 + wt L E' / 2, E') (by rw [hO]; exact Finset.mem_insert_self _ _)
    simp only [Prod.mk.injEq] at has
    have haiv : (lo a, hi a) = Aiv := by rw [hAiv, has.1, has.2.1]
    have haE : prim a ⊆ setE L pos := by rw [has.2.2]; exact rc_sub hRC
    intro s hs v hv hvs
    rw [hO] at hs
    rcases Finset.mem_insert.1 hs with h | h
    · apply self_not_inside
      rw [h] at hvs
      simp only [Prod.mk.injEq] at hvs
      rw [hAiv, hvs.1, hvs.2.1]
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨x, hx⟩ := chain_ne cL i
        have hxp : x ∈ prim v := by
          rw [← he] at hvs
          rw [(img_parts (M := M) hvs).2.2]
          exact Finset.mem_union_left _ hx
        exact notInside_of hF ha haiv haE hv hxp (fun hE => not_P_and_E (cL.dom_sub i hx) hE)
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨x, hx⟩ := chain_ne cR i
        have hxp : x ∈ prim v := by
          rw [← he] at hvs
          rw [(img_parts (M := M) hvs).2.2]
          exact hx
        exact notInside_of hF ha haiv haE hv hxp (fun hE => not_M_and_E (cR.dom_sub i hx) hE)
  · obtain ⟨a, ha, has⟩ := hM.2.1 (n / 2 - wt L E' / 2, n / 2, E') (by rw [hO]; exact Finset.mem_insert_self _ _)
    simp only [Prod.mk.injEq] at has
    have haiv : (lo a, hi a) = Aiv := by rw [hAiv, has.1, has.2.1]
    have haE : prim a ⊆ setE L pos := by rw [has.2.2]; exact rc_sub hRC
    intro s hs v hv hvs
    rw [hO] at hs
    rcases Finset.mem_insert.1 hs with h | h
    · apply self_not_inside
      rw [h] at hvs
      simp only [Prod.mk.injEq] at hvs
      rw [hAiv, hvs.1, hvs.2.1]
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨x, hx⟩ := chain_ne cL i
        have hxp : x ∈ prim v := by
          rw [← he] at hvs
          rw [(img_parts (M := M) hvs).2.2]
          exact hx
        exact notInside_of hF ha haiv haE hv hxp (fun hE => not_P_and_E (cL.dom_sub i hx) hE)
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨x, hx⟩ := chain_ne cR i
        have hxp : x ∈ prim v := by
          rw [← he] at hvs
          rw [(img_parts (M := M) hvs).2.2]
          exact Finset.mem_union_left _ hx
        exact notInside_of hF ha haiv haE hv hxp (fun hE => not_M_and_E (cR.dom_sub i hx) hE)
  · intro s hs v hv hvs
    rw [hO, Finset.mem_singleton] at hs
    apply self_not_inside
    rw [hs] at hvs
    simp only [Prod.mk.injEq] at hvs
    rw [hAiv]
    exact Prod.ext hvs.1 hvs.2.1

/-- `A ∈ Q`: the recorder of the mark of `C_*` lies in `Q`, is not strictly inside `A`, and so records the triple of `A`. -/
theorem aQ_of (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t} {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))}
    (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O) (hS2 : OutsideInO n L pos cL cR gX gY Cstar Aiv O)
    {M Q : Finset (AV t (n / 2))} (hM : InH n L pos cL cR gX gY Cstar Aiv O M) (hQM : Q ⊆ M)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) : ∃ q ∈ Q, (lo q, hi q) = Aiv := by
  have hF := facet_face hM.1
  rcases hS with ⟨l', r', E', hRC, ⟨_, _, hCs, hAiv, hO⟩ | ⟨_, _, _, hCs, hAiv, hO⟩⟩ |
      ⟨_, _, _, _, hCs, jr, _, hAiv, hO⟩
  · obtain ⟨q, hq, hqY⟩ := hnew.2.2.2 Cstar hCs.1
    have hqM := hQM hq
    have hVq := hF.1 q hqM
    have hCq := fY_mem_prim hVq hqY
    have hnot : ¬ Inside (lo q, hi q) Aiv := fun hin =>
      resid_not_inside hqM hin (by rw [hM.2.2]; exact Finset.mem_singleton_self _) hCq
    have h := hS2 M hM q hqM hnot
    rw [hO] at h
    rcases Finset.mem_insert.1 h with h | h
    · refine ⟨q, hq, ?_⟩
      simp only [Prod.mk.injEq] at h
      rw [hAiv, h.1, h.2.1]
    · exfalso
      rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨hlq, _, _⟩ := img_parts (M := M) he.symm
        have hl0 : lo q = 0 := by rw [hlq]; rfl
        have hdY := (hVq.2.2.1 hl0).2.2
        have := mem_dom_iff.2 hqY
        rw [hdY] at this
        simp at this
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨_, _, hpq⟩ := img_parts (M := M) he.symm
        rw [hpq] at hCq
        exact not_M_and_E (cR.dom_sub i hCq) (hB.2.2.2 hCs.1)
  · obtain ⟨q, hq, hqX⟩ := hnew.2.2.1 Cstar hCs.1
    have hqM := hQM hq
    have hVq := hF.1 q hqM
    have hCq := fX_mem_prim hVq hqX
    have hnot : ¬ Inside (lo q, hi q) Aiv := fun hin =>
      resid_not_inside hqM hin (by rw [hM.2.2]; exact Finset.mem_singleton_self _) hCq
    have h := hS2 M hM q hqM hnot
    rw [hO] at h
    rcases Finset.mem_insert.1 h with h | h
    · refine ⟨q, hq, ?_⟩
      simp only [Prod.mk.injEq] at h
      rw [hAiv, h.1, h.2.1]
    · exfalso
      rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨_, _, hpq⟩ := img_parts (M := M) he.symm
        rw [hpq] at hCq
        exact not_P_and_E (cL.dom_sub i hCq) (hB.2.2.1 hCs.1)
      · obtain ⟨i, -, he⟩ := Finset.mem_image.1 h
        obtain ⟨_, hhq, _⟩ := img_parts (M := M) he.symm
        have hh : hi q = n / 2 + 1 := by rw [hhq]; rfl
        have hdX := (hVq.2.2.2.1 hh).2.1
        have := mem_dom_iff.2 hqX
        rw [hdX] at this
        simp at this
  · obtain ⟨q, hq, hqY⟩ := hnew.2.2.2 Cstar hCs.1
    have hqM := hQM hq
    have hCq := fY_mem_prim (hF.1 q hqM) hqY
    have hnot : ¬ Inside (lo q, hi q) Aiv := fun hin =>
      resid_not_inside hqM hin (by rw [hM.2.2]; exact Finset.mem_singleton_self _) hCq
    have h := hS2 M hM q hqM hnot
    rw [hO, Finset.mem_singleton] at h
    refine ⟨q, hq, ?_⟩
    simp only [Prod.mk.injEq] at h
    rw [hAiv]
    exact Prod.ext h.1 h.2.1

/-- **(H-b)** from (U): the splice of `F` and `F'` along `A` is a member of `H` normal at `Q`, so it equals `F'`. -/
theorem hb_main (hC1 : ClaimC1) (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) {Cstar : Fin t}
    {Aiv : ℕ × ℕ} {O : Finset (ℕ × ℕ × Finset (Fin t))} (hS : Setting107 n L pos cL cR BL BR BX BY Cstar Aiv O)
    (hU : ASTAux.UGlobal) {Q : Finset (AV t (n / 2))} (hF : InH n L pos cL cR gX gY Cstar Aiv O F) (hQF : Q ⊆ F)
    (hnew : IsNew n L pos cL cR BL BR BX BY Q) (hF'f : IsPieceFacet n L pos cL cR gX gY F') (hQF' : Q ⊆ F')
    (hN' : NormalAt L pos cL cR BL BR BX BY (some Cstar) Q F') : InH n L pos cL cR gX gY Cstar Aiv O F' := by
  have hS2 := outsideInO_of (gX := gX) (gY := gY) hC1 hA hB hS
  obtain ⟨a, haQ, haiv⟩ := aQ_of hB hS hS2 hF hQF hnew
  have ha := hQF haQ
  have ha' := hQF' haQ
  have hF0 := facet_face hF.1
  have hF'0 := facet_face hF'f
  have hT' := facet_wtree hC1 hA hF'f
  have hGf := splice_facet hF.1 hF'f ha ha'
  have hQG : Q ⊆ splice F F' (lo a, hi a) := by
    intro q hq
    by_cases hin : Inside (lo q, hi q) (lo a, hi a)
    · exact mem_splice.2 (Or.inr ⟨hQF' hq, hin⟩)
    · exact mem_splice.2 (Or.inl ⟨hQF hq, hin⟩)
  obtain ⟨hCE, hm⟩ := cstar_marked hB hS
  have hCr : Cstar ∈ resid F (lo a, hi a) := by rw [haiv, hF.2.2]; exact Finset.mem_singleton_self _
  have hCa : Cstar ∈ prim a := by
    have hr := (hF0.1 a ha).1
    unfold IsInterval at hr
    exact ASTAux.resid_sub_prim hF0 ha (fun e => hr.2.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩) hCr
  have hfix : ∀ q' ∈ Q, Inside (lo q', hi q') (lo a, hi a) → Cstar ∉ prim q' := fun q' hq' hin =>
    resid_not_inside (hQF hq') hin hCr
  have hres : resid F' (lo a, hi a) = {Cstar} := head_cstar hF'0 hT' hQF' hN' haQ hCE hm hCa hfix
  have hGH : InH n L pos cL cR gX gY Cstar Aiv O (splice F F' (lo a, hi a)) := by
    refine ⟨hGf, ?_, ?_⟩
    · intro s hs
      obtain ⟨v, hv, hvs⟩ := hF.2.1 s hs
      refine ⟨v, mem_splice.2 (Or.inl ⟨hv, ?_⟩), hvs⟩
      rw [haiv]
      exact O_notin hS hF s hs v hv hvs
    · rw [← haiv, splice_resid hF0 hF'0 ha ha' (Or.inl rfl)]
      exact hres
  have hGN := splice_normal hC1 hA hB hS hnew hF.1 hF'f ha ha' haiv hGH hQG hN'
  have hEq := hU n t L pos cL cR gX gY BL BR BX BY Cstar Aiv O hA hB hS Q _ F' hGf hF'f hQG hQF' hnew hGN hN'
  rw [← hEq]
  exact hGH

end HB2

end Q19

end ASTAux

namespace ASTAuxM

open AST

open Classical

section KeyList

/-- `flatMap` respects pointwise equality on the list. -/
theorem fm_congr {α β : Type*} : ∀ {l : List α} {g h : α → List β}, (∀ x ∈ l, g x = h x) → l.flatMap g = l.flatMap h
  | [], _, _, _ => rfl
  | a :: l, g, h, H => by
    rw [List.flatMap_cons, List.flatMap_cons, H a (by simp), fm_congr (fun x hx => H x (by simp [hx]))]

/-- `flatMap` is the flattening of `map`. -/
theorem fm_eq_flatten {α β : Type*} : ∀ (l : List α) (g : α → List β), l.flatMap g = (l.map g).flatten
  | [], _ => rfl
  | a :: l, g => by rw [List.flatMap_cons, List.map_cons, List.flatten_cons, fm_eq_flatten l g]

/-- Two lists of equal length, the first smaller: any extensions keep the order. -/
theorem lt_append_of_len : ∀ {a b : List ℕ} (x y : List ℕ), a.length = b.length → a < b → a ++ x < b ++ y
  | [], [], _, _, _, h => absurd h (List.lt_irrefl _)
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a0 :: a, b0 :: b, x, y, hl, h => by
    rcases List.cons_lt_cons_iff.mp h with h1 | ⟨h1, h2⟩
    · exact List.cons_lt_cons_iff.mpr (Or.inl h1)
    · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨h1, lt_append_of_len x y (by simpa using hl) h2⟩)

/-- A smaller list that is not a prefix of the larger one: any extensions keep the order. -/
theorem lt_append_of_not_prefix : ∀ {a b : List ℕ} (x y : List ℕ), a < b → (∀ u, b ≠ a ++ u) → a ++ x < b ++ y
  | [], b, _, _, _, hp => absurd (List.nil_append b).symm (hp b)
  | _ :: _, [], _, _, h, _ => absurd h (List.not_lt_nil _)
  | a0 :: a, b0 :: b, x, y, h, hp => by
    rcases List.cons_lt_cons_iff.mp h with h1 | ⟨h1, h2⟩
    · exact List.cons_lt_cons_iff.mpr (Or.inl h1)
    · subst h1
      refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, lt_append_of_not_prefix x y h2 ?_⟩)
      intro u hu
      exact hp u (by rw [hu]; rfl)

/-- A common prefix keeps the order. -/
theorem append_lt_append_left : ∀ (r : List ℕ) {p q : List ℕ}, p < q → r ++ p < r ++ q
  | [], _, _, h => h
  | c :: r, _, _, h => List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, append_lt_append_left r h⟩)

/-- Prefix-free item lists of the same length: equal flattenings (up to the tails) force equal items and equal tails. -/
theorem items_pf {α β : Type*} (ci : α → List ℕ) (ci' : β → List ℕ) (Pa : α → Prop) (Pb : β → Prop)
    (hpf : ∀ a b (s s' : List ℕ), Pa a → Pb b → ci a ++ s = ci' b ++ s' → ci a = ci' b ∧ s = s') :
    ∀ (l : List α) (l' : List β) (s s' : List ℕ), l.length = l'.length → (∀ a ∈ l, Pa a) → (∀ b ∈ l', Pb b) →
      l.flatMap ci ++ s = l'.flatMap ci' ++ s' → l.map ci = l'.map ci' ∧ s = s'
  | [], [], s, s', _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | a :: l, b :: l', s, s', hl, ha, hb, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := hpf a b _ _ (ha a (by simp)) (hb b (by simp)) h
    obtain ⟨h3, h4⟩ := items_pf ci ci' Pa Pb hpf l l' s s' (by simpa using hl) (fun x hx => ha x (by simp [hx]))
      (fun x hx => hb x (by simp [hx])) h2
    exact ⟨by rw [List.map_cons, List.map_cons, h1, h3], h4⟩

end KeyList

section KeyAST

variable {t m : ℕ}

theorem child_of_slotKids {F : Finset (AST.AV t m)} {I J : ℕ × ℕ} (h : some J ∈ AST.slotKids F I) :
    AST.IsParent F I J := by
  unfold AST.slotKids at h
  rw [List.mem_flatMap] at h
  obtain ⟨j, _, hj⟩ := h
  split_ifs at hj with hc
  · simp at hj
  · rw [List.mem_map] at hj
    obtain ⟨J', hJ', e⟩ := hj
    simp only [Option.some.injEq] at e
    subst e
    rw [Finset.mem_toList, Finset.mem_filter] at hJ'
    exact hJ'.2.1

theorem child_shorter {F : Finset (AST.AV t m)} (hF : AST.ProperIvs F) {I J : ℕ × ℕ} (h : AST.IsParent F I J) :
    J.2 - J.1 < I.2 - I.1 := by
  obtain ⟨_, hJ, ⟨hne, h1, h2⟩, _⟩ := h
  have hj := hF J hJ
  by_contra hc
  exact hne (Prod.ext (by omega) (by omega))

theorem ivs_card_le (F : Finset (AST.AV t m)) : (AST.ivs F).card ≤ (m + 2) * (m + 2) := by
  have hs : AST.ivs F ⊆ (Finset.range (m + 2)) ×ˢ (Finset.range (m + 2)) := by
    intro p hp
    unfold AST.ivs at hp
    rw [Finset.mem_image] at hp
    obtain ⟨v, _, rfl⟩ := hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨v.1.isLt, v.2.1.isLt⟩
  calc (AST.ivs F).card ≤ ((Finset.range (m + 2)) ×ˢ (Finset.range (m + 2))).card := Finset.card_le_card hs
    _ = (m + 2) * (m + 2) := by rw [Finset.card_product, Finset.card_range]

theorem prefSize_le (F : Finset (AST.AV t m)) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ) (I : ℕ × ℕ) :
    AST.prefSize F pf I ≤ (m + 2) * (m + 2) :=
  (Finset.card_filter_le _ _).trans (ivs_card_le F)

/-- The unfolded code at positive fuel, with the slot items written by `slotItem`. -/
theorem codeAux_succ (F : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (f : ℕ) (I : ℕ × ℕ) :
    AST.codeAux F rk pf (f + 1) I = 1 :: (rk (AST.resid F I) ++ ((m + 2) * (m + 2) - AST.prefSize F pf I) ::
      (AST.slotKids F I).length :: (AST.slotKids F I).flatMap (AST.slotItem (AST.codeAux F rk pf f))) := by
  rw [AST.codeAux]
  congr 1

theorem code_fuel (F : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (hF : AST.ProperIvs F) : ∀ (f f' : ℕ) (I : ℕ × ℕ), I.2 - I.1 < f → I.2 - I.1 < f' →
      AST.codeAux F rk pf f I = AST.codeAux F rk pf f' I := by
  intro f
  induction f with
  | zero => intro f' I h; omega
  | succ g ih =>
    intro f' I h h'
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    rw [codeAux_succ, codeAux_succ]
    congr 4
    apply fm_congr
    intro o ho
    rcases o with _ | J
    · rfl
    · have hc := child_shorter hF (child_of_slotKids ho)
      exact ih g' J (by omega) (by omega)

/-- A code with positive fuel starts with `1`. -/
theorem code_head (F : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (f : ℕ) (I : ℕ × ℕ) (hf : 0 < f) : ∃ r, AST.codeAux F rk pf f I = 1 :: r := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact ⟨_, codeAux_succ F rk pf g I⟩

theorem code_pf (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (k : ℕ) (hk : ∀ U, (rk U).length = k) (hF : AST.ProperIvs F) (hF' : AST.ProperIvs F') :
    ∀ (f f' : ℕ) (I I' : ℕ × ℕ) (s s' : List ℕ), I.2 - I.1 < f → I'.2 - I'.1 < f' →
      AST.codeAux F rk pf f I ++ s = AST.codeAux F' rk pf f' I' ++ s' →
      AST.codeAux F rk pf f I = AST.codeAux F' rk pf f' I' ∧ s = s' := by
  intro f
  induction f with
  | zero => intro f' I I' s s' h; omega
  | succ g ih =>
    intro f' I I' s s' h h' he
    obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
    rw [codeAux_succ, codeAux_succ] at he ⊢
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at he
    obtain ⟨hr, he2⟩ := List.append_inj he (by rw [hk, hk])
    simp only [List.cons_append, List.cons.injEq] at he2
    obtain ⟨ha, hn, he3⟩ := he2
    have hitems := items_pf (AST.slotItem (AST.codeAux F rk pf g)) (AST.slotItem (AST.codeAux F' rk pf g'))
      (fun o => ∀ J, o = some J → J.2 - J.1 < g) (fun o => ∀ J, o = some J → J.2 - J.1 < g')
      (by
        intro a b u u' ha' hb' hab
        rcases a with _ | J <;> rcases b with _ | J'
        · exact ⟨rfl, by simpa [AST.slotItem] using hab⟩
        · exfalso
          obtain ⟨r, hr⟩ := code_head F' rk pf g' J' (by have := hb' J' rfl; omega)
          simp [AST.slotItem, hr] at hab
        · exfalso
          obtain ⟨r, hr⟩ := code_head F rk pf g J (by have := ha' J rfl; omega)
          simp [AST.slotItem, hr] at hab
        · exact ih g' J J' u u' (ha' J rfl) (hb' J' rfl) hab)
      (AST.slotKids F I) (AST.slotKids F' I') s s' hn
      (by
        intro o ho J e
        subst e
        have := child_shorter hF (child_of_slotKids ho)
        omega)
      (by
        intro o ho J e
        subst e
        have := child_shorter hF' (child_of_slotKids ho)
        omega)
      he3
    refine ⟨?_, hitems.2⟩
    rw [hr, ha, hn, fm_eq_flatten, fm_eq_flatten, hitems.1]

theorem code_decode (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (k : ℕ) (hk : ∀ U, (rk U).length = k) (hF : AST.ProperIvs F) (hF' : AST.ProperIvs F') (f f' : ℕ) (I I' : ℕ × ℕ)
    (h : I.2 - I.1 < f + 1) (h' : I'.2 - I'.1 < f' + 1)
    (he : AST.codeAux F rk pf (f + 1) I = AST.codeAux F' rk pf (f' + 1) I') :
    rk (AST.resid F I) = rk (AST.resid F' I') ∧ AST.prefSize F pf I = AST.prefSize F' pf I' ∧
      (AST.slotKids F I).map (AST.slotItem (AST.codeAux F rk pf f)) =
        (AST.slotKids F' I').map (AST.slotItem (AST.codeAux F' rk pf f')) := by
  rw [codeAux_succ, codeAux_succ] at he
  simp only [List.cons.injEq, true_and] at he
  obtain ⟨hr, he2⟩ := List.append_inj he (by rw [hk, hk])
  simp only [List.cons.injEq] at he2
  obtain ⟨ha, hn, he3⟩ := he2
  have hb := prefSize_le F pf I
  have hb' := prefSize_le F' pf I'
  refine ⟨hr, by omega, ?_⟩
  have hitems := items_pf (AST.slotItem (AST.codeAux F rk pf f)) (AST.slotItem (AST.codeAux F' rk pf f'))
    (fun o => ∀ J, o = some J → J.2 - J.1 < f) (fun o => ∀ J, o = some J → J.2 - J.1 < f')
    (by
      intro a b u u' ha' hb'' hab
      rcases a with _ | J <;> rcases b with _ | J'
      · exact ⟨rfl, by simpa [AST.slotItem] using hab⟩
      · exfalso
        obtain ⟨r, hr⟩ := code_head F' rk pf f' J' (by have := hb'' J' rfl; omega)
        simp [AST.slotItem, hr] at hab
      · exfalso
        obtain ⟨r, hr⟩ := code_head F rk pf f J (by have := ha' J rfl; omega)
        simp [AST.slotItem, hr] at hab
      · exact code_pf F F' rk pf k hk hF hF' f f' J J' u u' (ha' J rfl) (hb'' J' rfl) hab)
    (AST.slotKids F I) (AST.slotKids F' I') [] [] hn
    (by
      intro o ho J e
      subst e
      have := child_shorter hF (child_of_slotKids ho)
      omega)
    (by
      intro o ho J e
      subst e
      have := child_shorter hF' (child_of_slotKids ho)
      omega)
    (by rw [List.append_nil, List.append_nil]; exact he3)
  exact hitems.1

theorem code_rank_desc (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (k : ℕ) (hk : ∀ U, (rk U).length = k) (I I' : ℕ × ℕ) (f f' : ℕ)
    (hlt : rk (AST.resid F' I') < rk (AST.resid F I)) :
    AST.codeAux F' rk pf (f' + 1) I' < AST.codeAux F rk pf (f + 1) I := by
  rw [codeAux_succ, codeAux_succ]
  exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, lt_append_of_len _ _ (by rw [hk, hk]) hlt⟩)

theorem code_pref_desc (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (I I' : ℕ × ℕ) (f f' : ℕ) (hr : rk (AST.resid F' I') = rk (AST.resid F I))
    (hlt : AST.prefSize F pf I < AST.prefSize F' pf I') :
    AST.codeAux F' rk pf (f' + 1) I' < AST.codeAux F rk pf (f + 1) I := by
  rw [codeAux_succ, codeAux_succ, hr]
  have hb' := prefSize_le F' pf I'
  refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, append_lt_append_left _ ?_⟩)
  exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))

theorem code_ctx_desc (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (k : ℕ) (hk : ∀ U, (rk U).length = k) (hF : AST.ProperIvs F) (hF' : AST.ProperIvs F') (I I' : ℕ × ℕ) (f f' : ℕ)
    (A B B' : List (List ℕ)) (x x' : List ℕ) (h : I.2 - I.1 < f + 1) (h' : I'.2 - I'.1 < f' + 1)
    (hr : rk (AST.resid F' I') = rk (AST.resid F I)) (hp : AST.prefSize F' pf I' = AST.prefSize F pf I)
    (hn : (AST.slotKids F' I').length = (AST.slotKids F I).length)
    (hL : (AST.slotKids F I).map (AST.slotItem (AST.codeAux F rk pf f)) = A ++ x :: B)
    (hL' : (AST.slotKids F' I').map (AST.slotItem (AST.codeAux F' rk pf f')) = A ++ x' :: B')
    (hlt : x' < x) :
    AST.codeAux F' rk pf (f' + 1) I' < AST.codeAux F rk pf (f + 1) I := by
  -- x and x' are slot items; x' is not a prefix of x
  have hx : x ∈ (AST.slotKids F I).map (AST.slotItem (AST.codeAux F rk pf f)) := by rw [hL]; simp
  have hx' : x' ∈ (AST.slotKids F' I').map (AST.slotItem (AST.codeAux F' rk pf f')) := by rw [hL']; simp
  rw [List.mem_map] at hx hx'
  obtain ⟨o, ho, rfl⟩ := hx
  obtain ⟨o', ho', rfl⟩ := hx'
  have hnp : ∀ u, AST.slotItem (AST.codeAux F rk pf f) o ≠ AST.slotItem (AST.codeAux F' rk pf f') o' ++ u := by
    intro u hu
    rcases o with _ | J <;> rcases o' with _ | J'
    · simp only [AST.slotItem] at hlt
      exact List.lt_irrefl _ hlt
    · obtain ⟨r, hr⟩ := code_head F' rk pf f' J' (by have := child_shorter hF' (child_of_slotKids ho'); omega)
      simp [AST.slotItem, hr] at hu
    · obtain ⟨r, hr⟩ := code_head F rk pf f J (by have := child_shorter hF (child_of_slotKids ho); omega)
      simp [AST.slotItem, hr] at hu
    · have hJ := child_shorter hF (child_of_slotKids ho)
      have hJ' := child_shorter hF' (child_of_slotKids ho')
      have := code_pf F' F rk pf k hk hF' hF f' f J' J u [] (by omega) (by omega)
        (by simp only [AST.slotItem] at hu; rw [List.append_nil]; exact hu.symm)
      simp only [AST.slotItem] at hlt
      rw [this.1] at hlt
      exact List.lt_irrefl _ hlt
  rw [codeAux_succ, codeAux_succ, hr, hp, hn, fm_eq_flatten, fm_eq_flatten, hL, hL']
  refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, append_lt_append_left _ ?_⟩)
  refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ?_⟩)
  refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ?_⟩)
  rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons]
  exact append_lt_append_left _ (lt_append_of_not_prefix _ _ hlt hnp)

theorem tok_facts (t : ℕ) :
    (∀ (r : Finset (Fin t) → Option (ℕ × ℕ)) (U : Finset (Fin t)), (AST.rkTok2 r U).length = 3) ∧
    (∀ (r : Finset (Fin t) → Option ℕ) (U : Finset (Fin t)), (AST.rkTok1 r U).length = 2) ∧
    (∀ (r : Finset (Fin t) → Option (ℕ × ℕ)) (U V : Finset (Fin t)) (a b : ℕ × ℕ), r U = some a → r V = some b →
      (AST.rkTok2 r U < AST.rkTok2 r V ↔ AST.RankLt a b)) ∧
    (∀ (r : Finset (Fin t) → Option ℕ) (U V : Finset (Fin t)) (a b : ℕ), r U = some a → r V = some b →
      (AST.rkTok1 r U < AST.rkTok1 r V ↔ a < b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r U
    unfold AST.rkTok2
    split <;> rfl
  · intro r U
    unfold AST.rkTok1
    split <;> rfl
  · intro r U V a b hU hV
    simp only [AST.rkTok2, hU, hV, AST.RankLt, List.cons_lt_cons_iff, lt_self_iff_false, true_and, false_or,
      List.not_lt_nil, and_false, or_false]
  · intro r U V a b hU hV
    simp only [AST.rkTok1, hU, hV, List.cons_lt_cons_iff, lt_self_iff_false, true_and, false_or,
      List.not_lt_nil, and_false, or_false]

theorem keyast_unit7 : AST.KeyFuel ∧ AST.KeyPrefixFree ∧ AST.KeyDecode ∧ AST.KeyRankDesc ∧ AST.KeyPrefDesc ∧
    AST.KeyCtxDesc ∧ AST.KeyTok := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t m F rk pf I f f' hF h h'
    exact code_fuel F rk pf hF f f' I h h'
  · intro t m F F' rk pf k I I' f f' s s' hk hF hF' h h' he
    exact code_pf F F' rk pf k hk hF hF' f f' I I' s s' h h' he
  · intro t m F F' rk pf k I I' f f' hk hF hF' h h' he
    exact code_decode F F' rk pf k hk hF hF' f f' I I' h h' he
  · intro t m F F' rk pf k I I' f f' hk hlt
    exact code_rank_desc F F' rk pf k hk I I' f f' hlt
  · intro t m F F' rk pf I I' f f' hr hlt
    exact code_pref_desc F F' rk pf I I' f f' hr hlt
  · intro t m F F' rk pf k I I' f f' A B B' x x' hk hF hF' h h' hr hp hn hL hL' hlt
    exact code_ctx_desc F F' rk pf k hk hF hF' I I' f f' A B B' x x' h h' hr hp hn hL hL' hlt
  · intro t
    exact tok_facts t

end KeyAST

section KeyLocalLift

variable {t m : ℕ}

theorem inside_trans' {J K I : ℕ × ℕ} (h1 : AST.Inside J K) (h2 : AST.Inside K I) : AST.Inside J I := by
  obtain ⟨n1, a1, b1⟩ := h1
  obtain ⟨n2, a2, b2⟩ := h2
  refine ⟨fun e => ?_, a2.trans a1, b1.trans b2⟩
  subst e
  exact n2 (Prod.ext (by omega) (by omega))

theorem inside_of_sub {K J I : ℕ × ℕ} (h1 : J.1 ≤ K.1 ∧ K.2 ≤ J.2) (h2 : AST.Inside J I) : AST.Inside K I := by
  obtain ⟨n2, a2, b2⟩ := h2
  refine ⟨fun e => ?_, a2.trans h1.1, h1.2.trans b2⟩
  subst e
  exact n2 (Prod.ext (by omega) (by omega))

theorem not_inside_both {J P : ℕ × ℕ} (h : AST.Inside J P) (h' : AST.Inside P J) : False := by
  obtain ⟨n1, a1, b1⟩ := h
  obtain ⟨_, a2, b2⟩ := h'
  exact n1 (Prod.ext (by omega) (by omega))

theorem lam_cases {F : Finset (AST.AV t m)} (hL : AST.LaminarIvs F) {J P : ℕ × ℕ} (hJ : J ∈ AST.ivs F)
    (hP : P ∈ AST.ivs F) :
    J = P ∨ (J ≠ P ∧ ((J.2 < P.1 ∨ P.2 < J.1) ∨ (J.1 ≤ P.1 ∧ P.2 ≤ J.2) ∨ (P.1 ≤ J.1 ∧ J.2 ≤ P.2))) := by
  by_cases h : J = P
  · exact Or.inl h
  · right
    have := hL J hJ P hP h
    unfold AST.Lam AST.Perp AST.Sub at this
    exact ⟨h, this⟩

theorem ivs_hi_le {F : Finset (AST.AV t m)} {J : ℕ × ℕ} (hJ : J ∈ AST.ivs F) : J.2 ≤ m + 1 := by
  unfold AST.ivs at hJ
  rw [Finset.mem_image] at hJ
  obtain ⟨v, _, rfl⟩ := hJ
  have := v.2.1.isLt
  show (v.2.1 : ℕ) ≤ m + 1
  omega

/-- Slot entries from own cells and parents. -/
theorem slotKids_eq {F F' : Finset (AST.AV t m)} {I : ℕ × ℕ} (hown : AST.ownCells F I = AST.ownCells F' I)
    (hpar : ∀ J, AST.IsParent F I J ↔ AST.IsParent F' I J) : AST.slotKids F I = AST.slotKids F' I := by
  have hslot : ∀ J, AST.slotOf F I J = AST.slotOf F' I J := by
    intro J
    unfold AST.slotOf
    rw [hown]
  have hw : AST.width F I = AST.width F' I := by
    unfold AST.width
    rw [hown]
  unfold AST.slotKids
  rw [hw]
  apply fm_congr
  intro j _
  have hc : (∀ J, AST.IsParent F I J → AST.slotOf F I J ≠ j) ↔ (∀ J, AST.IsParent F' I J → AST.slotOf F' I J ≠ j) := by
    constructor
    · intro H J hJ; rw [← hslot]; exact H J ((hpar J).mpr hJ)
    · intro H J hJ; rw [hslot]; exact H J ((hpar J).mp hJ)
  have hfs : (AST.ivs F).filter (fun J => AST.IsParent F I J ∧ AST.slotOf F I J = j) =
      (AST.ivs F').filter (fun J => AST.IsParent F' I J ∧ AST.slotOf F' I J = j) := by
    apply Finset.ext
    intro J
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨_, hp, hs⟩
      have hp' := (hpar J).mp hp
      exact ⟨hp'.2.1, hp', by rw [← hslot]; exact hs⟩
    · rintro ⟨_, hp, hs⟩
      have hp' := (hpar J).mpr hp
      exact ⟨hp'.2.1, hp', by rw [hslot]; exact hs⟩
  by_cases h1 : ∀ J, AST.IsParent F I J → AST.slotOf F I J ≠ j
  · rw [if_pos h1, if_pos (hc.mp h1)]
  · rw [if_neg h1, if_neg (fun e => h1 (hc.mpr e)), hfs]

/-- Local own cells. -/
theorem ownCells_local {F F' : Finset (AST.AV t m)} {I : ℕ × ℕ}
    (hm : ∀ K, AST.Inside K I → (K ∈ AST.ivs F ↔ K ∈ AST.ivs F')) : AST.ownCells F I = AST.ownCells F' I := by
  unfold AST.ownCells
  apply Finset.filter_congr
  intro c _
  constructor
  · intro H J hJ hi; exact H J ((hm J hi).mpr hJ) hi
  · intro H J hJ hi; exact H J ((hm J hi).mp hJ) hi

/-- Local parents. -/
theorem isParent_local {F F' : Finset (AST.AV t m)} {I : ℕ × ℕ} (hI : I ∈ AST.nodes F ↔ I ∈ AST.nodes F')
    (hm : ∀ K, AST.Inside K I → (K ∈ AST.ivs F ↔ K ∈ AST.ivs F')) (J : ℕ × ℕ) :
    AST.IsParent F I J ↔ AST.IsParent F' I J := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hI.mp h1, (hm J h3).mp h2, h3, fun K hK hJK hKI => h4 K ((hm K hKI).mpr hK) hJK hKI⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hI.mpr h1, (hm J h3).mpr h2, h3, fun K hK hJK hKI => h4 K ((hm K hKI).mp hK) hJK hKI⟩

theorem code_local (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ) :
    ∀ (f : ℕ) (I : ℕ × ℕ), (I ∈ AST.nodes F ↔ I ∈ AST.nodes F') →
      (∀ K, AST.Inside K I → (K ∈ AST.ivs F ↔ K ∈ AST.ivs F')) →
      AST.resid F I = AST.resid F' I → pf F I = pf F' I →
      (∀ K ∈ AST.ivs F, AST.Inside K I → AST.resid F K = AST.resid F' K ∧ pf F K = pf F' K) →
      AST.codeAux F rk pf f I = AST.codeAux F' rk pf f I := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ g ih =>
    intro I hI hm hr hp hK
    have hpar := isParent_local hI hm
    have hsk : AST.slotKids F I = AST.slotKids F' I := slotKids_eq (ownCells_local hm) hpar
    have hslot : ∀ J, AST.slotOf F I J = AST.slotOf F' I J := by
      intro J; unfold AST.slotOf; rw [ownCells_local hm]
    have hps : AST.prefSize F pf I = AST.prefSize F' pf I := by
      unfold AST.prefSize
      rw [hp]
      congr 1
      apply Finset.ext
      intro K
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hKF, J, hJ, hs, hs1, hs2⟩
        have hJ' := (hpar J).mp hJ
        refine ⟨?_, J, hJ', by rw [← hslot]; exact hs, hs1, hs2⟩
        by_cases e : K = J
        · subst e; exact hJ'.2.1
        · exact (hm K (inside_of_sub ⟨hs1, hs2⟩ hJ.2.2.1)).mp hKF
      · rintro ⟨hKF, J, hJ, hs, hs1, hs2⟩
        have hJ' := (hpar J).mpr hJ
        refine ⟨?_, J, hJ', by rw [hslot]; exact hs, hs1, hs2⟩
        by_cases e : K = J
        · subst e; exact hJ'.2.1
        · exact (hm K (inside_of_sub ⟨hs1, hs2⟩ hJ.2.2.1)).mpr hKF
    have hfm : (AST.slotKids F' I).flatMap (AST.slotItem (AST.codeAux F rk pf g)) =
        (AST.slotKids F' I).flatMap (AST.slotItem (AST.codeAux F' rk pf g)) := by
      apply fm_congr
      intro o ho
      rcases o with _ | J
      · rfl
      · have hJ : AST.IsParent F' I J := child_of_slotKids ho
        have hJF : AST.IsParent F I J := (hpar J).mpr hJ
        have hin := hJ.2.2.1
        have hJmem : J ∈ AST.ivs F := hJF.2.1
        have := hK J hJmem hin
        exact ih J ⟨fun _ => Finset.mem_insert_of_mem hJ.2.1, fun _ => Finset.mem_insert_of_mem hJmem⟩
          (fun K hk => hm K (inside_trans' hk hin)) this.1 this.2
          (fun K hk hki => hK K hk (inside_trans' hki hin))
    rw [codeAux_succ, codeAux_succ, hr, hps, hsk, hfm]

/-- A parent's child is in its slot entries. -/
theorem mem_slotKids {F : Finset (AST.AV t m)} {I J : ℕ × ℕ} (h : AST.IsParent F I J) : some J ∈ AST.slotKids F I := by
  unfold AST.slotKids
  rw [List.mem_flatMap]
  refine ⟨AST.slotOf F I J, ?_, ?_⟩
  · rw [List.mem_range]
    have : AST.slotOf F I J ≤ AST.width F I := Finset.card_filter_le _ _
    omega
  · rw [if_neg (fun H => H J h rfl), List.mem_map]
    exact ⟨J, by rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨h.2.1, h, rfl⟩, rfl⟩

/-- The flattening of item lists that agree except at items where the new one is smaller and no prefix. -/
theorem flat_lt {α : Type*} (g g' : α → List ℕ) :
    ∀ (l : List α), (∀ o ∈ l, g' o = g o ∨ (g' o < g o ∧ ∀ u, g o ≠ g' o ++ u)) → (∃ o ∈ l, g' o ≠ g o) →
      (l.map g').flatten < (l.map g).flatten
  | [], _, hex => by obtain ⟨o, ho, _⟩ := hex; simp at ho
  | a :: l, h, hex => by
    rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons]
    rcases h a (by simp) with e | ⟨hlt, hnp⟩
    · rw [e]
      apply append_lt_append_left
      apply flat_lt g g' l (fun o ho => h o (by simp [ho]))
      obtain ⟨o, ho, hne⟩ := hex
      rcases List.mem_cons.mp ho with rfl | ho'
      · exact absurd e hne
      · exact ⟨o, ho', hne⟩
    · exact lt_append_of_not_prefix _ _ hlt hnp

/-- The child of `A` whose closed subtree contains the vertex interval `P` strictly inside `A`. -/
theorem exists_child_above {F : Finset (AST.AV t m)} (hF : AST.ProperIvs F) {A P : ℕ × ℕ} (hA : A ∈ AST.nodes F)
    (hP : P ∈ AST.ivs F) (hPA : AST.Inside P A) :
    ∃ J, AST.IsParent F A J ∧ (J = P ∨ AST.Inside P J) := by
  let S := (AST.ivs F).filter (fun K => (K = P ∨ AST.Inside P K) ∧ AST.Inside K A)
  have hS : S.Nonempty := ⟨P, by rw [Finset.mem_filter]; exact ⟨hP, Or.inl rfl, hPA⟩⟩
  obtain ⟨J, hJS, hmax⟩ := Finset.exists_max_image S (fun K => K.2 - K.1) hS
  rw [Finset.mem_filter] at hJS
  obtain ⟨hJ, hJP, hJA⟩ := hJS
  refine ⟨J, ⟨hA, hJ, hJA, fun K hK hJK hKA => ?_⟩, hJP⟩
  have hKS : K ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨hK, Or.inr ?_, hKA⟩
    rcases hJP with rfl | hPJ
    · exact hJK
    · exact inside_trans' hPJ hJK
  have h1 := hmax K hKS
  have hj := hF J hJ
  obtain ⟨hne, a1, b1⟩ := hJK
  exact hne (Prod.ext (by omega) (by omega))

/-- Ancestors of `P`: own cells agree. -/
theorem ownCells_anc {F F' : Finset (AST.AV t m)} {A P : ℕ × ℕ} (hP : P ∈ AST.ivs F) (hP' : P ∈ AST.ivs F')
    (hPA : AST.Inside P A) (hout : ∀ K, ¬ AST.Inside K P → (K ∈ AST.ivs F ↔ K ∈ AST.ivs F')) :
    AST.ownCells F A = AST.ownCells F' A := by
  unfold AST.ownCells
  apply Finset.filter_congr
  intro c _
  constructor
  · intro H J hJ hi hc
    by_cases hJP : AST.Inside J P
    · exact H P hP hPA ⟨hJP.2.1.trans hc.1, lt_of_lt_of_le hc.2 hJP.2.2⟩
    · exact H J ((hout J hJP).mpr hJ) hi hc
  · intro H J hJ hi hc
    by_cases hJP : AST.Inside J P
    · exact H P hP' hPA ⟨hJP.2.1.trans hc.1, lt_of_lt_of_le hc.2 hJP.2.2⟩
    · exact H J ((hout J hJP).mp hJ) hi hc

/-- Ancestors of `P`: parents agree. -/
theorem isParent_anc {F F' : Finset (AST.AV t m)} {A P : ℕ × ℕ} (hP : P ∈ AST.ivs F) (hP' : P ∈ AST.ivs F')
    (hPA : AST.Inside P A) (hA : A ∈ AST.nodes F ↔ A ∈ AST.nodes F')
    (hout : ∀ K, ¬ AST.Inside K P → (K ∈ AST.ivs F ↔ K ∈ AST.ivs F')) (J : ℕ × ℕ) :
    AST.IsParent F A J ↔ AST.IsParent F' A J := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hJP : ¬ AST.Inside J P := fun h => h4 P hP h hPA
    refine ⟨hA.mp h1, (hout J hJP).mp h2, h3, fun K hK hJK hKA => ?_⟩
    by_cases hKP : AST.Inside K P
    · exact hJP (inside_trans' hJK hKP)
    · exact h4 K ((hout K hKP).mpr hK) hJK hKA
  · rintro ⟨h1, h2, h3, h4⟩
    have hJP : ¬ AST.Inside J P := fun h => h4 P hP' h hPA
    refine ⟨hA.mpr h1, (hout J hJP).mpr h2, h3, fun K hK hJK hKA => ?_⟩
    by_cases hKP : AST.Inside K P
    · exact hJP (inside_trans' hJK hKP)
    · exact h4 K ((hout K hKP).mp hK) hJK hKA

/-- Inside the strict interior of `P`, the preferred-slot membership of a vertex interval is that of `P`. -/
theorem pref_inner_iff {F : Finset (AST.AV t m)} (hF : AST.ProperIvs F) (hL : AST.LaminarIvs F) {A P K : ℕ × ℕ}
    (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ) (hP : P ∈ AST.ivs F) (hPA : AST.Inside P A) (hK : K ∈ AST.ivs F)
    (hKP : AST.Inside K P) :
    (∃ J, AST.IsParent F A J ∧ AST.slotOf F A J = pf F A ∧ J.1 ≤ K.1 ∧ K.2 ≤ J.2) ↔
      (∃ J, AST.IsParent F A J ∧ AST.slotOf F A J = pf F A ∧ J.1 ≤ P.1 ∧ P.2 ≤ J.2) := by
  constructor
  · rintro ⟨J, hJ, hs, h1, h2⟩
    refine ⟨J, hJ, hs, ?_⟩
    have hk := hF K hK
    obtain ⟨_, kp1, kp2⟩ := hKP
    rcases lam_cases hL hJ.2.1 hP with e | ⟨hne, hd | hsub | hsub⟩
    · rw [e]; exact ⟨le_refl _, le_refl _⟩
    · omega
    · exact hsub
    · exact absurd hPA (hJ.2.2.2 P hP ⟨hne, hsub.1, hsub.2⟩)
  · rintro ⟨J, hJ, hs, h1, h2⟩
    exact ⟨J, hJ, hs, h1.trans hKP.2.1, hKP.2.2.trans h2⟩

/-- Ancestors of `P`: preferred-slot sizes agree. -/
theorem prefSize_anc {F F' : Finset (AST.AV t m)} (hF : AST.ProperIvs F) (hF' : AST.ProperIvs F')
    (hL : AST.LaminarIvs F) (hL' : AST.LaminarIvs F') (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ) {A P : ℕ × ℕ}
    (hP : P ∈ AST.ivs F) (hP' : P ∈ AST.ivs F') (hPA : AST.Inside P A) (hA : A ∈ AST.nodes F ↔ A ∈ AST.nodes F')
    (hout : ∀ K, ¬ AST.Inside K P → (K ∈ AST.ivs F ↔ K ∈ AST.ivs F')) (hpfA : pf F A = pf F' A)
    (hcnt : ((AST.ivs F').filter (fun K => AST.Inside K P)).card = ((AST.ivs F).filter (fun K => AST.Inside K P)).card) :
    AST.prefSize F pf A = AST.prefSize F' pf A := by
  have hpar := isParent_anc hP hP' hPA hA hout
  have hown := ownCells_anc hP hP' hPA hout
  have hslot : ∀ J, AST.slotOf F A J = AST.slotOf F' A J := by
    intro J; unfold AST.slotOf; rw [hown]
  have hpc : (∃ J, AST.IsParent F A J ∧ AST.slotOf F A J = pf F A ∧ J.1 ≤ P.1 ∧ P.2 ≤ J.2) ↔
      (∃ J, AST.IsParent F' A J ∧ AST.slotOf F' A J = pf F' A ∧ J.1 ≤ P.1 ∧ P.2 ≤ J.2) := by
    constructor
    · rintro ⟨J, hJ, hs, h⟩; exact ⟨J, (hpar J).mp hJ, by rw [← hslot, ← hpfA]; exact hs, h⟩
    · rintro ⟨J, hJ, hs, h⟩; exact ⟨J, (hpar J).mpr hJ, by rw [hslot, hpfA]; exact hs, h⟩
  have split : ∀ (s : Finset (ℕ × ℕ)), s.card =
      (s.filter (fun K => AST.Inside K P)).card + (s.filter (fun K => ¬ AST.Inside K P)).card :=
    fun s => (Finset.card_filter_add_card_filter_not (fun K => AST.Inside K P)).symm
  unfold AST.prefSize
  conv_lhs => rw [split]
  conv_rhs => rw [split]
  congr 1
  · -- the strict interior of P
    by_cases hc : ∃ J, AST.IsParent F A J ∧ AST.slotOf F A J = pf F A ∧ J.1 ≤ P.1 ∧ P.2 ≤ J.2
    · have e1 : ((AST.ivs F).filter (fun K => ∃ J, AST.IsParent F A J ∧ AST.slotOf F A J = pf F A ∧ J.1 ≤ K.1 ∧
          K.2 ≤ J.2)).filter (fun K => AST.Inside K P) = (AST.ivs F).filter (fun K => AST.Inside K P) := by
        apply Finset.ext; intro K
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, (pref_inner_iff hF hL pf hP hPA h1 h3).mpr hc⟩, h3⟩
      have e2 : ((AST.ivs F').filter (fun K => ∃ J, AST.IsParent F' A J ∧ AST.slotOf F' A J = pf F' A ∧ J.1 ≤ K.1 ∧
          K.2 ≤ J.2)).filter (fun K => AST.Inside K P) = (AST.ivs F').filter (fun K => AST.Inside K P) := by
        apply Finset.ext; intro K
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, (pref_inner_iff hF' hL' pf hP' hPA h1 h3).mpr (hpc.mp hc)⟩, h3⟩
      rw [e1, e2, hcnt]
    · have e1 : ((AST.ivs F).filter (fun K => ∃ J, AST.IsParent F A J ∧ AST.slotOf F A J = pf F A ∧ J.1 ≤ K.1 ∧
          K.2 ≤ J.2)).filter (fun K => AST.Inside K P) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem; intro K hK
        simp only [Finset.mem_filter] at hK
        exact hc ((pref_inner_iff hF hL pf hP hPA hK.1.1 hK.2).mp hK.1.2)
      have e2 : ((AST.ivs F').filter (fun K => ∃ J, AST.IsParent F' A J ∧ AST.slotOf F' A J = pf F' A ∧ J.1 ≤ K.1 ∧
          K.2 ≤ J.2)).filter (fun K => AST.Inside K P) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem; intro K hK
        simp only [Finset.mem_filter] at hK
        exact hc (hpc.mpr ((pref_inner_iff hF' hL' pf hP' hPA hK.1.1 hK.2).mp hK.1.2))
      rw [e1, e2]
  · -- outside the strict interior of P
    congr 1
    apply Finset.ext; intro K
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, J, hJ, hs, hj⟩, h3⟩
      exact ⟨⟨(hout K h3).mp h1, J, (hpar J).mp hJ, by rw [← hslot, ← hpfA]; exact hs, hj⟩, h3⟩
    · rintro ⟨⟨h1, J, hJ, hs, hj⟩, h3⟩
      exact ⟨⟨(hout K h3).mpr h1, J, (hpar J).mpr hJ, by rw [hslot, hpfA]; exact hs, hj⟩, h3⟩

theorem key_lift (F F' : Finset (AST.AV t m)) (rk : Finset (Fin t) → List ℕ) (pf : Finset (AST.AV t m) → ℕ × ℕ → ℕ)
    (k : ℕ) (P : ℕ × ℕ) (f : ℕ) (hk : ∀ U, (rk U).length = k) (hF : AST.ProperIvs F) (hF' : AST.ProperIvs F')
    (hL : AST.LaminarIvs F) (hL' : AST.LaminarIvs F') (hP : P ∈ AST.ivs F) (hP' : P ∈ AST.ivs F')
    (hout : ∀ K, ¬ AST.Inside K P → (K ∈ AST.ivs F ↔ K ∈ AST.ivs F'))
    (hres : ∀ K ∈ AST.nodes F, ¬ AST.Inside K P → K ≠ P → AST.resid F K = AST.resid F' K ∧ pf F K = pf F' K)
    (hcnt : ((AST.ivs F').filter (fun K => AST.Inside K P)).card = ((AST.ivs F).filter (fun K => AST.Inside K P)).card)
    (hf : P.2 - P.1 < f) (hlt : AST.codeAux F' rk pf f P < AST.codeAux F rk pf f P) :
    AST.keyL57 F' rk pf < AST.keyL57 F rk pf := by
  have claim : ∀ (g : ℕ) (A : ℕ × ℕ), A ∈ AST.nodes F → (A = P ∨ AST.Inside P A) → A.2 - A.1 < g →
      AST.codeAux F' rk pf g A < AST.codeAux F rk pf g A := by
    intro g
    induction g with
    | zero => intro A _ _ h; omega
    | succ g0 ih =>
      intro A hA hPA hg
      rcases hPA with e | hPA
      · rw [e] at hg ⊢
        rw [code_fuel F' rk pf hF' (g0 + 1) f P hg hf, code_fuel F rk pf hF (g0 + 1) f P hg hf]
        exact hlt
      · have hAP : ¬ AST.Inside A P := fun h => not_inside_both h hPA
        have hAne : A ≠ P := fun e => hPA.1 e.symm
        have hAn : A ∈ AST.nodes F ↔ A ∈ AST.nodes F' := by
          unfold AST.nodes
          rw [Finset.mem_insert, Finset.mem_insert, hout A hAP]
        have hpar := isParent_anc hP hP' hPA hAn hout
        have hsk : AST.slotKids F A = AST.slotKids F' A := slotKids_eq (ownCells_anc hP hP' hPA hout) hpar
        have hrA := hres A hA hAP hAne
        have hps := prefSize_anc hF hF' hL hL' pf hP hP' hPA hAn hout hrA.2 hcnt
        rw [codeAux_succ, codeAux_succ, ← hrA.1, ← hps, ← hsk]
        refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, append_lt_append_left _ ?_⟩)
        refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ?_⟩)
        refine List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ?_⟩)
        rw [fm_eq_flatten, fm_eq_flatten]
        obtain ⟨J0, hJ0, hJ0P⟩ := exists_child_above hF hA hP hPA
        apply flat_lt
        · intro o ho
          rcases o with _ | J
          · exact Or.inl rfl
          · have hJ : AST.IsParent F A J := child_of_slotKids ho
            have hJF := hJ.2.1
            have hJl := child_shorter hF hJ
            have hJ'F' : J ∈ AST.ivs F' := ((hpar J).mp hJ).2.1
            have hJn : J ∈ AST.nodes F := Finset.mem_insert_of_mem hJF
            rcases lam_cases hL hJF hP with e | ⟨hne, hd | hsub | hsub⟩
            · -- J = P
              have h1 := ih J hJn (Or.inl e) (by omega)
              right
              refine ⟨h1, fun u hu => ?_⟩
              have := code_pf F' F rk pf k hk hF' hF g0 g0 J J u [] (by omega) (by omega)
                (by rw [List.append_nil]; exact hu.symm)
              rw [this.1] at h1
              exact List.lt_irrefl _ h1
            · -- J disjoint from P: locality
              left
              have hpj := hF J hJF
              have hpp := hF P hP
              have hJP : ¬ AST.Inside J P := fun h => by obtain ⟨_, a, b⟩ := h; omega
              have hrJ := hres J hJn hJP hne
              show AST.codeAux F' rk pf g0 J = AST.codeAux F rk pf g0 J
              symm
              apply code_local F F' rk pf g0 J
                ⟨fun _ => Finset.mem_insert_of_mem hJ'F', fun _ => hJn⟩
              · intro K hKJ
                by_cases hKP : AST.Inside K P
                · constructor
                  · intro hK; have := hF K hK; obtain ⟨_, a1, b1⟩ := hKJ; obtain ⟨_, a2, b2⟩ := hKP; omega
                  · intro hK; have := hF' K hK; obtain ⟨_, a1, b1⟩ := hKJ; obtain ⟨_, a2, b2⟩ := hKP; omega
                · exact hout K hKP
              · exact hrJ.1
              · exact hrJ.2
              · intro K hK hKJ
                have hkk := hF K hK
                have hKP : ¬ AST.Inside K P := fun h => by
                  obtain ⟨_, a1, b1⟩ := hKJ; obtain ⟨_, a2, b2⟩ := h; omega
                have hKneP : K ≠ P := fun e => by rw [e] at hKJ; obtain ⟨_, a1, b1⟩ := hKJ; omega
                exact hres K (Finset.mem_insert_of_mem hK) hKP hKneP
            · -- P strictly inside J
              have hPJ : AST.Inside P J := ⟨fun e => hne e.symm, hsub.1, hsub.2⟩
              have h1 := ih J hJn (Or.inr hPJ) (by omega)
              right
              refine ⟨h1, fun u hu => ?_⟩
              have := code_pf F' F rk pf k hk hF' hF g0 g0 J J u [] (by omega) (by omega)
                (by rw [List.append_nil]; exact hu.symm)
              rw [this.1] at h1
              exact List.lt_irrefl _ h1
            · -- J strictly inside P: impossible for a child of an ancestor of P
              exact absurd hPA (hJ.2.2.2 P hP ⟨hne, hsub.1, hsub.2⟩)
        · refine ⟨some J0, mem_slotKids hJ0, ?_⟩
          intro e
          have hJ0l := child_shorter hF hJ0
          have h1 := ih J0 (Finset.mem_insert_of_mem hJ0.2.1) hJ0P (by omega)
          change AST.codeAux F' rk pf g0 J0 = AST.codeAux F rk pf g0 J0 at e
          rw [e] at h1
          exact List.lt_irrefl _ h1
  unfold AST.keyL57
  have hPm := ivs_hi_le hP
  apply claim (m + 2) (0, m + 1) (Finset.mem_insert_self _ _) _ (by show m + 1 - 0 < m + 2; omega)
  by_cases e : P = (0, m + 1)
  · exact Or.inl e.symm
  · exact Or.inr ⟨e, Nat.zero_le _, hPm⟩

end KeyLocalLift

theorem keyast_unit : AST.KEYAST := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := keyast_unit7
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · intro t m F F' rk pf I f hI hm hr hp hK
    exact code_local F F' rk pf f I hI hm hr hp hK
  · intro t m F F' rk pf k P f hk hF hF' hL hL' hP hP' hout hres hcnt hf hlt
    exact key_lift F F' rk pf k P f hk hF hF' hL hL' hP hP' hout hres hcnt hf hlt

end ASTAuxM

namespace TBX

open Classical

abbrev interval {t m : ℕ} (v : AST.AV t m) := (AST.lo v, AST.hi v)
abbrev width (I : ℕ × ℕ) := I.2 - I.1

theorem inside_width {I J : ℕ × ℕ} (h : AST.Inside I J) (hi : I.1 < I.2) :
    width I < width J := by
  rcases h with ⟨hn, h₁, h₂⟩
  have hne : I.1 ≠ J.1 ∨ I.2 ≠ J.2 := by
    by_contra! h
    exact hn (Prod.ext h.1 h.2)
  dsimp [width]
  omega

section Face
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool}
  {F F' : Finset (AST.AV t (n / 2))}

theorem allocFace (h : F ∈ AST.alloc n L pos) : AST.IsAllocFace n L pos F :=
  (Finset.mem_filter.mp h).2

theorem piece_spec : F ∈ AST.piece n L pos cL cR gX gY ↔
    F ∈ AST.alloc n L pos ∧ ∀ v ∈ F,
    (AST.IsLeft (AST.lo v) → AST.restr (AST.setP L pos) (AST.fX v) ∈ Set.range cL.mem) ∧
    (AST.IsRight (n / 2) (AST.hi v) → AST.restr (AST.setM L pos) (AST.fY v) ∈ Set.range cR.mem) ∧
    (∀ C ∈ AST.setE L pos, AST.fX v C ≠ none → AST.fX v C = some (gX C)) ∧
    (∀ C ∈ AST.setE L pos, AST.fY v C ≠ none → AST.fY v C = some (gY C)) := by
  simp only [AST.piece, Finset.mem_filter]

theorem pieceFace (h : F ∈ AST.piece n L pos cL cR gX gY) : AST.IsAllocFace n L pos F :=
  allocFace (piece_spec.mp h).1

theorem FACETCARD (pc : AST.PieceCover) (ho : AST.OpenA n L pos)
    (h : AST.IsPieceFacet n L pos cL cR gX gY F) : F.card = AST.facetCard L pos := by
  obtain ⟨r, hr, hs, hc⟩ := (pc n t L pos ho).2 cL cR gX gY F h.1
  rwa [h.2 r hr hs] at hc

theorem facet_of_card (pu : AST.Purity) (ho : AST.OpenA n L pos)
    (h : F ∈ AST.piece n L pos cL cR gX gY) (hc : F.card = AST.facetCard L pos) :
    AST.IsPieceFacet n L pos cL cR gX gY F := by
  refine ⟨h, fun r hr hs => (Finset.eq_of_subset_of_card_le hs ?_).symm⟩
  rw [hc]
  exact (pu n t L pos ho).2 r (piece_spec.mp hr).1

theorem iv_inj (hf : AST.IsAllocFace n L pos F) : Set.InjOn interval (↑F : Set (AST.AV t (n/2))) := by
  intro v hv u hu he
  by_contra hn
  exact (hf.2 v hv u hu hn).1 he

theorem iv_mem {v : AST.AV t (n / 2)} (hv : v ∈ F) : interval v ∈ AST.ivs F :=
  Finset.mem_image_of_mem _ hv

theorem tree_intervals (hf : AST.IsAllocFace n L pos F) :
    (∀ I ∈ AST.ivs F, AST.IsInterval (n / 2) I.1 I.2) ∧
    (∀ I ∈ AST.ivs F, ∀ J ∈ AST.ivs F, I ≠ J → AST.Lam I.1 I.2 J.1 J.2) := by
  constructor
  · intro I hI
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
    exact (hf.1 v hv).1
  · intro I hI J hJ h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    exact (hf.2 v hv u hu (fun e => h (congrArg interval e))).2.1

theorem prim_sub (hf : AST.IsAllocFace n L pos F) {v u} (hv : v ∈ F) (hu : u ∈ F)
    (h : AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v)) : AST.prim v ⊆ AST.prim u := by
  by_cases e : v = u
  · rw [e]
  · exact (hf.2 v hv u hu e).2.2.2.1 h

theorem resid_at (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    AST.resid F (interval v) = AST.prim v \
      (F.filter (fun u => AST.Inside (interval u) (interval v))).biUnion AST.prim := by
  classical
  have hn : interval v ≠ (0,n/2+1) := by
    intro e
    exact (hf.1 v hv).1.2.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  unfold AST.resid
  rw [if_neg hn]
  congr 1
  have he : (F.filter (fun u => interval u = interval v)) = {v} := by
    ext u
    simpa only [Finset.mem_filter, Finset.mem_singleton] using
      (show (u ∈ F ∧ interval u = interval v) ↔ u = v from
        ⟨fun ⟨hu,h⟩ => iv_inj hf hu hv h, by rintro rfl; exact ⟨hv,rfl⟩⟩)
  change (F.filter (fun u => interval u = interval v)).biUnion AST.prim = AST.prim v
  rw [he, Finset.singleton_biUnion]

theorem prim_from_resid (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) (C : Fin t) :
    C ∈ AST.prim v ↔ ∃ u ∈ F, AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∧
      C ∈ AST.resid F (interval u) := by
  classical
  constructor
  · intro hc
    generalize hw : width (interval v) = w
    induction w using Nat.strong_induction_on generalizing v with
    | h w ih =>
      by_cases hr : C ∈ AST.resid F (interval v)
      · exact ⟨v,hv,⟨le_rfl,le_rfl⟩,hr⟩
      · have hd : C ∈ (F.filter (fun u => AST.Inside (interval u) (interval v))).biUnion AST.prim := by
          by_contra e
          apply hr
          rw [resid_at hf hv]
          exact Finset.mem_sdiff.mpr ⟨hc,e⟩
        obtain ⟨u,hu,hc'⟩ := Finset.mem_biUnion.mp hd
        obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hu
        obtain ⟨z,hz,hs,hr'⟩ := ih _ (hw ▸ inside_width hi (hf.1 u hu).1.1) hu hc' rfl
        exact ⟨z,hz,⟨hi.2.1.trans hs.1, hs.2.trans hi.2.2⟩,hr'⟩
  · rintro ⟨u,hu,hs,hr⟩
    rw [resid_at hf hu] at hr
    exact prim_sub hf hu hv hs (Finset.mem_sdiff.mp hr).1

end Face

theorem chain_agree {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S)
    {f g : Fin t → Option Bool} (hf : f ∈ Set.range c.mem) (hg : g ∈ Set.range c.mem) :
    AST.Agree f g := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := hg
  intro C hi hj
  rcases le_total i j with h|h
  · exact (c.mono i j h C hi).symm
  · exact c.mono j i h C hj

theorem signs_unique {t} {S E A : Finset (Fin t)}
    {g : Fin t → Bool} {f f' : Fin t → Option Bool}
    (hdom : AST.dom f = AST.dom f') (hs : AST.dom f ⊆ A)
    (ha : A ⊆ S ∪ E)
    (hc : AST.Agree (AST.restr S f) (AST.restr S f'))
    (he : ∀ C ∈ E, f C ≠ none → f C = some (g C))
    (he' : ∀ C ∈ E, f' C ≠ none → f' C = some (g C)) : f = f' := by
  classical
  funext C
  have hd : f C ≠ none ↔ f' C ≠ none := by
    simpa [AST.dom] using (Finset.ext_iff.mp hdom C)
  by_cases h : f C ≠ none
  · have h' := hd.mp h
    rcases Finset.mem_union.mp (ha (hs (by simpa [AST.dom] using h))) with k|k
    · simpa [AST.restr,k] using hc C (by simpa [AST.restr,k] using h) (by simpa [AST.restr,k] using h')
    · exact (he C k h).trans (he' C k h').symm
  · simp_all

theorem empty_signs {t} {f f' : Fin t → Option Bool}
    (h : AST.dom f = ∅) (h' : AST.dom f' = ∅) : f = f' := by
  ext C
  have a : C ∉ AST.dom f := by simp [h]
  have b : C ∉ AST.dom f' := by simp [h']
  simp [AST.dom] at a b
  rw [a,b]

section Piece
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {F F' : Finset (AST.AV t (n / 2))}

theorem vertex_unique (hf : F ∈ AST.piece n L pos cL cR gX gY)
    (hf' : F' ∈ AST.piece n L pos cL cR gX gY) {v u} (hv : v ∈ F) (hu : u ∈ F')
    (hI : interval v = interval u) (hp : AST.prim v = AST.prim u) : v = u := by
  have hl : AST.lo v = AST.lo u := congrArg Prod.fst hI
  have hh : AST.hi v = AST.hi u := congrArg Prod.snd hI
  have vv := (pieceFace hf).1 v hv
  have vu := (pieceFace hf').1 u hu
  obtain ⟨cl,cr,ex,ey⟩ := (piece_spec.mp hf).2 v hv
  obtain ⟨cl',cr',ex',ey'⟩ := (piece_spec.mp hf').2 u hu
  suffices AST.fX v = AST.fX u ∧ AST.fY v = AST.fY u from
    Prod.ext (Fin.ext hl) (Prod.ext (Fin.ext hh) (Prod.ext hp (Prod.ext this.1 this.2)))
  by_cases left : AST.lo v = 0
  · have lu : AST.IsLeft (AST.lo u) := hl ▸ left
    obtain ⟨a,b,d⟩ := vv.2.2.1 left
    obtain ⟨_,b',d'⟩ := vu.2.2.1 lu
    exact ⟨signs_unique (b.trans (hp.trans b'.symm)) b.le a
      (chain_agree cL (cl left) (cl' lu)) ex ex', empty_signs d d'⟩
  by_cases right : AST.hi v = n/2+1
  · have ru : AST.IsRight (n/2) (AST.hi u) := hh ▸ right
    obtain ⟨a,b,d⟩ := vv.2.2.2.1 right
    obtain ⟨_,b',d'⟩ := vu.2.2.2.1 ru
    exact ⟨empty_signs b b', signs_unique (d.trans (hp.trans d'.symm)) d.le a
      (chain_agree cR (cr right) (cr' ru)) ey ey'⟩
  · have hle := vv.1.2.1
    have bl : AST.IsBlock (n/2) (AST.lo v) (AST.hi v) := ⟨by omega, by omega⟩
    obtain ⟨a,b,d⟩ := vv.2.2.2.2.1 bl
    obtain ⟨_,b',d'⟩ := vu.2.2.2.2.1 (hl ▸ hh ▸ bl)
    have z (f f' : Fin t → Option Bool) : AST.Agree (AST.restr ∅ f) (AST.restr ∅ f') := by
      simp [AST.Agree, AST.restr]
    have a' : AST.prim v ⊆ ∅ ∪ AST.setE L pos := by simpa using a
    exact ⟨signs_unique (b.trans (hp.trans b'.symm)) b.le a' (z _ _) ex ex',
      signs_unique (d.trans (hp.trans d'.symm)) d.le a' (z _ _) ey ey'⟩

theorem INJ (hf : F ∈ AST.piece n L pos cL cR gX gY)
    (hf' : F' ∈ AST.piece n L pos cL cR gX gY) (he : AST.ivs F = AST.ivs F')
    (hr : ∀ I ∈ insert (0,n/2+1) (AST.ivs F), AST.resid F I = AST.resid F' I) : F = F' := by
  classical
  have transport {G H : Finset (AST.AV t (n/2))}
      (hG : AST.IsAllocFace n L pos G) (hH : AST.IsAllocFace n L pos H)
      (hi : AST.ivs G = AST.ivs H)
      (hd : ∀ I ∈ AST.ivs G, AST.resid G I = AST.resid H I)
      {v u} (hv : v ∈ G) (hu : u ∈ H) (e : interval v = interval u) : AST.prim v ⊆ AST.prim u := by
    intro C hc
    obtain ⟨z,hz,hs,hc⟩ := (prim_from_resid hG hv C).mp hc
    have hz' := iv_mem hz
    obtain ⟨z',hz',ez⟩ := Finset.mem_image.mp (hi ▸ hz' : interval z ∈ AST.ivs H)
    apply (prim_from_resid hH hu C).mpr
    refine ⟨z',hz',?_,?_⟩
    · change AST.Sub (interval u).1 (interval u).2 (interval z').1 (interval z').2
      change interval z' = interval z at ez
      rw [← e, ez]
      exact hs
    · change interval z' = interval z at ez
      rw [ez, ← hd _ (iv_mem hz)]
      exact hc
  have h₁ := pieceFace hf
  have h₂ := pieceFace hf'
  have hd I hI := hr I (Finset.mem_insert_of_mem hI)
  have hd' : ∀ I ∈ AST.ivs F', AST.resid F' I = AST.resid F I := fun I hI => (hd I (he ▸ hI)).symm
  have eqv {v u} (hv : v ∈ F) (hu : u ∈ F') (e : interval v = interval u) : v = u :=
    vertex_unique hf hf' hv hu e (Finset.Subset.antisymm (transport h₁ h₂ he hd hv hu e)
      (transport h₂ h₁ he.symm hd' hu hv e.symm))
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (he ▸ iv_mem hv : interval v ∈ AST.ivs F')
    exact eqv hv hu e.symm ▸ hu
  · intro hv
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (he.symm ▸ iv_mem hv : interval v ∈ AST.ivs F)
    exact eqv hu hv e ▸ hu
end Piece

end TBX

namespace RSMVAux

open AST
open Classical

section
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {gX gY : Fin t → Bool}

/-- A facet of the piece is a face of `Alloc`. -/
theorem facet_alloc {F : Finset (AV t (n / 2))} (h : IsPieceFacet n L pos cL cR gX gY F) : IsAllocFace n L pos F := by
  obtain ⟨h1, _⟩ := h
  simp only [piece, alloc, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  exact h1.1

/-- The vertex intervals of a facet of the piece are proper. -/
theorem facet_proper {F : Finset (AV t (n / 2))} (h : IsPieceFacet n L pos cL cR gX gY F) : ProperIvs F := by
  intro J hJ
  unfold ivs at hJ
  rw [Finset.mem_image] at hJ
  obtain ⟨v, hv, rfl⟩ := hJ
  exact ((facet_alloc h).1 v hv).1.1

/-- The vertex intervals of a facet of the piece are nested or disjoint. -/
theorem facet_laminar {F : Finset (AV t (n / 2))} (h : IsPieceFacet n L pos cL cR gX gY F) : LaminarIvs F := by
  intro I hI J hJ hIJ
  unfold ivs at hI hJ
  rw [Finset.mem_image] at hI hJ
  obtain ⟨v, hv, rfl⟩ := hI
  obtain ⟨u, hu, rfl⟩ := hJ
  have hvu : v ≠ u := by
    rintro rfl
    exact hIJ rfl
  exact ((facet_alloc h).2 v hv u hu hvu).2.1

end

/-- RSMove from the move construction: -/
theorem rsmove_of_mf (hMF : MoveFacet) : RSMove := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F hOA hM hNF hQ hNN
  obtain ⟨hFF, _⟩ := hNF
  unfold NormalAt at hNN
  obtain ⟨v, hvF, hvQ, I, hpar, hAB⟩ : ∃ v ∈ F, v ∉ Q ∧ ∃ I, IsParent F I (lo v, hi v) ∧
      (LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) ∨ PullApplies L pos F I (lo v, hi v)) := by
    by_contra hcon
    apply hNN
    intro v hv hvQ I hI
    by_contra hc
    exact hcon ⟨v, hv, hvQ, I, hI, by
      by_contra hd
      exact hc (not_or.mp hd)⟩
  obtain ⟨F', J', hF', hsub, hivs, hJ'n, hJ'I, hloc, hcase⟩ :=
    hMF n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hFF hvF hpar hAB
  refine ⟨F', v, hF', hvF, hvQ, hsub, ?_⟩
  have hk : ∀ U, (rkTok2 (rankOf L pos cL cR BL BR BX BY none) U).length = 3 :=
    fun U => (ASTAuxM.tok_facts t).1 (rankOf L pos cL cR BL BR BX BY none) U
  have hcode : ∀ f : ℕ, codeAux F' (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref (f + 1) I <
      codeAux F (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref (f + 1) I := by
    intro f
    rcases hcase with ⟨⟨a, b, ha, hb, hab⟩, hres⟩ | ⟨_, hres, hps⟩
    · apply ASTAuxM.code_rank_desc F F' (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref 3 hk I I f f
      rw [hres]
      exact ((ASTAuxM.tok_facts t).2.2.1 (rankOf L pos cL cR BL BR BX BY none) (resid F (lo v, hi v)) (resid F I) b a
        hb ha).mpr hab
    · exact ASTAuxM.code_pref_desc F F' (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref I I f f (by rw [hres]) hps
  have hJI : Inside (lo v, hi v) I := hpar.2.2.1
  by_cases hroot : I = (0, n / 2 + 1)
  · subst hroot
    unfold keyL57
    exact hcode (n / 2 + 1)
  · have hIivs : I ∈ ivs F := by
      have h0 := hpar.1
      unfold nodes at h0
      rcases Finset.mem_insert.mp h0 with h | h
      · exact absurd h hroot
      · exact h
    have hFp := facet_proper hFF
    have hFp' := facet_proper hF'
    have hFl := facet_laminar hFF
    have hFl' := facet_laminar hF'
    have hJne : (lo v, hi v) ≠ I := hJI.1
    have hIivs' : I ∈ ivs F' := by
      rw [hivs]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hJne h.symm, hIivs⟩)
    have hJmem : (lo v, hi v) ∈ ivs F := hpar.2.1
    apply ASTAuxM.key_lift F F' (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref 3 I (n / 2 + 1 + 1) hk hFp hFp' hFl
      hFl' hIivs hIivs'
    · intro K hK
      rw [hivs, Finset.mem_insert, Finset.mem_erase]
      have h1 : K ≠ J' := fun h => hK (by rw [h]; exact hJ'I)
      have h2 : K ≠ (lo v, hi v) := fun h => hK (by rw [h]; exact hJI)
      constructor
      · intro h
        exact Or.inr ⟨h2, h⟩
      · rintro (h | ⟨_, h⟩)
        · exact absurd h h1
        · exact h
    · intro K hK hKI hKne
      obtain ⟨h1, h2⟩ := hloc K hK hKne hKI
      refine ⟨h1.symm, ?_⟩
      simp only [pref, Forbidden, width, h2]
    · have hmemf : (lo v, hi v) ∈ (ivs F).filter (fun K => Inside K I) := Finset.mem_filter.mpr ⟨hJmem, hJI⟩
      have hnot : J' ∉ ((ivs F).filter (fun K => Inside K I)).erase (lo v, hi v) := by
        intro h
        rw [Finset.mem_erase, Finset.mem_filter] at h
        exact hJ'n (Finset.mem_erase.mpr ⟨h.1, h.2.1⟩)
      have hpos : 0 < ((ivs F).filter (fun K => Inside K I)).card := Finset.card_pos.mpr ⟨_, hmemf⟩
      rw [hivs, Finset.filter_insert, if_pos hJ'I, Finset.filter_erase, Finset.card_insert_of_notMem hnot,
        Finset.card_erase_of_mem hmemf]
      omega
    · have h3 := ASTAuxM.ivs_hi_le hIivs
      omega
    · exact hcode (n / 2 + 1)

theorem rsmove_unit_of (h : MOVEF) : RSMOVE := fun hP hC hT => rsmove_of_mf (h hP hC hT)

theorem red_unit : RSMVRED := rsmove_unit_of

end RSMVAux

namespace RSMVT

open AST
open Classical

theorem mem_ivs {t m : ℕ} {F : Finset (AV t m)} {K : ℕ × ℕ} : K ∈ ivs F ↔ ∃ u ∈ F, (lo u, hi u) = K := by
  unfold ivs
  exact Finset.mem_image

section
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

/-- The primary set of a vertex of a face: -/
theorem prim_iff {F : Finset (AV t (n / 2))} (hf : IsAllocFace n L pos F) {u : AV t (n / 2)} (hu : u ∈ F) (C : Fin t) :
    C ∈ prim u ↔ ∃ K0 ∈ ivs F, Sub (lo u) (hi u) K0.1 K0.2 ∧ C ∈ resid F K0 := by
  rw [TBX.prim_from_resid hf hu C]
  constructor
  · rintro ⟨w, hw, hs, hc⟩
    exact ⟨(lo w, hi w), mem_ivs.mpr ⟨w, hw, rfl⟩, hs, hc⟩
  · rintro ⟨K0, hK0, hs, hc⟩
    obtain ⟨w, hw, rfl⟩ := mem_ivs.mp hK0
    exact ⟨w, hw, hs, hc⟩

end

/-- MoveFacet from the tree side of the moves and ClaimC1 (iii): the new tree is the tree of a facet `F'`; every vertex but `v`
survives (same interval, same primary set: labels and own cells outside the closed subtree of `I` are kept. -/
theorem movefacet_of_movetree (hC1 : ClaimC1) (hMT : MoveTree) : MoveFacet := by
  intro n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hF hv hpar hAB
  obtain ⟨J', lab', hW, hJ'n, hJ'I, hlab, hsubt, hcase⟩ :=
    hMT n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hF hv hpar hAB
  obtain ⟨F', hF', hivs', hres'⟩ := (hC1 n t L pos cL cR gX gY hOA).2.2 _ lab' hW
  have hJI : Inside (lo v, hi v) I := hpar.2.2.1
  have hfa : IsAllocFace n L pos F := RSMVAux.facet_alloc hF
  have hfa' : IsAllocFace n L pos F' := RSMVAux.facet_alloc hF'
  have hnode : ∀ K ∈ nodes F, K ≠ (lo v, hi v) →
      K ∈ insert (0, n / 2 + 1) (insert J' ((ivs F).erase (lo v, hi v))) := by
    intro K hK hKJ
    unfold nodes at hK
    rcases Finset.mem_insert.mp hK with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hKJ, h⟩))
  refine ⟨F', J', hF', ?_, hivs', hJ'n, hJ'I, ?_, ?_⟩
  · intro u hu
    obtain ⟨huv, huF⟩ := Finset.mem_erase.mp hu
    have hKmem : (lo u, hi u) ∈ ivs F := mem_ivs.mpr ⟨u, huF, rfl⟩
    have hKJ : (lo u, hi u) ≠ (lo v, hi v) := by
      intro h
      exact huv (TBX.iv_inj hfa huF hv h)
    have hKe : (lo u, hi u) ∈ (ivs F).erase (lo v, hi v) := Finset.mem_erase.mpr ⟨hKJ, hKmem⟩
    have hK' : (lo u, hi u) ∈ ivs F' := by
      rw [hivs']
      exact Finset.mem_insert_of_mem hKe
    obtain ⟨u', hu', hiv⟩ := mem_ivs.mp hK'
    have hl : lo u' = lo u := congrArg Prod.fst hiv
    have hh : hi u' = hi u := congrArg Prod.snd hiv
    have hprim : prim u = prim u' := by
      ext C
      rw [prim_iff hfa huF C, prim_iff hfa' hu' C]
      refine (hsubt _ hKe C).trans ?_
      rw [hivs']
      constructor
      · rintro ⟨K0, hK0, hs, hc⟩
        refine ⟨K0, hK0, ?_, ?_⟩
        · rw [hl, hh]
          exact hs
        · rw [hres' K0 (Finset.mem_insert_of_mem hK0)]
          exact hc
      · rintro ⟨K0, hK0, hs, hc⟩
        refine ⟨K0, hK0, ?_, ?_⟩
        · rw [hl, hh] at hs
          exact hs
        · rw [← hres' K0 (Finset.mem_insert_of_mem hK0)]
          exact hc
    have heq : u = u' := TBX.vertex_unique hF.1 hF'.1 huF hu' hiv.symm hprim
    rw [heq]
    exact hu'
  · intro K hK hKI hKnI
    have hKJ : K ≠ (lo v, hi v) := fun h => hKnI (by rw [h]; exact hJI)
    refine ⟨?_, ?_⟩
    · rw [hres' K (hnode K hK hKJ)]
      exact hlab K hK hKI hKJ
    · have hIK : ∀ c : ℕ, ∀ J0 : ℕ × ℕ, J0.1 ≤ c → c < J0.2 → I.1 ≤ J0.1 → J0.2 ≤ I.2 → Inside J0 K →
          I ∈ ivs F ∧ I ∈ ivs F' ∧ Inside I K := by
        intro c J0 h1 h2 h3 h4 hJ0K
        have hIn : I ∈ nodes F := hpar.1
        by_cases hroot : I = (0, n / 2 + 1)
        · exfalso
          have hK2 := hK
          unfold nodes at hK2
          rcases Finset.mem_insert.mp hK2 with hk | hk
          · exact hKI (hk.trans hroot.symm)
          · apply hKnI
            have h5 := ASTAuxM.ivs_hi_le hk
            refine ⟨hKI, ?_, ?_⟩
            · rw [hroot]
              exact Nat.zero_le _
            · rw [hroot]
              exact h5
        · have hIivs : I ∈ ivs F := by
            have hIn2 := hIn
            unfold nodes at hIn2
            rcases Finset.mem_insert.mp hIn2 with h | h
            · exact absurd h hroot
            · exact h
          have hIivs' : I ∈ ivs F' := by
            rw [hivs']
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hJI.1 h.symm, hIivs⟩)
          refine ⟨hIivs, hIivs', ?_⟩
          have hK2 := hK
          unfold nodes at hK2
          rcases Finset.mem_insert.mp hK2 with hk | hk
          · rw [hk]
            exact ⟨hroot, Nat.zero_le _, ASTAuxM.ivs_hi_le hIivs⟩
          · have hlam := RSMVAux.facet_laminar hF I hIivs K hk (fun h => hKI h.symm)
            rcases hlam with hp | hs | hs
            · exfalso
              obtain ⟨_, h5, h6⟩ := hJ0K
              unfold Perp at hp
              rcases hp with hp | hp <;> omega
            · exfalso
              exact hKnI ⟨hKI, hs.1, hs.2⟩
            · exact ⟨fun h => hKI h.symm, hs.1, hs.2⟩
      unfold ownCells
      apply Finset.filter_congr
      intro c _
      constructor
      · intro hq J0 hJ0 hJ0K hcov
        by_cases hJ0J : J0 = (lo v, hi v)
        · rw [hJ0J] at hJ0K hcov
          obtain ⟨_, hIF', hIK'⟩ := hIK c (lo v, hi v) hcov.1 hcov.2 hJI.2.1 hJI.2.2 hJ0K
          exact hq I hIF' hIK' ⟨le_trans hJI.2.1 hcov.1, lt_of_lt_of_le hcov.2 hJI.2.2⟩
        · exact hq J0 (by rw [hivs']; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hJ0J, hJ0⟩)) hJ0K hcov
      · intro hq J0 hJ0 hJ0K hcov
        rw [hivs'] at hJ0
        rcases Finset.mem_insert.mp hJ0 with h | h
        · rw [h] at hJ0K hcov
          obtain ⟨hIF, _, hIK'⟩ := hIK c J' hcov.1 hcov.2 hJ'I.2.1 hJ'I.2.2 hJ0K
          exact hq I hIF hIK' ⟨le_trans hJ'I.2.1 hcov.1, lt_of_lt_of_le hcov.2 hJ'I.2.2⟩
        · exact hq J0 (Finset.mem_erase.mp h).2 hJ0K hcov
  · have hIn : I ∈ insert (0, n / 2 + 1) (insert J' ((ivs F).erase (lo v, hi v))) :=
      hnode I hpar.1 (fun h => hJI.1 h.symm)
    rcases hcase with ⟨hl, hlab'⟩ | ⟨hp, hlab', hps⟩
    · exact Or.inl ⟨hl, by rw [hres' I hIn]; exact hlab'⟩
    · exact Or.inr ⟨hp, by rw [hres' I hIn]; exact hlab', hps F' hivs'⟩

theorem movef_of_movet (h : MOVET) : MOVEF :=
  fun hP hC hT => movefacet_of_movetree hT (h hP hC hT)

theorem rsmove_of_movetree (h : MOVET) : RSMOVE :=
  RSMVAux.rsmove_unit_of (movef_of_movet h)

theorem tr_unit : RSMVTR := ⟨movef_of_movet, rsmove_of_movetree⟩

end RSMVT

namespace RSMKAux

open AST
open Classical

/-- **MarkFootL** (7.3 (C), (C'): the mark lemma when the missed mark is a left footprint `f_(j+1)`): -/
def MarkFootL : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsNewFacet n L pos cL cR gX gY BL BR BX BY F → Q ⊆ F →
    ¬ (∀ j ∈ BL, ∃ hj : j < ((setP L pos).card + 1) / 2,
      ∃ v ∈ Q, IsLeft (lo v) ∧ restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩) →
    NormalAt L pos cL cR BL BR BX BY none Q F →
    ∃ x ∈ F, x ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x)

/-- **MarkFootR** (7.3 (D), (D'): the mirror of `MarkFootL` for a missed right footprint `h_(j+1)`, `j ∈ BR`). -/
def MarkFootR : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (Q F : Finset (AV t (n / 2))),
    OpenA n L pos → IsMarks L pos BL BR BX BY →
    IsNewFacet n L pos cL cR gX gY BL BR BX BY F → Q ⊆ F →
    ¬ (∀ j ∈ BR, ∃ hj : j < ((setM L pos).card + 1) / 2,
      ∃ v ∈ Q, IsRight (n / 2) (hi v) ∧ restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩) →
    NormalAt L pos cL cR BL BR BX BY none Q F →
    ∃ x ∈ F, x ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x)

end RSMKAux

namespace RSMKAux

open AST
open Classical

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
  {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem rank_marked {star : Option (Fin t)} {C : Fin t} (hCE : C ∈ setE L pos) (hm : C ∈ BX ∨ C ∈ BY) :
    rankOf L pos cL cR BL BR BX BY star {C} = some (0, evPos L pos star C) := by
  unfold rankOf
  have h : ∃ D, D ∈ setE L pos ∧ ({C} : Finset (Fin t)) = {D} := ⟨C, hCE, rfl⟩
  rw [dif_pos h]
  have hc : h.choose = C := (Finset.singleton_inj.1 h.choose_spec.2).symm
  rw [hc, if_pos hm]

theorem rank0_even {star : Option (Fin t)} {U : Finset (Fin t)} {a : ℕ × ℕ}
    (h : rankOf L pos cL cR BL BR BX BY star U = some a) (h0 : a.1 = 0) :
    ∃ D, D ∈ setE L pos ∧ (D ∈ BX ∨ D ∈ BY) ∧ U = {D} := by
  unfold rankOf at h
  by_cases h1 : ∃ C, C ∈ setE L pos ∧ U = {C}
  · rw [dif_pos h1] at h
    simp only [Option.some.injEq] at h
    refine ⟨h1.choose, h1.choose_spec.1, ?_, h1.choose_spec.2⟩
    by_contra hm
    rw [if_neg hm] at h
    rw [← h] at h0
    simp at h0
  · rw [dif_neg h1] at h
    by_cases h2 : ∃ j, unitOf cL j = U
    · rw [dif_pos h2] at h
      simp only [Option.some.injEq] at h
      rw [← h] at h0
      revert h0
      split_ifs <;> simp
    · rw [dif_neg h2] at h
      by_cases h3 : ∃ j, unitOf cR j = U
      · rw [dif_pos h3] at h
        simp only [Option.some.injEq] at h
        rw [← h] at h0
        revert h0
        split_ifs <;> simp
      · rw [dif_neg h3] at h
        exact absurd h (by simp)

theorem left_of_noY {v : AV t (n / 2)} (hv : ValidVertex n L pos v) {C : Fin t} (hC : C ∈ prim v)
    (hY : fY v C = none) : lo v = 0 := by
  rcases ASTAux.Q19.kinds (n / 2) (lo v) (hi v) hv.1 with h | ⟨_, h⟩ | h
  · exact h
  · exfalso
    have hd := (hv.2.2.2.1 h).2.2
    have : C ∈ dom (fY v) := by rw [hd]; exact hC
    exact ASTAux.Q19.ne_none_of_dom this hY
  · exfalso
    have hd := (hv.2.2.2.2.1 h).2.2
    have : C ∈ dom (fY v) := by rw [hd]; exact hC
    exact ASTAux.Q19.ne_none_of_dom this hY

theorem noY_of_left {v : AV t (n / 2)} (hv : ValidVertex n L pos v) (h0 : lo v = 0) (C : Fin t) :
    fY v C = none := by
  have hd := (hv.2.2.1 h0).2.2
  apply ASTAux.Q19.none_of_not_dom
  rw [hd]; simp

theorem right_of_noX {v : AV t (n / 2)} (hv : ValidVertex n L pos v) {C : Fin t} (hC : C ∈ prim v)
    (hX : fX v C = none) : hi v = n / 2 + 1 := by
  rcases ASTAux.Q19.kinds (n / 2) (lo v) (hi v) hv.1 with h | ⟨_, h⟩ | h
  · exfalso
    have hd := (hv.2.2.1 h).2.1
    have : C ∈ dom (fX v) := by rw [hd]; exact hC
    exact ASTAux.Q19.ne_none_of_dom this hX
  · exact h
  · exfalso
    have hd := (hv.2.2.2.2.1 h).2.1
    have : C ∈ dom (fX v) := by rw [hd]; exact hC
    exact ASTAux.Q19.ne_none_of_dom this hX

theorem noX_of_right {v : AV t (n / 2)} (hv : ValidVertex n L pos v) (h1 : hi v = n / 2 + 1) (C : Fin t) :
    fX v C = none := by
  have hd := (hv.2.2.2.1 h1).2.1
  apply ASTAux.Q19.none_of_not_dom
  rw [hd]; simp

/-- Every vertex holding `C` contains the node labelled `{C}`. -/
theorem cont {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {x : AV t (n / 2)} (hx : x ∈ F)
    {C : Fin t} (hxC : resid F (lo x, hi x) = {C}) {v : AV t (n / 2)} (hv : v ∈ F) (hCv : C ∈ prim v) :
    v = x ∨ Inside (lo x, hi x) (lo v, hi v) := by
  by_cases hvx : v = x
  · exact Or.inl hvx
  right
  have hCr : C ∈ resid F (lo x, hi x) := by rw [hxC]; exact Finset.mem_singleton_self C
  have hxr : (lo x, hi x) ≠ (0, n / 2 + 1) := ASTAux.Q19.vertex_ne_root (hF.1 x hx)
  have hCx : C ∈ prim x := ASTAux.resid_sub_prim hF hx hxr hCr
  have hne : (lo v, hi v) ≠ (lo x, hi x) := fun h => hvx (ASTAux.Q19.iv_inj hF hv hx h)
  rcases ASTAux.lam_of hF hv hx hvx with hp | hs | hs
  · exact absurd hCx (Finset.disjoint_left.1 (ASTAux.perp_disj hF hv hx hvx hp) hCv)
  · exact ⟨fun h => hne h.symm, hs.1, hs.2⟩
  · exfalso
    exact ASTAux.resid_not_inside hv ⟨hne, hs.1, hs.2⟩ hCr hCv

/-- A cycle `C ∈ E` held by a vertex of a facet labels a vertex node. -/
theorem even_node {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) {C : Fin t} (hCE : C ∈ setE L pos)
    {w : AV t (n / 2)} (hw : w ∈ F) (hCw : C ∈ prim w) :
    ∃ x ∈ F, resid F (lo x, hi x) = {C} := by
  have hlab : ({C} : Finset (Fin t)) ∈ labels L pos cL cR := by
    apply ASTAux.Q19.ord_mem_labels
    unfold ordUnits
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hCE)
  obtain ⟨I, hI, hIC⟩ := ASTAux.Q19.label_node_exists hT hlab
  rcases ASTAux.Q19.mem_nodes hI with hr | hiv
  · exfalso
    rw [hr] at hIC
    have hCr : C ∈ resid F (0, n / 2 + 1) := by rw [hIC]; exact Finset.mem_singleton_self C
    exact ASTAux.Q19.nr_root_resid hCr hw (ASTAux.iv_inside_root hF hw) hCw
  · obtain ⟨x, hx, hxI⟩ := ASTAux.Q19.nr_ivs_cases hiv
    exact ⟨x, hx, by rw [hxI]; exact hIC⟩

theorem notnew_of_uniqX {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {x : AV t (n / 2)}
    {C : Fin t} (hC : C ∈ BX) (hu : ∀ v ∈ F, C ∈ prim v → v = x) :
    ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
  intro h
  obtain ⟨w, hw, hfx⟩ := h.2.2.1 C hC
  have hw' := Finset.mem_erase.1 hw
  exact hw'.1 (hu w hw'.2 (ASTAux.fX_mem_prim (hF.1 w hw'.2) hfx))

theorem notnew_of_uniqY {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {x : AV t (n / 2)}
    {C : Fin t} (hC : C ∈ BY) (hu : ∀ v ∈ F, C ∈ prim v → v = x) :
    ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
  intro h
  obtain ⟨w, hw, hfy⟩ := h.2.2.2 C hC
  have hw' := Finset.mem_erase.1 hw
  exact hw'.1 (hu w hw'.2 (ASTAux.fY_mem_prim (hF.1 w hw'.2) hfy))

/-- 7.3 (B): a root-group vertex labelled by a marked even gives a sole recorder outside `Q`. -/
theorem root_case {F Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hN : NormalAt L pos cL cR BL BR BX BY none Q F) {x : AV t (n / 2)} (hx : x ∈ rootGroup Q F)
    {C : Fin t} (hCE : C ∈ setE L pos) (hm : C ∈ BX ∨ C ∈ BY) (hxC : resid F (lo x, hi x) = {C}) :
    ∃ y ∈ F, y ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase y) := by
  have hL := ASTAux.Q19.nodesLam_of_face hF
  let S := (rootGroup Q F).filter
    (fun v => ∃ D, D ∈ setE L pos ∧ (D ∈ BX ∨ D ∈ BY) ∧ resid F (lo v, hi v) = {D})
  have hxS : x ∈ S := Finset.mem_filter.2 ⟨hx, C, hCE, hm, hxC⟩
  obtain ⟨y, hyS, hymax⟩ := Finset.exists_max_image S (fun v => hi v - lo v) ⟨x, hxS⟩
  obtain ⟨hyR, D, hDE, hDm, hyD⟩ := Finset.mem_filter.1 hyS
  obtain ⟨hyF, hyQ, -⟩ := ASTAux.Q19.rg_mem hyR
  obtain ⟨p, hp⟩ := ASTAux.Q19.parent_exists hL (ASTAux.Q19.mem_ivs hyF)
  have hroot : p = (0, n / 2 + 1) := by
    rcases ASTAux.Q19.rg_parent hyR hp with h | ⟨u, huR, hup⟩
    · exact h
    · exfalso
      obtain ⟨huF, -, -⟩ := ASTAux.Q19.rg_mem huR
      have hru : rankOf L pos cL cR BL BR BX BY none (resid F p) =
          some (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F p)) := by
        rw [← hup]; exact ASTAux.Q19.nr_rank_some hT hL (ASTAux.Q19.mem_ivs huF)
      have hry : rankOf L pos cL cR BL BR BX BY none (resid F (lo y, hi y)) = some (0, evPos L pos none D) := by
        rw [hyD]; exact rank_marked hDE hDm
      have hnl := (ASTAux.Q19.normal_edge hN hyF hyQ hp).1 _ _ hru hry
      have h0 : (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F p)).1 = 0 := by
        by_contra h; exact hnl (Or.inl (Nat.pos_of_ne_zero h))
      obtain ⟨D', hD'E, hD'm, hD'⟩ := rank0_even hru h0
      have huS : u ∈ S := Finset.mem_filter.2 ⟨huR, D', hD'E, hD'm, by rw [hup]; exact hD'⟩
      have h1 := hymax u huS
      have hin : Inside (lo y, hi y) (lo u, hi u) := by rw [hup]; exact hp.2.2.1
      have h2 : hi y - lo y < hi u - lo u := ASTAux.Q19.inside_len hin (hF.1 y hyF).1.1
      omega
  subst hroot
  have huniq : ∀ v ∈ F, D ∈ prim v → v = y := by
    intro v hv hDv
    rcases cont hF hyF hyD hv hDv with h | h
    · exact h
    · exact absurd (ASTAux.iv_inside_root hF hv) (hp.2.2.2 (lo v, hi v) (ASTAux.Q19.mem_ivs hv) h)
  refine ⟨y, hyF, hyQ, ?_⟩
  rcases hDm with hX | hY
  · exact notnew_of_uniqX hF hX huniq
  · exact notnew_of_uniqY hF hY huniq

/-- 7.3 (A), left side: -/
theorem spine_left {F Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hN : NormalAt L pos cL cR BL BR BX BY none Q F) {q : AV t (n / 2)} (hq : q ∈ Q) (hq0 : lo q = 0)
    {x : AV t (n / 2)} (hx : x ∈ ASTAux.groupAt Q F q)
    {C : Fin t} (hCE : C ∈ setE L pos) (hm : C ∈ BX ∨ C ∈ BY) (hxC : resid F (lo x, hi x) = {C}) :
    lo x = 0 := by
  have hL := ASTAux.Q19.nodesLam_of_face hF
  obtain ⟨hxF, hxQ, hqx, -⟩ := ASTAux.Q19.ga_mem.1 hx
  by_contra hx0
  let S := (insert q (ASTAux.groupAt Q F q)).filter (fun v => lo v = 0 ∧ AST.Sub (lo v) (hi v) (lo x) (hi x))
  have hqS : q ∈ S := Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hq0, hqx⟩
  obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S (fun v => hi v - lo v) ⟨q, hqS⟩
  obtain ⟨hyI, hy0, hyx⟩ := Finset.mem_filter.1 hyS
  have hyF : y ∈ F := by
    rcases Finset.mem_insert.1 hyI with h | h
    · rw [h]; exact hQF hq
    · exact (ASTAux.Q19.ga_mem.1 h).1
  have hyq : AST.Sub (lo q) (hi q) (lo y) (hi y) := by
    rcases Finset.mem_insert.1 hyI with h | h
    · rw [h]; exact ⟨le_refl _, le_refl _⟩
    · exact (ASTAux.Q19.ga_mem.1 h).2.2.1
  have hGy : ASTAux.Q19.GQ Q F q (lo y, hi y) := by
    rcases Finset.mem_insert.1 hyI with h | h
    · left; rw [h]
    · right; exact ⟨y, h, rfl⟩
  have hGx : ASTAux.Q19.GQ Q F q (lo x, hi x) := Or.inr ⟨x, hx, rfl⟩
  have hne : (lo x, hi x) ≠ (lo y, hi y) := by
    intro h; apply hx0
    have h' : lo x = lo y := congrArg Prod.fst h
    rw [h']; exact hy0
  have hin : Inside (lo x, hi x) (lo y, hi y) := ⟨hne, hyx.1, hyx.2⟩
  obtain ⟨K, hK, hK1, hK2⟩ := ASTAux.Q19.exists_child hL (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hyF))
    (ASTAux.Q19.mem_ivs hxF) hin
  have hKy : Inside K (lo y, hi y) := hK.2.2.1
  have hGK : ASTAux.Q19.GQ Q F q K :=
    ASTAux.Q19.gq_up hF hGx hK.2.1 ⟨hK1, hK2⟩ ⟨le_trans hyq.1 hKy.2.1, le_trans hKy.2.2 hyq.2⟩
  have hKq : K ≠ (lo q, hi q) := by
    intro h
    rw [h] at hKy
    exact hKy.1 (Prod.ext (le_antisymm hyq.1 hKy.2.1) (le_antisymm hKy.2.2 hyq.2))
  obtain ⟨z, hzG, rfl⟩ := ASTAux.Q19.gq_vertex hGK hKq
  obtain ⟨hzF, hzQ, -, -⟩ := ASTAux.Q19.ga_mem.1 hzG
  have hz0 : lo z ≠ 0 := by
    intro hz0
    have hzS : z ∈ S := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hzG, hz0, hK1, hK2⟩
    have h1 := hymin z hzS
    have h2 : hi z - lo z < hi y - lo y := ASTAux.Q19.inside_len hKy (hF.1 z hzF).1.1
    omega
  have hrx : rankOf L pos cL cR BL BR BX BY none (resid F (lo x, hi x)) = some (0, evPos L pos none C) := by
    rw [hxC]; exact rank_marked hCE hm
  have hrxv : ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo x, hi x)) = (0, evPos L pos none C) := by
    unfold ASTAux.Q19.rkv; rw [hrx]; rfl
  -- every group node above `x` has rank class 0
  have hcls : ∀ W : ℕ × ℕ, ASTAux.Q19.GQ Q F q W → W ∈ ivs F → Inside (lo x, hi x) W ∨ W = (lo x, hi x) →
      (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F W)).1 = 0 := by
    intro W hW _ hWx
    rcases hWx with hWx | hWx
    · have hlt := ASTAux.Q19.gq_mono hF hT hQF hq hN _ W (lo x, hi x) hW hGx hWx rfl
      rw [hrxv] at hlt
      rcases hlt with h | h
      · exact absurd h (Nat.not_lt_zero _)
      · exact h.1
    · rw [hWx, hrxv]
  have hzx : Inside (lo x, hi x) (lo z, hi z) ∨ (lo z, hi z) = (lo x, hi x) := by
    by_cases h : (lo z, hi z) = (lo x, hi x)
    · exact Or.inr h
    · exact Or.inl ⟨fun h' => h h'.symm, hK1, hK2⟩
  have hz0r := hcls (lo z, hi z) hGK hK.2.1 hzx
  have hrz : rankOf L pos cL cR BL BR BX BY none (resid F (lo z, hi z)) =
      some (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo z, hi z))) :=
    ASTAux.Q19.nr_rank_some hT hL (ASTAux.Q19.mem_ivs hzF)
  obtain ⟨D, hDE, -, hD⟩ := rank0_even hrz hz0r
  have hslot := (ASTAux.Q19.normal_edge hN hzF hzQ hK).2 ⟨D, hDE, hD⟩
  have hyr : ¬ ((lo y, hi y).2 = n / 2 + 1 ∧ (lo y, hi y).1 ≠ 0) := fun h => h.2 hy0
  by_cases hown : 0 ∈ ownCells F (lo y, hi y)
  · by_cases hP0 : (setP L pos).card = 0
    · exact ASTAux.Q19.vertex_ne_root (hF.1 y hyF)
        (ASTAux.Q19.owner_first_root hL hT hP0 (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hyF)) hown)
    · have hpos : 0 < ((setP L pos).card + 1) / 2 := by omega
      have hlam := ASTAux.Q19.owner_first_lam1 hL hT (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hyF)) hown
        ⟨0, hpos⟩ rfl
      have hyx' : Inside (lo x, hi x) (lo y, hi y) := hin
      have hy0r := hcls (lo y, hi y) hGy (ASTAux.Q19.mem_ivs hyF) (Or.inl hyx')
      have hry : rankOf L pos cL cR BL BR BX BY none (resid F (lo y, hi y)) =
          some (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo y, hi y))) :=
        ASTAux.Q19.nr_rank_some hT hL (ASTAux.Q19.mem_ivs hyF)
      obtain ⟨D', hD'E, -, hD'⟩ := rank0_even hry hy0r
      exact ASTAux.unitL_not_even ⟨0, hpos⟩ ⟨D', hD'E, by rw [← hlam]; exact hD'⟩
  · have hpref := ASTAux.Q19.pref_zero hyr hown
    have hs : slotOf F (lo y, hi y) (lo z, hi z) = 0 := by rw [hslot, hpref]
    exact hz0 (ASTAux.Q19.slot0_contains_first hL hK hy0 hown hs)

/-- 7.3 (A), right side (mirror): -/
theorem spine_right {F Q : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F)
    (hT : IsWTree n L pos cL cR (ivs F) (resid F)) (hQF : Q ⊆ F)
    (hN : NormalAt L pos cL cR BL BR BX BY none Q F) {q : AV t (n / 2)} (hq : q ∈ Q) (hq1 : hi q = n / 2 + 1)
    {x : AV t (n / 2)} (hx : x ∈ ASTAux.groupAt Q F q)
    {C : Fin t} (hCE : C ∈ setE L pos) (hm : C ∈ BX ∨ C ∈ BY) (hxC : resid F (lo x, hi x) = {C}) :
    hi x = n / 2 + 1 := by
  have hL := ASTAux.Q19.nodesLam_of_face hF
  obtain ⟨hxF, hxQ, hqx, -⟩ := ASTAux.Q19.ga_mem.1 hx
  by_contra hx1
  let S := (insert q (ASTAux.groupAt Q F q)).filter
    (fun v => hi v = n / 2 + 1 ∧ AST.Sub (lo v) (hi v) (lo x) (hi x))
  have hqS : q ∈ S := Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hq1, hqx⟩
  obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S (fun v => hi v - lo v) ⟨q, hqS⟩
  obtain ⟨hyI, hy1, hyx⟩ := Finset.mem_filter.1 hyS
  have hyF : y ∈ F := by
    rcases Finset.mem_insert.1 hyI with h | h
    · rw [h]; exact hQF hq
    · exact (ASTAux.Q19.ga_mem.1 h).1
  have hyq : AST.Sub (lo q) (hi q) (lo y) (hi y) := by
    rcases Finset.mem_insert.1 hyI with h | h
    · rw [h]; exact ⟨le_refl _, le_refl _⟩
    · exact (ASTAux.Q19.ga_mem.1 h).2.2.1
  have hGy : ASTAux.Q19.GQ Q F q (lo y, hi y) := by
    rcases Finset.mem_insert.1 hyI with h | h
    · left; rw [h]
    · right; exact ⟨y, h, rfl⟩
  have hGx : ASTAux.Q19.GQ Q F q (lo x, hi x) := Or.inr ⟨x, hx, rfl⟩
  have hne : (lo x, hi x) ≠ (lo y, hi y) := by
    intro h; apply hx1
    have h' : hi x = hi y := congrArg Prod.snd h
    rw [h']; exact hy1
  have hin : Inside (lo x, hi x) (lo y, hi y) := ⟨hne, hyx.1, hyx.2⟩
  obtain ⟨K, hK, hK1, hK2⟩ := ASTAux.Q19.exists_child hL (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hyF))
    (ASTAux.Q19.mem_ivs hxF) hin
  have hKy : Inside K (lo y, hi y) := hK.2.2.1
  have hGK : ASTAux.Q19.GQ Q F q K :=
    ASTAux.Q19.gq_up hF hGx hK.2.1 ⟨hK1, hK2⟩ ⟨le_trans hyq.1 hKy.2.1, le_trans hKy.2.2 hyq.2⟩
  have hKq : K ≠ (lo q, hi q) := by
    intro h
    rw [h] at hKy
    exact hKy.1 (Prod.ext (le_antisymm hyq.1 hKy.2.1) (le_antisymm hKy.2.2 hyq.2))
  obtain ⟨z, hzG, rfl⟩ := ASTAux.Q19.gq_vertex hGK hKq
  obtain ⟨hzF, hzQ, -, -⟩ := ASTAux.Q19.ga_mem.1 hzG
  have hz1 : hi z ≠ n / 2 + 1 := by
    intro hz1
    have hzS : z ∈ S := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hzG, hz1, hK1, hK2⟩
    have h1 := hymin z hzS
    have h2 : hi z - lo z < hi y - lo y := ASTAux.Q19.inside_len hKy (hF.1 z hzF).1.1
    omega
  have hrx : rankOf L pos cL cR BL BR BX BY none (resid F (lo x, hi x)) = some (0, evPos L pos none C) := by
    rw [hxC]; exact rank_marked hCE hm
  have hrxv : ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo x, hi x)) = (0, evPos L pos none C) := by
    unfold ASTAux.Q19.rkv; rw [hrx]; rfl
  have hcls : ∀ W : ℕ × ℕ, ASTAux.Q19.GQ Q F q W → W ∈ ivs F → Inside (lo x, hi x) W ∨ W = (lo x, hi x) →
      (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F W)).1 = 0 := by
    intro W hW _ hWx
    rcases hWx with hWx | hWx
    · have hlt := ASTAux.Q19.gq_mono hF hT hQF hq hN _ W (lo x, hi x) hW hGx hWx rfl
      rw [hrxv] at hlt
      rcases hlt with h | h
      · exact absurd h (Nat.not_lt_zero _)
      · exact h.1
    · rw [hWx, hrxv]
  have hzx : Inside (lo x, hi x) (lo z, hi z) ∨ (lo z, hi z) = (lo x, hi x) := by
    by_cases h : (lo z, hi z) = (lo x, hi x)
    · exact Or.inr h
    · exact Or.inl ⟨fun h' => h h'.symm, hK1, hK2⟩
  have hz0r := hcls (lo z, hi z) hGK hK.2.1 hzx
  have hrz : rankOf L pos cL cR BL BR BX BY none (resid F (lo z, hi z)) =
      some (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo z, hi z))) :=
    ASTAux.Q19.nr_rank_some hT hL (ASTAux.Q19.mem_ivs hzF)
  obtain ⟨D, hDE, -, hD⟩ := rank0_even hrz hz0r
  have hslot := (ASTAux.Q19.normal_edge hN hzF hzQ hK).2 ⟨D, hDE, hD⟩
  have hyl : lo y ≠ 0 := by
    intro h0
    exact (hF.1 y hyF).1.2.2 ⟨h0, hy1⟩
  by_cases hown : n / 2 ∈ ownCells F (lo y, hi y)
  · by_cases hM0 : (setM L pos).card = 0
    · exact ASTAux.Q19.vertex_ne_root (hF.1 y hyF)
        (ASTAux.Q19.owner_last_root hL hT hM0 (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hyF)) hown)
    · have hpos : 0 < ((setM L pos).card + 1) / 2 := by omega
      have hrho := ASTAux.Q19.owner_last_rho1 hL hT (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hyF)) hown
        ⟨0, hpos⟩ rfl
      have hy0r := hcls (lo y, hi y) hGy (ASTAux.Q19.mem_ivs hyF) (Or.inl hin)
      have hry : rankOf L pos cL cR BL BR BX BY none (resid F (lo y, hi y)) =
          some (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo y, hi y))) :=
        ASTAux.Q19.nr_rank_some hT hL (ASTAux.Q19.mem_ivs hyF)
      obtain ⟨D', hD'E, -, hD'⟩ := rank0_even hry hy0r
      exact ASTAux.unitR_not_even ⟨0, hpos⟩ ⟨D', hD'E, by rw [← hrho]; exact hD'⟩
  · have hno0 : 0 ∉ ownCells F (lo y, hi y) := by
      intro h
      unfold ownCells at h
      have := (Finset.mem_filter.1 h).1
      rw [Finset.mem_Ico] at this
      exact hyl (by simp only at this; omega)
    have hpref := ASTAux.Q19.pref_right_last (F := F) (I := (lo y, hi y)) ⟨hy1, hyl⟩ hown (Or.inl hno0)
    have hs : slotOf F (lo y, hi y) (lo z, hi z) = width F (lo y, hi y) := by rw [hslot, hpref]
    exact hz1 (ASTAux.Q19.lastslot_contains_last hL hK hy1 hown hs)

/-- The mark lemma when `Q` misses an even `Y`-coordinate `(C, Y)` of `B`. -/
theorem caseY (hC1 : ClaimC1) {gX gY : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) (hFn : IsNewFacet n L pos cL cR gX gY BL BR BX BY F)
    (hQF : Q ⊆ F) (hN : NormalAt L pos cL cR BL BR BX BY none Q F) {C : Fin t} (hCB : C ∈ BY)
    (hmiss : ∀ v ∈ Q, fY v C = none) :
    ∃ x ∈ F, x ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
  have hF := ASTAux.Q19.facet_face hFn.1
  have hT := ASTAux.facet_wtree hC1 hA hFn.1
  have hCE : C ∈ setE L pos := hB.2.2.2 hCB
  obtain ⟨w, hw, hwC⟩ := hFn.2.2.2.2 C hCB
  have hCw : C ∈ prim w := ASTAux.fY_mem_prim (hF.1 w hw) hwC
  obtain ⟨x, hx, hxC⟩ := even_node hF hT hCE hw hCw
  have hCx : C ∈ prim x := ASTAux.resid_sub_prim hF hx (ASTAux.Q19.vertex_ne_root (hF.1 x hx))
    (by rw [hxC]; exact Finset.mem_singleton_self C)
  have hleft : lo x = 0 → False := by
    intro hx0
    rcases cont hF hx hxC hw hCw with h | h
    · rw [h] at hwC; exact hwC (noY_of_left (hF.1 x hx) hx0 C)
    · have h1 : lo w ≤ lo x := h.2.1
      have hw0 : lo w = 0 := by omega
      exact hwC (noY_of_left (hF.1 w hw) hw0 C)
  by_cases hxQ : x ∈ Q
  · exact absurd (left_of_noY (hF.1 x hx) hCx (hmiss x hxQ)) hleft
  rcases ASTAux.mem_group_or_root hF hQF hx hxQ with hR | ⟨q, hq, hxq⟩
  · exact root_case hF hT hQF hN hR hCE (Or.inr hCB) hxC
  · exfalso
    obtain ⟨-, -, hqx, -⟩ := ASTAux.Q19.ga_mem.1 hxq
    have hCq : C ∈ prim q := by
      by_cases hqx' : x = q
      · rw [← hqx']; exact hCx
      · exact ASTAux.prim_sub_of_sub hF hx (hQF hq) hqx' hqx hCx
    have hq0 := left_of_noY (hF.1 q (hQF hq)) hCq (hmiss q hq)
    exact hleft (spine_left hF hT hQF hN hq hq0 hxq hCE (Or.inr hCB) hxC)

/-- The mark lemma when `Q` misses an even `X`-coordinate `(C, X)` of `B` (mirror). -/
theorem caseX (hC1 : ClaimC1) {gX gY : Fin t → Bool} {Q F : Finset (AV t (n / 2))}
    (hA : OpenA n L pos) (hB : IsMarks L pos BL BR BX BY) (hFn : IsNewFacet n L pos cL cR gX gY BL BR BX BY F)
    (hQF : Q ⊆ F) (hN : NormalAt L pos cL cR BL BR BX BY none Q F) {C : Fin t} (hCB : C ∈ BX)
    (hmiss : ∀ v ∈ Q, fX v C = none) :
    ∃ x ∈ F, x ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
  have hF := ASTAux.Q19.facet_face hFn.1
  have hT := ASTAux.facet_wtree hC1 hA hFn.1
  have hCE : C ∈ setE L pos := hB.2.2.1 hCB
  obtain ⟨w, hw, hwC⟩ := hFn.2.2.2.1 C hCB
  have hCw : C ∈ prim w := ASTAux.fX_mem_prim (hF.1 w hw) hwC
  obtain ⟨x, hx, hxC⟩ := even_node hF hT hCE hw hCw
  have hCx : C ∈ prim x := ASTAux.resid_sub_prim hF hx (ASTAux.Q19.vertex_ne_root (hF.1 x hx))
    (by rw [hxC]; exact Finset.mem_singleton_self C)
  have hright : hi x = n / 2 + 1 → False := by
    intro hx1
    rcases cont hF hx hxC hw hCw with h | h
    · rw [h] at hwC; exact hwC (noX_of_right (hF.1 x hx) hx1 C)
    · have h1 : hi x ≤ hi w := h.2.2
      have h2 : hi w ≤ n / 2 + 1 := (hF.1 w hw).1.2.1
      have hw1 : hi w = n / 2 + 1 := by omega
      exact hwC (noX_of_right (hF.1 w hw) hw1 C)
  by_cases hxQ : x ∈ Q
  · exact absurd (right_of_noX (hF.1 x hx) hCx (hmiss x hxQ)) hright
  rcases ASTAux.mem_group_or_root hF hQF hx hxQ with hR | ⟨q, hq, hxq⟩
  · exact root_case hF hT hQF hN hR hCE (Or.inl hCB) hxC
  · exfalso
    obtain ⟨-, -, hqx, -⟩ := ASTAux.Q19.ga_mem.1 hxq
    have hCq : C ∈ prim q := by
      by_cases hqx' : x = q
      · rw [← hqx']; exact hCx
      · exact ASTAux.prim_sub_of_sub hF hx (hQF hq) hqx' hqx hCx
    have hq1 := right_of_noX (hF.1 q (hQF hq)) hCq (hmiss q hq)
    exact hright (spine_right hF hT hQF hN hq hq1 hxq hCE (Or.inl hCB) hxC)

end RSMKAux

namespace RSMKAux

open AST
open Classical

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
  {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem cont' {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {x : AV t (n / 2)} (hx : x ∈ F)
    {C : Fin t} (hCr : C ∈ resid F (lo x, hi x)) {v : AV t (n / 2)} (hv : v ∈ F) (hCv : C ∈ prim v) :
    v = x ∨ Inside (lo x, hi x) (lo v, hi v) := by
  by_cases hvx : v = x
  · exact Or.inl hvx
  right
  have hxr : (lo x, hi x) ≠ (0, n / 2 + 1) := ASTAux.Q19.vertex_ne_root (hF.1 x hx)
  have hCx : C ∈ prim x := ASTAux.resid_sub_prim hF hx hxr hCr
  have hne : (lo v, hi v) ≠ (lo x, hi x) := fun h => hvx (ASTAux.Q19.iv_inj hF hv hx h)
  rcases ASTAux.lam_of hF hv hx hvx with hp | hs | hs
  · exact absurd hCx (Finset.disjoint_left.1 (ASTAux.perp_disj hF hv hx hvx hp) hCv)
  · exact ⟨fun h => hne h.symm, hs.1, hs.2⟩
  · exfalso
    exact ASTAux.resid_not_inside hv ⟨hne, hs.1, hs.2⟩ hCr hCv

/-- A cycle of a node's label held by a vertex `v`: the node is a vertex interval contained in `v`. -/
theorem held {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {I : ℕ × ℕ} (hI : I ∈ nodes F)
    {C : Fin t} (hCr : C ∈ resid F I) {v : AV t (n / 2)} (hv : v ∈ F) (hCv : C ∈ prim v) :
    I ∈ ivs F ∧ (I = (lo v, hi v) ∨ Inside I (lo v, hi v)) := by
  rcases ASTAux.Q19.mem_nodes hI with hr | hiv
  · exfalso
    rw [hr] at hCr
    exact ASTAux.Q19.nr_root_resid hCr hv (ASTAux.iv_inside_root hF hv) hCv
  · obtain ⟨x, hx, hxI⟩ := ASTAux.Q19.nr_ivs_cases hiv
    rw [← hxI] at hCr ⊢
    refine ⟨ASTAux.Q19.mem_ivs hx, ?_⟩
    rcases cont' hF hx hCr hv hCv with h | h
    · left; rw [h]
    · right; exact h

theorem rec_mem {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {v : AV t (n / 2)} (hv : v ∈ F)
    {j : Fin (((setP L pos).card + 1) / 2)} (hrec : restr (setP L pos) (fX v) = cL.mem j) {C : Fin t}
    (hC : C ∈ dom (cL.mem j)) : C ∈ prim v := by
  have h1 := ASTAux.Q19.ne_none_of_dom hC
  rw [← hrec] at h1
  unfold restr at h1
  split_ifs at h1 with hCP
  · exact ASTAux.fX_mem_prim (hF.1 v hv) h1
  · exact absurd rfl h1

theorem rec_not_mem {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {v : AV t (n / 2)} (hv : v ∈ F)
    (hvl : lo v = 0) {j k : Fin (((setP L pos).card + 1) / 2)} (hrec : restr (setP L pos) (fX v) = cL.mem j)
    (hjk : j < k) {C : Fin t} (hC : C ∈ unitOf cL k) : C ∉ prim v := by
  intro hCv
  have hCP : C ∈ setP L pos := ASTAux.Q19.unitOf_sub_S cL k hC
  have hdom : dom (fX v) = prim v := ((hF.1 v hv).2.2.1 hvl).2.1
  have h1 : fX v C ≠ none := ASTAux.Q19.ne_none_of_dom (by rw [hdom]; exact hCv)
  have h2 : restr (setP L pos) (fX v) C ≠ none := by unfold restr; rw [if_pos hCP]; exact h1
  rw [hrec] at h2
  exact Finset.disjoint_left.1 (ASTAux.unitOf_disj cL hjk) hC (ASTAux.Q19.mem_dom h2)

theorem fp_eq {gX gY : Fin t → Bool} {F : Finset (AV t (n / 2))} (hFf : IsPieceFacet n L pos cL cR gX gY F)
    {v : AV t (n / 2)} (hv : v ∈ F) (hvl : lo v = 0) {j : Fin (((setP L pos).card + 1) / 2)}
    (hin : ∀ C ∈ unitOf cL j, C ∈ prim v)
    (hout : ∀ k : Fin (((setP L pos).card + 1) / 2), j < k → ∀ C ∈ unitOf cL k, C ∉ prim v) :
    restr (setP L pos) (fX v) = cL.mem j := by
  have hF := ASTAux.Q19.facet_face hFf
  obtain ⟨k0, hk0⟩ := ASTAux.facet_cond hFf hv hvl
  have hdom : dom (fX v) = prim v := ((hF.1 v hv).2.2.1 hvl).2.1
  have hfx : ∀ C, C ∈ setP L pos → C ∈ prim v → cL.mem k0 C ≠ none := by
    intro C hCP hCv
    rw [hk0]; unfold restr; rw [if_pos hCP]
    exact ASTAux.Q19.ne_none_of_dom (by rw [hdom]; exact hCv)
  have hk0j : k0 = j := by
    rcases lt_trichotomy k0 j with h | h | h
    · exfalso
      obtain ⟨C, hC⟩ := ASTAux.Q19.unitOf_nonempty cL j
      have hCP := ASTAux.Q19.unitOf_sub_S cL j hC
      exact Finset.disjoint_left.1 (ASTAux.unitOf_disj cL h) hC (ASTAux.Q19.mem_dom (hfx C hCP (hin C hC)))
    · exact h
    · exfalso
      obtain ⟨C, hC⟩ := ASTAux.Q19.unitOf_nonempty cL k0
      have hCd : C ∈ dom (cL.mem k0) := ASTAux.Q19.unitOf_sub_dom cL k0 hC
      apply hout k0 h C hC
      have h1 := ASTAux.Q19.ne_none_of_dom hCd
      rw [hk0] at h1
      unfold restr at h1
      split_ifs at h1 with hCP
      · exact ASTAux.fX_mem_prim (hF.1 v hv) h1
      · exact absurd rfl h1
  rw [← hk0, hk0j]

theorem notnew_of_uniqL {F : Finset (AV t (n / 2))} {x : AV t (n / 2)} {j : ℕ} (hjB : j ∈ BL)
    (hu : ∀ v ∈ F, ∀ hj : j < ((setP L pos).card + 1) / 2, IsLeft (lo v) →
      restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩ → v = x) :
    ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
  intro h
  obtain ⟨hj, v, hv, hvl, hvr⟩ := h.1 j hjB
  have hv' := Finset.mem_erase.1 hv
  exact hv'.1 (hu v hv'.2 hj hvl hvr)

/-- The rank class of `λ_(j+1)` equals that of `λ_(j+2)` when `j ∈ B_L` (suffix rule). -/
theorem cls_eq {j : ℕ} (hjB : j ∈ BL) :
    (if ∀ i, j ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3) =
    (if ∀ i, j + 1 ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then (1 : ℕ) else 3) := by
  have : (∀ i, j ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL) ↔
      (∀ i, j + 1 ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL) := by
    constructor
    · intro h i hi1 hi2; exact h i (by omega) hi2
    · intro h i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with h' | h'
      · rw [← h']; exact hjB
      · exact h i h' hi2
  by_cases h1 : ∀ i, j ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL
  · rw [if_pos h1, if_pos (this.1 h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (this.2 h))]

theorem footL (hC1 : ClaimC1) : MarkFootL := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F hA hB hFn hQF hQ hN
  have hFf := hFn.1
  have hF := ASTAux.Q19.facet_face hFf
  have hT := ASTAux.facet_wtree hC1 hA hFf
  have hL := ASTAux.Q19.nodesLam_of_face hF
  obtain ⟨j, hjB, hjm⟩ : ∃ j ∈ BL, ¬ ∃ hj : j < ((setP L pos).card + 1) / 2,
      ∃ v ∈ Q, IsLeft (lo v) ∧ restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩ := by
    by_contra hc; apply hQ; intro j hj; by_contra h; exact hc ⟨j, hj, h⟩
  obtain ⟨hj, w, hw, hwl, hwr⟩ := hFn.2.1 j hjB
  -- recorders are outside Q
  have hrecQ : ∀ v ∈ F, lo v = 0 → restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩ → v ∉ Q :=
    fun v _ hvl hvr hvQ => hjm ⟨hj, v, hvQ, hvl, hvr⟩
  -- the node A_j
  obtain ⟨I0, hI0, hI0r⟩ := ASTAux.Q19.label_node_exists hT (ASTAux.Q19.unitL_mem_labels (cR := cR) ⟨j, hj⟩)
  obtain ⟨C0, hC0⟩ := ASTAux.Q19.unitOf_nonempty cL ⟨j, hj⟩
  have hC0w : C0 ∈ prim w := rec_mem hF hw hwr (ASTAux.Q19.unitOf_sub_dom cL _ hC0)
  have hC0r : C0 ∈ resid F I0 := by rw [hI0r]; exact hC0
  obtain ⟨hI0iv, -⟩ := held hF hI0 hC0r hw hC0w
  obtain ⟨x0, hx0, hx0I⟩ := ASTAux.Q19.nr_ivs_cases hI0iv
  subst hx0I
  have hx0l : lo x0 = 0 := hT.2.2.2.2.1 ⟨j, hj⟩ (lo x0, hi x0) hI0 hI0r

  have hT4 : ∀ k : Fin (((setP L pos).card + 1) / 2), ⟨j, hj⟩ < k → ∀ I ∈ nodes F,
      resid F I = unitOf cL k → Inside (lo x0, hi x0) I :=
    fun k hk I hI hIr => hT.2.2.2.2.2.1 ⟨j, hj⟩ k hk (lo x0, hi x0) hI0 I hI hI0r hIr

  have hA : ∀ k : Fin (((setP L pos).card + 1) / 2), ⟨j, hj⟩ < k → ∀ C ∈ unitOf cL k, ∀ v ∈ F, C ∈ prim v →
      ∃ I ∈ nodes F, resid F I = unitOf cL k ∧ Inside (lo x0, hi x0) I ∧ (I = (lo v, hi v) ∨ Inside I (lo v, hi v)) := by
    intro k hk C hC v hv hCv
    obtain ⟨I, hI, hIr⟩ := ASTAux.Q19.label_node_exists hT (ASTAux.Q19.unitL_mem_labels (cR := cR) k)
    have hCr : C ∈ resid F I := by rw [hIr]; exact hC
    exact ⟨I, hI, hIr, hT4 k hk I hI hIr, (held hF hI hCr hv hCv).2⟩
  -- x0 records f_(j+1)
  have hin0 : ∀ v ∈ F, AST.Sub (lo v) (hi v) (lo x0) (hi x0) → ∀ C ∈ unitOf cL ⟨j, hj⟩, C ∈ prim v := by
    intro v hv hs C hC
    have hCx : C ∈ prim x0 := ASTAux.resid_sub_prim hF hx0 (ASTAux.Q19.vertex_ne_root (hF.1 x0 hx0))
      (by rw [hI0r]; exact hC)
    by_cases hvx : v = x0
    · rw [hvx]; exact hCx
    · exact ASTAux.prim_sub_of_sub hF hx0 hv (Ne.symm hvx) hs hCx
  have hx0rec : restr (setP L pos) (fX x0) = cL.mem ⟨j, hj⟩ := by
    refine fp_eq hFf hx0 hx0l (hin0 x0 hx0 ⟨le_refl _, le_refl _⟩) ?_
    intro k hk C hC hCx
    obtain ⟨I, -, -, hIin, hIv⟩ := hA k hk C hC x0 hx0 hCx
    rcases hIv with h | h
    · exact hIin.1 h.symm
    · exact ASTAux.inside_antisymm hIin h
  have hx0Q : x0 ∉ Q := hrecQ x0 hx0 hx0l hx0rec
  -- every recorder contains A_j
  have hrec_in : ∀ v ∈ F, restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩ → v = x0 ∨ Inside (lo x0, hi x0) (lo v, hi v) :=
    fun v hv hvr => cont' hF hx0 hC0r hv (rec_mem hF hv hvr (ASTAux.Q19.unitOf_sub_dom cL _ hC0))
  -- the parent of A_j
  obtain ⟨p, hp⟩ := ASTAux.Q19.parent_exists hL (ASTAux.Q19.mem_ivs hx0)
  -- (U) if no recorder contains the parent strictly or equally, x0 is the only recorder
  have hdone : (∀ v ∈ F, lo v = 0 → restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩ → ¬ (p = (lo v, hi v) ∨ Inside p (lo v, hi v))) →
      ∃ x ∈ F, x ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
    intro hno
    refine ⟨x0, hx0, hx0Q, notnew_of_uniqL hjB ?_⟩
    intro v hv hj' hvl hvr
    rcases hrec_in v hv hvr with h | h
    · exact h
    · exfalso
      exact hno v hv hvl hvr (ASTAux.Q19.parent_sub hL hp (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hv)) h)
  have hpN : p ∈ nodes F := hp.1
  by_cases hpr : p = (0, n / 2 + 1)
  · apply hdone
    intro v hv _ _ h
    have hvr := ASTAux.iv_inside_root hF hv
    rw [hpr] at h
    rcases h with h | h
    · exact hvr.1 h.symm
    · exact hvr.1 (Prod.ext (le_antisymm h.2.1 hvr.2.1) (le_antisymm hvr.2.2 h.2.2))
  -- p is a vertex y
  have hpiv : p ∈ ivs F := by
    rcases ASTAux.Q19.mem_nodes hpN with h | h
    · exact absurd h hpr
    · exact h
  obtain ⟨y, hy, rfl⟩ := ASTAux.Q19.nr_ivs_cases hpiv
  have hyx : Inside (lo x0, hi x0) (lo y, hi y) := hp.2.2.1
  have hyl : lo y = 0 := by have := hyx.2.1; omega
  have hyr : hi y ≠ n / 2 + 1 := fun h => (hF.1 y hy).1.2.2 ⟨hyl, h⟩
  have hnoN : (lo y, hi y) ≠ (0, n / 2 + 1) ∨ setN L pos = ∅ := Or.inl hpr
  have hrx0 : rankOf L pos cL cR BL BR BX BY none (resid F (lo x0, hi x0)) =
      some (if ∀ i, j ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3, ((setP L pos).card + 1) / 2 - j) := by
    rw [hI0r]; exact ASTAux.rank_unitL ⟨j, hj⟩
  have hry := ASTAux.Q19.nr_rank_some (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := none) hT hL hpiv
  have hnl0 := (ASTAux.Q19.normal_edge hN hx0 hx0Q hp).1 _ _ hry hrx0
  have hyN : (lo y, hi y) ∈ nodes F := hpN

  have hnotlow : ∀ k : Fin (((setP L pos).card + 1) / 2), resid F (lo y, hi y) = unitOf cL k → ¬ k ≤ ⟨j, hj⟩ := by
    intro k hk hkj
    rcases Nat.eq_or_lt_of_le (show k.val ≤ j from hkj) with h | h
    · have hkeq : k = ⟨j, hj⟩ := Fin.ext h
      rw [hkeq, ← hI0r] at hk
      exact hyx.1 (ASTAux.Q19.node_inj hT hI0 hyN hk.symm)
    · exact ASTAux.inside_antisymm hyx (hT.2.2.2.2.2.1 k ⟨j, hj⟩ (Fin.mk_lt_mk.2 h) (lo y, hi y) hyN (lo x0, hi x0) hI0 hk hI0r)
  have hnotR : ∀ k : Fin (((setM L pos).card + 1) / 2), resid F (lo y, hi y) ≠ unitOf cR k :=
    fun k hk => hyr (hT.2.2.2.2.2.2.1 k (lo y, hi y) hyN hk)
  by_cases hjl : j + 1 < ((setP L pos).card + 1) / 2
  · -- the node A_(j+1)
    let k1 : Fin (((setP L pos).card + 1) / 2) := ⟨j + 1, hjl⟩
    have hk1 : (⟨j, hj⟩ : Fin (((setP L pos).card + 1) / 2)) < k1 := Fin.mk_lt_mk.2 (by omega)
    obtain ⟨I1, hI1, hI1r⟩ := ASTAux.Q19.label_node_exists hT (ASTAux.Q19.unitL_mem_labels (cR := cR) k1)
    have hxI1 : Inside (lo x0, hi x0) I1 := hT4 k1 hk1 I1 hI1 hI1r

    have habove : ∀ k : Fin (((setP L pos).card + 1) / 2), ⟨j, hj⟩ < k → ∀ I ∈ nodes F, resid F I = unitOf cL k →
        I = I1 ∨ Inside I1 I := by
      intro k hk I hI hIr
      rcases Nat.eq_or_lt_of_le (show j + 1 ≤ k.val from hk) with h | h
      · left
        have hkeq : k = k1 := Fin.ext h.symm
        rw [hkeq, ← hI1r] at hIr
        exact ASTAux.Q19.node_inj hT hI hI1 hIr
      · right
        exact hT.2.2.2.2.2.1 k1 k (Fin.mk_lt_mk.2 h) I1 hI1 I hI hI1r hIr
    -- a vertex u ⊇ A_j strictly inside A_(j+1) records f_(j+1)
    have hrecu : ∀ u ∈ F, lo u ≤ lo x0 → hi x0 ≤ hi u → Inside (lo u, hi u) I1 →
        restr (setP L pos) (fX u) = cL.mem ⟨j, hj⟩ := by
      intro u hu h1 h2 huI
      refine fp_eq hFf hu (by omega) (hin0 u hu ⟨h1, h2⟩) ?_
      intro k hk C hC hCu
      obtain ⟨I, hI, hIr, -, hIu⟩ := hA k hk C hC u hu hCu
      rcases habove k hk I hI hIr with e | e
      · rcases hIu with e' | e'
        · exact huI.1 (e'.symm.trans e)
        · rw [e] at e'; exact ASTAux.inside_antisymm e' huI
      · rcases hIu with e' | e'
        · rw [e'] at e; exact ASTAux.inside_antisymm e huI
        · exact ASTAux.inside_antisymm (ASTAux.inside_trans e e') huI
    -- the rank of A_(j+1)
    have hrI1 : rankOf L pos cL cR BL BR BX BY none (resid F I1) =
        some (if ∀ i, j + 1 ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3,
          ((setP L pos).card + 1) / 2 - (j + 1)) := by
      rw [hI1r]; exact ASTAux.rank_unitL k1

    have hmono : ∀ k : ℕ, ∀ u ∈ F, (n / 2 + 1) - (hi u - lo u) = k → lo u ≤ lo x0 → hi x0 ≤ hi u →
        Inside (lo u, hi u) I1 →
        ¬ RankLt (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo u, hi u)))
          (if ∀ i, j + 1 ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3,
            ((setP L pos).card + 1) / 2 - (j + 1)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro u hu hk h1 h2 huI
        have huQ : u ∉ Q := hrecQ u hu (by omega) (hrecu u hu h1 h2 huI)
        obtain ⟨pu, hpu⟩ := ASTAux.Q19.parent_exists hL (ASTAux.Q19.mem_ivs hu)
        have hru := ASTAux.Q19.nr_rank_some (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := none) hT hL
          (ASTAux.Q19.mem_ivs hu)
        rcases ASTAux.Q19.parent_sub hL hpu hI1 huI with e | e
        · rw [e] at hpu
          exact (ASTAux.Q19.normal_edge hN hu huQ hpu).1 _ _ hrI1 hru
        · have hpuiv : pu ∈ ivs F := ASTAux.Q19.inside_node_ivs hL hpu.1 e hI1
          obtain ⟨u', hu', rfl⟩ := ASTAux.Q19.nr_ivs_cases hpuiv
          have hin' : Inside (lo u, hi u) (lo u', hi u') := hpu.2.2.1
          have hlen : hi u - lo u < hi u' - lo u' := ASTAux.Q19.inside_len hin' (hF.1 u hu).1.1
          have hb' := (hF.1 u' hu').1.2.1
          have hb := (hF.1 u hu).1.2.1
          have ih' := ih ((n / 2 + 1) - (hi u' - lo u')) (by omega) u' hu' rfl
            (le_trans hin'.2.1 h1) (le_trans h2 hin'.2.2) e
          have hru' := ASTAux.Q19.nr_rank_some (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := none) hT hL hpuiv
          have hnl := (ASTAux.Q19.normal_edge hN hu huQ hpu).1 _ _ hru' hru
          exact ASTAux.Q19.rank_trans ih' hnl
    rcases ASTAux.Q19.parent_sub hL hp hI1 hxI1 with e | e
    · -- the parent of A_j is A_(j+1): A_j is the only recorder
      apply hdone
      intro v hv hvl hvr hyv
      obtain ⟨C1, hC1⟩ := ASTAux.Q19.unitOf_nonempty cL k1
      have hC1y : C1 ∈ prim y := ASTAux.resid_sub_prim hF hy (ASTAux.Q19.vertex_ne_root (hF.1 y hy))
        (by rw [e, hI1r]; exact hC1)
      have hC1v : C1 ∈ prim v := by
        rcases hyv with h' | h'
        · rw [ASTAux.Q19.iv_inj hF hv hy h'.symm]; exact hC1y
        · exact ASTAux.prim_sub_of_sub hF hy hv (fun e' => h'.1 (by rw [e'])) ⟨h'.2.1, h'.2.2⟩ hC1y
      exact rec_not_mem hF hv hvl hvr hk1 hC1 hC1v
    · -- y lies strictly between A_j and A_(j+1): ranks squeeze y's label
      exfalso
      have hm := hmono _ y hy rfl hyx.2.1 hyx.2.2 e
      have hyrec := hrecu y hy hyx.2.1 hyx.2.2 e
      rcases ASTAux.Q19.node_label_cases hT hyN hnoN with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨D, hDE, hD⟩
      · by_cases hkj : k ≤ ⟨j, hj⟩
        · exact hnotlow k hk hkj
        · obtain ⟨C, hC⟩ := ASTAux.Q19.unitOf_nonempty cL k
          have hCy : C ∈ prim y := ASTAux.resid_sub_prim hF hy (ASTAux.Q19.vertex_ne_root (hF.1 y hy))
            (by rw [hk]; exact hC)
          exact rec_not_mem hF hy hyl hyrec (not_le.1 hkj) hC hCy
      · exact hnotR k hk
      · -- an even label has an even class; the two λ's have the same odd class
        have hce := cls_eq (L := L) (pos := pos) hjB
        have hrD : ∃ e, rankOf L pos cL cR BL BR BX BY none (resid F (lo y, hi y)) = some (e, evPos L pos none D) ∧
            (e = 0 ∨ e = 2) := by
          rw [hD]
          by_cases hDm : D ∈ BX ∨ D ∈ BY
          · exact ⟨0, rank_marked hDE hDm, Or.inl rfl⟩
          · push_neg at hDm
            exact ⟨2, ASTAux.Q19.rank_even_unmarked hDE hDm.1 hDm.2, Or.inr rfl⟩
        obtain ⟨e', he', he'2⟩ := hrD
        rw [hry] at he'
        have hyv : ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo y, hi y)) = (e', evPos L pos none D) :=
          Option.some.inj he'
        rw [hyv] at hm hnl0
        rw [← hce] at hm
        unfold RankLt at hm hnl0
        simp only at hm hnl0
        split_ifs at hm hnl0 <;> omega
  · -- j + 1 = l: the parent y of A_(l-1) is labelled by a marked even of the root group
    have hout0 : ∀ k : Fin (((setP L pos).card + 1) / 2), ⟨j, hj⟩ < k → False := by
      intro k hk
      have := k.isLt
      have : j < k.val := hk
      omega
    have hyrec : restr (setP L pos) (fX y) = cL.mem ⟨j, hj⟩ :=
      fp_eq hFf hy hyl (hin0 y hy ⟨hyx.2.1, hyx.2.2⟩) (fun k hk => absurd (hout0 k hk) id)
    have hyQ : y ∉ Q := hrecQ y hy hyl hyrec
    rcases ASTAux.Q19.node_label_cases hT hyN hnoN with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨D, hDE, hD⟩
    · exact absurd (by by_contra hkj; exact hout0 k (not_le.1 hkj)) (hnotlow k hk)
    · exact absurd hk (hnotR k)
    · have hDm : D ∈ BX ∨ D ∈ BY := by
        by_contra hDm
        push_neg at hDm
        have hrD := ASTAux.Q19.rank_even_unmarked (cL := cL) (cR := cR) (BL := BL) (BR := BR) (star := none) hDE hDm.1 hDm.2
        rw [← hD, hry] at hrD
        have hyv := Option.some.inj hrD
        rw [hyv] at hnl0
        have hc1 : (∀ i, j ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL) := by
          intro i hi1 hi2
          have : i = j := by omega
          rw [this]; exact hjB
        rw [if_pos hc1] at hnl0
        exact hnl0 (Or.inl (by norm_num))
      have hyR : y ∈ rootGroup Q F := by
        refine Finset.mem_filter.2 ⟨hy, hyQ, ?_⟩
        intro q hq hqy
        have hqF := hQF hq
        have hqx : AST.Sub (lo q) (hi q) (lo x0) (hi x0) := ⟨le_trans hqy.1 hyx.2.1, le_trans hyx.2.2 hqy.2⟩
        have hql : lo q = 0 := by have := hqx.1; omega
        exact hrecQ q hqF hql (fp_eq hFf hqF hql (hin0 q hqF hqx) (fun k hk => absurd (hout0 k hk) id)) hq
      exact root_case hF hT hQF hN hyR hDE hDm hD

end RSMKAux

namespace RSMKAux

open AST
open Classical

variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
  {cR : MaxChainOn (setM L pos)} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem rec_memR {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {v : AV t (n / 2)} (hv : v ∈ F)
    {j : Fin (((setM L pos).card + 1) / 2)} (hrec : restr (setM L pos) (fY v) = cR.mem j) {C : Fin t}
    (hC : C ∈ dom (cR.mem j)) : C ∈ prim v := by
  have h1 := ASTAux.Q19.ne_none_of_dom hC
  rw [← hrec] at h1
  unfold restr at h1
  split_ifs at h1 with hCP
  · exact ASTAux.fY_mem_prim (hF.1 v hv) h1
  · exact absurd rfl h1

theorem rec_not_memR {F : Finset (AV t (n / 2))} (hF : IsAllocFace n L pos F) {v : AV t (n / 2)} (hv : v ∈ F)
    (hvl : hi v = n / 2 + 1) {j k : Fin (((setM L pos).card + 1) / 2)} (hrec : restr (setM L pos) (fY v) = cR.mem j)
    (hjk : j < k) {C : Fin t} (hC : C ∈ unitOf cR k) : C ∉ prim v := by
  intro hCv
  have hCP : C ∈ setM L pos := ASTAux.Q19.unitOf_sub_S cR k hC
  have hdom : dom (fY v) = prim v := ((hF.1 v hv).2.2.2.1 hvl).2.2
  have h1 : fY v C ≠ none := ASTAux.Q19.ne_none_of_dom (by rw [hdom]; exact hCv)
  have h2 : restr (setM L pos) (fY v) C ≠ none := by unfold restr; rw [if_pos hCP]; exact h1
  rw [hrec] at h2
  exact Finset.disjoint_left.1 (ASTAux.unitOf_disj cR hjk) hC (ASTAux.Q19.mem_dom h2)

theorem fp_eqR {gX gY : Fin t → Bool} {F : Finset (AV t (n / 2))} (hFf : IsPieceFacet n L pos cL cR gX gY F)
    {v : AV t (n / 2)} (hv : v ∈ F) (hvl : hi v = n / 2 + 1) {j : Fin (((setM L pos).card + 1) / 2)}
    (hin : ∀ C ∈ unitOf cR j, C ∈ prim v)
    (hout : ∀ k : Fin (((setM L pos).card + 1) / 2), j < k → ∀ C ∈ unitOf cR k, C ∉ prim v) :
    restr (setM L pos) (fY v) = cR.mem j := by
  have hF := ASTAux.Q19.facet_face hFf
  have hpc : restr (setM L pos) (fY v) ∈ Set.range cR.mem := by
    have h1 := hFf.1
    simp only [piece, Finset.mem_filter] at h1
    exact (h1.2 v hv).2.1 hvl
  obtain ⟨k0, hk0⟩ := hpc
  have hdom : dom (fY v) = prim v := ((hF.1 v hv).2.2.2.1 hvl).2.2
  have hfx : ∀ C, C ∈ setM L pos → C ∈ prim v → cR.mem k0 C ≠ none := by
    intro C hCP hCv
    rw [hk0]; unfold restr; rw [if_pos hCP]
    exact ASTAux.Q19.ne_none_of_dom (by rw [hdom]; exact hCv)
  have hk0j : k0 = j := by
    rcases lt_trichotomy k0 j with h | h | h
    · exfalso
      obtain ⟨C, hC⟩ := ASTAux.Q19.unitOf_nonempty cR j
      have hCP := ASTAux.Q19.unitOf_sub_S cR j hC
      exact Finset.disjoint_left.1 (ASTAux.unitOf_disj cR h) hC (ASTAux.Q19.mem_dom (hfx C hCP (hin C hC)))
    · exact h
    · exfalso
      obtain ⟨C, hC⟩ := ASTAux.Q19.unitOf_nonempty cR k0
      have hCd : C ∈ dom (cR.mem k0) := ASTAux.Q19.unitOf_sub_dom cR k0 hC
      apply hout k0 h C hC
      have h1 := ASTAux.Q19.ne_none_of_dom hCd
      rw [hk0] at h1
      unfold restr at h1
      split_ifs at h1 with hCP
      · exact ASTAux.fY_mem_prim (hF.1 v hv) h1
      · exact absurd rfl h1
  rw [← hk0, hk0j]

theorem notnew_of_uniqR {F : Finset (AV t (n / 2))} {x : AV t (n / 2)} {j : ℕ} (hjB : j ∈ BR)
    (hu : ∀ v ∈ F, ∀ hj : j < ((setM L pos).card + 1) / 2, IsRight (n / 2) (hi v) →
      restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩ → v = x) :
    ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
  intro h
  obtain ⟨hj, v, hv, hvl, hvr⟩ := h.2.1 j hjB
  have hv' := Finset.mem_erase.1 hv
  exact hv'.1 (hu v hv'.2 hj hvl hvr)

/-- The rank class of `λ_(j+1)` equals that of `λ_(j+2)` when `j ∈ B_L` (suffix rule). -/
theorem cls_eqR {j : ℕ} (hjB : j ∈ BR) :
    (if ∀ i, j ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3) =
    (if ∀ i, j + 1 ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then (1 : ℕ) else 3) := by
  have : (∀ i, j ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR) ↔
      (∀ i, j + 1 ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR) := by
    constructor
    · intro h i hi1 hi2; exact h i (by omega) hi2
    · intro h i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with h' | h'
      · rw [← h']; exact hjB
      · exact h i h' hi2
  by_cases h1 : ∀ i, j ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR
  · rw [if_pos h1, if_pos (this.1 h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (this.2 h))]

theorem footR (hC1 : ClaimC1) : MarkFootR := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F hA hB hFn hQF hQ hN
  have hFf := hFn.1
  have hF := ASTAux.Q19.facet_face hFf
  have hT := ASTAux.facet_wtree hC1 hA hFf
  have hL := ASTAux.Q19.nodesLam_of_face hF
  obtain ⟨j, hjB, hjm⟩ : ∃ j ∈ BR, ¬ ∃ hj : j < ((setM L pos).card + 1) / 2,
      ∃ v ∈ Q, IsRight (n / 2) (hi v) ∧ restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩ := by
    by_contra hc; apply hQ; intro j hj; by_contra h; exact hc ⟨j, hj, h⟩
  obtain ⟨hj, w, hw, hwl, hwr⟩ := hFn.2.2.1 j hjB
  -- recorders are outside Q
  have hrecQ : ∀ v ∈ F, hi v = n / 2 + 1 → restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩ → v ∉ Q :=
    fun v _ hvl hvr hvQ => hjm ⟨hj, v, hvQ, hvl, hvr⟩
  -- the node A_j
  obtain ⟨I0, hI0, hI0r⟩ := ASTAux.Q19.label_node_exists hT (ASTAux.Q19.unitR_mem_labels (cL := cL) ⟨j, hj⟩)
  obtain ⟨C0, hC0⟩ := ASTAux.Q19.unitOf_nonempty cR ⟨j, hj⟩
  have hC0w : C0 ∈ prim w := rec_memR hF hw hwr (ASTAux.Q19.unitOf_sub_dom cR _ hC0)
  have hC0r : C0 ∈ resid F I0 := by rw [hI0r]; exact hC0
  obtain ⟨hI0iv, -⟩ := held hF hI0 hC0r hw hC0w
  obtain ⟨x0, hx0, hx0I⟩ := ASTAux.Q19.nr_ivs_cases hI0iv
  subst hx0I
  have hx0l : hi x0 = n / 2 + 1 := hT.2.2.2.2.2.2.1 ⟨j, hj⟩ (lo x0, hi x0) hI0 hI0r

  have hT4 : ∀ k : Fin (((setM L pos).card + 1) / 2), ⟨j, hj⟩ < k → ∀ I ∈ nodes F,
      resid F I = unitOf cR k → Inside (lo x0, hi x0) I :=
    fun k hk I hI hIr => hT.2.2.2.2.2.2.2.1 ⟨j, hj⟩ k hk (lo x0, hi x0) hI0 I hI hI0r hIr

  have hA : ∀ k : Fin (((setM L pos).card + 1) / 2), ⟨j, hj⟩ < k → ∀ C ∈ unitOf cR k, ∀ v ∈ F, C ∈ prim v →
      ∃ I ∈ nodes F, resid F I = unitOf cR k ∧ Inside (lo x0, hi x0) I ∧ (I = (lo v, hi v) ∨ Inside I (lo v, hi v)) := by
    intro k hk C hC v hv hCv
    obtain ⟨I, hI, hIr⟩ := ASTAux.Q19.label_node_exists hT (ASTAux.Q19.unitR_mem_labels (cL := cL) k)
    have hCr : C ∈ resid F I := by rw [hIr]; exact hC
    exact ⟨I, hI, hIr, hT4 k hk I hI hIr, (held hF hI hCr hv hCv).2⟩
  -- x0 records f_(j+1)
  have hin0 : ∀ v ∈ F, AST.Sub (lo v) (hi v) (lo x0) (hi x0) → ∀ C ∈ unitOf cR ⟨j, hj⟩, C ∈ prim v := by
    intro v hv hs C hC
    have hCx : C ∈ prim x0 := ASTAux.resid_sub_prim hF hx0 (ASTAux.Q19.vertex_ne_root (hF.1 x0 hx0))
      (by rw [hI0r]; exact hC)
    by_cases hvx : v = x0
    · rw [hvx]; exact hCx
    · exact ASTAux.prim_sub_of_sub hF hx0 hv (Ne.symm hvx) hs hCx
  have hx0rec : restr (setM L pos) (fY x0) = cR.mem ⟨j, hj⟩ := by
    refine fp_eqR hFf hx0 hx0l (hin0 x0 hx0 ⟨le_refl _, le_refl _⟩) ?_
    intro k hk C hC hCx
    obtain ⟨I, -, -, hIin, hIv⟩ := hA k hk C hC x0 hx0 hCx
    rcases hIv with h | h
    · exact hIin.1 h.symm
    · exact ASTAux.inside_antisymm hIin h
  have hx0Q : x0 ∉ Q := hrecQ x0 hx0 hx0l hx0rec
  -- every recorder contains A_j
  have hrec_in : ∀ v ∈ F, restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩ → v = x0 ∨ Inside (lo x0, hi x0) (lo v, hi v) :=
    fun v hv hvr => cont' hF hx0 hC0r hv (rec_memR hF hv hvr (ASTAux.Q19.unitOf_sub_dom cR _ hC0))
  -- the parent of A_j
  obtain ⟨p, hp⟩ := ASTAux.Q19.parent_exists hL (ASTAux.Q19.mem_ivs hx0)
  -- (U) if no recorder contains the parent strictly or equally, x0 is the only recorder
  have hdone : (∀ v ∈ F, hi v = n / 2 + 1 → restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩ → ¬ (p = (lo v, hi v) ∨ Inside p (lo v, hi v))) →
      ∃ x ∈ F, x ∉ Q ∧ ¬ IsNew n L pos cL cR BL BR BX BY (F.erase x) := by
    intro hno
    refine ⟨x0, hx0, hx0Q, notnew_of_uniqR hjB ?_⟩
    intro v hv hj' hvl hvr
    rcases hrec_in v hv hvr with h | h
    · exact h
    · exfalso
      exact hno v hv hvl hvr (ASTAux.Q19.parent_sub hL hp (ASTAux.Q19.nr_ivs_nodes (ASTAux.Q19.mem_ivs hv)) h)
  have hpN : p ∈ nodes F := hp.1
  by_cases hpr : p = (0, n / 2 + 1)
  · apply hdone
    intro v hv _ _ h
    have hvr := ASTAux.iv_inside_root hF hv
    rw [hpr] at h
    rcases h with h | h
    · exact hvr.1 h.symm
    · exact hvr.1 (Prod.ext (le_antisymm h.2.1 hvr.2.1) (le_antisymm hvr.2.2 h.2.2))
  -- p is a vertex y
  have hpiv : p ∈ ivs F := by
    rcases ASTAux.Q19.mem_nodes hpN with h | h
    · exact absurd h hpr
    · exact h
  obtain ⟨y, hy, rfl⟩ := ASTAux.Q19.nr_ivs_cases hpiv
  have hyx : Inside (lo x0, hi x0) (lo y, hi y) := hp.2.2.1
  have hyb := (hF.1 y hy).1.2.1
  have hyl : hi y = n / 2 + 1 := by have := hyx.2.2; omega
  have hyr : lo y ≠ 0 := fun h => (hF.1 y hy).1.2.2 ⟨h, hyl⟩
  have hnoN : (lo y, hi y) ≠ (0, n / 2 + 1) ∨ setN L pos = ∅ := Or.inl hpr
  have hrx0 : rankOf L pos cL cR BL BR BX BY none (resid F (lo x0, hi x0)) =
      some (if ∀ i, j ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3, ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j) := by
    rw [hI0r]; exact ASTAux.rank_unitR ⟨j, hj⟩
  have hry := ASTAux.Q19.nr_rank_some (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := none) hT hL hpiv
  have hnl0 := (ASTAux.Q19.normal_edge hN hx0 hx0Q hp).1 _ _ hry hrx0
  have hyN : (lo y, hi y) ∈ nodes F := hpN

  have hnotlow : ∀ k : Fin (((setM L pos).card + 1) / 2), resid F (lo y, hi y) = unitOf cR k → ¬ k ≤ ⟨j, hj⟩ := by
    intro k hk hkj
    rcases Nat.eq_or_lt_of_le (show k.val ≤ j from hkj) with h | h
    · have hkeq : k = ⟨j, hj⟩ := Fin.ext h
      rw [hkeq, ← hI0r] at hk
      exact hyx.1 (ASTAux.Q19.node_inj hT hI0 hyN hk.symm)
    · exact ASTAux.inside_antisymm hyx (hT.2.2.2.2.2.2.2.1 k ⟨j, hj⟩ (Fin.mk_lt_mk.2 h) (lo y, hi y) hyN (lo x0, hi x0) hI0 hk hI0r)
  have hnotR : ∀ k : Fin (((setP L pos).card + 1) / 2), resid F (lo y, hi y) ≠ unitOf cL k :=
    fun k hk => hyr (hT.2.2.2.2.1 k (lo y, hi y) hyN hk)
  by_cases hjl : j + 1 < ((setM L pos).card + 1) / 2
  · -- the node A_(j+1)
    let k1 : Fin (((setM L pos).card + 1) / 2) := ⟨j + 1, hjl⟩
    have hk1 : (⟨j, hj⟩ : Fin (((setM L pos).card + 1) / 2)) < k1 := Fin.mk_lt_mk.2 (by omega)
    obtain ⟨I1, hI1, hI1r⟩ := ASTAux.Q19.label_node_exists hT (ASTAux.Q19.unitR_mem_labels (cL := cL) k1)
    have hxI1 : Inside (lo x0, hi x0) I1 := hT4 k1 hk1 I1 hI1 hI1r

    have habove : ∀ k : Fin (((setM L pos).card + 1) / 2), ⟨j, hj⟩ < k → ∀ I ∈ nodes F, resid F I = unitOf cR k →
        I = I1 ∨ Inside I1 I := by
      intro k hk I hI hIr
      rcases Nat.eq_or_lt_of_le (show j + 1 ≤ k.val from hk) with h | h
      · left
        have hkeq : k = k1 := Fin.ext h.symm
        rw [hkeq, ← hI1r] at hIr
        exact ASTAux.Q19.node_inj hT hI hI1 hIr
      · right
        exact hT.2.2.2.2.2.2.2.1 k1 k (Fin.mk_lt_mk.2 h) I1 hI1 I hI hI1r hIr
    -- a vertex u ⊇ A_j strictly inside A_(j+1) records f_(j+1)
    have hrecu : ∀ u ∈ F, lo u ≤ lo x0 → hi x0 ≤ hi u → Inside (lo u, hi u) I1 →
        restr (setM L pos) (fY u) = cR.mem ⟨j, hj⟩ := by
      intro u hu h1 h2 huI
      have hub := (hF.1 u hu).1.2.1
      refine fp_eqR hFf hu (by omega) (hin0 u hu ⟨h1, h2⟩) ?_
      intro k hk C hC hCu
      obtain ⟨I, hI, hIr, -, hIu⟩ := hA k hk C hC u hu hCu
      rcases habove k hk I hI hIr with e | e
      · rcases hIu with e' | e'
        · exact huI.1 (e'.symm.trans e)
        · rw [e] at e'; exact ASTAux.inside_antisymm e' huI
      · rcases hIu with e' | e'
        · rw [e'] at e; exact ASTAux.inside_antisymm e huI
        · exact ASTAux.inside_antisymm (ASTAux.inside_trans e e') huI
    -- the rank of A_(j+1)
    have hrI1 : rankOf L pos cL cR BL BR BX BY none (resid F I1) =
        some (if ∀ i, j + 1 ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3,
          ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - (j + 1)) := by
      rw [hI1r]; exact ASTAux.rank_unitR k1

    have hmono : ∀ k : ℕ, ∀ u ∈ F, (n / 2 + 1) - (hi u - lo u) = k → lo u ≤ lo x0 → hi x0 ≤ hi u →
        Inside (lo u, hi u) I1 →
        ¬ RankLt (ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo u, hi u)))
          (if ∀ i, j + 1 ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3,
            ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - (j + 1)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro u hu hk h1 h2 huI
        have hub := (hF.1 u hu).1.2.1
        have huQ : u ∉ Q := hrecQ u hu (by omega) (hrecu u hu h1 h2 huI)
        obtain ⟨pu, hpu⟩ := ASTAux.Q19.parent_exists hL (ASTAux.Q19.mem_ivs hu)
        have hru := ASTAux.Q19.nr_rank_some (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := none) hT hL
          (ASTAux.Q19.mem_ivs hu)
        rcases ASTAux.Q19.parent_sub hL hpu hI1 huI with e | e
        · rw [e] at hpu
          exact (ASTAux.Q19.normal_edge hN hu huQ hpu).1 _ _ hrI1 hru
        · have hpuiv : pu ∈ ivs F := ASTAux.Q19.inside_node_ivs hL hpu.1 e hI1
          obtain ⟨u', hu', rfl⟩ := ASTAux.Q19.nr_ivs_cases hpuiv
          have hin' : Inside (lo u, hi u) (lo u', hi u') := hpu.2.2.1
          have hlen : hi u - lo u < hi u' - lo u' := ASTAux.Q19.inside_len hin' (hF.1 u hu).1.1
          have hb' := (hF.1 u' hu').1.2.1
          have hb := (hF.1 u hu).1.2.1
          have ih' := ih ((n / 2 + 1) - (hi u' - lo u')) (by omega) u' hu' rfl
            (le_trans hin'.2.1 h1) (le_trans h2 hin'.2.2) e
          have hru' := ASTAux.Q19.nr_rank_some (BL := BL) (BR := BR) (BX := BX) (BY := BY) (star := none) hT hL hpuiv
          have hnl := (ASTAux.Q19.normal_edge hN hu huQ hpu).1 _ _ hru' hru
          exact ASTAux.Q19.rank_trans ih' hnl
    rcases ASTAux.Q19.parent_sub hL hp hI1 hxI1 with e | e
    · -- the parent of A_j is A_(j+1): A_j is the only recorder
      apply hdone
      intro v hv hvl hvr hyv
      obtain ⟨C1, hC1⟩ := ASTAux.Q19.unitOf_nonempty cR k1
      have hC1y : C1 ∈ prim y := ASTAux.resid_sub_prim hF hy (ASTAux.Q19.vertex_ne_root (hF.1 y hy))
        (by rw [e, hI1r]; exact hC1)
      have hC1v : C1 ∈ prim v := by
        rcases hyv with h' | h'
        · rw [ASTAux.Q19.iv_inj hF hv hy h'.symm]; exact hC1y
        · exact ASTAux.prim_sub_of_sub hF hy hv (fun e' => h'.1 (by rw [e'])) ⟨h'.2.1, h'.2.2⟩ hC1y
      exact rec_not_memR hF hv hvl hvr hk1 hC1 hC1v
    · -- y lies strictly between A_j and A_(j+1): ranks squeeze y's label
      exfalso
      have hm := hmono _ y hy rfl hyx.2.1 hyx.2.2 e
      have hyrec := hrecu y hy hyx.2.1 hyx.2.2 e
      rcases ASTAux.Q19.node_label_cases hT hyN hnoN with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨D, hDE, hD⟩
      · exact hnotR k hk
      · by_cases hkj : k ≤ ⟨j, hj⟩
        · exact hnotlow k hk hkj
        · obtain ⟨C, hC⟩ := ASTAux.Q19.unitOf_nonempty cR k
          have hCy : C ∈ prim y := ASTAux.resid_sub_prim hF hy (ASTAux.Q19.vertex_ne_root (hF.1 y hy))
            (by rw [hk]; exact hC)
          exact rec_not_memR hF hy hyl hyrec (not_le.1 hkj) hC hCy
      · -- an even label has an even class; the two λ's have the same odd class
        have hce := cls_eqR (L := L) (pos := pos) hjB
        have hrD : ∃ e, rankOf L pos cL cR BL BR BX BY none (resid F (lo y, hi y)) = some (e, evPos L pos none D) ∧
            (e = 0 ∨ e = 2) := by
          rw [hD]
          by_cases hDm : D ∈ BX ∨ D ∈ BY
          · exact ⟨0, rank_marked hDE hDm, Or.inl rfl⟩
          · push_neg at hDm
            exact ⟨2, ASTAux.Q19.rank_even_unmarked hDE hDm.1 hDm.2, Or.inr rfl⟩
        obtain ⟨e', he', he'2⟩ := hrD
        rw [hry] at he'
        have hyv : ASTAux.Q19.rkv L pos cL cR BL BR BX BY none (resid F (lo y, hi y)) = (e', evPos L pos none D) :=
          Option.some.inj he'
        rw [hyv] at hm hnl0
        rw [← hce] at hm
        unfold RankLt at hm hnl0
        simp only at hm hnl0
        split_ifs at hm hnl0 <;> omega
  · -- j + 1 = l: the parent y of A_(l-1) is labelled by a marked even of the root group
    have hout0 : ∀ k : Fin (((setM L pos).card + 1) / 2), ⟨j, hj⟩ < k → False := by
      intro k hk
      have := k.isLt
      have : j < k.val := hk
      omega
    have hyrec : restr (setM L pos) (fY y) = cR.mem ⟨j, hj⟩ :=
      fp_eqR hFf hy hyl (hin0 y hy ⟨hyx.2.1, hyx.2.2⟩) (fun k hk => absurd (hout0 k hk) id)
    have hyQ : y ∉ Q := hrecQ y hy hyl hyrec
    rcases ASTAux.Q19.node_label_cases hT hyN hnoN with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨D, hDE, hD⟩
    · exact absurd hk (hnotR k)
    · exact absurd (by by_contra hkj; exact hout0 k (not_le.1 hkj)) (hnotlow k hk)
    · have hDm : D ∈ BX ∨ D ∈ BY := by
        by_contra hDm
        push_neg at hDm
        have hrD := ASTAux.Q19.rank_even_unmarked (cL := cL) (cR := cR) (BL := BL) (BR := BR) (star := none) hDE hDm.1 hDm.2
        rw [← hD, hry] at hrD
        have hyv := Option.some.inj hrD
        rw [hyv] at hnl0
        have hc1 : (∀ i, j ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR) := by
          intro i hi1 hi2
          have : i = j := by omega
          rw [this]; exact hjB
        rw [if_pos hc1] at hnl0
        exact hnl0 (Or.inl (by norm_num))
      have hyR : y ∈ rootGroup Q F := by
        refine Finset.mem_filter.2 ⟨hy, hyQ, ?_⟩
        intro q hq hqy
        have hqF := hQF hq
        have hqx : AST.Sub (lo q) (hi q) (lo x0) (hi x0) := ⟨le_trans hqy.1 hyx.2.1, le_trans hyx.2.2 hqy.2⟩
        have hql : hi q = n / 2 + 1 := by have := hqx.2; have := (hF.1 q hqF).1.2.1; omega
        exact hrecQ q hqF hql (fp_eqR hFf hqF hql (hin0 q hqF hqx) (fun k hk => absurd (hout0 k hk) id)) hq
      exact root_case hF hT hQF hN hyR hDE hDm hD

end RSMKAux

namespace RSMKAux

open AST
open Classical

/-- The split of 7.3 by the kind of the mark that `Q` misses: an even coordinate (proved above) or a footprint (named). -/
theorem rsmark_of (hC1 : ClaimC1) (hFL : MarkFootL) (hFR : MarkFootR) : RSMark := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F hA hB hFn hQF hQ hN
  by_cases h1 : ∀ j ∈ BL, ∃ hj : j < ((setP L pos).card + 1) / 2,
      ∃ v ∈ Q, IsLeft (lo v) ∧ restr (setP L pos) (fX v) = cL.mem ⟨j, hj⟩
  · by_cases h2 : ∀ j ∈ BR, ∃ hj : j < ((setM L pos).card + 1) / 2,
        ∃ v ∈ Q, IsRight (n / 2) (hi v) ∧ restr (setM L pos) (fY v) = cR.mem ⟨j, hj⟩
    · by_cases h3 : ∀ C ∈ BX, ∃ v ∈ Q, fX v C ≠ none
      · have h4 : ¬ ∀ C ∈ BY, ∃ v ∈ Q, fY v C ≠ none := fun h4 => hQ ⟨h1, h2, h3, h4⟩
        obtain ⟨C, hC, hm⟩ : ∃ C ∈ BY, ∀ v ∈ Q, fY v C = none := by
          by_contra hc
          apply h4
          intro C hC
          by_contra hv
          apply hc
          refine ⟨C, hC, fun v hv' => ?_⟩
          by_contra hne
          exact hv ⟨v, hv', hne⟩
        exact caseY hC1 hA hB hFn hQF hN hC hm
      · obtain ⟨C, hC, hm⟩ : ∃ C ∈ BX, ∀ v ∈ Q, fX v C = none := by
          by_contra hc
          apply h3
          intro C hC
          by_contra hv
          apply hc
          refine ⟨C, hC, fun v hv' => ?_⟩
          by_contra hne
          exact hv ⟨v, hv', hne⟩
        exact caseX hC1 hA hB hFn hQF hN hC hm
    · exact hFR n t L pos cL cR gX gY BL BR BX BY Q F hA hB hFn hQF h2 hN
  · exact hFL n t L pos cL cR gX gY BL BR BX BY Q F hA hB hFn hQF h1 hN

end RSMKAux

namespace C4R1Aux

open AST
open Classical

theorem rsuniq_of (hC1 : ClaimC1) : RSUniq := by
  intro n t L pos cL cR gX gY BL BR BX BY Q F F' hOA _hB hFf hF'f hQF hQF' hnew hN hN'
  have hT := (hC1 n t L pos cL cR gX gY hOA).1 F hFf
  have hT' := (hC1 n t L pos cL cR gX gY hOA).1 F' hF'f
  exact ASTAux.c2_vertex (ASTAux.Q19.facet_face hFf) (ASTAux.Q19.facet_face hF'f) hQF hQF'
    (ASTAux.Q19.root_unique_star hC1 none hOA hFf hF'f hQF hQF' hnew hN hN')
    (fun q hq => Finset.Subset.antisymm (ASTAux.Q19.gq_group_sub hFf hT hQF hN hF'f hT' hQF' hN' hq)
      (ASTAux.Q19.gq_group_sub hF'f hT' hQF' hN' hFf hT hQF hN hq))

end C4R1Aux

namespace RELAux

open AST
open Classical

/-- The order of keys is irreflexive. -/
theorem klt_irrefl (a : List ℕ) : ¬ a < a := List.lt_irrefl a

/-- The order of keys is transitive. -/
theorem klt_trans : ∀ {a b c : List ℕ}, a < b → b < c → a < c
  | [], [], _, h, _ => absurd h (List.lt_irrefl _)
  | [], _ :: _, [], _, h => absurd h (List.not_lt_nil _)
  | [], _ :: _, _ :: _, _, _ => by simp
  | _ :: _, [], _, h, _ => absurd h (List.not_lt_nil _)
  | _ :: _, _ :: _, [], _, h => absurd h (List.not_lt_nil _)
  | a0 :: a, b0 :: b, c0 :: c, h1, h2 => by
    rcases List.cons_lt_cons_iff.mp h1 with h | ⟨e, h⟩ <;> rcases List.cons_lt_cons_iff.mp h2 with h' | ⟨e', h'⟩
    · exact List.cons_lt_cons_iff.mpr (Or.inl (lt_trans h h'))
    · exact List.cons_lt_cons_iff.mpr (Or.inl (by rw [← e']; exact h))
    · exact List.cons_lt_cons_iff.mpr (Or.inl (by rw [e]; exact h'))
    · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨e.trans e', klt_trans h h'⟩)

/-- 5.5 in abstract form: in a finite family with a key, if every member that is not normal has a member of smaller key, then
below every member (equal or of smaller key) lies a normal member.  Induction on the number of members of smaller key. -/
theorem exists_normal_below {α : Type*} (S : Finset α) (P : α → Prop) (k : α → List ℕ)
    (hmove : ∀ G ∈ S, ¬ P G → ∃ G' ∈ S, k G' < k G) :
    ∀ m : ℕ, ∀ G ∈ S, (S.filter (fun H => k H < k G)).card ≤ m → ∃ N ∈ S, P N ∧ (N = G ∨ k N < k G) := by
  intro m
  induction m with
  | zero =>
    intro G hG hc
    by_cases hP : P G
    · exact ⟨G, hG, hP, Or.inl rfl⟩
    · obtain ⟨G', hG', hlt⟩ := hmove G hG hP
      have hmem : G' ∈ S.filter (fun H => k H < k G) := Finset.mem_filter.mpr ⟨hG', hlt⟩
      have := Finset.card_pos.mpr ⟨G', hmem⟩
      omega
  | succ m ih =>
    intro G hG hc
    by_cases hP : P G
    · exact ⟨G, hG, hP, Or.inl rfl⟩
    · obtain ⟨G', hG', hlt⟩ := hmove G hG hP
      have hsub : S.filter (fun H => k H < k G') ⊆ S.filter (fun H => k H < k G) := by
        intro H hH
        rw [Finset.mem_filter] at hH ⊢
        exact ⟨hH.1, klt_trans hH.2 hlt⟩
      have hss : S.filter (fun H => k H < k G') ⊂ S.filter (fun H => k H < k G) := by
        refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨G', Finset.mem_filter.mpr ⟨hG', hlt⟩, ?_⟩
        intro h
        exact klt_irrefl _ (Finset.mem_filter.mp h).2
      have hc' := Finset.card_lt_card hss
      obtain ⟨N, hN, hPN, hN'⟩ := ih G' hG' (by omega)
      refine ⟨N, hN, hPN, Or.inr ?_⟩
      rcases hN' with h | h
      · rw [h]; exact hlt
      · exact klt_trans h hlt

section
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {gX gY : Fin t → Bool} {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

/-- Membership in `Alloc`, unfolded. -/
theorem alloc_spec {s : Finset (AV t (n / 2))} : s ∈ alloc n L pos ↔ IsAllocFace n L pos s := by
  simp only [alloc, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in the full piece, unfolded. -/
theorem piece_spec {s : Finset (AV t (n / 2))} : s ∈ piece n L pos cL cR gX gY ↔
    s ∈ alloc n L pos ∧ ∀ v ∈ s,
    (IsLeft (lo v) → restr (setP L pos) (fX v) ∈ Set.range cL.mem) ∧
    (IsRight (n / 2) (hi v) → restr (setM L pos) (fY v) ∈ Set.range cR.mem) ∧
    (∀ C ∈ setE L pos, fX v C ≠ none → fX v C = some (gX C)) ∧
    (∀ C ∈ setE L pos, fY v C ≠ none → fY v C = some (gY C)) := by
  simp only [piece, Finset.mem_filter]

/-- A subset of a face of the full piece is a face of the full piece. -/
theorem piece_down {s r : Finset (AV t (n / 2))} (hr : r ∈ piece n L pos cL cR gX gY) (hs : s ⊆ r) :
    s ∈ piece n L pos cL cR gX gY := by
  rw [piece_spec] at hr ⊢
  obtain ⟨ha, hp⟩ := hr
  rw [alloc_spec] at ha ⊢
  unfold IsAllocFace at ha ⊢
  obtain ⟨hv, hc⟩ := ha
  exact ⟨⟨fun v hv' => hv v (hs hv'), fun v hv' u hu hne => hc v (hs hv') u (hs hu) hne⟩, fun v hv' => hp v (hs hv')⟩

/-- Being new (recording every mark of `B`) passes to larger faces. -/
theorem new_mono {Q Q' : Finset (AV t (n / 2))} (h : IsNew n L pos cL cR BL BR BX BY Q) (hs : Q ⊆ Q') :
    IsNew n L pos cL cR BL BR BX BY Q' := by
  unfold IsNew at *
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun C hC => ?_, fun C hC => ?_⟩
  · obtain ⟨hj', v, hv, hl, he⟩ := h1 j hj
    exact ⟨hj', v, hs hv, hl, he⟩
  · obtain ⟨hj', v, hv, hl, he⟩ := h2 j hj
    exact ⟨hj', v, hs hv, hl, he⟩
  · obtain ⟨v, hv, hh⟩ := h3 C hC
    exact ⟨v, hs hv, hh⟩
  · obtain ⟨v, hv, hh⟩ := h4 C hC
    exact ⟨v, hs hv, hh⟩

/-- The empty face is a face of the full piece. -/
theorem empty_mem_piece : (∅ : Finset (AV t (n / 2))) ∈ piece n L pos cL cR gX gY := by
  rw [piece_spec, alloc_spec]
  unfold IsAllocFace
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩ <;> simp at hv

/-- The empty face records no mark: it is not new when `B` is non-empty. -/
theorem empty_not_new (hB : BL.Nonempty ∨ BR.Nonempty ∨ BX.Nonempty ∨ BY.Nonempty) :
    ¬ IsNew n L pos cL cR BL BR BX BY (∅ : Finset (AV t (n / 2))) := by
  unfold IsNew
  rintro ⟨h1, h2, h3, h4⟩
  rcases hB with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨C, hC⟩ | ⟨C, hC⟩
  · obtain ⟨_, v, hv, _⟩ := h1 j hj
    simp at hv
  · obtain ⟨_, v, hv, _⟩ := h2 j hj
    simp at hv
  · obtain ⟨v, hv, _⟩ := h3 C hC
    simp at hv
  · obtain ⟨v, hv, _⟩ := h4 C hC
    simp at hv

end

/-- **8.2, the shelling step**: from the move statement 5.3, the mark lemma 7.2 and the uniqueness 6.3, every new facet passes
the shelling step of 8.1 for the key of 4.4 with the rank of 4.1 and the preferred slots of 4.3.
(i) `Q` in `Y_B`: if `F` is normal at `Q`, 7.2 gives `x`; otherwise a move gives `F' ⊇ F \ {x}` of smaller key, new (an
earlier new facet) or not (then `F \ {x}` lies in `Y_B`).  (ii) `Q` new and inside an earlier new facet `F_s`: `F` is not
normal at `Q`, since the key-least completion of `Q` is normal (5.5) and equals `F` by 6.3, while `F_s` has a smaller key; a move
then gives the ridge as in (i).  Non-emptiness: the empty face lies in `Y_B` when `B` is non-empty, and in every earlier new
facet. -/
theorem c5rel_of (hM : RSMove) (hK : RSMark) (hU : RSUniq) : C5REL := by
  intro n t L pos cL cR gX gY BL BR BX BY ho hm
  unfold KeyRelShelling
  intro F hF
  obtain ⟨hFf, hFn⟩ := hF
  have hFp := hFf.1
  unfold ShellStep
  refine ⟨?_, ?_⟩
  · intro Q hQF hQW
    -- a move at a non-normal `Q`, in either case
    have hmoveF : ¬ NormalAt L pos cL cR BL BR BX BY none Q F →
        ∃ x ∈ F, x ∉ Q ∧ InEarlier n L pos cL cR gX gY BL BR BX BY (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref F
          (F.erase x) := by
      intro hN
      obtain ⟨F', x, hF', hx, hxQ, hsub, hk⟩ :=
        hM n t L pos cL cR gX gY BL BR BX BY Q F ho hm (And.intro hFf hFn) hQF hN
      refine ⟨x, hx, hxQ, ?_⟩
      have hF'p := hF'.1
      by_cases hF'n : IsNew n L pos cL cR BL BR BX BY F'
      · exact Or.inr ⟨F', And.intro hF' hF'n, hk, hsub⟩
      · exact Or.inl (And.intro (piece_down hF'p hsub) (fun h => hF'n (new_mono h hsub)))
    by_cases hN : NormalAt L pos cL cR BL BR BX BY none Q F
    · by_cases hQn : IsNew n L pos cL cR BL BR BX BY Q
      · exfalso
        rcases hQW with hY | ⟨Fs, hFs, hlt, hQs⟩
        · obtain ⟨_, hY2⟩ := hY
          exact hY2 hQn
        · obtain ⟨hFsf, _⟩ := hFs
          have hFsp := hFsf.1
          have hmove : ∀ G ∈ (piece n L pos cL cR gX gY).filter
                (fun G => IsPieceFacet n L pos cL cR gX gY G ∧ Q ⊆ G),
              ¬ NormalAt L pos cL cR BL BR BX BY none Q G →
              ∃ G' ∈ (piece n L pos cL cR gX gY).filter (fun G => IsPieceFacet n L pos cL cR gX gY G ∧ Q ⊆ G),
                keyL57 G' (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref <
                  keyL57 G (rkTok2 (rankOf L pos cL cR BL BR BX BY none)) pref := by
            intro G hG hnG
            rw [Finset.mem_filter] at hG
            obtain ⟨_, hGf, hQG⟩ := hG
            obtain ⟨F', x, hF', _, hxQ, hsub, hk⟩ :=
              hM n t L pos cL cR gX gY BL BR BX BY Q G ho hm (And.intro hGf (new_mono hQn hQG)) hQG hnG
            refine ⟨F', ?_, hk⟩
            rw [Finset.mem_filter]
            refine ⟨hF'.1, hF', ?_⟩
            intro q hq
            exact hsub (Finset.mem_erase.mpr ⟨fun h => hxQ (h ▸ hq), hQG hq⟩)
          have hFsS : Fs ∈ (piece n L pos cL cR gX gY).filter
              (fun G => IsPieceFacet n L pos cL cR gX gY G ∧ Q ⊆ G) :=
            Finset.mem_filter.mpr ⟨hFsp, hFsf, hQs⟩
          obtain ⟨N, hNS, hNN, hNle⟩ :=
            exists_normal_below _ _ _ hmove _ Fs hFsS (Finset.card_filter_le _ _)
          rw [Finset.mem_filter] at hNS
          obtain ⟨_, hNf, hQN⟩ := hNS
          have hNF : N = F := hU n t L pos cL cR gX gY BL BR BX BY Q N F ho hm hNf hFf hQN hQF hQn hNN hN
          rw [hNF] at hNle
          rcases hNle with h | h
          · rw [h] at hlt
            exact klt_irrefl _ hlt
          · exact klt_irrefl _ (klt_trans h hlt)
      · obtain ⟨x, hx, hxQ, hnew⟩ := hK n t L pos cL cR gX gY BL BR BX BY Q F ho hm (And.intro hFf hFn) hQF hQn hN
        exact ⟨x, hx, hxQ, Or.inl (And.intro (piece_down hFp (Finset.erase_subset x F)) hnew)⟩
    · exact hmoveF hN
  · intro hB
    rcases hB with hB | hB | hB | hB | ⟨F', hF', hk⟩
    · exact Or.inl (And.intro empty_mem_piece (empty_not_new (Or.inl hB)))
    · exact Or.inl (And.intro empty_mem_piece (empty_not_new (Or.inr (Or.inl hB))))
    · exact Or.inl (And.intro empty_mem_piece (empty_not_new (Or.inr (Or.inr (Or.inl hB)))))
    · exact Or.inl (And.intro empty_mem_piece (empty_not_new (Or.inr (Or.inr (Or.inr hB)))))
    · exact Or.inr ⟨F', hF', hk, Finset.empty_subset _⟩

theorem relred_unit : RELRED := fun hM hK hU => c5rel_of hM hK hU

theorem relshell_of_inputs (h : Purity → PieceCover → ClaimC1 → RSMove ∧ RSMark ∧ RSUniq) : RELSHELL := by
  intro hP hC h1
  obtain ⟨hM, hK, hU⟩ := h hP hC h1
  exact c5rel_of hM hK hU

end RELAux

namespace MTX

open Classical

abbrev width (I : ℕ × ℕ) := I.2 - I.1

theorem inside_width {I J : ℕ × ℕ} (h : AST.Inside I J) (hi : I.1 < I.2) :
    width I < width J := by
  rcases h with ⟨hn, h₁, h₂⟩
  have hne : I.1 ≠ J.1 ∨ I.2 ≠ J.2 := by
    by_contra! h
    exact hn (Prod.ext h.1 h.2)
  dsimp [width]
  omega

abbrev Node := ℕ × ℕ
abbrev root (m : ℕ) : Node := (0,m+1)
abbrev nodes (m : ℕ) (T : Finset Node) := insert (root m) T
abbrev incl (J I : Node) := AST.Sub I.1 I.2 J.1 J.2
abbrev apart (I J : Node) := AST.Perp I.1 I.2 J.1 J.2
abbrev leaves (I : Node) := Finset.Icc I.1 I.2
noncomputable abbrev child (T : Finset Node) (I : Node) :=
  T.filter fun J => AST.Inside J I ∧ ∀ K ∈ T, AST.Inside J K → ¬ AST.Inside K I
noncomputable abbrev desc (T : Finset Node) (I : Node) := T.filter fun J => incl J I
noncomputable abbrev proper (T : Finset Node) (I : Node) := T.filter fun J => AST.Inside J I
noncomputable abbrev remBag {α : Type*} [DecidableEq α] (T : Finset Node) (b : Node → Finset α) (I : Node) :=
  b I \ (proper T I).biUnion b

theorem incl_refl (I : Node) : incl I I := ⟨le_rfl,le_rfl⟩
theorem incl_trans {I J K : Node} (h : incl I J) (k : incl J K) : incl I K :=
  ⟨k.1.trans h.1,h.2.trans k.2⟩
theorem incl_antisymm {I J : Node} (h : incl I J) (k : incl J I) : I = J :=
  Prod.ext (le_antisymm k.1 h.1) (le_antisymm h.2 k.2)
theorem apart_incl {I J K H : Node} (d : apart I J) (i : incl K I) (j : incl H J) : apart K H := by
  rcases d with h|h
  · exact Or.inl (lt_of_le_of_lt i.2 (lt_of_lt_of_le h j.1))
  · exact Or.inr (lt_of_le_of_lt j.2 (lt_of_lt_of_le h i.1))
theorem not_apart_self {I : Node} (h : I.1 ≤ I.2) : ¬ apart I I :=
  fun e => e.elim (not_lt.mpr h) (not_lt.mpr h)
theorem leaves_incl {I J : Node} (h : incl I J) : leaves I ⊆ leaves J :=
  fun _ hx => Finset.mem_Icc.mpr ⟨h.1.trans (Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2.trans h.2⟩
theorem leaves_apart {I J : Node} (h : apart I J) : Disjoint (leaves I) (leaves J) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp hx
  obtain ⟨c,d⟩ := Finset.mem_Icc.mp hy
  rcases h with h|h <;> omega

structure Frame (m : ℕ) (T : Finset Node) : Prop where
  valid : ∀ I ∈ T, AST.IsInterval m I.1 I.2
  lam : ∀ I ∈ T, ∀ J ∈ T, I ≠ J → AST.Lam I.1 I.2 J.1 J.2

section Geometry
variable {m : ℕ} {T : Finset Node} (f : Frame m T)
include f

theorem Frame.nonroot {I} (h : I ∈ T) : I ≠ root m := by
  intro e
  exact (f.valid I h).2.2 ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem Frame.positive {I} (h : I ∈ nodes m T) : I.1 < I.2 := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Nat.zero_lt_succ _
  · exact (f.valid I h).1

theorem Frame.root_incl {I} (h : I ∈ nodes m T) : incl I (root m) := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact incl_refl _
  · exact ⟨Nat.zero_le _,(f.valid I h).2.1⟩

theorem Frame.laminar {I J} (i : I ∈ nodes m T) (j : J ∈ nodes m T) :
    apart I J ∨ incl J I ∨ incl I J := by
  by_cases e : I = J
  · exact Or.inr (Or.inl (e ▸ incl_refl _))
  rcases Finset.mem_insert.mp i with rfl|i
  · exact Or.inr (Or.inl (f.root_incl j))
  rcases Finset.mem_insert.mp j with rfl|j
  · exact Or.inr (Or.inr (f.root_incl (Finset.mem_insert_of_mem i)))
  exact f.lam I i J j e

theorem Frame.child_above {I J} (hj : J ∈ proper T I) :
    ∃ K ∈ child T I, incl J K := by
  obtain ⟨j,ji⟩ := Finset.mem_filter.mp hj
  let A := (proper T I).filter fun K => incl J K
  have ja : J ∈ A := Finset.mem_filter.mpr ⟨hj,incl_refl _⟩
  obtain ⟨K,ka,hmax⟩ := A.exists_max_image width ⟨J,ja⟩
  obtain ⟨kp,jk⟩ := Finset.mem_filter.mp ka
  obtain ⟨kt,ki⟩ := Finset.mem_filter.mp kp
  refine ⟨K,Finset.mem_filter.mpr ⟨kt,ki,?_⟩,jk⟩
  intro H ht kh hi
  have ha : H ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,hi⟩,incl_trans jk kh.2⟩
  exact (not_lt_of_ge (hmax _ ha)) (inside_width kh (f.valid K kt).1)

omit f in
theorem child_proper {I J : Node} {T : Finset Node} (h : J ∈ child T I) : J ∈ proper T I :=
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩

theorem Frame.child_apart {I J K} (hj : J ∈ child T I) (hk : K ∈ child T I) (hn : J ≠ K) : apart J K := by
  obtain ⟨jt,ji,jm⟩ := Finset.mem_filter.mp hj
  obtain ⟨kt,ki,km⟩ := Finset.mem_filter.mp hk
  rcases f.lam J jt K kt hn with d|jk|kj
  · exact d
  · exact (km J jt ⟨hn.symm,jk⟩ ji).elim
  · exact (jm K kt ⟨hn,kj⟩ ki).elim

theorem Frame.child_union {α : Type*} [DecidableEq α] {b : Node → Finset α}
    (mon : ∀ {J K}, J ∈ T → K ∈ T → incl J K → b J ⊆ b K) (I : Node) :
    (proper T I).biUnion b = (child T I).biUnion b := by
  ext x
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨J,hj,hx⟩
    obtain ⟨K,hk,jk⟩ := f.child_above hj
    exact ⟨K,hk,mon (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 jk hx⟩
  · rintro ⟨J,hj,hx⟩
    exact ⟨J,child_proper hj,hx⟩

theorem Frame.kids_split (I : Node) : AST.kids T I = (child T I).card +
    ((leaves I) \ (child T I).biUnion leaves).card := by
  rw [← f.child_union (b := leaves) (fun _ _ h => leaves_incl h)]
  unfold AST.kids
  congr 2
  ext x
  simp [leaves,proper]

omit f in
theorem leaf_card {I : Node} (h : I.1 ≤ I.2) : (leaves I).card = width I + 1 := by
  simp only [leaves,Nat.card_Icc,width]
  omega

theorem Frame.width_split {I} (hI : I ∈ nodes m T) :
    AST.kids T I + ∑ J ∈ child T I, width J = width I + 1 := by
  have sub : (child T I).biUnion leaves ⊆ leaves I := by
    intro x hx
    obtain ⟨J,hj,hx⟩ := Finset.mem_biUnion.mp hx
    exact leaves_incl (Finset.mem_filter.mp hj).2.1.2 hx
  have sep : (↑(child T I) : Set Node).PairwiseDisjoint leaves :=
    fun _ hj _ hk hn => leaves_apart (f.child_apart hj hk hn)
  have hc := Finset.card_le_card sub
  have sum : ∑ J ∈ child T I, (leaves J).card = ∑ J ∈ child T I, (width J + 1) := by
    apply Finset.sum_congr rfl
    intro J hj
    exact leaf_card (f.valid _ (Finset.mem_filter.mp hj).1).1.le
  rw [f.kids_split,Finset.card_sdiff_of_subset sub]
  simp only [Finset.card_biUnion sep, sum, Finset.sum_add_distrib, leaf_card (f.positive hI).le,
    Finset.sum_const, smul_eq_mul, mul_one] at hc ⊢
  omega

theorem Frame.kids_two {I} (hI : I ∈ nodes m T) : 2 ≤ AST.kids T I := by
  have s := f.width_split hI
  have k := f.kids_split I
  by_contra! hk
  have card : (child T I).card ≤ 1 := by omega
  by_cases e : (child T I).Nonempty
  · obtain ⟨J,hj⟩ := e
    have eq : child T I = {J} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun _ h => Finset.card_le_one.mp card _ h _ hj⟩
    rw [eq,Finset.sum_singleton] at s
    have lt := inside_width (Finset.mem_filter.mp hj).2.1 (f.valid _ (Finset.mem_filter.mp hj).1).1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty] at s
    have lt := f.positive hI
    dsimp [width] at s
    omega

/-- The own cells of `I` relative to a family `T` (`AST.ownCells F I` is `ownT (AST.ivs F) I` by definition). -/
noncomputable abbrev ownT (T : Finset Node) (I : Node) : Finset ℕ :=
  (Finset.Ico I.1 I.2).filter (fun c => ∀ J ∈ T, AST.Inside J I → ¬ (J.1 ≤ c ∧ c < J.2))

/-- The cells `[c, c + 1]`, `I.1 ≤ c < I.2`, of an interval. -/
abbrev cells (I : Node) : Finset ℕ := Finset.Ico I.1 I.2

theorem Frame.own_eq (I : Node) : ownT T I = cells I \ (child T I).biUnion cells := by
  rw [← f.child_union (b := cells) (fun _ _ h => by
    intro c hc
    simp only [cells, Finset.mem_Ico] at hc ⊢
    exact ⟨h.1.trans hc.1, lt_of_lt_of_le hc.2 h.2⟩) I]
  ext c
  simp only [ownT, cells, proper, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, ?_⟩
    rintro ⟨J, ⟨hJ, hJI⟩, hcJ⟩
    exact hn J hJ hJI hcJ
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun J hJ hJI hcJ => hn ⟨J, ⟨hJ, hJI⟩, hcJ⟩⟩

theorem Frame.child_cells_disj (I : Node) : (↑(child T I) : Set Node).PairwiseDisjoint cells := by
  intro J hj K hk hn
  have ap := f.child_apart hj hk hn
  show Disjoint (cells J) (cells K)
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  simp only [cells, Finset.mem_Ico] at hc hc'
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨h3, h4⟩ := hc'
  rcases ap with h | h <;> omega

theorem Frame.child_cells_sub (I : Node) : (child T I).biUnion cells ⊆ cells I := by
  intro c hc
  obtain ⟨J, hj, hc⟩ := Finset.mem_biUnion.mp hc
  have hJI := (Finset.mem_filter.mp hj).2.1
  simp only [cells, Finset.mem_Ico] at hc ⊢
  exact ⟨hJI.2.1.trans hc.1, lt_of_lt_of_le hc.2 hJI.2.2⟩

/-- In a frame, a node has one more child (maximal sub-interval or uncovered leaf) than own cells. -/
theorem Frame.kids_own {I} (hI : I ∈ nodes m T) : AST.kids T I = (ownT T I).card + 1 := by
  have s := f.width_split hI
  have hsub := f.child_cells_sub I
  have hcard : (ownT T I).card = width I - ∑ J ∈ child T I, width J := by
    rw [f.own_eq I, Finset.card_sdiff_of_subset hsub, Finset.card_biUnion (f.child_cells_disj I)]
    simp [cells, width]
  have hle : ∑ J ∈ child T I, width J ≤ width I := by
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion (f.child_cells_disj I)] at this
    simpa [cells, width] using this
  omega

/-- The own cells of the contraction of a tree edge `I → J` (`J` a child of `I`): the family without `J` gives `I` the own cells
of `I` and of `J` (5.1-5.2: the contracted node `w` has `s(u) + s(v)` cells). -/
theorem Frame.contract_own {I J} (hJ : J ∈ child T I) :
    ownT (T.erase J) I = ownT T I ∪ ownT T J := by
  obtain ⟨jt, ji, jm⟩ := Finset.mem_filter.mp hJ
  ext c
  simp only [ownT, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase]
  constructor
  · rintro ⟨hc, hn⟩
    by_cases hcJ : J.1 ≤ c ∧ c < J.2
    · right
      refine ⟨hcJ, fun K hK hKJ hcK => ?_⟩
      have hKne : K ≠ J := hKJ.1
      have hKI : AST.Inside K I := by
        refine ⟨fun e => ?_, ji.2.1.trans hKJ.2.1, hKJ.2.2.trans ji.2.2⟩
        rw [e] at hKJ
        exact ji.1 (Prod.ext (le_antisymm hKJ.2.1 ji.2.1) (le_antisymm ji.2.2 hKJ.2.2))
      exact hn K ⟨hKne, hK⟩ hKI hcK
    · left
      refine ⟨hc, fun K hK hKI hcK => ?_⟩
      by_cases e : K = J
      · exact hcJ (e ▸ hcK)
      · exact hn K ⟨e, hK⟩ hKI hcK
  · rintro (⟨hc, hn⟩ | ⟨hc, hn⟩)
    · exact ⟨hc, fun K hK hKI hcK => hn K hK.2 hKI hcK⟩
    · refine ⟨⟨ji.2.1.trans hc.1, lt_of_lt_of_le hc.2 ji.2.2⟩, fun K hK hKI hcK => ?_⟩
      obtain ⟨hKJ, hKT⟩ := hK
      rcases f.lam K hKT J jt hKJ with ap | sub | sub
      · obtain ⟨h1, h2⟩ := hc
        obtain ⟨h3, h4⟩ := hcK
        rcases ap with h | h <;> omega
      · exact jm K hKT ⟨fun e => hKJ e.symm, sub⟩ hKI
      · exact hn K hKT ⟨hKJ, sub⟩ hcK

theorem Frame.contract_own_disj {I J} (hJ : J ∈ child T I) : Disjoint (ownT T I) (ownT T J) := by
  obtain ⟨jt, ji, _⟩ := Finset.mem_filter.mp hJ
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  simp only [ownT, Finset.mem_filter, Finset.mem_Ico] at hc hc'
  exact hc.2 J jt ji hc'.1

theorem Frame.contract_card {I J} (hJ : J ∈ child T I) :
    (ownT (T.erase J) I).card = (ownT T I).card + (ownT T J).card := by
  rw [f.contract_own hJ, Finset.card_union_of_disjoint (f.contract_own_disj hJ)]

end Geometry

section Tree
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {Fm : Finset Node} {lab : Node → Finset (Fin t)}

theorem W_frame' (hW : AST.IsWTree n L pos cL cR Fm lab) : Frame (n / 2) Fm := ⟨hW.1, hW.2.1⟩

/-- in a weighted tree every node has exactly `a(label)` own cells. -/
theorem W_own (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ nodes (n / 2) Fm) :
    (ownT Fm I).card = AST.adj n L pos cL cR (lab I) := by
  have hk := hW.2.2.2.1 I hI
  have := (W_frame' hW).kids_own hI
  omega

/-- Every label of a weighted tree has adjusted weight at least `1` (a node has at least two children). -/
theorem W_adj_pos (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ nodes (n / 2) Fm) :
    1 ≤ AST.adj n L pos cL cR (lab I) := by
  have hk := hW.2.2.2.1 I hI
  have := (W_frame' hW).kids_two hI
  omega

/-- The width (own-cell count) of a node of a facet tree is the adjusted weight of its label. -/
theorem facet_width {F : Finset (AST.AV t (n / 2))} (hW : AST.IsWTree n L pos cL cR (AST.ivs F) (AST.resid F))
    {I : Node} (hI : I ∈ AST.nodes F) : AST.width F I = AST.adj n L pos cL cR (AST.resid F I) :=
  W_own hW hI

/-- At a tree edge `I → J` of a facet (`IsParent`), the contracted node has `s(u) + s(v)` own cells. -/
theorem facet_contract {F : Finset (AST.AV t (n / 2))} (hW : AST.IsWTree n L pos cL cR (AST.ivs F) (AST.resid F))
    {I J : Node} (hp : AST.IsParent F I J) :
    (ownT ((AST.ivs F).erase J) I).card =
      AST.adj n L pos cL cR (AST.resid F I) + AST.adj n L pos cL cR (AST.resid F J) := by
  have hJ : J ∈ child (AST.ivs F) I := Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
  rw [(W_frame' hW).contract_card hJ, W_own hW hp.1, W_own hW (Finset.mem_insert_of_mem hp.2.1)]

end Tree

end MTX

namespace MTR

open Classical
open MTX

/-- The `k`-th w-cell in increasing order (`0` off range). -/
noncomputable def wf (W : Finset ℕ) (k : ℕ) : ℕ := if h : k < W.card then W.orderEmbOfFin rfl ⟨k, h⟩ else 0

theorem wf_mem {W : Finset ℕ} {k : ℕ} (h : k < W.card) : wf W k ∈ W := by
  unfold wf
  rw [dif_pos h]
  exact Finset.orderEmbOfFin_mem W rfl _

theorem wf_lt {W : Finset ℕ} {k l : ℕ} (hkl : k < l) (hl : l < W.card) : wf W k < wf W l := by
  unfold wf
  rw [dif_pos (hkl.trans hl), dif_pos hl]
  exact (W.orderEmbOfFin rfl).strictMono (show (⟨k, hkl.trans hl⟩ : Fin W.card) < ⟨l, hl⟩ from hkl)

/-- The inner interval of the re-split: from the left end of w-slot `i` to the right end of w-slot `i + sb`. -/
noncomputable def newIv (I : Node) (W : Finset ℕ) (i sb : ℕ) : Node :=
  (if i = 0 then I.1 else wf W (i - 1) + 1, if i + sb = W.card then I.2 else wf W (i + sb))

theorem newIv_fst (I : Node) (W : Finset ℕ) (i sb : ℕ) :
    (newIv I W i sb).1 = if i = 0 then I.1 else wf W (i - 1) + 1 := rfl

theorem newIv_snd (I : Node) (W : Finset ℕ) (i sb : ℕ) :
    (newIv I W i sb).2 = if i + sb = W.card then I.2 else wf W (i + sb) := rfl

section Iv
variable {I : Node} {W : Finset ℕ} {i sb : ℕ}

theorem newIv_facts (hW : ∀ c ∈ W, I.1 ≤ c ∧ c < I.2) (hi : i + sb ≤ W.card) (hsb : 1 ≤ sb) :
    I.1 ≤ (newIv I W i sb).1 ∧ (newIv I W i sb).2 ≤ I.2 ∧
    (newIv I W i sb).1 ≤ wf W i ∧ wf W i < (newIv I W i sb).2 ∧ wf W i ∈ W := by
  have hiW : i < W.card := by omega
  have hc := wf_mem hiW
  obtain ⟨hc1, hc2⟩ := hW _ hc
  refine ⟨?_, ?_, ?_, ?_, hc⟩
  · rw [newIv_fst]
    split_ifs with h0
    · exact le_rfl
    · obtain ⟨a1, a2⟩ := hW _ (wf_mem (show i - 1 < W.card by omega))
      omega
  · rw [newIv_snd]
    split_ifs with h1
    · exact le_rfl
    · obtain ⟨a1, a2⟩ := hW _ (wf_mem (show i + sb < W.card by omega))
      omega
  · rw [newIv_fst]
    split_ifs with h0
    · exact hc1
    · have := wf_lt (W := W) (show i - 1 < i by omega) hiW
      omega
  · rw [newIv_snd]
    split_ifs with h1
    · exact hc2
    · exact wf_lt (show i < i + sb by omega) (show i + sb < W.card by omega)

/-- The re-split interval is not `I` when the outer label keeps a cell (`sb < |W|`). -/
theorem newIv_ne (hW : ∀ c ∈ W, I.1 ≤ c ∧ c < I.2) (hi : i + sb ≤ W.card) (hsa : sb < W.card) : newIv I W i sb ≠ I := by
  intro e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  rw [newIv_fst] at e1
  rw [newIv_snd] at e2
  by_cases h0 : i = 0
  · by_cases h1 : i + sb = W.card
    · omega
    · rw [if_neg h1] at e2
      obtain ⟨a1, a2⟩ := hW _ (wf_mem (show i + sb < W.card by omega))
      omega
  · rw [if_neg h0] at e1
    obtain ⟨a1, a2⟩ := hW _ (wf_mem (show i - 1 < W.card by omega))
    omega

/-- A sub-interval of `I` holding no w-cell is nested in or disjoint from the re-split interval. -/
theorem lam_free {K : Node} (hi : i + sb ≤ W.card)
    (hK1 : I.1 ≤ K.1) (hK2 : K.2 ≤ I.2) (hfree : ∀ c ∈ W, ¬ (K.1 ≤ c ∧ c < K.2)) :
    AST.Lam K.1 K.2 (newIv I W i sb).1 (newIv I W i sb).2 := by
  by_cases hl : K.1 < (newIv I W i sb).1
  · have hl' := hl
    rw [newIv_fst] at hl'
    by_cases h0 : i = 0
    · rw [if_pos h0] at hl'
      omega
    · rw [if_neg h0] at hl'
      have hc := wf_mem (W := W) (show i - 1 < W.card by omega)
      have hk : K.2 ≤ wf W (i - 1) := by
        by_contra hc'
        exact hfree _ hc ⟨by omega, by omega⟩
      have : K.2 < (newIv I W i sb).1 := by
        rw [newIv_fst, if_neg h0]
        omega
      exact Or.inl (Or.inl this)
  · by_cases hr : K.2 ≤ (newIv I W i sb).2
    · exact Or.inr (Or.inr ⟨by omega, hr⟩)
    · have hr' := hr
      rw [newIv_snd] at hr'
      by_cases h1 : i + sb = W.card
      · rw [if_pos h1] at hr'
        omega
      · rw [if_neg h1] at hr'
        have hc := wf_mem (W := W) (show i + sb < W.card by omega)
        have hk : wf W (i + sb) < K.1 := by
          by_contra hc'
          exact hfree _ hc ⟨by omega, by omega⟩
        have : (newIv I W i sb).2 < K.1 := by
          rw [newIv_snd, if_neg h1]
          exact hk
        exact Or.inl (Or.inr this)

end Iv

theorem lam_symm {a b c d : ℕ} (h : AST.Lam a b c d) : AST.Lam c d a b := by
  rcases h with p | s | s
  · rcases p with p | p
    · exact Or.inl (Or.inr p)
    · exact Or.inl (Or.inl p)
  · exact Or.inr (Or.inr s)
  · exact Or.inr (Or.inl s)

section Family
variable {m : ℕ} {T : Finset Node} (f : Frame m T)
include f

/-- A new interval `N` strictly inside the node `I`, nested in or disjoint from (and different from) every member of `T` strictly
inside `I` other than the child `J`, is nested in or disjoint from, and different from, every member of `T` other than `J`. -/
theorem member_vs_new {I J N : Node} (hI : I ∈ nodes m T) (hN1 : I.1 ≤ N.1) (hN2 : N.2 ≤ I.2) (hNI : N ≠ I)
    (hNlt : N.1 < N.2)
    (hin : ∀ K ∈ T, K ≠ J → AST.Inside K I → AST.Lam K.1 K.2 N.1 N.2 ∧ K ≠ N) :
    ∀ K ∈ T, K ≠ J → AST.Lam K.1 K.2 N.1 N.2 ∧ K ≠ N := by
  intro K hK hKJ
  by_cases hKI : AST.Inside K I
  · exact hin K hK hKJ hKI
  rcases f.laminar hI (Finset.mem_insert_of_mem hK) with ap | sub | sub
  · rcases ap with h | h
    · refine ⟨Or.inl (Or.inr (by omega)), ?_⟩
      intro e
      subst e
      omega
    · refine ⟨Or.inl (Or.inl (by omega)), ?_⟩
      intro e
      subst e
      omega
  · obtain ⟨s1, s2⟩ := sub
    have hKeq : K = I := by
      by_contra hne
      exact hKI ⟨hne, s1, s2⟩
    subst hKeq
    exact ⟨Or.inr (Or.inl ⟨hN1, hN2⟩), fun e => hNI e.symm⟩
  · obtain ⟨s1, s2⟩ := sub
    refine ⟨Or.inr (Or.inl ⟨le_trans s1 hN1, le_trans hN2 s2⟩), ?_⟩
    intro e
    subst e
    exact hNI (Prod.ext (by omega) (by omega))

theorem resplit_T1 {I J : Node} (hI : I ∈ nodes m T) {i sb : ℕ}
    (hi : i + sb ≤ (ownT (T.erase J) I).card) (hsb : 1 ≤ sb) (hsa : sb < (ownT (T.erase J) I).card) :
    (∀ K ∈ insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J), AST.IsInterval m K.1 K.2) ∧
    (∀ K ∈ insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J),
      ∀ K' ∈ insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J), K ≠ K' → AST.Lam K.1 K.2 K'.1 K'.2) ∧
    newIv I (ownT (T.erase J) I) i sb ∉ T.erase J ∧ AST.Inside (newIv I (ownT (T.erase J) I) i sb) I := by
  have hWI : ∀ c ∈ ownT (T.erase J) I, I.1 ≤ c ∧ c < I.2 := by
    intro c hc
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1
  have hfreeW : ∀ K ∈ T, K ≠ J → AST.Inside K I → ∀ c ∈ ownT (T.erase J) I, ¬ (K.1 ≤ c ∧ c < K.2) := by
    intro K hK hKJ hKI c hc
    exact (Finset.mem_filter.mp hc).2 K (Finset.mem_erase.mpr ⟨hKJ, hK⟩) hKI
  obtain ⟨hN1, hN2, hNc1, hNc2, hcW⟩ := newIv_facts hWI hi hsb
  have hNI : newIv I (ownT (T.erase J) I) i sb ≠ I := newIv_ne hWI hi hsa
  have hNlt : (newIv I (ownT (T.erase J) I) i sb).1 < (newIv I (ownT (T.erase J) I) i sb).2 := by omega
  have hIroot := f.root_incl hI
  have key := member_vs_new f (J := J) hI hN1 hN2 hNI hNlt (fun K hK hKJ hKI => by
    refine ⟨lam_free hi hKI.2.1 hKI.2.2 (hfreeW K hK hKJ hKI), ?_⟩
    intro e
    have := hfreeW K hK hKJ hKI _ hcW
    rw [e] at this
    exact this ⟨hNc1, hNc2⟩)
  have hNnot : newIv I (ownT (T.erase J) I) i sb ∉ T.erase J := by
    intro h
    obtain ⟨hNJ, hNT⟩ := Finset.mem_erase.mp h
    exact (key _ hNT hNJ).2 rfl
  refine ⟨?_, ?_, hNnot, ⟨hNI, hN1, hN2⟩⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with h | hK
    · subst h
      have r2 : I.2 ≤ m + 1 := hIroot.2
      refine ⟨hNlt, by omega, ?_⟩
      rintro ⟨h0, h1⟩
      apply hNI
      exact Prod.ext (by omega) (by omega)
    · exact f.valid K (Finset.mem_erase.mp hK).2
  · intro K hK K' hK' hne
    rcases Finset.mem_insert.mp hK with h | hK <;> rcases Finset.mem_insert.mp hK' with h' | hK'
    · exact (hne (h.trans h'.symm)).elim
    · subst h
      exact lam_symm (key K' (Finset.mem_erase.mp hK').2 (Finset.mem_erase.mp hK').1).1
    · subst h'
      exact (key K (Finset.mem_erase.mp hK).2 (Finset.mem_erase.mp hK).1).1
    · exact f.lam K (Finset.mem_erase.mp hK).2 K' (Finset.mem_erase.mp hK').2 hne

end Family

theorem wf_le {W : Finset ℕ} {k l : ℕ} (hkl : k ≤ l) (hl : l < W.card) : wf W k ≤ wf W l := by
  rcases Nat.lt_or_eq_of_le hkl with h | h
  · exact (wf_lt h hl).le
  · rw [h]

theorem wf_surj {W : Finset ℕ} {c : ℕ} (hc : c ∈ W) : ∃ k, k < W.card ∧ wf W k = c := by
  have : c ∈ Set.range (W.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hc
  obtain ⟨⟨k, hk⟩, e⟩ := this
  refine ⟨k, hk, ?_⟩
  unfold wf
  rw [dif_pos hk]
  exact e

theorem wf_inj {W : Finset ℕ} {k l : ℕ} (hk : k < W.card) (hl : l < W.card) (e : wf W k = wf W l) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact absurd e (wf_lt h hl).ne
  · exact h
  · exact absurd e (wf_lt h hk).ne'

/-- The w-cells inside the re-split interval are exactly those of index `i, ..., i + sb - 1`: there are `sb` of them. -/
theorem in_new_card {I : Node} {W : Finset ℕ} {i sb : ℕ} (hW : ∀ c ∈ W, I.1 ≤ c ∧ c < I.2) (hi : i + sb ≤ W.card) :
    (W.filter (fun c => (newIv I W i sb).1 ≤ c ∧ c < (newIv I W i sb).2)).card = sb := by
  have heq : W.filter (fun c => (newIv I W i sb).1 ≤ c ∧ c < (newIv I W i sb).2) =
      (Finset.range sb).image (fun k => wf W (i + k)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hc, h1, h2⟩
      obtain ⟨k, hk, rfl⟩ := wf_surj hc
      have hik : i ≤ k := by
        by_contra hlt
        rw [newIv_fst] at h1
        split_ifs at h1 with h0
        · omega
        · have := wf_le (W := W) (show k ≤ i - 1 by omega) (show i - 1 < W.card by omega)
          omega
      have hks : k < i + sb := by
        by_contra hge
        rw [newIv_snd] at h2
        split_ifs at h2 with h1'
        · omega
        · have := wf_le (W := W) (show i + sb ≤ k by omega) hk
          omega
      exact ⟨k - i, by omega, by rw [show i + (k - i) = k by omega]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨wf_mem (by omega), ?_, ?_⟩
      · rw [newIv_fst]
        split_ifs with h0
        · exact (hW _ (wf_mem (by omega))).1
        · have := wf_lt (W := W) (show i - 1 < i + k by omega) (show i + k < W.card by omega)
          omega
      · rw [newIv_snd]
        split_ifs with h1
        · exact (hW _ (wf_mem (by omega))).2
        · exact wf_lt (show i + k < i + sb by omega) (show i + sb < W.card by omega)
  rw [heq, Finset.card_image_of_injOn]
  · exact Finset.card_range sb
  · intro x hx y hy e
    have hx' : x < sb := Finset.mem_range.mp hx
    have hy' : y < sb := Finset.mem_range.mp hy
    have := wf_inj (W := W) (show i + x < W.card by omega) (show i + y < W.card by omega) e
    omega

section Kids
variable {m : ℕ} {T : Finset Node} (f : Frame m T)
include f

/-- The own cells of the outer node `I` in the re-split family: the w-cells outside `J'`. -/
theorem own_outer {I J : Node} {i sb : ℕ} :
    ownT (insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J)) I =
      (ownT (T.erase J) I).filter (fun c => ¬ ((newIv I (ownT (T.erase J) I) i sb).1 ≤ c ∧
        c < (newIv I (ownT (T.erase J) I) i sb).2)) ∨
    ¬ AST.Inside (newIv I (ownT (T.erase J) I) i sb) I := by
  by_cases hN : AST.Inside (newIv I (ownT (T.erase J) I) i sb) I
  · left
    ext c
    simp only [ownT, Finset.mem_filter, Finset.forall_mem_insert]
    constructor
    · rintro ⟨hc, h1, h2⟩
      exact ⟨⟨hc, h2⟩, h1 hN⟩
    · rintro ⟨⟨hc, h2⟩, h1⟩
      exact ⟨hc, fun _ => h1, h2⟩
  · exact Or.inr hN

/-- The own cells of a new inner interval `N` (strictly inside `I`, nested in or disjoint from every member other than `J`, holding
a w-cell): the w-cells inside `N`. -/
theorem own_inner_gen {I J N : Node} {W : Finset ℕ} (hWdef : W = ownT (T.erase J) I)
    (hNnot : N ∉ T.erase J) (hN1 : I.1 ≤ N.1) (hN2 : N.2 ≤ I.2)
    (hlam : ∀ K ∈ T.erase J, AST.Lam K.1 K.2 N.1 N.2)
    {c0 : ℕ} (hc0 : c0 ∈ W) (hc01 : N.1 ≤ c0) (hc02 : c0 < N.2) :
    ownT (insert N (T.erase J)) N = W.filter (fun c => N.1 ≤ c ∧ c < N.2) := by
  have memW : ∀ c, c ∈ W ↔ (I.1 ≤ c ∧ c < I.2) ∧ ∀ K ∈ T.erase J, AST.Inside K I → ¬ (K.1 ≤ c ∧ c < K.2) := by
    intro c
    rw [hWdef, Finset.mem_filter, Finset.mem_Ico]
  ext c
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico, memW]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hn⟩
    refine ⟨⟨⟨by omega, by omega⟩, fun K hK hKI hcK => ?_⟩, hc1, hc2⟩
    obtain ⟨k1, k2⟩ := hcK
    have hKN : K ≠ N := fun e => hNnot (e ▸ hK)
    rcases hlam K hK with ap | sub | sub
    · rcases ap with h | h <;> omega
    · obtain ⟨s1, s2⟩ := sub
      exact ((memW c0).mp hc0).2 K hK hKI ⟨by omega, by omega⟩
    · exact hn K (Finset.mem_insert_of_mem hK) ⟨hKN, sub⟩ ⟨k1, k2⟩
  · rintro ⟨⟨_, hfree⟩, hc1, hc2⟩
    refine ⟨⟨hc1, hc2⟩, fun K hK hKN hcK => ?_⟩
    obtain ⟨hne, k1, k2⟩ := hKN
    rcases Finset.mem_insert.mp hK with e | hK
    · exact hne e
    · by_cases e : K = I
      · subst e
        exact hne (Prod.ext (by omega) (by omega))
      · exact hfree K hK ⟨e, le_trans hN1 k1, le_trans k2 hN2⟩ hcK

/-- Every node other than `I`, `J` and the new interval keeps its own cells in the re-split family. -/
theorem own_other_gen {I J N K : Node} (hI : I ∈ nodes m T) (hJ : J ∈ child T I)
    (hN1 : I.1 ≤ N.1) (hN2 : N.2 ≤ I.2) {c0 : ℕ} (hc01 : N.1 ≤ c0) (hc02 : c0 < N.2)
    (hc0free : ∀ K ∈ T, K ≠ J → AST.Inside K I → ¬ (K.1 ≤ c0 ∧ c0 < K.2))
    (hK : K ∈ nodes m T) (hKJ : K ≠ J) (hKI : K ≠ I) :
    ownT (insert N (T.erase J)) K = ownT T K := by
  obtain ⟨jt, ji, jm⟩ := Finset.mem_filter.mp hJ
  have hJpos := (f.valid J jt).1
  have j1 : I.1 ≤ J.1 := ji.2.1
  have j2 : J.2 ≤ I.2 := ji.2.2
  -- the family members strictly inside K agree, apart from J and N, which are not inside K or are covered by I
  ext c
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro hcK
  rcases f.laminar hI hK with ap | sub | sub
  · -- I and K disjoint: neither J nor N is inside K
    have hJK : ¬ AST.Inside J K := by
      rintro ⟨_, a1, a2⟩
      rcases ap with h | h <;> omega
    have hNK : ¬ AST.Inside N K := by
      rintro ⟨_, a1, a2⟩
      rcases ap with h | h <;> omega
    constructor
    · intro hn K0 hK0 hK0K hc
      by_cases e : K0 = J
      · subst e
        exact hJK hK0K
      · exact hn K0 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hK0⟩)) hK0K hc
    · intro hn K0 hK0 hK0K hc
      rcases Finset.mem_insert.mp hK0 with e | hK0
      · subst e
        exact hNK hK0K
      · exact hn K0 (Finset.mem_erase.mp hK0).2 hK0K hc
  · -- K ⊆ I, K ≠ I: K strictly inside I, a member of T
    have hKin : AST.Inside K I := ⟨hKI, sub.1, sub.2⟩
    have hKT : K ∈ T := by
      rcases Finset.mem_insert.mp hK with e | h
      · exfalso
        have s1 : I.1 ≤ K.1 := sub.1
        have s2 : K.2 ≤ I.2 := sub.2
        have r1 : K.1 = 0 := by rw [e]
        have r2 : K.2 = m + 1 := by rw [e]
        have i2 : I.2 ≤ m + 1 := (f.root_incl hI).2
        exact hKI (Prod.ext (by omega) (by omega))
      · exact h
    have hJK : ¬ AST.Inside J K := fun h => jm K hKT h hKin
    have hNK : ¬ AST.Inside N K := by
      rintro ⟨_, a1, a2⟩
      exact hc0free K hKT hKJ hKin ⟨by omega, by omega⟩
    constructor
    · intro hn K0 hK0 hK0K hc
      by_cases e : K0 = J
      · subst e
        exact hJK hK0K
      · exact hn K0 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hK0⟩)) hK0K hc
    · intro hn K0 hK0 hK0K hc
      rcases Finset.mem_insert.mp hK0 with e | hK0
      · subst e
        exact hNK hK0K
      · exact hn K0 (Finset.mem_erase.mp hK0).2 hK0K hc
  · -- I ⊆ K, I ≠ K: I strictly inside K, a member of T (not the root)
    have hIK : AST.Inside I K := ⟨fun e => hKI e.symm, sub.1, sub.2⟩
    have hIT : I ∈ T := by
      rcases Finset.mem_insert.mp hI with e | h
      · exfalso
        have s1 : K.1 ≤ I.1 := sub.1
        have s2 : I.2 ≤ K.2 := sub.2
        have r1 : I.1 = 0 := by rw [e]
        have r2 : I.2 = m + 1 := by rw [e]
        have k2 : K.2 ≤ m + 1 := (f.root_incl hK).2
        exact hKI (Prod.ext (by omega) (by omega))
      · exact h
    have hIJ : I ≠ J := fun e => ji.1 e.symm
    constructor
    · intro hn K0 hK0 hK0K hc
      by_cases e : K0 = J
      · subst e
        exact hn I (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hIJ, hIT⟩)) hIK
          ⟨le_trans ji.2.1 hc.1, lt_of_lt_of_le hc.2 ji.2.2⟩
      · exact hn K0 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hK0⟩)) hK0K hc
    · intro hn K0 hK0 hK0K hc
      rcases Finset.mem_insert.mp hK0 with e | hK0
      · subst e
        exact hn I hIT hIK ⟨le_trans hN1 hc.1, lt_of_lt_of_le hc.2 hN2⟩
      · exact hn K0 (Finset.mem_erase.mp hK0).2 hK0K hc

/-- the
outer node `I` has `|W| - sb + 1` children, `J'` has `sb + 1`, every other node of `T` (not `J`) keeps its number of children. -/
theorem resplit_T3 {I J : Node} (hI : I ∈ nodes m T) (hJ : J ∈ child T I) {i sb : ℕ}
    (hi : i + sb ≤ (ownT (T.erase J) I).card) (hsb : 1 ≤ sb) (hsa : sb < (ownT (T.erase J) I).card) :
    AST.kids (insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J)) I = ((ownT (T.erase J) I).card - sb) + 1 ∧
    AST.kids (insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J)) (newIv I (ownT (T.erase J) I) i sb) = sb + 1 ∧
    ∀ K ∈ nodes m T, K ≠ J → K ≠ I →
      AST.kids (insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J)) K = AST.kids T K := by
  obtain ⟨hval, hlam, hNnot, hNin⟩ := resplit_T1 f hI hi hsb hsa
  have f' : Frame m (insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J)) := ⟨hval, hlam⟩
  have hWI : ∀ c ∈ ownT (T.erase J) I, I.1 ≤ c ∧ c < I.2 := fun c hc => Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1
  obtain ⟨hN1, hN2, hNc1, hNc2, hcW⟩ := newIv_facts hWI hi hsb
  have hcnt := in_new_card (I := I) hWI hi
  have hIJ : I ≠ J := fun e => (Finset.mem_filter.mp hJ).2.1.1 e.symm
  have hfree : ∀ K ∈ T, K ≠ J → AST.Inside K I →
      ¬ (K.1 ≤ wf (ownT (T.erase J) I) i ∧ wf (ownT (T.erase J) I) i < K.2) :=
    fun K hK hKJ hKI => (Finset.mem_filter.mp hcW).2 K (Finset.mem_erase.mpr ⟨hKJ, hK⟩) hKI
  have hmem : ∀ K ∈ nodes m T, K ≠ J → K ∈ nodes m (insert (newIv I (ownT (T.erase J) I) i sb) (T.erase J)) := by
    intro K hK hKJ
    rcases Finset.mem_insert.mp hK with e | h
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hKJ, h⟩))
  refine ⟨?_, ?_, ?_⟩
  · rw [f'.kids_own (hmem I hI hIJ)]
    rcases own_outer f (T := T) (I := I) (J := J) (i := i) (sb := sb) with h | h
    · rw [h]
      first
        | (have := Finset.card_filter_add_card_filter_not (s := ownT (T.erase J) I)
            (fun c => (newIv I (ownT (T.erase J) I) i sb).1 ≤ c ∧ c < (newIv I (ownT (T.erase J) I) i sb).2)
           omega)
        | (rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
           omega)
    · exact absurd hNin h
  · have hlamN : ∀ K ∈ T.erase J, AST.Lam K.1 K.2 (newIv I (ownT (T.erase J) I) i sb).1
        (newIv I (ownT (T.erase J) I) i sb).2 :=
      fun K hK => hlam K (Finset.mem_insert_of_mem hK) _ (Finset.mem_insert_self _ _) (fun e => hNnot (e ▸ hK))
    rw [f'.kids_own (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      own_inner_gen f rfl hNnot hN1 hN2 hlamN hcW hNc1 hNc2, hcnt]
  · intro K hK hKJ hKI
    rw [f'.kids_own (hmem K hK hKJ), f.kids_own hK, own_other_gen f hI hJ hN1 hN2 hNc1 hNc2 hfree hK hKJ hKI]

end Kids

/-- The node of the old tree whose label a node of the re-split family carries. -/
noncomputable def src (I N p q : Node) (K : Node) : Node := if K = I then p else if K = N then q else K

theorem src_I {I N p q : Node} : src I N p q I = p := by
  unfold src
  rw [if_pos rfl]

theorem src_N {I N p q : Node} (h : N ≠ I) : src I N p q N = q := by
  unfold src
  rw [if_neg h, if_pos rfl]

theorem src_o {I N p q K : Node} (h1 : K ≠ I) (h2 : K ≠ N) : src I N p q K = K := by
  unfold src
  rw [if_neg h1, if_neg h2]

/-- The swapped labelling. -/
noncomputable def swapLab {α : Type*} (lab : Node → α) (I N p q : Node) : Node → α := fun K => lab (src I N p q K)

section Labels
variable {m : ℕ} {T : Finset Node} (f : Frame m T)
include f

/-- `src` is a bijection from the nodes of the re-split family onto the nodes of the old tree. -/
theorem src_bij {I J N p q : Node} (hI : I ∈ nodes m T) (hJ : J ∈ child T I) (hNnot : N ∉ T.erase J)
    (hNI : N ≠ I) (hNr : N ≠ root m) (hpq : (p = J ∧ q = I) ∨ (p = I ∧ q = J)) :
    Set.BijOn (src I N p q) (↑(nodes m (insert N (T.erase J))) : Set Node) (↑(nodes m T) : Set Node) := by
  obtain ⟨jt, ji, _⟩ := Finset.mem_filter.mp hJ
  have hIJ : I ≠ J := fun e => ji.1 e.symm
  have hJr : J ≠ root m := f.nonroot jt
  have hJn : J ∈ nodes m T := Finset.mem_insert_of_mem jt
  have hpn : p ∈ nodes m T := by rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hqn : q ∈ nodes m T := by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hpq' : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact fun e => hIJ e.symm; exact hIJ]
  have hpIJ : p = I ∨ p = J := by rcases hpq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inr h; exact Or.inl h]
  have hqIJ : q = I ∨ q = J := by rcases hpq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  -- a node of the new family other than I and N is a node of the old tree other than I and J
  have other : ∀ K ∈ nodes m (insert N (T.erase J)), K ≠ I → K ≠ N → K ∈ nodes m T ∧ K ≠ J := by
    intro K hK hKI hKN
    rcases Finset.mem_insert.mp hK with e | hK
    · exact ⟨Finset.mem_insert.mpr (Or.inl e), fun e' => hJr (e' ▸ e)⟩
    · rcases Finset.mem_insert.mp hK with e | hK
      · exact (hKN e).elim
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mp hK).2, (Finset.mem_erase.mp hK).1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    unfold src
    split_ifs with h1 h2
    · exact hpn
    · exact hqn
    · exact (other K hK h1 h2).1
  · intro K1 hK1 K2 hK2 e
    have cls : ∀ K : Node, (K = I) ∨ (K = N) ∨ (K ≠ I ∧ K ≠ N) := by
      intro K
      by_cases h1 : K = I
      · exact Or.inl h1
      by_cases h2 : K = N
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h1, h2⟩)
    rcases cls K1 with r1 | r1 | ⟨r1, r1'⟩ <;> rcases cls K2 with r2 | r2 | ⟨r2, r2'⟩
    · exact r1.trans r2.symm
    · rw [r1, r2, src_I, src_N hNI] at e
      exact (hpq' e).elim
    · rw [r1, src_I, src_o r2 r2'] at e
      obtain ⟨_, hK2J⟩ := other K2 hK2 r2 r2'
      rcases hpIJ with h | h
      · exact (r2 (e.symm.trans h)).elim
      · exact (hK2J (e.symm.trans h)).elim
    · rw [r1, r2, src_N hNI, src_I] at e
      exact (hpq' e.symm).elim
    · exact r1.trans r2.symm
    · rw [r1, src_N hNI, src_o r2 r2'] at e
      obtain ⟨_, hK2J⟩ := other K2 hK2 r2 r2'
      rcases hqIJ with h | h
      · exact (r2 (e.symm.trans h)).elim
      · exact (hK2J (e.symm.trans h)).elim
    · rw [r2, src_o r1 r1', src_I] at e
      obtain ⟨_, hK1J⟩ := other K1 hK1 r1 r1'
      rcases hpIJ with h | h
      · exact (r1 (e.trans h)).elim
      · exact (hK1J (e.trans h)).elim
    · rw [r2, src_o r1 r1', src_N hNI] at e
      obtain ⟨_, hK1J⟩ := other K1 hK1 r1 r1'
      rcases hqIJ with h | h
      · exact (r1 (e.trans h)).elim
      · exact (hK1J (e.trans h)).elim
    · rw [src_o r1 r1', src_o r2 r2'] at e
      exact e
  · intro K hK
    have hNn : N ∈ nodes m (insert N (T.erase J)) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hIn : I ∈ nodes m (insert N (T.erase J)) := by
      rcases Finset.mem_insert.mp hI with e | h
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hIJ, h⟩))
    by_cases kI : K = I
    · subst kI
      rcases hpIJ with h | h
      · exact ⟨K, hIn, by rw [src_I, h]⟩
      · refine ⟨N, hNn, ?_⟩
        rw [src_N hNI]
        rcases hqIJ with h' | h'
        · exact h'
        · exact (hpq' (h.trans h'.symm)).elim
    by_cases kJ : K = J
    · subst kJ
      rcases hpIJ with h | h
      · refine ⟨N, hNn, ?_⟩
        rw [src_N hNI]
        rcases hqIJ with h' | h'
        · exact (hpq' (h.trans h'.symm)).elim
        · exact h'
      · exact ⟨I, hIn, by rw [src_I, h]⟩
    · have hKN : K ≠ N := by
        intro e
        rcases Finset.mem_insert.mp hK with e' | h
        · exact hNr (e.symm.trans e')
        · exact hNnot (e ▸ Finset.mem_erase.mpr ⟨kJ, h⟩)
      refine ⟨K, ?_, src_o kI hKN⟩
      rcases Finset.mem_insert.mp hK with e | h
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨kJ, h⟩))

theorem resplit_T2 {α : Type*} {lab : Node → α} {S : Set α} {I J N p q : Node} (hI : I ∈ nodes m T) (hJ : J ∈ child T I)
    (hNnot : N ∉ T.erase J) (hNI : N ≠ I) (hNr : N ≠ root m) (hpq : (p = J ∧ q = I) ∨ (p = I ∧ q = J))
    (hB : Set.BijOn lab (↑(nodes m T) : Set Node) S) :
    Set.BijOn (swapLab lab I N p q) (↑(nodes m (insert N (T.erase J))) : Set Node) S :=
  hB.comp (src_bij f hI hJ hNnot hNI hNr hpq)

/-- (S): every kept member `K` keeps the set of labels of its closed subtree in the re-split family with the swapped labelling. -/
theorem resplit_S {α : Type*} {lab : Node → Finset α} {I J N p q : Node} (hI : I ∈ nodes m T) (hJ : J ∈ child T I)
    (hNnot : N ∉ T.erase J) (hNin : AST.Inside N I) (hNlt : N.1 < N.2)
    (hNfree : ∀ K ∈ T, K ≠ J → AST.Inside K I → ¬ AST.Sub K.1 K.2 N.1 N.2)
    (hpq : (p = J ∧ q = I) ∨ (p = I ∧ q = J)) :
    ∀ K ∈ T.erase J, ∀ C : α,
      (∃ K0 ∈ T, AST.Sub K.1 K.2 K0.1 K0.2 ∧ C ∈ lab K0) ↔
        (∃ K0 ∈ insert N (T.erase J), AST.Sub K.1 K.2 K0.1 K0.2 ∧ C ∈ swapLab lab I N p q K0) := by
  intro K hK C
  obtain ⟨hKJ, hKT⟩ := Finset.mem_erase.mp hK
  obtain ⟨jt, ji, jm⟩ := Finset.mem_filter.mp hJ
  have hIJ : I ≠ J := fun e => ji.1 e.symm
  have hJpos := (f.valid J jt).1
  have j1 : I.1 ≤ J.1 := ji.2.1
  have j2 : J.2 ≤ I.2 := ji.2.2
  have hNI : N ≠ I := hNin.1
  have n1 : I.1 ≤ N.1 := hNin.2.1
  have n2 : N.2 ≤ I.2 := hNin.2.2
  by_cases hIK : AST.Sub K.1 K.2 I.1 I.2
  · have k1 : K.1 ≤ I.1 := hIK.1
    have k2 : I.2 ≤ K.2 := hIK.2
    have hIT : I ∈ T := by
      rcases Finset.mem_insert.mp hI with e | h
      · exfalso
        have r1 : I.1 = 0 := by rw [e]
        have r2 : I.2 = m + 1 := by rw [e]
        have := f.valid K hKT
        exact this.2.2 ⟨by omega, by have := this.2.1; omega⟩
      · exact h
    have hIn : I ∈ insert N (T.erase J) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hIJ, hIT⟩)
    have hNs : AST.Sub K.1 K.2 N.1 N.2 := ⟨le_trans k1 n1, le_trans n2 k2⟩
    have hJs : AST.Sub K.1 K.2 J.1 J.2 := ⟨le_trans k1 j1, le_trans j2 k2⟩
    constructor
    · rintro ⟨K0, hK0, hs, hc⟩
      by_cases e1 : K0 = I
      · rw [e1] at hc
        rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · refine ⟨N, Finset.mem_insert_self _ _, hNs, ?_⟩
          show C ∈ lab (src I N p q N)
          rw [src_N hNI, hq]
          exact hc
        · refine ⟨I, hIn, hIK, ?_⟩
          show C ∈ lab (src I N p q I)
          rw [src_I, hp]
          exact hc
      by_cases e2 : K0 = J
      · rw [e2] at hc
        rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · refine ⟨I, hIn, hIK, ?_⟩
          show C ∈ lab (src I N p q I)
          rw [src_I, hp]
          exact hc
        · refine ⟨N, Finset.mem_insert_self _ _, hNs, ?_⟩
          show C ∈ lab (src I N p q N)
          rw [src_N hNI, hq]
          exact hc
      · have e3 : K0 ≠ N := fun e => hNnot (e ▸ Finset.mem_erase.mpr ⟨e2, hK0⟩)
        refine ⟨K0, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e2, hK0⟩), hs, ?_⟩
        show C ∈ lab (src I N p q K0)
        rw [src_o e1 e3]
        exact hc
    · rintro ⟨K0, hK0, hs, hc⟩
      change C ∈ lab (src I N p q K0) at hc
      by_cases e1 : K0 = I
      · rw [e1, src_I] at hc
        rcases hpq with ⟨hp, _⟩ | ⟨hp, _⟩
        · rw [hp] at hc
          exact ⟨J, jt, hJs, hc⟩
        · rw [hp] at hc
          exact ⟨I, hIT, hIK, hc⟩
      by_cases e3 : K0 = N
      · rw [e3, src_N hNI] at hc
        rcases hpq with ⟨_, hq⟩ | ⟨_, hq⟩
        · rw [hq] at hc
          exact ⟨I, hIT, hIK, hc⟩
        · rw [hq] at hc
          exact ⟨J, jt, hJs, hc⟩
      · rw [src_o e1 e3] at hc
        rcases Finset.mem_insert.mp hK0 with e | hK0
        · exact (e3 e).elim
        · exact ⟨K0, (Finset.mem_erase.mp hK0).2, hs, hc⟩
  · -- `I` is not inside `K`: `K` is disjoint from `I` or strictly inside it; nothing inside `K` is `I`, `J` or `N`
    have hKlam := f.laminar hI (Finset.mem_insert_of_mem hKT)
    have out : ∀ K0 : Node, AST.Sub K.1 K.2 K0.1 K0.2 → K0.1 < K0.2 → K0 ≠ I ∧ K0 ≠ J ∧ K0 ≠ N := by
      intro K0 hs hlt
      obtain ⟨s1, s2⟩ := hs
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact hIK ⟨s1, s2⟩
      · rintro rfl
        rcases hKlam with ap | sub | sub
        · rcases ap with h | h <;> omega
        · have hKin : AST.Inside K I := ⟨fun e => hIK (by rw [e]; exact ⟨le_rfl, le_rfl⟩), sub.1, sub.2⟩
          exact jm K hKT ⟨fun e => hKJ e.symm, s1, s2⟩ hKin
        · exact hIK sub
      · rintro rfl
        rcases hKlam with ap | sub | sub
        · rcases ap with h | h <;> omega
        · have hKin : AST.Inside K I := ⟨fun e => hIK (by rw [e]; exact ⟨le_rfl, le_rfl⟩), sub.1, sub.2⟩
          exact hNfree K hKT hKJ hKin ⟨s1, s2⟩
        · exact hIK sub
    constructor
    · rintro ⟨K0, hK0, hs, hc⟩
      obtain ⟨o1, o2, o3⟩ := out K0 hs (f.valid K0 hK0).1
      refine ⟨K0, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨o2, hK0⟩), hs, ?_⟩
      show C ∈ lab (src I N p q K0)
      rw [src_o o1 o3]
      exact hc
    · rintro ⟨K0, hK0, hs, hc⟩
      change C ∈ lab (src I N p q K0) at hc
      rcases Finset.mem_insert.mp hK0 with e | hK0
      · exact absurd e (out K0 hs (by rw [e]; exact hNlt)).2.2
      · obtain ⟨o1, o2, o3⟩ := out K0 hs (f.valid K0 (Finset.mem_erase.mp hK0).2).1
        rw [src_o o1 o3] at hc
        exact ⟨K0, (Finset.mem_erase.mp hK0).2, hs, hc⟩

/-- (K): every node of the old tree other than `I` and `J` keeps its label. -/
theorem resplit_K {α : Type*} {lab : Node → α} {I J N p q : Node} (hNnot : N ∉ T.erase J) (hNr : N ≠ root m) :
    ∀ K ∈ nodes m T, K ≠ I → K ≠ J → swapLab lab I N p q K = lab K := by
  intro K hK hKI hKJ
  have hKN : K ≠ N := by
    intro e
    rcases Finset.mem_insert.mp hK with e' | h
    · exact hNr (e.symm.trans e')
    · exact hNnot (e ▸ Finset.mem_erase.mpr ⟨hKJ, h⟩)
  show lab (src I N p q K) = lab K
  rw [src_o hKI hKN]

end Labels

end MTR

namespace MTC

open AST
open Classical

def WTail (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos))
    (cR : MaxChainOn (setM L pos)) (Fm : Finset (ℕ × ℕ)) (lab : ℕ × ℕ → Finset (Fin t)) : Prop :=
  (∀ j, ∀ I ∈ insert (0, n / 2 + 1) Fm, lab I = unitOf cL j → I.1 = 0) ∧
  (∀ i j, i < j → ∀ I ∈ insert (0, n / 2 + 1) Fm, ∀ J ∈ insert (0, n / 2 + 1) Fm,
    lab I = unitOf cL i → lab J = unitOf cL j → Inside I J) ∧
  (∀ j, ∀ I ∈ insert (0, n / 2 + 1) Fm, lab I = unitOf cR j → I.2 = n / 2 + 1) ∧
  (∀ i j, i < j → ∀ I ∈ insert (0, n / 2 + 1) Fm, ∀ J ∈ insert (0, n / 2 + 1) Fm,
    lab I = unitOf cR i → lab J = unitOf cR j → Inside I J) ∧
  (∀ I ∈ insert (0, n / 2 + 1) Fm, IsFirstUnit cL (lab I) → ∀ J ∈ Fm, Inside J I → J.1 ≠ 0) ∧
  ((setP L pos).card = 0 → ∀ J ∈ Fm, J.1 ≠ 0) ∧
  (∀ I ∈ insert (0, n / 2 + 1) Fm, IsFirstUnit cR (lab I) → ∀ J ∈ Fm, Inside J I → J.2 ≠ n / 2 + 1) ∧
  ((setM L pos).card = 0 → ∀ J ∈ Fm, J.2 ≠ n / 2 + 1) ∧
  (setN L pos ≠ ∅ → lab (0, n / 2 + 1) = guard L pos cL cR)

theorem rest_core (hC1 : ClaimC1) {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)}
    {cR : MaxChainOn (setM L pos)} {gX gY : Fin t → Bool} {F : Finset (AV t (n / 2))} {I J : ℕ × ℕ}
    (hOA : OpenA n L pos) (hF : IsPieceFacet n L pos cL cR gX gY F) (hpar : IsParent F I J)
    {p q : ℕ × ℕ} (hpq : (p = J ∧ q = I) ∨ (p = I ∧ q = J)) {i sb : ℕ} (hsbd : sb = adj n L pos cL cR (resid F q))
    (hi : i + sb ≤ adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F J))
    {N : ℕ × ℕ} (hN : N = MTR.newIv I (MTX.ownT ((ivs F).erase J) I) i sb)
    (hrest : WTail n L pos cL cR (insert N ((ivs F).erase J)) (MTR.swapLab (resid F) I N p q)) :
    IsWTree n L pos cL cR (insert N ((ivs F).erase J)) (MTR.swapLab (resid F) I N p q) ∧
    N ∉ (ivs F).erase J ∧ Inside N I ∧
    (∀ K ∈ nodes F, K ≠ I → K ≠ J → MTR.swapLab (resid F) I N p q K = resid F K) ∧
    (∀ K ∈ (ivs F).erase J, ∀ C : Fin t,
      (∃ K0 ∈ ivs F, Sub K.1 K.2 K0.1 K0.2 ∧ C ∈ resid F K0) ↔
        (∃ K0 ∈ insert N ((ivs F).erase J), Sub K.1 K.2 K0.1 K0.2 ∧ C ∈ MTR.swapLab (resid F) I N p q K0)) ∧
    MTR.swapLab (resid F) I N p q I = resid F p := by
  have hW := (hC1 n t L pos cL cR gX gY hOA).1 F hF
  have f : MTX.Frame (n / 2) (ivs F) := MTX.W_frame' hW
  have hI : I ∈ MTX.nodes (n / 2) (ivs F) := hpar.1
  have hJ : J ∈ MTX.child (ivs F) I := Finset.mem_filter.mpr ⟨hpar.2.1, hpar.2.2.1, hpar.2.2.2⟩
  have hWc : (MTX.ownT ((ivs F).erase J) I).card =
      adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F J) := MTX.facet_contract hW hpar
  have hJn : J ∈ MTX.nodes (n / 2) (ivs F) := Finset.mem_insert_of_mem hpar.2.1
  have aI := MTX.W_adj_pos hW hI
  have aJ := MTX.W_adj_pos hW hJn
  have hsb1 : 1 ≤ sb := by
    rcases hpq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rw [hq] at hsbd <;> omega
  have hsa : sb < (MTX.ownT ((ivs F).erase J) I).card := by
    rw [hWc]
    rcases hpq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rw [hq] at hsbd <;> omega
  have hi' : i + sb ≤ (MTX.ownT ((ivs F).erase J) I).card := by
    rw [hWc]
    exact hi
  obtain ⟨hT1a, hT1b, hNnot, hNin⟩ := MTR.resplit_T1 f hI hi' hsb1 hsa
  rw [← hN] at hT1a hT1b hNnot hNin
  obtain ⟨k1, k2, k3⟩ := MTR.resplit_T3 f hI hJ hi' hsb1 hsa
  rw [← hN] at k1 k2 k3
  have hIroot := f.root_incl hI
  have hNI : N ≠ I := hNin.1
  have hNr : N ≠ MTX.root (n / 2) := by
    intro e
    have r1 : N.1 = 0 := by rw [e]
    have r2 : N.2 = n / 2 + 1 := by rw [e]
    have i2 : I.2 ≤ n / 2 + 1 := hIroot.2
    have n1 : I.1 ≤ N.1 := hNin.2.1
    have n2 : N.2 ≤ I.2 := hNin.2.2
    exact hNI (Prod.ext (by omega) (by omega))
  have hB := MTR.resplit_T2 f (lab := resid F) (S := (↑(labels L pos cL cR) : Set (Finset (Fin t))))
    hI hJ hNnot hNI hNr hpq hW.2.2.1
  have hT3 : ∀ K ∈ insert (0, n / 2 + 1) (insert N ((ivs F).erase J)),
      kids (insert N ((ivs F).erase J)) K = adj n L pos cL cR (MTR.swapLab (resid F) I N p q K) + 1 := by
    intro K hK
    by_cases e1 : K = I
    · rw [e1, k1]
      show _ = adj n L pos cL cR (resid F (MTR.src I N p q I)) + 1
      rw [MTR.src_I, hWc]
      rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hq] at hsbd <;> rw [hp] <;> omega
    by_cases e2 : K = N
    · rw [e2, k2]
      show _ = adj n L pos cL cR (resid F (MTR.src I N p q N)) + 1
      rw [MTR.src_N hNI, hsbd]
    · have hKo : K ∈ MTX.nodes (n / 2) (ivs F) ∧ K ≠ J := by
        rcases Finset.mem_insert.mp hK with e | hK
        · exact ⟨Finset.mem_insert.mpr (Or.inl e), fun e' => f.nonroot hpar.2.1 (e' ▸ e)⟩
        · rcases Finset.mem_insert.mp hK with e | hK
          · exact (e2 e).elim
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mp hK).2, (Finset.mem_erase.mp hK).1⟩
      rw [k3 K hKo.1 hKo.2 e1, hW.2.2.2.1 K hKo.1]
      show _ = adj n L pos cL cR (resid F (MTR.src I N p q K)) + 1
      rw [MTR.src_o e1 e2]
  have hWI : ∀ c ∈ MTX.ownT ((ivs F).erase J) I, I.1 ≤ c ∧ c < I.2 :=
    fun c hc => Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1
  obtain ⟨_, _, hNc1, hNc2, hcW⟩ := MTR.newIv_facts hWI hi' hsb1
  rw [← hN] at hNc1 hNc2
  have hNfree : ∀ K ∈ ivs F, K ≠ J → Inside K I → ¬ Sub K.1 K.2 N.1 N.2 := by
    intro K hK hKJ hKI hs
    exact (Finset.mem_filter.mp hcW).2 K (Finset.mem_erase.mpr ⟨hKJ, hK⟩) hKI
      ⟨le_trans hs.1 hNc1, lt_of_lt_of_le hNc2 hs.2⟩
  refine ⟨⟨hT1a, hT1b, hB, hT3, hrest⟩, hNnot, hNin, MTR.resplit_K f hNnot hNr, ?_, ?_⟩
  · exact MTR.resplit_S f hI hJ hNnot hNin (hT1a N (Finset.mem_insert_self _ _)).1 hNfree hpq
  · show resid F (MTR.src I N p q I) = resid F p
    rw [MTR.src_I]

/-- What is left of MoveTree after `rest_core`: outer label from `J`, inner from `I`; -/
def MTRest : Prop :=
  ∀ (n t : ℕ) (L : Fin t → ℕ) (pos : Fin t → Bool) (cL : MaxChainOn (setP L pos)) (cR : MaxChainOn (setM L pos))
    (gX gY : Fin t → Bool) (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (F : Finset (AV t (n / 2))) (v : AV t (n / 2))
    (I : ℕ × ℕ),
    OpenA n L pos → IsMarks L pos BL BR BX BY → IsPieceFacet n L pos cL cR gX gY F → v ∈ F →
    IsParent F I (lo v, hi v) →
    (LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v) ∨ PullApplies L pos F I (lo v, hi v)) →
    ∃ (p q : ℕ × ℕ) (i : ℕ),
      ((p = (lo v, hi v) ∧ q = I ∧ LiftApplies L pos cL cR BL BR BX BY none F I (lo v, hi v)) ∨
        (p = I ∧ q = (lo v, hi v) ∧ PullApplies L pos F I (lo v, hi v))) ∧
      i + adj n L pos cL cR (resid F q) ≤ adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F (lo v, hi v)) ∧
      WTail n L pos cL cR
        (insert (MTR.newIv I (MTX.ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F q)))
          ((ivs F).erase (lo v, hi v)))
        (MTR.swapLab (resid F) I
          (MTR.newIv I (MTX.ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F q))) p q) ∧
      (p = I → ∀ G : Finset (AV t (n / 2)),
        ivs G = insert (MTR.newIv I (MTX.ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F q)))
          ((ivs F).erase (lo v, hi v)) →
        prefSize F pref I < prefSize G pref I)

theorem movetree_of_rest (hC1 : ClaimC1) (hR : MTRest) : MoveTree := by
  intro n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hF hv hpar hAB
  obtain ⟨p, q, i, hcase, hib, hrest, hP⟩ := hR n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hF hv hpar hAB
  have hpq : (p = (lo v, hi v) ∧ q = I) ∨ (p = I ∧ q = (lo v, hi v)) := by
    rcases hcase with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨hWT, hNnot, hNin, hK, hS, hlabI⟩ := rest_core hC1 hOA hF hpar hpq rfl hib rfl hrest
  refine ⟨_, _, hWT, hNnot, hNin, hK, hS, ?_⟩
  rcases hcase with ⟨h1, _, hL⟩ | ⟨h1, _, hPl⟩
  · left
    exact ⟨hL, by rw [hlabI, h1]⟩
  · right
    exact ⟨hPl, by rw [hlabI, h1], hP h1⟩

theorem movetree_unit_of_rest (h : Purity → PieceCover → ClaimC1 → MTRest) : MOVETREE :=
  fun hP hPC hC1 => movetree_of_rest hC1 (h hP hPC hC1)

end MTC

namespace MTQ

open AST
open Classical

section Units
variable {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}

theorem unitL_sub (cL : MaxChainOn (setP L pos)) (j : Fin (((setP L pos).card + 1) / 2)) : unitOf cL j ⊆ setP L pos := by
  intro x hx
  unfold unitOf at hx
  split_ifs at hx
  · exact cL.dom_sub j hx
  · exact cL.dom_sub j (Finset.mem_sdiff.mp hx).1

theorem unitR_sub (cR : MaxChainOn (setM L pos)) (j : Fin (((setM L pos).card + 1) / 2)) : unitOf cR j ⊆ setM L pos := by
  intro x hx
  unfold unitOf at hx
  split_ifs at hx
  · exact cR.dom_sub j hx
  · exact cR.dom_sub j (Finset.mem_sdiff.mp hx).1

theorem even_not_unitL {cL : MaxChainOn (setP L pos)} {C : Fin t} (hC : C ∈ setE L pos) (j) :
    ({C} : Finset (Fin t)) ≠ unitOf cL j := by
  intro e
  have hCu : C ∈ unitOf cL j := by
    rw [← e]
    exact Finset.mem_singleton_self C
  have h1 := unitL_sub cL j hCu
  simp only [setP, setE, Finset.mem_filter, Finset.mem_univ, true_and, IsP, IsE] at h1 hC
  obtain ⟨_, a⟩ := h1
  obtain ⟨_, b⟩ := hC
  omega

theorem even_not_unitR {cR : MaxChainOn (setM L pos)} {C : Fin t} (hC : C ∈ setE L pos) (j) :
    ({C} : Finset (Fin t)) ≠ unitOf cR j := by
  intro e
  have hCu : C ∈ unitOf cR j := by
    rw [← e]
    exact Finset.mem_singleton_self C
  have h1 := unitR_sub cR j hCu
  simp only [setM, setE, Finset.mem_filter, Finset.mem_univ, true_and, IsM, IsE] at h1 hC
  exact Bool.false_ne_true (h1.1.symm.trans hC.1)

theorem even_not_firstL {cL : MaxChainOn (setP L pos)} {C : Fin t} (hC : C ∈ setE L pos) :
    ¬ IsFirstUnit cL ({C} : Finset (Fin t)) := by
  rintro ⟨j, _, e⟩
  exact even_not_unitL hC j e.symm

theorem even_not_firstR {cR : MaxChainOn (setM L pos)} {C : Fin t} (hC : C ∈ setE L pos) :
    ¬ IsFirstUnit cR ({C} : Finset (Fin t)) := by
  rintro ⟨j, _, e⟩
  exact even_not_unitR hC j e.symm

end Units

/-- The preferred slot is a slot that is not forbidden, when there is one. -/
theorem pref_mem {t m : ℕ} {F : Finset (AV t m)} {I : ℕ × ℕ}
    (hne : ∃ j, j ≤ AST.width F I ∧ ¬ Forbidden F I j) :
    pref F I ≤ AST.width F I ∧ ¬ Forbidden F I (pref F I) := by
  have hS : ({j | j ≤ AST.width F I ∧ ¬ Forbidden F I j} : Set ℕ).Nonempty := hne
  unfold pref
  split_ifs
  · have hb : BddAbove ({j | j ≤ AST.width F I ∧ ¬ Forbidden F I j} : Set ℕ) := ⟨AST.width F I, fun j hj => hj.1⟩
    exact Nat.sSup_mem hS hb
  · exact Nat.sInf_mem hS

section Tail
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}

/-- the outer node `I` keeps its label, the new inner interval `N` carries the even singleton
`{C}` of the old child `J`; `N` holds a w-cell `c0`; `N` starts at leaf `0` only if `I` does and `I` does not own cell `0`, and
ends at the last leaf only if `I` does and `I` does not own the last cell. -/
theorem pull_tail_core {F : Finset (AV t (n / 2))} {I J N : ℕ × ℕ} {C : Fin t}
    (hW : IsWTree n L pos cL cR (ivs F) (resid F)) (hpar : IsParent F I J)
    (hCE : C ∈ setE L pos) (hJC : resid F J = {C})
    (hNin : Inside N I) {c0 : ℕ} (hc0 : c0 ∈ MTX.ownT ((ivs F).erase J) I) (hc1 : N.1 ≤ c0) (hc2 : c0 < N.2)
    (hL0 : N.1 = 0 → I.1 = 0 ∧ 0 ∉ ownCells F I)
    (hR0 : N.2 = n / 2 + 1 → I.2 = n / 2 + 1 ∧ n / 2 ∉ ownCells F I) :
    WTail n L pos cL cR (insert N ((ivs F).erase J)) (MTR.swapLab (resid F) I N I J) := by
  have f : MTX.Frame (n / 2) (ivs F) := MTX.W_frame' hW
  have hI : I ∈ MTX.nodes (n / 2) (ivs F) := hpar.1
  have hJF : J ∈ ivs F := hpar.2.1
  have hNI : N ≠ I := hNin.1
  have hIr := f.root_incl hI
  have hIpos := f.positive hI
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hW.2.2.2.2
  have labN : MTR.swapLab (resid F) I N I J N = {C} := by
    show resid F (MTR.src I N I J N) = {C}
    rw [MTR.src_N hNI, hJC]
  have labK : ∀ K, K ≠ N → MTR.swapLab (resid F) I N I J K = resid F K := by
    intro K hKN
    show resid F (MTR.src I N I J K) = resid F K
    by_cases h : K = I
    · rw [h, MTR.src_I]
    · rw [MTR.src_o h hKN]
  have memK : ∀ K ∈ insert (0, n / 2 + 1) (insert N ((ivs F).erase J)), K ≠ N →
      K ∈ insert (0, n / 2 + 1) (ivs F) ∧ (K = (0, n / 2 + 1) ∨ (K ∈ ivs F ∧ K ≠ J)) := by
    intro K hK hKN
    rcases Finset.mem_insert.mp hK with h | h
    · exact ⟨Finset.mem_insert.mpr (Or.inl h), Or.inl h⟩
    · rcases Finset.mem_insert.mp h with h | h
      · exact absurd h hKN
      · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h
        exact ⟨Finset.mem_insert_of_mem h2, Or.inr ⟨h2, h1⟩⟩
  have memF : ∀ K ∈ insert N ((ivs F).erase J), K ≠ N → K ∈ ivs F := by
    intro K hK hKN
    rcases Finset.mem_insert.mp hK with h | h
    · exact absurd h hKN
    · exact (Finset.mem_erase.mp h).2
  have noCover : ∀ K ∈ ivs F, K ≠ J → Inside K I → ¬ (K.1 ≤ N.1 ∧ N.2 ≤ K.2) := by
    intro K hK hKJ hKI hs
    exact (Finset.mem_filter.mp hc0).2 K (Finset.mem_erase.mpr ⟨hKJ, hK⟩) hKI ⟨le_trans hs.1 hc1, lt_of_lt_of_le hc2 hs.2⟩
  have hNr : (0, n / 2 + 1) ≠ N := by
    intro e
    have r1 : N.1 = 0 := by rw [← e]
    have r2 : N.2 = n / 2 + 1 := by rw [← e]
    have i2 : I.2 ≤ n / 2 + 1 := hIr.2
    exact hNI (Prod.ext (by have := hNin.2.1; omega) (by have := hNin.2.2; omega))
  -- a node `K` of the old tree containing `N` strictly is `I` or contains `I` strictly
  have above : ∀ K ∈ insert (0, n / 2 + 1) (ivs F), (K = (0, n / 2 + 1) ∨ (K ∈ ivs F ∧ K ≠ J)) → Inside N K →
      K = I ∨ (Inside I K ∧ I ∈ ivs F) := by
    intro K hK hK2 hIns
    by_cases hKI : K = I
    · exact Or.inl hKI
    right
    rcases f.laminar hI hK with ap | sub | sub
    · exfalso
      have a1 := hIns.2.1
      have a2 := hIns.2.2
      have a3 := hNin.2.1
      have a4 := hNin.2.2
      have a5 : N.1 < N.2 := lt_of_le_of_lt hc1 hc2
      rcases ap with h | h <;> omega
    · exfalso
      rcases hK2 with hKr | ⟨hKF, hKJ⟩
      · apply hKI
        have k1 : K.1 = 0 := by rw [hKr]
        have k2 : K.2 = n / 2 + 1 := by rw [hKr]
        have : I.2 ≤ n / 2 + 1 := hIr.2
        have := sub.1
        have := sub.2
        exact Prod.ext (by omega) (by omega)
      · exact noCover K hKF hKJ ⟨hKI, sub.1, sub.2⟩ ⟨hIns.2.1, hIns.2.2⟩
    · refine ⟨⟨fun e => hKI e.symm, sub.1, sub.2⟩, ?_⟩
      rcases Finset.mem_insert.mp hI with hIr' | hIF
      · exfalso
        apply hKI
        have hKr := f.root_incl hK
        have k1 : I.1 = 0 := by rw [hIr']
        have k2 : I.2 = n / 2 + 1 := by rw [hIr']
        have : K.2 ≤ n / 2 + 1 := hKr.2
        have := sub.1
        have := sub.2
        exact Prod.ext (by omega) (by omega)
      · exact hIF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j K hK hlab
    by_cases hKN : K = N
    · rw [hKN, labN] at hlab
      exact absurd hlab (even_not_unitL hCE j)
    · rw [labK K hKN] at hlab
      exact o1 j K (memK K hK hKN).1 hlab
  · intro a b hab K hK K' hK' h1 h2
    have hKN : K ≠ N := by
      rintro rfl
      rw [labN] at h1
      exact even_not_unitL hCE a h1
    have hKN' : K' ≠ N := by
      rintro rfl
      rw [labN] at h2
      exact even_not_unitL hCE b h2
    rw [labK K hKN] at h1
    rw [labK K' hKN'] at h2
    exact o2 a b hab K (memK K hK hKN).1 K' (memK K' hK' hKN').1 h1 h2
  · intro j K hK hlab
    by_cases hKN : K = N
    · rw [hKN, labN] at hlab
      exact absurd hlab (even_not_unitR hCE j)
    · rw [labK K hKN] at hlab
      exact o3 j K (memK K hK hKN).1 hlab
  · intro a b hab K hK K' hK' h1 h2
    have hKN : K ≠ N := by
      rintro rfl
      rw [labN] at h1
      exact even_not_unitR hCE a h1
    have hKN' : K' ≠ N := by
      rintro rfl
      rw [labN] at h2
      exact even_not_unitR hCE b h2
    rw [labK K hKN] at h1
    rw [labK K' hKN'] at h2
    exact o4 a b hab K (memK K hK hKN).1 K' (memK K' hK' hKN').1 h1 h2
  · intro K hK hfirst J0 hJ0 hIns
    have hKN : K ≠ N := by
      rintro rfl
      rw [labN] at hfirst
      exact even_not_firstL hCE hfirst
    rw [labK K hKN] at hfirst
    obtain ⟨hKm, hK2⟩ := memK K hK hKN
    by_cases hJ0N : J0 = N
    · rw [hJ0N] at hIns ⊢
      intro h0
      obtain ⟨hI1, hown⟩ := hL0 h0
      rcases above K hKm hK2 hIns with hKI | ⟨hIK, hIF⟩
      · rw [hKI] at hfirst
        apply hown
        simp only [ownCells, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro J1 hJ1 hJ1I hc
        exact o5 I hI hfirst J1 hJ1 hJ1I (by have := hc.1; omega)
      · exact o5 K hKm hfirst I hIF hIK hI1
    · exact o5 K hKm hfirst J0 (memF J0 hJ0 hJ0N) hIns
  · intro hP0 J0 hJ0
    by_cases hJ0N : J0 = N
    · rw [hJ0N]
      intro h0
      obtain ⟨hI1, hown⟩ := hL0 h0
      rcases Finset.mem_insert.mp hI with hIr' | hIF
      · apply hown
        simp only [ownCells, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro J1 hJ1 _ hc
        exact o6 hP0 J1 hJ1 (by have := hc.1; omega)
      · exact o6 hP0 I hIF hI1
    · exact o6 hP0 J0 (memF J0 hJ0 hJ0N)
  · intro K hK hfirst J0 hJ0 hIns
    have hKN : K ≠ N := by
      rintro rfl
      rw [labN] at hfirst
      exact even_not_firstR hCE hfirst
    rw [labK K hKN] at hfirst
    obtain ⟨hKm, hK2⟩ := memK K hK hKN
    by_cases hJ0N : J0 = N
    · rw [hJ0N] at hIns ⊢
      intro h0
      obtain ⟨hI2, hown⟩ := hR0 h0
      rcases above K hKm hK2 hIns with hKI | ⟨hIK, hIF⟩
      · rw [hKI] at hfirst
        apply hown
        simp only [ownCells, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro J1 hJ1 hJ1I hc
        have := hJ1I.2.2
        have := hc.2
        exact o7 I hI hfirst J1 hJ1 hJ1I (by omega)
      · exact o7 K hKm hfirst I hIF hIK hI2
    · exact o7 K hKm hfirst J0 (memF J0 hJ0 hJ0N) hIns
  · intro hM0 J0 hJ0
    by_cases hJ0N : J0 = N
    · rw [hJ0N]
      intro h0
      obtain ⟨hI2, hown⟩ := hR0 h0
      rcases Finset.mem_insert.mp hI with hIr' | hIF
      · apply hown
        simp only [ownCells, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro J1 hJ1 _ hc
        have := (f.valid J1 hJ1).2.1
        have := hc.2
        exact o8 hM0 J1 hJ1 (by omega)
      · exact o8 hM0 I hIF hI2
    · exact o8 hM0 J0 (memF J0 hJ0 hJ0N)
  · intro hN
    rw [labK _ hNr]
    exact o9 hN

theorem pull_tail (hC1 : ClaimC1) : PullTail := by
  intro n t L pos cL cR gX gY F v I hOA hF hv hpar hPl
  have hW := (hC1 n t L pos cL cR gX gY hOA).1 F hF
  have f : MTX.Frame (n / 2) (ivs F) := MTX.W_frame' hW
  have hI : I ∈ MTX.nodes (n / 2) (ivs F) := hpar.1
  have hJn : (lo v, hi v) ∈ MTX.nodes (n / 2) (ivs F) := Finset.mem_insert_of_mem hpar.2.1
  have hWc : (MTX.ownT ((ivs F).erase (lo v, hi v)) I).card =
      adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F (lo v, hi v)) := MTX.facet_contract hW hpar
  have aI := MTX.W_adj_pos hW hI
  have aJ := MTX.W_adj_pos hW hJn
  have hwid : AST.width F I = adj n L pos cL cR (resid F I) := MTX.facet_width hW hI
  obtain ⟨⟨C, hCE, hJC⟩, _⟩ := hPl
  have hnonempty : ∃ j, j ≤ AST.width F I ∧ ¬ Forbidden F I j := by
    by_cases h2 : 2 ≤ AST.width F I
    · refine ⟨1, by omega, ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · have h1 : AST.width F I = 1 := by omega
      by_cases h0 : 0 ∈ ownCells F I
      · refine ⟨1, by omega, ?_⟩
        rintro (⟨h, _⟩ | ⟨_, hm⟩)
        · omega
        · have hc : (ownCells F I).card ≤ 1 := by
            have : AST.width F I = (ownCells F I).card := rfl
            omega
          have e : (0 : ℕ) = n / 2 := Finset.card_le_one.mp hc 0 h0 (n / 2) hm
          obtain ⟨a1, a2, a3⟩ := f.valid (lo v, hi v) hpar.2.1
          exact a3 ⟨by omega, by omega⟩
      · refine ⟨0, by omega, ?_⟩
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h0 h
        · omega
  obtain ⟨hpw, hpnf⟩ := pref_mem hnonempty
  have hib : pref F I + adj n L pos cL cR (resid F (lo v, hi v)) ≤
      (MTX.ownT ((ivs F).erase (lo v, hi v)) I).card := by
    rw [hWc]
    omega
  have hsa : adj n L pos cL cR (resid F (lo v, hi v)) < (MTX.ownT ((ivs F).erase (lo v, hi v)) I).card := by
    rw [hWc]
    omega
  have hWI : ∀ c ∈ MTX.ownT ((ivs F).erase (lo v, hi v)) I, I.1 ≤ c ∧ c < I.2 :=
    fun c hc => Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1
  obtain ⟨hN1, hN2, hNc1, hNc2, hcW⟩ := MTR.newIv_facts hWI hib aJ
  have hNI := MTR.newIv_ne hWI hib hsa
  refine ⟨by omega, ?_⟩
  refine pull_tail_core (N := MTR.newIv I (MTX.ownT ((ivs F).erase (lo v, hi v)) I) (pref F I)
    (adj n L pos cL cR (resid F (lo v, hi v)))) hW hpar hCE hJC ⟨hNI, hN1, hN2⟩ hcW hNc1 hNc2 ?_ ?_
  · intro h0
    have hi0 : pref F I = 0 := by
      by_contra hne
      rw [MTR.newIv_fst, if_neg hne] at h0
      omega
    rw [MTR.newIv_fst, if_pos hi0] at h0
    refine ⟨h0, fun h => hpnf (Or.inl ⟨hi0, h⟩)⟩
  · intro h0
    have hIr : I.2 ≤ n / 2 + 1 := (f.root_incl hI).2
    have hk : pref F I + adj n L pos cL cR (resid F (lo v, hi v)) =
        (MTX.ownT ((ivs F).erase (lo v, hi v)) I).card := by
      by_contra hne
      rw [MTR.newIv_snd, if_neg hne] at h0
      obtain ⟨_, w2⟩ := hWI _ (MTR.wf_mem (show pref F I + adj n L pos cL cR (resid F (lo v, hi v)) <
        (MTX.ownT ((ivs F).erase (lo v, hi v)) I).card by omega))
      omega
    rw [MTR.newIv_snd, if_pos hk] at h0
    refine ⟨h0, fun h => hpnf (Or.inr ⟨by omega, h⟩)⟩

theorem mtsplit : MTSPLIT := by
  intro hPT hPG hLT hPur hPC hC1
  intro n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hF hv hpar hAB
  by_cases hPl : PullApplies L pos F I (lo v, hi v)
  · obtain ⟨hb, hw⟩ := hPT hPur hPC hC1 n t L pos cL cR gX gY F v I hOA hF hv hpar hPl
    exact ⟨I, (lo v, hi v), pref F I, Or.inr ⟨rfl, rfl, hPl⟩, hb, hw,
      fun _ => hPG hPur hPC hC1 n t L pos cL cR gX gY F v I hOA hF hv hpar hPl⟩
  · have hL := hAB.resolve_right hPl
    obtain ⟨i, hb, hw⟩ := hLT hPur hPC hC1 n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hF hv hpar hL
    exact ⟨(lo v, hi v), I, i, Or.inl ⟨rfl, rfl, hL⟩, hb, hw, fun e => absurd e hpar.2.2.1.1⟩

end Tail

end MTQ

namespace MTQ2

open AST
open Classical

theorem wf_lt_iff {W : Finset ℕ} {k x : ℕ} (hk : k < W.card) :
    MTR.wf W k < x ↔ k + 1 ≤ (W.filter (fun c => c < x)).card := by
  constructor
  · intro h
    have hsub : (Finset.range (k + 1)).image (MTR.wf W) ⊆ W.filter (fun c => c < x) := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Finset.mem_filter.mpr ⟨MTR.wf_mem (by omega), lt_of_le_of_lt (MTR.wf_le hj' hk) h⟩
    have hinj : Set.InjOn (MTR.wf W) ↑(Finset.range (k + 1)) := by
      intro a ha b hb e
      have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
      exact MTR.wf_inj (by omega) (by omega) e
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h2
    exact h2
  · intro h
    by_contra hn
    have hn' : x ≤ MTR.wf W k := Nat.le_of_not_lt hn
    have hsub : W.filter (fun c => c < x) ⊆ (Finset.range k).image (MTR.wf W) := by
      intro c hc
      obtain ⟨hcW, hcx⟩ := Finset.mem_filter.mp hc
      obtain ⟨j, hj, hjc⟩ := MTR.wf_surj hcW
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, hjc⟩
      by_contra hjk
      have hjk' : k ≤ j := Nat.le_of_not_lt hjk
      have := MTR.wf_le hjk' hj
      omega
    have h2 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at h2
    omega

section Ends
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {Fm : Finset (ℕ × ℕ)} {lab : ℕ × ℕ → Finset (Fin t)}

theorem unitL_mem_labels (j : Fin (((setP L pos).card + 1) / 2)) : unitOf cL j ∈ labels L pos cL cR := by
  have hord : unitOf cL j ∈ ordUnits L pos cL cR :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  unfold labels
  split_ifs
  · exact hord
  · exact Finset.mem_insert_of_mem hord

theorem unitR_mem_labels (j : Fin (((setM L pos).card + 1) / 2)) : unitOf cR j ∈ labels L pos cL cR := by
  have hord : unitOf cR j ∈ ordUnits L pos cL cR :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  unfold labels
  split_ifs
  · exact hord
  · exact Finset.mem_insert_of_mem hord

/-- A node of a weighted tree labelled by an even singleton does not own the first cell. -/
theorem even_not_own0 (hW : IsWTree n L pos cL cR Fm lab) {J : ℕ × ℕ} (hJ : J ∈ Fm) {C : Fin t}
    (hCE : C ∈ setE L pos) (hJC : lab J = {C}) (h0 : 0 ∈ MTX.ownT Fm J) : False := by
  have f : MTX.Frame (n / 2) Fm := MTX.W_frame' hW
  obtain ⟨o1, _, _, _, o5, o6, _, _, _⟩ := hW.2.2.2.2
  obtain ⟨h0a, h0b⟩ := Finset.mem_filter.mp h0
  have hJ1 : J.1 = 0 := by have := (Finset.mem_Ico.mp h0a).1; omega
  by_cases hP : (setP L pos).card = 0
  · exact o6 hP J hJ hJ1
  have hpos : 0 < ((setP L pos).card + 1) / 2 := by omega
  obtain ⟨K, hK, hKl⟩ := hW.2.2.1.2.2 (Finset.mem_coe.mpr (unitL_mem_labels (cR := cR) ⟨0, hpos⟩))
  have hK' : K ∈ insert (0, n / 2 + 1) Fm := Finset.mem_coe.mp hK
  have hK1 : K.1 = 0 := o1 ⟨0, hpos⟩ K hK' hKl
  have hfirst : IsFirstUnit cL (lab K) := ⟨⟨0, hpos⟩, rfl, hKl.symm⟩
  have hKJ : K ≠ J := by
    intro e
    rw [e, hJC] at hKl
    exact MTQ.even_not_unitL hCE _ hKl
  have hJn : J ∈ MTX.nodes (n / 2) Fm := Finset.mem_insert_of_mem hJ
  have hKpos := f.positive hK'
  have hJpos := f.positive hJn
  rcases f.laminar hK' hJn with ap | sub | sub
  · rcases ap with h | h <;> omega
  · exact o5 K hK' hfirst J hJ ⟨fun e => hKJ e.symm, sub.1, sub.2⟩ hJ1
  · have hKF : K ∈ Fm := by
      rcases Finset.mem_insert.mp hK' with e | h
      · exfalso
        have k2 : K.2 = n / 2 + 1 := by rw [e]
        have := (f.valid J hJ).2.1
        have := sub.2
        have := sub.1
        exact f.nonroot hJ (Prod.ext (show J.1 = 0 by omega) (show J.2 = n / 2 + 1 by omega))
      · exact h
    exact h0b K hKF ⟨hKJ, sub.1, sub.2⟩ ⟨by omega, by omega⟩

/-- A node of a weighted tree labelled by an even singleton does not own the last cell. -/
theorem even_not_ownm (hW : IsWTree n L pos cL cR Fm lab) {J : ℕ × ℕ} (hJ : J ∈ Fm) {C : Fin t}
    (hCE : C ∈ setE L pos) (hJC : lab J = {C}) (h0 : n / 2 ∈ MTX.ownT Fm J) : False := by
  have f : MTX.Frame (n / 2) Fm := MTX.W_frame' hW
  obtain ⟨_, _, o3, _, _, _, o7, o8, _⟩ := hW.2.2.2.2
  obtain ⟨h0a, h0b⟩ := Finset.mem_filter.mp h0
  have hJv := (f.valid J hJ).2.1
  have hJ2 : J.2 = n / 2 + 1 := by have := (Finset.mem_Ico.mp h0a).2; omega
  by_cases hM : (setM L pos).card = 0
  · exact o8 hM J hJ hJ2
  have hpos : 0 < ((setM L pos).card + 1) / 2 := by omega
  obtain ⟨K, hK, hKl⟩ := hW.2.2.1.2.2 (Finset.mem_coe.mpr (unitR_mem_labels (cL := cL) ⟨0, hpos⟩))
  have hK' : K ∈ insert (0, n / 2 + 1) Fm := Finset.mem_coe.mp hK
  have hK2 : K.2 = n / 2 + 1 := o3 ⟨0, hpos⟩ K hK' hKl
  have hfirst : IsFirstUnit cR (lab K) := ⟨⟨0, hpos⟩, rfl, hKl.symm⟩
  have hKJ : K ≠ J := by
    intro e
    rw [e, hJC] at hKl
    exact MTQ.even_not_unitR hCE _ hKl
  have hJn : J ∈ MTX.nodes (n / 2) Fm := Finset.mem_insert_of_mem hJ
  have hKpos := f.positive hK'
  have hJpos := f.positive hJn
  rcases f.laminar hK' hJn with ap | sub | sub
  · rcases ap with h | h <;> omega
  · exact o7 K hK' hfirst J hJ ⟨fun e => hKJ e.symm, sub.1, sub.2⟩ hJ2
  · have hKF : K ∈ Fm := by
      rcases Finset.mem_insert.mp hK' with e | h
      · exfalso
        have k1 : K.1 = 0 := by rw [e]
        have := sub.1
        exact f.nonroot hJ (Prod.ext (show J.1 = 0 by omega) (show J.2 = n / 2 + 1 by omega))
      · exact h
    exact h0b K hKF ⟨hKJ, sub.1, sub.2⟩ ⟨by omega, by omega⟩

end Ends

section Grow
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}

theorem pull_grow_core {F G : Finset (AV t (n / 2))} {I J N : ℕ × ℕ} {W : Finset ℕ} {C : Fin t} {sb : ℕ}
    (hW : IsWTree n L pos cL cR (ivs F) (resid F)) (hpar : IsParent F I J)
    (hCE : C ∈ setE L pos) (hJC : resid F J = {C}) (hslotJ : slotOf F I J ≠ pref F I)
    (hWdef : W = MTX.ownT ((ivs F).erase J) I) (hsb : sb = adj n L pos cL cR (resid F J))
    (hNdef : N = MTR.newIv I W (pref F I) sb) (hG : ivs G = insert N ((ivs F).erase J)) :
    prefSize F pref I < prefSize G pref I := by
  have f : MTX.Frame (n / 2) (ivs F) := MTX.W_frame' hW
  have hI : I ∈ MTX.nodes (n / 2) (ivs F) := hpar.1
  have hJF : J ∈ ivs F := hpar.2.1
  have hJI : Inside J I := hpar.2.2.1
  have hJn : J ∈ MTX.nodes (n / 2) (ivs F) := Finset.mem_insert_of_mem hJF
  have hJc : J ∈ MTX.child (ivs F) I := Finset.mem_filter.mpr ⟨hpar.2.1, hpar.2.2.1, hpar.2.2.2⟩
  have hWc : W.card = adj n L pos cL cR (resid F I) + sb := by
    rw [hWdef, hsb]
    exact MTX.facet_contract hW hpar
  have aI := MTX.W_adj_pos hW hI
  have aJ : 1 ≤ sb := by rw [hsb]; exact MTX.W_adj_pos hW hJn
  have hwid : AST.width F I = adj n L pos cL cR (resid F I) := MTX.facet_width hW hI
  have hownJ : (MTX.ownT (ivs F) J).card = sb := by rw [hsb]; exact MTX.W_own hW hJn
  have hsplit : W = MTX.ownT (ivs F) I ∪ MTX.ownT (ivs F) J := by rw [hWdef]; exact f.contract_own hJc
  have hIr : I.2 ≤ n / 2 + 1 := (f.root_incl hI).2
  have hIpos := f.positive hI
  -- the preferred slot of `I` is not forbidden
  have hnonempty : ∃ j, j ≤ AST.width F I ∧ ¬ Forbidden F I j := by
    by_cases h2 : 2 ≤ AST.width F I
    · refine ⟨1, by omega, ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · have h1 : AST.width F I = 1 := by omega
      by_cases h0 : 0 ∈ ownCells F I
      · refine ⟨1, by omega, ?_⟩
        rintro (⟨h, _⟩ | ⟨_, hm⟩)
        · omega
        · have hc : (ownCells F I).card ≤ 1 := by
            have : AST.width F I = (ownCells F I).card := rfl
            omega
          have e : (0 : ℕ) = n / 2 := Finset.card_le_one.mp hc 0 h0 (n / 2) hm
          obtain ⟨a1, a2, a3⟩ := f.valid J hJF
          exact a3 ⟨by omega, by omega⟩
      · refine ⟨0, by omega, ?_⟩
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h0 h
        · omega
  obtain ⟨hpw, hpnf⟩ := MTQ.pref_mem hnonempty
  have hib : pref F I + sb ≤ W.card := by omega
  have hsa : sb < W.card := by omega
  have hWI : ∀ c ∈ W, I.1 ≤ c ∧ c < I.2 := by
    intro c hc
    rw [hWdef] at hc
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1
  have hWmem : ∀ c, c ∈ W ↔ (I.1 ≤ c ∧ c < I.2) ∧ ∀ K ∈ (ivs F).erase J, Inside K I → ¬ (K.1 ≤ c ∧ c < K.2) := by
    intro c
    rw [hWdef, MTX.ownT, Finset.mem_filter, Finset.mem_Ico]
  have noW : ∀ K ∈ ivs F, K ≠ J → Inside K I → ∀ c ∈ W, ¬ (K.1 ≤ c ∧ c < K.2) := by
    intro K hK hKJ hKI c hc
    exact ((hWmem c).mp hc).2 K (Finset.mem_erase.mpr ⟨hKJ, hK⟩) hKI
  obtain ⟨hN1, hN2, hNc1, hNc2, hcW⟩ := MTR.newIv_facts hWI hib aJ
  have hNI' := MTR.newIv_ne hWI hib hsa
  rw [← hNdef] at hN1 hN2 hNc1 hNc2 hNI'
  have hNin : Inside N I := ⟨hNI', hN1, hN2⟩
  have hN1f : N.1 = if pref F I = 0 then I.1 else MTR.wf W (pref F I - 1) + 1 := by rw [hNdef, MTR.newIv_fst]
  have hN2f : N.2 = if pref F I + sb = W.card then I.2 else MTR.wf W (pref F I + sb) := by rw [hNdef, MTR.newIv_snd]
  have noCover : ∀ K ∈ ivs F, K ≠ J → Inside K I → ¬ (K.1 ≤ N.1 ∧ N.2 ≤ K.2) := by
    intro K hK hKJ hKI hs
    exact noW K hK hKJ hKI _ hcW ⟨le_trans hs.1 hNc1, lt_of_lt_of_le hNc2 hs.2⟩
  -- own cells of `I` in `G`
  have hownG : ownCells G I = W.filter (fun c => ¬ (N.1 ≤ c ∧ c < N.2)) := by
    ext c
    rw [Finset.mem_filter, hWmem c]
    simp only [ownCells, hG, Finset.mem_filter, Finset.mem_Ico, Finset.forall_mem_insert]
    constructor
    · rintro ⟨hc, h1, h2⟩
      exact ⟨⟨hc, h2⟩, h1 hNin⟩
    · rintro ⟨⟨hc, h2⟩, h1⟩
      exact ⟨hc, fun _ => h1, h2⟩
  have hinN : (W.filter (fun c => N.1 ≤ c ∧ c < N.2)).card = sb := by
    have := MTR.in_new_card hWI hib
    rw [← hNdef] at this
    exact this
  have hwidG : AST.width G I = AST.width F I := by
    show (ownCells G I).card = _
    rw [hownG]
    have hcs : (W.filter (fun c => N.1 ≤ c ∧ c < N.2)).card + (W.filter (fun c => ¬ (N.1 ≤ c ∧ c < N.2))).card =
        W.card := Finset.card_filter_add_card_filter_not _
    omega
  have h0eq : 0 ∈ ownCells G I ↔ 0 ∈ ownCells F I := by
    rw [hownG, Finset.mem_filter]
    constructor
    · rintro ⟨h0W, _⟩
      rw [hsplit, Finset.mem_union] at h0W
      rcases h0W with h | h
      · exact h
      · exact (even_not_own0 hW hJF hCE hJC h).elim
    · intro h0
      refine ⟨by rw [hsplit]; exact Finset.mem_union_left _ h0, ?_⟩
      rintro ⟨hz, _⟩
      have hNz : N.1 = 0 := by omega
      have hi0 : pref F I = 0 := by
        by_contra hne
        rw [hN1f, if_neg hne] at hNz
        omega
      exact hpnf (Or.inl ⟨hi0, h0⟩)
  have hmeq : n / 2 ∈ ownCells G I ↔ n / 2 ∈ ownCells F I := by
    rw [hownG, Finset.mem_filter]
    constructor
    · rintro ⟨hmW, _⟩
      rw [hsplit, Finset.mem_union] at hmW
      rcases hmW with h | h
      · exact h
      · exact (even_not_ownm hW hJF hCE hJC h).elim
    · intro hm
      refine ⟨by rw [hsplit]; exact Finset.mem_union_left _ hm, ?_⟩
      rintro ⟨_, hz⟩
      have hNz : N.2 = n / 2 + 1 := by omega
      have hk : pref F I + sb = W.card := by
        by_contra hne
        rw [hN2f, if_neg hne] at hNz
        have := (hWI _ (MTR.wf_mem (show pref F I + sb < W.card by omega))).2
        omega
      exact hpnf (Or.inr ⟨by omega, hm⟩)
  have hForb : ∀ j, Forbidden G I j ↔ Forbidden F I j := by
    intro j
    unfold Forbidden
    rw [hwidG, h0eq, hmeq]
  have hprefG : pref G I = pref F I := by
    have hS : {j | j ≤ AST.width G I ∧ ¬ Forbidden G I j} = {j | j ≤ AST.width F I ∧ ¬ Forbidden F I j} := by
      ext j
      simp only [Set.mem_setOf_eq, hwidG, hForb j]
    unfold pref
    rw [hS]
  -- `N` is the child of `I` in `G` in the preferred slot
  have hIG : I ∈ nodes G := by
    show I ∈ insert (0, n / 2 + 1) (ivs G)
    rw [hG]
    rcases Finset.mem_insert.mp hI with e | h
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hJI.1 e.symm, h⟩))
  have hNG : N ∈ ivs G := by rw [hG]; exact Finset.mem_insert_self _ _
  have hparG : IsParent G I N := by
    refine ⟨hIG, hNG, hNin, ?_⟩
    intro K hK hNK hKI
    rw [hG] at hK
    rcases Finset.mem_insert.mp hK with e | h
    · rw [e] at hNK
      exact hNK.1 rfl
    · obtain ⟨hKJ, hKF⟩ := Finset.mem_erase.mp h
      exact noCover K hKF hKJ hKI ⟨hNK.2.1, hNK.2.2⟩
  have hcnt : (W.filter (fun c => c < N.1)).card = pref F I := by
    by_cases hi0 : pref F I = 0
    · rw [hi0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc hlt
      have := (hWI c hc).1
      rw [hN1f, if_pos hi0] at hlt
      omega
    · have hk1 : pref F I - 1 < W.card := by omega
      have hk2 : pref F I < W.card := by omega
      have e1 : MTR.wf W (pref F I - 1) < N.1 := by rw [hN1f, if_neg hi0]; omega
      have e2 : ¬ MTR.wf W (pref F I) < N.1 := by
        rw [hN1f, if_neg hi0]
        have := MTR.wf_lt (W := W) (show pref F I - 1 < pref F I by omega) hk2
        omega
      have a1 := (wf_lt_iff hk1).mp e1
      have a2 := mt (wf_lt_iff hk2).mpr e2
      omega
  have hslotG : slotOf G I N = pref G I := by
    rw [hprefG, ← hcnt]
    show ((ownCells G I).filter (fun c => c < N.1)).card = _
    rw [hownG, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro c _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun h' => absurd h'.1 (by omega), h⟩
  -- the old child of `I` in the preferred slot lies inside `N`
  have hown_sub : MTX.ownT (ivs F) I ⊆ W := by rw [hsplit]; exact Finset.subset_union_left
  have inN : ∀ J0, IsParent F I J0 → slotOf F I J0 = pref F I → N.1 ≤ J0.1 ∧ J0.2 ≤ N.2 := by
    intro J0 hp0 hs0
    have hJ0J : J0 ≠ J := by
      intro e
      rw [e] at hs0
      exact hslotJ hs0
    have hJ0F : J0 ∈ ivs F := hp0.2.1
    have hJ0I : Inside J0 I := hp0.2.2.1
    have ca : pref F I ≤ (W.filter (fun c => c < J0.1)).card := by
      rw [← hs0]
      show ((ownCells F I).filter (fun c => c < J0.1)).card ≤ _
      exact Finset.card_le_card (Finset.filter_subset_filter _ hown_sub)
    have cb : (W.filter (fun c => c < J0.1)).card ≤ pref F I + sb := by
      have hs : W.filter (fun c => c < J0.1) ⊆ (ownCells F I).filter (fun c => c < J0.1) ∪ MTX.ownT (ivs F) J := by
        intro c hc
        obtain ⟨hcW, hcx⟩ := Finset.mem_filter.mp hc
        rw [hsplit, Finset.mem_union] at hcW
        rcases hcW with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hcx⟩)
        · exact Finset.mem_union_right _ h
      have := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      have e : ((ownCells F I).filter (fun c => c < J0.1)).card = pref F I := hs0
      omega
    have cc : ∀ c ∈ W, ¬ (J0.1 ≤ c ∧ c < J0.2) := noW J0 hJ0F hJ0J hJ0I
    constructor
    · by_cases hi0 : pref F I = 0
      · rw [hN1f, if_pos hi0]
        exact hJ0I.2.1
      · rw [hN1f, if_neg hi0]
        have := (wf_lt_iff (W := W) (x := J0.1) (show pref F I - 1 < W.card by omega)).mpr (by omega)
        omega
    · by_cases hk : pref F I + sb = W.card
      · rw [hN2f, if_pos hk]
        exact hJ0I.2.2
      · rw [hN2f, if_neg hk]
        by_contra hlt
        have hlt' : MTR.wf W (pref F I + sb) < J0.2 := Nat.lt_of_not_le hlt
        have hmem := MTR.wf_mem (show pref F I + sb < W.card by omega)
        have hx : MTR.wf W (pref F I + sb) < J0.1 := by
          by_contra hge
          exact cc _ hmem ⟨Nat.le_of_not_lt hge, hlt'⟩
        have := (wf_lt_iff (show pref F I + sb < W.card by omega)).mp hx
        omega
  -- the growth
  unfold prefSize
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
    ⟨N, Finset.mem_filter.mpr ⟨hNG, N, hparG, hslotG, le_refl _, le_refl _⟩, ?_⟩)
  · intro K hK
    obtain ⟨hKF, J0, hp0, hs0, h1, h2⟩ := Finset.mem_filter.mp hK
    have hJ0J : J0 ≠ J := by
      intro e
      rw [e] at hs0
      exact hslotJ hs0
    obtain ⟨n1, n2⟩ := inN J0 hp0 hs0
    have hKJ : K ≠ J := by
      intro e
      rw [e] at h1 h2
      have hJ0c : J0 ∈ MTX.child (ivs F) I := Finset.mem_filter.mpr ⟨hp0.2.1, hp0.2.2.1, hp0.2.2.2⟩
      have ap := f.child_apart hJc hJ0c (fun e' => hJ0J e'.symm)
      have hJp := f.positive hJn
      rcases ap with h | h <;> omega
    refine Finset.mem_filter.mpr ⟨?_, N, hparG, hslotG, le_trans n1 h1, le_trans h2 n2⟩
    rw [hG]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hKJ, hKF⟩)
  · intro hNF
    obtain ⟨_, J0, hp0, hs0, h1, h2⟩ := Finset.mem_filter.mp hNF
    have hJ0J : J0 ≠ J := by
      intro e
      rw [e] at hs0
      exact hslotJ hs0
    exact noCover J0 hp0.2.1 hJ0J hp0.2.2.1 ⟨h1, h2⟩

theorem pull_grow (hC1 : ClaimC1) : PullGrow := by
  intro n t L pos cL cR gX gY F v I hOA hF hv hpar hPl G hG
  have hW := (hC1 n t L pos cL cR gX gY hOA).1 F hF
  obtain ⟨⟨C, hCE, hJC⟩, hslot⟩ := hPl
  exact pull_grow_core hW hpar hCE hJC hslot rfl rfl rfl hG

end Grow

end MTQ2

namespace MTQ3

open AST
open Classical

theorem dom_mono {t : ℕ} {f g : Fin t → Option Bool} (h : Ext f g) : dom f ⊆ dom g := by
  intro C hC
  simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
  rw [h C hC]
  exact hC

theorem unit_nonempty {t : ℕ} {S : Finset (Fin t)} (c : MaxChainOn S) (j : Fin ((S.card + 1) / 2)) :
    (unitOf c j).Nonempty := by
  unfold unitOf
  split_ifs with h0
  · rw [← Finset.card_pos, c.card_dom j]
    omega
  · have hle : (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩ : Fin ((S.card + 1) / 2)) ≤ j :=
      show j.val - 1 ≤ j.val by omega
    have hsub := dom_mono (c.mono _ _ hle)
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, c.card_dom, c.card_dom]
    show 0 < 2 * j.val + 1 - (2 * (j.val - 1) + 1)
    omega

section Units
variable {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}

theorem unitL_ne_unitR (j : Fin (((setP L pos).card + 1) / 2)) (j' : Fin (((setM L pos).card + 1) / 2)) :
    unitOf cL j ≠ unitOf cR j' := by
  intro e
  obtain ⟨x, hx⟩ := unit_nonempty cL j
  have hx' : x ∈ unitOf cR j' := by rw [← e]; exact hx
  have h1 := MTQ.unitL_sub cL j hx
  have h2 := MTQ.unitR_sub cR j' hx'
  simp only [setP, setM, Finset.mem_filter, Finset.mem_univ, true_and, IsP, IsM] at h1 h2
  exact Bool.false_ne_true (h2.1.symm.trans h1.1)

theorem guard_ne {U : Finset (Fin t)} (hU : U ∈ ordUnits L pos cL cR) (hne : U.Nonempty) : AST.guard L pos cL cR ≠ U := by
  intro e
  obtain ⟨x, hx⟩ := hne
  have hg : x ∈ AST.guard L pos cL cR := by rw [e]; exact hx
  unfold AST.guard at hg
  rw [Finset.mem_sdiff] at hg
  exact hg.2 (Finset.mem_biUnion.mpr ⟨U, hU, hx⟩)

theorem rank_guard (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t)) :
    rankOf L pos cL cR BL BR BX BY star (AST.guard L pos cL cR) = none := by
  have h1 : ¬ ∃ C, C ∈ setE L pos ∧ AST.guard L pos cL cR = {C} := by
    rintro ⟨C, hC, e⟩
    exact guard_ne (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC)) ⟨C, Finset.mem_singleton_self C⟩ e
  have h2 : ¬ ∃ j, unitOf cL j = AST.guard L pos cL cR := by
    rintro ⟨j, e⟩
    exact guard_ne (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      (unit_nonempty cL j) e.symm
  have h3 : ¬ ∃ j, unitOf cR j = AST.guard L pos cL cR := by
    rintro ⟨j, e⟩
    exact guard_ne (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      (unit_nonempty cR j) e.symm
  unfold rankOf
  rw [dif_neg h1, dif_neg h2, dif_neg h3]

theorem rank_lam (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t)) {U : Finset (Fin t)}
    {j0 : Fin (((setP L pos).card + 1) / 2)} (hU : U = unitOf cL j0) (hinj : ∀ j', unitOf cL j' = U → j' = j0) :
    rankOf L pos cL cR BL BR BX BY star U =
      some (if ∀ i, j0.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL then 1 else 3,
        ((setP L pos).card + 1) / 2 - j0.val) := by
  have hne : ¬ ∃ C, C ∈ setE L pos ∧ U = {C} := by
    rintro ⟨C, hC, e⟩
    rw [hU] at e
    exact MTQ.even_not_unitL hC j0 e.symm
  have h : ∃ j, unitOf cL j = U := ⟨j0, hU.symm⟩
  unfold rankOf
  rw [dif_neg hne, dif_pos h, hinj _ h.choose_spec]

theorem rank_rho (BL BR : Finset ℕ) (BX BY : Finset (Fin t)) (star : Option (Fin t)) {U : Finset (Fin t)}
    {j0 : Fin (((setM L pos).card + 1) / 2)} (hU : U = unitOf cR j0) (hinj : ∀ j', unitOf cR j' = U → j' = j0) :
    rankOf L pos cL cR BL BR BX BY star U =
      some (if ∀ i, j0.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR then 1 else 3,
        ((setP L pos).card + 1) / 2 + ((setM L pos).card + 1) / 2 + 1 - j0.val) := by
  have hne : ¬ ∃ C, C ∈ setE L pos ∧ U = {C} := by
    rintro ⟨C, hC, e⟩
    rw [hU] at e
    exact MTQ.even_not_unitR hC j0 e.symm
  have hne2 : ¬ ∃ j, unitOf cL j = U := by
    rintro ⟨j, e⟩
    rw [hU] at e
    exact unitL_ne_unitR j j0 e
  have h : ∃ j, unitOf cR j = U := ⟨j0, hU.symm⟩
  unfold rankOf
  rw [dif_neg hne, dif_neg hne2, dif_pos h, hinj _ h.choose_spec]

end Units

theorem setN_ne_of_P {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} (hOA : OpenA n L pos)
    (hP : (setP L pos).card = 0) : setN L pos ≠ ∅ := by
  intro hN
  obtain ⟨⟨_, _, hn2, hwt, hpar⟩, _, _⟩ := hOA
  rw [hN, Finset.card_empty, add_zero] at hpar
  have hpt : ∀ C, L C % 2 = if IsM L pos C then 1 else 0 := by
    intro C
    have hCP : C ∉ setP L pos := by
      intro hC
      have := Finset.card_pos.mpr ⟨C, hC⟩
      omega
    simp only [setP, Finset.mem_filter, Finset.mem_univ, true_and, IsP] at hCP
    unfold IsM
    cases hpc : pos C
    · by_cases h : L C % 2 = 1
      · rw [if_pos ⟨rfl, h⟩]
        exact h
      · rw [if_neg (fun h' => h h'.2)]
        omega
    · rw [if_neg (fun h' => absurd h'.1 (by decide))]
      have : ¬ L C % 2 = 1 := fun h => hCP ⟨hpc, h⟩
      omega
  have hsum : (∑ C, L C) % 2 = (setM L pos).card % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun C _ => hpt C), Finset.card_eq_sum_ones, setM, Finset.sum_filter]
  unfold wt at hwt
  omega

section Lift
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool} {cL : MaxChainOn (setP L pos)} {cR : MaxChainOn (setM L pos)}
  {BL BR : Finset ℕ} {BX BY : Finset (Fin t)}

theorem excl_lam {F : Finset (AV t (n / 2))} {I J : ℕ × ℕ} {star : Option (Fin t)}
    (hW : IsWTree n L pos cL cR (ivs F) (resid F)) (hpar : IsParent F I J)
    (hL : LiftApplies L pos cL cR BL BR BX BY star F I J)
    (hu : ∃ j, resid F I = unitOf cL j) (hv : ∃ j, resid F J = unitOf cL j) : False := by
  obtain ⟨jb, hjb⟩ := hu
  obtain ⟨ja, hja⟩ := hv
  obtain ⟨_, o2, _⟩ := hW.2.2.2.2
  have hIn : I ∈ insert (0, n / 2 + 1) (ivs F) := hpar.1
  have hJn : J ∈ insert (0, n / 2 + 1) (ivs F) := Finset.mem_insert_of_mem hpar.2.1
  have hJI := hpar.2.2.1
  have injAt : ∀ K ∈ insert (0, n / 2 + 1) (ivs F), ∀ j j', resid F K = unitOf cL j → resid F K = unitOf cL j' → j = j' := by
    intro K hK j j' e1 e2
    rcases lt_trichotomy j j' with h | h | h
    · exact ((o2 j j' h K hK K hK e1 e2).1 rfl).elim
    · exact h
    · exact ((o2 j' j h K hK K hK e2 e1).1 rfl).elim
  have hab : ja.val < jb.val := by
    rcases lt_trichotomy ja jb with h | h | h
    · exact h
    · exfalso
      rw [h] at hja
      have : I = J := hW.2.2.1.2.1 (Finset.mem_coe.mpr hIn) (Finset.mem_coe.mpr hJn) (hjb.trans hja.symm)
      exact hJI.1 this.symm
    · exfalso
      have h1 := o2 jb ja h I hIn J hJn hjb hja
      exact hJI.1 (Prod.ext (le_antisymm h1.2.1 hJI.2.1) (le_antisymm hJI.2.2 h1.2.2))
  have hb := jb.isLt
  obtain ⟨a, b, ha, hb', hlt⟩ := hL
  rw [hjb, rank_lam BL BR BX BY star rfl (fun j' e => injAt I hIn j' jb (hjb.trans e.symm) hjb)] at ha
  rw [hja, rank_lam BL BR BX BY star rfl (fun j' e => injAt J hJn j' ja (hja.trans e.symm) hja)] at hb'
  simp only [Option.some.injEq] at ha hb'
  subst ha
  subst hb'
  dsimp only [RankLt] at hlt
  by_cases hA : ∀ i, ja.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL
  · have hB : ∀ i, jb.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL := fun i hi hc => hA i (by omega) hc
    rw [if_pos hA, if_pos hB] at hlt
    rcases hlt with h | ⟨_, h⟩ <;> omega
  · rw [if_neg hA] at hlt
    by_cases hB : ∀ i, jb.val ≤ i → i < ((setP L pos).card + 1) / 2 → i ∈ BL
    · rw [if_pos hB] at hlt
      rcases hlt with h | ⟨h, _⟩ <;> omega
    · rw [if_neg hB] at hlt
      rcases hlt with h | ⟨_, h⟩ <;> omega

theorem excl_rho {F : Finset (AV t (n / 2))} {I J : ℕ × ℕ} {star : Option (Fin t)}
    (hW : IsWTree n L pos cL cR (ivs F) (resid F)) (hpar : IsParent F I J)
    (hL : LiftApplies L pos cL cR BL BR BX BY star F I J)
    (hu : ∃ j, resid F I = unitOf cR j) (hv : ∃ j, resid F J = unitOf cR j) : False := by
  obtain ⟨jb, hjb⟩ := hu
  obtain ⟨ja, hja⟩ := hv
  obtain ⟨_, _, _, o4, _⟩ := hW.2.2.2.2
  have hIn : I ∈ insert (0, n / 2 + 1) (ivs F) := hpar.1
  have hJn : J ∈ insert (0, n / 2 + 1) (ivs F) := Finset.mem_insert_of_mem hpar.2.1
  have hJI := hpar.2.2.1
  have injAt : ∀ K ∈ insert (0, n / 2 + 1) (ivs F), ∀ j j', resid F K = unitOf cR j → resid F K = unitOf cR j' → j = j' := by
    intro K hK j j' e1 e2
    rcases lt_trichotomy j j' with h | h | h
    · exact ((o4 j j' h K hK K hK e1 e2).1 rfl).elim
    · exact h
    · exact ((o4 j' j h K hK K hK e2 e1).1 rfl).elim
  have hab : ja.val < jb.val := by
    rcases lt_trichotomy ja jb with h | h | h
    · exact h
    · exfalso
      rw [h] at hja
      have : I = J := hW.2.2.1.2.1 (Finset.mem_coe.mpr hIn) (Finset.mem_coe.mpr hJn) (hjb.trans hja.symm)
      exact hJI.1 this.symm
    · exfalso
      have h1 := o4 jb ja h I hIn J hJn hjb hja
      exact hJI.1 (Prod.ext (le_antisymm h1.2.1 hJI.2.1) (le_antisymm hJI.2.2 h1.2.2))
  have hb := jb.isLt
  obtain ⟨a, b, ha, hb', hlt⟩ := hL
  rw [hjb, rank_rho BL BR BX BY star rfl (fun j' e => injAt I hIn j' jb (hjb.trans e.symm) hjb)] at ha
  rw [hja, rank_rho BL BR BX BY star rfl (fun j' e => injAt J hJn j' ja (hja.trans e.symm) hja)] at hb'
  simp only [Option.some.injEq] at ha hb'
  subst ha
  subst hb'
  dsimp only [RankLt] at hlt
  by_cases hA : ∀ i, ja.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR
  · have hB : ∀ i, jb.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR := fun i hi hc => hA i (by omega) hc
    rw [if_pos hA, if_pos hB] at hlt
    rcases hlt with h | ⟨_, h⟩ <;> omega
  · rw [if_neg hA] at hlt
    by_cases hB : ∀ i, jb.val ≤ i → i < ((setM L pos).card + 1) / 2 → i ∈ BR
    · rw [if_pos hB] at hlt
      rcases hlt with h | ⟨h, _⟩ <;> omega
    · rw [if_neg hB] at hlt
      rcases hlt with h | ⟨_, h⟩ <;> omega

theorem no_root_lift {F : Finset (AV t (n / 2))} {I J : ℕ × ℕ} {star : Option (Fin t)}
    (hOA : OpenA n L pos) (hW : IsWTree n L pos cL cR (ivs F) (resid F))
    (hL : LiftApplies L pos cL cR BL BR BX BY star F I J) (hIr : I = (0, n / 2 + 1))
    (hcase : setN L pos ≠ ∅ ∨ (setP L pos).card = 0) : False := by
  have hN : setN L pos ≠ ∅ := by
    rcases hcase with h | h
    · exact h
    · exact setN_ne_of_P hOA h
  obtain ⟨_, _, _, _, _, _, _, _, o9⟩ := hW.2.2.2.2
  obtain ⟨a, b, ha, _, _⟩ := hL
  rw [hIr, o9 hN, rank_guard] at ha
  exact Option.some_ne_none a ha.symm

theorem choose_i (sv : ℕ) (hsv : 1 ≤ sv) (r1 r2 r3 : Prop) (h12 : ¬ (r1 ∧ r2)) :
    ∃ i, i ≤ sv ∧ (r1 → i = 0) ∧ (r2 → i = sv) ∧ (¬ r1 → r3 → 1 ≤ i) ∧ (i = sv → r2 ∨ r3) := by
  by_cases h1 : r1
  · exact ⟨0, by omega, fun _ => rfl, fun h2 => absurd ⟨h1, h2⟩ h12, fun h => absurd h1 h,
      fun h => absurd h (by omega)⟩
  by_cases h2 : r2
  · exact ⟨sv, le_rfl, fun h => absurd h h1, fun _ => rfl, fun _ _ => hsv, fun _ => Or.inl h2⟩
  by_cases h3 : r3
  · exact ⟨1, hsv, fun h => absurd h h1, fun h => absurd h h2, fun _ _ => le_rfl, fun _ => Or.inr h3⟩
  · exact ⟨0, by omega, fun _ => rfl, fun h => absurd h h2, fun _ h => absurd h h3, fun h => absurd h (by omega)⟩

/-- the outer node `I` carries the old label `v` of the child `J`, the new inner interval `N`
carries the old label `u` of `I`, every other node keeps its label. -/
theorem lift_tail_core {F : Finset (AV t (n / 2))} {I J N : ℕ × ℕ} {W : Finset ℕ} {i : ℕ}
    (hOA : OpenA n L pos) (hW : IsWTree n L pos cL cR (ivs F) (resid F)) (hpar : IsParent F I J)
    (hL : LiftApplies L pos cL cR BL BR BX BY none F I J)
    (hWdef : W = MTX.ownT ((ivs F).erase J) I) (hNdef : N = MTR.newIv I W i (adj n L pos cL cR (resid F I)))
    (hP0 : i ≤ adj n L pos cL cR (resid F J)) (hP1 : (∃ j, resid F I = unitOf cL j) → i = 0)
    (hP2 : (∃ j, resid F I = unitOf cR j) → i = adj n L pos cL cR (resid F J))
    (hP3 : ¬ (∃ j, resid F I = unitOf cL j) → IsFirstUnit cL (resid F J) → 1 ≤ i)
    (hP4 : i = adj n L pos cL cR (resid F J) → (∃ j, resid F I = unitOf cR j) ∨ IsFirstUnit cL (resid F J)) :
    WTail n L pos cL cR (insert N ((ivs F).erase J)) (MTR.swapLab (resid F) I N J I) := by
  have f : MTX.Frame (n / 2) (ivs F) := MTX.W_frame' hW
  have hI : I ∈ MTX.nodes (n / 2) (ivs F) := hpar.1
  have hIn : I ∈ insert (0, n / 2 + 1) (ivs F) := hpar.1
  have hJF : J ∈ ivs F := hpar.2.1
  have hJn : J ∈ insert (0, n / 2 + 1) (ivs F) := Finset.mem_insert_of_mem hJF
  have hJI : Inside J I := hpar.2.2.1
  have hmax : ∀ K ∈ ivs F, Inside J K → ¬ Inside K I := hpar.2.2.2
  have hWc : W.card = adj n L pos cL cR (resid F I) + adj n L pos cL cR (resid F J) := by
    rw [hWdef]
    exact MTX.facet_contract hW hpar
  have aI := MTX.W_adj_pos hW hI
  have aJ := MTX.W_adj_pos hW hJn
  have hIr : I.2 ≤ n / 2 + 1 := (f.root_incl hI).2
  have hIpos := f.positive hI
  have hJpos := f.positive hJn
  have hJv := (f.valid J hJF).2.1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hW.2.2.2.2
  have hib : i + adj n L pos cL cR (resid F I) ≤ W.card := by omega
  have hsa : adj n L pos cL cR (resid F I) < W.card := by omega
  have hWI : ∀ c ∈ W, I.1 ≤ c ∧ c < I.2 := by
    intro c hc
    rw [hWdef] at hc
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1
  have noW : ∀ K ∈ ivs F, K ≠ J → Inside K I → ∀ c ∈ W, ¬ (K.1 ≤ c ∧ c < K.2) := by
    intro K hK hKJ hKI c hc
    rw [hWdef] at hc
    exact (Finset.mem_filter.mp hc).2 K (Finset.mem_erase.mpr ⟨hKJ, hK⟩) hKI
  obtain ⟨hN1, hN2, hNc1, hNc2, hcW⟩ := MTR.newIv_facts hWI hib aI
  have hNI' := MTR.newIv_ne hWI hib hsa
  rw [← hNdef] at hN1 hN2 hNc1 hNc2 hNI'
  have hNI : N ≠ I := hNI'
  have hNin : Inside N I := ⟨hNI, hN1, hN2⟩
  have hN1f : N.1 = if i = 0 then I.1 else MTR.wf W (i - 1) + 1 := by rw [hNdef, MTR.newIv_fst]
  have hN2f : N.2 = if i + adj n L pos cL cR (resid F I) = W.card then I.2
      else MTR.wf W (i + adj n L pos cL cR (resid F I)) := by rw [hNdef, MTR.newIv_snd]
  have noCover : ∀ K ∈ ivs F, K ≠ J → Inside K I → ¬ (K.1 ≤ N.1 ∧ N.2 ≤ K.2) := by
    intro K hK hKJ hKI hs
    exact noW K hK hKJ hKI _ hcW ⟨le_trans hs.1 hNc1, lt_of_lt_of_le hNc2 hs.2⟩
  have labN : MTR.swapLab (resid F) I N J I N = resid F I := by
    show resid F (MTR.src I N J I N) = resid F I
    rw [MTR.src_N hNI]
  have labI : MTR.swapLab (resid F) I N J I I = resid F J := by
    show resid F (MTR.src I N J I I) = resid F J
    rw [MTR.src_I]
  have labK : ∀ K, K ≠ I → K ≠ N → MTR.swapLab (resid F) I N J I K = resid F K := by
    intro K h1 h2
    show resid F (MTR.src I N J I K) = resid F K
    rw [MTR.src_o h1 h2]
  have memK : ∀ K ∈ insert (0, n / 2 + 1) (insert N ((ivs F).erase J)), K ≠ N →
      K ∈ insert (0, n / 2 + 1) (ivs F) ∧ (K = (0, n / 2 + 1) ∨ (K ∈ ivs F ∧ K ≠ J)) := by
    intro K hK hKN
    rcases Finset.mem_insert.mp hK with h | h
    · exact ⟨Finset.mem_insert.mpr (Or.inl h), Or.inl h⟩
    · rcases Finset.mem_insert.mp h with h | h
      · exact absurd h hKN
      · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h
        exact ⟨Finset.mem_insert_of_mem h2, Or.inr ⟨h2, h1⟩⟩
  have memF : ∀ K ∈ insert N ((ivs F).erase J), K ≠ N → K ∈ ivs F ∧ K ≠ J := by
    intro K hK hKN
    rcases Finset.mem_insert.mp hK with h | h
    · exact absurd h hKN
    · exact ⟨(Finset.mem_erase.mp h).2, (Finset.mem_erase.mp h).1⟩
  have hNr : (0, n / 2 + 1) ≠ N := by
    intro e
    have r1 : N.1 = 0 := by rw [← e]
    have r2 : N.2 = n / 2 + 1 := by rw [← e]
    exact hNI (Prod.ext (by omega) (by omega))
  -- a member of the old family strictly inside `I` other than `J` holds no w-cell, so it is not `N`
  have hNnot : ∀ K ∈ ivs F, K ≠ J → Inside K I → K ≠ N := by
    intro K hK hKJ hKI e
    exact noCover K hK hKJ hKI ⟨by rw [e], by rw [e]⟩
  -- an old node other than `J` strictly containing `N` is `I` or strictly contains `I`
  have above : ∀ K ∈ insert (0, n / 2 + 1) (ivs F), (K = (0, n / 2 + 1) ∨ (K ∈ ivs F ∧ K ≠ J)) → Inside N K →
      K = I ∨ (Inside I K ∧ I ∈ ivs F) := by
    intro K hK hK2 hIns
    by_cases hKI : K = I
    · exact Or.inl hKI
    right
    rcases f.laminar hI hK with ap | sub | sub
    · exfalso
      have a1 := hIns.2.1
      have a2 := hIns.2.2
      have a5 : N.1 < N.2 := lt_of_le_of_lt hNc1 hNc2
      rcases ap with h | h <;> omega
    · exfalso
      rcases hK2 with hKr | ⟨hKF, hKJ⟩
      · apply hKI
        have k1 : K.1 = 0 := by rw [hKr]
        have k2 : K.2 = n / 2 + 1 := by rw [hKr]
        have := sub.1
        have := sub.2
        exact Prod.ext (by omega) (by omega)
      · exact noCover K hKF hKJ ⟨hKI, sub.1, sub.2⟩ ⟨hIns.2.1, hIns.2.2⟩
    · refine ⟨⟨fun e => hKI e.symm, sub.1, sub.2⟩, ?_⟩
      rcases Finset.mem_insert.mp hI with hIr' | hIF
      · exfalso
        apply hKI
        have hKr := f.root_incl hK
        have k1 : I.1 = 0 := by rw [hIr']
        have k2 : I.2 = n / 2 + 1 := by rw [hIr']
        have : K.2 ≤ n / 2 + 1 := hKr.2
        have := sub.1
        have := sub.2
        exact Prod.ext (by omega) (by omega)
      · exact hIF
  -- an old node strictly inside `I` is a member of `F`
  have inF : ∀ K ∈ insert (0, n / 2 + 1) (ivs F), Inside K I → K ∈ ivs F := by
    intro K hK hKI
    rcases Finset.mem_insert.mp hK with e | h
    · exfalso
      have k1 : K.1 = 0 := by rw [e]
      have k2 : K.2 = n / 2 + 1 := by rw [e]
      exact hKI.1 (Prod.ext (by have := hKI.2.1; omega) (by have := hKI.2.2; omega))
    · exact h
  have r12 : ¬ ((∃ j, resid F I = unitOf cL j) ∧ (∃ j, resid F I = unitOf cR j)) := by
    rintro ⟨⟨j, e1⟩, ⟨j', e2⟩⟩
    exact unitL_ne_unitR j j' (e1.symm.trans e2)
  have firstL : IsFirstUnit cL (resid F J) → ∃ j, resid F J = unitOf cL j := fun ⟨j, _, e⟩ => ⟨j, e.symm⟩
  have firstR : IsFirstUnit cR (resid F J) → ∃ j, resid F J = unitOf cR j := fun ⟨j, _, e⟩ => ⟨j, e.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · intro j K hK hlab
    by_cases hKN : K = N
    · rw [hKN, labN] at hlab
      rw [hKN, hN1f, if_pos (hP1 ⟨j, hlab⟩)]
      exact o1 j I hIn hlab
    by_cases hKI : K = I
    · rw [hKI, labI] at hlab
      rw [hKI]
      have := o1 j J hJn hlab
      have := hJI.2.1
      omega
    rw [labK K hKI hKN] at hlab
    exact o1 j K (memK K hK hKN).1 hlab

  · intro a b hab X hX Y hY hXa hYb
    by_cases hXN : X = N
    · rw [hXN] at hXa ⊢
      rw [labN] at hXa
      by_cases hYN : Y = N
      · rw [hYN, labN] at hYb
        exact ((o2 a b hab I hIn I hIn hXa hYb).1 rfl).elim
      by_cases hYI : Y = I
      · rw [hYI]
        exact hNin
      rw [labK Y hYI hYN] at hYb
      have hIY := o2 a b hab I hIn Y (memK Y hY hYN).1 hXa hYb
      exact ⟨fun e => hYN e.symm, le_trans hIY.2.1 hN1, le_trans hN2 hIY.2.2⟩
    by_cases hXI : X = I
    · rw [hXI] at hXa ⊢
      rw [labI] at hXa
      by_cases hYN : Y = N
      · rw [hYN, labN] at hYb
        exact (excl_lam hW hpar hL ⟨b, hYb⟩ ⟨a, hXa⟩).elim
      by_cases hYI : Y = I
      · rw [hYI, labI] at hYb
        exact ((o2 a b hab J hJn J hJn hXa hYb).1 rfl).elim
      rw [labK Y hYI hYN] at hYb
      obtain ⟨hYm, hY2⟩ := memK Y hY hYN
      have hJY := o2 a b hab J hJn Y hYm hXa hYb
      rcases f.laminar hI hYm with ap | sub | sub
      · exfalso
        have := hJY.2.1
        have := hJY.2.2
        have := hJI.2.1
        have := hJI.2.2
        rcases ap with h | h <;> omega
      · exfalso
        exact hmax Y (inF Y hYm ⟨hYI, sub.1, sub.2⟩) hJY ⟨hYI, sub.1, sub.2⟩
      · exact ⟨fun e => hYI e.symm, sub.1, sub.2⟩
    rw [labK X hXI hXN] at hXa
    have hXm := (memK X hX hXN).1
    by_cases hYN : Y = N
    · rw [hYN] at hYb ⊢
      rw [labN] at hYb
      have hXI' := o2 a b hab X hXm I hIn hXa hYb
      have hi0 := hP1 ⟨b, hYb⟩
      have hX1 := o1 a X hXm hXa
      have hXF := inF X hXm hXI'
      have hXJ : X ≠ J := by
        rcases (memK X hX hXN).2 with e | ⟨_, h⟩
        · exact absurd e (f.nonroot hXF)
        · exact h
      have hNs : N.2 = MTR.wf W (adj n L pos cL cR (resid F I)) := by
        rw [hN2f, if_neg (by omega), hi0, zero_add]
      have hmem := MTR.wf_mem (show adj n L pos cL cR (resid F I) < W.card by omega)
      have hcx := noW X hXF hXJ hXI' _ hmem
      refine ⟨hXN, ?_, ?_⟩
      · rw [hN1f, if_pos hi0]
        exact hXI'.2.1
      · rw [hNs]
        by_contra hlt
        exact hcx ⟨by omega, by omega⟩
    by_cases hYI : Y = I
    · rw [hYI] at hYb ⊢
      rw [labI] at hYb
      have hXJ := o2 a b hab X hXm J hJn hXa hYb
      exact ⟨hXI, le_trans hJI.2.1 hXJ.2.1, le_trans hXJ.2.2 hJI.2.2⟩
    rw [labK Y hYI hYN] at hYb
    exact o2 a b hab X hXm Y (memK Y hY hYN).1 hXa hYb

  · intro j K hK hlab
    by_cases hKN : K = N
    · rw [hKN, labN] at hlab
      have hk := hP2 ⟨j, hlab⟩
      rw [hKN, hN2f, if_pos (by omega)]
      exact o3 j I hIn hlab
    by_cases hKI : K = I
    · rw [hKI, labI] at hlab
      rw [hKI]
      have := o3 j J hJn hlab
      have := hJI.2.2
      omega
    rw [labK K hKI hKN] at hlab
    exact o3 j K (memK K hK hKN).1 hlab

  · intro a b hab X hX Y hY hXa hYb
    by_cases hXN : X = N
    · rw [hXN] at hXa ⊢
      rw [labN] at hXa
      by_cases hYN : Y = N
      · rw [hYN, labN] at hYb
        exact ((o4 a b hab I hIn I hIn hXa hYb).1 rfl).elim
      by_cases hYI : Y = I
      · rw [hYI]
        exact hNin
      rw [labK Y hYI hYN] at hYb
      have hIY := o4 a b hab I hIn Y (memK Y hY hYN).1 hXa hYb
      exact ⟨fun e => hYN e.symm, le_trans hIY.2.1 hN1, le_trans hN2 hIY.2.2⟩
    by_cases hXI : X = I
    · rw [hXI] at hXa ⊢
      rw [labI] at hXa
      by_cases hYN : Y = N
      · rw [hYN, labN] at hYb
        exact (excl_rho hW hpar hL ⟨b, hYb⟩ ⟨a, hXa⟩).elim
      by_cases hYI : Y = I
      · rw [hYI, labI] at hYb
        exact ((o4 a b hab J hJn J hJn hXa hYb).1 rfl).elim
      rw [labK Y hYI hYN] at hYb
      obtain ⟨hYm, hY2⟩ := memK Y hY hYN
      have hJY := o4 a b hab J hJn Y hYm hXa hYb
      rcases f.laminar hI hYm with ap | sub | sub
      · exfalso
        have := hJY.2.1
        have := hJY.2.2
        have := hJI.2.1
        have := hJI.2.2
        rcases ap with h | h <;> omega
      · exfalso
        exact hmax Y (inF Y hYm ⟨hYI, sub.1, sub.2⟩) hJY ⟨hYI, sub.1, sub.2⟩
      · exact ⟨fun e => hYI e.symm, sub.1, sub.2⟩
    rw [labK X hXI hXN] at hXa
    have hXm := (memK X hX hXN).1
    by_cases hYN : Y = N
    · rw [hYN] at hYb ⊢
      rw [labN] at hYb
      have hXI' := o4 a b hab X hXm I hIn hXa hYb
      have hisv := hP2 ⟨b, hYb⟩
      have hX2 := o3 a X hXm hXa
      have hXF := inF X hXm hXI'
      have hXJ : X ≠ J := by
        rcases (memK X hX hXN).2 with e | ⟨_, h⟩
        · exact absurd e (f.nonroot hXF)
        · exact h
      have hi1 : i ≠ 0 := by omega
      have hNs : N.1 = MTR.wf W (i - 1) + 1 := by rw [hN1f, if_neg hi1]
      have hmem := MTR.wf_mem (show i - 1 < W.card by omega)
      have hcx := noW X hXF hXJ hXI' _ hmem
      have hc2 := (hWI _ hmem).2
      have hX2' := hXI'.2.2
      refine ⟨hXN, ?_, ?_⟩
      · rw [hNs]
        by_contra hlt
        exact hcx ⟨by omega, by omega⟩
      · rw [hN2f, if_pos (by omega)]
        exact hXI'.2.2
    by_cases hYI : Y = I
    · rw [hYI] at hYb ⊢
      rw [labI] at hYb
      have hXJ := o4 a b hab X hXm J hJn hXa hYb
      exact ⟨hXI, le_trans hJI.2.1 hXJ.2.1, le_trans hXJ.2.2 hJI.2.2⟩
    rw [labK Y hYI hYN] at hYb
    exact o4 a b hab X hXm Y (memK Y hY hYN).1 hXa hYb

  · intro K hK hfirst J0 hJ0 hIns
    by_cases hKN : K = N
    · rw [hKN, labN] at hfirst
      rw [hKN] at hIns
      have hJ0N : J0 ≠ N := hIns.1
      obtain ⟨hJ0F, _⟩ := memF J0 hJ0 hJ0N
      have hJ0I : J0 ≠ I := by
        intro e
        rw [e] at hIns
        exact hNin.1 (Prod.ext (le_antisymm hIns.2.1 hNin.2.1) (le_antisymm hNin.2.2 hIns.2.2))
      exact o5 I hIn hfirst J0 hJ0F ⟨hJ0I, le_trans hNin.2.1 hIns.2.1, le_trans hIns.2.2 hNin.2.2⟩
    by_cases hKI : K = I
    · rw [hKI, labI] at hfirst
      rw [hKI] at hIns
      have hf' := hfirst
      obtain ⟨jf, _, ef⟩ := hf'
      have hJ1 : J.1 = 0 := o1 jf J hJn ef.symm
      have hnr1 : ¬ ∃ j, resid F I = unitOf cL j := fun h => excl_lam hW hpar hL h ⟨jf, ef.symm⟩
      by_cases hJ0N : J0 = N
      · rw [hJ0N, hN1f]
        have hi1 := hP3 hnr1 hfirst
        rw [if_neg (by omega)]
        omega
      · obtain ⟨hJ0F, hJ0J⟩ := memF J0 hJ0 hJ0N
        intro h0
        rcases f.laminar (Finset.mem_insert_of_mem hJ0F) hJn with ap | sub | sub
        · rcases ap with h | h <;> omega
        · exact hmax J0 hJ0F ⟨fun e => hJ0J e.symm, sub.1, sub.2⟩ hIns
        · exact o5 J hJn hfirst J0 hJ0F ⟨hJ0J, sub.1, sub.2⟩ h0
    rw [labK K hKI hKN] at hfirst
    obtain ⟨hKm, hK2⟩ := memK K hK hKN
    by_cases hJ0N : J0 = N
    · rw [hJ0N] at hIns ⊢
      rcases above K hKm hK2 hIns with e | ⟨hIK, hIF⟩
      · exact absurd e hKI
      · have := o5 K hKm hfirst I hIF hIK
        have := hNin.2.1
        omega
    · exact o5 K hKm hfirst J0 (memF J0 hJ0 hJ0N).1 hIns

  · intro hP0 J0 hJ0
    by_cases hJ0N : J0 = N
    · rw [hJ0N]
      intro h0
      have hi0 : i = 0 := by
        by_contra hne
        rw [hN1f, if_neg hne] at h0
        omega
      rw [hN1f, if_pos hi0] at h0
      rcases Finset.mem_insert.mp hIn with e | hIF
      · exact no_root_lift hOA hW hL e (Or.inr hP0)
      · exact o6 hP0 I hIF h0
    · exact o6 hP0 J0 (memF J0 hJ0 hJ0N).1

  · intro K hK hfirst J0 hJ0 hIns
    by_cases hKN : K = N
    · rw [hKN, labN] at hfirst
      rw [hKN] at hIns
      have hJ0N : J0 ≠ N := hIns.1
      obtain ⟨hJ0F, _⟩ := memF J0 hJ0 hJ0N
      have hJ0I : J0 ≠ I := by
        intro e
        rw [e] at hIns
        exact hNin.1 (Prod.ext (le_antisymm hIns.2.1 hNin.2.1) (le_antisymm hNin.2.2 hIns.2.2))
      exact o7 I hIn hfirst J0 hJ0F ⟨hJ0I, le_trans hNin.2.1 hIns.2.1, le_trans hIns.2.2 hNin.2.2⟩
    by_cases hKI : K = I
    · rw [hKI, labI] at hfirst
      rw [hKI] at hIns
      have hf' := hfirst
      obtain ⟨jf, _, ef⟩ := hf'
      have hJ2 : J.2 = n / 2 + 1 := o3 jf J hJn ef.symm
      by_cases hJ0N : J0 = N
      · rw [hJ0N]
        intro h0
        have hI2 : I.2 = n / 2 + 1 := by have := hNin.2.2; omega
        have hk : i + adj n L pos cL cR (resid F I) = W.card := by
          by_contra hne
          rw [hN2f, if_neg hne] at h0
          have := (hWI _ (MTR.wf_mem (show i + adj n L pos cL cR (resid F I) < W.card by omega))).2
          omega
        rcases hP4 (by omega) with ⟨j, e⟩ | hr3
        · exact excl_rho hW hpar hL ⟨j, e⟩ ⟨jf, ef.symm⟩
        · obtain ⟨j3, _, e3⟩ := hr3
          exact unitL_ne_unitR j3 jf (e3.trans ef.symm)
      · obtain ⟨hJ0F, hJ0J⟩ := memF J0 hJ0 hJ0N
        have hJ0pos := f.positive (Finset.mem_insert_of_mem hJ0F)
        intro h0
        rcases f.laminar (Finset.mem_insert_of_mem hJ0F) hJn with ap | sub | sub
        · rcases ap with h | h <;> omega
        · exact hmax J0 hJ0F ⟨fun e => hJ0J e.symm, sub.1, sub.2⟩ hIns
        · exact o7 J hJn hfirst J0 hJ0F ⟨hJ0J, sub.1, sub.2⟩ h0
    rw [labK K hKI hKN] at hfirst
    obtain ⟨hKm, hK2⟩ := memK K hK hKN
    by_cases hJ0N : J0 = N
    · rw [hJ0N] at hIns ⊢
      rcases above K hKm hK2 hIns with e | ⟨hIK, hIF⟩
      · exact absurd e hKI
      · have := o7 K hKm hfirst I hIF hIK
        have := hNin.2.2
        omega
    · exact o7 K hKm hfirst J0 (memF J0 hJ0 hJ0N).1 hIns

  · intro hM0
    exact absurd hM0 (by have := hOA.2.2; omega)

  · intro hN
    by_cases hIr0 : I = (0, n / 2 + 1)
    · exact (no_root_lift hOA hW hL hIr0 (Or.inl hN)).elim
    · rw [labK _ (fun e => hIr0 e.symm) hNr]
      exact o9 hN

theorem lift_tail (hC1 : ClaimC1) : LiftTail := by
  intro n t L pos cL cR gX gY BL BR BX BY F v I hOA hM hF hv hpar hL
  have hW := (hC1 n t L pos cL cR gX gY hOA).1 F hF
  have hJn : (lo v, hi v) ∈ MTX.nodes (n / 2) (ivs F) := Finset.mem_insert_of_mem hpar.2.1
  have aJ := MTX.W_adj_pos hW hJn
  have r12 : ¬ ((∃ j, resid F I = unitOf cL j) ∧ (∃ j, resid F I = unitOf cR j)) := by
    rintro ⟨⟨j, e1⟩, ⟨j', e2⟩⟩
    exact unitL_ne_unitR j j' (e1.symm.trans e2)
  obtain ⟨i, hP0, hP1, hP2, hP3, hP4⟩ := choose_i (adj n L pos cL cR (resid F (lo v, hi v))) aJ _ _
    (IsFirstUnit cL (resid F (lo v, hi v))) r12
  refine ⟨i, by omega, ?_⟩
  exact lift_tail_core (N := MTR.newIv I (MTX.ownT ((ivs F).erase (lo v, hi v)) I) i (adj n L pos cL cR (resid F I)))
    hOA hW hpar hL rfl rfl hP0 hP1 hP2 hP3 hP4

end Lift

end MTQ3

theorem lq73_MOVETREE : AST.MOVETREE :=
  MTC.movetree_unit_of_rest (MTQ.mtsplit (fun _ _ h => MTQ.pull_tail h) (fun _ _ h => MTQ2.pull_grow h)
    (fun _ _ h => MTQ3.lift_tail h))

theorem lq73_RSMOVE : AST.RSMOVE := RSMVT.rsmove_of_movetree lq73_MOVETREE

theorem lq74_RELSHELL : AST.RELSHELL := by
  exact RELAux.relshell_of_inputs (fun hp hc h1 =>
    ⟨lq73_RSMOVE hp hc h1, RSMKAux.rsmark_of h1 (RSMKAux.footL h1) (RSMKAux.footR h1), C4R1Aux.rsuniq_of h1⟩)

namespace ATBAux

open Classical

abbrev interval {t m : ℕ} (v : AST.AV t m) := (AST.lo v, AST.hi v)
abbrev width (I : ℕ × ℕ) := I.2 - I.1

theorem inside_width {I J : ℕ × ℕ} (h : AST.Inside I J) (hi : I.1 < I.2) :
    width I < width J := by
  rcases h with ⟨hn, h₁, h₂⟩
  have hne : I.1 ≠ J.1 ∨ I.2 ≠ J.2 := by
    by_contra! h
    exact hn (Prod.ext h.1 h.2)
  dsimp [width]
  omega

section Face
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool}
  {F F' : Finset (AST.AV t (n / 2))}

theorem allocFace (h : F ∈ AST.alloc n L pos) : AST.IsAllocFace n L pos F :=
  (Finset.mem_filter.mp h).2

theorem piece_spec : F ∈ AST.piece n L pos cL cR gX gY ↔
    F ∈ AST.alloc n L pos ∧ ∀ v ∈ F,
    (AST.IsLeft (AST.lo v) → AST.restr (AST.setP L pos) (AST.fX v) ∈ Set.range cL.mem) ∧
    (AST.IsRight (n / 2) (AST.hi v) → AST.restr (AST.setM L pos) (AST.fY v) ∈ Set.range cR.mem) ∧
    (∀ C ∈ AST.setE L pos, AST.fX v C ≠ none → AST.fX v C = some (gX C)) ∧
    (∀ C ∈ AST.setE L pos, AST.fY v C ≠ none → AST.fY v C = some (gY C)) := by
  simp only [AST.piece, Finset.mem_filter]

theorem pieceFace (h : F ∈ AST.piece n L pos cL cR gX gY) : AST.IsAllocFace n L pos F :=
  allocFace (piece_spec.mp h).1

theorem FACETCARD (pc : AST.PieceCover) (ho : AST.OpenA n L pos)
    (h : AST.IsPieceFacet n L pos cL cR gX gY F) : F.card = AST.facetCard L pos := by
  obtain ⟨r, hr, hs, hc⟩ := (pc n t L pos ho).2 cL cR gX gY F h.1
  rwa [h.2 r hr hs] at hc

theorem facet_of_card (pu : AST.Purity) (ho : AST.OpenA n L pos)
    (h : F ∈ AST.piece n L pos cL cR gX gY) (hc : F.card = AST.facetCard L pos) :
    AST.IsPieceFacet n L pos cL cR gX gY F := by
  refine ⟨h, fun r hr hs => (Finset.eq_of_subset_of_card_le hs ?_).symm⟩
  rw [hc]
  exact (pu n t L pos ho).2 r (piece_spec.mp hr).1

theorem iv_inj (hf : AST.IsAllocFace n L pos F) : Set.InjOn interval (↑F : Set (AST.AV t (n/2))) := by
  intro v hv u hu he
  by_contra hn
  exact (hf.2 v hv u hu hn).1 he

theorem iv_mem {v : AST.AV t (n / 2)} (hv : v ∈ F) : interval v ∈ AST.ivs F :=
  Finset.mem_image_of_mem _ hv

theorem tree_intervals (hf : AST.IsAllocFace n L pos F) :
    (∀ I ∈ AST.ivs F, AST.IsInterval (n / 2) I.1 I.2) ∧
    (∀ I ∈ AST.ivs F, ∀ J ∈ AST.ivs F, I ≠ J → AST.Lam I.1 I.2 J.1 J.2) := by
  constructor
  · intro I hI
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
    exact (hf.1 v hv).1
  · intro I hI J hJ h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    exact (hf.2 v hv u hu (fun e => h (congrArg interval e))).2.1

theorem prim_sub (hf : AST.IsAllocFace n L pos F) {v u} (hv : v ∈ F) (hu : u ∈ F)
    (h : AST.Sub (AST.lo u) (AST.hi u) (AST.lo v) (AST.hi v)) : AST.prim v ⊆ AST.prim u := by
  by_cases e : v = u
  · rw [e]
  · exact (hf.2 v hv u hu e).2.2.2.1 h

theorem resid_at (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    AST.resid F (interval v) = AST.prim v \
      (F.filter (fun u => AST.Inside (interval u) (interval v))).biUnion AST.prim := by
  classical
  have hn : interval v ≠ (0,n/2+1) := by
    intro e
    exact (hf.1 v hv).1.2.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  unfold AST.resid
  rw [if_neg hn]
  congr 1
  have he : (F.filter (fun u => interval u = interval v)) = {v} := by
    ext u
    simpa only [Finset.mem_filter, Finset.mem_singleton] using
      (show (u ∈ F ∧ interval u = interval v) ↔ u = v from
        ⟨fun ⟨hu,h⟩ => iv_inj hf hu hv h, by rintro rfl; exact ⟨hv,rfl⟩⟩)
  change (F.filter (fun u => interval u = interval v)).biUnion AST.prim = AST.prim v
  rw [he, Finset.singleton_biUnion]

theorem prim_from_resid (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) (C : Fin t) :
    C ∈ AST.prim v ↔ ∃ u ∈ F, AST.Sub (AST.lo v) (AST.hi v) (AST.lo u) (AST.hi u) ∧
      C ∈ AST.resid F (interval u) := by
  classical
  constructor
  · intro hc
    generalize hw : width (interval v) = w
    induction w using Nat.strong_induction_on generalizing v with
    | h w ih =>
      by_cases hr : C ∈ AST.resid F (interval v)
      · exact ⟨v,hv,⟨le_rfl,le_rfl⟩,hr⟩
      · have hd : C ∈ (F.filter (fun u => AST.Inside (interval u) (interval v))).biUnion AST.prim := by
          by_contra e
          apply hr
          rw [resid_at hf hv]
          exact Finset.mem_sdiff.mpr ⟨hc,e⟩
        obtain ⟨u,hu,hc'⟩ := Finset.mem_biUnion.mp hd
        obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hu
        obtain ⟨z,hz,hs,hr'⟩ := ih _ (hw ▸ inside_width hi (hf.1 u hu).1.1) hu hc' rfl
        exact ⟨z,hz,⟨hi.2.1.trans hs.1, hs.2.trans hi.2.2⟩,hr'⟩
  · rintro ⟨u,hu,hs,hr⟩
    rw [resid_at hf hu] at hr
    exact prim_sub hf hu hv hs (Finset.mem_sdiff.mp hr).1

end Face

theorem chain_agree {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S)
    {f g : Fin t → Option Bool} (hf : f ∈ Set.range c.mem) (hg : g ∈ Set.range c.mem) :
    AST.Agree f g := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := hg
  intro C hi hj
  rcases le_total i j with h|h
  · exact (c.mono i j h C hi).symm
  · exact c.mono j i h C hj

theorem signs_unique {t} {S E A : Finset (Fin t)}
    {g : Fin t → Bool} {f f' : Fin t → Option Bool}
    (hdom : AST.dom f = AST.dom f') (hs : AST.dom f ⊆ A)
    (ha : A ⊆ S ∪ E)
    (hc : AST.Agree (AST.restr S f) (AST.restr S f'))
    (he : ∀ C ∈ E, f C ≠ none → f C = some (g C))
    (he' : ∀ C ∈ E, f' C ≠ none → f' C = some (g C)) : f = f' := by
  classical
  funext C
  have hd : f C ≠ none ↔ f' C ≠ none := by
    simpa [AST.dom] using (Finset.ext_iff.mp hdom C)
  by_cases h : f C ≠ none
  · have h' := hd.mp h
    rcases Finset.mem_union.mp (ha (hs (by simpa [AST.dom] using h))) with k|k
    · simpa [AST.restr,k] using hc C (by simpa [AST.restr,k] using h) (by simpa [AST.restr,k] using h')
    · exact (he C k h).trans (he' C k h').symm
  · simp_all

theorem empty_signs {t} {f f' : Fin t → Option Bool}
    (h : AST.dom f = ∅) (h' : AST.dom f' = ∅) : f = f' := by
  ext C
  have a : C ∉ AST.dom f := by simp [h]
  have b : C ∉ AST.dom f' := by simp [h']
  simp [AST.dom] at a b
  rw [a,b]

section Piece
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {F F' : Finset (AST.AV t (n / 2))}

theorem vertex_unique (hf : F ∈ AST.piece n L pos cL cR gX gY)
    (hf' : F' ∈ AST.piece n L pos cL cR gX gY) {v u} (hv : v ∈ F) (hu : u ∈ F')
    (hI : interval v = interval u) (hp : AST.prim v = AST.prim u) : v = u := by
  have hl : AST.lo v = AST.lo u := congrArg Prod.fst hI
  have hh : AST.hi v = AST.hi u := congrArg Prod.snd hI
  have vv := (pieceFace hf).1 v hv
  have vu := (pieceFace hf').1 u hu
  obtain ⟨cl,cr,ex,ey⟩ := (piece_spec.mp hf).2 v hv
  obtain ⟨cl',cr',ex',ey'⟩ := (piece_spec.mp hf').2 u hu
  suffices AST.fX v = AST.fX u ∧ AST.fY v = AST.fY u from
    Prod.ext (Fin.ext hl) (Prod.ext (Fin.ext hh) (Prod.ext hp (Prod.ext this.1 this.2)))
  by_cases left : AST.lo v = 0
  · have lu : AST.IsLeft (AST.lo u) := hl ▸ left
    obtain ⟨a,b,d⟩ := vv.2.2.1 left
    obtain ⟨_,b',d'⟩ := vu.2.2.1 lu
    exact ⟨signs_unique (b.trans (hp.trans b'.symm)) b.le a
      (chain_agree cL (cl left) (cl' lu)) ex ex', empty_signs d d'⟩
  by_cases right : AST.hi v = n/2+1
  · have ru : AST.IsRight (n/2) (AST.hi u) := hh ▸ right
    obtain ⟨a,b,d⟩ := vv.2.2.2.1 right
    obtain ⟨_,b',d'⟩ := vu.2.2.2.1 ru
    exact ⟨empty_signs b b', signs_unique (d.trans (hp.trans d'.symm)) d.le a
      (chain_agree cR (cr right) (cr' ru)) ey ey'⟩
  · have hle := vv.1.2.1
    have bl : AST.IsBlock (n/2) (AST.lo v) (AST.hi v) := ⟨by omega, by omega⟩
    obtain ⟨a,b,d⟩ := vv.2.2.2.2.1 bl
    obtain ⟨_,b',d'⟩ := vu.2.2.2.2.1 (hl ▸ hh ▸ bl)
    have z (f f' : Fin t → Option Bool) : AST.Agree (AST.restr ∅ f) (AST.restr ∅ f') := by
      simp [AST.Agree, AST.restr]
    have a' : AST.prim v ⊆ ∅ ∪ AST.setE L pos := by simpa using a
    exact ⟨signs_unique (b.trans (hp.trans b'.symm)) b.le a' (z _ _) ex ex',
      signs_unique (d.trans (hp.trans d'.symm)) d.le a' (z _ _) ey ey'⟩

theorem INJ (hf : F ∈ AST.piece n L pos cL cR gX gY)
    (hf' : F' ∈ AST.piece n L pos cL cR gX gY) (he : AST.ivs F = AST.ivs F')
    (hr : ∀ I ∈ insert (0,n/2+1) (AST.ivs F), AST.resid F I = AST.resid F' I) : F = F' := by
  classical
  have transport {G H : Finset (AST.AV t (n/2))}
      (hG : AST.IsAllocFace n L pos G) (hH : AST.IsAllocFace n L pos H)
      (hi : AST.ivs G = AST.ivs H)
      (hd : ∀ I ∈ AST.ivs G, AST.resid G I = AST.resid H I)
      {v u} (hv : v ∈ G) (hu : u ∈ H) (e : interval v = interval u) : AST.prim v ⊆ AST.prim u := by
    intro C hc
    obtain ⟨z,hz,hs,hc⟩ := (prim_from_resid hG hv C).mp hc
    have hz' := iv_mem hz
    obtain ⟨z',hz',ez⟩ := Finset.mem_image.mp (hi ▸ hz' : interval z ∈ AST.ivs H)
    apply (prim_from_resid hH hu C).mpr
    refine ⟨z',hz',?_,?_⟩
    · change AST.Sub (interval u).1 (interval u).2 (interval z').1 (interval z').2
      change interval z' = interval z at ez
      rw [← e, ez]
      exact hs
    · change interval z' = interval z at ez
      rw [ez, ← hd _ (iv_mem hz)]
      exact hc
  have h₁ := pieceFace hf
  have h₂ := pieceFace hf'
  have hd I hI := hr I (Finset.mem_insert_of_mem hI)
  have hd' : ∀ I ∈ AST.ivs F', AST.resid F' I = AST.resid F I := fun I hI => (hd I (he ▸ hI)).symm
  have eqv {v u} (hv : v ∈ F) (hu : u ∈ F') (e : interval v = interval u) : v = u :=
    vertex_unique hf hf' hv hu e (Finset.Subset.antisymm (transport h₁ h₂ he hd hv hu e)
      (transport h₂ h₁ he.symm hd' hu hv e.symm))
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (he ▸ iv_mem hv : interval v ∈ AST.ivs F')
    exact eqv hv hu e.symm ▸ hu
  · intro hv
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp (he.symm ▸ iv_mem hv : interval v ∈ AST.ivs F)
    exact eqv hu hv e ▸ hu
end Piece

section Units
variable {t : ℕ} {S : Finset (Fin t)} (c : AST.MaxChainOn S)
abbrev Idx (A : Finset (Fin t)) := Fin ((A.card+1)/2)
noncomputable abbrev units := Finset.univ.image (AST.unitOf c)

theorem dom_mono {i j : Idx S} (h : i ≤ j) : AST.dom (c.mem i) ⊆ AST.dom (c.mem j) := by
  intro C hC
  simp only [AST.dom, Finset.mem_filter, Finset.mem_univ, true_and] at *
  rw [c.mono i j h C hC]
  exact hC

theorem unit_sub (i : Idx S) : AST.unitOf c i ⊆ AST.dom (c.mem i) := by
  unfold AST.unitOf
  split
  · rfl
  · exact Finset.sdiff_subset

theorem unit_card (i : Idx S) : (AST.unitOf c i).card = if i.val = 0 then 1 else 2 := by
  unfold AST.unitOf
  split_ifs with h
  · simp [c.card_dom, h]
  · rw [Finset.card_sdiff_of_subset (dom_mono c (show (⟨i.val-1,_⟩ : Idx S) ≤ i from Nat.sub_le ..))]
    simp only [c.card_dom]
    omega

theorem unit_ne (i : Idx S) : (AST.unitOf c i).Nonempty := by
  rw [← Finset.card_pos, unit_card]
  split <;> decide

theorem earlier_disjoint {i j : Idx S} (h : i < j) : Disjoint (AST.dom (c.mem i)) (AST.unitOf c j) := by
  have lt : i.val < j.val := h
  unfold AST.unitOf
  rw [if_neg (show j.val ≠ 0 by omega)]
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp h₂).2 (dom_mono c (show i ≤ ⟨j.val-1,_⟩ from (by change i.val ≤ j.val-1; omega)) h₁)

theorem units_disj {i j : Idx S} (h : i ≠ j) : Disjoint (AST.unitOf c i) (AST.unitOf c j) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact (earlier_disjoint c h).mono_left (unit_sub c i)
  · exact ((earlier_disjoint c h).mono_left (unit_sub c j)).symm

theorem units_inj : Function.Injective (AST.unitOf c) := by
  intro i j h
  by_contra hn
  obtain ⟨C,hC⟩ := unit_ne c i
  exact Finset.disjoint_left.mp (units_disj c hn) hC (h ▸ hC)

theorem units_card : (units c).card = (S.card+1)/2 := by
  simp [units, Finset.card_image_of_injective _ (units_inj c)]

theorem dom_covered (j : Idx S) {C} (hC : C ∈ AST.dom (c.mem j)) :
    ∃ i ≤ j, C ∈ AST.unitOf c i := by
  generalize e : j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    by_cases z : j.val = 0
    · exact ⟨j,le_rfl,by simpa [AST.unitOf,z] using hC⟩
    let p : Idx S := ⟨j.val-1, by have := j.isLt; omega⟩
    by_cases hp : C ∈ AST.dom (c.mem p)
    · have lt : p.val < j.val := by dsimp [p]; omega
      obtain ⟨i,hi,h⟩ := ih _ (e ▸ lt) p hp rfl
      exact ⟨i,hi.trans (le_of_lt (show p < j from lt)),h⟩
    · exact ⟨j,le_rfl,by simpa [AST.unitOf,z,p] using (Finset.mem_sdiff.mpr ⟨hC,hp⟩ :
        C ∈ AST.dom (c.mem j) \ AST.dom (c.mem p))⟩

theorem unit_sub_side (i : Idx S) : AST.unitOf c i ⊆ S :=
  (unit_sub c i).trans (c.dom_sub i)

theorem units_cover_odd (hs : S.card % 2 = 1) {C} (hC : C ∈ S) : ∃ i, C ∈ AST.unitOf c i := by
  let j : Idx S := ⟨S.card/2, by omega⟩
  have hd : AST.dom (c.mem j) = S := Finset.eq_of_subset_of_card_le (c.dom_sub j) (by
    rw [c.card_dom]; dsimp [j]; omega)
  obtain ⟨i,_,hi⟩ := dom_covered c j (hd ▸ hC)
  exact ⟨i,hi⟩

theorem mem_dom_iff {j : Idx S} {C} : C ∈ AST.dom (c.mem j) ↔ ∃ i ≤ j, C ∈ AST.unitOf c i :=
  ⟨dom_covered c j, fun ⟨i,hi,h⟩ => dom_mono c hi (unit_sub c i h)⟩

end Units

section Families
variable {α : Type*} [DecidableEq α]
structure FamilyOn (D : Finset (Finset α)) (A : Finset α) : Prop where
  ne : ∀ U ∈ D, U.Nonempty
  sub : ∀ U ∈ D, U ⊆ A
  sep : (↑D : Set (Finset α)).PairwiseDisjoint id

theorem family_cross {D E : Finset (Finset α)} {A B : Finset α}
    (h : FamilyOn D A) (k : FamilyOn E B) (s : Disjoint A B) : Disjoint D E := by
  apply Finset.disjoint_left.mpr
  intro U hu hv
  obtain ⟨x,hx⟩ := h.ne U hu
  exact Finset.disjoint_left.mp s (h.sub U hu hx) (k.sub U hv hx)

theorem family_union {D E : Finset (Finset α)} {A B : Finset α}
    (h : FamilyOn D A) (k : FamilyOn E B) (s : Disjoint A B) : FamilyOn (D ∪ E) (A ∪ B) := by
  constructor
  · intro U hu
    exact (Finset.mem_union.mp hu).elim (h.ne U) (k.ne U)
  · intro U hu
    rcases Finset.mem_union.mp hu with hu|hu
    · exact (h.sub U hu).trans Finset.subset_union_left
    · exact (k.sub U hu).trans Finset.subset_union_right
  · intro U hu V hv hn
    rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
    · exact h.sep hu hv hn
    · exact s.mono (h.sub U hu) (k.sub V hv)
    · exact s.symm.mono (k.sub U hu) (h.sub V hv)
    · exact k.sep hu hv hn

theorem family_singletons (S : Finset α) : FamilyOn (S.image fun x => {x}) S := by
  constructor
  · intro U hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    simp
  · intro U hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    simpa using hx
  · intro U hu V hv hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    change Disjoint ({x} : Finset α) {y}
    simpa using hn

end Families

theorem family_units {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) : FamilyOn (units c) S := by
  constructor
  · intro U hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact unit_ne c i
  · intro U hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact unit_sub_side c i
  · intro U hu V hv hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact units_disj c (fun e => hn (congrArg _ e))

section Labels
variable {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
local notation "P" => AST.setP L pos
local notation "M" => AST.setM L pos
local notation "E" => AST.setE L pos
local notation "N" => AST.setN L pos
local notation "D" => AST.ordUnits L pos cL cR
local notation "G" => AST.guard L pos cL cR
local notation "B" => AST.labels L pos cL cR

theorem kinds_disjoint :
    Disjoint P M ∧ Disjoint (P ∪ M) E ∧ Disjoint (P ∪ M ∪ E) N := by
  simp only [Finset.disjoint_left, Finset.mem_union, AST.setP, AST.setM, AST.setE, AST.setN,
    Finset.mem_filter, Finset.mem_univ, true_and, AST.IsP, AST.IsM, AST.IsE, AST.IsN]
  grind

theorem ord_family : FamilyOn D (P ∪ M ∪ E) :=
  family_union (family_union (family_units cL) (family_units cR) (kinds_disjoint (L := L) (pos := pos)).1)
    (family_singletons E) (kinds_disjoint (L := L) (pos := pos)).2.1

theorem ord_card : (D).card = ((P).card+1)/2 + ((M).card+1)/2 + (E).card := by
  obtain ⟨h,k,_⟩ := kinds_disjoint (L := L) (pos := pos)
  unfold AST.ordUnits
  rw [Finset.card_union_of_disjoint (family_cross
    (family_union (family_units cL) (family_units cR) h) (family_singletons E) k),
    Finset.card_union_of_disjoint (family_cross (family_units cL) (family_units cR) h),
    units_card, units_card, Finset.card_image_of_injective]
  intro i j e
  simpa using e

theorem neg_in_guard : N ⊆ G := by
  intro C hc
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro h
  obtain ⟨U,hu,hc'⟩ := Finset.mem_biUnion.mp h
  exact Finset.disjoint_left.mp (kinds_disjoint (L := L) (pos := pos)).2.2 ((ord_family cL cR).sub U hu hc') hc

theorem guard_disj {U} (hu : U ∈ D) : Disjoint G U := by
  exact Finset.disjoint_left.mpr fun C hC hC' => (Finset.mem_sdiff.mp hC).2
    (Finset.mem_biUnion.mpr ⟨U,hu,hC'⟩)

theorem guard_fresh : G ∉ D := by
  intro h
  obtain ⟨x,hx⟩ := (ord_family cL cR).ne G h
  exact Finset.disjoint_left.mp (guard_disj cL cR h) hx hx

theorem labels_family : FamilyOn B Finset.univ := by
  have ho := ord_family cL cR
  unfold AST.labels
  split_ifs with h
  · exact ⟨ho.ne,fun _ _ => Finset.subset_univ _,ho.sep⟩
  · constructor
    · intro U hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact (Finset.nonempty_iff_ne_empty.mpr h).mono (neg_in_guard cL cR)
      · exact ho.ne _ hu
    · exact fun _ _ => Finset.subset_univ _
    · intro U hu V hv hn
      rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
      · exact (hn rfl).elim
      · exact guard_disj cL cR hv
      · exact (guard_disj cL cR hu).symm
      · exact ho.sep hu hv hn

theorem labels_card {n} (ho : AST.OpenA n L pos) : (B).card = AST.facetCard L pos + 1 := by
  have he := ho.2.1
  unfold AST.labels AST.facetCard AST.gam
  split_ifs with h
  · rw [ord_card]
    omega
  · rw [Finset.card_insert_of_notMem (guard_fresh cL cR), ord_card]
    omega

theorem weight_parity (S : Finset (Fin t)) :
    AST.wt L S % 2 = ((S ∩ P).card + (S ∩ M).card) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [AST.wt]
  | @insert x S hx ih =>
    have hp : x ∉ S ∩ P := fun h => hx (Finset.mem_inter.mp h).1
    have hm : x ∉ S ∩ M := fun h => hx (Finset.mem_inter.mp h).1
    simp only [AST.wt, Finset.sum_insert hx] at ih ⊢
    by_cases p : x ∈ P <;> by_cases q : x ∈ M
    all_goals
      have p' := p
      have q' := q
      simp only [AST.setP,AST.setM, Finset.mem_filter,Finset.mem_univ,true_and,AST.IsP,AST.IsM] at p' q'
      simp [Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,p,q,hp,hm] <;>
        cases h : pos x <;> simp_all <;> omega

theorem odd_sides {n} (ho : AST.OpenA n L pos) (hn : N = ∅) : (P).card % 2 = 1 ∧ (M).card % 2 = 1 := by
  have h := weight_parity (L := L) (pos := pos) Finset.univ
  simp only [Finset.univ_inter, ho.1.2.2.2.1, ho.1.2.2.1] at h
  have hm := ho.1.2.2.2.2
  rw [hn] at hm
  simp only [Finset.card_empty, Nat.add_zero] at hm
  omega

theorem LABELS {n} (ho : AST.OpenA n L pos) :
    FamilyOn B Finset.univ ∧ (B).biUnion id = Finset.univ ∧ (B).card = AST.facetCard L pos + 1 := by
  refine ⟨labels_family cL cR,?_,labels_card cL cR ho⟩
  unfold AST.labels
  split_ifs with hn
  · apply Finset.eq_univ_of_forall
    intro C
    have hm : C ∉ N := by simp [hn]
    have casesC : C ∈ P ∨ C ∈ M ∨ C ∈ E := by
      simp only [AST.setP, AST.setM, AST.setE, AST.setN, Finset.mem_filter, Finset.mem_univ,
        true_and, AST.IsP, AST.IsM, AST.IsE, AST.IsN] at *
      cases h : pos C <;> simp_all <;> omega
    obtain ⟨hp,hq⟩ := odd_sides ho hn
    apply Finset.mem_biUnion.mpr
    rcases casesC with h|h|h
    · obtain ⟨i,hi⟩ := units_cover_odd cL hp h
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),hi⟩
    · obtain ⟨i,hi⟩ := units_cover_odd cR hq h
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),hi⟩
    · exact ⟨{C},Finset.mem_union_right _ (Finset.mem_image_of_mem _ h),Finset.mem_singleton_self _⟩
  · simp [AST.guard, Finset.sdiff_union_of_subset]

end Labels

abbrev Node := ℕ × ℕ
abbrev root (m : ℕ) : Node := (0,m+1)
abbrev nodes (m : ℕ) (T : Finset Node) := insert (root m) T
abbrev incl (J I : Node) := AST.Sub I.1 I.2 J.1 J.2
abbrev apart (I J : Node) := AST.Perp I.1 I.2 J.1 J.2
abbrev leaves (I : Node) := Finset.Icc I.1 I.2
noncomputable abbrev child (T : Finset Node) (I : Node) :=
  T.filter fun J => AST.Inside J I ∧ ∀ K ∈ T, AST.Inside J K → ¬ AST.Inside K I
noncomputable abbrev desc (T : Finset Node) (I : Node) := T.filter fun J => incl J I
noncomputable abbrev proper (T : Finset Node) (I : Node) := T.filter fun J => AST.Inside J I
noncomputable abbrev remBag {α : Type*} [DecidableEq α] (T : Finset Node) (b : Node → Finset α) (I : Node) :=
  b I \ (proper T I).biUnion b

theorem incl_refl (I : Node) : incl I I := ⟨le_rfl,le_rfl⟩
theorem incl_trans {I J K : Node} (h : incl I J) (k : incl J K) : incl I K :=
  ⟨k.1.trans h.1,h.2.trans k.2⟩
theorem incl_antisymm {I J : Node} (h : incl I J) (k : incl J I) : I = J :=
  Prod.ext (le_antisymm k.1 h.1) (le_antisymm h.2 k.2)
theorem apart_incl {I J K H : Node} (d : apart I J) (i : incl K I) (j : incl H J) : apart K H := by
  rcases d with h|h
  · exact Or.inl (lt_of_le_of_lt i.2 (lt_of_lt_of_le h j.1))
  · exact Or.inr (lt_of_le_of_lt j.2 (lt_of_lt_of_le h i.1))
theorem not_apart_self {I : Node} (h : I.1 ≤ I.2) : ¬ apart I I :=
  fun e => e.elim (not_lt.mpr h) (not_lt.mpr h)
theorem leaves_incl {I J : Node} (h : incl I J) : leaves I ⊆ leaves J :=
  fun _ hx => Finset.mem_Icc.mpr ⟨h.1.trans (Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2.trans h.2⟩
theorem leaves_apart {I J : Node} (h : apart I J) : Disjoint (leaves I) (leaves J) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp hx
  obtain ⟨c,d⟩ := Finset.mem_Icc.mp hy
  rcases h with h|h <;> omega

structure Frame (m : ℕ) (T : Finset Node) : Prop where
  valid : ∀ I ∈ T, AST.IsInterval m I.1 I.2
  lam : ∀ I ∈ T, ∀ J ∈ T, I ≠ J → AST.Lam I.1 I.2 J.1 J.2

section Geometry
variable {m : ℕ} {T : Finset Node} (f : Frame m T)
include f

theorem Frame.nonroot {I} (h : I ∈ T) : I ≠ root m := by
  intro e
  exact (f.valid I h).2.2 ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem Frame.positive {I} (h : I ∈ nodes m T) : I.1 < I.2 := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Nat.zero_lt_succ _
  · exact (f.valid I h).1

theorem Frame.root_incl {I} (h : I ∈ nodes m T) : incl I (root m) := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact incl_refl _
  · exact ⟨Nat.zero_le _,(f.valid I h).2.1⟩

theorem Frame.laminar {I J} (i : I ∈ nodes m T) (j : J ∈ nodes m T) :
    apart I J ∨ incl J I ∨ incl I J := by
  by_cases e : I = J
  · exact Or.inr (Or.inl (e ▸ incl_refl _))
  rcases Finset.mem_insert.mp i with rfl|i
  · exact Or.inr (Or.inl (f.root_incl j))
  rcases Finset.mem_insert.mp j with rfl|j
  · exact Or.inr (Or.inr (f.root_incl (Finset.mem_insert_of_mem i)))
  exact f.lam I i J j e

theorem Frame.child_above {I J} (hj : J ∈ proper T I) :
    ∃ K ∈ child T I, incl J K := by
  obtain ⟨j,ji⟩ := Finset.mem_filter.mp hj
  let A := (proper T I).filter fun K => incl J K
  have ja : J ∈ A := Finset.mem_filter.mpr ⟨hj,incl_refl _⟩
  obtain ⟨K,ka,hmax⟩ := A.exists_max_image width ⟨J,ja⟩
  obtain ⟨kp,jk⟩ := Finset.mem_filter.mp ka
  obtain ⟨kt,ki⟩ := Finset.mem_filter.mp kp
  refine ⟨K,Finset.mem_filter.mpr ⟨kt,ki,?_⟩,jk⟩
  intro H ht kh hi
  have ha : H ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,hi⟩,incl_trans jk kh.2⟩
  exact (not_lt_of_ge (hmax _ ha)) (inside_width kh (f.valid K kt).1)

omit f in
theorem child_proper {I J : Node} {T : Finset Node} (h : J ∈ child T I) : J ∈ proper T I :=
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩

theorem Frame.child_apart {I J K} (hj : J ∈ child T I) (hk : K ∈ child T I) (hn : J ≠ K) : apart J K := by
  obtain ⟨jt,ji,jm⟩ := Finset.mem_filter.mp hj
  obtain ⟨kt,ki,km⟩ := Finset.mem_filter.mp hk
  rcases f.lam J jt K kt hn with d|jk|kj
  · exact d
  · exact (km J jt ⟨hn.symm,jk⟩ ji).elim
  · exact (jm K kt ⟨hn,kj⟩ ki).elim

theorem Frame.child_union {α : Type*} [DecidableEq α] {b : Node → Finset α}
    (mon : ∀ {J K}, J ∈ T → K ∈ T → incl J K → b J ⊆ b K) (I : Node) :
    (proper T I).biUnion b = (child T I).biUnion b := by
  ext x
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨J,hj,hx⟩
    obtain ⟨K,hk,jk⟩ := f.child_above hj
    exact ⟨K,hk,mon (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 jk hx⟩
  · rintro ⟨J,hj,hx⟩
    exact ⟨J,child_proper hj,hx⟩

theorem Frame.kids_split (I : Node) : AST.kids T I = (child T I).card +
    ((leaves I) \ (child T I).biUnion leaves).card := by
  rw [← f.child_union (b := leaves) (fun _ _ h => leaves_incl h)]
  unfold AST.kids
  congr 2
  ext x
  simp [leaves,proper]

omit f in
theorem leaf_card {I : Node} (h : I.1 ≤ I.2) : (leaves I).card = width I + 1 := by
  simp only [leaves,Nat.card_Icc,width]
  omega

theorem Frame.width_split {I} (hI : I ∈ nodes m T) :
    AST.kids T I + ∑ J ∈ child T I, width J = width I + 1 := by
  have sub : (child T I).biUnion leaves ⊆ leaves I := by
    intro x hx
    obtain ⟨J,hj,hx⟩ := Finset.mem_biUnion.mp hx
    exact leaves_incl (Finset.mem_filter.mp hj).2.1.2 hx
  have sep : (↑(child T I) : Set Node).PairwiseDisjoint leaves :=
    fun _ hj _ hk hn => leaves_apart (f.child_apart hj hk hn)
  have hc := Finset.card_le_card sub
  have sum : ∑ J ∈ child T I, (leaves J).card = ∑ J ∈ child T I, (width J + 1) := by
    apply Finset.sum_congr rfl
    intro J hj
    exact leaf_card (f.valid _ (Finset.mem_filter.mp hj).1).1.le
  rw [f.kids_split,Finset.card_sdiff_of_subset sub]
  simp only [Finset.card_biUnion sep, sum, Finset.sum_add_distrib, leaf_card (f.positive hI).le,
    Finset.sum_const, smul_eq_mul, mul_one] at hc ⊢
  omega

theorem Frame.kids_two {I} (hI : I ∈ nodes m T) : 2 ≤ AST.kids T I := by
  have s := f.width_split hI
  have k := f.kids_split I
  by_contra! hk
  have card : (child T I).card ≤ 1 := by omega
  by_cases e : (child T I).Nonempty
  · obtain ⟨J,hj⟩ := e
    have eq : child T I = {J} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun _ h => Finset.card_le_one.mp card _ h _ hj⟩
    rw [eq,Finset.sum_singleton] at s
    have lt := inside_width (Finset.mem_filter.mp hj).2.1 (f.valid _ (Finset.mem_filter.mp hj).1).1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty] at s
    have lt := f.positive hI
    dsimp [width] at s
    omega

theorem Frame.bag_split {α : Type*} [DecidableEq α] {b : Node → Finset α}
    (mon : ∀ {J K}, J ∈ nodes m T → K ∈ nodes m T → incl J K → b J ⊆ b K)
    (sep : ∀ {J K}, J ∈ T → K ∈ T → apart J K → Disjoint (b J) (b K))
    (w : α → ℕ) {I} (hi : I ∈ nodes m T) :
    (∑ x ∈ remBag T b I, w x) + ∑ J ∈ child T I, ∑ x ∈ b J, w x = ∑ x ∈ b I, w x := by
  have sub : (child T I).biUnion b ⊆ b I := by
    intro x hx
    obtain ⟨J,hj,hx⟩ := Finset.mem_biUnion.mp hx
    have hj' := Finset.mem_filter.mp hj
    exact mon (Finset.mem_insert_of_mem hj'.1) hi hj'.2.1.2 hx
  have dis : (↑(child T I) : Set Node).PairwiseDisjoint b := fun _ hj _ hk hn =>
    sep (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 (f.child_apart hj hk hn)
  unfold remBag
  rw [f.child_union (fun hj hk => mon (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk)) I,
    ← Finset.sum_biUnion dis]
  exact Finset.sum_sdiff sub

theorem Frame.RESID {α : Type*} [DecidableEq α] {b : Node → Finset α}
    (mon : ∀ {J K}, J ∈ nodes m T → K ∈ nodes m T → incl J K → b J ⊆ b K)
    (sep : ∀ {J K}, J ∈ T → K ∈ T → apart J K → Disjoint (b J) (b K))
    (w : α → ℕ) (hw : ∀ I ∈ nodes m T, ∑ x ∈ b I, w x = width I) {I} (hi : I ∈ nodes m T) :
    (∑ x ∈ remBag T b I, w x) + 1 = AST.kids T I ∧ (remBag T b I).Nonempty := by
  have s := f.bag_split mon sep w hi
  have eq := Finset.sum_congr (s₁ := child T I) rfl fun J hj =>
    hw J (Finset.mem_insert_of_mem (Finset.mem_filter.mp hj).1)
  have s' : (∑ x ∈ remBag T b I, w x) + (∑ J ∈ child T I, width J) = width I :=
    (congrArg ((∑ x ∈ remBag T b I, w x) + ·) eq.symm).trans (s.trans (hw I hi))
  clear s eq
  have g := f.width_split hi
  have k := f.kids_two hi
  constructor
  · omega
  · by_contra! e
    rw [e,Finset.sum_empty] at s'
    omega
end Geometry

section Bags
variable {m : ℕ} {T : Finset Node} {α : Type*} [DecidableEq α]
  {B : Finset α} {w : α → ℕ} {b : Node → Finset α}

structure Decoration (m : ℕ) (T : Finset Node) {α : Type*} [DecidableEq α]
    (B : Finset α) (w : α → ℕ) (b : Node → Finset α) extends Frame m T where
  top : b (root m) = B
  mon : ∀ {J K}, J ∈ nodes m T → K ∈ nodes m T → incl J K → b J ⊆ b K
  sep : ∀ {J K}, J ∈ T → K ∈ T → apart J K → Disjoint (b J) (b K)
  mass : ∀ I ∈ nodes m T, ∑ x ∈ b I, w x = width I

variable (d : Decoration m T B w b)
include d

theorem Decoration.sub {I} (hi : I ∈ nodes m T) : b I ⊆ B :=
  d.top ▸ d.mon hi (Finset.mem_insert_self ..) (d.root_incl hi)

omit d in
theorem Frame.apart_nonroot {m T} (f : Frame m T) {I J}
    (hi : I ∈ nodes m T) (hj : J ∈ nodes m T) (h : apart I J) : I ∈ T ∧ J ∈ T := by
  have a := f.root_incl hi
  have b' := f.root_incl hj
  have p := f.positive hi
  have q := f.positive hj
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rcases h with h|h <;> simp_all [incl,AST.Sub,root] <;> omega
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rcases h with h|h <;> simp_all [incl,AST.Sub,root] <;> omega
  exact ⟨hi,hj⟩

theorem Decoration.locate {I J} (hi : I ∈ nodes m T) (hj : J ∈ nodes m T) {x}
    (hx : x ∈ remBag T b J) : x ∈ b I ↔ incl J I := by
  constructor
  · intro hxI
    rcases d.laminar hi hj with apart'|ji|ij
    · obtain ⟨it,jt⟩ := d.toFrame.apart_nonroot hi hj apart'
      exact (Finset.disjoint_left.mp (d.sep it jt apart') hxI (Finset.mem_sdiff.mp hx).1).elim
    · exact ji
    · by_cases eq : I = J
      · exact eq ▸ incl_refl _
      have it : I ∈ T := (Finset.mem_insert.mp hi).resolve_left (by
        rintro rfl
        exact eq (incl_antisymm ij (d.root_incl hj)))
      exact ((Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
        ⟨I,Finset.mem_filter.mpr ⟨it,eq,ij⟩,hxI⟩)).elim
  · intro h
    exact d.mon hj hi h (Finset.mem_sdiff.mp hx).1

theorem Decoration.rem_disjoint : (↑(nodes m T) : Set Node).PairwiseDisjoint (remBag T b) := by
  intro I hi J hj hn
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hn (incl_antisymm ((d.locate hj hi hx).mp (Finset.mem_sdiff.mp hy).1)
    ((d.locate hi hj hy).mp (Finset.mem_sdiff.mp hx).1))

theorem Decoration.ONELABEL (hc : (nodes m T).card = B.card) :
    ∃ tag : Node → α, Set.BijOn tag (↑(nodes m T)) (↑B) ∧
      (∀ I ∈ nodes m T, remBag T b I = {tag I}) ∧
      (∀ I ∈ nodes m T, AST.kids T I = w (tag I) + 1) := by
  classical
  have hr := fun I (hi : I ∈ nodes m T) => d.toFrame.RESID d.mon d.sep w d.mass hi
  have rootmem : root m ∈ nodes m T := Finset.mem_insert_self ..
  obtain ⟨fallback,hfall⟩ := (hr _ rootmem).2
  let tag (I : Node) : α := if h : I ∈ nodes m T then (hr I h).2.choose else fallback
  have ht I (h : I ∈ nodes m T) : tag I ∈ remBag T b I := by
    dsimp only [tag]
    rw [dif_pos h]
    exact (hr I h).2.choose_spec
  have maps : Set.MapsTo tag (↑(nodes m T)) (↑B) := fun I h => d.sub h (Finset.mem_sdiff.mp (ht I h)).1
  have inj : Set.InjOn tag (↑(nodes m T)) := by
    intro I hI J hJ e
    by_contra hn
    exact Finset.disjoint_left.mp (d.rem_disjoint hI hJ hn) (ht I hI) (e ▸ ht J hJ)
  have eq : (nodes m T).image tag = B := Finset.eq_of_subset_of_card_le
    (by intro x hx; obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hx; exact maps hi)
    (by rw [Finset.card_image_iff.mpr inj, hc])
  have surj : Set.SurjOn tag (↑(nodes m T)) (↑B) := by
    intro x hx
    exact Finset.mem_image.mp (eq ▸ hx : x ∈ (nodes m T).image tag)
  have single I (hi : I ∈ nodes m T) : remBag T b I = {tag I} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ht I hi,?_⟩
    intro x hx
    obtain ⟨J,hj,ej⟩ := surj (d.sub hi (Finset.mem_sdiff.mp hx).1)
    by_cases e : I = J
    · exact e ▸ ej.symm
    · exact (Finset.disjoint_left.mp (d.rem_disjoint hi hj e) hx (ej ▸ ht J hj)).elim
  refine ⟨tag,⟨maps,inj,surj⟩,single,fun I hi => ?_⟩
  simpa [single I hi] using (hr I hi).1.symm
end Bags

noncomputable abbrev cycles {t : ℕ} (H : Finset (Finset (Fin t))) := H.biUnion id
noncomputable def bonus {t : ℕ} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (U : Finset (Fin t)) : ℕ :=
  if AST.IsFirstUnit c U then 1 else 0
theorem first_iff {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (i : Idx S) :
    AST.IsFirstUnit c (AST.unitOf c i) ↔ i.val = 0 := by
  constructor
  · rintro ⟨j,hj,e⟩
    rwa [← units_inj c e]
  · exact fun h => ⟨i,h,rfl⟩

theorem first_mem {t} {S : Finset (Fin t)} {c : AST.MaxChainOn S} {U}
    (h : AST.IsFirstUnit c U) : U ∈ units c := by
  obtain ⟨i,_,rfl⟩ := h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

def Side {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (H : Finset (Finset (Fin t))) (edge : Prop) :=
  (edge → ∃ j : Idx S, ∀ i, AST.unitOf c i ∈ H ↔ i ≤ j) ∧ (¬edge → ∀ i, AST.unitOf c i ∉ H)

theorem side_bonus {t} {S : Finset (Fin t)} {c : AST.MaxChainOn S} {H edge}
    (h : Side c H edge) : ∑ U ∈ H, bonus c U = if edge then 1 else 0 := by
  split_ifs with he
  · obtain ⟨j,hj⟩ := h.1 he
    let z : Idx S := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
    have hz : AST.unitOf c z ∈ H := (hj z).mpr (Nat.zero_le _)
    rw [Finset.sum_eq_single (AST.unitOf c z)]
    · simp [bonus,first_iff,z]
    · intro U _ hn
      apply if_neg
      rintro ⟨i,hi,rfl⟩
      exact hn (congrArg _ (Fin.ext hi : i = z))
    · exact fun a => (a hz).elim
  · apply Finset.sum_eq_zero
    intro U hu
    apply if_neg
    rintro ⟨i,_,rfl⟩
    exact h.2 he i hu

section LocalWeights
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
local notation "P" => AST.setP L pos
local notation "M" => AST.setM L pos
local notation "E" => AST.setE L pos
local notation "N" => AST.setN L pos
local notation "D" => AST.ordUnits L pos cL cR
local notation "G" => AST.guard L pos cL cR
local notation "B" => AST.labels L pos cL cR
local notation "a" => AST.adj n L pos cL cR

theorem ord_cases {U} : U ∈ D ↔ (∃ i, AST.unitOf cL i = U) ∨
    (∃ i, AST.unitOf cR i = U) ∨ ∃ C ∈ E, {C} = U := by
  simp only [AST.ordUnits,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  tauto

theorem ord_labels : D ⊆ B := by
  unfold AST.labels
  split
  · rfl
  · exact Finset.subset_insert _ _

theorem cross_sides : Disjoint (units cL) (units cR) :=
  family_cross (family_units cL) (family_units cR) kinds_disjoint.1

theorem cross_even : Disjoint (units cL ∪ units cR) ((E).image (fun C => {C})) :=
  family_cross (family_union (family_units cL) (family_units cR) kinds_disjoint.1)
    (family_singletons E) kinds_disjoint.2.1

theorem double_ord (n : ℕ) {U} (hu : U ∈ D) :
    2 * AST.adj n L pos cL cR U = AST.wt L U + bonus cL U + bonus cR U := by
  rw [AST.adj,if_pos hu]
  have par := weight_parity (L := L) (pos := pos) U
  obtain ⟨pm,pe,_⟩ := kinds_disjoint (L := L) (pos := pos)
  rcases (ord_cases cL cR).mp hu with ⟨i,rfl⟩|⟨i,rfl⟩|⟨C,hC,rfl⟩
  · have hm : ¬ AST.IsFirstUnit cR (AST.unitOf cL i) := fun h =>
      Finset.disjoint_left.mp (cross_sides cL cR) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (first_mem h)
    have s := unit_sub_side cL i
    rw [Finset.inter_eq_left.mpr s,Finset.disjoint_iff_inter_eq_empty.mp (pm.mono_left s),
      Finset.card_empty,Nat.add_zero,unit_card] at par
    simp only [AST.ordAdj,bonus,first_iff,hm,or_false,if_false,Nat.add_zero]
    split_ifs at * <;> omega
  · have hp : ¬ AST.IsFirstUnit cL (AST.unitOf cR i) := fun h =>
      Finset.disjoint_left.mp (cross_sides cL cR) (first_mem h) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have s := unit_sub_side cR i
    rw [Finset.inter_eq_left.mpr s,Finset.disjoint_iff_inter_eq_empty.mp (pm.symm.mono_left s),
      Finset.card_empty,Nat.zero_add,unit_card] at par
    simp only [AST.ordAdj,bonus,first_iff,hp,false_or,if_false,Nat.add_zero]
    split_ifs at * <;> omega
  · have e : ({C} : Finset (Fin t)) ∈ (E).image (fun C => ({C} : Finset (Fin t))) :=
      Finset.mem_image_of_mem (fun C => ({C} : Finset (Fin t))) hC
    have hp : ¬ AST.IsFirstUnit cL {C} := fun h => Finset.disjoint_left.mp (cross_even cL cR)
      (Finset.mem_union_left _ (first_mem h)) e
    have hm : ¬ AST.IsFirstUnit cR {C} := fun h => Finset.disjoint_left.mp (cross_even cL cR)
      (Finset.mem_union_right _ (first_mem h)) e
    have h0 : L C % 2 = 0 := (Finset.mem_filter.mp hC).2.2
    simp [AST.ordAdj,bonus,hp,hm,AST.wt]
    omega

theorem sum_double_ord {H} (hH : H ⊆ D) :
    2 * (∑ U ∈ H, a U) = AST.wt L (cycles H) + (∑ U ∈ H, bonus cL U) + ∑ U ∈ H, bonus cR U := by
  have sep : (↑H : Set _).PairwiseDisjoint id := fun _ hi _ hj => (ord_family cL cR).sep (hH hi) (hH hj)
  simp only [AST.wt,cycles,Finset.sum_biUnion sep,Nat.mul_comm 2 _,Finset.sum_mul]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U hu
  simpa [AST.wt,Nat.mul_comm] using double_ord cL cR n (hH hu)

structure Profile (n : ℕ) {t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
    (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    (I : Node) (H : Finset (Finset (Fin t))) : Prop where
  ord : H ⊆ AST.ordUnits L pos cL cR
  left : Side cL H (I.1 = 0)
  right : Side cR H (I.2 = n/2+1)

theorem WEIGHT {I H} (p : Profile n cL cR I H) (hi : AST.IsInterval (n/2) I.1 I.2) :
    (∑ U ∈ H, a U) = width I ↔ AST.wt L (cycles H) = AST.cap (n/2) I.1 I.2 := by
  have h := sum_double_ord (n := n) cL cR p.ord
  rw [side_bonus p.left, side_bonus p.right] at h
  rcases hi with ⟨hlt,hle,hn⟩
  unfold AST.cap width
  split_ifs at * <;> omega

theorem sum_bonus_bound {S : Finset (Fin t)} (c : AST.MaxChainOn S) (H : Finset (Finset (Fin t))) :
    (∑ U ∈ H, bonus c U) ≤ 1 := by
  by_cases e : ∃ U ∈ H, AST.IsFirstUnit c U
  · obtain ⟨U,hu,i,hi,rfl⟩ := e
    rw [Finset.sum_eq_single (AST.unitOf c i)]
    · simp [bonus,first_iff,hi]
    · intro V hv hn
      apply if_neg
      rintro ⟨j,hj,rfl⟩
      exact hn (congrArg _ (Fin.ext (hj.trans hi.symm)))
    · exact fun h => (h hu).elim
  · have eq : (∑ U ∈ H, bonus c U) = 0 := Finset.sum_eq_zero (fun U hu => if_neg (fun h => e ⟨U,hu,h⟩))
    omega

theorem root_weight (ho : AST.OpenA n L pos) : ∑ U ∈ B, a U = n/2+1 := by
  have s := sum_double_ord (n := n) cL cR (Finset.Subset.refl D)
  by_cases hn : N = ∅
  · have lb : B = D := if_pos hn
    have cover := (LABELS cL cR ho).2.1
    rw [lb] at cover ⊢
    change cycles D = _ at cover
    rw [cover,ho.1.2.2.2.1] at s
    have posL := (odd_sides ho hn).1
    have posR := ho.2.2
    have topSide {S : Finset (Fin t)} (c : AST.MaxChainOn S) (hs : S.card > 0)
        (h : units c ⊆ D) : Side c D True := by
      refine ⟨fun _ => ⟨⟨(S.card+1)/2-1,by omega⟩,?_⟩,by simp⟩
      intro i
      have u : AST.unitOf c i ∈ D := h (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have lt := i.isLt
      exact ⟨fun _ => by change i.val ≤ (S.card+1)/2-1; omega,fun _ => u⟩
    have l := side_bonus (topSide cL (by omega) (Finset.subset_union_left.trans Finset.subset_union_left))
    have r := side_bonus (topSide cR posR (Finset.subset_union_right.trans Finset.subset_union_left))
    simp only [if_true] at l r
    rw [l,r] at s
    omega
  · have lb : B = insert G D := if_neg hn
    rw [lb,Finset.sum_insert (guard_fresh cL cR)]
    have hw : AST.wt L (cycles D) ≤ n := by
      rw [← ho.1.2.2.2.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
    have l := sum_bonus_bound cL D
    have r := sum_bonus_bound cR D
    have eq : (∑ U ∈ D, AST.ordAdj L pos cL cR U) = ∑ U ∈ D, a U := by
      apply Finset.sum_congr rfl
      intro U hu
      simp [AST.adj,hu]
    rw [AST.adj,if_neg (guard_fresh cL cR),eq]
    omega
end LocalWeights

noncomputable abbrev pack {t} (D : Finset (Finset (Fin t))) (A : Finset (Fin t)) := D.filter (· ⊆ A)
def Physical {t} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (A : Finset (Fin t)) (edge : Prop) :=
  (edge → ∃ j, A ∩ S = AST.dom (c.mem j)) ∧ (¬edge → Disjoint A S)

theorem dom_restr {t} (S : Finset (Fin t)) (f : Fin t → Option Bool) :
    AST.dom (AST.restr S f) = AST.dom f ∩ S := by
  ext C
  by_cases h : C ∈ S <;> simp [AST.dom,AST.restr,h]

theorem phys_side {t} {S A : Finset (Fin t)} {D : Finset (Finset (Fin t))}
    {c : AST.MaxChainOn S} {edge} (h : Physical c A edge) (hs : units c ⊆ D) :
    Side c (pack D A) edge := by
  have mem i : AST.unitOf c i ∈ D := hs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  constructor
  · intro he
    obtain ⟨j,hj⟩ := h.1 he
    refine ⟨j,fun i => ⟨?_,?_⟩⟩
    · intro hi
      by_contra! lt
      obtain ⟨C,hC⟩ := unit_ne c i
      have k : C ∈ AST.dom (c.mem j) := hj ▸
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2 hC,unit_sub_side c i hC⟩
      exact Finset.disjoint_left.mp (earlier_disjoint c lt) k hC
    · intro le
      apply Finset.mem_filter.mpr
      refine ⟨mem i,?_⟩
      intro C hc
      have k := dom_mono c le (unit_sub c i hc)
      rw [← hj] at k
      exact (Finset.mem_inter.mp k).1
  · intro he i hi
    obtain ⟨C,hC⟩ := unit_ne c i
    exact Finset.disjoint_left.mp (h.2 he) ((Finset.mem_filter.mp hi).2 hC) (unit_sub_side c i hC)

theorem phys_cover {t} {S A : Finset (Fin t)} {c : AST.MaxChainOn S} {edge}
    (h : Physical c A edge) {C} (ha : C ∈ A) (hs : C ∈ S) :
    ∃ i, C ∈ AST.unitOf c i ∧ AST.unitOf c i ⊆ A := by
  by_cases he : edge
  · obtain ⟨j,hj⟩ := h.1 he
    obtain ⟨i,le,hi⟩ := dom_covered c j (hj ▸ Finset.mem_inter.mpr ⟨ha,hs⟩)
    refine ⟨i,hi,fun x hx => ?_⟩
    have k := dom_mono c le (unit_sub c i hx)
    rw [← hj] at k
    exact (Finset.mem_inter.mp k).1
  · exact (Finset.disjoint_left.mp (h.2 he) ha hs).elim

theorem cycles_mono {t} {A B : Finset (Finset (Fin t))} (h : A ⊆ B) : cycles A ⊆ cycles B := by
  intro x hx
  obtain ⟨U,hu,hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨U,h hu,hx⟩

theorem atom_eq {t} {B : Finset (Finset (Fin t))} {A} (b : FamilyOn B A)
    {U V} (hu : U ∈ B) (hv : V ∈ B) {C} (u : C ∈ U) (v : C ∈ V) : U = V := by
  by_contra hn
  exact Finset.disjoint_left.mp (b.sep hu hv hn) u v

theorem cycles_apart {t} {B H K : Finset (Finset (Fin t))} {A} (b : FamilyOn B A)
    (h : H ⊆ B) (k : K ⊆ B) (s : Disjoint H K) : Disjoint (cycles H) (cycles K) := by
  apply Finset.disjoint_left.mpr
  intro C u v
  obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp u
  obtain ⟨V,hv,cv⟩ := Finset.mem_biUnion.mp v
  exact Finset.disjoint_left.mp s hu (atom_eq b (h hu) (k hv) cu cv ▸ hv)

theorem cycles_rem {t} {B : Finset (Finset (Fin t))} {A} (hB : FamilyOn B A)
    {T : Finset Node} {b : Node → Finset (Finset (Fin t))} {I}
    (hi : b I ⊆ B) (ht : ∀ J ∈ T, b J ⊆ B) :
    cycles (remBag T b I) = remBag T (fun J => cycles (b J)) I := by
  ext C
  constructor
  · intro h
    obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hu,no⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨U,hu,cu⟩,?_⟩
    intro k
    obtain ⟨J,hj,k⟩ := Finset.mem_biUnion.mp k
    obtain ⟨V,hv,cv⟩ := Finset.mem_biUnion.mp k
    have eq := atom_eq hB (hi hu) (ht J (Finset.mem_filter.mp hj).1 hv) cu cv
    exact no (Finset.mem_biUnion.mpr ⟨J,hj,eq ▸ hv⟩)
  · intro h
    obtain ⟨hc,no⟩ := Finset.mem_sdiff.mp h
    obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp hc
    refine Finset.mem_biUnion.mpr ⟨U,Finset.mem_sdiff.mpr ⟨hu,?_⟩,cu⟩
    intro k
    obtain ⟨J,hj,h'⟩ := Finset.mem_biUnion.mp k
    exact no (Finset.mem_biUnion.mpr ⟨J,hj,Finset.mem_biUnion.mpr ⟨U,h',cu⟩⟩)

section FaceBags
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {F : Finset (AST.AV t (n / 2))}
local notation "P" => AST.setP L pos
local notation "M" => AST.setM L pos
local notation "E" => AST.setE L pos
local notation "D" => AST.ordUnits L pos cL cR
local notation "B" => AST.labels L pos cL cR

theorem vertex_physical (hf : F ∈ AST.piece n L pos cL cR gX gY) {v} (hv : v ∈ F) :
    Physical cL (AST.prim v) (AST.lo v = 0) ∧ Physical cR (AST.prim v) (AST.hi v = n/2+1) ∧
      AST.prim v ⊆ P ∪ M ∪ E := by
  have vv := (pieceFace hf).1 v hv
  have ⟨l,r,_,_⟩ := (piece_spec.mp hf).2 v hv
  have ⟨pm,pe,_⟩ := kinds_disjoint (L := L) (pos := pos)
  have dl : Disjoint E P := (pe.mono_left Finset.subset_union_left).symm
  have dr : Disjoint E M := (pe.mono_left Finset.subset_union_right).symm
  have notBoth := vv.1.2.2
  by_cases left : AST.lo v = 0
  · have nr : AST.hi v ≠ n/2+1 := fun h => notBoth ⟨left,h⟩
    obtain ⟨s,x,_⟩ := vv.2.2.1 left
    obtain ⟨j,hj⟩ := l left
    refine ⟨⟨fun _ => ⟨j,?_⟩,fun h => (h left).elim⟩,⟨fun h => (nr h).elim,fun _ => ?_⟩,?_⟩
    · rw [hj,dom_restr,x]
    · exact (Finset.disjoint_union_left.mpr ⟨pm,dr⟩).mono_left s
    · exact s.trans (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
  · by_cases right : AST.hi v = n/2+1
    · obtain ⟨s,_,y⟩ := vv.2.2.2.1 right
      obtain ⟨j,hj⟩ := r right
      refine ⟨⟨fun h => (left h).elim,fun _ => ?_⟩,⟨fun _ => ⟨j,?_⟩,fun h => (h right).elim⟩,?_⟩
      · exact (Finset.disjoint_union_left.mpr ⟨pm.symm,dl⟩).mono_left s
      · rw [hj,dom_restr,y]
      · exact s.trans (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
    · have le := vv.1.2.1
      have s := (vv.2.2.2.2.1 ⟨by omega,by omega⟩).1
      exact ⟨⟨fun h => (left h).elim,fun _ => dl.mono_left s⟩,
        ⟨fun h => (right h).elim,fun _ => dr.mono_left s⟩,s.trans Finset.subset_union_right⟩

theorem vertex_profile (hf : F ∈ AST.piece n L pos cL cR gX gY) {v} (hv : v ∈ F) :
    Profile n cL cR (interval v) (pack D (AST.prim v)) ∧
      cycles (pack D (AST.prim v)) = AST.prim v := by
  obtain ⟨l,r,s⟩ := vertex_physical hf hv
  have left : units cL ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have right : units cR ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  refine ⟨⟨Finset.filter_subset _ _,phys_side l left,phys_side r right⟩,Finset.Subset.antisymm ?_ ?_⟩
  · intro C hc
    obtain ⟨U,hu,cu⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp hu).2 cu
  · intro C hc
    rcases Finset.mem_union.mp (s hc) with pm|e
    · rcases Finset.mem_union.mp pm with p|m
      · obtain ⟨i,hi,u⟩ := phys_cover l hc p
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr
          ⟨left (Finset.mem_image_of_mem _ (Finset.mem_univ i)),u⟩,hi⟩
      · obtain ⟨i,hi,u⟩ := phys_cover r hc m
        exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr
          ⟨right (Finset.mem_image_of_mem _ (Finset.mem_univ i)),u⟩,hi⟩
    · exact Finset.mem_biUnion.mpr ⟨{C},Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ e),Finset.singleton_subset_iff.mpr hc⟩,
        Finset.mem_singleton_self _⟩
end FaceBags

section FacetTree
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {F : Finset (AST.AV t (n / 2))}

noncomputable def primAt {t m : ℕ} (F : Finset (AST.AV t m)) (I : Node) : Finset (Fin t) :=
  (F.filter (fun v => (AST.lo v, AST.hi v) = I)).biUnion AST.prim

noncomputable def bagF (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool)
    (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    (F : Finset (AST.AV t (n / 2))) (I : Node) : Finset (Finset (Fin t)) :=
  if I = root (n / 2) then AST.labels L pos cL cR else pack (AST.ordUnits L pos cL cR) (primAt F I)

theorem primAt_eq (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    primAt F (AST.lo v, AST.hi v) = AST.prim v := by
  unfold primAt
  have he : (F.filter (fun u => (AST.lo u, AST.hi u) = (AST.lo v, AST.hi v))) = {v} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hu,h⟩ => iv_inj hf hu hv h, by rintro rfl; exact ⟨hv,rfl⟩⟩
  rw [he, Finset.singleton_biUnion]

theorem iv_nonroot (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    (AST.lo v, AST.hi v) ≠ root (n / 2) := fun e =>
  (hf.1 v hv).1.2.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem root_notin (hf : AST.IsAllocFace n L pos F) : root (n / 2) ∉ AST.ivs F := by
  intro h
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
  exact iv_nonroot hf hv e

theorem bagF_root : bagF n L pos cL cR F (root (n / 2)) = AST.labels L pos cL cR := by
  unfold bagF
  exact if_pos rfl

theorem bagF_iv (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    bagF n L pos cL cR F (AST.lo v, AST.hi v) = pack (AST.ordUnits L pos cL cR) (AST.prim v) := by
  unfold bagF
  rw [if_neg (iv_nonroot hf hv), primAt_eq hf hv]

theorem bagF_sub (I : Node) : bagF n L pos cL cR F I ⊆ AST.labels L pos cL cR := by
  unfold bagF
  split_ifs
  · exact le_rfl
  · exact (Finset.filter_subset _ _).trans (ord_labels cL cR)

theorem bagF_ord (hf : AST.IsAllocFace n L pos F) {J} (hJ : J ∈ AST.ivs F) :
    bagF n L pos cL cR F J ⊆ AST.ordUnits L pos cL cR := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hJ
  rw [bagF_iv hf hv]
  exact Finset.filter_subset _ _

theorem pack_mono {t} {D : Finset (Finset (Fin t))} {A A' : Finset (Fin t)} (h : A ⊆ A') :
    pack D A ⊆ pack D A' := by
  intro U hU
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hU
  exact Finset.mem_filter.mpr ⟨h1,h2.trans h⟩

theorem facet_deco (ho : AST.OpenA n L pos) (hp : F ∈ AST.piece n L pos cL cR gX gY) :
    Decoration (n / 2) (AST.ivs F) (AST.labels L pos cL cR) (AST.adj n L pos cL cR)
      (bagF n L pos cL cR F) where
  valid := (tree_intervals (pieceFace hp)).1
  lam := (tree_intervals (pieceFace hp)).2
  top := bagF_root
  mon := by
    intro J K hJ hK hJK
    have hf := pieceFace hp
    rcases Finset.mem_insert.mp hK with rfl|hK'
    · rw [bagF_root]
      exact bagF_sub J
    rcases Finset.mem_insert.mp hJ with rfl|hJ'
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hK'
      have vv := (hf.1 v hv).1
      exfalso
      obtain ⟨h1,h2⟩ := hJK
      change AST.lo v ≤ 0 at h1
      change n / 2 + 1 ≤ AST.hi v at h2
      exact vv.2.2 ⟨by omega, by have := vv.2.1; omega⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hK'
    rw [bagF_iv hf hu, bagF_iv hf hv]
    exact pack_mono (prim_sub hf hu hv hJK)
  sep := by
    intro J K hJ hK hap
    have hf := pieceFace hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hK
    rw [bagF_iv hf hu, bagF_iv hf hv]
    have hne : u ≠ v := by
      rintro rfl
      exact not_apart_self (hf.1 u hu).1.1.le hap
    have dj := (hf.2 u hu v hv hne).2.2.1 hap
    apply Finset.disjoint_left.mpr
    intro U h1 h2
    obtain ⟨x,hx⟩ := (ord_family cL cR).ne U (Finset.mem_filter.mp h1).1
    exact Finset.disjoint_left.mp dj ((Finset.mem_filter.mp h1).2 hx) ((Finset.mem_filter.mp h2).2 hx)
  mass := by
    intro I hI
    have hf := pieceFace hp
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rw [bagF_root, root_weight cL cR ho]
      simp [width, root]
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
    rw [bagF_iv hf hv]
    obtain ⟨prof,cyc⟩ := vertex_profile hp hv
    apply (WEIGHT cL cR prof (hf.1 v hv).1).mpr
    rw [cyc]
    exact (hf.1 v hv).2.1

theorem facet_nodes_card (pc : AST.PieceCover) (ho : AST.OpenA n L pos)
    (hF : AST.IsPieceFacet n L pos cL cR gX gY F) :
    (nodes (n / 2) (AST.ivs F)).card = (AST.labels L pos cL cR).card := by
  have hf := pieceFace hF.1
  show (insert (root (n / 2)) (AST.ivs F)).card = _
  rw [Finset.card_insert_of_notMem (root_notin hf), AST.ivs, Finset.card_image_of_injOn (iv_inj hf),
    FACETCARD pc ho hF, labels_card cL cR ho]

theorem cycles_bag_iv (hp : F ∈ AST.piece n L pos cL cR gX gY) {v} (hv : v ∈ F) :
    cycles (bagF n L pos cL cR F (AST.lo v, AST.hi v)) = AST.prim v := by
  rw [bagF_iv (pieceFace hp) hv]
  exact (vertex_profile hp hv).2

theorem resid_cycles (ho : AST.OpenA n L pos) (hp : F ∈ AST.piece n L pos cL cR gX gY)
    {I} (hI : I ∈ nodes (n / 2) (AST.ivs F)) :
    AST.resid F I = cycles (remBag (AST.ivs F) (bagF n L pos cL cR F) I) := by
  have hf := pieceFace hp
  rw [cycles_rem (labels_family cL cR) (bagF_sub I) (fun J _ => bagF_sub J)]
  unfold AST.resid
  congr 1
  · dsimp only
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rw [if_pos rfl, bagF_root]
      exact ((LABELS cL cR ho).2.1).symm
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
      rw [if_neg (iv_nonroot hf hv), cycles_bag_iv hp hv]
      exact primAt_eq hf hv
  · ext x
    constructor
    · intro hx
      obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hv,hin⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_biUnion.mpr ⟨(AST.lo v, AST.hi v),
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hin⟩, ?_⟩
      show x ∈ cycles (bagF n L pos cL cR F (AST.lo v, AST.hi v))
      rw [cycles_bag_iv hp hv]; exact hx
    · intro hx
      obtain ⟨J,hJ,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hJ,hin⟩ := Finset.mem_filter.mp hJ
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hJ
      change x ∈ cycles (bagF n L pos cL cR F (AST.lo v, AST.hi v)) at hx
      rw [cycles_bag_iv hp hv] at hx
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv,hin⟩, hx⟩

theorem resid_sub_prim (hf : AST.IsAllocFace n L pos F) {v} (hv : v ∈ F) :
    AST.resid F (AST.lo v, AST.hi v) ⊆ AST.prim v := by
  rw [resid_at hf hv]
  exact Finset.sdiff_subset

theorem FACET_TREE (pc : AST.PieceCover) (ho : AST.OpenA n L pos)
    (hF : AST.IsPieceFacet n L pos cL cR gX gY F) :
    AST.IsWTree n L pos cL cR (AST.ivs F) (AST.resid F) := by
  have hp := hF.1
  have hf := pieceFace hp
  have d := facet_deco (cL := cL) (cR := cR) ho hp
  obtain ⟨tag, hbij, hrem, hkids⟩ := d.ONELABEL (facet_nodes_card pc ho hF)
  have hres : ∀ I ∈ nodes (n / 2) (AST.ivs F), AST.resid F I = tag I := by
    intro I hI
    rw [resid_cycles ho hp hI, hrem I hI]
    simp [cycles]
  have hin : ∀ I ∈ nodes (n / 2) (AST.ivs F), tag I ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I :=
    fun I hI => (hrem I hI) ▸ Finset.mem_singleton_self _
  have uL : units cL ⊆ AST.ordUnits L pos cL cR := Finset.subset_union_left.trans Finset.subset_union_left
  have uR : units cR ⊆ AST.ordUnits L pos cL cR := Finset.subset_union_right.trans Finset.subset_union_left
  have memL : ∀ i, AST.unitOf cL i ∈ units cL := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have memR : ∀ i, AST.unitOf cR i ∈ units cR := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have leftv : ∀ v ∈ F, ∀ j, AST.unitOf cL j ⊆ AST.prim v → AST.lo v = 0 := by
    intro v hv j hs
    by_contra h
    obtain ⟨C,hC⟩ := unit_ne cL j
    exact Finset.disjoint_left.mp ((vertex_physical hp hv).1.2 h) (hs hC) (unit_sub_side cL j hC)
  have rightv : ∀ v ∈ F, ∀ j, AST.unitOf cR j ⊆ AST.prim v → AST.hi v = n / 2 + 1 := by
    intro v hv j hs
    by_contra h
    obtain ⟨C,hC⟩ := unit_ne cR j
    exact Finset.disjoint_left.mp ((vertex_physical hp hv).2.1.2 h) (hs hC) (unit_sub_side cR j hC)

  have inBagL : ∀ J ∈ nodes (n / 2) (AST.ivs F), ∀ i j, i ≤ j → AST.unitOf cL j ⊆ cycles (bagF n L pos cL cR F J) →
      AST.unitOf cL i ∈ bagF n L pos cL cR F J := by
    intro J hJ i j hij hs
    rcases Finset.mem_insert.mp hJ with rfl|hJ'
    · rw [bagF_root]; exact ord_labels cL cR (uL (memL i))
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ'
    rw [cycles_bag_iv hp hu] at hs
    rw [bagF_iv hf hu]
    obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).1 uL).1 (leftv u hu j hs)
    have hj : AST.unitOf cL j ∈ pack (AST.ordUnits L pos cL cR) (AST.prim u) :=
      Finset.mem_filter.mpr ⟨uL (memL j), hs⟩
    exact (hk i).mpr (hij.trans ((hk j).mp hj))
  have inBagR : ∀ J ∈ nodes (n / 2) (AST.ivs F), ∀ i j, i ≤ j → AST.unitOf cR j ⊆ cycles (bagF n L pos cL cR F J) →
      AST.unitOf cR i ∈ bagF n L pos cL cR F J := by
    intro J hJ i j hij hs
    rcases Finset.mem_insert.mp hJ with rfl|hJ'
    · rw [bagF_root]; exact ord_labels cL cR (uR (memR i))
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ'
    rw [cycles_bag_iv hp hu] at hs
    rw [bagF_iv hf hu]
    obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).2.1 uR).1 (rightv u hu j hs)
    have hj : AST.unitOf cR j ∈ pack (AST.ordUnits L pos cL cR) (AST.prim u) :=
      Finset.mem_filter.mpr ⟨uR (memR j), hs⟩
    exact (hk i).mpr (hij.trans ((hk j).mp hj))
  -- the residual sits inside the bag's cycles
  have residBag : ∀ I ∈ nodes (n / 2) (AST.ivs F), AST.resid F I ⊆ cycles (bagF n L pos cL cR F I) := by
    intro I hI
    rw [resid_cycles ho hp hI]
    intro x hx
    obtain ⟨U,hU,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨U,(Finset.mem_sdiff.mp hU).1,hx⟩
  have firstLe : ∀ {S : Finset (Fin t)} (z k : Idx S), z.val = 0 → z ≤ k := by
    intro S z k hz
    rw [Fin.le_def]; omega
  refine ⟨(tree_intervals hf).1, (tree_intervals hf).2, hbij.congr (fun I hI => (hres I hI).symm),
    fun I hI => by rw [hres I hI]; exact hkids I hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro j I hI hlab
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rfl
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
    exact leftv v hv j (hlab ▸ resid_sub_prim hf hv)
  ·
    intro i j hij I hI J hJ hIl hJl
    have hx : AST.unitOf cL i ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [← hIl, hres I hI]; exact hin I hI
    have hb : AST.unitOf cL i ∈ bagF n L pos cL cR F J :=
      inBagL J hJ i j hij.le (hJl ▸ residBag J hJ)
    have hincl := (d.locate hJ hI hx).mp hb
    have hne : I ≠ J := by
      rintro rfl
      exact (ne_of_lt hij) (units_inj cL (hIl.symm.trans hJl))
    exact ⟨hne, hincl.1, hincl.2⟩
  ·
    intro j I hI hlab
    rcases Finset.mem_insert.mp hI with rfl|hI'
    · rfl
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hI'
    exact rightv v hv j (hlab ▸ resid_sub_prim hf hv)
  ·
    intro i j hij I hI J hJ hIl hJl
    have hx : AST.unitOf cR i ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [← hIl, hres I hI]; exact hin I hI
    have hb : AST.unitOf cR i ∈ bagF n L pos cL cR F J :=
      inBagR J hJ i j hij.le (hJl ▸ residBag J hJ)
    have hincl := (d.locate hJ hI hx).mp hb
    have hne : I ≠ J := by
      rintro rfl
      exact (ne_of_lt hij) (units_inj cR (hIl.symm.trans hJl))
    exact ⟨hne, hincl.1, hincl.2⟩
  ·
    intro I hI hfirst J hJ hJI h0
    obtain ⟨z,hz,hzI⟩ := hfirst
    have hJn : J ∈ nodes (n / 2) (AST.ivs F) := Finset.mem_insert_of_mem hJ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    have hx : AST.unitOf cL z ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [hzI, hres I hI]; exact hin I hI
    have hb : AST.unitOf cL z ∈ bagF n L pos cL cR F (AST.lo u, AST.hi u) := by
      rw [bagF_iv hf hu]
      obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).1 uL).1 h0
      exact (hk z).mpr (firstLe z k hz)
    have hincl := (d.locate hJn hI hx).mp hb
    exact hJI.1 (incl_antisymm ⟨hJI.2.1, hJI.2.2⟩ hincl)
  ·
    intro h0 J hJ hJ0
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨j,_⟩ := (vertex_physical hp hu).1.1 hJ0
    have := j.isLt
    omega
  ·
    intro I hI hfirst J hJ hJI h0
    obtain ⟨z,hz,hzI⟩ := hfirst
    have hJn : J ∈ nodes (n / 2) (AST.ivs F) := Finset.mem_insert_of_mem hJ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    have hx : AST.unitOf cR z ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) I := by
      rw [hzI, hres I hI]; exact hin I hI
    have hb : AST.unitOf cR z ∈ bagF n L pos cL cR F (AST.lo u, AST.hi u) := by
      rw [bagF_iv hf hu]
      obtain ⟨k,hk⟩ := (phys_side (vertex_physical hp hu).2.1 uR).1 h0
      exact (hk z).mpr (firstLe z k hz)
    have hincl := (d.locate hJn hI hx).mp hb
    exact hJI.1 (incl_antisymm ⟨hJI.2.1, hJI.2.2⟩ hincl)
  ·
    intro h0 J hJ hJ0
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨j,_⟩ := (vertex_physical hp hu).2.1.1 hJ0
    have := j.isLt
    omega
  ·
    intro hN
    have hroot : root (n / 2) ∈ nodes (n / 2) (AST.ivs F) := Finset.mem_insert_self _ _
    have hg : AST.guard L pos cL cR ∈ remBag (AST.ivs F) (bagF n L pos cL cR F) (root (n / 2)) := by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [bagF_root]; unfold AST.labels; rw [if_neg hN]; exact Finset.mem_insert_self _ _
      · intro h
        obtain ⟨J,hJ,hg⟩ := Finset.mem_biUnion.mp h
        exact guard_fresh cL cR (bagF_ord hf (Finset.mem_filter.mp hJ).1 hg)
    rw [hrem _ hroot] at hg
    exact (hres _ hroot).trans (Finset.mem_singleton.mp hg).symm
end FacetTree

section Surj
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {Fm : Finset Node} {lab : Node → Finset (Fin t)}

noncomputable def subU {t : ℕ} (m : ℕ) (Fm : Finset Node) (lab : Node → Finset (Fin t)) (I : Node) :
    Finset (Fin t) :=
  ((nodes m Fm).filter (fun K => incl K I)).biUnion lab

noncomputable def Hs {t : ℕ} (m : ℕ) (Fm : Finset Node) (lab : Node → Finset (Fin t)) (I : Node) :
    Finset (Finset (Fin t)) :=
  ((nodes m Fm).filter (fun K => incl K I)).image lab

noncomputable def topOf {t : ℕ} {S : Finset (Fin t)} (c : AST.MaxChainOn S) : Fin t → Option Bool :=
  if h : 0 < (S.card + 1) / 2 then c.mem ⟨(S.card + 1) / 2 - 1, by omega⟩ else fun _ => none

def toF (m x : ℕ) : Fin (m + 2) := ⟨min x (m + 1), by omega⟩

noncomputable def mkV (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool)
    (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    (gX gY : Fin t → Bool) (Fm : Finset Node) (lab : Node → Finset (Fin t)) (I : Node) : AST.AV t (n / 2) :=
  (toF (n / 2) I.1, toF (n / 2) I.2, subU (n / 2) Fm lab I,
    fun C => if C ∈ subU (n / 2) Fm lab I ∧ I.2 ≠ n / 2 + 1 then
      (if C ∈ AST.setP L pos then topOf cL C else some (gX C)) else none,
    fun C => if C ∈ subU (n / 2) Fm lab I ∧ I.1 ≠ 0 then
      (if C ∈ AST.setM L pos then topOf cR C else some (gY C)) else none)

theorem lo_mkV {I : Node} (h : I.1 ≤ n / 2 + 1) : AST.lo (mkV n L pos cL cR gX gY Fm lab I) = I.1 := by
  show min I.1 (n / 2 + 1) = I.1
  omega

theorem hi_mkV {I : Node} (h : I.2 ≤ n / 2 + 1) : AST.hi (mkV n L pos cL cR gX gY Fm lab I) = I.2 := by
  show min I.2 (n / 2 + 1) = I.2
  omega

theorem prim_mkV {I : Node} : AST.prim (mkV n L pos cL cR gX gY Fm lab I) = subU (n / 2) Fm lab I := rfl

theorem fX_mkV {I : Node} {C} : AST.fX (mkV n L pos cL cR gX gY Fm lab I) C =
    if C ∈ subU (n / 2) Fm lab I ∧ I.2 ≠ n / 2 + 1 then
      (if C ∈ AST.setP L pos then topOf cL C else some (gX C)) else none := rfl

theorem fY_mkV {I : Node} {C} : AST.fY (mkV n L pos cL cR gX gY Fm lab I) C =
    if C ∈ subU (n / 2) Fm lab I ∧ I.1 ≠ 0 then
      (if C ∈ AST.setM L pos then topOf cR C else some (gY C)) else none := rfl

theorem mem_subU {m : ℕ} {Fm : Finset Node} {lab : Node → Finset (Fin t)} {I : Node} {x : Fin t} :
    x ∈ subU m Fm lab I ↔ ∃ K ∈ nodes m Fm, incl K I ∧ x ∈ lab K := by
  unfold subU
  constructor
  · intro h
    obtain ⟨K,hK,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hK,hi⟩ := Finset.mem_filter.mp hK
    exact ⟨K,hK,hi,hx⟩
  · rintro ⟨K,hK,hi,hx⟩
    exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hK,hi⟩, hx⟩

theorem mem_Hs {m : ℕ} {Fm : Finset Node} {lab : Node → Finset (Fin t)} {I : Node} {U : Finset (Fin t)} :
    U ∈ Hs m Fm lab I ↔ ∃ K ∈ nodes m Fm, incl K I ∧ lab K = U := by
  unfold Hs
  constructor
  · intro h
    obtain ⟨K,hK,e⟩ := Finset.mem_image.mp h
    obtain ⟨hK,hi⟩ := Finset.mem_filter.mp hK
    exact ⟨K,hK,hi,e⟩
  · rintro ⟨K,hK,hi,e⟩
    exact Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨hK,hi⟩, e⟩

theorem cycles_Hs {m : ℕ} {Fm : Finset Node} {lab : Node → Finset (Fin t)} {I : Node} :
    cycles (Hs m Fm lab I) = subU m Fm lab I := by
  ext x
  rw [mem_subU]
  constructor
  · intro h
    obtain ⟨U,hU,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨K,hK,hi,rfl⟩ := mem_Hs.mp hU
    exact ⟨K,hK,hi,hx⟩
  · rintro ⟨K,hK,hi,hx⟩
    exact Finset.mem_biUnion.mpr ⟨lab K, mem_Hs.mpr ⟨K,hK,hi,rfl⟩, hx⟩

theorem W_frame (hW : AST.IsWTree n L pos cL cR Fm lab) : Frame (n / 2) Fm := ⟨hW.1, hW.2.1⟩

theorem W_bij (hW : AST.IsWTree n L pos cL cR Fm lab) :
    Set.BijOn lab ↑(nodes (n / 2) Fm) ↑(AST.labels L pos cL cR) := hW.2.2.1

theorem W_uniq (hW : AST.IsWTree n L pos cL cR Fm lab) {K K' : Node} {x : Fin t}
    (hK : K ∈ nodes (n / 2) Fm) (hK' : K' ∈ nodes (n / 2) Fm) (h : x ∈ lab K) (h' : x ∈ lab K') :
    K = K' := by
  by_contra hne
  have hl : lab K ≠ lab K' := fun e =>
    hne ((W_bij hW).2.1 (Finset.mem_coe.mpr hK) (Finset.mem_coe.mpr hK') e)
  exact Finset.disjoint_left.mp ((labels_family cL cR).sep ((W_bij hW).1 (Finset.mem_coe.mpr hK))
    ((W_bij hW).1 (Finset.mem_coe.mpr hK')) hl) h h'

theorem W_cover (hW : AST.IsWTree n L pos cL cR Fm lab) (ho : AST.OpenA n L pos) (x : Fin t) :
    ∃ K ∈ nodes (n / 2) Fm, x ∈ lab K := by
  have hx : x ∈ (AST.labels L pos cL cR).biUnion id := by
    rw [(LABELS cL cR ho).2.1]; exact Finset.mem_univ x
  obtain ⟨U,hU,hxU⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨K,hK,e⟩ := (W_bij hW).2.2 (Finset.mem_coe.mpr hU)
  exact ⟨K, Finset.mem_coe.mp hK, e ▸ hxU⟩

theorem W_node (hW : AST.IsWTree n L pos cL cR Fm lab) {U : Finset (Fin t)}
    (hU : U ∈ AST.labels L pos cL cR) : ∃ K ∈ nodes (n / 2) Fm, lab K = U := by
  obtain ⟨K,hK,e⟩ := (W_bij hW).2.2 (Finset.mem_coe.mpr hU)
  exact ⟨K, Finset.mem_coe.mp hK, e⟩

theorem W_owner (hW : AST.IsWTree n L pos cL cR Fm lab) {K I : Node} {x : Fin t}
    (hK : K ∈ nodes (n / 2) Fm) (hx : x ∈ lab K) : x ∈ subU (n / 2) Fm lab I ↔ incl K I := by
  rw [mem_subU]
  constructor
  · rintro ⟨K',hK',hi,hx'⟩
    rwa [W_uniq hW hK hK' hx hx']
  · intro hi
    exact ⟨K,hK,hi,hx⟩

theorem W_labH (hW : AST.IsWTree n L pos cL cR Fm lab) {K I : Node} (hK : K ∈ nodes (n / 2) Fm) :
    lab K ∈ Hs (n / 2) Fm lab I ↔ incl K I := by
  rw [mem_Hs]
  constructor
  · rintro ⟨K',hK',hi,e⟩
    rwa [(W_bij hW).2.1 (Finset.mem_coe.mpr hK') (Finset.mem_coe.mpr hK) e] at hi
  · intro hi
    exact ⟨K,hK,hi,rfl⟩

theorem W_root_not_incl (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    ¬ incl (root (n / 2)) I := by
  intro h
  have v := hW.1 I hI
  obtain ⟨h1,h2⟩ := h
  change I.1 ≤ 0 at h1
  change n / 2 + 1 ≤ I.2 at h2
  exact v.2.2 ⟨by omega, by have := v.2.1; omega⟩

theorem W_mass (hW : AST.IsWTree n L pos cL cR Fm lab) (I : Node) (hI : I ∈ nodes (n / 2) Fm) :
    ∑ K ∈ (nodes (n / 2) Fm).filter (fun K => incl K I), AST.adj n L pos cL cR (lab K) = width I := by
  have f := W_frame hW
  generalize hw : width I = w
  induction w using Nat.strong_induction_on generalizing I with
  | h w ih =>
  have mon : ∀ {J K : Node}, J ∈ nodes (n / 2) Fm → K ∈ nodes (n / 2) Fm → incl J K →
      (nodes (n / 2) Fm).filter (fun X => incl X J) ⊆ (nodes (n / 2) Fm).filter (fun X => incl X K) := by
    intro J K _ _ h X hX
    obtain ⟨hX,hXJ⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨hX, incl_trans hXJ h⟩
  have sep : ∀ {J K : Node}, J ∈ Fm → K ∈ Fm → apart J K →
      Disjoint ((nodes (n / 2) Fm).filter (fun X => incl X J)) ((nodes (n / 2) Fm).filter (fun X => incl X K)) := by
    intro J K _ _ h
    apply Finset.disjoint_left.mpr
    intro X h1 h2
    obtain ⟨hX,hXJ⟩ := Finset.mem_filter.mp h1
    obtain ⟨_,hXK⟩ := Finset.mem_filter.mp h2
    exact not_apart_self (f.positive hX).le (apart_incl h hXJ hXK)
  have split := f.bag_split (b := fun K => (nodes (n / 2) Fm).filter (fun X => incl X K)) mon sep
    (fun K => AST.adj n L pos cL cR (lab K)) hI
  have rem : remBag Fm (fun K => (nodes (n / 2) Fm).filter (fun X => incl X K)) I = {I} := by
    ext X
    simp only [Finset.mem_singleton]
    constructor
    · intro hX
      obtain ⟨hXb, hXn⟩ := Finset.mem_sdiff.mp hX
      obtain ⟨hX, hXI⟩ := Finset.mem_filter.mp hXb
      by_contra hne
      have hXF : X ∈ Fm := by
        rcases Finset.mem_insert.mp hX with rfl|h
        · exact absurd (incl_antisymm hXI (f.root_incl hI)) hne
        · exact h
      exact hXn (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hXF, hne, hXI.1, hXI.2⟩,
        Finset.mem_filter.mpr ⟨hX, incl_refl X⟩⟩)
    · rintro rfl
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hI, incl_refl _⟩, ?_⟩
      intro h
      obtain ⟨J,hJ,hIJ⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_,hJI⟩ := Finset.mem_filter.mp hJ
      obtain ⟨_,hIJ⟩ := Finset.mem_filter.mp hIJ
      exact hJI.1 (incl_antisymm ⟨hJI.2.1, hJI.2.2⟩ hIJ)
  rw [rem, Finset.sum_singleton] at split
  have hc : ∑ K ∈ child Fm I, ∑ x ∈ (nodes (n / 2) Fm).filter (fun X => incl X K),
      AST.adj n L pos cL cR (lab x) = ∑ K ∈ child Fm I, width K := by
    apply Finset.sum_congr rfl
    intro K hK
    obtain ⟨hKF, hKI, _⟩ := Finset.mem_filter.mp hK
    exact ih (width K) (hw ▸ inside_width hKI (f.valid K hKF).1) K (Finset.mem_insert_of_mem hKF) rfl
  have hk : AST.kids Fm I = AST.adj n L pos cL cR (lab I) + 1 := hW.2.2.2.1 I hI
  have hs := f.width_split hI
  rw [hc] at split
  omega

theorem W_Hsum (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ nodes (n / 2) Fm) :
    ∑ U ∈ Hs (n / 2) Fm lab I, AST.adj n L pos cL cR U = width I := by
  unfold Hs
  rw [Finset.sum_image]
  · exact W_mass hW I hI
  · intro x hx y hy e
    exact (W_bij hW).2.1 (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) e

theorem W_sideL (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    Side cL (Hs (n / 2) Fm lab I) (I.1 = 0) := by
  obtain ⟨hv, hlam, hbij, hkids, hl1, hl2, hr1, hr2, hlf, hlp, hrf, hrp, hg⟩ := hW
  have hW' : AST.IsWTree n L pos cL cR Fm lab :=
    ⟨hv, hlam, hbij, hkids, hl1, hl2, hr1, hr2, hlf, hlp, hrf, hrp, hg⟩
  have uL : units cL ⊆ AST.labels L pos cL cR :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (ord_labels cL cR)
  have memL : ∀ i, AST.unitOf cL i ∈ AST.labels L pos cL cR :=
    fun i => uL (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  constructor
  · intro h0
    have hP : 0 < ((AST.setP L pos).card + 1) / 2 := by
      by_contra hz
      exact hlp (by omega) I hI h0
    let z : Idx (AST.setP L pos) := ⟨0, hP⟩
    obtain ⟨K0, hK0, e0⟩ := W_node hW' (memL z)
    have hK01 : K0.1 = 0 := hl1 z K0 hK0 e0
    have inc : incl K0 I := by
      rcases (W_frame hW').laminar hK0 (Finset.mem_insert_of_mem hI) with ap|h|h
      · exfalso
        rcases ap with a|a <;> omega
      · by_cases e : I = K0
        · rw [e]; exact incl_refl _
        · exact absurd h0 (hlf K0 hK0 ⟨z, rfl, e0.symm⟩ I hI ⟨e, h.1, h.2⟩)
      · exact h
    let S := (Finset.univ : Finset (Idx (AST.setP L pos))).filter
      (fun i => AST.unitOf cL i ∈ Hs (n / 2) Fm lab I)
    have hz : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← e0]; exact (W_labH hW' hK0).mpr inc⟩
    have hj := S.max'_mem ⟨z, hz⟩
    refine ⟨S.max' ⟨z, hz⟩, fun i => ⟨fun hi => S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun hle => ?_⟩⟩
    have hjH := (Finset.mem_filter.mp hj).2
    rcases lt_or_eq_of_le hle with hlt|heq
    · obtain ⟨Kj, hKj, ej⟩ := W_node hW' (memL (S.max' ⟨z, hz⟩))
      obtain ⟨Ki, hKi, ei⟩ := W_node hW' (memL i)
      have hin := hl2 i _ hlt Ki hKi Kj hKj ei ej
      have incj : incl Kj I := (W_labH hW' hKj).mp (by rw [ej]; exact hjH)
      rw [← ei]
      exact (W_labH hW' hKi).mpr (incl_trans ⟨hin.2.1, hin.2.2⟩ incj)
    · rw [heq]; exact hjH
  · intro h0 i hi
    obtain ⟨Ki, hKi, ei⟩ := W_node hW' (memL i)
    have h1 := hl1 i Ki hKi ei
    have inc := (W_labH hW' hKi).mp (by rw [ei]; exact hi)
    exact h0 (by have := inc.1; omega)

theorem W_sideR (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    Side cR (Hs (n / 2) Fm lab I) (I.2 = n / 2 + 1) := by
  obtain ⟨hv, hlam, hbij, hkids, hl1, hl2, hr1, hr2, hlf, hlp, hrf, hrp, hg⟩ := hW
  have hW' : AST.IsWTree n L pos cL cR Fm lab :=
    ⟨hv, hlam, hbij, hkids, hl1, hl2, hr1, hr2, hlf, hlp, hrf, hrp, hg⟩
  have uR : units cR ⊆ AST.labels L pos cL cR :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (ord_labels cL cR)
  have memR : ∀ i, AST.unitOf cR i ∈ AST.labels L pos cL cR :=
    fun i => uR (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have vI := hv I hI
  constructor
  · intro h0
    have hP : 0 < ((AST.setM L pos).card + 1) / 2 := by
      by_contra hz
      exact hrp (by omega) I hI h0
    let z : Idx (AST.setM L pos) := ⟨0, hP⟩
    obtain ⟨K0, hK0, e0⟩ := W_node hW' (memR z)
    have hK01 : K0.2 = n / 2 + 1 := hr1 z K0 hK0 e0
    have pK := (W_frame hW').positive hK0
    have inc : incl K0 I := by
      rcases (W_frame hW').laminar hK0 (Finset.mem_insert_of_mem hI) with ap|h|h
      · exfalso
        have := vI.1
        rcases ap with a|a <;> omega
      · by_cases e : I = K0
        · rw [e]; exact incl_refl _
        · exact absurd h0 (hrf K0 hK0 ⟨z, rfl, e0.symm⟩ I hI ⟨e, h.1, h.2⟩)
      · exact h
    let S := (Finset.univ : Finset (Idx (AST.setM L pos))).filter
      (fun i => AST.unitOf cR i ∈ Hs (n / 2) Fm lab I)
    have hz : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← e0]; exact (W_labH hW' hK0).mpr inc⟩
    have hj := S.max'_mem ⟨z, hz⟩
    refine ⟨S.max' ⟨z, hz⟩, fun i => ⟨fun hi => S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun hle => ?_⟩⟩
    have hjH := (Finset.mem_filter.mp hj).2
    rcases lt_or_eq_of_le hle with hlt|heq
    · obtain ⟨Kj, hKj, ej⟩ := W_node hW' (memR (S.max' ⟨z, hz⟩))
      obtain ⟨Ki, hKi, ei⟩ := W_node hW' (memR i)
      have hin := hr2 i _ hlt Ki hKi Kj hKj ei ej
      have incj : incl Kj I := (W_labH hW' hKj).mp (by rw [ej]; exact hjH)
      rw [← ei]
      exact (W_labH hW' hKi).mpr (incl_trans ⟨hin.2.1, hin.2.2⟩ incj)
    · rw [heq]; exact hjH
  · intro h0 i hi
    obtain ⟨Ki, hKi, ei⟩ := W_node hW' (memR i)
    have h1 := hr1 i Ki hKi ei
    have inc := (W_labH hW' hKi).mp (by rw [ei]; exact hi)
    exact h0 (by have := inc.2; have := vI.2.1; omega)

theorem W_ord (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    Hs (n / 2) Fm lab I ⊆ AST.ordUnits L pos cL cR := by
  intro U hU
  obtain ⟨K, hK, hKI, rfl⟩ := mem_Hs.mp hU
  have hl := Finset.mem_coe.mp ((W_bij hW).1 (Finset.mem_coe.mpr hK))
  unfold AST.labels at hl
  split_ifs at hl with hN
  · exact hl
  · rcases Finset.mem_insert.mp hl with e|h
    · exfalso
      have hroot : lab (0, n / 2 + 1) = AST.guard L pos cL cR := hW.2.2.2.2.2.2.2.2.2.2.2.2 hN
      have hKr := (W_bij hW).2.1 (Finset.mem_coe.mpr hK)
        (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) (e.trans hroot.symm)
      rw [hKr] at hKI
      exact W_root_not_incl hW hI hKI
    · exact h

theorem W_weight (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    AST.wt L (subU (n / 2) Fm lab I) = AST.cap (n / 2) I.1 I.2 := by
  have prof : Profile n cL cR I (Hs (n / 2) Fm lab I) := ⟨W_ord hW hI, W_sideL hW hI, W_sideR hW hI⟩
  rw [← cycles_Hs]
  exact (WEIGHT cL cR prof (hW.1 I hI)).mp (W_Hsum hW (Finset.mem_insert_of_mem hI))

theorem W_cls (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) {x : Fin t}
    (hx : x ∈ subU (n / 2) Fm lab I) :
    (∃ i, x ∈ AST.unitOf cL i ∧ AST.unitOf cL i ∈ Hs (n / 2) Fm lab I ∧ I.1 = 0) ∨
    (∃ i, x ∈ AST.unitOf cR i ∧ AST.unitOf cR i ∈ Hs (n / 2) Fm lab I ∧ I.2 = n / 2 + 1) ∨
    x ∈ AST.setE L pos := by
  rw [← cycles_Hs] at hx
  obtain ⟨U, hU, hxU⟩ := Finset.mem_biUnion.mp hx
  rcases (ord_cases cL cR).mp (W_ord hW hI hU) with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨C, hC, rfl⟩
  · left
    refine ⟨i, hxU, hU, ?_⟩
    by_contra h
    exact (W_sideL hW hI).2 h i hU
  · right; left
    refine ⟨i, hxU, hU, ?_⟩
    by_contra h
    exact (W_sideR hW hI).2 h i hU
  · right; right
    rw [Finset.mem_singleton.mp hxU]; exact hC

theorem topOf_unit {t : ℕ} {S : Finset (Fin t)} (c : AST.MaxChainOn S) (i : Idx S) {C : Fin t}
    (h : C ∈ AST.dom (c.mem i)) : topOf c C = c.mem i C := by
  have hp : 0 < (S.card + 1) / 2 := by have := i.isLt; omega
  unfold topOf
  rw [dif_pos hp]
  refine c.mono i _ ?_ C (Finset.mem_filter.mp h).2
  rw [Fin.le_def]
  show i.val ≤ (S.card + 1) / 2 - 1
  have := i.isLt
  omega

end Surj

section Surj2
variable {n t : ℕ} {L : Fin t → ℕ} {pos : Fin t → Bool}
  {cL : AST.MaxChainOn (AST.setP L pos)} {cR : AST.MaxChainOn (AST.setM L pos)}
  {gX gY : Fin t → Bool} {Fm : Finset Node} {lab : Node → Finset (Fin t)}

theorem W_lo (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    AST.lo (mkV n L pos cL cR gX gY Fm lab I) = I.1 :=
  lo_mkV (by have := (hW.1 I hI).1; have := (hW.1 I hI).2.1; omega)

theorem W_hi (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    AST.hi (mkV n L pos cL cR gX gY Fm lab I) = I.2 :=
  hi_mkV (hW.1 I hI).2.1

theorem W_domX (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) (h2 : I.2 ≠ n / 2 + 1) :
    AST.dom (AST.fX (mkV n L pos cL cR gX gY Fm lab I)) = subU (n / 2) Fm lab I := by
  obtain ⟨pm, pe, _⟩ := kinds_disjoint (L := L) (pos := pos)
  ext C
  simp only [AST.dom, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [fX_mkV]
  by_cases hC : C ∈ subU (n / 2) Fm lab I
  · rw [if_pos ⟨hC, h2⟩]
    refine ⟨fun _ => hC, fun _ => ?_⟩
    split_ifs with hP
    · rcases W_cls hW hI hC with ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | hE
      · rw [topOf_unit cL i (unit_sub cL i hi)]
        exact (Finset.mem_filter.mp (unit_sub cL i hi)).2
      · exact absurd (unit_sub_side cR i hi) (Finset.disjoint_left.mp pm hP)
      · exact absurd hE (Finset.disjoint_left.mp pe (Finset.mem_union_left _ hP))
    · exact Option.some_ne_none _
  · rw [if_neg (fun h => hC h.1)]
    exact ⟨fun h => absurd rfl h, fun h => absurd h hC⟩

theorem W_domY (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) (h1 : I.1 ≠ 0) :
    AST.dom (AST.fY (mkV n L pos cL cR gX gY Fm lab I)) = subU (n / 2) Fm lab I := by
  obtain ⟨pm, pe, _⟩ := kinds_disjoint (L := L) (pos := pos)
  ext C
  simp only [AST.dom, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [fY_mkV]
  by_cases hC : C ∈ subU (n / 2) Fm lab I
  · rw [if_pos ⟨hC, h1⟩]
    refine ⟨fun _ => hC, fun _ => ?_⟩
    split_ifs with hM
    · rcases W_cls hW hI hC with ⟨i, hi, _, _⟩ | ⟨i, hi, _, _⟩ | hE
      · exact absurd hM (Finset.disjoint_left.mp pm (unit_sub_side cL i hi))
      · rw [topOf_unit cR i (unit_sub cR i hi)]
        exact (Finset.mem_filter.mp (unit_sub cR i hi)).2
      · exact absurd hE (Finset.disjoint_left.mp pe (Finset.mem_union_right _ hM))
    · exact Option.some_ne_none _
  · rw [if_neg (fun h => hC h.1)]
    exact ⟨fun h => absurd rfl h, fun h => absurd h hC⟩

theorem W_domX0 {I : Node} (h2 : I.2 = n / 2 + 1) :
    AST.dom (AST.fX (mkV n L pos cL cR gX gY Fm lab I)) = ∅ := by
  ext C
  simp only [AST.dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
  rw [fX_mkV, if_neg (fun h => h.2 h2)]

theorem W_domY0 {I : Node} (h1 : I.1 = 0) :
    AST.dom (AST.fY (mkV n L pos cL cR gX gY Fm lab I)) = ∅ := by
  ext C
  simp only [AST.dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
  rw [fY_mkV, if_neg (fun h => h.2 h1)]

theorem tot_split (ho : AST.OpenA n L pos) (S : Finset (Fin t)) :
    AST.wt L S + AST.wt L (Finset.univ \ S) = n := by
  rw [← ho.1.2.2.2.1]
  unfold AST.wt
  rw [add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ S)

theorem one_out (ho : AST.OpenA n L pos) {S : Finset (Fin t)} (hc : AST.wt L (Finset.univ \ S) = 1)
    {C : Fin t} (hC : C ∈ Finset.univ \ S) : (∀ D ∈ Finset.univ \ S, D = C) ∧ L C = 1 := by
  have pos' : ∀ D, 0 < L D := ho.1.1
  constructor
  · intro D hD
    by_contra hne
    have hp := Finset.sum_pair (f := L) hne
    have : L D + L C ≤ AST.wt L (Finset.univ \ S) := by
      unfold AST.wt
      rw [← hp]
      apply Finset.sum_le_sum_of_subset
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hD
      · rw [Finset.mem_singleton.mp hx]; exact hC
    have := pos' D; have := pos' C; omega
  · have : L C ≤ AST.wt L (Finset.univ \ S) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
    have := pos' C; omega

theorem spinL (ho : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hS : S ⊆ AST.setP L pos ∪ AST.setE L pos) (hw : AST.wt L S + 1 = n) :
    AST.setN L pos = ∅ ∧ ∃ C₀, AST.setM L pos = {C₀} ∧ L C₀ = 1 := by
  have hc : AST.wt L (Finset.univ \ S) = 1 := by have := tot_split ho S; omega
  obtain ⟨pm, pe, pn⟩ := kinds_disjoint (L := L) (pos := pos)
  have out : ∀ C, C ∈ AST.setM L pos ∨ C ∈ AST.setN L pos → C ∈ Finset.univ \ S := by
    intro C hC
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_union.mp (hS h) with hp|he
    · rcases hC with hm|hn
      · exact Finset.disjoint_left.mp pm hp hm
      · exact Finset.disjoint_left.mp pn (Finset.mem_union_left _ (Finset.mem_union_left _ hp)) hn
    · rcases hC with hm|hn
      · exact Finset.disjoint_left.mp pe (Finset.mem_union_right _ hm) he
      · exact Finset.disjoint_left.mp pn (Finset.mem_union_right _ he) hn
  obtain ⟨C, hC⟩ := Finset.card_pos.mp (by have := ho.2.2; omega : 0 < (AST.setM L pos).card)
  obtain ⟨one, hLC⟩ := one_out ho hc (out C (Or.inl hC))
  refine ⟨?_, C, ?_, hLC⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro D hD
    have e := one D (out D (Or.inr hD))
    rw [e] at hD
    exact Finset.disjoint_left.mp pn (Finset.mem_union_left _ (Finset.mem_union_right _ hC)) hD
  · ext D
    rw [Finset.mem_singleton]
    exact ⟨fun hD => one D (out D (Or.inl hD)), fun e => e ▸ hC⟩

theorem spinR (ho : AST.OpenA n L pos) {S : Finset (Fin t)}
    (hS : S ⊆ AST.setM L pos ∪ AST.setE L pos) (hw : AST.wt L S + 1 = n) :
    AST.setN L pos = ∅ ∧ ∃ C₀, AST.setP L pos = {C₀} ∧ L C₀ = 1 := by
  have hc : AST.wt L (Finset.univ \ S) = 1 := by have := tot_split ho S; omega
  obtain ⟨pm, pe, pn⟩ := kinds_disjoint (L := L) (pos := pos)
  have out : ∀ C, C ∈ AST.setP L pos ∨ C ∈ AST.setN L pos → C ∈ Finset.univ \ S := by
    intro C hC
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_union.mp (hS h) with hm|he
    · rcases hC with hp|hn
      · exact Finset.disjoint_left.mp pm hp hm
      · exact Finset.disjoint_left.mp pn (Finset.mem_union_left _ (Finset.mem_union_right _ hm)) hn
    · rcases hC with hp|hn
      · exact Finset.disjoint_left.mp pe (Finset.mem_union_left _ hp) he
      · exact Finset.disjoint_left.mp pn (Finset.mem_union_right _ he) hn
  have hne : (Finset.univ \ S).Nonempty := Finset.nonempty_of_sum_ne_zero (f := L) (s := Finset.univ \ S) (by unfold AST.wt at hc; omega)
  obtain ⟨C, hCo⟩ := hne
  obtain ⟨one, hLC⟩ := one_out ho hc hCo
  have hNe : AST.setN L pos = ∅ → C ∉ AST.setN L pos := fun h => by rw [h]; exact Finset.notMem_empty C
  have hodd : C ∈ AST.setP L pos ∨ C ∈ AST.setM L pos := by
    rcases Bool.eq_false_or_eq_true (pos C) with h|h <;>
      simp [AST.setP, AST.setM, AST.IsP, AST.IsM, hLC, h]
  rcases hodd with hCP|hCM
  · refine ⟨?_, C, ?_, hLC⟩
    · apply Finset.eq_empty_of_forall_notMem
      intro D hD
      have e := one D (out D (Or.inr hD))
      rw [e] at hD
      exact Finset.disjoint_left.mp pn (Finset.mem_union_left _ (Finset.mem_union_left _ hCP)) hD
    · ext D
      rw [Finset.mem_singleton]
      exact ⟨fun hD => one D (out D (Or.inl hD)), fun e => e ▸ hCP⟩
  · exfalso
    have hP0 : AST.setP L pos = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro D hD
      have e := one D (out D (Or.inl hD))
      rw [e] at hD
      exact Finset.disjoint_left.mp pm hD hCM
    have hN0 : AST.setN L pos = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro D hD
      have e := one D (out D (Or.inr hD))
      rw [e] at hD
      exact Finset.disjoint_left.mp pn (Finset.mem_union_left _ (Finset.mem_union_right _ hCM)) hD
    have hpar := weight_parity (L := L) (pos := pos) Finset.univ
    simp only [Finset.univ_inter, ho.1.2.2.2.1, hP0, Finset.card_empty] at hpar
    have hodd2 := ho.1.2.2.2.2
    rw [hN0, Finset.card_empty] at hodd2
    have := ho.1.2.2.1
    omega

theorem W_valid (hW : AST.IsWTree n L pos cL cR Fm lab) (ho : AST.OpenA n L pos) {I : Node} (hI : I ∈ Fm) :
    AST.ValidVertex n L pos (mkV n L pos cL cR gX gY Fm lab I) := by
  have vI := hW.1 I hI
  have hw := W_weight hW hI
  have h4 := ho.1.2.1
  have hev := ho.1.2.2.1
  have leftK : I.2 ≠ n / 2 + 1 → subU (n / 2) Fm lab I ⊆ AST.setP L pos ∪ AST.setE L pos := by
    intro h2 x hx
    rcases W_cls hW hI hx with ⟨i,hi,_,_⟩|⟨i,_,_,e⟩|hE
    · exact Finset.mem_union_left _ (unit_sub_side cL i hi)
    · exact absurd e h2
    · exact Finset.mem_union_right _ hE
  have rightK : I.1 ≠ 0 → subU (n / 2) Fm lab I ⊆ AST.setM L pos ∪ AST.setE L pos := by
    intro h1 x hx
    rcases W_cls hW hI hx with ⟨i,_,_,e⟩|⟨i,hi,_,_⟩|hE
    · exact absurd e h1
    · exact Finset.mem_union_left _ (unit_sub_side cR i hi)
    · exact Finset.mem_union_right _ hE
  unfold AST.ValidVertex
  rw [W_lo hW hI, W_hi hW hI, prim_mkV]
  refine ⟨vI, hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h2 : I.2 ≠ n / 2 + 1 := fun e => vI.2.2 ⟨h0, e⟩
    exact ⟨leftK h2, W_domX hW hI h2, W_domY0 h0⟩
  · intro h2
    have h1 : I.1 ≠ 0 := fun e => vI.2.2 ⟨e, h2⟩
    exact ⟨rightK h1, W_domX0 h2, W_domY hW hI h1⟩
  · intro hb
    obtain ⟨ha, hb⟩ := hb
    have h1 : I.1 ≠ 0 := by omega
    have h2 : I.2 ≠ n / 2 + 1 := by omega
    refine ⟨?_, W_domX hW hI h2, W_domY hW hI h1⟩
    intro x hx
    rcases W_cls hW hI hx with ⟨i,_,_,e⟩|⟨i,_,_,e⟩|hE
    · exact absurd e h1
    · exact absurd e h2
    · exact hE
  · intro hs
    obtain ⟨h0, hm⟩ := hs
    have h2 : I.2 ≠ n / 2 + 1 := fun e => vI.2.2 ⟨h0, e⟩
    apply spinL ho (leftK h2)
    rw [hw, h0, hm]
    unfold AST.cap
    split_ifs <;> omega
  · intro hs
    obtain ⟨h1, h2⟩ := hs
    apply spinR ho (rightK (by omega))
    rw [hw, h1, h2]
    unfold AST.cap
    split_ifs <;> omega

theorem W_compat (hW : AST.IsWTree n L pos cL cR Fm lab) (ho : AST.OpenA n L pos) {I J : Node}
    (hI : I ∈ Fm) (hJ : J ∈ Fm) (hne : I ≠ J) :
    AST.Compatible (mkV n L pos cL cR gX gY Fm lab I) (mkV n L pos cL cR gX gY Fm lab J) := by
  unfold AST.Compatible
  rw [W_lo hW hI, W_hi hW hI, W_lo hW hJ, W_hi hW hJ, prim_mkV, prim_mkV]
  refine ⟨fun e => hne (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e)), hW.2.1 I hI J hJ hne,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro hap
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    obtain ⟨K, hK, hx⟩ := W_cover hW ho x
    have a := (W_owner hW hK hx).mp h1
    have b := (W_owner hW hK hx).mp h2
    exact not_apart_self ((W_frame hW).positive hK).le (apart_incl hap a b)
  · intro hs x hx
    rw [mem_subU] at hx ⊢
    obtain ⟨K, hK, hi, hx⟩ := hx
    exact ⟨K, hK, incl_trans hi hs, hx⟩
  · intro hs x hx
    rw [mem_subU] at hx ⊢
    obtain ⟨K, hK, hi, hx⟩ := hx
    exact ⟨K, hK, incl_trans hi hs, hx⟩
  · intro C h1 h2
    simp only [fX_mkV] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · intro C h1 h2
    simp only [fY_mkV] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem W_piece_v (hW : AST.IsWTree n L pos cL cR Fm lab) {I : Node} (hI : I ∈ Fm) :
    (AST.IsLeft (AST.lo (mkV n L pos cL cR gX gY Fm lab I)) →
      AST.restr (AST.setP L pos) (AST.fX (mkV n L pos cL cR gX gY Fm lab I)) ∈ Set.range cL.mem) ∧
    (AST.IsRight (n / 2) (AST.hi (mkV n L pos cL cR gX gY Fm lab I)) →
      AST.restr (AST.setM L pos) (AST.fY (mkV n L pos cL cR gX gY Fm lab I)) ∈ Set.range cR.mem) ∧
    (∀ C ∈ AST.setE L pos, AST.fX (mkV n L pos cL cR gX gY Fm lab I) C ≠ none →
      AST.fX (mkV n L pos cL cR gX gY Fm lab I) C = some (gX C)) ∧
    (∀ C ∈ AST.setE L pos, AST.fY (mkV n L pos cL cR gX gY Fm lab I) C ≠ none →
      AST.fY (mkV n L pos cL cR gX gY Fm lab I) C = some (gY C)) := by
  obtain ⟨pm, pe, _⟩ := kinds_disjoint (L := L) (pos := pos)
  have vI := hW.1 I hI
  rw [W_lo hW hI, W_hi hW hI]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have h2 : I.2 ≠ n / 2 + 1 := fun e => vI.2.2 ⟨h0, e⟩
    obtain ⟨j, hj⟩ := (W_sideL hW hI).1 h0
    refine ⟨j, ?_⟩
    funext C
    simp only [AST.restr]
    rw [fX_mkV]
    by_cases hP : C ∈ AST.setP L pos
    · rw [if_pos hP]
      by_cases hd : C ∈ AST.dom (cL.mem j)
      · obtain ⟨i, hij, hi⟩ := (mem_dom_iff cL).mp hd
        have hS : C ∈ subU (n / 2) Fm lab I := by
          rw [← cycles_Hs]; exact Finset.mem_biUnion.mpr ⟨_, (hj i).mpr hij, hi⟩
        rw [if_pos ⟨hS, h2⟩, if_pos hP, topOf_unit cL j hd]
      · have hn : cL.mem j C = none := by simpa [AST.dom] using hd
        rw [hn]
        have hS : C ∉ subU (n / 2) Fm lab I := by
          intro hS
          rcases W_cls hW hI hS with ⟨i,hi,hiH,_⟩|⟨i,hi,_,_⟩|hE
          · exact hd ((mem_dom_iff cL).mpr ⟨i, (hj i).mp hiH, hi⟩)
          · exact Finset.disjoint_left.mp pm hP (unit_sub_side cR i hi)
          · exact Finset.disjoint_left.mp pe (Finset.mem_union_left _ hP) hE
        rw [if_neg (fun h => hS h.1)]
    · rw [if_neg hP]
      have : C ∉ AST.dom (cL.mem j) := fun h => hP (cL.dom_sub j h)
      simpa [AST.dom] using this
  · intro h2
    have h1 : I.1 ≠ 0 := fun e => vI.2.2 ⟨e, h2⟩
    obtain ⟨j, hj⟩ := (W_sideR hW hI).1 h2
    refine ⟨j, ?_⟩
    funext C
    simp only [AST.restr]
    rw [fY_mkV]
    by_cases hM : C ∈ AST.setM L pos
    · rw [if_pos hM]
      by_cases hd : C ∈ AST.dom (cR.mem j)
      · obtain ⟨i, hij, hi⟩ := (mem_dom_iff cR).mp hd
        have hS : C ∈ subU (n / 2) Fm lab I := by
          rw [← cycles_Hs]; exact Finset.mem_biUnion.mpr ⟨_, (hj i).mpr hij, hi⟩
        rw [if_pos ⟨hS, h1⟩, if_pos hM, topOf_unit cR j hd]
      · have hn : cR.mem j C = none := by simpa [AST.dom] using hd
        rw [hn]
        have hS : C ∉ subU (n / 2) Fm lab I := by
          intro hS
          rcases W_cls hW hI hS with ⟨i,hi,_,_⟩|⟨i,hi,hiH,_⟩|hE
          · exact Finset.disjoint_left.mp pm (unit_sub_side cL i hi) hM
          · exact hd ((mem_dom_iff cR).mpr ⟨i, (hj i).mp hiH, hi⟩)
          · exact Finset.disjoint_left.mp pe (Finset.mem_union_right _ hM) hE
        rw [if_neg (fun h => hS h.1)]
    · rw [if_neg hM]
      have : C ∉ AST.dom (cR.mem j) := fun h => hM (cR.dom_sub j h)
      simpa [AST.dom] using this
  · intro C hE h
    rw [fX_mkV] at h ⊢
    split_ifs at h ⊢ with c1 hP
    · exact absurd hE (Finset.disjoint_left.mp pe (Finset.mem_union_left _ hP))
    · rfl
    · exact absurd rfl h
  · intro C hE h
    rw [fY_mkV] at h ⊢
    split_ifs at h ⊢ with c1 hM
    · exact absurd hE (Finset.disjoint_left.mp pe (Finset.mem_union_right _ hM))
    · rfl
    · exact absurd rfl h

noncomputable def mkF (n : ℕ) {t : ℕ} (L : Fin t → ℕ) (pos : Fin t → Bool)
    (cL : AST.MaxChainOn (AST.setP L pos)) (cR : AST.MaxChainOn (AST.setM L pos))
    (gX gY : Fin t → Bool) (Fm : Finset Node) (lab : Node → Finset (Fin t)) : Finset (AST.AV t (n / 2)) :=
  Fm.image (mkV n L pos cL cR gX gY Fm lab)

theorem W_inj (hW : AST.IsWTree n L pos cL cR Fm lab) :
    Set.InjOn (mkV n L pos cL cR gX gY Fm lab) ↑Fm := by
  intro I hI J hJ e
  have h1 := congrArg AST.lo e
  have h2 := congrArg AST.hi e
  rw [W_lo hW (Finset.mem_coe.mp hI), W_lo hW (Finset.mem_coe.mp hJ)] at h1
  rw [W_hi hW (Finset.mem_coe.mp hI), W_hi hW (Finset.mem_coe.mp hJ)] at h2
  exact Prod.ext h1 h2

theorem W_piece (hW : AST.IsWTree n L pos cL cR Fm lab) (ho : AST.OpenA n L pos) :
    mkF n L pos cL cR gX gY Fm lab ∈ AST.piece n L pos cL cR gX gY := by
  apply piece_spec.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · unfold AST.IsAllocFace
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hv
      exact W_valid hW ho hI
    · intro v hv u hu hvu
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hu
      exact W_compat hW ho hI hJ (by rintro rfl; exact hvu rfl)
  · intro v hv
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hv
    exact W_piece_v hW hI

theorem W_card (hW : AST.IsWTree n L pos cL cR Fm lab) (ho : AST.OpenA n L pos) :
    (mkF n L pos cL cR gX gY Fm lab).card = AST.facetCard L pos := by
  have hbij := W_bij hW
  have himg : (nodes (n / 2) Fm).image lab = AST.labels L pos cL cR := by
    ext U
    constructor
    · intro h
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_coe.mp (hbij.1 (Finset.mem_coe.mpr hK))
    · intro h
      obtain ⟨K, hK, e⟩ := hbij.2.2 (Finset.mem_coe.mpr h)
      exact Finset.mem_image.mpr ⟨K, Finset.mem_coe.mp hK, e⟩
  have hc : (nodes (n / 2) Fm).card = (AST.labels L pos cL cR).card := by
    rw [← himg, Finset.card_image_of_injOn hbij.2.1]
  have hr : root (n / 2) ∉ Fm := fun h => (hW.1 _ h).2.2 ⟨rfl, rfl⟩
  have h2 : (nodes (n / 2) Fm).card = Fm.card + 1 := Finset.card_insert_of_notMem hr
  unfold mkF
  rw [Finset.card_image_of_injOn (W_inj hW)]
  have := labels_card cL cR ho
  omega

theorem W_ivs (hW : AST.IsWTree n L pos cL cR Fm lab) :
    AST.ivs (mkF n L pos cL cR gX gY Fm lab) = Fm := by
  ext K
  simp only [AST.ivs, mkF, Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨I, hI, rfl⟩, rfl⟩
    rw [W_lo hW hI, W_hi hW hI]
    exact hI
  · intro hK
    exact ⟨mkV n L pos cL cR gX gY Fm lab K, ⟨K, hK, rfl⟩, by rw [W_lo hW hK, W_hi hW hK]⟩

theorem W_memF {p : AST.AV t (n / 2) → Prop} [DecidablePred p] {x : Fin t} :
    x ∈ ((mkF n L pos cL cR gX gY Fm lab).filter p).biUnion AST.prim ↔
      ∃ J ∈ Fm, p (mkV n L pos cL cR gX gY Fm lab J) ∧ x ∈ subU (n / 2) Fm lab J := by
  constructor
  · intro h
    obtain ⟨v, hv, hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hv
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨J, hJ, hp, hx⟩
  · rintro ⟨J, hJ, hp, hx⟩
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hJ, hp⟩, hx⟩

theorem W_resid (hW : AST.IsWTree n L pos cL cR Fm lab) (ho : AST.OpenA n L pos) {I : Node}
    (hI : I ∈ nodes (n / 2) Fm) : AST.resid (mkF n L pos cL cR gX gY Fm lab) I = lab I := by
  have f := W_frame hW
  ext x
  obtain ⟨K, hK, hxK⟩ := W_cover hW ho x
  have own : ∀ J, x ∈ subU (n / 2) Fm lab J ↔ incl K J := fun J => W_owner hW hK hxK
  have hlab : x ∈ lab I ↔ K = I := ⟨fun h => W_uniq hW hK hI hxK h, fun e => e ▸ hxK⟩
  unfold AST.resid
  rw [Finset.mem_sdiff, hlab]
  by_cases hr : I = (0, n / 2 + 1)
  · rw [if_pos hr, W_memF]
    subst hr
    constructor
    · rintro ⟨_, hno⟩
      by_contra hKr
      have hKF : K ∈ Fm := (Finset.mem_insert.mp hK).resolve_left hKr
      refine hno ⟨K, hKF, ?_, (own K).mpr (incl_refl K)⟩
      rw [W_lo hW hKF, W_hi hW hKF]
      exact ⟨hKr, (f.root_incl hK).1, (f.root_incl hK).2⟩
    · rintro rfl
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨J, hJ, _, hk⟩
      exact W_root_not_incl hW hJ ((own J).mp hk)
  · have hIF : I ∈ Fm := (Finset.mem_insert.mp hI).resolve_left hr
    rw [if_neg hr, W_memF, W_memF]
    constructor
    · rintro ⟨⟨J, hJ, e, hx⟩, hno⟩
      rw [W_lo hW hJ, W_hi hW hJ] at e
      have eJ : J = I := e
      rw [eJ] at hx
      have hKI := (own I).mp hx
      by_contra hne
      have hKF : K ∈ Fm := by
        rcases Finset.mem_insert.mp hK with h|h
        · exfalso; rw [h] at hKI; exact W_root_not_incl hW hIF hKI
        · exact h
      refine hno ⟨K, hKF, ?_, (own K).mpr (incl_refl K)⟩
      rw [W_lo hW hKF, W_hi hW hKF]
      exact ⟨hne, hKI.1, hKI.2⟩
    · rintro rfl
      refine ⟨⟨K, hIF, by rw [W_lo hW hIF, W_hi hW hIF], (own K).mpr (incl_refl K)⟩, ?_⟩
      rintro ⟨J, hJ, hin, hk⟩
      rw [W_lo hW hJ, W_hi hW hJ] at hin
      exact hin.1 (incl_antisymm ⟨hin.2.1, hin.2.2⟩ ((own J).mp hk))

theorem SURJ (pu : AST.Purity) (ho : AST.OpenA n L pos) (hW : AST.IsWTree n L pos cL cR Fm lab) :
    ∃ F, AST.IsPieceFacet n L pos cL cR gX gY F ∧ AST.ivs F = Fm ∧
      ∀ I ∈ insert (0, n / 2 + 1) Fm, AST.resid F I = lab I :=
  ⟨mkF n L pos cL cR gX gY Fm lab, facet_of_card pu ho (W_piece hW ho) (W_card hW ho), W_ivs hW,
    fun _ hI => W_resid hW ho hI⟩

end Surj2

end ATBAux

theorem lq74_TREEBIJ : AST.TREEBIJ := by
  intro pu pc n t L pos cL cR gX gY ho
  exact ⟨fun F hF => ATBAux.FACET_TREE pc ho hF,
    fun F F' hF hF' he hr => ATBAux.INJ hF.1 hF'.1 he hr,
    fun Fm lab hW => ATBAux.SURJ pu ho hW⟩

