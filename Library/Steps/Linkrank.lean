/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotlinks
public import Library.Base016.Main
public import Library.Base044.Main
public import Library.Base049.Main
public import Library.Base050.Main
public import Library.Base056.Main
public import Library.Base060.Main
public import Library.Base067.A3Set
public import Library.Steps.Lfold3
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LINKRANK

open SimpleGraph

/-- a map as a graph homomorphism -/
def gHom {V : Type} {G : SimpleGraph V} (D : Equiv.Perm V) (hadj : ∀ x y, G.Adj x y → G.Adj (D x) (D y)) : G →g G where
  toFun := D
  map_rel' h := hadj _ _ h

/-- a colour-keeping automorphism of a finite tree whose order is a power of `2` has a fixed node: the numbers of nodes and of edges are even without one, but they
differ by one -/
theorem tree_fixed {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (col : V → Bool) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (D : Equiv.Perm V) (hadj : ∀ x y, G.Adj x y → G.Adj (D x) (D y)) (hDc : ∀ x, col (D x) = col x) (n : ℕ) (hn : D ^ 2 ^ n = 1) : ∃ x, D x = x := by
  classical
  by_contra hno
  push Not at hno
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : Function.End V := ⇑D
  have hpow : ∀ (k : ℕ) (x : V), (f ^ k) x = (D ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change f ((f ^ k) x) = D ((D ^ k) x)
      rw [ih]
  have hf : f ^ 2 ^ n = 1 := funext fun x => by rw [hpow, hn]; rfl
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := n) hf
  have h10 : ∀ I : Fintype (Function.fixedPoints f), @Fintype.card _ I = 0 := fun I => Fintype.card_eq_zero_iff.2 ⟨fun x => hno x.1 x.2⟩
  rw [h10] at h1
  have hE : ∀ e ∈ G.edgeSet, Sym2.map D e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ x y => intro h; exact hadj x y h
  let g : Function.End G.edgeSet := fun e => ⟨Sym2.map D e.1, hE _ e.2⟩
  have hgpow : ∀ (k : ℕ) (e : G.edgeSet), ((g ^ k) e).1 = Sym2.map (D ^ k) e.1 := by
    intro k
    induction k with
    | zero => intro e; change e.1 = Sym2.map id e.1; rw [Sym2.map_id]; rfl
    | succ k ih =>
      intro e
      rw [pow_succ']
      change Sym2.map D ((g ^ k) e).1 = _
      rw [ih, Sym2.map_map]
      congr 1
      rw [pow_succ']; rfl
  have hg : g ^ 2 ^ n = 1 := funext fun e => Subtype.ext (by
    rw [hgpow, hn]
    change Sym2.map id e.1 = e.1
    rw [Sym2.map_id]; rfl)
  have h2 := Equiv.Perm.card_fixedPoints_modEq (f := g) (p := 2) (n := n) hg
  have h20 : ∀ I : Fintype (Function.fixedPoints g), @Fintype.card _ I = 0 := by
    intro I
    refine Fintype.card_eq_zero_iff.2 ⟨fun x => ?_⟩
    obtain ⟨⟨e, he⟩, hx⟩ := x
    have hx' : Sym2.map D e = e := congrArg Subtype.val hx
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hx'
      rcases hx' with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact hno x h3
      · exact hcol x y he (by rw [← h3, hDc])
  rw [h20] at h2
  have h3 := hG.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card] at h3
  have h4 : ∀ I J : Fintype G.edgeSet, @Fintype.card _ I = @Fintype.card _ J := fun I J => by congr; exact Subsingleton.elim _ _
  unfold Nat.ModEq at h1 h2
  rw [h4 _ (inferInstance)] at h2
  rw [h4 _ (inferInstance)] at h3
  omega

/-- two different fixed nodes of an automorphism of a tree: the first one has a fixed neighbour -/
theorem tree_two_fixed {V : Type} {G : SimpleGraph V} (hG : G.IsTree) (D : Equiv.Perm V) (hadj : ∀ x y, G.Adj x y → G.Adj (D x) (D y)) {x y : V}
    (hx : D x = x) (hy : D y = y) (hne : x ≠ y) : ∃ z, G.Adj x z ∧ D z = z := by
  classical
  obtain ⟨p, hp⟩ := hG.1.exists_isPath x y
  have hx' : gHom D hadj x = x := hx
  have hy' : gHom D hadj y = y := hy
  have hq : ((p.map (gHom D hadj)).copy hx' hy').IsPath := by
    rw [Walk.isPath_copy]
    exact hp.map D.injective
  have he : (p.map (gHom D hadj)).copy hx' hy' = p := congrArg Subtype.val ((hG.2.subsingleton_path x y).elim ⟨_, hq⟩ ⟨p, hp⟩)
  have hget := congrArg (fun w => Walk.getVert w 1) he
  rw [Walk.getVert_copy, Walk.getVert_map] at hget
  have hlen : 0 < p.length := by
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · exact absurd (Walk.eq_of_length_eq_zero h0) hne
    · exact h0
  have h1 := p.adj_getVert_succ (i := 0) hlen
  rw [Walk.getVert_zero] at h1
  exact ⟨p.getVert 1, h1, hget⟩

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the inverse of a colour-keeping diagram automorphism -/
theorem colDiag_inv {Q : CoxFactor} {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) : IsColDiag Q D⁻¹ := by
  refine ⟨fun i i' => ?_, fun i => ?_⟩
  · have h := hD.1 (D⁻¹ i) (D⁻¹ i')
    rw [show D (D⁻¹ i) = i from D.apply_symm_apply i, show D (D⁻¹ i') = i' from D.apply_symm_apply i'] at h
    exact h.symm
  · have h := hD.2 (D⁻¹ i)
    rw [show D (D⁻¹ i) = i from D.apply_symm_apply i] at h
    exact h.symm

section Ret

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

include h in
/-- `Φ` commutes with one factor -/
theorem phi_act (c : Fin pres.r) (g : (pres.Q c).G) {v : CPFVtx (pres.Q c).B} (hv : v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi)) :
    Φ (toLex ⟨c, act (pres.Q c).cs g v⟩) = act Q.cs (pres.iota c g) (Φ (toLex ⟨c, v⟩)) := by
  have hx : (toLex ⟨c, v⟩ : PVtx pres) ∈ verts (cpfP pres) := (F49.ProdApi.mem_verts_cpfP c v).2 hv
  rw [← pelt_single Q h.para, ← h.eqv _ _ hx]
  congr 1
  change (toLex ⟨c, act (pres.Q c).cs g v⟩ : PVtx pres) = toLex ⟨c, act (pres.Q c).cs ((Pi.mulSingle c g : ∀ k, (pres.Q k).G) c) v⟩
  rw [Pi.mulSingle_eq_same]

include h in
theorem phi_inj (c : Fin pres.r) {v w : CPFVtx (pres.Q c).B} (hv : v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi))
    (hw : w ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi)) (e : Φ (toLex ⟨c, v⟩) = Φ (toLex ⟨c, w⟩)) : v = w := by
  have e1 := toLex.injective (h.bij.2.1 ((F49.ProdApi.mem_verts_cpfP c v).2 hv) ((F49.ProdApi.mem_verts_cpfP c w).2 hw) e)
  exact eq_of_heq (Sigma.mk.inj_iff.1 e1).2

include h in
theorem phi_link (c : Fin pres.r) {v : CPFVtx (pres.Q c).B} (hv : v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi)) :
    Φ (toLex ⟨c, v⟩) ∈ verts (link (cpf Q.cs Q.chi) t) := h.bij.1 ((F49.ProdApi.mem_verts_cpfP c v).2 hv)

include h in
/-- **the return map exists** -/
theorem exists_ret (c : Fin pres.r) (p : ℕ × Q.G) (hT : t.image (rowT Q.chi p) = t)
    (hp : ∀ g : (pres.Q c).G, ∃ g', p.2 * pres.iota c g * p.2⁻¹ = pres.iota c g') :
    ∃ L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B, ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩) := by
  classical
  have hex : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), ∃ w ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, w⟩) := by
    intro v hv
    have hx : (toLex ⟨c, v⟩ : PVtx pres) ∈ verts (cpfP pres) := (F49.ProdApi.mem_verts_cpfP c v).2 hv
    have hl := phi_link h c hv
    have hlX := lk_vX hl
    obtain ⟨g, hg⟩ := move_own h hx
    obtain ⟨g', hg'⟩ := hp g
    have hl' : rowT Q.chi p (Φ (toLex ⟨c, v⟩)) ∈ verts (link (cpf Q.cs Q.chi) t) := by
      have h1 := lk_image h p hT ((F18.JoinApi.mem_verts_iff _ _).1 hl)
      rw [Finset.image_singleton] at h1
      exact (F18.JoinApi.mem_verts_iff _ _).2 h1
    obtain ⟨x', hx', e⟩ := h.bij.2.2 hl'
    obtain ⟨j, w, rfl⟩ := F49.ProdApi.exists_toLex x'
    have hj : j = c := by
      by_contra hne
      have h1 := fix_other h hx' (c := c) (Ne.symm hne) g'
      rw [e, ← hg', ← rowT_act p _ hlX] at h1
      exact hg (rowT_inj p (F56.Base.act_mem_verts _ _ hlX) hlX h1)
    subst hj
    exact ⟨w, (F49.ProdApi.mem_verts_cpfP j w).1 hx', e.symm⟩
  choose! L hL using hex
  exact ⟨L, hL⟩

variable (c : Fin pres.r) (p : ℕ × Q.G) (hT : t.image (rowT Q.chi p) = t) {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
  (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩))

include h hL in
/-- the return map is semilinear for `u` -/
theorem ret_semi (g g' : (pres.Q c).G) (hg : pres.iota c g' = p.2 * pres.iota c g * p.2⁻¹) (v : CPFVtx (pres.Q c).B)
    (hv : v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi)) : L (act (pres.Q c).cs g v) = act (pres.Q c).cs g' (L v) := by
  have h1 := F56.Base.act_mem_verts (pres.Q c) g hv
  refine phi_inj h c (hL _ h1).1 (F56.Base.act_mem_verts _ g' (hL _ hv).1) ?_
  rw [← (hL _ h1).2, phi_act h c g hv, rowT_act p _ (lk_vX (phi_link h c hv)), phi_act h c g' (hL _ hv).1, ← (hL _ hv).2, hg]

include h hL in
theorem ret_inj {v w : CPFVtx (pres.Q c).B} (hv : v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi)) (hw : w ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi))
    (e : L v = L w) : v = w := by
  refine phi_inj h c hv hw (rowT_inj p (lk_vX (phi_link h c hv)) (lk_vX (phi_link h c hw)) ?_)
  rw [(hL _ hv).2, (hL _ hw).2, e]

include h in
/-- the faces over one component -/
theorem phi_face (s : Finset (CPFVtx (pres.Q c).B)) (hs : s ⊆ verts (cpf (pres.Q c).cs (pres.Q c).chi)) :
    s ∈ cpf (pres.Q c).cs (pres.Q c).chi ↔ s.image (fun v => Φ (toLex ⟨c, v⟩)) ∈ link (cpf Q.cs Q.chi) t := by
  have e : s.image (fun v => Φ (toLex ⟨c, v⟩)) = (s.image fun v => (toLex ⟨c, v⟩ : PVtx pres)).image Φ := by rw [Finset.image_image]; rfl
  rw [e, ← h.face _ (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact (F49.ProdApi.mem_verts_cpfP c v).2 (hs hv)), F67.A3Set.mem_cpfP_image_iff]

include h hT in
theorem link_iff (s : Finset (CPFVtx Q.B)) (hs : s ⊆ verts (cpf Q.cs Q.chi)) :
    s ∈ link (cpf Q.cs Q.chi) t ↔ s.image (rowT Q.chi p) ∈ link (cpf Q.cs Q.chi) t := by
  refine ⟨fun h1 => lk_image h p hT h1, fun h1 => ?_⟩
  have htv : t ⊆ verts (cpf Q.cs Q.chi) := fun v hv => face_verts Q h.mem hv
  obtain ⟨h2, h3, h4⟩ := (F1.Sphere.mem_link _ _ _).1 h1
  refine (F1.Sphere.mem_link _ _ _).2 ⟨((aut Q p).2 s hs).2 h2, ?_, ?_⟩
  · rw [Finset.disjoint_left] at h3 ⊢
    intro v hv hvt
    refine h3 (Finset.mem_image_of_mem _ hv) ?_
    rw [← hT]; exact Finset.mem_image_of_mem _ hvt
  · refine ((aut Q p).2 _ (Finset.union_subset hs htv)).2 ?_
    rw [Finset.image_union, hT]; exact h4

include h hT hL in
/-- the return map is a simplicial automorphism -/
theorem ret_aut : IsSimpAut (cpf (pres.Q c).cs (pres.Q c).chi) L := by
  have hm : Set.MapsTo L ↑(verts (cpf (pres.Q c).cs (pres.Q c).chi)) ↑(verts (cpf (pres.Q c).cs (pres.Q c).chi)) := fun v hv => (hL v hv).1
  have hi : Set.InjOn L ↑(verts (cpf (pres.Q c).cs (pres.Q c).chi)) := fun v hv w hw e => ret_inj h c p hL hv hw e
  refine ⟨((Finset.finite_toSet _).injOn_iff_bijOn_of_mapsTo hm).1 hi, fun s hs => ?_⟩
  have hs' : s.image L ⊆ verts (cpf (pres.Q c).cs (pres.Q c).chi) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact (hL v (hs hv)).1
  rw [phi_face h c s hs, phi_face h c _ hs', link_iff h p hT _ (by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact lk_vX (phi_link h c (hs hv)))]
  have e : (s.image fun v => Φ (toLex ⟨c, v⟩)).image (rowT Q.chi p) = (s.image L).image fun v => Φ (toLex ⟨c, v⟩) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun v hv => (hL v (hs hv)).2
  rw [e]

end Ret

/-- the root map of an automorphism that is well defined on roots -/
theorem root_map (Q : CoxFactor) (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hroot : ∀ v ∈ verts (cpf Q.cs Q.chi), ∀ w ∈ verts (cpf Q.cs Q.chi), v.root = w.root → (L v).root = (L w).root) :
    ∃ b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ),
      (∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root) ∧
      Set.BijOn b (aPos Q.cs : Set (Q.B →₀ ℝ)) (aPos Q.cs : Set (Q.B →₀ ℝ)) ∧
      (∀ f : Finset (Q.B →₀ ℝ), f ⊆ aPos Q.cs → (f ∈ gammaC Q.chi ↔ f.image b ∈ gammaC Q.chi)) := by
  obtain ⟨b, hb⟩ : ∃ b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ), ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root := by
    classical
    refine ⟨fun a => if h : ∃ v ∈ verts (cpf Q.cs Q.chi), v.root = a then (L h.choose).root else a, ?_⟩
    intro v hv
    have h : ∃ w ∈ verts (cpf Q.cs Q.chi), w.root = v.root := ⟨v, hv, rfl⟩
    simp only [dite_eq_left h]
    exact hroot v hv _ h.choose_spec.1 h.choose_spec.2.symm
  have hvert : ∀ a ∈ aPos Q.cs, (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs 1 (xv Q.chi a)⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi) :=
    fun a ha => F44.Vert.mk_mem_verts Q.cs Q.chi ha 1
  have hroot_mem : ∀ v ∈ verts (cpf Q.cs Q.chi), v.root ∈ aPos Q.cs := fun v hv => ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  have hmaps : Set.MapsTo b (aPos Q.cs : Set (Q.B →₀ ℝ)) (aPos Q.cs : Set (Q.B →₀ ℝ)) := by
    intro a ha
    have e := hb _ (hvert a ha)
    change b a ∈ aPos Q.cs
    rw [← e]
    exact hroot_mem _ (hL.1.mapsTo (hvert a ha))
  have hsurj : Set.SurjOn b (aPos Q.cs : Set (Q.B →₀ ℝ)) (aPos Q.cs : Set (Q.B →₀ ℝ)) := by
    intro c hc
    obtain ⟨v, hv, hLv⟩ := hL.1.surjOn (hvert c hc)
    exact ⟨v.root, hroot_mem v hv, (hb v hv).symm.trans (congrArg CPFVtx.root hLv)⟩
  have hbij := ((Finset.finite_toSet (aPos Q.cs)).surjOn_iff_bijOn_of_mapsTo hmaps).1 hsurj
  have himg : ∀ s : Finset (CPFVtx Q.B), s ⊆ verts (cpf Q.cs Q.chi) → (s.image L).image CPFVtx.root = (s.image CPFVtx.root).image b := by
    intro s hs
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun v hv => hb v (hs hv))
  refine ⟨b, hb, hbij, fun f hf => ⟨fun hfg => ?_, fun hfg => ?_⟩⟩
  · obtain ⟨s, hs, hsf⟩ := (F67.A3Set.mem_gammaC_iff_exists Q f).1 hfg
    have hsv : s ⊆ verts (cpf Q.cs Q.chi) := fun v hv => F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv
    refine (F67.A3Set.mem_gammaC_iff_exists Q _).2 ⟨s.image L, (hL.2 s hsv).1 hs, ?_⟩
    rw [himg s hsv, hsf]
  · obtain ⟨t, ht, htf⟩ := (F67.A3Set.mem_gammaC_iff_exists Q _).1 hfg
    have htv : t ⊆ verts (cpf Q.cs Q.chi) := fun v hv => F44.Vert.mem_verts_of_mem_face Q.cs Q.chi ht hv
    obtain ⟨s, hsv, hst⟩ : ∃ s : Finset (CPFVtx Q.B), s ⊆ verts (cpf Q.cs Q.chi) ∧ s.image L = t := by
      refine ⟨(verts (cpf Q.cs Q.chi)).filter (fun v => L v ∈ t), Finset.filter_subset _ _, ?_⟩
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.1 hv).2
      · intro hw
        obtain ⟨v, hv, hLv⟩ := hL.1.surjOn (htv hw)
        exact ⟨v, Finset.mem_filter.2 ⟨hv, by rw [hLv]; exact hw⟩, hLv⟩
    have hs : s ∈ cpf Q.cs Q.chi := (hL.2 s hsv).2 (by rw [hst]; exact ht)
    have h1 : (s.image CPFVtx.root).image b = f.image b := by rw [← himg s hsv, hst, htf]
    have hsa : s.image CPFVtx.root ⊆ aPos Q.cs := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact hroot_mem v (hsv hv)
    have hsr : s.image CPFVtx.root = f := by
      apply Finset.Subset.antisymm
      · intro a ha
        have hba : b a ∈ f.image b := by rw [← h1]; exact Finset.mem_image_of_mem b ha
        obtain ⟨a', ha', hba'⟩ := Finset.mem_image.1 hba
        rw [← hbij.injOn (hf ha') (hsa ha) hba']; exact ha'
      · intro a ha
        have hba : b a ∈ (s.image CPFVtx.root).image b := by rw [h1]; exact Finset.mem_image_of_mem b ha
        obtain ⟨a', ha', hba'⟩ := Finset.mem_image.1 hba
        rw [← hbij.injOn (hsa ha') (hf ha) hba']; exact ha'
    rw [← hsr]
    exact (F67.A3Set.mem_gammaC_iff_exists Q _).2 ⟨s, hs, rfl⟩

/-- `S` or the identity -/
noncomputable def SB (Q : CoxFactor) (s : Bool) : CPFVtx Q.B → CPFVtx Q.B := if s then Sx Q.chi else id

theorem sb_mem (Q : CoxFactor) (s : Bool) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : SB Q s v ∈ verts (cpf Q.cs Q.chi) := by
  cases s
  · exact hv
  · exact F52.Shared.sx_mem_verts Q hv

theorem sb_sb (Q : CoxFactor) (s : Bool) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : SB Q s (SB Q s v) = v := by
  cases s
  · rfl
  · exact F52.Shared.sx_sx Q hv

theorem sb_root (Q : CoxFactor) (s : Bool) (v : CPFVtx Q.B) : (SB Q s v).root = (if s then Sphi Q.chi else id) v.root := by
  cases s
  · rfl
  · exact F52.Shared.sx_root Q v

theorem sb_aut (Q : CoxFactor) (s : Bool) : IsSimpAut (cpf Q.cs Q.chi) (SB Q s) := by
  cases s
  · exact F52.Shared.fxo_isSimpAut Q none
  · exact F52.Shared.fx_isSimpAut Q Refl.S

/-- the full period of `R` -/
theorem rx_full (Q : CoxFactor) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[k + (Q.chi.order + 1) * k] v = v := by
  rw [F52.Shared.rx_iter_mod Q _ hv]
  have e : (k + (Q.chi.order + 1) * k) % (Q.chi.order + 2) = 0 := by
    have : k + (Q.chi.order + 1) * k = (Q.chi.order + 2) * k := by ring
    rw [this]; exact Nat.mul_mod_right _ _
  rw [e]; rfl

/-- **the lift**: an automorphism whose root map is `S^s R^k D` is `S^s R^k D q` -/
theorem lift_form (Q : CoxFactor) (h2 : 2 ≤ Fintype.card Q.B) (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L) (k : ℕ) (s : Bool)
    (D : Equiv.Perm Q.B) (hD : IsColDiag Q D)
    (hr : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] (Finsupp.mapDomain D v.root))) :
    ∃ q : Q.G, ∀ v ∈ verts (cpf Q.cs Q.chi), L v = SB Q s ((Rx Q.chi)^[k] (dact D (act Q.cs q v))) := by
  let m := (Q.chi.order + 1) * k
  let J : CPFVtx Q.B → CPFVtx Q.B := fun v => dact D⁻¹ ((Rx Q.chi)^[m] (SB Q s v))
  have hD' := colDiag_inv hD
  have hDD : ∀ v : CPFVtx Q.B, dact D⁻¹ (dact D v) = v := fun v => by rw [← F52.Shared.dact_mul, inv_mul_cancel, F52.Shared.dact_one]
  have hDD' : ∀ v : CPFVtx Q.B, dact D (dact D⁻¹ v) = v := fun v => by rw [← F52.Shared.dact_mul, mul_inv_cancel, F52.Shared.dact_one]
  have hJr : ∀ v w : CPFVtx Q.B, v.root = w.root → (J v).root = (J w).root := by
    intro v w e
    simp only [J, F52.Shared.dact_root, F52.Shared.rx_iter_root, sb_root, e]
  have hJJ : ∀ v ∈ verts (cpf Q.cs Q.chi), J (SB Q s ((Rx Q.chi)^[k] (dact D v))) = v := by
    intro v hv
    have h1 := F52.Shared.dact_mem_verts Q hD hv
    change dact D⁻¹ ((Rx Q.chi)^[m] (SB Q s (SB Q s ((Rx Q.chi)^[k] (dact D v))))) = v
    rw [sb_sb Q s (F52.Shared.rx_iter_mem_verts Q k h1), ← Function.iterate_add_apply, add_comm, rx_full Q k h1, hDD]
  have hJa : IsSimpAut (cpf Q.cs Q.chi) J := F52.Shared.isSimpAut_comp _ (F52.Shared.dact_isSimpAut Q hD')
    (F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q m) (sb_aut Q s))
  obtain ⟨q, hq⟩ := F60.jv72 Q h2 (J ∘ L) (F52.Shared.isSimpAut_comp _ hJa hL) (fun v hv => by
    change (J (L v)).root = v.root
    rw [hJr (L v) (SB Q s ((Rx Q.chi)^[k] (dact D v))) (by rw [hr v hv, sb_root, F52.Shared.rx_iter_root, F52.Shared.dact_root]), hJJ v hv])
  refine ⟨q, fun v hv => ?_⟩
  rw [← hq v hv]
  have h1 : L v ∈ verts (cpf Q.cs Q.chi) := hL.1.mapsTo hv
  have h2 := sb_mem Q s h1
  change L v = SB Q s ((Rx Q.chi)^[k] (dact D (dact D⁻¹ ((Rx Q.chi)^[m] (SB Q s (L v))))))
  rw [hDD', ← Function.iterate_add_apply, rx_full Q k h2, sb_sb Q s h1]

/-- `S^s R^k D q` -/
theorem ret_form {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)
    (hne : t.Nonempty) (c : Fin pres.r) (h2 : 2 ≤ Fintype.card (pres.Q c).B) (p : ℕ × Q.G) (hT : t.image (rowT Q.chi p) = t)
    (hp : ∀ g : (pres.Q c).G, ∃ g', p.2 * pres.iota c g * p.2⁻¹ = pres.iota c g') {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
    (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩)) :
    ∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q c).B) (q : (pres.Q c).G), IsColDiag (pres.Q c) D ∧
      ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L v = SB (pres.Q c) s ((Rx (pres.Q c).chi)^[k] (dact D (act (pres.Q c).cs q v))) := by
  have hLa := ret_aut h c p hT hL
  have hs := ret_semi h c p hL
  obtain ⟨b, hb, hbij, hface⟩ := root_map (pres.Q c) L hLa (fun v hv w hw e => by
    obtain ⟨q, rfl⟩ := F67.A3Set.exists_act_of_root_eq (pres.Q c) hv hw e
    obtain ⟨q', hq'⟩ := hp q
    exact (congrArg CPFVtx.root (hs q q' hq'.symm v hv)).symm)
  obtain ⟨⟨k, s, D, hD, hk⟩, -⟩ := F60.thm_lp Q.cs Q.chi t h.mem hne pres h.para c h2 L hLa p.2 hp hs b hb hbij hface
  obtain ⟨q, hq⟩ := lift_form (pres.Q c) h2 L hLa k s D hD (fun v hv => by
    rw [hb v hv]; exact hk _ (F52.Shared.root_mem_aPos (pres.Q c) hv))
  exact ⟨k, s, D, q, hD, hq⟩

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Level

variable (Q : CoxFactor)

/-- `R^k` moves the level by `2 k` -/
theorem lev_iter {a : Q.B →₀ ℝ} {l : ℕ} (hl : l ≤ Q.chi.order + 1) (ha : a ∈ lev Q.chi l) (k : ℕ) :
    (Rphi Q.chi)^[k] a ∈ lev Q.chi ((l + 2 * k) % (Q.chi.order + 2)) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, mul_zero, add_zero, Nat.mod_eq_of_lt (by omega)]; exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (l + 2 * k) % (Q.chi.order + 2) ≤ Q.chi.order + 1 := by
      have := Nat.mod_lt (l + 2 * k) (show 0 < Q.chi.order + 2 by omega)
      omega
    have h2 := (F44.levels_L1 Q).2.2 _ h1
    have h3 : Rphi Q.chi ((Rphi Q.chi)^[k] a) ∈ lev Q.chi (((l + 2 * k) % (Q.chi.order + 2) + 2) % (Q.chi.order + 2)) := by
      rw [← h2]; exact ⟨_, ih, rfl⟩
    rw [Nat.mod_add_mod] at h3
    have e : l + 2 * (k + 1) = l + 2 * k + 2 := by ring
    rw [e]; exact h3

/-- a rotation that fixes a root: `h + 2` divides `2 k` -/
theorem lev_fix {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) {k : ℕ} (hk : (Rphi Q.chi)^[k] a = a) : Q.chi.order + 2 ∣ 2 * k := by
  obtain ⟨l, ⟨hl, hal⟩, huniq⟩ := (F44.levels_L1 Q).2.1 a ha
  have h := lev_iter Q hl hal k
  rw [hk] at h
  have h1 := huniq _ ⟨by have := Nat.mod_lt (l + 2 * k) (show 0 < Q.chi.order + 2 by omega); omega, h⟩
  have h5 : l + 2 * k ≡ l + 0 [MOD Q.chi.order + 2] := by
    unfold Nat.ModEq
    rw [h1, add_zero, Nat.mod_eq_of_lt (by omega)]
  exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' l h5)

theorem half_cases {N k : ℕ} (hN : 2 ≤ N) (h : N ∣ 2 * k) : N ∣ k ∨ (N % 2 = 0 ∧ k % N = N / 2) := by
  obtain ⟨m, hm⟩ := h
  rcases Nat.even_or_odd' m with ⟨m', rfl | rfl⟩
  · exact Or.inl ⟨m', by nlinarith⟩
  · right
    have e : N * (2 * m' + 1) = 2 * (N * m') + N := by ring
    rw [e] at hm
    have h2 : k = N * m' + N / 2 := by omega
    refine ⟨by omega, ?_⟩
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- two roots of one level are equal or compatible -/
theorem same_lev {a a' : Q.B →₀ ℝ} {l : ℕ} (ha : a ∈ lev Q.chi l) (ha' : a' ∈ lev Q.chi l) :
    a = a' ∨ (Compat Q.chi a a' ∧ Compat Q.chi a' a) := by
  have hn : ∀ i : Q.B, -simpleRoot i ∈ aPos Q.cs := fun i => (F16.mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩)
  have key : ∀ (k : ℕ) (i i' : Q.B), (Rphi Q.chi)^[k] (-simpleRoot i) = (Rphi Q.chi)^[k] (-simpleRoot i') ∨
      (Compat Q.chi ((Rphi Q.chi)^[k] (-simpleRoot i)) ((Rphi Q.chi)^[k] (-simpleRoot i')) ∧
        Compat Q.chi ((Rphi Q.chi)^[k] (-simpleRoot i')) ((Rphi Q.chi)^[k] (-simpleRoot i))) := by
    intro k i i'
    by_cases hii : i = i'
    · left; rw [hii]
    · right
      rw [F60.Rot.compat_iterate_iff Q.cs Q.chi k _ (hn i) _ (hn i'), F60.Rot.compat_iterate_iff Q.cs Q.chi k _ (hn i') _ (hn i)]
      exact ⟨F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi hii, F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi (Ne.symm hii)⟩
  unfold lev at ha ha'
  split_ifs at ha ha' with h0
  · obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := ha
    obtain ⟨_, ⟨i', -, rfl⟩, rfl⟩ := ha'
    exact key _ i i'
  · obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := ha
    obtain ⟨_, ⟨i', hi', rfl⟩, rfl⟩ := ha'
    have h1 := key (l / 2 + 1) i i'
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, F44.Vert.rphi_black Q.chi hi, F44.Vert.rphi_black Q.chi hi'] at h1
    exact h1

/-- a root and its rotation are different and not compatible -/
theorem exch {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : ¬ (a = Rphi Q.chi a ∨ Compat Q.chi a (Rphi Q.chi a)) := by
  have hn : ∀ i : Q.B, -simpleRoot i ∈ aPos Q.cs := fun i => (F16.mem_aPos Q.cs _).2 (Or.inr ⟨i, rfl⟩)
  have hp : ∀ i : Q.B, (simpleRoot i : Q.B →₀ ℝ) ∈ aPos Q.cs := fun i => F44.Vert.simpleRoot_mem_aPos Q.cs i
  have h1 : ∀ i : Q.B, (simpleRoot i : Q.B →₀ ℝ) i ≠ 0 := fun i => by rw [F16.Glue.simpleRoot_apply_self]; exact one_ne_zero
  have hne : ∀ i : Q.B, (-simpleRoot i : Q.B →₀ ℝ) ≠ simpleRoot i := by
    intro i e
    have h2 := DFunLike.congr_fun e i
    rw [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h2
    norm_num at h2
  have hc : ∀ i : Q.B, ¬ Compat Q.chi (-simpleRoot i) (simpleRoot i) := fun i h => h1 i ((F49.C1Api.compat_neg_simple Q.cs Q.chi i _ (hp i)).1 h)
  have hRa := F60.Rot.rphi_mem_aPos Q.cs Q.chi ha
  obtain ⟨k, i, hk⟩ := (F49.rot_neg Q.cs Q.chi).1 (Rphi Q.chi a) hRa
  have hk1 : Rphi Q.chi ((Rphi Q.chi)^[k] a) = -simpleRoot i := by
    rw [← Function.iterate_succ_apply' (Rphi Q.chi), Function.iterate_succ_apply]; exact hk
  intro hcon
  have hak := F49.C1Api.iterate_mem Q.cs Q.chi ha k
  have hcon' : (Rphi Q.chi)^[k] a = -simpleRoot i ∨ Compat Q.chi ((Rphi Q.chi)^[k] a) (-simpleRoot i) := by
    rcases hcon with h | h
    · left; rw [← hk]; exact congrArg _ h
    · right; rw [← hk]; exact (F60.Rot.compat_iterate_iff Q.cs Q.chi k _ ha _ hRa).2 h
  cases hcol : Q.chi.colour i with
  | false =>
    have e : (Rphi Q.chi)^[k] a = simpleRoot i := by
      refine F49.C1Api.iterate_injOn Q.cs Q.chi 1 hak (hp i) ?_
      change Rphi Q.chi ((Rphi Q.chi)^[k] a) = Rphi Q.chi (simpleRoot i)
      rw [hk1, F44.Vert.rphi_white Q.chi hcol]
    rw [e] at hcon'
    rcases hcon' with h | h
    · exact hne i h.symm
    · exact hc i ((F44.Bridge.compat_symm Q.cs Q.irr Q.chi (hp i) (hn i) (Ne.symm (hne i))).1 h)
  | true =>
    have h3 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := F44.Vert.rphi_black Q.chi hcol
    have h4 : Rphi Q.chi ((Rphi Q.chi)^[k] a) = -simpleRoot i := hk1
    rcases hcon' with h | h
    · rw [h, h3] at h4; exact hne i h4.symm
    · -- push the pair one step further
      have h5 := (F60.Rot.compat_rphi_iff Q.cs Q.chi _ hak _ (hn i)).2 h
      rw [h4, h3] at h5
      exact hc i h5

end Level

section Sign

variable (Q : CoxFactor)

/-- the half turn changes the sign of the point -/
theorem half_pt (heven : Even Q.chi.order) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ((Rx Q.chi)^[(Q.chi.order + 2) / 2] v).pt = -v.pt := by
  rw [F47.half_cpf Q.cs Q.irr Q.chi (F52.Shared.l1_47 Q) heven v hv]

/-- **a fixed vertex of a row**: the rotation part is trivial or the half turn, and the sign of the point follows -/
theorem fix_pt (p : ℕ × Q.G) {w : CPFVtx Q.B} (hw : w ∈ verts (cpf Q.cs Q.chi)) (hf : rowT Q.chi p w = w) :
    (Q.chi.order + 2 ∣ p.1 ∧ F16.CoxeterSystem.geometricRepresentation Q.cs p.2 w.pt = w.pt) ∨
      (¬ Q.chi.order + 2 ∣ p.1 ∧ p.1 % (Q.chi.order + 2) = (Q.chi.order + 2) / 2 ∧ F16.CoxeterSystem.geometricRepresentation Q.cs p.2 w.pt = -w.pt) := by
  have hw' := F52.Shared.act_mem_verts Q p.2 hw
  have hf' : (Rx Q.chi)^[p.1] (act Q.cs p.2 w) = w := hf
  have hr : (Rphi Q.chi)^[p.1] w.root = w.root := by
    have h := congrArg CPFVtx.root hf'
    rwa [F52.Shared.rx_iter_root] at h
  have hd := lev_fix Q (F52.Shared.root_mem_aPos Q hw) hr
  rcases half_cases (by omega) hd with h | ⟨h1, h2⟩
  · left
    refine ⟨h, ?_⟩
    rw [F52.Shared.rx_iter_mod Q _ hw', Nat.mod_eq_zero_of_dvd h] at hf'
    exact congrArg CPFVtx.pt hf'
  · right
    refine ⟨fun h => ?_, h2, ?_⟩
    · rw [Nat.mod_eq_zero_of_dvd h] at h2; omega
    · have he : Even Q.chi.order := Nat.even_iff.2 (by omega)
      rw [F52.Shared.rx_iter_mod Q _ hw', h2] at hf'
      have h3 := congrArg CPFVtx.pt hf'
      rw [half_pt Q he hw'] at h3
      change -(F16.CoxeterSystem.geometricRepresentation Q.cs p.2 w.pt) = w.pt at h3
      rw [← h3, neg_neg]; rw [h3]

/-- **the sign rule**: a row that fixes a vertex `w` and maps a root `β`, not orthogonal to the point of `w`, to `ε β` -/
theorem fix_sign (p : ℕ × Q.G) {w : CPFVtx Q.B} (hw : w ∈ verts (cpf Q.cs Q.chi)) (hf : rowT Q.chi p w = w) {β : Q.B →₀ ℝ} {ε : ℝ}
    (hβ : F16.CoxeterSystem.geometricRepresentation Q.cs p.2 β = ε • β) (hne : F16.CoxeterMatrix.geometricForm Q.M β w.pt ≠ 0) :
    (Q.chi.order + 2 ∣ p.1 ∧ ε = 1) ∨ (¬ Q.chi.order + 2 ∣ p.1 ∧ ε = -1) := by
  have hinv := F16.Glue.geometricForm_geometricRepresentation Q.cs p.2 β w.pt
  rcases fix_pt Q p hw hf with ⟨h1, h2⟩ | ⟨h1, -, h2⟩
  · left
    refine ⟨h1, ?_⟩
    rw [hβ, h2, map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv
    exact mul_right_cancel₀ hne (by rw [one_mul]; exact hinv)
  · right
    refine ⟨h1, ?_⟩
    rw [hβ, h2, map_smul, map_neg, LinearMap.smul_apply, smul_eq_mul] at hinv
    exact mul_right_cancel₀ hne (by linarith)

/-- **two vertices that a row interchanges** have roots of one level -/
theorem swap_level (p : ℕ × Q.G) {w w' : CPFVtx Q.B} (hw : w ∈ verts (cpf Q.cs Q.chi)) (h1 : rowT Q.chi p w = w') (h2 : rowT Q.chi p w' = w)
    {β : Q.B →₀ ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hβ : F16.CoxeterSystem.geometricRepresentation Q.cs p.2 β = ε • β)
    (hne : F16.CoxeterMatrix.geometricForm Q.M β w.pt ≠ 0) :
    w.root = w'.root ∨ (Compat Q.chi w.root w'.root ∧ Compat Q.chi w'.root w.root) := by
  have h3 : rowT Q.chi (p.1 + p.1, p.2 * p.2) w = w := by rw [rowT_mul Q p p hw, h1, h2]
  have h4 : F16.CoxeterSystem.geometricRepresentation Q.cs (p.2 * p.2) β = (1 : ℝ) • β := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hβ, map_smul, hβ, smul_smul]
    rcases hε with rfl | rfl <;> norm_num
  have h5 : Q.chi.order + 2 ∣ 2 * p.1 := by
    rcases fix_sign Q (p.1 + p.1, p.2 * p.2) hw h3 h4 hne with ⟨h6, -⟩ | ⟨-, h6⟩
    · rw [two_mul]; exact h6
    · norm_num at h6
  obtain ⟨l, ⟨hl, hal⟩, -⟩ := (F44.levels_L1 Q).2.1 w.root (F52.Shared.root_mem_aPos Q hw)
  have h7 := lev_iter Q hl hal p.1
  have h8 : (l + 2 * p.1) % (Q.chi.order + 2) = l := by
    obtain ⟨m, hm⟩ := h5
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [h8] at h7
  have h9 : w'.root = (Rphi Q.chi)^[p.1] w.root := by
    rw [← h1]
    exact F52.Shared.rx_iter_root Q p.1 (act Q.cs p.2 w)
  rw [h9]
  exact same_lev Q hal h7

end Sign

section Link

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

include h in
/-- each vertex of the link is moved by the stabiliser of `t` to the coset of `t` -/
theorem to_coset {u0 : Q.G} {f0 : Finset (Q.B →₀ ℝ)}
    (hu0 : ∀ v : CPFVtx Q.B, v ∈ t ↔ ∃ a ∈ f0, (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs u0 (xv Q.chi a)⟩ : CPFVtx Q.B) = v)
    {x : CPFVtx Q.B} (hx : x ∈ verts (link (cpf Q.cs Q.chi) t)) :
    insert x.root f0 ∈ gammaC Q.chi ∧ ∃ γ : ∀ k, (pres.Q k).G,
      act Q.cs (pelt pres γ) x = ⟨x.root, F16.CoxeterSystem.geometricRepresentation Q.cs u0 (xv Q.chi x.root)⟩ := by
  classical
  have h1 := ((F1.Sphere.mem_link _ _ _).1 ((F18.JoinApi.mem_verts_iff _ _).1 hx)).2.2
  obtain ⟨f1, hf1, u1, hu1⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).1 h1
  have hmem : ∀ r ∈ ({x} ∪ t : Finset (CPFVtx Q.B)), r.root ∈ f1 ∧ r.pt = F16.CoxeterSystem.geometricRepresentation Q.cs u1 (xv Q.chi r.root) := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := (hu1 r).1 hr
    exact ⟨ha, rfl⟩
  have hact : ∀ r ∈ ({x} ∪ t : Finset (CPFVtx Q.B)), act Q.cs (u0 * u1⁻¹) r = ⟨r.root, F16.CoxeterSystem.geometricRepresentation Q.cs u0 (xv Q.chi r.root)⟩ := by
    intro r hr
    apply F47.OptApi.cpfVtx_ext
    · rfl
    · change F16.CoxeterSystem.geometricRepresentation Q.cs (u0 * u1⁻¹) r.pt = _
      rw [(hmem r hr).2, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]
  have hst : u0 * u1⁻¹ ∈ stabF Q.cs t := by
    refine (F18.StabApi.mem_stabF_iff Q.cs Q.chi t h.mem _).2 fun r hr => ?_
    rw [hact r (Finset.mem_union_right _ hr)]
    obtain ⟨a, -, rfl⟩ := (hu0 r).1 hr
    rfl
  obtain ⟨γ, hγ⟩ := exists_pelt Q h.para hst
  refine ⟨?_, γ, by rw [hγ]; exact hact x (Finset.mem_union_left _ (Finset.mem_singleton_self x))⟩
  have hsub : insert x.root f0 ⊆ f1 := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (hmem x (Finset.mem_union_left _ (Finset.mem_singleton_self x))).1
    · exact (hmem _ (Finset.mem_union_right _ ((hu0 _).2 ⟨a, ha, rfl⟩))).1
  have h2 := (F16.CpfApi.mem_gammaC_iff Q.chi f1).1 hf1
  exact (F16.CpfApi.mem_gammaC_iff Q.chi _).2 ⟨hsub.trans h2.1, fun a ha b hb hab => h2.2 a (hsub ha) b (hsub hb) hab⟩

include h in
/-- **roots over one component**: if the roots of `Φ v` and `Φ v'` are equal or compatible, so are the roots of `v` and `v'` in the component -/
theorem root_link (c : Fin pres.r) {v v' : CPFVtx (pres.Q c).B} (hv : v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi))
    (hv' : v' ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi))
    (hr : (Φ (toLex ⟨c, v⟩)).root = (Φ (toLex ⟨c, v'⟩)).root ∨
      (Compat Q.chi (Φ (toLex ⟨c, v⟩)).root (Φ (toLex ⟨c, v'⟩)).root ∧ Compat Q.chi (Φ (toLex ⟨c, v'⟩)).root (Φ (toLex ⟨c, v⟩)).root)) :
    v.root = v'.root ∨ Compat (pres.Q c).chi v.root v'.root := by
  classical
  obtain ⟨f0, hf0, u0, hu0⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi t).1 h.mem
  have hw := phi_link h c hv
  have hw' := phi_link h c hv'
  obtain ⟨hf1, γ, hγ⟩ := to_coset h hu0 hw
  obtain ⟨hf2, γ', hγ'⟩ := to_coset h hu0 hw'
  have hz : ∀ (γ : ∀ k, (pres.Q k).G) (x : CPFVtx (pres.Q c).B), x ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) →
      act Q.cs (pelt pres γ) (Φ (toLex ⟨c, x⟩)) = Φ (toLex ⟨c, act (pres.Q c).cs (γ c) x⟩) := by
    intro γ x hx
    rw [← h.eqv _ _ ((F49.ProdApi.mem_verts_cpfP c x).2 hx)]
    rfl
  rw [hz γ v hv] at hγ
  rw [hz γ' v' hv'] at hγ'
  set a := (Φ (toLex ⟨c, v⟩)).root with ha
  set a' := (Φ (toLex ⟨c, v'⟩)).root with ha'
  have hv1 := F52.Shared.act_mem_verts (pres.Q c) (γ c) hv
  have hv1' := F52.Shared.act_mem_verts (pres.Q c) (γ' c) hv'
  have g1 := (F16.CpfApi.mem_gammaC_iff Q.chi _).1 hf1
  have g2 := (F16.CpfApi.mem_gammaC_iff Q.chi _).1 hf2
  have hf : insert a (insert a' f0) ∈ gammaC Q.chi := by
    refine (F16.CpfApi.mem_gammaC_iff Q.chi _).2 ⟨?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact g1.1 (Finset.mem_insert_self _ _)
      · exact g2.1 hb
    · intro b hb b' hb' hbb
      rcases Finset.mem_insert.1 hb with rfl | hb1
      · rcases Finset.mem_insert.1 hb' with rfl | hb1'
        · exact absurd rfl hbb
        · rcases Finset.mem_insert.1 hb1' with rfl | hb2'
          · rcases hr with hr | hr
            · exact absurd hr hbb
            · exact hr.1
          · exact g1.2 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hb2') hbb
      · rcases Finset.mem_insert.1 hb' with rfl | hb1'
        · rcases Finset.mem_insert.1 hb1 with rfl | hb2
          · rcases hr with hr | hr
            · exact absurd hr.symm hbb
            · exact hr.2
          · exact g1.2 _ (Finset.mem_insert_of_mem hb2) _ (Finset.mem_insert_self _ _) hbb
        · exact g2.2 _ hb1 _ hb1' hbb
  let s : Finset (CPFVtx (pres.Q c).B) := {act (pres.Q c).cs (γ c) v, act (pres.Q c).cs (γ' c) v'}
  have hsv : s ⊆ verts (cpf (pres.Q c).cs (pres.Q c).chi) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv1
    · rw [Finset.mem_singleton] at hx; rw [hx]; exact hv1'
  have himg : s.image (fun v => Φ (toLex ⟨c, v⟩)) =
      {(⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs u0 (xv Q.chi a)⟩ : CPFVtx Q.B), ⟨a', F16.CoxeterSystem.geometricRepresentation Q.cs u0 (xv Q.chi a')⟩} := by
    simp only [s]
    rw [Finset.image_insert, Finset.image_singleton, hγ, hγ']
  have hbig : s.image (fun v => Φ (toLex ⟨c, v⟩)) ∪ t ∈ cpf Q.cs Q.chi := by
    refine (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).2 ⟨_, hf, u0, fun x => ?_⟩
    rw [himg, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hu0]
    constructor
    · rintro ((rfl | rfl) | ⟨b, hb, rfl⟩)
      · exact ⟨a, Finset.mem_insert_self _ _, rfl⟩
      · exact ⟨a', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Or.inl (Or.inl rfl)
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨b, hb, rfl⟩
  have hlk : s.image (fun v => Φ (toLex ⟨c, v⟩)) ∈ link (cpf Q.cs Q.chi) t := by
    refine (F1.Sphere.mem_link _ _ _).2 ⟨(F16.CpfApi.cpf_isComplex Q.cs Q.chi).2 _ hbig _ Finset.subset_union_left, ?_, hbig⟩
    rw [Finset.disjoint_left]
    intro x hx hxt
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h5 := ((F1.Sphere.mem_link _ _ _).1 ((F18.JoinApi.mem_verts_iff _ _).1 (phi_link h c (hsv hy)))).2.1
    exact Finset.disjoint_left.1 h5 (Finset.mem_singleton_self _) hxt
  have hs := (phi_face h c s hsv).2 hlk
  have hg := (F67.A3Set.mem_gammaC_iff_exists (pres.Q c) (s.image CPFVtx.root)).2 ⟨s, hs, rfl⟩
  have hg' := (F16.CpfApi.mem_gammaC_iff (pres.Q c).chi _).1 hg
  by_cases hvv : v.root = v'.root
  · exact Or.inl hvv
  · refine Or.inr (hg'.2 _ ?_ _ ?_ hvv)
    · exact Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩
    · exact Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩

end Link

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Base

variable (Q : CoxFactor)

/-- the vertex over `-α_i` at the coset of `1` -/
noncomputable def vm (i : Q.B) : CPFVtx Q.B := ⟨-simpleRoot i, xv Q.chi (-simpleRoot i)⟩

theorem vm_mem (i : Q.B) : vm Q i ∈ verts (cpf Q.cs Q.chi) := by
  have h := F44.Vert.mk_mem_verts Q.cs Q.chi (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) 1
  rw [F16.Glue.geometricRepresentation_one_apply] at h
  exact h

/-- the orbit of the base vertex -/
noncomputable def om (i : Q.B) (m : ℕ) : CPFVtx Q.B := (Rx Q.chi)^[m] (vm Q i)

theorem om_mem (i : Q.B) (m : ℕ) : om Q i m ∈ verts (cpf Q.cs Q.chi) := F52.Shared.rx_iter_mem_verts Q m (vm_mem Q i)

theorem om_mod (i : Q.B) {m m' : ℕ} (h : m % (Q.chi.order + 2) = m' % (Q.chi.order + 2)) : om Q i m = om Q i m' := by
  unfold om
  rw [F52.Shared.rx_iter_mod Q m (vm_mem Q i), F52.Shared.rx_iter_mod Q m' (vm_mem Q i), h]

theorem om_add (i : Q.B) (k m : ℕ) : (Rx Q.chi)^[k] (om Q i m) = om Q i (k + m) := by
  unfold om; rw [Function.iterate_add_apply]

theorem om_succ (i : Q.B) (m : ℕ) : om Q i (m + 1) = Rx Q.chi (om Q i m) := by
  unfold om; rw [Function.iterate_succ_apply']

theorem om_act (i : Q.B) (g : Q.G) (m : ℕ) : act Q.cs g (om Q i m) = (Rx Q.chi)^[m] (act Q.cs g (vm Q i)) := by
  unfold om; rw [F52.Shared.rx_iter_act Q m g _ (vm_mem Q i)]

/-- `s_i` moves each vertex of the orbit -/
theorem om_moved (i : Q.B) (m : ℕ) : act Q.cs (Q.cs.simple i) (om Q i m) ≠ om Q i m := by
  intro h
  rw [om_act] at h
  have h1 : act Q.cs (Q.cs.simple i) (vm Q i) = vm Q i :=
    (F52.Shared.rx_iter_isSimpAut Q m).1.injOn (F52.Shared.act_mem_verts Q _ (vm_mem Q i)) (vm_mem Q i) h
  have h2 : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) (xv Q.chi (-simpleRoot i)) = xv Q.chi (-simpleRoot i) := congrArg CPFVtx.pt h1
  rw [F16.Glue.geometricRepresentation_simple_apply, sub_eq_self] at h2
  have h3 := F44.Orth.form_xv_self Q.cs Q.chi (-simpleRoot i)
  rw [map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, neg_neg, F16.Glue.geometricForm_simpleRoot_self] at h3
  rcases smul_eq_zero.1 h2 with h4 | h4
  · linarith
  · exact F16.Glue.simpleRoot_ne_zero i h4

theorem dact_vm {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (i : Q.B) : dact D (vm Q i) = vm Q (D i) := by
  have e : Finsupp.mapDomain D (-simpleRoot i : Q.B →₀ ℝ) = -simpleRoot (D i) := by
    rw [F47.Shared.mapDomain_neg]
    unfold simpleRoot
    rw [Finsupp.mapDomain_single]
  apply F47.OptApi.cpfVtx_ext
  · exact e
  · change Finsupp.mapDomain D (xv Q.chi (-simpleRoot i)) = xv Q.chi (-simpleRoot (D i))
    rw [F47.Shared.l0_xv Q.cs Q.chi D hD.1 hD.2, e]

theorem dact_om {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (i : Q.B) (m : ℕ) : dact D (om Q i m) = om Q (D i) m := by
  unfold om; rw [F52.Shared.dact_rx_iter Q hD m (vm_mem Q i), dact_vm Q hD]

/-- the shift of `S` on the orbit of `i`: `0` for white, `1` for black -/
def e0 (i : Q.B) : ℕ := if Q.chi.colour i then 1 else 0

theorem sx_vm (i : Q.B) : Sx Q.chi (vm Q i) = om Q i (e0 Q i) := by
  have hS := F44.sx_eq Q.cs Q.chi _ (vm_mem Q i)
  unfold e0
  cases hc : Q.chi.colour i with
  | false =>
    rw [hS]
    change _ = vm Q i
    apply F47.OptApi.cpfVtx_ext
    · exact F44.Vert.sphi_white Q.chi hc
    · exact ite_eq_left ⟨i, hc, rfl⟩
  | true =>
    have hR := (F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ (vm_mem Q i)).1
    rw [hS]
    change _ = Rx Q.chi (vm Q i)
    rw [hR]
    apply F47.OptApi.cpfVtx_ext
    · exact (F44.Vert.sphi_black_neg Q.chi hc).trans (F44.Vert.rphi_black Q.chi hc).symm
    · have hn : ¬ ∃ j, Q.chi.colour j = false ∧ (vm Q i).root = -simpleRoot j := by
        rintro ⟨j, hj, hij⟩
        have hij' : i = j := F44.Vert.simpleRoot_injective (neg_injective hij)
        rw [← hij', hc] at hj
        exact Bool.noConfusion hj
      exact (ite_eq_right hn).trans (ite_eq_left (Or.inr ⟨i, hc, rfl⟩)).symm

/-- `S` reverses the orbit -/
theorem sx_om (i : Q.B) {n m' : ℕ} (h : (n + m') % (Q.chi.order + 2) = e0 Q i % (Q.chi.order + 2)) : Sx Q.chi (om Q i n) = om Q i m' := by
  refine (F52.Shared.rx_iter_isSimpAut Q n).1.injOn (F52.Shared.sx_mem_verts Q (om_mem Q i n)) (om_mem Q i m') ?_
  rw [om_add]
  change (Rx Q.chi)^[n] (Sx Q.chi ((Rx Q.chi)^[n] (vm Q i))) = _
  rw [F52.Shared.rx_iter_sx_rx_iter Q n (vm_mem Q i), sx_vm]
  exact om_mod Q i h.symm

/-- `S R^k D` reverses the orbit of a node that `D` fixes -/
theorem srd_om {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {i : Q.B} (hi : D i = i) (k : ℕ) {m m' : ℕ}
    (h : (m + m') % (Q.chi.order + 2) = (e0 Q i + (Q.chi.order + 1) * k) % (Q.chi.order + 2)) :
    Sx Q.chi ((Rx Q.chi)^[k] (dact D (om Q i m))) = om Q i m' := by
  rw [dact_om Q hD, hi, om_add]
  apply sx_om
  have h1 : (k + (m + m')) % (Q.chi.order + 2) = (k + (e0 Q i + (Q.chi.order + 1) * k)) % (Q.chi.order + 2) := Nat.ModEq.add_left k h
  rw [← add_assoc] at h1
  rw [h1]
  have h2 : k + (e0 Q i + (Q.chi.order + 1) * k) = e0 Q i + (Q.chi.order + 2) * k := by ring
  rw [h2, Nat.add_mul_mod_self_left]

/-- the half turn on the orbit of a node that the opposition fixes is the longest element -/
theorem om_half (heven : Even Q.chi.order) {i : Q.B} (hi : F52.Shared.oppPerm Q i = i) (m : ℕ) :
    act Q.cs (longest Q.cs Set.univ) (om Q i m) = om Q i (m + (Q.chi.order + 2) / 2) := by
  have h1 := F52.Shared.half_vert Q heven (vm_mem Q i)
  rw [dact_vm Q (F52.Shared.oppPerm_isColDiag Q heven), hi] at h1
  rw [om_act, ← h1]
  unfold om; rw [Function.iterate_add_apply]

end Base

section NoRefl

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

/-- the root of the reflection `ι_c(s_i)` -/
noncomputable def bet (Q : CoxFactor) (pres : ParaPres Q.B Q.G) (c : Fin pres.r) (i : (pres.Q c).B) : Q.B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c i))

include h in
theorem bet_refl (c : Fin pres.r) (i : (pres.Q c).B) (v : Q.B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (pres.iota c ((pres.Q c).cs.simple i)) v =
      v - (2 * F16.CoxeterMatrix.geometricForm Q.M (bet Q pres c i) v) • bet Q pres c i := by
  rw [refl_apply h.para]
  have e := F16.Glue.geometricForm_geometricRepresentation Q.cs pres.y (simpleRoot (pres.e c i)) (F16.CoxeterSystem.geometricRepresentation Q.cs pres.y⁻¹ v)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at e
  unfold bet
  rw [e]

theorem bet_self (c : Fin pres.r) (i : (pres.Q c).B) : F16.CoxeterMatrix.geometricForm Q.M (bet Q pres c i) (bet Q pres c i) = 1 :=
  F16.Glue.geometricForm_root_self Q.cs pres.y (pres.e c i)

include h in
/-- an element that commutes with the reflection maps its root to `± ` itself -/
theorem bet_sign (c : Fin pres.r) (i : (pres.Q c).B) {u : Q.G} (hu : u * pres.iota c ((pres.Q c).cs.simple i) * u⁻¹ = pres.iota c ((pres.Q c).cs.simple i)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ F16.CoxeterSystem.geometricRepresentation Q.cs u (bet Q pres c i) = ε • bet Q pres c i := by
  have h1 := bet_refl h c i (F16.CoxeterSystem.geometricRepresentation Q.cs u (bet Q pres c i))
  have h2 := bet_refl h c i (bet Q pres c i)
  rw [bet_self] at h2
  have h3 : pres.iota c ((pres.Q c).cs.simple i) * u = u * pres.iota c ((pres.Q c).cs.simple i) := by
    conv_lhs => rw [← hu]
    group
  rw [← F16.Glue.geometricRepresentation_mul_apply, h3, F16.Glue.geometricRepresentation_mul_apply, h2] at h1
  set b := bet Q pres c i with hb
  set b' := F16.CoxeterSystem.geometricRepresentation Q.cs u b with hb'
  have h4 : b' = (F16.CoxeterMatrix.geometricForm Q.M b b') • b := by
    have h5 : F16.CoxeterSystem.geometricRepresentation Q.cs u (b - (2 * 1 : ℝ) • b) = -b' := by
      have : b - (2 * 1 : ℝ) • b = -b := by module
      rw [this, map_neg]
    rw [h5] at h1
    have h6 : (2 : ℝ) • b' = (2 : ℝ) • ((F16.CoxeterMatrix.geometricForm Q.M b b') • b) := by
      rw [smul_smul, two_smul]
      nth_rewrite 1 [← sub_neg_eq_add]
      rw [h1]; abel
    exact smul_right_injective _ (two_ne_zero) h6
  refine ⟨F16.CoxeterMatrix.geometricForm Q.M b b', ?_, h4⟩
  have h7 := F16.Glue.geometricForm_geometricRepresentation Q.cs u b b
  rw [← hb', bet_self c i] at h7
  rw [h4] at h7
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h7
  rw [bet_self c i] at h7
  rw [mul_one] at h7
  exact mul_self_eq_one_iff.1 h7

include h in
/-- the point of a vertex of the orbit is not orthogonal to the root -/
theorem bet_pair (c : Fin pres.r) (i : (pres.Q c).B) (m : ℕ) :
    F16.CoxeterMatrix.geometricForm Q.M (bet Q pres c i) (Φ (toLex ⟨c, om (pres.Q c) i m⟩)).pt ≠ 0 := by
  intro h0
  have h1 := bet_refl h c i (Φ (toLex ⟨c, om (pres.Q c) i m⟩)).pt
  rw [h0, mul_zero, zero_smul, sub_zero] at h1
  refine om_moved (pres.Q c) i m (phi_inj h c (F52.Shared.act_mem_verts _ _ (om_mem _ i m)) (om_mem _ i m) ?_)
  rw [phi_act h c _ (om_mem _ i m)]
  exact F47.OptApi.cpfVtx_ext rfl h1

variable (c : Fin pres.r) {p : ℕ × Q.G} {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
  (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩))
  (i : (pres.Q c).B) (hs : p.2 * pres.iota c ((pres.Q c).cs.simple i) * p.2⁻¹ = pres.iota c ((pres.Q c).cs.simple i))

include h hL hs in
/-- **no return map interchanges two neighbours of the orbit** -/
theorem no_swap {m : ℕ} (h1 : L (om (pres.Q c) i m) = om (pres.Q c) i (m + 1)) (h2 : L (om (pres.Q c) i (m + 1)) = om (pres.Q c) i m) : False := by
  obtain ⟨ε, hε, hβ⟩ := bet_sign h c i hs
  have hm := om_mem (pres.Q c) i m
  have hm' := om_mem (pres.Q c) i (m + 1)
  have h3 := swap_level Q p (lk_vX (phi_link h c hm)) ((hL _ hm).2.trans (by rw [h1])) ((hL _ hm').2.trans (by rw [h2])) hε hβ (bet_pair h c i m)
  have h4 := root_link h c hm hm' h3
  rw [om_succ, F52.Shared.rx_root] at h4
  exact exch (pres.Q c) (F52.Shared.root_mem_aPos _ hm) h4

include h hL hs in

theorem no_refl (e : ℕ)
    (hr : ∀ m m' : ℕ, (m + m') % ((pres.Q c).chi.order + 2) = e % ((pres.Q c).chi.order + 2) → L (om (pres.Q c) i m) = om (pres.Q c) i m')
    (hθ : Even (pres.Q c).chi.order → Even e → F52.Shared.oppPerm (pres.Q c) i = i) : False := by
  -- the case of a neighbouring pair
  have odd : ∀ (p : ℕ × Q.G) (L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B),
      (∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
        L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩)) →
      p.2 * pres.iota c ((pres.Q c).cs.simple i) * p.2⁻¹ = pres.iota c ((pres.Q c).cs.simple i) → ∀ e m : ℕ,
      (∀ m m' : ℕ, (m + m') % ((pres.Q c).chi.order + 2) = e % ((pres.Q c).chi.order + 2) → L (om (pres.Q c) i m) = om (pres.Q c) i m') →
      (2 * m + 1) % ((pres.Q c).chi.order + 2) = e % ((pres.Q c).chi.order + 2) → False := by
    intro p L hL hs e m hr hm
    refine no_swap h c hL i hs (m := m) (hr _ _ ?_) (hr _ _ ?_)
    · rw [← hm]; congr 1; ring
    · rw [← hm]; congr 1; ring
  rcases Nat.even_or_odd (pres.Q c).chi.order with hN | hN
  · rcases Nat.even_or_odd' e with ⟨m0, rfl | rfl⟩
    · -- both the map and its product with the longest element fix a vertex
      have hi := hθ hN ⟨m0, by ring⟩
      have h1 : L (om (pres.Q c) i m0) = om (pres.Q c) i m0 := hr _ _ (by rw [two_mul])
      obtain ⟨ε, hε, hβ⟩ := bet_sign h c i hs
      let w0 := longest (pres.Q c).cs Set.univ
      let p' : ℕ × Q.G := (p.1 + 0, p.2 * pres.iota c w0)
      let L' : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B := fun v => L (act (pres.Q c).cs w0 v)
      have hww : w0 * w0 = 1 := F52.Shared.longest_mul_self (pres.Q c)
      have hL' : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
          L' v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p' (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L' v⟩) := by
        intro v hv
        have hv' := F52.Shared.act_mem_verts (pres.Q c) w0 hv
        refine ⟨(hL _ hv').1, ?_⟩
        rw [rowT_mul Q p (0, pres.iota c w0) (lk_vX (phi_link h c hv)), ← (hL _ hv').2, phi_act h c w0 hv]
        rfl
      have hs' : p'.2 * pres.iota c ((pres.Q c).cs.simple i) * p'.2⁻¹ = pres.iota c ((pres.Q c).cs.simple i) := by
        have h2 := F52.Shared.longest_conj_simple (pres.Q c) i
        rw [hi] at h2
        have h3 : w0⁻¹ = w0 := inv_eq_of_mul_eq_one_right hww
        change p.2 * pres.iota c w0 * pres.iota c ((pres.Q c).cs.simple i) * (p.2 * pres.iota c w0)⁻¹ = _
        have h4 : p.2 * pres.iota c w0 * pres.iota c ((pres.Q c).cs.simple i) * (p.2 * pres.iota c w0)⁻¹ =
            p.2 * pres.iota c (w0 * (pres.Q c).cs.simple i * w0⁻¹) * p.2⁻¹ := by
          rw [map_mul, map_mul, map_inv]; group
        rw [h4, h3, h2]; exact hs
      have hr' : ∀ m m' : ℕ, (m + m') % ((pres.Q c).chi.order + 2) = (2 * m0 + ((pres.Q c).chi.order + 2) / 2) % ((pres.Q c).chi.order + 2) →
          L' (om (pres.Q c) i m) = om (pres.Q c) i m' := by
        intro m m' hm
        change L (act (pres.Q c).cs w0 (om (pres.Q c) i m)) = _
        rw [om_half (pres.Q c) hN hi]
        apply hr
        obtain ⟨a, ha⟩ := hN
        have h5 : (m + m' + ((pres.Q c).chi.order + 2) / 2) % ((pres.Q c).chi.order + 2) =
            (2 * m0 + ((pres.Q c).chi.order + 2) / 2 + ((pres.Q c).chi.order + 2) / 2) % ((pres.Q c).chi.order + 2) := Nat.ModEq.add_right _ hm
        have h6 : 2 * m0 + ((pres.Q c).chi.order + 2) / 2 + ((pres.Q c).chi.order + 2) / 2 = 2 * m0 + ((pres.Q c).chi.order + 2) := by omega
        rw [h6, Nat.add_mod_right] at h5
        rw [← h5]; congr 1; ring
      rcases Nat.even_or_odd' (((pres.Q c).chi.order + 2) / 2) with ⟨m1, hm1 | hm1⟩
      · have h2 : L' (om (pres.Q c) i (m0 + m1)) = om (pres.Q c) i (m0 + m1) := hr' _ _ (by rw [hm1, show m0 + m1 + (m0 + m1) = 2 * m0 + 2 * m1 by ring])
        have hβ' : F16.CoxeterSystem.geometricRepresentation Q.cs p'.2 (bet Q pres c i) = (-ε) • bet Q pres c i := by
          change F16.CoxeterSystem.geometricRepresentation Q.cs (p.2 * pres.iota c w0) (bet Q pres c i) = _
          have h3 := F52.Shared.iota_transport Q.cs Q.chi t pres h.para c w0 (simpleRoot i)
          have h4 : Finsupp.mapDomain (pres.e c) (simpleRoot i : (pres.Q c).B →₀ ℝ) = simpleRoot (pres.e c i) := by
            unfold simpleRoot; rw [Finsupp.mapDomain_single]
          have h5 : F16.CoxeterSystem.geometricRepresentation (pres.Q c).cs w0 (simpleRoot i) = -simpleRoot i := by
            have h6 := F52.Shared.neg_longest_eq_mapDomain (pres.Q c) (simpleRoot i)
            have h7 : Finsupp.mapDomain (F52.Shared.oppPerm (pres.Q c)) (simpleRoot i : (pres.Q c).B →₀ ℝ) = simpleRoot i := by
              unfold simpleRoot; rw [Finsupp.mapDomain_single, hi]
            rw [h7] at h6
            exact neg_eq_iff_eq_neg.1 h6
          rw [h5, F47.Shared.mapDomain_neg, h4, map_neg] at h3
          rw [F16.Glue.geometricRepresentation_mul_apply]
          unfold bet at hβ ⊢
          rw [h3, map_neg, hβ, neg_smul]
        have f1 := fix_sign Q p (lk_vX (phi_link h c (om_mem _ i m0))) ((hL _ (om_mem _ i m0)).2.trans (by rw [h1])) hβ (bet_pair h c i m0)
        have f2 := fix_sign Q p' (lk_vX (phi_link h c (om_mem _ i (m0 + m1)))) ((hL' _ (om_mem _ i (m0 + m1))).2.trans (by rw [h2])) hβ' (bet_pair h c i (m0 + m1))
        change ((_ ∣ p.1 + 0) ∧ _) ∨ ((¬ _ ∣ p.1 + 0) ∧ _) at f2
        rw [add_zero] at f2
        rcases f1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases f2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · rw [a2] at b2; norm_num at b2
        · exact b1 a1
        · exact a1 b1
        · rw [a2] at b2; norm_num at b2
      · exact odd p' L' hL' hs' _ (m0 + m1) hr' (by rw [hm1, show 2 * (m0 + m1) + 1 = 2 * m0 + (2 * m1 + 1) by ring])
    · exact odd p L hL hs _ m0 hr rfl
  · obtain ⟨a, ha⟩ := hN
    refine odd p L hL hs e ((a + 2) * (e + 2 * a + 2)) hr ?_
    have h1 : 2 * ((a + 2) * (e + 2 * a + 2)) + 1 = e + ((pres.Q c).chi.order + 2) * (e + 2 * a + 3) := by rw [ha]; ring
    rw [h1, Nat.add_mul_mod_self_left]

end NoRefl

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem colDiag_mul {Q : CoxFactor} {D D' : Equiv.Perm Q.B} (hD : IsColDiag Q D) (hD' : IsColDiag Q D') : IsColDiag Q (D * D') :=
  ⟨fun i i' => (hD.1 _ _).trans (hD'.1 i i'), fun i => (hD.2 _).trans (hD'.2 i)⟩

theorem colDiag_one (Q : CoxFactor) : IsColDiag Q 1 := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem colDiag_pow {Q : CoxFactor} {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (n : ℕ) : IsColDiag Q (D ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact colDiag_one Q
  | succ n ih => rw [pow_succ]; exact colDiag_mul ih hD

/-- the square of `S R^k D` is `D²` -/
theorem srd_sq (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (k : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Sx Q.chi ((Rx Q.chi)^[k] (dact D (Sx Q.chi ((Rx Q.chi)^[k] (dact D v))))) = dact (D * D) v := by
  have h1 := F52.Shared.dact_mem_verts Q hD hv
  have h2 := F52.Shared.rx_iter_mem_verts Q k h1
  have h3 := F52.Shared.dact_mem_verts Q hD h1
  rw [F52.Shared.dact_sx Q hD h2, F52.Shared.dact_rx_iter Q hD k h1, F52.Shared.rx_iter_sx_rx_iter Q k h3, F52.Shared.sx_sx Q h3, F52.Shared.dact_mul]

/-- the odd powers of `S R^k D` -/
theorem srd_odd (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (k : ℕ) {L : CPFVtx Q.B → CPFVtx Q.B}
    (hf : ∀ v ∈ verts (cpf Q.cs Q.chi), L v = Sx Q.chi ((Rx Q.chi)^[k] (dact D v))) (a : ℕ) :
    ∀ v ∈ verts (cpf Q.cs Q.chi), L^[2 * a + 1] v = Sx Q.chi ((Rx Q.chi)^[k] (dact (D ^ (2 * a + 1)) v)) := by
  have hmem : ∀ (D : Equiv.Perm Q.B), IsColDiag Q D → ∀ v ∈ verts (cpf Q.cs Q.chi), Sx Q.chi ((Rx Q.chi)^[k] (dact D v)) ∈ verts (cpf Q.cs Q.chi) :=
    fun D hD v hv => F52.Shared.sx_mem_verts Q (F52.Shared.rx_iter_mem_verts Q k (F52.Shared.dact_mem_verts Q hD hv))
  induction a with
  | zero => intro v hv; rw [mul_zero, zero_add, pow_one]; exact hf v hv
  | succ a ih =>
    intro v hv
    have e : 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 := by ring
    have hDn := colDiag_pow hD (2 * a + 1)
    have h1 := F52.Shared.dact_mem_verts Q hDn hv
    have h2 := F52.Shared.rx_iter_mem_verts Q k h1
    rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply', ih v hv, hf _ (hmem _ hDn v hv), hf _ (hmem _ hD _ (hmem _ hDn v hv)),
      srd_sq Q hD k (hmem _ hDn v hv), F52.Shared.dact_sx Q (colDiag_mul hD hD) h2, F52.Shared.dact_rx_iter Q (colDiag_mul hD hD) k h1, ← F52.Shared.dact_mul]
    congr 3
    rw [pow_succ' D (2 * a + 1 + 1), pow_succ' D (2 * a + 1), mul_assoc]

section Returns

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

include h in
/-- the product with an element of the factor -/
theorem ret_mul (c : Fin pres.r) {p : ℕ × Q.G} {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
    (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩)) (g : (pres.Q c).G) :
    ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L (act (pres.Q c).cs g v) ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧
      rowT Q.chi (p.1 + 0, p.2 * pres.iota c g) (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L (act (pres.Q c).cs g v)⟩) := by
  intro v hv
  have hv' := F52.Shared.act_mem_verts (pres.Q c) g hv
  refine ⟨(hL _ hv').1, ?_⟩
  rw [rowT_mul Q p (0, pres.iota c g) (lk_vX (phi_link h c hv)), ← (hL _ hv').2, phi_act h c g hv]
  rfl

include h in
/-- the powers -/
theorem ret_pow (c : Fin pres.r) {p : ℕ × Q.G} {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
    (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩)) (r : ℕ) :
    ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L^[r] v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧
      rowT Q.chi (powP p r) (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L^[r] v⟩) := by
  intro v hv
  rw [← rowT_pow p r (lk_vX (phi_link h c hv))]
  induction r with
  | zero => exact ⟨hv, rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
    exact hL _ ih.1

include h in
/-- the product keeps `t` -/
theorem keep_mul (c : Fin pres.r) {p : ℕ × Q.G} (hT : t.image (rowT Q.chi p) = t) (g : (pres.Q c).G) :
    t.image (rowT Q.chi (p.1 + 0, p.2 * pres.iota c g)) = t := by
  conv_rhs => rw [← hT]
  refine Finset.image_congr fun v hv => ?_
  have hvX := face_verts Q h.mem hv
  rw [rowT_mul Q p (0, pres.iota c g) hvX]
  congr 1
  exact (F18.StabApi.mem_stabF_iff Q.cs Q.chi t h.mem _).1 (iota_mem Q h.para c g) v hv

/-- `u` normalises the factor `P_c` -/
def Nm (pres : ParaPres Q.B Q.G) (c : Fin pres.r) (u : Q.G) : Prop := ∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g'

theorem nm_mul {c : Fin pres.r} {u u' : Q.G} (hu : Nm pres c u) (hu' : Nm pres c u') : Nm pres c (u * u') := by
  intro g
  obtain ⟨g1, h1⟩ := hu' g
  obtain ⟨g2, h2⟩ := hu g1
  exact ⟨g2, by rw [← h2, ← h1]; group⟩

theorem nm_iota (c : Fin pres.r) (g : (pres.Q c).G) : Nm pres c (pres.iota c g) := fun x => ⟨g * x * g⁻¹, by rw [map_mul, map_mul, map_inv]⟩

theorem nm_pow {c : Fin pres.r} {u : Q.G} (hu : Nm pres c u) (r : ℕ) : Nm pres c (u ^ r) := by
  induction r with
  | zero => intro g; exact ⟨g, by rw [pow_zero]; group⟩
  | succ r ih => rw [pow_succ]; exact nm_mul ih hu

include h in
/-- **a return map is never `S R^k D q`** -/
theorem not_srd (c : Fin pres.r) {p : ℕ × Q.G} (hT : t.image (rowT Q.chi p) = t) (hp : Nm pres c p.2) {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
    (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩))
    (k : ℕ) {D : Equiv.Perm (pres.Q c).B} (hD : IsColDiag (pres.Q c) D) (q : (pres.Q c).G)
    (hf : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L v = Sx (pres.Q c).chi ((Rx (pres.Q c).chi)^[k] (dact D (act (pres.Q c).cs q v)))) : False := by
  classical
  -- remove `q`
  have hL1 := ret_mul h c hL q⁻¹
  have hT1 := keep_mul h c hT q⁻¹
  have hp1 : Nm pres c (p.2 * pres.iota c q⁻¹) := nm_mul hp (nm_iota c _)
  have hf1 : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), (fun v => L (act (pres.Q c).cs q⁻¹ v)) v = Sx (pres.Q c).chi ((Rx (pres.Q c).chi)^[k] (dact D v)) := by
    intro v hv
    change L (act (pres.Q c).cs q⁻¹ v) = _
    rw [hf _ (F52.Shared.act_mem_verts _ _ hv), ← F52.Shared.act_mul, mul_inv_cancel, F52.Shared.act_one]
  generalize (fun v => L (act (pres.Q c).cs q⁻¹ v)) = L1 at hf1
  have hL1' : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L1 v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧
      rowT Q.chi (p.1 + 0, p.2 * pres.iota c q⁻¹) (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L1 v⟩) := by
    intro v hv
    have e : L (act (pres.Q c).cs q⁻¹ v) = L1 v := by
      rw [hf1 v hv, hf _ (F52.Shared.act_mem_verts _ _ hv), ← F52.Shared.act_mul, mul_inv_cancel, F52.Shared.act_one]
    rw [← e]; exact hL1 v hv
  -- pass to the odd power that makes the order of `D` a power of two
  obtain ⟨n, b, ⟨a, rfl⟩, hnb⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos D).ne'
  have hL2 := ret_pow h c hL1' (2 * a + 1)
  have hT2 := image_pow (p.1 + 0, p.2 * pres.iota c q⁻¹) (2 * a + 1) h.mem hT1
  have hp2 : Nm pres c (powP (p.1 + 0, p.2 * pres.iota c q⁻¹) (2 * a + 1)).2 := nm_pow hp1 _
  have hf2 := srd_odd (pres.Q c) hD k hf1 a
  have hD2 := colDiag_pow hD (2 * a + 1)
  have hD2n : (D ^ (2 * a + 1)) ^ 2 ^ n = 1 := by rw [← pow_mul, mul_comm, ← hnb, pow_orderOf_eq_one]
  generalize L1^[2 * a + 1] = L2 at hL2 hf2
  generalize powP (p.1 + 0, p.2 * pres.iota c q⁻¹) (2 * a + 1) = p2 at hL2 hT2 hp2
  generalize D ^ (2 * a + 1) = D2 at hf2 hD2 hD2n
  -- the tree
  have hG : (coxeterGraph (pres.Q c).M).IsTree := ⟨(pres.Q c).irr.2, F16.Glue.coxeterGraph_isAcyclic (pres.Q c).cs⟩
  have hadj : ∀ x y, (coxeterGraph (pres.Q c).M).Adj x y → (coxeterGraph (pres.Q c).M).Adj (D2 x) (D2 y) := by
    intro x y hxy
    rw [coxeterGraph, SimpleGraph.fromRel_adj] at hxy ⊢
    refine ⟨fun e => hxy.1 (D2.injective e), ?_⟩
    rw [hD2.1, hD2.1]; exact hxy.2
  have hcol : ∀ x y, (coxeterGraph (pres.Q c).M).Adj x y → (pres.Q c).chi.colour x ≠ (pres.Q c).chi.colour y :=
    fun x y hxy => F16.Glue.colour_ne_of_adj (pres.Q c).chi hxy
  obtain ⟨i0, hi0⟩ := tree_fixed hG (pres.Q c).chi.colour hcol D2 hadj hD2.2 n hD2n
  have hLa := ret_aut h c p2 hT2 hL2
  -- `p2` commutes with the reflection of a fixed node
  have hs : ∀ i, D2 i = i → p2.2 * pres.iota c ((pres.Q c).cs.simple i) * p2.2⁻¹ = pres.iota c ((pres.Q c).cs.simple i) := by
    intro i hi
    obtain ⟨g', hg'⟩ := hp2 ((pres.Q c).cs.simple i)
    rw [hg']
    congr 1
    refine F52.Shared.act_inj (fun cs' χ' u' hu' => F50.faithful_cpf cs' χ' u' hu') (pres.Q c) fun w hw => ?_
    obtain ⟨v, hv, rfl⟩ := hLa.1.surjOn hw
    have h1 := ret_semi h c p2 hL2 _ g' hg'.symm v hv
    have h2 := F52.Shared.dact_mem_verts (pres.Q c) hD2 hv
    rw [← h1, hf2 _ (F52.Shared.act_mem_verts _ _ hv), F52.Shared.dact_act (pres.Q c) hD2, F52.Shared.phiD_simple, hi, F52.Shared.rx_iter_act _ k _ _ h2,
      F52.Shared.sx_act _ _ (F52.Shared.rx_iter_mem_verts _ k h2), hf2 v hv]
  have hr : ∀ i, D2 i = i → ∀ m m' : ℕ, (m + m') % ((pres.Q c).chi.order + 2) = (e0 (pres.Q c) i + ((pres.Q c).chi.order + 1) * k) % ((pres.Q c).chi.order + 2) →
      L2 (om (pres.Q c) i m) = om (pres.Q c) i m' := by
    intro i hi m m' hm
    rw [hf2 _ (om_mem _ i m)]
    exact srd_om (pres.Q c) hD2 hi k hm
  refine no_refl h c hL2 i0 (hs i0 hi0) _ (hr i0 hi0) fun hN he => ?_
  by_contra hne
  have h1 : D2 (F52.Shared.oppPerm (pres.Q c) i0) = F52.Shared.oppPerm (pres.Q c) i0 := by
    have h2 := congrArg (fun f : Equiv.Perm (pres.Q c).B => f i0) (F52.Shared.oppPerm_comm (pres.Q c) hD2.1)
    simp only [Equiv.Perm.mul_apply, hi0] at h2
    exact h2.symm
  obtain ⟨z, hz, hDz⟩ := tree_two_fixed hG D2 hadj hi0 h1 (Ne.symm hne)
  refine no_refl h c hL2 z (hs z hDz) _ (hr z hDz) fun _ he' => ?_
  exfalso
  have h3 := hcol _ _ hz
  unfold e0 at he he'
  have h4 := (Nat.even_add.1 he)
  have h5 := (Nat.even_add.1 he')
  cases h6 : (pres.Q c).chi.colour i0 <;> cases h7 : (pres.Q c).chi.colour z <;> simp_all

end Returns

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section RankOne

/-- in rank one the reflection acts on the orbit of the base vertex as the half turn, and the orbit has four points -/
theorem rk1_orbit (Q : CoxFactor) (h1 : Fintype.card Q.B = 1) (i : Q.B) :
    Q.chi.order = 2 ∧ F52.Shared.oppPerm Q i = i ∧ (∀ m, act Q.cs (Q.cs.simple i) (om Q i m) = om Q i (m + 2)) ∧
      ∀ v ∈ verts (cpf Q.cs Q.chi), ∃ m, v = om Q i m := by
  have hu := F16.RkModel.uniq_of_card h1 i
  have hel := F16.RkModel.elems_of_uniq Q.cs i hu
  have ho : Q.chi.order = 2 := F16.RkModel.order_eq' Q.cs Q.chi i hu
  have hθ : F52.Shared.oppPerm Q i = i := hu _
  have hev : Even Q.chi.order := by rw [ho]; exact ⟨1, rfl⟩
  have hw0 : longest Q.cs Set.univ = Q.cs.simple i := by
    rcases hel (longest Q.cs Set.univ) with h | h
    · exfalso
      have h2 := F52.Shared.neg_longest_eq_mapDomain Q (simpleRoot i)
      have h3 : Finsupp.mapDomain (F52.Shared.oppPerm Q) (simpleRoot i : Q.B →₀ ℝ) = simpleRoot i := by
        unfold simpleRoot; rw [Finsupp.mapDomain_single, hθ]
      rw [h, h3, F16.Glue.geometricRepresentation_one_apply] at h2
      exact F44.Vert.simpleRoot_ne_neg i i h2.symm
    · exact h
  have hs : ∀ m, act Q.cs (Q.cs.simple i) (om Q i m) = om Q i (m + 2) := by
    intro m
    rw [← hw0, om_half Q hev hθ, ho]
  refine ⟨ho, hθ, hs, fun v hv => ?_⟩
  obtain ⟨k, i', hk⟩ := (F49.rot_neg Q.cs Q.chi).1 v.root (F52.Shared.root_mem_aPos Q hv)
  rw [hu i'] at hk
  have hRv := F52.Shared.rx_iter_mem_verts Q k hv
  obtain ⟨g, hg⟩ := F67.A3Set.exists_act_of_root_eq Q (vm_mem Q i) hRv (by rw [F52.Shared.rx_iter_root, hk]; rfl)
  have key : ∃ j, (Rx Q.chi)^[k] v = om Q i j := by
    rcases hel g with rfl | rfl
    · exact ⟨0, by rw [hg, F52.Shared.act_one]; rfl⟩
    · exact ⟨0 + 2, by rw [hg, ← hs 0]; rfl⟩
  obtain ⟨j, hj⟩ := key
  refine ⟨j + 3 * k, (F52.Shared.rx_iter_isSimpAut Q k).1.injOn hv (om_mem Q i _) ?_⟩
  rw [hj, om_add]
  refine om_mod Q i ?_
  rw [ho, show k + (j + 3 * k) = j + 4 * k by ring, Nat.add_mul_mod_self_left]

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

include h in
/-- **the return map in rank one is a rotation** -/
theorem ret_rk1 (c : Fin pres.r) (hc1 : Fintype.card (pres.Q c).B = 1) {p : ℕ × Q.G} (hp : Nm pres c p.2)
    {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
    (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩)) :
    ∃ k, ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L v = (Rx (pres.Q c).chi)^[k] v := by
  obtain ⟨i⟩ := (pres.Q c).irr.1
  obtain ⟨ho, hθ, hs2, hall⟩ := rk1_orbit (pres.Q c) hc1 i
  have hel := F16.RkModel.elems_of_uniq (pres.Q c).cs i (F16.RkModel.uniq_of_card hc1 i)
  have hs : p.2 * pres.iota c ((pres.Q c).cs.simple i) * p.2⁻¹ = pres.iota c ((pres.Q c).cs.simple i) := by
    obtain ⟨g', hg'⟩ := hp ((pres.Q c).cs.simple i)
    rcases hel g' with rfl | rfl
    · exfalso
      rw [map_one] at hg'
      have h2 : pres.iota c ((pres.Q c).cs.simple i) = 1 := by
        calc pres.iota c ((pres.Q c).cs.simple i) = p.2⁻¹ * (p.2 * pres.iota c ((pres.Q c).cs.simple i) * p.2⁻¹) * p.2 := by group
          _ = 1 := by rw [hg']; group
      exact F16.RkModel.simple_ne_one' (pres.Q c).cs i (h.para.2.2.2.2.2.1 c (by rw [h2, map_one]))
    · exact hg'
  have hLs : ∀ m, L (om (pres.Q c) i (m + 2)) = act (pres.Q c).cs ((pres.Q c).cs.simple i) (L (om (pres.Q c) i m)) := by
    intro m
    rw [← hs2 m]
    exact ret_semi h c p hL _ _ hs.symm _ (om_mem _ i m)
  have hmod : ∀ {m m' : ℕ}, m % 4 = m' % 4 → om (pres.Q c) i m = om (pres.Q c) i m' := fun {m m'} hm => om_mod _ i (by rw [ho]; exact hm)
  obtain ⟨k0, hk0⟩ := hall _ (hL _ (om_mem _ i 0)).1
  obtain ⟨k1, hk1⟩ := hall _ (hL _ (om_mem _ i 1)).1
  have h2 : L (om (pres.Q c) i 2) = om (pres.Q c) i (k0 + 2) := by rw [← hs2 k0, ← hk0]; exact hLs 0
  have h3 : L (om (pres.Q c) i 3) = om (pres.Q c) i (k1 + 2) := by rw [← hs2 k1, ← hk1]; exact hLs 1
  -- different points of the orbit
  have hd : ∀ m, om (pres.Q c) i (m + 1) ≠ om (pres.Q c) i m := by
    intro m e
    refine exch (pres.Q c) (F52.Shared.root_mem_aPos _ (om_mem _ i m)) (Or.inl ?_)
    rw [← F52.Shared.rx_root, ← om_succ, e]
  have hd2 : ∀ m, om (pres.Q c) i (m + 2) ≠ om (pres.Q c) i m := fun m e => om_moved (pres.Q c) i m (by rw [hs2 m]; exact e)
  have hne0 : om (pres.Q c) i k1 ≠ om (pres.Q c) i k0 := by
    intro e
    exact hd 0 (ret_inj h c p hL (om_mem _ i 1) (om_mem _ i 0) (by rw [hk1, hk0, e]))
  have hne2 : om (pres.Q c) i k1 ≠ om (pres.Q c) i (k0 + 2) := by
    intro e
    exact hd 1 (ret_inj h c p hL (om_mem _ i 2) (om_mem _ i 1) (by rw [h2, hk1, e]))
  have hcase : k1 % 4 = (k0 + 1) % 4 ∨ k1 % 4 = (k0 + 3) % 4 := by
    by_contra hcon
    push Not at hcon
    have h5 : k1 % 4 = k0 % 4 ∨ k1 % 4 = (k0 + 2) % 4 := by omega
    rcases h5 with h5 | h5
    · exact hne0 (hmod h5)
    · exact hne2 (hmod h5)
  have hfour : ∀ m, m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := fun m => by omega
  have hval : ∀ m, (m % 4 = 0 → L (om (pres.Q c) i m) = om (pres.Q c) i k0) ∧ (m % 4 = 1 → L (om (pres.Q c) i m) = om (pres.Q c) i k1) ∧
      (m % 4 = 2 → L (om (pres.Q c) i m) = om (pres.Q c) i (k0 + 2)) ∧ (m % 4 = 3 → L (om (pres.Q c) i m) = om (pres.Q c) i (k1 + 2)) := by
    intro m
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · rw [hmod (m := m) (m' := 0) (by omega), hk0]
    · rw [hmod (m := m) (m' := 1) (by omega), hk1]
    · rw [hmod (m := m) (m' := 2) (by omega), h2]
    · rw [hmod (m := m) (m' := 3) (by omega), h3]
  rcases hcase with hc | hc
  · refine ⟨k0, fun v hv => ?_⟩
    obtain ⟨m, rfl⟩ := hall v hv
    rw [om_add]
    obtain ⟨a0, a1, a2, a3⟩ := hval m
    rcases hfour m with hm | hm | hm | hm
    · rw [a0 hm]; exact hmod (by omega)
    · rw [a1 hm]; exact hmod (by omega)
    · rw [a2 hm]; exact hmod (by omega)
    · rw [a3 hm]; exact hmod (by omega)
  · exfalso
    refine no_refl h c hL i hs k0 (fun m m' hm => ?_) fun _ _ => hθ
    rw [ho] at hm
    obtain ⟨a0, a1, a2, a3⟩ := hval m
    rcases hfour m with hm1 | hm1 | hm1 | hm1
    · rw [a0 hm1]; exact hmod (by omega)
    · rw [a1 hm1]; exact hmod (by omega)
    · rw [a2 hm1]; exact hmod (by omega)
    · rw [a3 hm1]; exact hmod (by omega)

end RankOne

/-- Then `T` acts on the part of the link over `c` as an extended
rotation `R_c^k ∘ w ∘ δ` of the component. -/
def RETURNS1 : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (t : Finset (CPFVtx Q.B)) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B), LinkSplit Q t pres Φ → t.Nonempty →
    t.image (rowT Q.chi (j, u)) = t → ∀ c, (∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g') → IsExtRowAt Q pres Φ (rowT Q.chi (j, u)) c

theorem returns1_proof : RETURNS1 := by
  intro Q j u t pres Φ h hne hT c hp
  obtain ⟨L, hL⟩ := exists_ret h c (j, u) hT hp
  have hpos : 0 < Fintype.card (pres.Q c).B := by
    haveI := (pres.Q c).irr.1
    exact Fintype.card_pos
  rcases Nat.lt_or_ge (Fintype.card (pres.Q c).B) 2 with h1 | h2
  · obtain ⟨k, hk⟩ := ret_rk1 h c (by omega) (p := (j, u)) hp hL
    refine ⟨k, 1, 1, colDiag_one _, fun v hv => ?_⟩
    rw [(hL v hv).2, hk v hv, F52.Shared.dact_one]
    unfold rowT
    rw [F52.Shared.act_one]
  · obtain ⟨k, s, D, q, hD, hf⟩ := ret_form h hne c h2 (j, u) hT hp hL
    cases s with
    | false =>
      refine ⟨k, F52.Shared.phiD (pres.Q c) D hD.1 q, D, hD, fun v hv => ?_⟩
      rw [(hL v hv).2, hf v hv, F52.Shared.dact_act (pres.Q c) hD]
      rfl
    | true => exact (not_srd h c (p := (j, u)) hT hp hL k hD q hf).elim

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Defs

/-- the diagram automorphism `δ` acts on the vertices of `P(W)` as a map `R^k ∘ w` -/
def IsRowTwist (Q : CoxFactor) (δ : Equiv.Perm Q.B) : Prop :=
  ∃ (k : ℕ) (w : Q.G), ∀ v ∈ verts (cpf Q.cs Q.chi), dact δ v = rowT Q.chi (k, w) v

/-- the count for the coset of `δ`: each map `R^k ∘ w ∘ δ` has a fixed complex with the reduced Euler number `-(-h - 1)^(dim + 1)` -/
def CountAt (Q : CoxFactor) (δ : Equiv.Perm Q.B) : Prop :=
  ∀ (k : ℕ) (w : Q.G) (s : ℕ), dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = (s : ℤ) - 1 →
    LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s

/-- the colour-keeping diagram automorphisms that are not maps `R^k ∘ w`. NOT proved here. -/
def PROPERTWISTS : Prop := ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ¬ IsRowTwist Q δ → CountAt Q δ

end Defs

theorem count_row {Q : CoxFactor} {δ : Equiv.Perm Q.B} (hr : IsRowTwist Q δ) : CountAt Q δ := by
  intro k w s hs
  obtain ⟨k0, w0, h0⟩ := hr
  have e : orbitC (cpf Q.cs Q.chi) (fun v => rowT Q.chi (k, w) (dact δ v)) = orbitC (cpf Q.cs Q.chi) (rowT Q.chi (k + k0, w * w0)) :=
    F56.Base.orbitC_congr _ (F16.CpfApi.cpf_isComplex Q.cs Q.chi) _ _ fun v hv => by rw [h0 v hv, rowT_mul Q (k, w) (k0, w0) hv]
  rw [e] at hs ⊢
  obtain ⟨⟨-, hcm, hd⟩, hn, -, -⟩ := (onemap_proof Q (k + k0) (w * w0)).1
  rw [hd] at hs
  have hs' : Module.finrank ℂ (LinearMap.ker (linC Q.chi (k + k0, w * w0) - 1)) = s := by omega
  rw [hn, hs']

theorem rowTwist_one (Q : CoxFactor) : IsRowTwist Q 1 := ⟨0, 1, fun v _ => by
  rw [F52.Shared.dact_one]; exact (F52.Shared.act_one Q.cs v).symm⟩

theorem rowTwist_opp {Q : CoxFactor} (heven : Even Q.chi.order) {δ : Equiv.Perm Q.B} (hδ : F56.IsOpp Q δ) : IsRowTwist Q δ := by
  refine ⟨(Q.chi.order + 2) / 2, longest Q.cs Set.univ, fun v hv => ?_⟩
  have h1 := F56.Half.lemma_half Q δ hδ (Nat.even_iff.1 heven) v hv
  change (Rx Q.chi)^[(Q.chi.order + 2) / 2] v = _ at h1
  change _ = (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs (longest Q.cs Set.univ) v)
  rw [F52.Shared.rx_iter_act Q _ _ v hv, h1, ← F52.Shared.act_mul, F52.Shared.longest_mul_self, F52.Shared.act_one]

section Comp

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

include h in
/-- the count for one component of a nonempty face -/
theorem comp_count (hne : t.Nonempty) (j : ℕ) (u : Q.G) (hT : t.image (rowT Q.chi (j, u)) = t) (c : Fin pres.r)
    (hc : ∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g') (H : ∀ δ, IsColDiag (pres.Q c) δ → CountAt (pres.Q c) δ) :
    LCTRE.rchi (orbitC (lkPart Q t pres c) (rowT Q.chi (j, u))) = -(-((pres.Q c).chi.order : ℤ) - 1) ^ sC Q pres c (j, u) := by
  obtain ⟨k, w, δ, hδ, hk⟩ := returns1_proof Q j u t pres Φ h hne hT c hc
  obtain ⟨n, hK⟩ := part_cm h c (j, u) hT hc
  let T' : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B := fun v => rowT (pres.Q c).chi (k, w) (dact δ v)
  have hne' : (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) T').Nonempty := ⟨∅, OrbitApi.mem_orbitC_iff.2 ⟨Finset.empty_subset _, by
    rw [Finset.biUnion_empty]; exact (F16.CpfApi.cpf_isComplex _ _).1⟩⟩
  have h3 := cnt_part (T' := T') h c (fun v hv => rowT_mem _ _ (F56.Base.dact_mem_verts _ hδ hv)) hk (cnt_self hne')
  have h4 := dim_cnt h3
  rw [hK.1.2.2] at h4
  have h5 : dim (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) T') = (sC Q pres c (j, u) : ℤ) - 1 := by
    unfold dim; omega
  rw [rchi_cnt h3, neg_neg]
  exact H δ hδ k w _ h5

/-- the empty face has one component only -/
theorem empty_unique {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q ∅ pres Φ) (c c' : Fin pres.r) : c' = c := by
  classical
  obtain ⟨-, hmat, -, hinj, hcross, -, -⟩ := id h.para
  have hcard : Fintype.card (Σ j, (pres.Q j).B) = Fintype.card Q.B := by
    have h1 := h.rank
    rw [Finset.card_empty, add_zero] at h1
    rw [Fintype.card_sigma, ← h1]
    rfl
  have hbij := (Fintype.bijective_iff_injective_and_card (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2)).2 ⟨hinj, hcard⟩
  let E := Equiv.ofBijective _ hbij
  have hE : ∀ b, pres.e (E.symm b).1 (E.symm b).2 = b := fun b => E.apply_symm_apply b
  have hadj : ∀ b b', (coxeterGraph Q.M).Adj b b' → (E.symm b).1 = (E.symm b').1 := by
    intro b b' hbb
    by_contra hne
    rw [coxeterGraph, SimpleGraph.fromRel_adj] at hbb
    have h1 := hcross _ _ (E.symm b).2 (E.symm b').2 hne
    have h2 := hcross _ _ (E.symm b').2 (E.symm b).2 (Ne.symm hne)
    rw [hE, hE] at h1 h2
    rcases hbb.2 with h3 | h3
    · exact h3 h1
    · exact h3 h2
  have hall : ∀ b b', (E.symm b).1 = (E.symm b').1 := by
    intro b b'
    obtain ⟨w⟩ := Q.irr.2.preconnected b b'
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨i⟩ := (pres.Q c).irr.1
  obtain ⟨i'⟩ := (pres.Q c').irr.1
  have h1 := hall (pres.e c' i') (pres.e c i)
  have h2 : E.symm (pres.e c' i') = ⟨c', i'⟩ := (Equiv.symm_apply_eq E).2 rfl
  have h3 : E.symm (pres.e c i) = ⟨c, i⟩ := (Equiv.symm_apply_eq E).2 rfl
  rw [h2, h3] at h1
  exact h1

/-- the count for the empty face -/
theorem comp_count_empty {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q ∅ pres Φ) (j : ℕ) (u : Q.G) (c : Fin pres.r) :
    LCTRE.rchi (orbitC (lkPart Q ∅ pres c) (rowT Q.chi (j, u))) = -(-((pres.Q c).chi.order : ℤ) - 1) ^ sC Q pres c (j, u) := by
  have hlk : lkPart Q ∅ pres c = cpf Q.cs Q.chi := by
    ext s
    rw [mem_lkPart, F1.Sphere.mem_link]
    constructor
    · exact fun hs => hs.1.1
    · intro hs
      exact ⟨⟨hs, Finset.disjoint_empty_right _, by rw [Finset.union_empty]; exact hs⟩, fun v _ c' hc' => absurd (empty_unique h c c') hc'⟩
  have hst : ∀ z : Q.G, z ∈ stabF Q.cs (∅ : Finset (CPFVtx Q.B)) := fun z => by
    change (∅ : Finset (CPFVtx Q.B)).image _ = ∅; exact Finset.image_empty _
  have hdim : ∀ p : ℕ × Q.G, sC Q pres c p = Module.finrank ℂ (LinearMap.ker (linC Q.chi p - 1)) := by
    intro p
    obtain ⟨n, hK⟩ := part_cm h c p (Finset.image_empty _) (conj_iota Q h.para (hst p.2) c)
    obtain ⟨⟨-, -, hd⟩, -, -, -⟩ := (onemap_proof Q p.1 p.2).1
    have h1 := hK.1.2.2
    rw [hlk] at h1
    have h2 : (sC Q pres c p : ℤ) - 1 = (Module.finrank ℂ (LinearMap.ker (linC Q.chi p - 1)) : ℤ) - 1 := h1.symm.trans hd
    omega
  have hone : ∀ p : ℕ × Q.G, LCTRE.rchi (orbitC (cpf Q.cs Q.chi) (rowT Q.chi p)) = -(-(Q.chi.order : ℤ) - 1) ^ sC Q pres c p := by
    intro p
    rw [hdim p]
    exact (onemap_proof Q p.1 p.2).1.2.1
  have hh : (pres.Q c).chi.order = Q.chi.order := by
    obtain ⟨n, hK⟩ := part_cm h c (0, 1) (Finset.image_empty _) (conj_iota Q h.para (hst 1) c)
    have h1 := rchi_row h c (T := rowT Q.chi (0, 1)) ⟨0, 1, fun v hv => by
      change act Q.cs 1 _ = Φ (toLex ⟨c, act (pres.Q c).cs 1 v⟩)
      rw [F52.Shared.act_one, F52.Shared.act_one]⟩ hK
    rw [hlk, hone (0, 1)] at h1
    have hn : sC Q pres c (0, 1) ≠ 0 := by
      rw [hdim (0, 1)]
      have h2 : LinearMap.ker (linC Q.chi (0, (1 : Q.G)) - 1) = ⊤ := by
        refine eq_top_iff.2 fun x _ => (mem_ker_lin Q _ x).2 (linA_one Q x)
      rw [h2, finrank_top]
      unfold VC
      rw [Module.finrank_baseChange, Module.finrank_finsupp_self]
      haveI := Q.irr.1
      exact Fintype.card_ne_zero
    have h3 : (-(Q.chi.order : ℤ) - 1) ^ sC Q pres c (0, 1) = (-((pres.Q c).chi.order : ℤ) - 1) ^ sC Q pres c (0, 1) := neg_injective h1
    have h4 := congrArg Int.natAbs h3
    rw [Int.natAbs_pow, Int.natAbs_pow] at h4
    have h5 := Nat.pow_left_injective hn h4
    omega
  rw [hlk, hone (j, u), hh]

end Comp

section Form

theorem form_at {Q : CoxFactor} {j : ℕ} {u : Q.G} {A : Finset (AtomOf (CPFVtx Q.B))} (hA : A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)))
    {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q (A.biUnion AtomOf.val) pres Φ) {π : Equiv.Perm (Fin pres.r)} (hπ : IsCompPerm Q pres u π)
    {R : Finset (Fin pres.r)} (hR : IsReps π R)
    (H : ∀ c ∈ R, sC Q pres c (powP (j, u) (Function.minimalPeriod π c)) = 0 ∨ ∀ δ, IsColDiag (pres.Q c) δ → CountAt (pres.Q c) δ) : FormAt Q j u A pres π R := by
  obtain ⟨ht, hT⟩ := mem_orbit hA
  refine form_of_rchi hA h hπ hR fun c hc => ?_
  have hT' := image_pow (j, u) (Function.minimalPeriod π c) ht hT
  rcases H c hc with h0 | h1
  · obtain ⟨n, hK⟩ := part_cm h c (powP (j, u) (Function.minimalPeriod π c)) hT' (conj_period hπ c)
    rw [h0] at hK ⊢
    exact rchi_zero hK _
  · rcases Finset.eq_empty_or_nonempty (A.biUnion AtomOf.val) with he | hne
    · generalize A.biUnion AtomOf.val = t at he h
      subst he
      exact comp_count_empty h _ _ c
    · exact comp_count h hne _ _ hT' c (conj_period hπ c) h1

theorem linkform_twists (H : PROPERTWISTS) : LINKFORM := by
  intro Q j u A hA pres Φ h π hπ R hR
  refine form_at hA h hπ hR fun c _ => Or.inr fun δ hδ => ?_
  by_cases hr : IsRowTwist (pres.Q c) δ
  · exact count_row hr
  · exact H _ δ hδ hr

/-- each component `c` with `s_c > 0` has no colour-keeping diagram automorphism except `1` and, for `h_c` even, the
opposition `-w0` -/
def RIGIDFORM : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ π, IsCompPerm Q pres u π → ∀ R, IsReps π R →
      (∀ c ∈ R, sC Q pres c (powP (j, u) (Function.minimalPeriod π c)) = 0 ∨
        ∀ δ, IsColDiag (pres.Q c) δ → δ = 1 ∨ (Even (pres.Q c).chi.order ∧ F56.IsOpp (pres.Q c) δ)) → FormAt Q j u A pres π R

theorem rigidform_proof : RIGIDFORM := by
  intro Q j u A hA pres Φ h π hπ R hR hc
  refine form_at hA h hπ hR fun c hcR => (hc c hcR).imp id fun h1 δ hδ => ?_
  rcases h1 δ hδ with rfl | ⟨h2, h3⟩
  · exact count_row (rowTwist_one _)
  · exact count_row (rowTwist_opp h2 h3)

end Form

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Unit

/-- Then `T` does not act on the part of the link over `c`
as a map `S_c ∘ R_c^k ∘ δ ∘ w` with `w ∈ W(Q_c)` and `δ` a colour-keeping diagram automorphism of `Q_c`. -/
def NOREFL : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (t : Finset (CPFVtx Q.B)) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B), LinkSplit Q t pres Φ →
    t.image (rowT Q.chi (j, u)) = t → ∀ c, (∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g') →
      ¬ ∃ (k : ℕ) (w : (pres.Q c).G) (δ : Equiv.Perm (pres.Q c).B), IsColDiag (pres.Q c) δ ∧ ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
        rowT Q.chi (j, u) (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, Sx (pres.Q c).chi ((Rx (pres.Q c).chi)^[k] (dact δ (act (pres.Q c).cs w v)))⟩)

theorem norefl_proof : NOREFL := by
  rintro Q j u t pres Φ h hT c hp ⟨k, w, δ, hδ, hk⟩
  refine not_srd h c (p := (j, u)) (L := fun v => Sx (pres.Q c).chi ((Rx (pres.Q c).chi)^[k] (dact δ (act (pres.Q c).cs w v)))) hT hp (fun v hv => ⟨?_, hk v hv⟩) k hδ w fun v _ => rfl
  exact F52.Shared.sx_mem_verts _ (F52.Shared.rx_iter_mem_verts _ k (F52.Shared.dact_mem_verts _ hδ (F52.Shared.act_mem_verts _ w hv)))

theorem twists_iff : TWISTS ↔ PROPERTWISTS := by
  constructor
  · intro H Q δ hδ _ k w s hs
    exact H Q k w δ hδ s hs
  · intro H Q k w δ hδ s hs
    by_cases hr : IsRowTwist Q δ
    · exact count_row hr k w s hs
    · exact H Q δ hδ hr k w s hs

theorem onecomp_twists (H : PROPERTWISTS) : ONECOMP := by
  intro Q j u t pres Φ h hT c hc
  rcases Finset.eq_empty_or_nonempty t with rfl | hne
  · exact comp_count_empty h j u c
  · exact comp_count h hne j u hT c hc fun δ hδ k w s hs => twists_iff.2 H _ k w δ hδ s hs

end Unit

end LINKRANK

namespace LINKRANK

open F1 F16 F18 F74 HXT486 HXT487 HXT490 HXTW25 ROTCM ROTHOM ROTLINKS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- an isomorphism of complexes keeps the reduced Euler number -/
theorem rchi_iso {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (h : F16.SimpIso X Y) :
    LCTRE.rchi X = LCTRE.rchi Y := by
  change F11.SimpIso X Y at h
  obtain ⟨e, he⟩ := h
  obtain ⟨hface, honto⟩ := F11.isSimpIsoMap_faces X Y e he
  unfold LCTRE.rchi
  refine Finset.sum_bij (fun A _ => F11.imageFace X Y e A) (fun A hA => (hface A hA).1) ?_ ?_ ?_
  · intro A hA B hB hab
    simp only [F11.imageFace, Finset.map_inj] at hab
    simpa only [F11.Iso.map_subtype_of_subset (he.1 A hA), F11.Iso.map_subtype_of_subset (he.1 B hB)] using
      congrArg (Finset.map (Function.Embedding.subtype (· ∈ F11.verts X))) hab
  · intro B hB
    obtain ⟨A, hA, hab⟩ := honto B hB
    exact ⟨A, hA, hab⟩
  · intro A hA
    rw [(hface A hA).2]

/-- for a diagram involution `δ ≠ 1` that keeps the colours, the fixed complex of `u ∘ δ` is the fixed complex of an element `v` of the folded group, which has the
same Coxeter number -/
theorem fold_row (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (u : Q.G) :
    ∃ (Q' : CoxFactor) (v : Q'.G), Q'.chi.order = Q.chi.order ∧ SimpIso (piece Q none u δ) (orbitC (cpf Q'.cs Q'.chi) (act Q'.cs v)) := by
  obtain ⟨q, J, hq⟩ := HXT489.twNF Q u δ hδ hδ2 hδ1
  obtain ⟨q', hq'⟩ := exists_dconj Q δ hδ q
  have hNF := hq q' hq'
  obtain ⟨Q', orb, Lm, ψ, hF⟩ := fold_exists Q δ hδ hδ2 hδ1
  have h1 := piece_conj Q u q q' δ hq'
  rw [piece_eq_KE HXT488.twSC Q _ δ J hδ hδ2 hδ1 hNF] at h1
  have h2 := F16.Glue.simpIso_trans _ _ _ h1 (fold_iso Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF J hNF.1)
  have h3 := F16.Glue.simpIso_trans _ _ _ h2 (F16.Glue.simpIso_symm _ _ (LFOLD.keo_iso Q' (foldJ orb J)))
  rw [LFOLD3.KE_eq] at h3
  have hX := LFOLD3.parFlat_isFlat Q' (foldJ orb J)
  obtain ⟨g, P, -, hP⟩ := (P3FLAT.unitProof_P3P87 Q').2 _ hX
  have hv := hP P.toList P.nodup_toList P.toList_toFinset
  refine ⟨Q', g * (P.toList.map Q'.cs.simple).prod * g⁻¹, LFOLD.order_up hδ hF, F16.Glue.simpIso_trans _ _ _ h3 ?_⟩
  have h4 := ((P3FLAT.unitProof_P3P87 Q').1 (g * (P.toList.map Q'.cs.simple).prod * g⁻¹)).2.2.1
  rwa [hv] at h4

/-- the count for the maps `u ∘ δ` with `δ² = 1` -/
theorem count_fold (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (u : Q.G) (s : ℕ)
    (hs : dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (0, u) (dact δ v)) = (s : ℤ) - 1) :
    LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (0, u) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s := by
  by_cases hδ1 : δ = 1
  · subst hδ1
    exact count_row (rowTwist_one Q) 0 u s hs
  · obtain ⟨Q', v, ho, hi⟩ := fold_row Q δ hδ hδ2 hδ1 u
    have hp : piece Q none u δ = orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (0, u) (dact δ v) := rfl
    rw [hp] at hi
    obtain ⟨⟨-, hcm, hd⟩, hn, -, -⟩ := (onemap_proof Q' 0 v).1
    have hv : orbitC (cpf Q'.cs Q'.chi) (act Q'.cs v) = orbitC (cpf Q'.cs Q'.chi) (rowT Q'.chi (0, v)) := rfl
    rw [hv] at hi
    have h1 := (F16.Glue.simpIso_homIso _ _ hi).1
    rw [hs, hd] at h1
    have h2 : Module.finrank ℂ (LinearMap.ker (linC Q'.chi (0, v) - 1)) = s := by omega
    rw [rchi_iso _ _ hi, hn, ho, h2]

/-- `δ² = 1` and `h + 2` divides `2 k` -/
theorem count_real (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (k : ℕ) (hk : Q.chi.order + 2 ∣ 2 * k) (w : Q.G) (s : ℕ)
    (hs : dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = (s : ℤ) - 1) :
    LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s := by
  have hY := F16.CpfApi.cpf_isComplex Q.cs Q.chi
  obtain ⟨m, hm⟩ := hk
  rcases Nat.even_or_odd m with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hka : k = (Q.chi.order + 2) * a := by
      have : 2 * k = 2 * ((Q.chi.order + 2) * a) := by rw [hm, ha]; ring
      omega
    have e : orbitC (cpf Q.cs Q.chi) (fun v => rowT Q.chi (k, w) (dact δ v)) = orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (0, w) (dact δ v) :=
      F56.Base.orbitC_congr _ hY _ _ fun v hv => by
        change (Rx Q.chi)^[k] (act Q.cs w (dact δ v)) = act Q.cs w (dact δ v)
        rw [F52.Shared.rx_iter_mod Q k (F52.Shared.act_mem_verts Q w (F52.Shared.dact_mem_verts Q hδ hv)), hka, Nat.mul_mod_right]
        rfl
    rw [e] at hs ⊢
    exact count_fold Q δ hδ hδ2 w s hs
  · have heven : Even Q.chi.order := by
      have h1 : Even ((Q.chi.order + 2) * m) := ⟨k, by omega⟩
      rcases Nat.even_mul.1 h1 with h2 | h2
      · exact (Nat.even_add.1 h2).2 even_two
      · exact absurd h2 (Nat.not_even_iff_odd.2 ⟨a, ha⟩)
    obtain ⟨b, hb⟩ := heven
    have hka : k = (Q.chi.order + 2) / 2 + (Q.chi.order + 2) * a := by
      have h1 : 2 * k = 2 * ((b + 1) + (Q.chi.order + 2) * a) := by rw [hm, ha, hb]; ring
      have h2 : (Q.chi.order + 2) / 2 = b + 1 := by omega
      rw [h2]; omega
    have hθ := F52.Shared.oppPerm_isColDiag Q ⟨b, hb⟩
    have hθδ : IsColDiag Q (F52.Shared.oppPerm Q * δ) := colDiag_mul hθ hδ
    have hsq : (F52.Shared.oppPerm Q * δ) * (F52.Shared.oppPerm Q * δ) = 1 := by
      calc (F52.Shared.oppPerm Q * δ) * (F52.Shared.oppPerm Q * δ) = F52.Shared.oppPerm Q * (δ * F52.Shared.oppPerm Q) * δ := by group
        _ = (F52.Shared.oppPerm Q * F52.Shared.oppPerm Q) * (δ * δ) := by rw [← F52.Shared.oppPerm_comm Q hδ.1]; group
        _ = 1 := by rw [F52.Shared.oppPerm_mul_self, hδ2, one_mul]
    have e : orbitC (cpf Q.cs Q.chi) (fun v => rowT Q.chi (k, w) (dact δ v)) =
        orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (0, longest Q.cs Set.univ * F52.Shared.phiD Q (F52.Shared.oppPerm Q) hθ.1 w) (dact (F52.Shared.oppPerm Q * δ) v) :=
      F56.Base.orbitC_congr _ hY _ _ fun v hv => by
        have h1 := F52.Shared.act_mem_verts Q w (F52.Shared.dact_mem_verts Q hδ hv)
        change (Rx Q.chi)^[k] (act Q.cs w (dact δ v)) = act Q.cs _ (dact (F52.Shared.oppPerm Q * δ) v)
        rw [F52.Shared.rx_iter_mod Q k h1, hka, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), F52.Shared.half_vert Q ⟨b, hb⟩ h1, F52.Shared.dact_act Q hθ,
          F52.Shared.act_mul, F52.Shared.dact_mul]
    rw [e] at hs ⊢
    exact count_fold Q _ hθδ hsq _ s hs

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- if `R^r` maps the labels `-α_(E i)` to `-α_i`, then `h + 2` divides `2 r` -/
theorem quarter (Q : CoxFactor) {E : Equiv.Perm Q.B} (hE : IsColDiag Q E) {r : ℕ} (hr : ∀ i, (om Q (E i) r).root = -simpleRoot i) : Q.chi.order + 2 ∣ 2 * r := by
  obtain ⟨i⟩ := Q.irr.1
  have h1 : (Rphi Q.chi)^[r] (-simpleRoot (E i)) = -simpleRoot i := by
    have h := hr i
    unfold om at h
    rwa [F52.Shared.rx_iter_root] at h
  have key : ∀ (a a' : Q.B →₀ ℝ) (l : ℕ), l ≤ Q.chi.order + 1 → a ∈ aPos Q.cs → a ∈ lev Q.chi l → a' ∈ lev Q.chi l → (Rphi Q.chi)^[r] a' = a → Q.chi.order + 2 ∣ 2 * r := by
    intro a a' l hl ha hal hal' e
    obtain ⟨l0, -, huniq⟩ := (F44.levels_L1 Q).2.1 a ha
    have h := lev_iter Q hl hal' r
    rw [e] at h
    have h2 := huniq _ ⟨by have := Nat.mod_lt (l + 2 * r) (show 0 < Q.chi.order + 2 by omega); omega, h⟩
    have h3 := huniq _ ⟨hl, hal⟩
    have h5 : l + 2 * r ≡ l + 0 [MOD Q.chi.order + 2] := by
      unfold Nat.ModEq
      rw [h2, ← h3, add_zero, Nat.mod_eq_of_lt (by omega)]
    exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' l h5)
  have l0 : ∀ j, Q.chi.colour j = false → -simpleRoot j ∈ lev Q.chi 0 := fun j hj => by
    unfold lev; rw [ite_eq_left (by norm_num)]; exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  have l1 : ∀ j, Q.chi.colour j = true → simpleRoot j ∈ lev Q.chi 1 := fun j hj => by
    unfold lev; rw [ite_eq_right (by norm_num)]; exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  cases hc : Q.chi.colour i with
  | false => exact key _ _ 0 (by omega) (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) (l0 i hc) (l0 _ ((hE.2 i).trans hc)) h1
  | true =>
    refine key (simpleRoot i) (simpleRoot (E i)) 1 (by omega) (F44.Vert.simpleRoot_mem_aPos Q.cs i) (l1 i hc) (l1 _ ((hE.2 i).trans hc)) ?_
    rw [← F44.Vert.rphi_black Q.chi ((hE.2 i).trans hc), ← Function.iterate_succ_apply, Function.iterate_succ_apply', h1, F44.Vert.rphi_black Q.chi hc]

section Real

variable {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ)

include h in
/-- the longest element of a factor changes the sign of the root of a node that the opposition fixes -/
theorem bet_long (c : Fin pres.r) {i : (pres.Q c).B} (hi : F52.Shared.oppPerm (pres.Q c) i = i) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (pres.iota c (longest (pres.Q c).cs Set.univ)) (bet Q pres c i) = -bet Q pres c i := by
  have h3 := F52.Shared.iota_transport Q.cs Q.chi t pres h.para c (longest (pres.Q c).cs Set.univ) (simpleRoot i)
  have h4 : Finsupp.mapDomain (pres.e c) (simpleRoot i : (pres.Q c).B →₀ ℝ) = simpleRoot (pres.e c i) := by
    unfold simpleRoot; rw [Finsupp.mapDomain_single]
  have h5 : F16.CoxeterSystem.geometricRepresentation (pres.Q c).cs (longest (pres.Q c).cs Set.univ) (simpleRoot i) = -simpleRoot i := by
    have h6 := F52.Shared.neg_longest_eq_mapDomain (pres.Q c) (simpleRoot i)
    have h7 : Finsupp.mapDomain (F52.Shared.oppPerm (pres.Q c)) (simpleRoot i : (pres.Q c).B →₀ ℝ) = simpleRoot i := by
      unfold simpleRoot; rw [Finsupp.mapDomain_single, hi]
    rw [h7] at h6
    exact neg_eq_iff_eq_neg.1 h6
  rw [h5, F47.Shared.mapDomain_neg, h4, map_neg] at h3
  unfold bet
  exact h3.symm ▸ rfl

include h in
/-- if `h + 2` divides `2 j`, then `L = R^k D q` has `D² = 1`, and `h_c + 2` divides `2 k` -/
theorem real_form (c : Fin pres.r) {p : ℕ × Q.G} (hT : t.image (rowT Q.chi p) = t) (hp : Nm pres c p.2) {L : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B}
    (hL : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi),
      L v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧ rowT Q.chi p (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L v⟩))
    (k : ℕ) {D : Equiv.Perm (pres.Q c).B} (hD : IsColDiag (pres.Q c) D) (q : (pres.Q c).G)
    (hf : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L v = (Rx (pres.Q c).chi)^[k] (dact D (act (pres.Q c).cs q v)))
    (hj : Q.chi.order + 2 ∣ 2 * p.1) : D * D = 1 ∧ (pres.Q c).chi.order + 2 ∣ 2 * k := by
  classical
  have hL1 := ret_mul h c hL q⁻¹
  have hT1 := keep_mul h c hT q⁻¹
  have hp1 : Nm pres c (p.2 * pres.iota c q⁻¹) := nm_mul hp (nm_iota c _)
  obtain ⟨L1, hf1, hL1'⟩ : ∃ L1 : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B,
      (∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L1 v = (Rx (pres.Q c).chi)^[k] (dact D v)) ∧
      ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L1 v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi) ∧
        rowT Q.chi (p.1 + 0, p.2 * pres.iota c q⁻¹) (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, L1 v⟩) :=
    ⟨fun v => L (act (pres.Q c).cs q⁻¹ v), fun v hv => by
      change L (act (pres.Q c).cs q⁻¹ v) = _
      rw [hf _ (F52.Shared.act_mem_verts _ _ hv), ← F52.Shared.act_mul, mul_inv_cancel, F52.Shared.act_one], hL1⟩
  generalize p.2 * pres.iota c q⁻¹ = u1 at hT1 hp1 hL1'
  have hL2 := ret_pow h c hL1' 2
  have hT2 := image_pow (p.1 + 0, u1) 2 h.mem hT1
  have hsqX : ∀ x ∈ verts (cpf Q.cs Q.chi), rowT Q.chi (powP (p.1 + 0, u1) 2) x = act Q.cs (u1 ^ 2) x := by
    intro x hx
    exact rowT_mod Q (b := 0) (by rw [Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd (by rw [add_zero, mul_comm]; exact hj)) _ hx
  have hz : u1 ^ 2 ∈ stabF Q.cs t := by
    change t.image (act Q.cs (u1 ^ 2)) = t
    conv_rhs => rw [← hT2]
    exact Finset.image_congr fun v hv => (hsqX v (face_verts Q h.mem hv)).symm
  obtain ⟨g, hg⟩ := exists_pelt Q h.para hz
  have hsq : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L1^[2] v = act (pres.Q c).cs (g c) v := by
    intro v hv
    have hx := (F49.ProdApi.mem_verts_cpfP c v).2 hv
    refine phi_inj h c (hL2 v hv).1 (F52.Shared.act_mem_verts _ _ hv) ?_
    rw [← (hL2 v hv).2, hsqX _ (lk_vX (phi_link h c hv)), ← hg, ← h.eqv g _ hx]
    rfl
  have hDD := colDiag_mul hD hD
  have hsq' : ∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), L1^[2] v = (Rx (pres.Q c).chi)^[2 * k] (dact (D * D) v) := by
    intro v hv
    have h1 := F52.Shared.dact_mem_verts (pres.Q c) hD hv
    have h2 := F52.Shared.dact_mem_verts (pres.Q c) hD h1
    change L1 (L1 v) = _
    rw [hf1 v hv, hf1 _ (F52.Shared.rx_iter_mem_verts _ k h1), F52.Shared.dact_rx_iter (pres.Q c) hD k h1, ← F52.Shared.dact_mul, ← Function.iterate_add_apply, two_mul]
  have hroot : ∀ i, (om (pres.Q c) ((D * D) i) (2 * k)).root = -simpleRoot i := by
    intro i
    have h1 := hsq' _ (vm_mem (pres.Q c) i)
    rw [hsq _ (vm_mem _ i), dact_vm (pres.Q c) hDD] at h1
    exact (congrArg CPFVtx.root h1).symm
  have h4 := quarter (pres.Q c) hDD hroot
  by_cases hk : (pres.Q c).chi.order + 2 ∣ 2 * k
  · refine ⟨Equiv.ext fun i => ?_, hk⟩
    have h1 := hroot i
    rw [om_mod (pres.Q c) _ (m' := 0) (by rw [Nat.zero_mod]; exact Nat.mod_eq_zero_of_dvd hk)] at h1
    exact F44.Vert.simpleRoot_injective (neg_injective h1)
  · exfalso
    obtain ⟨m, hm⟩ := h4
    have hmo : Odd m := by
      rcases Nat.even_or_odd m with ⟨a, ha⟩ | h5
      · refine absurd ⟨a, ?_⟩ hk
        have h6 : 2 * (2 * k) = 2 * (((pres.Q c).chi.order + 2) * a) := by rw [hm, ha]; ring
        omega
      · exact h5
    have heven : Even (pres.Q c).chi.order := by
      have h1 : Even (((pres.Q c).chi.order + 2) * m) := ⟨2 * k, by omega⟩
      rcases Nat.even_mul.1 h1 with h2 | h2
      · exact (Nat.even_add.1 h2).2 even_two
      · exact absurd h2 (Nat.not_even_iff_odd.2 hmo)
    have hmod : (2 * k) % ((pres.Q c).chi.order + 2) = (((pres.Q c).chi.order + 2) / 2) % ((pres.Q c).chi.order + 2) := by
      obtain ⟨a, ha⟩ := hmo
      obtain ⟨b, hb⟩ := heven
      have h1 : 2 * (2 * k) = 2 * ((b + 1) + ((pres.Q c).chi.order + 2) * a) := by rw [hm, ha, hb]; ring
      have h2 : ((pres.Q c).chi.order + 2) / 2 = b + 1 := by omega
      rw [h2, show 2 * k = (b + 1) + ((pres.Q c).chi.order + 2) * a by omega, Nat.add_mul_mod_self_left]
    have hθD : ∀ i, F52.Shared.oppPerm (pres.Q c) ((D * D) i) = i := by
      intro i
      have h1 := hroot i
      rw [om_mod (pres.Q c) _ hmod] at h1
      have h2 := F52.Shared.half_vert (pres.Q c) heven (vm_mem (pres.Q c) ((D * D) i))
      rw [dact_vm (pres.Q c) (F52.Shared.oppPerm_isColDiag _ heven)] at h2
      have h3 : (om (pres.Q c) ((D * D) i) (((pres.Q c).chi.order + 2) / 2)).root = -simpleRoot (F52.Shared.oppPerm (pres.Q c) ((D * D) i)) := congrArg CPFVtx.root h2
      rw [h3] at h1
      exact F44.Vert.simpleRoot_injective (neg_injective h1)
    have hinv : ∀ i, F52.Shared.oppPerm (pres.Q c) (F52.Shared.oppPerm (pres.Q c) i) = i := fun i =>
      congrArg (fun f : Equiv.Perm (pres.Q c).B => f i) (F52.Shared.oppPerm_mul_self (pres.Q c))
    have hDD' : ∀ i, (D * D) i = F52.Shared.oppPerm (pres.Q c) i := fun i => by
      have h1 := congrArg (F52.Shared.oppPerm (pres.Q c)) (hθD i)
      rwa [hinv] at h1
    have hD4 : D ^ 2 ^ 2 = 1 := by
      refine Equiv.ext fun i => ?_
      have h1 : D ^ 2 ^ 2 = (D * D) * (D * D) := by
        rw [show (2 : ℕ) ^ 2 = 4 from rfl]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [h1, Equiv.Perm.mul_apply, hDD', hDD', hinv]; rfl
    have hG : (coxeterGraph (pres.Q c).M).IsTree := ⟨(pres.Q c).irr.2, F16.Glue.coxeterGraph_isAcyclic (pres.Q c).cs⟩
    have hadj : ∀ x y, (coxeterGraph (pres.Q c).M).Adj x y → (coxeterGraph (pres.Q c).M).Adj (D x) (D y) := by
      intro x y hxy
      rw [coxeterGraph, SimpleGraph.fromRel_adj] at hxy ⊢
      refine ⟨fun e => hxy.1 (D.injective e), ?_⟩
      rw [hD.1, hD.1]; exact hxy.2
    have hcol : ∀ x y, (coxeterGraph (pres.Q c).M).Adj x y → (pres.Q c).chi.colour x ≠ (pres.Q c).chi.colour y :=
      fun x y hxy => F16.Glue.colour_ne_of_adj (pres.Q c).chi hxy
    obtain ⟨i0, hi0⟩ := tree_fixed hG (pres.Q c).chi.colour hcol D hadj hD.2 2 hD4
    have hDi : (D * D) i0 = i0 := by rw [Equiv.Perm.mul_apply, hi0, hi0]
    have hθ : F52.Shared.oppPerm (pres.Q c) i0 = i0 := by rw [← hDD' i0]; exact hDi
    have hLa := ret_aut h c (p.1 + 0, u1) hT1 hL1'
    have hs : u1 * pres.iota c ((pres.Q c).cs.simple i0) * u1⁻¹ = pres.iota c ((pres.Q c).cs.simple i0) := by
      obtain ⟨g', hg'⟩ := hp1 ((pres.Q c).cs.simple i0)
      rw [hg']
      congr 1
      refine F52.Shared.act_inj (fun cs' χ' u' hu' => F50.faithful_cpf cs' χ' u' hu') (pres.Q c) fun w hw => ?_
      obtain ⟨v, hv, rfl⟩ := hLa.1.surjOn hw
      have h1 := ret_semi h c (p.1 + 0, u1) hL1' _ g' hg'.symm v hv
      have h2 := F52.Shared.dact_mem_verts (pres.Q c) hD hv
      rw [← h1, hf1 _ (F52.Shared.act_mem_verts _ _ hv), F52.Shared.dact_act (pres.Q c) hD, F52.Shared.phiD_simple, hi0, F52.Shared.rx_iter_act _ k _ _ h2, hf1 v hv]
    obtain ⟨ε, hε, hβ⟩ := bet_sign h c i0 hs
    have hm0 := om_mem (pres.Q c) i0 0
    have e1 : act Q.cs (u1 ^ 2) (Φ (toLex ⟨c, om (pres.Q c) i0 0⟩)) = act Q.cs (pres.iota c (longest (pres.Q c).cs Set.univ)) (Φ (toLex ⟨c, om (pres.Q c) i0 0⟩)) := by
      rw [← hsqX _ (lk_vX (phi_link h c hm0)), (hL2 _ hm0).2, hsq' _ hm0, dact_om (pres.Q c) hDD, hDi, om_add, ← phi_act h c _ hm0, om_half (pres.Q c) heven hθ 0,
        om_mod (pres.Q c) i0 (m := 2 * k + 0) (m' := 0 + ((pres.Q c).chi.order + 2) / 2) (by rw [add_zero, zero_add]; exact hmod)]
    have e2 := congrArg CPFVtx.pt e1
    change F16.CoxeterSystem.geometricRepresentation Q.cs (u1 ^ 2) _ = F16.CoxeterSystem.geometricRepresentation Q.cs (pres.iota c (longest (pres.Q c).cs Set.univ)) _ at e2
    have e3 : F16.CoxeterSystem.geometricRepresentation Q.cs (u1 ^ 2) (bet Q pres c i0) = bet Q pres c i0 := by
      rw [pow_two, F16.Glue.geometricRepresentation_mul_apply, hβ, map_smul, hβ, smul_smul]
      rcases hε with rfl | rfl <;> simp
    have i1 := F16.Glue.geometricForm_geometricRepresentation Q.cs (u1 ^ 2) (bet Q pres c i0) (Φ (toLex ⟨c, om (pres.Q c) i0 0⟩)).pt
    have i2 := F16.Glue.geometricForm_geometricRepresentation Q.cs (pres.iota c (longest (pres.Q c).cs Set.univ)) (bet Q pres c i0) (Φ (toLex ⟨c, om (pres.Q c) i0 0⟩)).pt
    rw [e3, e2] at i1
    rw [bet_long h c hθ, map_neg, LinearMap.neg_apply] at i2
    refine bet_pair h c i0 0 ?_
    linarith

end Real

end LINKRANK

namespace LINKRANK

open F1 F16 F18 ROTCM ROTHOM ROTLINKS

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Statements

/-- `δ` is a diagram involution (or `1`) that keeps the colours, and `h + 2` divides `2 k` -/
def REALCOUNT : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → δ * δ = 1 → ∀ k : ℕ, Q.chi.order + 2 ∣ 2 * k → ∀ (w : Q.G) (s : ℕ),
    dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = (s : ℤ) - 1 →
      LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s

/-- if `h + 2` divides `2 j`, then the return map is `R_c^k ∘ w ∘ δ` with `δ = 1`, or with `δ² = 1` and `h_c + 2` a divisor of `2 k` -/
def REALRETURNS : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (t : Finset (CPFVtx Q.B)) (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B), LinkSplit Q t pres Φ → t.Nonempty →
    t.image (rowT Q.chi (j, u)) = t → Q.chi.order + 2 ∣ 2 * j → ∀ c, (∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g') →
      ∃ (k : ℕ) (w : (pres.Q c).G) (δ : Equiv.Perm (pres.Q c).B), IsColDiag (pres.Q c) δ ∧
        (∀ v ∈ verts (cpf (pres.Q c).cs (pres.Q c).chi), rowT Q.chi (j, u) (Φ (toLex ⟨c, v⟩)) = Φ (toLex ⟨c, rowT (pres.Q c).chi (k, w) (dact δ v)⟩)) ∧
        (δ = 1 ∨ (δ * δ = 1 ∧ (pres.Q c).chi.order + 2 ∣ 2 * k))

/-- for each component `c`, the map `T^(r_c)` is real (`h + 2` divides `2 j r_c`), or `s_c = 0`, or `Q_c` has no colour-keeping
diagram automorphism except `1` and, for `h_c` even, the opposition -/
def REALFORM : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ π, IsCompPerm Q pres u π → ∀ R, IsReps π R →
      (∀ c ∈ R, Q.chi.order + 2 ∣ 2 * (j * Function.minimalPeriod π c) ∨ sC Q pres c (powP (j, u) (Function.minimalPeriod π c)) = 0 ∨
        ∀ δ, IsColDiag (pres.Q c) δ → δ = 1 ∨ (Even (pres.Q c).chi.order ∧ F56.IsOpp (pres.Q c) δ)) → FormAt Q j u A pres π R

/-- these are the maps `u` and, for `h` even, `R^((h+2)/2) ∘ u` -/
def REALROWS : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), Q.chi.order + 2 ∣ 2 * j → ∀ A : Finset (AtomOf (CPFVtx Q.B)), A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (j, u)) →
    ∀ pres Φ, LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ π, IsCompPerm Q pres u π → ∀ R, IsReps π R → FormAt Q j u A pres π R

/-- what is left of the count: the proper twists `δ`, without the case `δ² = 1` and `h + 2` a divisor of `2 k`. NOT proved here. -/
def NONREALTWISTS : Prop :=
  ∀ (Q : CoxFactor) (δ : Equiv.Perm Q.B), IsColDiag Q δ → ¬ IsRowTwist Q δ → ∀ k : ℕ, ¬ (δ * δ = 1 ∧ Q.chi.order + 2 ∣ 2 * k) → ∀ (w : Q.G) (s : ℕ),
    dim (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = (s : ℤ) - 1 →
      LCTRE.rchi (orbitC (cpf Q.cs Q.chi) fun v => rowT Q.chi (k, w) (dact δ v)) = -(-(Q.chi.order : ℤ) - 1) ^ s

/-- the return maps for each nonempty face; the exclusion of the reflection type; the full formula with no premise for each real row, and for each row under a
condition on the components; the count for the real twisted rotations; the return maps of a real map; from this
case alone: the count for one component, and the full formula for each `j` and `u` -/
def UNIT_LINKRANK : Prop :=
  RETURNS1 ∧ NOREFL ∧ REALROWS ∧ REALFORM ∧ REALCOUNT ∧ REALRETURNS ∧ (TWISTS ↔ NONREALTWISTS) ∧ (NONREALTWISTS → ONECOMP) ∧ (NONREALTWISTS → LINKFORM)

end Statements

theorem realcount_proof : REALCOUNT := fun Q δ hδ hδ2 k hk w s hs => count_real Q δ hδ hδ2 k hk w s hs

theorem realreturns_proof : REALRETURNS := by
  intro Q j u t pres Φ h hne hT hj c hp
  obtain ⟨L, hL⟩ := exists_ret h c (j, u) hT hp
  have hpos : 0 < Fintype.card (pres.Q c).B := by
    have := (pres.Q c).irr.1
    exact Fintype.card_pos
  rcases Nat.lt_or_ge (Fintype.card (pres.Q c).B) 2 with h1 | h2
  · obtain ⟨k, hk⟩ := ret_rk1 h c (by omega) (p := (j, u)) hp hL
    refine ⟨k, 1, 1, colDiag_one _, fun v hv => ?_, Or.inl rfl⟩
    rw [(hL v hv).2, hk v hv, F52.Shared.dact_one]
    unfold rowT
    rw [F52.Shared.act_one]
  · obtain ⟨k, s, D, q, hD, hf⟩ := ret_form h hne c h2 (j, u) hT hp hL
    cases s with
    | false =>
      refine ⟨k, F52.Shared.phiD (pres.Q c) D hD.1 q, D, hD, fun v hv => ?_, Or.inr (real_form h c (p := (j, u)) hT hp hL k hD q hf hj)⟩
      rw [(hL v hv).2, hf v hv, F52.Shared.dact_act (pres.Q c) hD]
      rfl
    | true => exact (not_srd h c (p := (j, u)) hT hp hL k hD q hf).elim

/-- the count for one component of a nonempty face, for a real map -/
theorem comp_real {Q : CoxFactor} {t : Finset (CPFVtx Q.B)} {pres : ParaPres Q.B Q.G} {Φ : PVtx pres → CPFVtx Q.B} (h : LinkSplit Q t pres Φ) (hne : t.Nonempty)
    (j : ℕ) (u : Q.G) (hT : t.image (rowT Q.chi (j, u)) = t) (hj : Q.chi.order + 2 ∣ 2 * j) (c : Fin pres.r)
    (hc : ∀ g : (pres.Q c).G, ∃ g', u * pres.iota c g * u⁻¹ = pres.iota c g') :
    LCTRE.rchi (orbitC (lkPart Q t pres c) (rowT Q.chi (j, u))) = -(-((pres.Q c).chi.order : ℤ) - 1) ^ sC Q pres c (j, u) := by
  obtain ⟨k, w, δ, hδ, hk, hreal⟩ := realreturns_proof Q j u t pres Φ h hne hT hj c hc
  obtain ⟨n, hK⟩ := part_cm h c (j, u) hT hc
  let T' : CPFVtx (pres.Q c).B → CPFVtx (pres.Q c).B := fun v => rowT (pres.Q c).chi (k, w) (dact δ v)
  have hne' : (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) T').Nonempty := ⟨∅, OrbitApi.mem_orbitC_iff.2 ⟨Finset.empty_subset _, by
    rw [Finset.biUnion_empty]; exact (F16.CpfApi.cpf_isComplex _ _).1⟩⟩
  have h3 := cnt_part (T' := T') h c (fun v hv => rowT_mem _ _ (F56.Base.dact_mem_verts _ hδ hv)) hk (cnt_self hne')
  have h4 := dim_cnt h3
  rw [hK.1.2.2] at h4
  have h5 : dim (orbitC (cpf (pres.Q c).cs (pres.Q c).chi) T') = (sC Q pres c (j, u) : ℤ) - 1 := by
    unfold dim; omega
  rw [rchi_cnt h3, neg_neg]
  rcases hreal with h1 | ⟨h1, h2⟩
  · have hr : IsRowTwist (pres.Q c) δ := by rw [h1]; exact rowTwist_one _
    exact count_row hr k w _ h5
  · exact count_real _ δ hδ h1 k h2 w _ h5

theorem realform_proof : REALFORM := by
  intro Q j u A hA pres Φ h π hπ R hR H
  obtain ⟨ht, hT⟩ := mem_orbit hA
  refine form_of_rchi hA h hπ hR fun c hc => ?_
  have hT' := image_pow (j, u) (Function.minimalPeriod π c) ht hT
  rcases Finset.eq_empty_or_nonempty (A.biUnion AtomOf.val) with he | hne
  · generalize A.biUnion AtomOf.val = t at he h
    subst he
    exact comp_count_empty h _ _ c
  · rcases H c hc with h0 | h0 | h1
    · exact comp_real h hne _ _ hT' h0 c (conj_period hπ c)
    · obtain ⟨n, hK⟩ := part_cm h c (powP (j, u) (Function.minimalPeriod π c)) hT' (conj_period hπ c)
      rw [h0] at hK ⊢
      exact rchi_zero hK _
    · refine comp_count h hne _ _ hT' c (conj_period hπ c) fun δ hδ => ?_
      rcases h1 δ hδ with rfl | ⟨h2, h3⟩
      · exact count_row (rowTwist_one _)
      · exact count_row (rowTwist_opp h2 h3)

theorem realrows_proof : REALROWS := fun Q j u hj A hA pres Φ h π hπ R hR =>
  realform_proof Q j u A hA pres Φ h π hπ R hR fun c _ => Or.inl (by rw [← mul_assoc]; exact Dvd.dvd.mul_right hj _)

theorem twists_iff_nonreal : TWISTS ↔ NONREALTWISTS := by
  rw [twists_iff]
  constructor
  · intro H Q δ hδ hr k _ w s hs
    exact H Q δ hδ hr k w s hs
  · intro H Q δ hδ hr k w s hs
    by_cases hk : δ * δ = 1 ∧ Q.chi.order + 2 ∣ 2 * k
    · exact count_real Q δ hδ hk.1 k hk.2 w s hs
    · exact H Q δ hδ hr k hk w s hs

end LINKRANK

theorem LINKRANK.unitProof_LINKRANK : LINKRANK.UNIT_LINKRANK :=
  ⟨LINKRANK.returns1_proof, LINKRANK.norefl_proof, LINKRANK.realrows_proof, LINKRANK.realform_proof, LINKRANK.realcount_proof, LINKRANK.realreturns_proof, LINKRANK.twists_iff_nonreal,
    fun H => LINKRANK.onecomp_twists (LINKRANK.twists_iff.1 (LINKRANK.twists_iff_nonreal.2 H)), fun H => LINKRANK.linkform_twists (LINKRANK.twists_iff.1 (LINKRANK.twists_iff_nonreal.2 H))⟩
