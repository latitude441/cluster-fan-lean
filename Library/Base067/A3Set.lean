/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Basic
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base044.Main
public import Library.Base050.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.A3Set

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `v.pt = σ(u) x_a`, `w.pt = σ(u') x_a`, so `w = (u' u⁻¹).v`. -/
theorem exists_act_of_root_eq (Q : CoxFactor) {v w : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) (hw : w ∈ verts (cpf Q.cs Q.chi)) (h : v.root = w.root) :
    ∃ q : Q.G, w = act Q.cs q v := by
  obtain ⟨-, u, hu⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv
  obtain ⟨-, u', hu'⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi w).1 hw
  refine ⟨u' * u⁻¹, ?_⟩
  have hext : ∀ x y : CPFVtx Q.B, x.root = y.root → x.pt = y.pt → x = y := by
    rintro ⟨xr, xp⟩ ⟨yr, yp⟩ (h1 : xr = yr) (h2 : xp = yp)
    rw [h1, h2]
  apply hext
  · exact h.symm
  · show w.pt = F16.CoxeterSystem.geometricRepresentation Q.cs (u' * u⁻¹) v.pt
    rw [hu', hu, h, map_mul, Module.End.mul_apply, Representation.inv_self_apply]

/-- `(→)` with `u = 1`. -/
theorem mem_gammaC_iff_exists (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) :
    f ∈ gammaC Q.chi ↔ ∃ s ∈ cpf Q.cs Q.chi, s.image CPFVtx.root = f := by
  constructor
  · intro hf
    refine ⟨f.image fun a =>
        (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs 1 (xv Q.chi a)⟩ : CPFVtx Q.B),
      (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).2 ⟨f, hf, 1, fun v => Finset.mem_image⟩, ?_⟩
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hv
      exact ha'
    · intro ha
      exact ⟨_, Finset.mem_image_of_mem (fun a =>
        (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs 1 (xv Q.chi a)⟩ : CPFVtx Q.B)) ha, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨f', hf', u, h⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).1 hs
    have hsf : s.image CPFVtx.root = f' := by
      ext a
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨a', ha', rfl⟩ := (h v).1 hv
        exact ha'
      · intro ha
        exact ⟨_, (h _).2 ⟨a, ha, rfl⟩, rfl⟩
    rw [hsf]
    exact hf'

theorem exists_root_map (Q : CoxFactor) (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hroot : ∀ v ∈ verts (cpf Q.cs Q.chi), ∀ w ∈ verts (cpf Q.cs Q.chi), v.root = w.root →
      (L v).root = (L w).root)
    (hq2 : ∀ v ∈ verts (cpf Q.cs Q.chi), (L (L v)).root = v.root) :
    ∃ b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ),
      (∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root) ∧
      Set.BijOn b (aPos Q.cs : Set (Q.B →₀ ℝ)) (aPos Q.cs : Set (Q.B →₀ ℝ)) ∧
      (∀ f : Finset (Q.B →₀ ℝ), f ⊆ aPos Q.cs →
        (f ∈ gammaC Q.chi ↔ f.image b ∈ gammaC Q.chi)) ∧
      ∀ a ∈ aPos Q.cs, b (b a) = a := by
  -- `b a` := the root of `L` at a vertex of root `a` (chosen by `Classical.choose`; `hroot` makes it well defined)
  obtain ⟨b, hb⟩ : ∃ b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ), ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root := by
    classical
    refine ⟨fun a => if h : ∃ v ∈ verts (cpf Q.cs Q.chi), v.root = a then (L h.choose).root else a, ?_⟩
    intro v hv
    have h : ∃ w ∈ verts (cpf Q.cs Q.chi), w.root = v.root := ⟨v, hv, rfl⟩
    simp only [dite_eq_left h]
    exact hroot v hv _ h.choose_spec.1 h.choose_spec.2.symm
  have hvert : ∀ a ∈ aPos Q.cs,
      (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs 1 (xv Q.chi a)⟩ : CPFVtx Q.B) ∈
        verts (cpf Q.cs Q.chi) :=
    fun a ha => F44.Vert.mk_mem_verts Q.cs Q.chi ha 1
  have hroot_mem : ∀ v ∈ verts (cpf Q.cs Q.chi), v.root ∈ aPos Q.cs :=
    fun v hv => ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  have hbv : ∀ a ∈ aPos Q.cs,
      (L ⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs 1 (xv Q.chi a)⟩).root = b a :=
    fun a ha => hb _ (hvert a ha)
  have hmaps : Set.MapsTo b (aPos Q.cs : Set (Q.B →₀ ℝ)) (aPos Q.cs : Set (Q.B →₀ ℝ)) := by
    intro a ha
    have e := hbv a ha
    rw [Finset.mem_coe, ← e]
    exact hroot_mem _ (hL.1.mapsTo (hvert a ha))
  have hsurj : Set.SurjOn b (aPos Q.cs : Set (Q.B →₀ ℝ)) (aPos Q.cs : Set (Q.B →₀ ℝ)) := by
    intro c hc
    obtain ⟨v, hv, hLv⟩ := hL.1.surjOn (hvert c hc)
    exact ⟨v.root, hroot_mem v hv, (hb v hv).symm.trans (congrArg CPFVtx.root hLv)⟩
  have hbij : Set.BijOn b (aPos Q.cs : Set (Q.B →₀ ℝ)) (aPos Q.cs : Set (Q.B →₀ ℝ)) :=
    ((Finset.finite_toSet (aPos Q.cs)).surjOn_iff_bijOn_of_mapsTo hmaps).1 hsurj
  have hinj := hbij.injOn
  -- the roots of the image of a set of vertices
  have himg : ∀ s : Finset (CPFVtx Q.B), s ⊆ verts (cpf Q.cs Q.chi) →
      (s.image L).image CPFVtx.root = (s.image CPFVtx.root).image b := by
    intro s hs
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun v hv => hb v (hs hv))
  refine ⟨b, hb, hbij, fun f hf => ⟨fun hfg => ?_, fun hfg => ?_⟩, fun a ha => ?_⟩
  · -- `(→)`: push a face of root set `f` through `L`
    obtain ⟨s, hs, hsf⟩ := (mem_gammaC_iff_exists Q f).1 hfg
    have hsv : s ⊆ verts (cpf Q.cs Q.chi) := fun v hv => F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv
    refine (mem_gammaC_iff_exists Q _).2 ⟨s.image L, (hL.2 s hsv).1 hs, ?_⟩
    rw [himg s hsv, hsf]
  · -- `(←)`: pull a face of root set `f.image b` back through `L` (onto the vertices), then `b` injective on `Φ_{≥-1}`
    obtain ⟨t, ht, htf⟩ := (mem_gammaC_iff_exists Q _).1 hfg
    have htv : t ⊆ verts (cpf Q.cs Q.chi) := fun v hv => F44.Vert.mem_verts_of_mem_face Q.cs Q.chi ht hv
    obtain ⟨s, hsv, hst⟩ : ∃ s : Finset (CPFVtx Q.B), s ⊆ verts (cpf Q.cs Q.chi) ∧ s.image L = t := by
      refine ⟨(verts (cpf Q.cs Q.chi)).filter (fun v => L v ∈ t), Finset.filter_subset _ _, ?_⟩
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.1 hv).2
      · intro hw
        obtain ⟨v, hv, hLv⟩ := hL.1.surjOn (htv hw)
        refine ⟨v, Finset.mem_filter.2 ⟨hv, ?_⟩, hLv⟩
        rw [hLv]
        exact hw
    have hs : s ∈ cpf Q.cs Q.chi := (hL.2 s hsv).2 (by rw [hst]; exact ht)
    have h1 : (s.image CPFVtx.root).image b = f.image b := by
      rw [← himg s hsv, hst, htf]
    have hsa : s.image CPFVtx.root ⊆ aPos Q.cs := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact hroot_mem v (hsv hv)
    have hsr : s.image CPFVtx.root = f := by
      apply Finset.Subset.antisymm
      · intro a ha
        have hba : b a ∈ f.image b := by
          rw [← h1]
          exact Finset.mem_image_of_mem b ha
        obtain ⟨a', ha', hba'⟩ := Finset.mem_image.1 hba
        have haa : a' = a := hinj (hf ha') (hsa ha) hba'
        rw [← haa]
        exact ha'
      · intro a ha
        have hba : b a ∈ (s.image CPFVtx.root).image b := by
          rw [h1]
          exact Finset.mem_image_of_mem b ha
        obtain ⟨a', ha', hba'⟩ := Finset.mem_image.1 hba
        have haa : a' = a := hinj (hsa ha') (hf ha) hba'
        rw [← haa]
        exact ha'
    rw [← hsr]
    exact (mem_gammaC_iff_exists Q _).2 ⟨s, hs, rfl⟩
  · -- `b ∘ b = id` on `Φ_{≥-1}` from `hq2`
    have hv := hvert a ha
    rw [← hbv a ha, ← hb _ (hL.1.mapsTo hv)]
    exact hq2 _ hv

/-- `toLex ⟨j, ·⟩` is injective on the fibre `j` (`Sigma.mk j` injective). -/
theorem toLex_mk_inj {B W : Type} [Group W] (pres : ParaPres B W) (j : Fin pres.r)
    {v w : CPFVtx (pres.Q j).B} (h : (toLex ⟨j, v⟩ : PVtx pres) = toLex ⟨j, w⟩) : v = w :=
  sigma_mk_injective (β := fun k => CPFVtx (pres.Q k).B) (toLex_inj.1 h)

/-- the other
fibres take the empty face. -/
theorem mem_cpfP_image_iff {B W : Type} [Group W] (pres : ParaPres B W) (j : Fin pres.r)
    (s : Finset (CPFVtx (pres.Q j).B)) :
    s.image (fun v => (toLex ⟨j, v⟩ : PVtx pres)) ∈ cpfP pres ↔ s ∈ cpf (pres.Q j).cs (pres.Q j).chi := by
  have hmem : ∀ v : CPFVtx (pres.Q j).B,
      (toLex ⟨j, v⟩ : PVtx pres) ∈ s.image (fun v => (toLex ⟨j, v⟩ : PVtx pres)) ↔ v ∈ s := by
    intro v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hwv⟩
      have hwv' : w = v := toLex_mk_inj pres j hwv
      rw [← hwv']
      exact hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  have hne : ∀ k, k ≠ j → ∀ v : CPFVtx (pres.Q k).B,
      (toLex ⟨k, v⟩ : PVtx pres) ∉ s.image (fun v => (toLex ⟨j, v⟩ : PVtx pres)) := by
    intro k hk v hv
    obtain ⟨w, -, hwv⟩ := Finset.mem_image.1 hv
    exact hk (congrArg Sigma.fst (toLex_inj.1 hwv)).symm
  unfold cpfP
  rw [F18.mem_joinF_iff]
  constructor
  · intro h
    obtain ⟨t, ht, hst⟩ := h j
    have hst' : s = t := by
      ext v
      rw [← hmem v]
      exact hst v
    rw [hst']
    exact ht
  · intro hs k
    by_cases hk : k = j
    · subst hk
      exact ⟨s, hs, hmem⟩
    · exact ⟨∅, (F16.cpf_isComplex _ _).1, fun v => iff_of_false (hne k hk v) (Finset.notMem_empty v)⟩

/-- at a `π`-fixed factor `j`, `T` maps the fibre `j` into itself; `L v` := the second component
(chosen by `Classical.choose`, no cast). -/
theorem exists_restrict {B W : Type} [Group W] (pres : ParaPres B W)
    (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (j : Fin pres.r) (hj : π j = j) :
    ∃ L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B,
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), T (toLex ⟨j, v⟩) = toLex ⟨j, L v⟩ := by
  have hex : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), ∃ w, T (toLex ⟨j, v⟩) = toLex ⟨j, w⟩ := by
    intro v hv
    have hx : (toLex ⟨j, v⟩ : PVtx pres) ∈ verts (cpfP pres) := (F50.Common.mem_verts_cpfP pres j v).2 hv
    have h1 : (ofLex (T (toLex ⟨j, v⟩))).1 = j := (hA0 _ hx).trans hj
    generalize T (toLex ⟨j, v⟩) = y at h1 ⊢
    obtain ⟨k, w⟩ := y
    have hk : k = j := h1
    subst hk
    exact ⟨w, rfl⟩
  classical
  refine ⟨fun v => if h : ∃ w, T (toLex ⟨j, v⟩) = toLex ⟨j, w⟩ then h.choose else v, fun v hv => ?_⟩
  have h := hex v hv
  simp only [dite_eq_left h]
  exact h.choose_spec

/-- The restriction `L` of a simplicial automorphism `T` of `CPF(P)` to a `π`-fixed factor is a simplicial automorphism
of `CPF(P_j)` (vertices: `T` bijective on the vertices and `π` injective; faces: `mem_cpfP_image_iff`). -/
theorem isSimpAut_restrict {B W : Type} [Group W] (pres : ParaPres B W)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T) (π : Equiv.Perm (Fin pres.r))
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (j : Fin pres.r) (hj : π j = j) (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B)
    (hLr : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), T (toLex ⟨j, v⟩) = toLex ⟨j, L v⟩) :
    IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L := by
  have hLm : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) := by
    intro v hv
    have hx : T (toLex ⟨j, v⟩) ∈ verts (cpfP pres) :=
      hT.1.mapsTo ((F50.Common.mem_verts_cpfP pres j v).2 hv)
    rw [hLr v hv] at hx
    exact (F50.Common.mem_verts_cpfP pres j _).1 hx
  refine ⟨⟨fun v hv => hLm v hv, fun v hv w hw hvw => ?_, fun w hw => ?_⟩, fun s hs => ?_⟩
  · have h1 : (toLex ⟨j, v⟩ : PVtx pres) = toLex ⟨j, w⟩ :=
      hT.1.injOn ((F50.Common.mem_verts_cpfP pres j v).2 hv) ((F50.Common.mem_verts_cpfP pres j w).2 hw)
        (by rw [hLr v hv, hLr w hw, hvw])
    exact toLex_mk_inj pres j h1
  · obtain ⟨x, hx, hTx⟩ := hT.1.surjOn ((F50.Common.mem_verts_cpfP pres j w).2 hw)
    obtain ⟨k, v⟩ := x
    have hx' : (toLex ⟨k, v⟩ : PVtx pres) ∈ verts (cpfP pres) := hx
    have hTx' : T (toLex ⟨k, v⟩) = toLex ⟨j, w⟩ := hTx
    have hk : k = j := by
      have h0 := hA0 _ hx'
      rw [hTx'] at h0
      have h0' : j = π k := h0
      exact π.injective (h0'.symm.trans hj.symm)
    subst hk
    have hv := (F50.Common.mem_verts_cpfP pres _ v).1 hx'
    refine ⟨v, hv, ?_⟩
    rw [hLr v hv] at hTx'
    exact toLex_mk_inj pres _ hTx'
  · have hsub : s.image (fun v => (toLex ⟨j, v⟩ : PVtx pres)) ⊆ verts (cpfP pres) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact (F50.Common.mem_verts_cpfP pres j v).2 (hs hv)
    have himg : (s.image (fun v => (toLex ⟨j, v⟩ : PVtx pres))).image T =
        (s.image L).image (fun v => (toLex ⟨j, v⟩ : PVtx pres)) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr (fun v hv => hLr v (hs hv))
    rw [← mem_cpfP_image_iff pres j s, ← mem_cpfP_image_iff pres j (s.image L), ← himg]
    exact hT.2 _ hsub

theorem setting {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B))
    (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T)
    (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (j : Fin pres.r) (hj : π j = j) :
    ∃ L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B,
      (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), T (toLex ⟨j, v⟩) = toLex ⟨j, L v⟩) ∧
      IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L ∧
      (∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q') ∧
      (∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
        ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v)) ∧
      (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs (g2 j) v) ∧
      ∃ b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ),
        (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root) ∧
        Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ))
          (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) ∧
        (∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
          (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi)) ∧
        ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a := by
  -- the restriction `L` and its simpliciality
  obtain ⟨L, hLr⟩ := exists_restrict pres T π hA0 j hj
  have hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L := isSimpAut_restrict pres T hT π hA0 j hj L hLr

  have hnj : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q' := by
    have key : ∀ j', π j = j' → ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j').G,
        n * pres.iota j q * n⁻¹ = pres.iota j' q' := by
      rintro j' rfl
      exact (F50.factor_sub cs χ σ pres hP T hT π n hA0 hn hA1 j).2.1
    exact key j hj
  -- `hsemi`: `hA1` at the one-factor tuples `Pi.mulSingle j q`, `Pi.mulSingle j q'`
  have hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v) := by
    intro q q' hqq v hv
    have hpe : pelt pres (Pi.mulSingle j q') = n * pelt pres (Pi.mulSingle j q) * n⁻¹ := by
      rw [F50.Common.pelt_mulSingle cs χ σ pres hP, F50.Common.pelt_mulSingle cs χ σ pres hP]
      exact hqq
    have h1 := hA1 _ _ hpe _ ((F50.Common.mem_verts_cpfP pres j v).2 hv)
    rw [hLr v hv, F50.Common.pact_mk, F50.Common.pact_mk, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same,
      hLr _ (F44.Vert.act_mem_verts _ _ q hv)] at h1
    exact toLex_mk_inj pres j h1
  -- `hq2`: `hA2` read in the fibre `j`
  have hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs (g2 j) v := by
    intro v hv
    have h1 := hA2 _ ((F50.Common.mem_verts_cpfP pres j v).2 hv)
    rw [hLr v hv, hLr _ (hL.1.mapsTo hv), F50.Common.pact_mk] at h1
    exact toLex_mk_inj pres j h1
  -- `L` is well defined on roots: vertices of one root differ by `act`, and `hsemi` carries `act` through `L`
  have hroot : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), ∀ w ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      v.root = w.root → (L v).root = (L w).root := by
    intro v hv w hw h
    obtain ⟨q, rfl⟩ := exists_act_of_root_eq (pres.Q j) hv hw h
    obtain ⟨q', hq'⟩ := hnj q
    have e := congrArg CPFVtx.root (hsemi q q' hq'.symm v hv)
    exact e.symm
  obtain ⟨b, hb, hbij, hface, hb2⟩ := exists_root_map (pres.Q j) L hL hroot
    (fun v hv => by
      have e := congrArg CPFVtx.root (hq2 v hv)
      exact e)
  exact ⟨L, hLr, hL, hnj, hsemi, hq2, b, hb, hbij, hface, hb2⟩

end F67.A3Set
