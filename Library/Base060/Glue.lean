/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.Basic
public import Library.Base049.Main
public import Library.Base050.Main
public import Library.Base051.Main
public import Library.Base052.Main
public import Library.Base052.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F60

namespace Glue

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

end Internal

section Exports

/-- Proof: -/
theorem lemma_ind
    {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (T : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T) (n : W)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (j : Fin pres.r) (F : Option F16.Refl) (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B)
    (hδ : IsColDiag (pres.Q j) δ)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩) :
    (pres.iota j u)⁻¹ * n ∈ Subgroup.normalizer (stabF cs σ : Set W) ∧
      ∀ i, ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (δ i)) := by
  exact F52.lemma_ind (hFA := @F50.faithful_cpf)
    cs χ σ pres hP T hT n hn hA1 j F u δ hδ hTj

/-- Proof: -/
theorem lemma_inv
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi))
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a)
    (q2 : (pres.Q j).G) (hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs q2 v)
    (hSQ : ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q2)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (m : ℕ) (D : Equiv.Perm (pres.Q j).B) (hD : IsColDiag (pres.Q j) D) (u' : (pres.Q j).G)
    (hform : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      L v = (Rx (pres.Q j).chi)^[m] (dact D (act (pres.Q j).cs u' v))) :
    D * D = 1 := by
  exact F52.lemma_inv (hE1a := @F51.dih_inter_diag) (hFA := @F50.faithful_cpf) (hSchur := @F50.schur_step)
    cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2 q2 hq2 hSQ m D hD u' hform

open Classical in
/-- Proof: -/
theorem thm_lp
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi)) :
    (∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B), IsColDiag (pres.Q j) D ∧
        ∀ a ∈ aPos (pres.Q j).cs,
          b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) ∧
      (Even (pres.Q j).chi.order → ∀ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B),
        (∀ i i', (pres.Q j).M (D i) (D i') = (pres.Q j).M i i') →
        (∀ a ∈ aPos (pres.Q j).cs,
          b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) →
        ∀ i, (pres.Q j).chi.colour (D i) = (pres.Q j).chi.colour i) := by
  exact F52.thm_lp (hISO := (fun {B' W'} _ {M'} _ _ cs' hirr' χ' F' hF' hface' => F51.iso_dih_diag (fun _ _ _ _ _ _ cs'' χ'' => F49.compat_c1 cs'' χ'') (fun _ _ _ _ _ _ cs'' χ'' => F49.link_neg cs'' χ'') cs' cs' hirr' hirr' χ' χ' F' hF' hface')) (hE1a := @F51.dih_inter_diag) (hNJ := @F51.nj_even) (hMAX := @F51.maxconj) (hXW := @F51.xw)
    cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface

open Classical in
/-- Proof: -/
theorem fu_step1
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi))
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a) :
    ∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B), IsColDiag (pres.Q j) D ∧
      (∀ a ∈ aPos (pres.Q j).cs,
        b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) ∧
      (s = true → D * D = 1) := by
  exact F52.fu_step1 (hISO := (fun {B' W'} _ {M'} _ _ cs' hirr' χ' F' hF' hface' => F51.iso_dih_diag (fun _ _ _ _ _ _ cs'' χ'' => F49.compat_c1 cs'' χ'') (fun _ _ _ _ _ _ cs'' χ'' => F49.link_neg cs'' χ'') cs' cs' hirr' hirr' χ' χ' F' hF' hface')) (hE1a := @F51.dih_inter_diag) (hNJ := @F51.nj_even) (hMAX := @F51.maxconj) (hXW := @F51.xw)
    cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2

open Classical in
/-- Proof: -/
theorem thm_fu_jv72
    (hJV72 : ∀ (Q' : CoxFactor), 2 ≤ Fintype.card Q'.B → ∀ L' : CPFVtx Q'.B → CPFVtx Q'.B,
      IsSimpAut (cpf Q'.cs Q'.chi) L' → (∀ v ∈ verts (cpf Q'.cs Q'.chi), (L' v).root = v.root) →
        ∃ q : Q'.G, ∀ v ∈ verts (cpf Q'.cs Q'.chi), L' v = act Q'.cs q v)
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi))
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a)
    (q2 : (pres.Q j).G) (hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs q2 v)
    (hSQ : ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q2)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    ∃ (D : Equiv.Perm (pres.Q j).B) (u' : (pres.Q j).G), IsColDiag (pres.Q j) D ∧ D * D = 1 ∧
      (∀ i, (n * (pres.iota j u')⁻¹) * pres.iota j ((pres.Q j).cs.simple i) * (n * (pres.iota j u')⁻¹)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (D i))) ∧
      ((∃ e k : ℕ, e ≤ 1 ∧ (∀ q : (pres.Q j).G, ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
            (Rx (pres.Q j).chi)^[k] (act (pres.Q j).cs q v) = act (pres.Q j).cs q ((Rx (pres.Q j).chi)^[k] v)) ∧
          ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
          (Rx (pres.Q j).chi)^[k] (L v) =
            Sx (pres.Q j).chi ((Rx (pres.Q j).chi)^[e] (dact D (act (pres.Q j).cs u' ((Rx (pres.Q j).chi)^[k] v))))) ∨
        (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L v = dact D (act (pres.Q j).cs u' v)) ∨
        (Even (pres.Q j).chi.order ∧ ∃ δ'' : Equiv.Perm (pres.Q j).B,
          (∀ i, δ'' i = F16.opp (pres.Q j).cs Set.univ (D i)) ∧ IsColDiag (pres.Q j) δ'' ∧ δ'' * δ'' = 1 ∧
          ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
            L v = act (pres.Q j).cs (F16.longest (pres.Q j).cs Set.univ) (dact δ'' (act (pres.Q j).cs u' v)))) := by
  exact F52.thm_fu (hISO := (fun {B' W'} _ {M'} _ _ cs' hirr' χ' F' hF' hface' => F51.iso_dih_diag (fun _ _ _ _ _ _ cs'' χ'' => F49.compat_c1 cs'' χ'') (fun _ _ _ _ _ _ cs'' χ'' => F49.link_neg cs'' χ'') cs' cs' hirr' hirr' χ' χ' F' hF' hface')) (hE1a := @F51.dih_inter_diag) (hNJ := @F51.nj_even) (hMAX := @F51.maxconj) (hXW := @F51.xw) (hFA := @F50.faithful_cpf) (hSchur := @F50.schur_step) (hJV72 := hJV72)
    cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2 q2 hq2 hSQ

open Classical in
/-- Proof: -/
theorem fu_b1_jv72
    (hJV72 : ∀ (Q' : CoxFactor), 2 ≤ Fintype.card Q'.B → ∀ L' : CPFVtx Q'.B → CPFVtx Q'.B,
      IsSimpAut (cpf Q'.cs Q'.chi) L' → (∀ v ∈ verts (cpf Q'.cs Q'.chi), (L' v).root = v.root) →
        ∃ q : Q'.G, ∀ v ∈ verts (cpf Q'.cs Q'.chi), L' v = act Q'.cs q v)
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi))
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a)
    (q2 : (pres.Q j).G) (hq2 : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), L (L v) = act (pres.Q j).cs q2 v)
    (hSQ : ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j q2)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))) :
    ∃ (F : Option F16.Refl) (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B) (k : ℕ),
      IsColDiag (pres.Q j) δ ∧ δ * δ = 1 ∧ (F = none → k = 0) ∧
      (∀ i, ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (δ i))) ∧
      (∀ q : (pres.Q j).G, ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
            (Rx (pres.Q j).chi)^[k] (act (pres.Q j).cs q v) = act (pres.Q j).cs q ((Rx (pres.Q j).chi)^[k] v)) ∧
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        (Rx (pres.Q j).chi)^[k] (L v) = pieceT (pres.Q j) F u δ ((Rx (pres.Q j).chi)^[k] v) := by
  exact F52.fu_b1 (hISO := (fun {B' W'} _ {M'} _ _ cs' hirr' χ' F' hF' hface' => F51.iso_dih_diag (fun _ _ _ _ _ _ cs'' χ'' => F49.compat_c1 cs'' χ'') (fun _ _ _ _ _ _ cs'' χ'' => F49.link_neg cs'' χ'') cs' cs' hirr' hirr' χ' χ' F' hF' hface')) (hE1a := @F51.dih_inter_diag) (hNJ := @F51.nj_even) (hMAX := @F51.maxconj) (hXW := @F51.xw) (hFA := @F50.faithful_cpf) (hSchur := @F50.schur_step) (hJV72 := hJV72)
    cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface hb2 q2 hq2 hSQ

end Exports

end Glue

end F60
