/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base046.Basic
public import Library.Base046.Fam
public import Library.Base046.Neg
public import Library.Base046.Trans
public import Library.Base046.JoinSel
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base039.Main
public import Library.Base043.Main
public import Library.Base046.KindM

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F46

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `K_i[X]` is a complex. -/
theorem KS_isComplex {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : IsComplex (KS k) := by
  exact Fam.KS_isComplex k

/-- the family member on its vertex type is a complex and
`KX k ≅ K_i[X]` both ways. -/
theorem KX_spec {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) :
    IsComplex (KX k) ∧ SimpIso (KX k) (KS k) ∧ SimpIso (KS k) (KX k) := by
  exact Fam.KX_spec k

/-- the faces of `K_i[X]` are the faces of `K_i` all of whose atoms have a
kind in `X` (read with the index's eigen datum). -/
theorem mem_KS {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) (s : Finset (AtomOf (PVtx k.i.idx.pres))) :
    s ∈ KS k ↔ s ∈ memberK k.i.idx.pres k.i.idx.T ∧
      ∀ a ∈ s, ∃ x ∈ k.X, F39.HasKind k.i.idx.T (KE k) a.val x := by
  exact Fam.mem_KS k s

/-- the rank of the family member is `rank P_i`. -/
theorem Kr_eq {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : Kr k = rankP k.i.idx.pres := by
  exact Fam.Kr_eq k

/-- the link of a face `s` of the family member `KX k` is
isomorphic to the link of a face `t` of `K_i[X]` with as many atoms. -/
theorem link_KX {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) (s : Finset (KV k)) (hs : s ∈ KX k) :
    ∃ t ∈ KS k, t.card = s.card ∧ SimpIso (link (KX k) s) (link (KS k) t) := by
  exact Fam.link_KX k s hs

theorem eigS_one {B W : Type} [Group W] (pres : ParaPres B W) (u : ∀ j, (pres.Q j).G)
    (δ : ∀ j, Equiv.Perm (pres.Q j).B) : eigS pres u δ (fun _ => 1) = F39.eigP pres u δ := by
  exact Fam.eigS_one pres u δ

section General

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

theorem kindSel_transport (Y : Finset (Finset V)) (Y' : Finset (Finset V')) (T : V → V) (T' : V' → V')
    (Ψ : V → V') (E : V → ℝ → Prop) (E' : V' → ℝ → Prop) (hY : IsComplex Y) (hY' : IsComplex Y')
    (hTm : Set.MapsTo T ↑(verts Y) ↑(verts Y))
    (hbij : Set.BijOn Ψ ↑(verts Y) ↑(verts Y'))
    (hface : ∀ t ⊆ verts Y, t ∈ Y ↔ t.image Ψ ∈ Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v))
    (hE : ∀ v ∈ verts Y, T v = v → ∀ ε : ℝ, E' (Ψ v) ε ↔ E v ε) (X : Set F39.Kind) :
    SimpIso (F39.kindSel (orbitC Y T) T E X) (F39.kindSel (orbitC Y' T') T' E' X) := by
  exact Trans.kindSel_transport Y Y' T T' Ψ E E' hY hY' hTm hbij hface hT hE X

/-- reading the eigen datum with the opposite sign selects the exchanged kinds,
`K[X]` for `-E` is `K[kindSwap '' X]` for `E` (no hypothesis). -/
theorem kindSel_neg (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (X : Set F39.Kind) :
    F39.kindSel K T (fun v ε => E v (-ε)) X = F39.kindSel K T E (kindSwap '' X) := by
  exact Neg.kindSel_neg K T E X

/-- the induced subcomplex of `K * L` on `S ⊔ S'` is
`K[S] * L[S']` (no hypothesis). -/
theorem induced_join (K : Finset (Finset V)) (L : Finset (Finset V')) (S : Finset V) (S' : Finset V') :
    induced (join K L) (joinFace S S') = join (induced K S) (induced L S') := by
  exact JoinSel.induced_join K L S S'

end General

/-- for every eigen datum `E` and every set of kinds `X`, a
set `A` of atoms of `K(P, T)` is a face of `K(P, T)[X]` iff for every `j` its part over `{j, π j}` is a face of
the orbit part `K_{j, π j}[X]` (`(K_1 * ... * K_q)[X] = K_1[X] * ... * K_q[X]`, internally). -/
theorem kindSel_orbit_join {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (E : PVtx pres → ℝ → Prop) (X : Set F39.Kind) (A : Finset (AtomOf (PVtx pres)))
    (hA : A ⊆ verts (memberK pres T)) :
    A ∈ F39.kindSel (memberK pres T) T E X ↔
      ∀ j, A.filter (fun a => fibIdx a.val ⊆ {j, π j}) ∈ F39.kindSel (orbPart pres T π j) T E X := by
  exact JoinSel.kindSel_orbit_join pres T π g2 hT hA0 hA2 E X A hA

/--  Named hypothesis: `hP : -/
theorem jLess_kind (𝒳 : Set (Set F39.Kind)) (hP : PJE) : JLess (@KV 𝒳) (@KX 𝒳) (@Kr 𝒳) := by
  exact KindM.jLess_kind 𝒳 hP

/-- "if every family member of smaller rank is CM, every
join-irreducible one is LV"; every family member is
Cohen-Macaulay over `ℤ`.  Named hypotheses: `hP : -/
theorem isCM_kind (𝒳 : Set (Set F39.Kind)) (hP : PJE) (hV : VLess (@KV 𝒳) (@KX 𝒳) (@Kr 𝒳)) :
    ∀ k : KIdx 𝒳, IsCM (KX k) := by
  exact KindM.isCM_kind 𝒳 hP hV

end F46
