/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base053.Basic
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base045.Main
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Shared

/-! ## 1. Complexes: conjugating a simplicial automorphism -/

section General

variable {V : Type*} [LinearOrder V]

/-- **Conjugation of simplicial automorphisms**: if `G` and `T` are simplicial automorphisms of `X` and
`T'' ∘ G = G ∘ T` on the vertices of `X`, then `T''` is a simplicial automorphism of `X` (`T'' = G T G⁻¹` on
`verts X`). -/
theorem isSimpAut_conj (X : Finset (Finset V)) (G T T'' : V → V) (hG : IsSimpAut X G) (hT : IsSimpAut X T)
    (hT'' : ∀ x ∈ verts X, T'' (G x) = G (T x)) : IsSimpAut X T'' := by
  obtain ⟨hGb, hGf⟩ := hG
  obtain ⟨hTb, hTf⟩ := hT
  have key : ∀ y ∈ verts X, ∃ x ∈ verts X, G x = y := fun y hy => hGb.surjOn hy
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := key y hy
    rw [hT'' x hx]
    exact hGb.mapsTo (hTb.mapsTo hx)
  · intro y₁ hy₁ y₂ hy₂ h
    obtain ⟨x₁, hx₁, rfl⟩ := key y₁ hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := key y₂ hy₂
    rw [hT'' x₁ hx₁, hT'' x₂ hx₂] at h
    have e := hTb.injOn hx₁ hx₂ (hGb.injOn (hTb.mapsTo hx₁) (hTb.mapsTo hx₂) h)
    rw [e]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := key y hy
    obtain ⟨x', hx', rfl⟩ := hTb.surjOn hx
    exact ⟨G x', hGb.mapsTo hx', hT'' x' hx'⟩
  · intro s hs
    obtain ⟨s', hs'v, himg⟩ : ∃ s' ⊆ verts X, s'.image G = s := by
      refine ⟨(verts X).filter (fun x => G x ∈ s), Finset.filter_subset _ _, ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := key y (hs hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hTs' : s'.image T ⊆ verts X := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hTb.mapsTo (hs'v hx)
    have himg2 : s.image T'' = (s'.image T).image G := by
      rw [← himg, Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro x hx
      exact hT'' x (hs'v hx)
    rw [himg2, ← hGf _ hTs', ← hTf _ hs'v, hGf _ hs'v, himg]

end General

/-! ## 2. The factorwise vertex map `rhoHat` and the vertices of `CPF(P)` -/

section Rho

variable {B W : Type} [Group W]

def rhoHat {pres : ParaPres B W} (ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B) :
    PVtx pres → PVtx pres :=
  fun x => toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ k, CPFVtx (pres.Q k).B)

/-- `rhoHat` unfolded (definitional). -/
theorem rhoHat_apply {pres : ParaPres B W} (ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B)
    (x : PVtx pres) :
    rhoHat ρ x = toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ k, CPFVtx (pres.Q k).B) := rfl

/-- `rhoHat` on a vertex `(k, v)` (definitional). -/
theorem rhoHat_toLex {pres : ParaPres B W} (ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B)
    (k : Fin pres.r) (v : CPFVtx (pres.Q k).B) :
    rhoHat ρ (toLex (⟨k, v⟩ : Σ k, CPFVtx (pres.Q k).B)) = toLex (⟨k, ρ k v⟩ : Σ k, CPFVtx (pres.Q k).B) :=
  rfl

/-- `rhoHat` keeps the factor index (definitional). -/
theorem fst_ofLex_rhoHat {pres : ParaPres B W} (ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B)
    (x : PVtx pres) : (ofLex (rhoHat ρ x)).1 = (ofLex x).1 := rfl

/-- `pact` on a vertex `(k, v)` (definitional). -/
theorem pact_toLex (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (k : Fin pres.r) (v : CPFVtx (pres.Q k).B) :
    pact pres g (toLex (⟨k, v⟩ : Σ k, CPFVtx (pres.Q k).B)) =
      toLex (⟨k, act (pres.Q k).cs (g k) v⟩ : Σ k, CPFVtx (pres.Q k).B) := rfl

theorem cpfP_eq_joinF (pres : ParaPres B W) :
    cpfP pres = joinF fun j => cpf (pres.Q j).cs (pres.Q j).chi := rfl

/-- **Vertices of `CPF(P)`**: -/
theorem mem_verts_cpfP (pres : ParaPres B W) (k : Fin pres.r) (v : CPFVtx (pres.Q k).B) :
    toLex (⟨k, v⟩ : Σ k, CPFVtx (pres.Q k).B) ∈ verts (cpfP pres) ↔
      v ∈ verts (cpf (pres.Q k).cs (pres.Q k).chi) :=
  F18.mem_verts_joinF (fun j => cpf (pres.Q j).cs (pres.Q j).chi)
    (fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi) k v

/-- **The fibre of a vertex of `CPF(P)`** is a vertex of its factor. -/
theorem snd_mem_verts {pres : ParaPres B W} {x : PVtx pres} (hx : x ∈ verts (cpfP pres)) :
    (ofLex x).2 ∈ verts (cpf (pres.Q (ofLex x).1).cs (pres.Q (ofLex x).1).chi) :=
  (mem_verts_cpfP pres (ofLex x).1 (ofLex x).2).1 hx

/-- **`P` maps vertices of `CPF(P)` to vertices.** -/
theorem pact_mem_verts (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) {x : PVtx pres}
    (hx : x ∈ verts (cpfP pres)) : pact pres g x ∈ verts (cpfP pres) :=
  (mem_verts_cpfP pres (ofLex x).1 _).2
    (F18.OptApi.act_mem_verts (pres.Q (ofLex x).1).cs (pres.Q (ofLex x).1).chi (g (ofLex x).1) _
      (snd_mem_verts hx))

/-- **`rhoHat` of factorwise simplicial automorphisms is a bijection of the vertex set of `CPF(P)`.** -/
theorem rhoHat_bijOn {pres : ParaPres B W} {ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B}
    (hρ : ∀ k, IsSimpAut (cpf (pres.Q k).cs (pres.Q k).chi) (ρ k)) :
    Set.BijOn (rhoHat ρ) ↑(verts (cpfP pres)) ↑(verts (cpfP pres)) :=
  (F45.joinF_map (fun j => cpf (pres.Q j).cs (pres.Q j).chi) (fun j => cpf (pres.Q j).cs (pres.Q j).chi)
    (fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi) (fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi)
    ρ (fun k => (hρ k).1) (fun k => (hρ k).2)).1

/-- **`rhoHat` of factorwise simplicial automorphisms preserves faces of `CPF(P)` both ways.** -/
theorem rhoHat_face {pres : ParaPres B W} {ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B}
    (hρ : ∀ k, IsSimpAut (cpf (pres.Q k).cs (pres.Q k).chi) (ρ k)) :
    ∀ t ⊆ verts (cpfP pres), t ∈ cpfP pres ↔ t.image (rhoHat ρ) ∈ cpfP pres :=
  (F45.joinF_map (fun j => cpf (pres.Q j).cs (pres.Q j).chi) (fun j => cpf (pres.Q j).cs (pres.Q j).chi)
    (fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi) (fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi)
    ρ (fun k => (hρ k).1) (fun k => (hρ k).2)).2.1

/-- **`rhoHat` of factorwise simplicial automorphisms is a simplicial automorphism of `CPF(P)`.** -/
theorem rhoHat_isSimpAut {pres : ParaPres B W} {ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B}
    (hρ : ∀ k, IsSimpAut (cpf (pres.Q k).cs (pres.Q k).chi) (ρ k)) : IsSimpAut (cpfP pres) (rhoHat ρ) :=
  ⟨rhoHat_bijOn hρ, rhoHat_face hρ⟩

/-- **`rhoHat` commutes with the `P` action** when every `ρ k` commutes with `P_k` on the vertices of `CPF(P_k)`
(the hypothesis `hρc` of `rechoose_eq` / `a3_rechoose`). -/
theorem rhoHat_pact {pres : ParaPres B W} {ρ : ∀ k, CPFVtx (pres.Q k).B → CPFVtx (pres.Q k).B}
    (hρc : ∀ k (q : (pres.Q k).G), ∀ v ∈ verts (cpf (pres.Q k).cs (pres.Q k).chi),
      ρ k (act (pres.Q k).cs q v) = act (pres.Q k).cs q (ρ k v))
    (g : ∀ j, (pres.Q j).G) {x : PVtx pres} (hx : x ∈ verts (cpfP pres)) :
    rhoHat ρ (pact pres g x) = pact pres g (rhoHat ρ x) := by
  show toLex (⟨(ofLex x).1, ρ (ofLex x).1 (act (pres.Q (ofLex x).1).cs (g (ofLex x).1) (ofLex x).2)⟩ :
      Σ k, CPFVtx (pres.Q k).B) =
    toLex (⟨(ofLex x).1, act (pres.Q (ofLex x).1).cs (g (ofLex x).1) (ρ (ofLex x).1 (ofLex x).2)⟩ :
      Σ k, CPFVtx (pres.Q k).B)
  rw [hρc _ _ _ (snd_mem_verts hx)]

end Rho

/-! ## 3. The group side of a presentation -/

section Group

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A list product over `Fin n` whose factors are `1` except at `j` is its `j`-th factor (any monoid). -/
theorem list_prod_ofFn_eq_single {N : Type*} [Monoid N] : ∀ {n : ℕ} (f : Fin n → N) (j : Fin n),
    (∀ k, k ≠ j → f k = 1) → (List.ofFn f).prod = f j
  | 0, _, j, _ => j.elim0
  | n + 1, f, j, h => by
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ (Fin.succ_ne_zero i)
    · rw [h 0 (Fin.succ_ne_zero j').symm, one_mul]
      exact list_prod_ofFn_eq_single (fun i => f i.succ) j' (fun k hk => h _ (fun e => hk (Fin.succ_injective _ e)))

/-- **`pelt` of a single factor**: `pelt (Pi.mulSingle j x) = iota j x`. -/
theorem pelt_mulSingle (pres : ParaPres B W) (j : Fin pres.r) (x : (pres.Q j).G) :
    pelt pres (Pi.mulSingle j x) = pres.iota j x := by
  show (List.ofFn fun k => pres.iota k ((Pi.mulSingle j x : ∀ k, (pres.Q k).G) k)).prod = pres.iota j x
  rw [list_prod_ofFn_eq_single _ j]
  · simp
  · intro k hk
    simp [Pi.mulSingle_eq_of_ne hk]

theorem range_pelt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) : Set.range (pelt pres) = (stabF cs σ : Set W) :=
  (F18.pelt_injective_range cs χ σ pres hP).2

theorem pelt_injective (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B))
    (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) : Function.Injective (pelt pres) :=
  (F18.pelt_injective_range cs χ σ pres hP).1

/-- **The factor images lie in `Stab_W(σ)`** under `IsParaPres`. -/
theorem iota_mem_stabF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B))
    (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r) (x : (pres.Q j).G) :
    pres.iota j x ∈ stabF cs σ := by
  have h : pelt pres (Pi.mulSingle j x) ∈ Set.range (pelt pres) := ⟨_, rfl⟩
  rw [pelt_mulSingle, range_pelt cs χ σ pres hP] at h
  exact h

end Group

end Shared

end F53
