/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base049.Basic
public import Library.Base049.BaseApi
public import Library.Base049.C1Api
public import Library.Base049.ParaApi
public import Library.Base016.Main
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F49

namespace LinkApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every finite `W`, every `i` and every
presentation of `W_{I-i}` (a finite Coxeter system `cs'` with bicolouring `χ'`, an injective `e` onto `B - {i}` with
the inherited matrix and colouring, as in `LinkNegC5`): (i) the almost positive roots of `W` with `α_i`-coefficient
`0` are exactly the images of those of `W'`; (ii) `e` maps `Φ_{≥-1}(W')` into `Φ_{≥-1}(W)`; (iii) compatibility
restricts.  No named hypothesis. -/
theorem link_neg_restrict [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    (∀ b ∈ aPos cs, b i = 0 ↔ ∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b) ∧
      (∀ a' ∈ aPos cs', Finsupp.mapDomain e a' ∈ aPos cs) ∧
      ∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
        Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ Compat χ' a' b' := by
  have h1 := ParaApi.aPos_restrict_iff cs i cs' e he hrange hM
  have h2 := BaseApi.mapDomain_mem_aPos cs cs' e hM
  refine ⟨h1, h2, ?_⟩
  intro a' ha' b' hb'
  have hW := C1Api.compat_iff_fzDC cs χ ⟨χ.colour, χ.comm⟩ rfl
  have hW' := C1Api.compat_iff_fzDC cs' χ' ⟨χ'.colour, χ'.comm⟩ rfl
  have hfz := ParaApi.fzDC_restrict cs ⟨χ.colour, χ.comm⟩ i cs' ⟨χ'.colour, χ'.comm⟩ e he hrange hM hc
    a' ha' b' hb'
  rw [hW _ (h2 a' ha') _ (h2 b' hb'), hW' a' ha' b' hb', hfz, (Finsupp.mapDomain_injective he).ne_iff]

/-- count 2): the faces of `Γ(W)` containing `-α_i` are exactly
`{-α_i} ∪ e(g)`, `g ∈ Γ(W')`, for every `i` and every presentation of `W_{I-i}`.  No named hypothesis. -/
theorem link_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : LinkNegC5 χ := by
  unfold LinkNegC5
  intro i B' W' instB' instW' instFW' M' cs' χ' e he hrange hM hc f
  classical
  obtain ⟨h1, h2, h3⟩ := link_neg_restrict cs χ i cs' χ' e he hrange hM hc
  have hnegmem : -simpleRoot i ∈ aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  have hnotin : ∀ x' : B' →₀ ℝ, (Finsupp.mapDomain e x') i = 0 := by
    intro x'
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k', hk'⟩
    exact ((hrange i).2 ⟨k', hk'⟩) rfl
  have hneg := C1Api.compat_neg_simple cs χ i
  have hsymm := (C1Api.compat_c1 cs χ).1
  have hinj := Finsupp.mapDomain_injective (M := ℝ) he
  constructor
  · rintro ⟨hf, hif⟩
    rw [F16.CpfApi.mem_gammaC_iff] at hf
    obtain ⟨hfsub, hfcomp⟩ := hf
    have hb : ∀ b ∈ f, b ≠ -simpleRoot i → ∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b := by
      intro b hbf hbne
      have hcb : Compat χ (-simpleRoot i) b := hfcomp _ hif b hbf (Ne.symm hbne)
      exact (h1 b (hfsub hbf)).1 ((hneg b (hfsub hbf)).1 hcb)
    obtain ⟨g, hg⟩ : ∃ g : Finset (B' →₀ ℝ),
        ∀ b', b' ∈ g ↔ Finsupp.mapDomain e b' ∈ f.erase (-simpleRoot i) :=
      ⟨(f.erase (-simpleRoot i)).preimage (Finsupp.mapDomain e) (fun _ _ _ _ h => hinj h),
        fun b' => Finset.mem_preimage⟩
    have hgsub : ∀ b' ∈ g, b' ∈ aPos cs' := by
      intro b' hb'
      rw [hg, Finset.mem_erase] at hb'
      obtain ⟨c', hc'a, hc'e⟩ := hb _ hb'.2 hb'.1
      rwa [hinj hc'e] at hc'a
    refine ⟨g, ?_, ?_⟩
    · rw [F16.CpfApi.mem_gammaC_iff]
      refine ⟨fun b' hb' => hgsub b' hb', ?_⟩
      intro a' ha' b' hb' hab
      have ha'f := ((hg a').1 ha')
      have hb'f := ((hg b').1 hb')
      rw [Finset.mem_erase] at ha'f hb'f
      exact (h3 a' (hgsub a' ha') b' (hgsub b' hb')).1
        (hfcomp _ ha'f.2 _ hb'f.2 (hinj.ne hab))
    · ext x
      rw [Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        by_cases hxi : x = -simpleRoot i
        · exact Or.inl hxi
        · right
          obtain ⟨x', _, hx'e⟩ := hb x hx hxi
          refine ⟨x', ?_, hx'e⟩
          rw [hg, Finset.mem_erase, hx'e]
          exact ⟨hxi, hx⟩
      · rintro (rfl | ⟨x', hx', rfl⟩)
        · exact hif
        · exact (Finset.mem_erase.1 ((hg x').1 hx')).2
  · rintro ⟨g, hg, rfl⟩
    rw [F16.CpfApi.mem_gammaC_iff] at hg
    obtain ⟨hgsub, hgcomp⟩ := hg
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact hnegmem
      · exact h2 x' (hgsub hx')
    · intro a ha b hb hab
      rw [Finset.mem_insert, Finset.mem_image] at ha hb
      rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
      · exact absurd rfl hab
      · exact (hneg _ (h2 b' (hgsub hb'))).2 (hnotin b')
      · exact (hsymm _ (h2 a' (hgsub ha')) _ hnegmem).2 ((hneg _ (h2 a' (hgsub ha'))).2 (hnotin a'))
      · have hab' : a' ≠ b' := fun h => hab (h ▸ rfl)
        exact (h3 a' (hgsub ha') b' (hgsub hb')).2 (hgcomp a' ha' b' hb' hab')

end Exports

end LinkApi

end F49
