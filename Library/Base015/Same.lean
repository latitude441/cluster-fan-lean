/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Basic
public import Library.Base015.Glue
public import Library.Base015.Cite
public import Library.Base015.Func
public import Library.Base015.Pair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Same

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section SAME

variable {V : Type} [LinearOrder V]

theorem ontoAt_of_ontoAt_mid (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : OntoAt K L i → OntoAt K KA i := by
  intro h
  rw [Pair.ontoAt_iff_inclHom_eq_zero L K hL hK h2 i] at h
  rw [Pair.ontoAt_iff_inclHom_eq_zero KA K hKA hK (Finset.Subset.trans h1 h2) i,
    ← Func.inclHom_comp KA L K hKA hL h1 h2 i, h, LinearMap.zero_comp]

theorem injAt_mid_of_injAt (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : InjAt K KA i → InjAt K L i := by
  intro h
  rw [Pair.injAt_iff_surjective_inclHom KA K hKA hK (Finset.Subset.trans h1 h2) i,
    ← Func.inclHom_comp KA L K hKA hL h1 h2 i, LinearMap.coe_comp] at h
  rw [Pair.injAt_iff_surjective_inclHom L K hL hK h2 i]
  exact Function.Surjective.of_comp h

theorem ontoAt_mid_iff (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    OntoAt K L i ↔ OntoAt K KA i ∧ BRp KA L K i := by
  have hc := Func.inclHom_comp KA L K hKA hL h1 h2 i
  rw [Pair.ontoAt_iff_inclHom_eq_zero L K hL hK h2 i,
    Pair.ontoAt_iff_inclHom_eq_zero KA K hKA hK (Finset.Subset.trans h1 h2) i]
  show _ ↔ _ ∧ LinearMap.range (inclHom L K i) = LinearMap.range (inclHom KA K i)
  constructor
  · intro hb
    have hc0 : inclHom KA K i = 0 := by rw [← hc, hb, LinearMap.zero_comp]
    exact ⟨hc0, by rw [LinearMap.range_eq_bot.2 hb, LinearMap.range_eq_bot.2 hc0]⟩
  · rintro ⟨hc0, hr⟩
    rw [LinearMap.range_eq_bot.2 hc0] at hr
    exact LinearMap.range_eq_bot.1 hr

theorem injAt_iff_mid (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    InjAt K KA i ↔ InjAt K L i ∧ BRp KA L K i := by
  have hc := Func.inclHom_comp KA L K hKA hL h1 h2 i
  rw [Pair.injAt_iff_surjective_inclHom KA K hKA hK (Finset.Subset.trans h1 h2) i,
    Pair.injAt_iff_surjective_inclHom L K hL hK h2 i]
  show _ ↔ _ ∧ LinearMap.range (inclHom L K i) = LinearMap.range (inclHom KA K i)
  have hle : LinearMap.range (inclHom KA K i) ≤ LinearMap.range (inclHom L K i) := by
    rw [← hc]
    exact LinearMap.range_comp_le_range _ _
  constructor
  · intro hsurj
    have htop : LinearMap.range (inclHom KA K i) = ⊤ := LinearMap.range_eq_top.2 hsurj
    have hb : LinearMap.range (inclHom L K i) = ⊤ := top_le_iff.1 (htop ▸ hle)
    exact ⟨LinearMap.range_eq_top.1 hb, hb.trans htop.symm⟩
  · rintro ⟨hb, hr⟩
    rw [← LinearMap.range_eq_top, ← hr]
    exact LinearMap.range_eq_top.2 hb

/-- `BR-B_i ⇒ BR'_i`. -/
theorem brp_of_brb (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : BRB KA L i → BRp KA L K i := by
  -- `hK` (a binder of record, kept) is not needed: `Func.inclHom_comp` asks only `KA`, `L` to be complexes

  intro ha
  have ha' : LinearMap.range (inclHom KA L i) = ⊤ := LinearMap.range_eq_top.2 ha
  show LinearMap.range (inclHom L K i) = LinearMap.range (inclHom KA K i)
  rw [← Func.inclHom_comp KA L K hKA hL h1 h2 i, LinearMap.range_comp, ha', Submodule.map_top]

theorem brb_of_brv (KA L : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L) (h1 : KA ⊆ L)
    (i : ℤ) : BRV KA L i → BRB KA L i := by
  intro hv
  have : Subsingleton (relHomology L KA i) := hv
  have hker : LinearMap.ker (relProjHom L KA i) = ⊤ :=
    LinearMap.ker_eq_top.2 (LinearMap.ext fun _ => Subsingleton.elim _ _)
  show Function.Surjective (inclHom KA L i)
  rw [← LinearMap.range_eq_top, Cite.exact_at_total KA L hKA hL h1 i, hker]

theorem brp_of_subsingleton (KA L K : Finset (Finset V)) (i : ℤ) :
    Subsingleton (homology K i) → BRp KA L K i := by
  intro hs
  have : Subsingleton (Submodule ℤ (homology K i)) := (Submodule.subsingleton_iff ℤ).2 hs
  show LinearMap.range (inclHom L K i) = LinearMap.range (inclHom KA K i)
  exact Subsingleton.elim _ _

theorem lv_iff_combination (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    Subsingleton (homology K i) ↔ OntoAt K KA i ∧ BRp KA L K i ∧ InjAt K L i := by
  rw [Pair.ontoAt_iff_inclHom_eq_zero KA K hKA hK (Finset.Subset.trans h1 h2) i,
    Pair.injAt_iff_surjective_inclHom L K hL hK h2 i]
  constructor
  · intro hs
    have : Subsingleton (homology K i) := hs
    exact ⟨LinearMap.ext fun _ => Subsingleton.elim _ _, brp_of_subsingleton KA L K i hs,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · rintro ⟨hc0, hr, hb⟩
    have hr' : LinearMap.range (inclHom L K i) = LinearMap.range (inclHom KA K i) := hr
    rw [LinearMap.range_eq_bot.2 hc0, LinearMap.range_eq_top.2 hb] at hr'
    exact (Submodule.subsingleton_iff ℤ).1 (subsingleton_of_bot_eq_top hr'.symm)

theorem lv_of_combination (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L)
    (hK : IsComplex K) (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) :
    OntoAt K KA i → BRB KA L i → InjAt K L i → Subsingleton (homology K i) := by
  intro ho hB hI
  exact (lv_iff_combination KA L K hKA hL hK h1 h2 i).2
    ⟨ho, brp_of_brb KA L K hKA hL hK h1 h2 i hB, hI⟩

end SAME

section BRB

variable {V : Type} [LinearOrder V]

theorem brbUse (KA L K : Finset (Finset V)) (hKA : IsComplex KA) (hL : IsComplex L) (hK : IsComplex K)
    (h1 : KA ⊆ L) (h2 : L ⊆ K) (i : ℤ) : OntoAt K KA i → BRB KA L i → OntoAt K L i := by
  intro ho hB
  exact (ontoAt_mid_iff KA L K hKA hL hK h1 h2 i).2 ⟨ho, brp_of_brb KA L K hKA hL hK h1 h2 i hB⟩

end BRB

end F15.Same
