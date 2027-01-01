/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace Cplx

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {V : Type*} [LinearOrder V]

/-- The left vertex of an edge of a complex is a vertex. -/
theorem pair_mem_left {O : Finset (Finset V)} (hO : IsComplex O) {a b : V}
    (h : ({a, b} : Finset V) ∈ O) : ({a} : Finset V) ∈ O :=
  hO.2 _ h _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a {b}))

/-- The right vertex of an edge of a complex is a vertex. -/
theorem pair_mem_right {O : Finset (Finset V)} (hO : IsComplex O) {a b : V}
    (h : ({a, b} : Finset V) ∈ O) : ({b} : Finset V) ∈ O :=
  hO.2 _ h _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))

end Internal

section Exports

/-- `G`, `BAD` vertex sets covering
the vertices of `O`; `Γ` a graph; (S) for every edge `{z, z'}` of `O` inside
`G`, `Φ z ∪ Φ z'` lies in one component of `Γ`; (BR-comp) (`BRComp`).
Then `⋃_{z ∈ G} Φ z` lies in one component of `Γ`. a vertex in both is treated as
a `G`-vertex. -/
theorem locGlob {V V' : Type} [LinearOrder V] (O : Finset (Finset V)) (hO : IsComplex O)
    (hconn : SkeletonConnected O) (G BAD : Finset V)
    (hcov : ∀ v, ({v} : Finset V) ∈ O → v ∈ G ∨ v ∈ BAD) (Γ : SimpleGraph V') (Φ : V → Set V')
    (hNE : ∀ z ∈ G, ({z} : Finset V) ∈ O → (Φ z).Nonempty)
    (hS : ∀ z ∈ G, ∀ z' ∈ G, ({z, z'} : Finset V) ∈ O → ∀ a ∈ Φ z, ∀ b ∈ Φ z', Γ.Reachable a b)
    (hC1 : ∀ z ∈ G, ({z} : Finset V) ∈ O → ∀ a ∈ Φ z, ∀ b ∈ Φ z, Γ.Reachable a b)
    (hBR : BRComp O G BAD Γ Φ) :
    ∀ z ∈ G, ∀ z' ∈ G, ({z} : Finset V) ∈ O → ({z'} : Finset V) ∈ O →
      ∀ a ∈ Φ z, ∀ b ∈ Φ z', Γ.Reachable a b := by
  intro z hz z' hz' hzO hz'O a ha b hb

  have key : ∀ v, Relation.ReflTransGen (fun x y : V => ({x, y} : Finset V) ∈ O) v z' →
      (v ∈ G → ∀ a' ∈ Φ v, Γ.Reachable a' b) ∧
      (v ∈ BAD → ∀ w ∈ BAD,
        Relation.ReflTransGen (fun x y : V => ({x, y} : Finset V) ∈ induced O BAD) w v →
        ∀ g ∈ G, ({g, w} : Finset V) ∈ O → ∀ a' ∈ Φ g, Γ.Reachable a' b) := by
    intro v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨fun _ a' ha' => hC1 z' hz' hz'O a' ha' b hb, ?_⟩
      intro hz'B w hw hwz' g hg hgw a' ha'
      exact hBR w hw z' hz'B hwz' g hg z' hz' hgw
        (by rw [Finset.pair_eq_singleton]; exact hz'O) a' ha' b hb
    | @head v u hvu hu ih =>
      have huO : ({u} : Finset V) ∈ O := pair_mem_right hO hvu
      have huv : ({u, v} : Finset V) ∈ O := by rw [Finset.pair_comm]; exact hvu
      obtain ⟨ihG, ihB⟩ := ih
      refine ⟨?_, ?_⟩
      · intro hvG a' ha'
        rcases hcov u huO with huG | huB
        · obtain ⟨c, hc⟩ := hNE u huG huO
          exact (hS v hvG u huG hvu a' ha' c hc).trans (ihG huG c hc)
        · exact ihB huB u huB Relation.ReflTransGen.refl v hvG hvu a' ha'
      · intro hvB w hw hwv g hg hgw a' ha'
        rcases hcov u huO with huG | huB
        · obtain ⟨c, hc⟩ := hNE u huG huO
          exact (hBR w hw v hvB hwv g hg u huG hgw huv a' ha' c hc).trans (ihG huG c hc)
        · have hvuB : ({v, u} : Finset V) ∈ induced O BAD := by
            rw [F1.Sphere.mem_induced]
            exact ⟨hvu, Finset.insert_subset_iff.2 ⟨hvB, Finset.singleton_subset_iff.2 huB⟩⟩
          exact ihB huB w hw (hwv.tail hvuB) g hg hgw a' ha'
  exact (key z (hconn z z' hzO hz'O)).1 hz a ha

/-- With (NE) (as in `locGlob`), (BR) and (BE): (BR-comp). -/
theorem locGlob_V {V V' : Type} [LinearOrder V] (O : Finset (Finset V)) (hO : IsComplex O)
    (G BAD : Finset V) (Γ : SimpleGraph V') (Φ : V → Set V')
    (hNE : ∀ z ∈ G, ({z} : Finset V) ∈ O → (Φ z).Nonempty)
    (hBRv : ∀ w ∈ BAD, ∀ z ∈ G, ∀ z' ∈ G, ({z, w} : Finset V) ∈ O → ({z', w} : Finset V) ∈ O →
      ∀ a ∈ Φ z, ∀ b ∈ Φ z', Γ.Reachable a b)
    (hBE : ∀ w₁ ∈ BAD, ∀ w₂ ∈ BAD, w₁ ≠ w₂ → ({w₁, w₂} : Finset V) ∈ O →
      ∃ z ∈ G, ({z, w₁} : Finset V) ∈ O ∧ ({z, w₂} : Finset V) ∈ O) :
    BRComp O G BAD Γ Φ := by
  intro w hw w' hw' hpath
  revert hw'
  induction hpath with
  | refl =>
    intro _ z hz z' hz' hzw hz'w a ha b hb
    exact hBRv w hw z hz z' hz' hzw hz'w a ha b hb
  | @tail u x _ hux ih =>
    intro hx z hz z' hz' hzw hz'x a ha b hb
    rw [F1.Sphere.mem_induced] at hux
    obtain ⟨huxO, huxB⟩ := hux
    have huB : u ∈ BAD := huxB (Finset.mem_insert_self u {x})
    by_cases hux' : u = x
    · subst hux'
      exact ih huB z hz z' hz' hzw hz'x a ha b hb
    · obtain ⟨z'', hz'', hz''u, hz''x⟩ := hBE u huB x hx hux' huxO
      obtain ⟨c, hc⟩ := hNE z'' hz'' (pair_mem_left hO hz''u)
      exact (ih huB z hz z'' hz'' hzw hz''u a ha c hc).trans
        (hBRv x hx z'' hz'' z' hz' hz''x hz'x c hc b hb)

/-- `O` a complex; no face of `O` holds two
distinct `P`-vertices); `Γ` a graph; `Φ c : Then the points `Φ u` (`u` a `U`-vertex) and `c p` (`p` a
`P`-vertex) lie in one component of `Γ` (any two are `Γ.Reachable`). The library's disjointness of `U` and `P` is
not needed and is dropped (the strongest true form; -/
theorem atomGlue {V V' : Type} [LinearOrder V] (O : Finset (Finset V)) (hO : IsComplex O)
    (U P : Finset V)
    (hind : ∀ s ∈ O, ∀ p ∈ s, ∀ p' ∈ s, p ∈ P → p' ∈ P → p = p') (Γ : SimpleGraph V') (Φ c : V → V')
    (hΦ : ∀ u ∈ U, ∀ u' ∈ U, ({u, u'} : Finset V) ∈ O → Φ u = Φ u' ∨ Γ.Adj (Φ u) (Φ u'))
    (hCL : ∀ p ∈ P, ∀ u ∈ U, ({p, u} : Finset V) ∈ O → Γ.Adj (c p) (Φ u))
    (hconn : SkeletonConnected (induced O (U ∪ P))) :
    ∀ a ∈ Φ '' {u | u ∈ U ∧ ({u} : Finset V) ∈ O} ∪ c '' {p | p ∈ P ∧ ({p} : Finset V) ∈ O},
      ∀ b ∈ Φ '' {u | u ∈ U ∧ ({u} : Finset V) ∈ O} ∪ c '' {p | p ∈ P ∧ ({p} : Finset V) ∈ O},
        Γ.Reachable a b := by
  classical
  -- (the complex hypothesis is not needed: faces of `O[U ∪ P]` are used only through their vertices)
  have _hO : IsComplex O := hO
  -- `ψ v` is `Φ v` on `U` and `c v` elsewhere
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V → V', ∀ v, ψ v = if v ∈ U then Φ v else c v := ⟨_, fun _ => rfl⟩
  -- every edge of `O[U ∪ P]` goes to equal or adjacent points
  have hedge : ∀ v v', ({v, v'} : Finset V) ∈ induced O (U ∪ P) → Γ.Reachable (ψ v) (ψ v') := by
    intro v v' h
    rw [F1.Sphere.mem_induced] at h
    obtain ⟨hvv', hsub⟩ := h
    have hv : v ∈ U ∪ P := hsub (Finset.mem_insert_self v {v'})
    have hv' : v' ∈ U ∪ P := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
    rw [Finset.mem_union] at hv hv'
    by_cases hvU : v ∈ U <;> by_cases hv'U : v' ∈ U
    · rw [hψ, hψ, ite_eq_left hvU, ite_eq_left hv'U]
      rcases hΦ v hvU v' hv'U hvv' with h | h
      · rw [h]
      · exact h.reachable
    · have hv'P : v' ∈ P := hv'.resolve_left hv'U
      rw [hψ, hψ, ite_eq_left hvU, ite_eq_right hv'U]
      have h' : ({v', v} : Finset V) ∈ O := by rw [Finset.pair_comm]; exact hvv'
      exact (hCL v' hv'P v hvU h').reachable.symm
    · have hvP : v ∈ P := hv.resolve_left hvU
      rw [hψ, hψ, ite_eq_right hvU, ite_eq_left hv'U]
      exact (hCL v hvP v' hv'U hvv').reachable
    · have hvP : v ∈ P := hv.resolve_left hvU
      have hv'P : v' ∈ P := hv'.resolve_left hv'U
      have hveq : v = v' := hind _ hvv' v (Finset.mem_insert_self v {v'}) v'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) hvP hv'P
      rw [hveq]

  have hpath : ∀ v v', Relation.ReflTransGen
      (fun x y : V => ({x, y} : Finset V) ∈ induced O (U ∪ P)) v v' → Γ.Reachable (ψ v) (ψ v') := by
    intro v v' h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih => exact ih.trans (hedge _ _ hbc)
  -- every point of the two images is reachable from `ψ` of a vertex of `O[U ∪ P]`
  have hpt : ∀ a ∈ Φ '' {u | u ∈ U ∧ ({u} : Finset V) ∈ O} ∪ c '' {p | p ∈ P ∧ ({p} : Finset V) ∈ O},
      ∃ v, ({v} : Finset V) ∈ induced O (U ∪ P) ∧ Γ.Reachable a (ψ v) := by
    intro a ha
    rcases ha with ⟨u, ⟨huU, huO⟩, rfl⟩ | ⟨p, ⟨hpP, hpO⟩, rfl⟩
    · refine ⟨u, ?_, ?_⟩
      · rw [F1.Sphere.mem_induced]
        exact ⟨huO, Finset.singleton_subset_iff.2 (Finset.mem_union_left P huU)⟩
      · rw [hψ, ite_eq_left huU]
    · refine ⟨p, ?_, ?_⟩
      · rw [F1.Sphere.mem_induced]
        exact ⟨hpO, Finset.singleton_subset_iff.2 (Finset.mem_union_right U hpP)⟩
      · rw [hψ]
        by_cases hpU : p ∈ U
        · rw [ite_eq_left hpU]
          have h' : ({p, p} : Finset V) ∈ O := by rw [Finset.pair_eq_singleton]; exact hpO
          exact (hCL p hpP p hpU h').reachable
        · rw [ite_eq_right hpU]
  intro a ha b hb
  obtain ⟨v, hv, hav⟩ := hpt a ha
  obtain ⟨v', hv', hbv'⟩ := hpt b hb
  exact hav.trans ((hpath v v' (hconn v v' hv hv')).trans hbv'.symm)

/-- Z) = 0, U nonempty => O[U u P] is connected"; For a `ℤ`-homology `(e - 1)`-sphere `O` and vertex sets `U`, `P`: if
`H~^{e-2}(O[(U ∪ P)ᶜ]; (No `e ≥ 2`, no disjointness
and no independence are needed; with a `U`-vertex, "connected" in the library's sense.) -/
theorem fpfree_skeletonConnected {V : Type} [LinearOrder V] [Fintype V] (O : Finset (Finset V)) (e : ℤ)
    (hO : IsHomologySphere O (e - 1)) (U P : Finset V)
    (hAD : Subsingleton (cohomology (induced O (U ∪ P)ᶜ) (e - 2))) :
    SkeletonConnected (induced O (U ∪ P)) := by

  have h := Glue.alexander_duality O (e - 1) hO (U ∪ P) 0
  have hdeg : e - 1 - 1 - 0 = e - 2 := by omega
  rw [hdeg] at h
  have hH : Subsingleton (homology (induced O (U ∪ P)) 0) :=
    (Equiv.subsingleton_congr h.some.toEquiv).2 hAD

  exact (Glue.deg0_homology_subsingleton_iff _ (F1.Sphere.isComplex_induced O _ hO.1)).1 hH

end Exports

end Cplx

end F24
