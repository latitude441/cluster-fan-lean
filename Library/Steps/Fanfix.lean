/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotcm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANFIX

open F1 F16 F74 ROTCM

attribute [local instance] F16.AtomOf.linearOrder

/-- The vertex maps of a group that acts on the vertices. -/
def maps (Θ ι : Type) [Group Θ] [MulAction Θ ι] : Set (ι → ι) := Set.range fun (θ : Θ) (v : ι) => θ • v

/-- `Φ` is a complete simplicial fan in a real vector space `U` with a vector `ρ v` on each ray; a finite group `Θ`
acts on the vertices and by linear maps on `U`, moves the vectors `ρ v` accordingly and maps cones to cones. Then
(1) the atoms are the orbits of `Θ` that are faces of `Φ`;
(2) the union of atoms is a bijection from the faces of the orbit complex onto the invariant faces of `Φ`, and it keeps and reflects inclusion;
(3) the cones over the faces of the orbit complex, with the sums over the atoms as vectors, form a complete simplicial fan in the space of the fixed points;
(4) different faces give different cones.

Source: Lemma 7.1 of "Cluster parking functions and the doubled cluster fan" (Lemma 2.31 of "Convex polytopes and
cluster stability spaces from doubled cluster fans").

Hand proof: Let x be a point of the fixed space and let c be the face whose open cone contains x. Each map of the
group sends the open cone of c to that of the image of c and fixes x, so it keeps c, and it keeps the coefficients of
x. Hence the coefficients are constant on each orbit in c, and x is a positive combination of the orbit sums. So the
cones of the orbit sums cover the fixed space. They are simplicial, because the orbits in a face are disjoint and the
rays of a face are independent; and two of them meet in the cone of the common orbits, because this is true for the
cones of the unions. An invariant face is the union of the orbits that it contains. Such an orbit is a face, and it is
a minimal nonempty invariant face; conversely a minimal nonempty invariant face contains the orbit of each of its
vertices, so it is one orbit. Orbits are disjoint, so inclusion of sets of orbits is inclusion of their unions. If two
cones are equal then the faces are equal: a vertex of the first face outside the second would have its vector in the
cone of the intersection, against independence.

Fidelity: The group acts on the index set of the rays, and it acts on the space by linear maps through a homomorphism;
the vectors are equivariant. The statement adds the description of the minimal invariant faces and the statement on
inclusions. -/
def UNIT_FANFIX : Prop :=
  ∀ (U ι Θ : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [Group Θ] [Finite Θ] [MulAction Θ ι] (σ : Θ →* Module.End ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)), IsCompleteFan ⊤ ρ Φ → (∀ (θ : Θ) (v : ι), {v} ∈ Φ → ρ (θ • v) = σ θ (ρ v)) → (∀ (θ : Θ), ∀ c ∈ Φ, c.image (fun v => θ • v) ∈ Φ) →
      (∀ a : Finset ι, a ∈ atomsS Φ (maps Θ ι) ↔ a ∈ Φ ∧ ∃ v, (a : Set ι) = MulAction.orbit Θ v) ∧
      ((∀ s : Finset ι, (s ∈ Φ ∧ ∀ θ : Θ, s.image (fun v => θ • v) = s) ↔ ∃ S ∈ orbitS Φ (maps Θ ι), S.biUnion AtomOf.val = s) ∧
        ∀ S ∈ orbitS Φ (maps Θ ι), ∀ S' ∈ orbitS Φ (maps Θ ι), (S.biUnion AtomOf.val ⊆ S'.biUnion AtomOf.val ↔ S ⊆ S')) ∧
      IsCompleteFan (⨅ θ : Θ, LinearMap.ker (σ θ - 1)) (orbitSum ρ) (orbitS Φ (maps Θ ι)) ∧
      ∀ A ∈ orbitS Φ (maps Θ ι), ∀ A' ∈ orbitS Φ (maps Θ ι), coneOf (orbitSum ρ) A = coneOf (orbitSum ρ) A' → A = A'

end FANFIX

namespace FANFIX

open F1 F16 F74 ROTCM

attribute [local instance] F16.AtomOf.linearOrder

theorem inv_maps {Θ ι : Type} [LinearOrder ι] [Group Θ] [MulAction Θ ι] {s : Finset ι} : ROTCM.Inv (maps Θ ι) s ↔ ∀ θ : Θ, s.image (fun v => θ • v) = s := by
  unfold ROTCM.Inv maps; simp only [Set.forall_mem_range]

theorem cone_sub {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) (h : coneOf ρ c ⊆ coneOf ρ c') : c ⊆ c' := by
  intro a ha
  by_contra hna
  have h1 : ρ a ∈ coneOf ρ c := ⟨fun b => if b = a then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, by simp [ha]⟩
  have h2 : ρ a ∈ coneOf ρ (c ∩ c') := by rw [← hF.2.2.2.1 c hc c' hc']; exact ⟨h1, h h1⟩
  obtain ⟨l, -, hl⟩ := h2
  have e : ∑ b ∈ c, (if b = a then (1 : ℝ) else 0) • ρ b = ∑ b ∈ c, (if b ∈ c ∩ c' then l b else 0) • ρ b := by
    have : ∑ b ∈ c, (if b = a then (1 : ℝ) else 0) • ρ b = ρ a := by simp [ha]
    rw [this, hl]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
  have := eq_of (hF.2.2.1 c hc) e ha
  rw [ite_eq_left rfl, ite_eq_right (fun h => hna (Finset.mem_inter.1 h).2)] at this
  exact one_ne_zero this

theorem unitProof_FANFIX : UNIT_FANFIX := by
  intro U ι Θ _ _ _ _ _ _ σ ρ Φ hF hρ hΦ
  classical
  have hcx := hF.1
  have hs1 : ∀ c ∈ Φ, ∀ a ∈ c, ({a} : Finset ι) ∈ Φ := fun c hc a ha => hcx.2 c hc _ (Finset.singleton_subset_iff.2 ha)
  have hFan : IsCompleteFan (⨅ θ : Θ, LinearMap.ker (σ θ - 1)) (orbitSum ρ) (orbitS Φ (maps Θ ι)) := by
    have h := traceS hF (Set.range fun θ : Θ => ((fun v : ι => θ • v), σ θ)) (by rintro _ ⟨θ, rfl⟩ c hc a ha; exact hρ θ a (hs1 c hc a ha))
      (by rintro _ ⟨θ, rfl⟩ c hc; exact hΦ θ c hc)
    have e1 : Prod.fst '' (Set.range fun θ : Θ => ((fun v : ι => θ • v), σ θ)) = maps Θ ι := by rw [← Set.range_comp]; rfl
    have e2 : ((⊤ : Submodule ℝ U) ⊓ ⨅ τ ∈ Prod.snd '' (Set.range fun θ : Θ => ((fun v : ι => θ • v), σ θ)), LinearMap.ker (τ - 1)) = ⨅ θ : Θ, LinearMap.ker (σ θ - 1) := by
      rw [← Set.range_comp, top_inf_eq, iInf_range]; rfl
    rw [e1, e2] at h
    exact h
  have hat : ∀ a : Finset ι, a ∈ atomsS Φ (maps Θ ι) ↔ a ∈ Φ ∧ ∃ v, (a : Set ι) = MulAction.orbit Θ v := by
    intro a
    rw [mem_atomsS, inv_maps]
    constructor
    · rintro ⟨h1, ⟨v, hv⟩, h2, h3⟩
      refine ⟨h1, v, ?_⟩
      have hin : ∀ θ : Θ, ∀ x ∈ a, θ • x ∈ a := fun θ x hx => by rw [← h2 θ]; exact Finset.mem_image_of_mem _ hx
      have hsub : MulAction.orbit Θ v ⊆ (a : Set ι) := by rintro _ ⟨θ, rfl⟩; exact hin θ v hv
      have h4 := h3 (a.filter fun x => x ∈ MulAction.orbit Θ v) (hcx.2 _ h1 _ (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
        ⟨v, Finset.mem_filter.2 ⟨hv, MulAction.mem_orbit_self v⟩⟩ (inv_sub (inv_maps.2 h2) (Finset.filter_subset _ _) (by
          rintro _ ⟨θ, rfl⟩ x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hin θ x hx1, (MulAction.orbit_eq_iff.2 hx2) ▸ MulAction.mem_orbit x θ⟩))
      refine Set.Subset.antisymm (fun x hx => ?_) hsub
      rw [← h4] at hx
      exact (Finset.mem_filter.1 hx).2
    · rintro ⟨h1, v, hv⟩
      have hm : ∀ x, x ∈ a ↔ x ∈ MulAction.orbit Θ v := fun x => by rw [← hv]; exact Iff.rfl
      refine ⟨h1, ⟨v, (hm v).2 (MulAction.mem_orbit_self v)⟩, fun θ => ?_, fun t _ hts ⟨x, hx⟩ ht => Finset.Subset.antisymm hts fun y hy => ?_⟩
      · refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (Finset.card_image_of_injective _ (MulAction.injective θ)).ge
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact (hm _).2 ((MulAction.orbit_eq_iff.2 ((hm y).1 hy)) ▸ MulAction.mem_orbit y θ)
      · have h2 := (hm y).1 hy
        rw [← MulAction.orbit_eq_iff.2 ((hm x).1 (hts hx))] at h2
        obtain ⟨θ, rfl⟩ := h2
        exact inv_mem ht ⟨θ, rfl⟩ hx
  refine ⟨hat, ⟨fun s => ⟨fun h => exists_face hcx h.1 (inv_maps.2 h.2), ?_⟩, fun S hS S' hS' => ⟨fun h A hA => ?_, fun h => Finset.biUnion_subset_biUnion_of_subset_left _ h⟩⟩,
    hFan, fun A hA A' hA' h => Finset.Subset.antisymm (cone_sub hFan hA hA' h.le) (cone_sub hFan hA' hA h.ge)⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨(mem_orbitS.1 hS).2, inv_maps.1 (union_inv (mem_orbitS.1 hS).1)⟩
  · have hA' := atom_val ((mem_orbitS.1 hS).1 hA)
    obtain ⟨v, hv⟩ := (mem_atomsS.1 hA').2.1
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.1 (h (Finset.mem_biUnion.2 ⟨A, hA, hv⟩))
    have e := atomS_eq hcx hA' (atom_val ((mem_orbitS.1 hS').1 hC)) hv hvC
    have : A = C := by cases A; cases C; exact congrArg AtomOf.mk e
    rw [this]; exact hC

end FANFIX
