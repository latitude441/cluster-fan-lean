/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Cpfs
public import Library.Steps.Brg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1PS

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder

/-- for every finite Coxeter system with at least one node and every colouring `χ`,
the complex `CPF(W)` (`m = 1`) is pure and shellable, and its facets have as many vertices as there are nodes. -/
def ALLCPF_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), Nonempty B →
    ∀ χ : Bicolouring cs, SHL.Shellable (cpf cs χ) ∧ dim (cpf cs χ) + 1 = (Fintype.card B : ℤ)

/-- the same for the positive part of `CPF(W)`. -/
def ALLCPF_B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), Nonempty B →
    ∀ χ : Bicolouring cs, SHL.Shellable (CPFS.cpfPos cs χ) ∧ dim (CPFS.cpfPos cs χ) + 1 = (Fintype.card B : ℤ)

/-- both. -/
def UNIT_P1PS : Prop := ALLCPF_A ∧ ALLCPF_B

end P1PS

namespace HXP1PSAux

open F1 F16 HXBRGAux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder

section Faces

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W)

/-- Membership in the positive part can be tested on the root coordinate of each vertex. -/
theorem mem_cpfPos_iff (χ : Bicolouring cs) (s : Finset (CPFVtx B)) :
    s ∈ CPFS.cpfPos cs χ ↔ s ∈ cpf cs χ ∧ ∀ v ∈ s, IsNonneg v.root := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  unfold CPFS.cpfPos
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨f, u⟩, hfu, rfl⟩
    obtain ⟨hf, hpos⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hfu).1
    refine ⟨(mem_cpf' χ _).2 ⟨f, hf, u, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact (hpos a ha).2
  · rintro ⟨hs, hn⟩
    obtain ⟨f, hf, u, rfl⟩ := (mem_cpf' χ _).1 hs
    refine ⟨(f, u), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hf, ?_⟩, Finset.mem_univ _⟩, rfl⟩
    intro a ha
    exact ⟨F44.Vert.mem_roots_of_mem_aPos cs (((mem_gammaC' χ f).1 hf).1 ha),
      hn _ (Finset.mem_image_of_mem _ ha)⟩

variable [DecidableEq B] {p : B → Prop} [DecidablePred p]

/-- Splitting the nodes identifies the positive complex with the image of the positive join. -/
theorem cpfPos_split (hp : Split (M := M) (p := p)) [Finite (restr M p).Group]
    [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) :
    CPFS.cpfPos cs χ = (F2.join (CPFS.cpfPos (restr M p).toCoxeterSystem (chiR cs hp χ))
      (CPFS.cpfPos (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ))).image
        (Finset.image (Phi p)) := by
  have nonneg (s : Finset (CPFVtx {b // p b})) (t : Finset (CPFVtx {b // ¬ p b})) :
      (∀ v ∈ (F2.joinFace s t).image (Phi p), IsNonneg v.root) ↔
        (∀ v ∈ s, IsNonneg v.root) ∧ ∀ v ∈ t, IsNonneg v.root := by
    simp only [image_joinFace, Finset.forall_mem_union, Finset.forall_mem_image, PhiV, isNonneg_emb]
  ext s
  rw [mem_cpfPos_iff, cpf_split cs hp χ]
  constructor
  · rintro ⟨hs, hn⟩
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨C, hC, D, hD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hS
    obtain ⟨hnC, hnD⟩ := (nonneg C D).1 hn
    exact Finset.mem_image.2 ⟨_, (HXREDJAux.mem_jn _ _ _).2
      ⟨C, (mem_cpfPos_iff _ _ _).2 ⟨hC, hnC⟩, D, (mem_cpfPos_iff _ _ _).2 ⟨hD, hnD⟩, rfl⟩, rfl⟩
  · intro hs
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨C, hC, D, hD, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hS
    obtain ⟨hc, hnC⟩ := (mem_cpfPos_iff _ _ _).1 hC
    obtain ⟨hd, hnD⟩ := (mem_cpfPos_iff _ _ _).1 hD
    exact ⟨Finset.mem_image.2 ⟨_, (HXREDJAux.mem_jn _ _ _).2 ⟨C, hc, D, hd, rfl⟩, rfl⟩,
      (nonneg C D).2 ⟨hnC, hnD⟩⟩

/-- Transfer the two block shellings to their join image inside the ambient parking complex. -/
theorem shellable_of_split_image (χ : Bicolouring cs)
    {K : Finset (Finset (CPFVtx {b // p b}))} {L : Finset (Finset (CPFVtx {b // ¬ p b}))}
    {X : Finset (Finset (CPFVtx B))} (hX : X = (F2.join K L).image (Finset.image (Phi p)))
    (hsub : X ⊆ cpf cs χ)
    (hK : SHL.Shellable K ∧ dim K + 1 = (Fintype.card {b // p b} : ℤ))
    (hL : SHL.Shellable L ∧ dim L + 1 = (Fintype.card {b // ¬ p b} : ℤ)) :
    SHL.Shellable X ∧ dim X + 1 = (Fintype.card B : ℤ) := by
  obtain ⟨⟨n, F, hF⟩, hdK⟩ := hK
  obtain ⟨⟨m, G, hG⟩, hdL⟩ := hL
  obtain ⟨hjoin, hdjoin⟩ := HXREDJSJ.join_shelling hF hG
  have hinj : Set.InjOn (Phi p) ↑((F2.join K L).biUnion id) := by
    apply (Phi_injOn (p := p)).mono
    intro z hz
    obtain ⟨s, hs, hzs⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
    have hsX : s.image (Phi p) ∈ X := hX ▸ Finset.mem_image_of_mem _ hs
    exact aPos_ne_zero cs (root_mem_aPos_of_mem χ (hsub hsX) (Finset.mem_image_of_mem (Phi p) hzs))
  obtain ⟨hshell, hdimage⟩ := HXREDJAux.shellable_image (Phi p) (F2.join K L) hinj ⟨_, _, hjoin⟩
  rw [hX]
  refine ⟨hshell, ?_⟩
  rw [hdimage, hdjoin]
  have hcompl := Fintype.card_subtype_compl p
  have hle := Fintype.card_subtype_le p
  omega

end Faces

theorem shellable_by_rank (n : ℕ) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), Fintype.card B = n → Nonempty B → ∀ χ : Bicolouring cs,
      (SHL.Shellable (cpf cs χ) ∧ dim (cpf cs χ) + 1 = (Fintype.card B : ℤ)) ∧
      (SHL.Shellable (CPFS.cpfPos cs χ) ∧ dim (CPFS.cpfPos cs χ) + 1 = (Fintype.card B : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ M _ _ cs hcard hB χ
    by_cases hirr : IsIrreducible M
    · exact ⟨CPFS.unitProof_CPFS.1 B W M cs hirr χ, CPFS.unitProof_CPFS.2 B W M cs hirr χ⟩
    · classical
      obtain ⟨p, hp, ⟨bC, hbC⟩, ⟨bD, hbD⟩⟩ := exists_split M hB hirr
      have hfiniteC := finite_restr cs hp
      have hfiniteD := finite_restr cs hp.neg
      have hc : Fintype.card {b // p b} < n :=
        lt_of_lt_of_eq (Fintype.card_subtype_lt (x := bD) hbD) hcard
      have hd : Fintype.card {b // ¬ p b} < n :=
        lt_of_lt_of_eq (Fintype.card_subtype_lt (p := fun b => ¬ p b) (x := bC) (fun h => h hbC)) hcard
      obtain ⟨hC, hCp⟩ := ih _ hc {b // p b} (restr M p).Group (restr M p) (restr M p).toCoxeterSystem
        rfl ⟨⟨bC, hbC⟩⟩ (chiR cs hp χ)
      obtain ⟨hD, hDp⟩ := ih _ hd {b // ¬ p b} (restr M (fun b => ¬ p b)).Group
        (restr M (fun b => ¬ p b)) (restr M (fun b => ¬ p b)).toCoxeterSystem
        rfl ⟨⟨bD, hbD⟩⟩ (chiR cs hp.neg χ)
      exact ⟨shellable_of_split_image cs χ (cpf_split cs hp χ) (fun _ hs => hs) hC hD,
        shellable_of_split_image cs χ (cpfPos_split cs hp χ)
          (fun _ hs => ((mem_cpfPos_iff cs χ _).1 hs).1) hCp hDp⟩

end HXP1PSAux

theorem P1PS.unitProof_P1PS : P1PS.UNIT_P1PS := by
  constructor
  · intro B W _ _ M _ _ cs hB χ
    exact (HXP1PSAux.shellable_by_rank _ B W M cs rfl hB χ).1
  · intro B W _ _ M _ _ cs hB χ
    exact (HXP1PSAux.shellable_by_rank _ B W M cs rfl hB χ).2
