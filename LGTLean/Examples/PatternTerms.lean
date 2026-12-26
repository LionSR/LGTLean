/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FluxExcitation
import LGTLean.Examples.PatternSymmetry
import LGTLean.Reduction.FluxSecondOrder

/-!
# The terms of the Hamiltonian in the spaces of the two patterns

The spaces of local operators for the two patterns of massless staggered quarks
(`LGTLean/Models/YangMills/PatternEnergy.lean`, `LGTLean/Examples/PatternSymmetry.lean`) contain
even operators on the sites of connected sets of links that commute with a charge conjugation, the
gauge transformations and the signs of the idle factors. The hopping terms and the plaquettes are
such operators (`LGT.YangMills.MatterSites.quarkTerm_mem_symmetricSpace`), if the support of a
plaquette contains the vertices of its links, and the support of a hopping term the links that have
an end in common with its link, and their ends: a hop changes the energies of all these walls
(`LGT.YangMills.MatterSites.quarkSites`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The supports -/

section Supports

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- The links whose energies a term can change: the links of a plaquette, and the links that have an
end in common with the link of a hopping term. -/
def quarkLinks : P ⊕ E → Finset E :=
  Sum.elim (fun p ↦ (plaq p).2.links) fun e ↦ Finset.univ.filter fun e' ↦
    (Λ.src e' = Λ.src e ∨ Λ.src e' = Λ.dst e) ∨ Λ.dst e' = Λ.src e ∨ Λ.dst e' = Λ.dst e

/-- The support of a term: these links and their ends. -/
def quarkSites (i : P ⊕ E) : Finset (E ⊕ V) :=
  (quarkLinks Λ plaq i).biUnion (hopSites Λ)

variable {Λ plaq}

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- A set of vertices that contains both ends or no end of each link of a path contains the ends of
all of them or of none. -/
theorem mem_iff_of_path (A : Set V) : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.linkList, Λ.src e ∈ A ↔ Λ.dst e ∈ A) →
      (y ∈ A ↔ x ∈ A) ∧ ∀ e ∈ p.linkList, Λ.src e ∈ A ↔ x ∈ A
  | _, _, .nil _, _ => ⟨Iff.rfl, fun e he ↦ by simp [Lattice.Path.linkList] at he⟩
  | _, _, .forward e p, h => by
    rw [Lattice.Path.linkList_forward] at h ⊢
    have h0 := h e List.mem_cons_self
    obtain ⟨h1, h2⟩ := mem_iff_of_path A p fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')
    refine ⟨h1.trans h0.symm, fun e' he' ↦ ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    exacts [Iff.rfl, (h2 e' he').trans h0.symm]
  | _, _, .backward e p, h => by
    rw [Lattice.Path.linkList_backward] at h ⊢
    have h0 := h e List.mem_cons_self
    obtain ⟨h1, h2⟩ := mem_iff_of_path A p fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')
    refine ⟨h1.trans h0, fun e' he' ↦ ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    exacts [h0, (h2 e' he').trans h0]

/-- **The supports are unions of the sites of connected sets of links.** -/
theorem quarkSites_mem_linkSupports (h0 : ∀ p, (plaq p).2.linkList ≠ []) (i : P ⊕ E) :
    quarkSites Λ plaq i ∈ linkSupports Λ := by
  refine ⟨_, ⟨?_, fun A hA ↦ ?_⟩, rfl⟩
  · rcases i with p | e
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (h0 p)
      refine ⟨e, ?_⟩
      change e ∈ (plaq p).2.links
      rw [Lattice.Path.links_eq_toFinset_linkList]
      exact List.mem_toFinset.2 he
    · exact ⟨e, by simp [quarkLinks]⟩
  · rcases i with p | e
    · have hl : ∀ e, e ∈ quarkLinks Λ plaq (.inl p) ↔ e ∈ (plaq p).2.linkList := fun e ↦ by
        change e ∈ (plaq p).2.links ↔ _
        rw [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset]
      have h1 := (mem_iff_of_path A (plaq p).2 fun e he ↦ hA e ((hl e).2 he)).2
      by_cases hx : (plaq p).1 ∈ A
      · exact .inl fun e he ↦ (h1 e ((hl e).1 he)).2 hx
      · exact .inr fun e he h2 ↦ hx ((h1 e ((hl e).1 he)).1 h2)
    · have he : Λ.src e ∈ A ↔ Λ.dst e ∈ A := hA e (by simp [quarkLinks])
      have key : ∀ e' ∈ quarkLinks Λ plaq (.inr e), Λ.src e' ∈ A ↔ Λ.src e ∈ A := fun e' he' ↦ by
        have h2 := hA e' he'
        simp only [quarkLinks, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        rcases he' with (h3 | h3) | h3 | h3
        · rw [h3]
        · rw [h3, he]
        · rw [h2, h3]
        · rw [h2, h3, he]
      by_cases hx : Λ.src e ∈ A
      · exact .inl fun e' he' ↦ (key e' he').2 hx
      · exact .inr fun e' he' h2 ↦ hx ((key e' he').1 h2)

theorem fermionSites_subset_quarkSites (i : P ⊕ E) :
    fermionSites plaq i ⊆ quarkSites Λ plaq i := by
  intro s hs
  rcases i with p | e
  · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
    exact Finset.mem_biUnion.2 ⟨e, he, inl_mem_hopSites.2 rfl⟩
  · exact Finset.mem_biUnion.2 ⟨e, by simp [quarkLinks], hs⟩

/-- An energy that is not inside the support of a term does not depend on the sites of the term. -/
theorem notMem_fermionSites {i : P ⊕ E} {b : E × Bool ⊕ (E ⊕ V)}
    (hb : ¬patternSupport Λ b ⊆ quarkSites Λ plaq i) : ∀ s ∈ patternSupport Λ b,
      s ∉ fermionSites plaq i := by
  intro s hs hsi
  rcases b with ⟨e, f⟩ | s'
  · have he : e ∉ quarkLinks Λ plaq i := fun he ↦
      hb (Finset.subset_biUnion_of_mem (hopSites Λ) he)
    change s ∈ hopSites Λ e at hs
    rcases i with p | e₀
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 hsi
      obtain rfl := inl_mem_hopSites.1 hs
      exact he he'
    · refine he ?_
      change s ∈ hopSites Λ e₀ at hsi
      simp only [quarkLinks, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases s with e' | v
      · obtain rfl := inl_mem_hopSites.1 hs
        obtain rfl := inl_mem_hopSites.1 hsi
        exact .inl (.inl rfl)
      · rcases inr_mem_hopSites.1 hs with h1 | h1 <;>
          rcases inr_mem_hopSites.1 hsi with h2 | h2
        exacts [.inl (.inl (h1.symm.trans h2)), .inl (.inr (h1.symm.trans h2)),
          .inr (.inl (h1.symm.trans h2)), .inr (.inr (h1.symm.trans h2))]
  · obtain rfl := Finset.mem_singleton.1 hs
    exact hb (Finset.singleton_subset_iff.2 (fermionSites_subset_quarkSites i hsi))

end Supports

/-! ### The terms -/

section Terms

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {J Ji : ℝ}

variable (b Λ plaq β t) in
/-- The plaquettes and the hopping terms with one species of fermions at every vertex. -/
abbrev quarkTerm (r : V ↪ ℕ) (i : P ⊕ E) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  fermionCoupling b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
    (fun _ ↦ FermionFock.parity) r plaq β t i

/-- The parity of the fermions. -/
abbrev fockSign (V : Type*) (n : Type*) [Fintype n] : V → Finset n → ℂ :=
  fun _ s ↦ (-1) ^ s.card

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include hU hUl

/-- **The terms are in the spaces of the two patterns**, if they commute with the charge
conjugation. -/
theorem quarkTerm_mem_symmetricSpace [Nonempty κ]
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (h0 : ∀ p, (plaq p).2.linkList ≠ [])
    {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (i : P ⊕ E)
    (hC : Commute C (quarkTerm b Λ plaq β t r i)) :
    letI := rankOrder r
    quarkTerm b Λ plaq β t r i ∈
      symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
          (energySymmetries b Λ o C) (quarkSites Λ plaq i) := by
  classical
  let _ := rankOrder r
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have h1 : quarkTerm b Λ plaq β t r i ∈ fermionRegion
      (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (fermionSites plaq i) :=
    hF.fermionCoupling_mem_evenNet r hUl i
  refine (mem_symmetricSpace (quarkSites_mem_linkSupports h0 i)).2
    ⟨(fermionNet (isOddOrder_vertexParity _ _)).mono (fermionSites_subset_quarkSites i) h1,
      fun b' hb x y hxy ↦ patternEnergy_congr b' fun s hs ↦ ?_, ?_⟩
  · by_contra hne
    exact hxy (apply_eq_zero_of_mem_fermionRegion h1 ⟨s, notMem_fermionSites hb s hs, hne⟩)
  · rintro _ (rfl | ⟨g, rfl⟩ | ⟨s, rfl⟩)
    exacts [hC, hF.commute_gaugeL2 hUl r hl hr g i, hF.commute_idleSign hUl r o ∅ s i]

end Terms

end MatterSites

end YangMills

end LGT

end
