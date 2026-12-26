/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexScale
import LGTLean.Reduction.PatternClass

/-!
# The stars of a free sublattice

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`. The star of a
vertex `z` of the other sublattice consists of `z`, the links at `z` and their ends in `A`
(`LGT.YangMills.MatterSites.fullStar`). The stars cover the sites, a link with its two ends lies in
one star, and the symmetries of the lattice that preserve the sublattices permute them.

So without plaquettes the couplings are local operators on sets that are connected through the
stars (`LGT.YangMills.MatterSites.sum_couplingFamily_mem_classSpace`), and the sets for the second
scale can be taken as connected unions of stars: the union of the stars that meet a set `X`
contains the links at `X` (`LGT.YangMills.MatterSites.withLinks_subset_starHull`) and the supports
of the energies of the second scale that meet `X`
(`LGT.YangMills.MatterSites.scaleSupport_subset_starHull`).
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {Ji m₀ : ℝ} {s : V → Bool} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
  {X : Finset (E ⊕ V)}

variable (Λ s) in
/-- **The star of a vertex**: the vertex, the links whose end in the full sublattice it is, and the
other ends of these links. -/
def fullStar (z : V) : Finset (E ⊕ V) :=
  scaleStar Λ s z ∪ (Finset.univ.filter fun e ↦ fullEnd Λ s e = z).map Function.Embedding.inl

omit [Fintype V] in
theorem inl_mem_fullStar {z : V} {e : E} : (.inl e : E ⊕ V) ∈ fullStar Λ s z ↔
    fullEnd Λ s e = z := by
  simp [fullStar, inl_notMem_scaleStar]

omit [Fintype V] in
theorem inr_mem_fullStar {z v : V} : (.inr v : E ⊕ V) ∈ fullStar Λ s z ↔
    v = z ∨ ∃ e, fullEnd Λ s e = z ∧ freeEnd Λ s e = v := by
  rw [← inr_mem_scaleStar (Λ := Λ) (s := s)]
  simp [fullStar]

omit [Fintype V] in
/-- The stars cover the sites. -/
theorem exists_mem_fullStar (c : E ⊕ V) : ∃ z, c ∈ fullStar Λ s z := by
  rcases c with e | v
  exacts [⟨_, inl_mem_fullStar.2 rfl⟩, ⟨v, inr_mem_fullStar.2 (.inl rfl)⟩]

omit [Fintype V] in
theorem ends_mem_fullStar (e : E) : (.inr (Λ.src e) : E ⊕ V) ∈ fullStar Λ s (fullEnd Λ s e) ∧
    (.inr (Λ.dst e) : E ⊕ V) ∈ fullStar Λ s (fullEnd Λ s e) := by
  have h1 : (.inr (fullEnd Λ s e) : E ⊕ V) ∈ fullStar Λ s (fullEnd Λ s e) :=
    inr_mem_fullStar.2 (.inl rfl)
  have h2 : (.inr (freeEnd Λ s e) : E ⊕ V) ∈ fullStar Λ s (fullEnd Λ s e) :=
    inr_mem_fullStar.2 (.inr ⟨e, rfl, rfl⟩)
  rcases ends_cases (Λ := Λ) (s := s) e with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h4] at h2
    refine ⟨?_, h2⟩
    rwa [show (.inr (fullEnd Λ s e) : E ⊕ V) = .inr (Λ.src e) from congrArg _ h3] at h1
  · rw [h4] at h2
    refine ⟨h2, ?_⟩
    rwa [show (.inr (fullEnd Λ s e) : E ⊕ V) = .inr (Λ.dst e) from congrArg _ h3] at h1

omit [Fintype V] in
/-- A link with its ends lies in one star. -/
theorem hopSites_subset_fullStar (e : E) : hopSites Λ e ⊆ fullStar Λ s (fullEnd Λ s e) := by
  intro c hc
  obtain ⟨h1, h2⟩ := ends_mem_fullStar (Λ := Λ) (s := s) e
  simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  exacts [h1, inl_mem_fullStar.2 rfl, h2]

/-! ### The larger sets -/

/-- The links at a set are in the union of the stars that meet it. -/
theorem withLinks_subset_starHull (X : Finset (E ⊕ V)) :
    withLinks Λ X ⊆ starHull (fullStar Λ s) X := by
  intro c hc
  rcases Finset.mem_union.1 hc with h | h
  · exact subset_starHull exists_mem_fullStar X h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨h1, h2⟩ := ends_mem_fullStar (Λ := Λ) (s := s) e
    refine mem_starHull.2 ⟨fullEnd Λ s e, ?_, inl_mem_fullStar.2 rfl⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    exacts [⟨_, Finset.mem_inter.2 ⟨h1, h⟩⟩, ⟨_, Finset.mem_inter.2 ⟨h2, h⟩⟩]

/-- The energies of the second scale that an operator on `X` can change are inside the union of the
stars that meet `X`. -/
theorem scaleSupport_subset_starHull {i : V ⊕ V} (h : (scaleSupport Λ s i ∩ X).Nonempty) :
    scaleSupport Λ s i ⊆ starHull (fullStar Λ s) X := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hc
  rcases i with v | z
  · obtain rfl := Finset.mem_singleton.1 h1
    exact Finset.singleton_subset_iff.2 (subset_starHull exists_mem_fullStar X h2)
  · exact fun c' hc' ↦ mem_starHull.2 ⟨z, ⟨c, Finset.mem_inter.2
      ⟨Finset.mem_union_left _ h1, h2⟩⟩, Finset.mem_union_left _ hc'⟩

section Degree

variable {q : ℕ} (hq : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q)

include hq

omit [Fintype V] in
theorem card_fullStar_le (z : V) : (fullStar Λ s z).card ≤ 1 + 2 * q := by
  have h1 := Finset.card_union_le (scaleStar Λ s z)
    ((Finset.univ.filter fun e ↦ fullEnd Λ s e = z).map Function.Embedding.inl)
  rw [Finset.card_map] at h1
  have h2 := card_scaleStar_le (s := s) hq z
  have h3 := card_fullEnd_le (s := s) hq z
  exact h1.trans (by omega)

/-- The number of the stars that contain a site. -/
theorem card_fullStars_le (c : E ⊕ V) :
    (Finset.univ.filter fun z ↦ c ∈ fullStar Λ s z).card ≤ 1 + q := by
  rcases c with e | v
  · refine (Finset.card_le_one.2 fun z hz z' hz' ↦ ?_).trans (Nat.le_add_right 1 q)
    rw [← inl_mem_fullStar.1 (Finset.mem_filter.1 hz).2,
      ← inl_mem_fullStar.1 (Finset.mem_filter.1 hz').2]
  · refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun z _ ↦ ?_)))
      (card_stars_le (s := s) hq (.inr v))
    rw [inr_mem_fullStar, inr_mem_scaleStar]

end Degree

/-! ### Symmetries of the lattice -/

omit [Fintype V] in
/-- **The symmetries of the lattice that preserve the sublattices permute the stars.** -/
theorem fullStar_map {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
    (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) (hs : ∀ v, s (σV v) = s v) (z : V) :
    fullStar Λ s (σV z) = (fullStar Λ s z).map (MatterLattice.siteEquiv σV σE).toEmbedding := by
  have h1 : ∀ e, fullEnd Λ s (σE e) = σV (fullEnd Λ s e) := fun e ↦ by
    rw [fullEnd, fullEnd, h.src, h.dst, hs]; split_ifs <;> rfl
  have h2 : ∀ e, freeEnd Λ s (σE e) = σV (freeEnd Λ s e) := fun e ↦ by
    rw [freeEnd, freeEnd, h.src, h.dst, hs]; split_ifs <;> rfl
  ext c
  rw [Finset.mem_map_equiv]
  rcases c with e | v
  · obtain ⟨e, rfl⟩ := σE.surjective e
    have h3 : (MatterLattice.siteEquiv σV σE).symm (.inl (σE e)) = .inl e := by
      simp [MatterLattice.siteEquiv]
    rw [h3, inl_mem_fullStar, inl_mem_fullStar, h1, σV.injective.eq_iff]
  · obtain ⟨v, rfl⟩ := σV.surjective v
    have h3 : (MatterLattice.siteEquiv σV σE).symm (.inr (σV v)) = .inr v := by
      simp [MatterLattice.siteEquiv]
    rw [h3, inr_mem_fullStar, inr_mem_fullStar, σV.injective.eq_iff]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨e, h4, h5⟩
      obtain ⟨e, rfl⟩ := σE.surjective e
      rw [h1] at h4
      rw [h2] at h5
      exact ⟨e, σV.injective h4, σV.injective h5⟩
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨σE e, h1 e, h2 e⟩

/-! ### The couplings -/

/-- **Without plaquettes the couplings are operators on sets that are connected through the
stars.** -/
theorem sum_couplingFamily_mem_classSpace [IsEmpty P] [Fintype P] (r : V ↪ ℕ)
    {𝒞 : Finset (E ⊕ V) →
      Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    (hT : (∑ i, couplingFamily b Λ plaq β t r i) X ∈ 𝒞 X) :
    (∑ i, couplingFamily b Λ plaq β t r i) X ∈
      classSpace {X | IsConnectedIn (supportGraph (fullStar Λ s)) X} 𝒞 X := by
  by_cases hX : IsConnectedIn (supportGraph (fullStar Λ s)) X
  · rwa [classSpace_of_mem (show X ∈ {X | IsConnectedIn (supportGraph (fullStar Λ s)) X} from hX)]
  · have h1 : (∑ i, couplingFamily b Λ plaq β t r i) X = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases i with p | e
      · exact isEmptyElim p
      · rw [couplingFamily, ite_eq_right]
        rintro rfl
        exact hX (isConnectedIn_of_subset_star (hopSites_subset_fullStar e))
    rw [h1]
    exact zero_mem _

end MatterSites

end YangMills

end LGT

end
