/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VacuumLimitSpectrum

/-!
# The spectrum of a limit of vacua in the whole Hilbert space

The criteria of `LGTLean/Net/VacuumLimitSpectrum.lean` for a number to be in the spectrum of the
generator in the Hilbert space of a limit of vacua, or not to be in it, without the restriction to a
subspace: `ManyBody.IsVacuumLimit.notMem_spectrumSet` and
`ManyBody.IsVacuumLimit.exists_mem_spectrumSet`.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

/-- The spectrum in terms of the graph: `z` is not in it if the equation `A x - z x = y` has exactly
one solution for every `y`. -/
theorem notMem_spectrumSet_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →ₗ.[ℂ] E} {z : ℂ} :
    z ∉ spectrumSet A ↔ ∀ y, ∃! x, (x, y + z • x) ∈ A.graph := by
  rw [spectrumSet, Set.mem_ofPred_eq, not_not, Function.bijective_iff_existsUnique]
  refine forall_congr' fun y ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, hu⟩
    refine ⟨x, ?_, fun x' hx' ↦ ?_⟩
    · dsimp only
      rw [← hx, sub_add_cancel]
      exact A.mem_graph x
    · obtain ⟨w, hw, hw'⟩ := (LinearPMap.mem_graph_iff _).1 hx'
      dsimp only at hw hw'
      subst hw
      exact congrArg Subtype.val (hu w (by dsimp only; rw [hw', add_sub_cancel_right]))
  · rintro ⟨x, hx, hu⟩
    obtain ⟨w, hw, hw'⟩ := (LinearPMap.mem_graph_iff _).1 hx
    dsimp only at hw hw'
    subst hw
    refine ⟨w, by dsimp only; rw [hw', add_sub_cancel_right], fun w' h' ↦ Subtype.ext (hu w' ?_)⟩
    dsimp only at h' ⊢
    rw [← h', sub_add_cancel]
    exact A.mem_graph w'

/-- The restriction to the whole space has the same spectrum. -/
theorem UnitaryFlow.spectrumSet_restrict_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {V : UnitaryFlow E} (h : V.Preserves ⊤) :
    spectrumSet (V.restrict h).generator = spectrumSet V.generator := by
  ext z
  rw [← not_iff_not, notMem_spectrumSet_iff, notMem_spectrumSet_iff]
  constructor
  · intro H y
    obtain ⟨x, hx, hu⟩ := H ⟨y, trivial⟩
    exact ⟨x, (UnitaryFlow.mem_generator_graph_restrict h).1 hx, fun x' hx' ↦ congrArg Subtype.val
      (hu ⟨x', trivial⟩ ((UnitaryFlow.mem_generator_graph_restrict h).2 hx'))⟩
  · intro H y
    obtain ⟨x, hx, hu⟩ := H y
    exact ⟨⟨x, trivial⟩, (UnitaryFlow.mem_generator_graph_restrict h).2 hx, fun x' hx' ↦
      Subtype.ext (hu x' ((UnitaryFlow.mem_generator_graph_restrict h).1 hx'))⟩

namespace IsVacuumLimit

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {I : Type*}
  {l : Filter I} [l.NeBot] [l.IsCountablyGenerated] {π : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {ω : A →ₚ[ℂ] ℂ}
  {τ : ℝ → A →⋆ₐ[ℂ] A} {Ω : I → E} {N : I → UnitaryFlow E} (h : IsVacuumLimit l π ω τ Ω N)
  {δ : Submodule ℂ (A × A)} (hδ : IsSymmetricRelation ω δ)
  (hOC : ∀ p ∈ δ, ∀ᶠ i in l, (π p.1 (Ω i), π p.2 (Ω i)) ∈ (N i).generator.graph)

/-- **A gap in the spectrum passes to the limit**, for the whole Hilbert space: `S` is a set of
observables whose vectors are dense. -/
theorem notMem_spectrumSet {S : Set A} (hS : Dense (gnsVector ω '' S)) {lam s : ℝ} (hs : 0 < s)
    {F : I → Submodule ℂ E} (hF : ∀ᶠ i in l, (N i).Preserves (F i) ∧ IsClosed (F i : Set E) ∧
      ∀ u w, (u, w) ∈ (N i).generator.graph → u ∈ F i → s * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖)
    (hx : ∀ X ∈ S, ∀ᶠ i in l, π X (Ω i) ∈ F i) :
    (lam : ℂ) ∉ spectrumSet (h.isStateFlow hδ hOC).unitaryFlow.generator := by
  have hV : (h.isStateFlow hδ hOC).unitaryFlow.Preserves ⊤ := fun _ _ _ ↦ trivial
  have : CompleteSpace (⊤ : Submodule ℂ ω.GNS) := isClosed_univ.completeSpace_coe
  rw [← UnitaryFlow.spectrumSet_restrict_top hV]
  exact h.notMem_spectrumSet_restrict hδ hOC hV (fun x _ ↦ hS x) hs hF fun X hX ↦
    ⟨_, by simp, hx X hX⟩

/-- **A band of the finite systems leaves a point in the spectrum of the limit**, for the whole
Hilbert space. -/
theorem exists_mem_spectrumSet {X : A} (hX0 : gnsVector ω X ≠ 0) {lam s c s' : ℝ} (hs : 0 ≤ s)
    (hc : 0 < c) (hs' : s / c < s')
    (hb : ∀ᶠ i in l, ∃ (B : Submodule ℂ E) (v w : E), (N i).Preserves B ∧ IsClosed (B : Set E) ∧
      (v, w) ∈ (N i).generator.graph ∧ v ∈ B ∧ (∀ k ∈ B, ⟪k, π X (Ω i) - v⟫_ℂ = 0) ∧
      ‖w - (lam : ℂ) • v‖ ≤ s * ‖v‖ ∧ c * ‖π X (Ω i)‖ ≤ ‖v‖) :
    ∃ e : ℝ, (e : ℂ) ∈ spectrumSet (h.isStateFlow hδ hOC).unitaryFlow.generator ∧
      |e - lam| ≤ s' := by
  have hV : (h.isStateFlow hδ hOC).unitaryFlow.Preserves ⊤ := fun _ _ _ ↦ trivial
  have : CompleteSpace (⊤ : Submodule ℂ ω.GNS) := isClosed_univ.completeSpace_coe
  rw [← UnitaryFlow.spectrumSet_restrict_top hV]
  exact h.exists_mem_spectrumSet_restrict hδ hOC hV (Submodule.mem_top) hX0 hs hc hs' hb

end IsVacuumLimit

end ManyBody

end
