/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SectorBlocks
import LGTLean.Rep.IntertwiningMatrices

/-!
# Gauge-invariant operators for a basis sorted into factorized sectors

Let a group `G` and a finite set `V` of vertices be given, and a state space with a basis
`|s, x⟩`, `x = (x_v)_v`, in which every gauge transformation `k : V → G` keeps the sector `s` and
acts on the indices vertex by vertex,
`Θ_k |s, x⟩ = Σ_{x'} Π_v R_{s,v}(k_v)_{x'_v x_v} |s, x'⟩`,
with finite-dimensional representations `R_{s,v}` of `G`. There may be infinitely many sectors.
Lattice gauge theories in the representation basis have this form, with and without matter
(`LGTLean/Realization/RepresentationBasisMatterOperators.lean`).

* An operator commutes with every gauge transformation exactly when each of its blocks
  `⟨s, x| O |s', x'⟩` is a combination of products `Π_v T_v(x_v, x'_v)` of intertwiners `T_v` from
  `R_{s',v}` to `R_{s,v}` (`LGT.commute_gauge_iff_sectorBlock_mem_span`).
* The operators with finitely many nonzero blocks that commute with every gauge transformation are
  the finite combinations of the operator spin networks
  `Σ_{x, x'} Π_v T_v(x_v, x'_v) |s, x⟩⟨s', x'|`
  (`LGT.commute_gauge_iff_mem_span_sectorSpinNetwork`).

The group is arbitrary and nothing is averaged over it.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V] {S W : Type*}
  [AddCommGroup W] [Module ℂ W] {X : S → V → Type*} [∀ s v, Fintype (X s v)]
  [∀ s v, DecidableEq (X s v)] (b : Module.Basis (Σ s, ∀ v, X s v) ℂ W)
  {R : ∀ s v, G →* Matrix (X s v) (X s v) ℂ} {Θ : (V → G) → Module.End ℂ W}

/-- **The operator spin network** of a pair of sectors `(s, s')` and a family `T` of matrices at
the vertices: `Σ_{x, x'} Π_v T_v(x_v, x'_v) |s, x⟩⟨s', x'|`. -/
def sectorSpinNetwork (s s' : S) (T : ∀ v, Matrix (X s v) (X s' v) ℂ) : Module.End ℂ W :=
  sectorOp b s s' (Matrix.of fun x x' ↦ ∏ v, T v (x v) (x' v))

/-- **An operator is gauge invariant exactly when each of its blocks is a combination of products
of intertwiners at the vertices.** This holds for every linear operator. -/
theorem commute_gauge_iff_sectorBlock_mem_span
    (hΘ : ∀ k s x, Θ k (b ⟨s, x⟩) = ∑ x', piKroneckerHom (R s) k x' x • b ⟨s, x'⟩)
    (O : Module.End ℂ W) :
    (∀ k, Commute (Θ k) O) ↔ ∀ s s', sectorBlock b s s' O ∈
      Submodule.span ℂ {M | ∃ T : ∀ v, Matrix (X s v) (X s' v) ℂ,
        (∀ v, T v ∈ intertwiningMatrices (R s v) (R s' v)) ∧
          M = Matrix.of fun x x' ↦ ∏ v, T v (x v) (x' v)} := by
  have h : ∀ k, Commute (Θ k) O ↔ ∀ s s', piKroneckerHom (R s) k * sectorBlock b s s' O =
      sectorBlock b s s' O * piKroneckerHom (R s') k := fun k ↦ commute_iff_sectorBlock b (hΘ k) O
  simp only [h]
  refine ⟨fun h s s' ↦ ?_, fun h k s s' ↦ ?_⟩
  · rw [← intertwiningMatrices_piKroneckerHom_eq_span]
    exact fun k ↦ h k s s'
  · have h' := h s s'
    rw [← intertwiningMatrices_piKroneckerHom_eq_span] at h'
    exact h' k

/-- **Operator spin networks of intertwiners are gauge invariant.** -/
theorem commute_gauge_sectorSpinNetwork
    (hΘ : ∀ k s x, Θ k (b ⟨s, x⟩) = ∑ x', piKroneckerHom (R s) k x' x • b ⟨s, x'⟩) {s s' : S}
    {T : ∀ v, Matrix (X s v) (X s' v) ℂ}
    (hT : ∀ v, T v ∈ intertwiningMatrices (R s v) (R s' v)) (k : V → G) :
    Commute (Θ k) (sectorSpinNetwork b s s' T) := by
  classical
  refine (commute_gauge_iff_sectorBlock_mem_span b hΘ _).mpr (fun t t' ↦ ?_) k
  by_cases h : s = t ∧ s' = t'
  · obtain ⟨rfl, rfl⟩ := h
    rw [sectorSpinNetwork, sectorBlock_sectorOp]
    exact Submodule.subset_span ⟨T, hT, rfl⟩
  · rw [sectorSpinNetwork, sectorBlock_sectorOp_of_ne b (not_and_or.mp h)]
    exact zero_mem _

/-- **Operator spin networks span the gauge-invariant operators with finitely many nonzero
blocks.** -/
theorem commute_gauge_iff_mem_span_sectorSpinNetwork
    (hΘ : ∀ k s x, Θ k (b ⟨s, x⟩) = ∑ x', piKroneckerHom (R s) k x' x • b ⟨s, x'⟩)
    (O : Module.End ℂ W) :
    (O ∈ finiteBlockOperators b ∧ ∀ k, Commute (Θ k) O) ↔
      O ∈ Submodule.span ℂ {O' | ∃ (s s' : S) (T : ∀ v, Matrix (X s v) (X s' v) ℂ),
        (∀ v, T v ∈ intertwiningMatrices (R s v) (R s' v)) ∧ O' = sectorSpinNetwork b s s' T} := by
  constructor
  · rintro ⟨hO, hΘO⟩
    rw [eq_sum_sectorOp b hO]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (sectorOp b p.1 p.2)
      ((commute_gauge_iff_sectorBlock_mem_span b hΘ O).mp hΘO p.1 p.2))
    rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨p.1, p.2, T, hT, rfl⟩
  · intro hO
    induction hO using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨s, s', T, hT, rfl⟩ := h
      exact ⟨sectorOp_mem_finiteBlockOperators b s s' _, commute_gauge_sectorSpinNetwork b hΘ hT⟩
    | zero => exact ⟨zero_mem _, fun _ ↦ Commute.zero_right _⟩
    | add _ _ _ _ h h' => exact ⟨add_mem h.1 h'.1, fun k ↦ (h.2 k).add_right (h'.2 k)⟩
    | smul c _ _ h => exact ⟨Submodule.smul_mem _ c h.1, fun k ↦ (h.2 k).smul_right c⟩

end LGT
