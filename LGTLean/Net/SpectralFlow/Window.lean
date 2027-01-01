/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Eigenfunctions
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Closing a spectral window at an endpoint

An isolated group of `d` levels lies within `δ` of some center, with the other levels at
least `g` above the center. This property passes to limits without changing the constants.
The center itself need not converge. Eliminate it by comparing pairs of eigenvalues, then
use Weyl continuity and the finiteness of the possible index sets.

This belongs with the low-energy spectral theory in QICLean once its interface settles.
-/

open Filter Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT

variable {n ι : Type*} [Fintype n] [DecidableEq n] {H B : Matrix n n ℂ}
  {e δ g r : ℝ} {d : ℕ}

/-- Low spectral window with a free center. All multiplicities are counted. -/
def HasLowWindow (hH : H.IsHermitian) (d : ℕ) (δ g : ℝ) : Prop :=
  ∃ (S : Finset n) (e : ℝ), S.card = d ∧ (∀ i ∈ S, |hH.eigenvalues i - e| ≤ δ) ∧
    ∀ i ∉ S, e + g ≤ hH.eigenvalues i

/-- Extract an index set of the right size from quadratic-form bounds on a subspace. -/
theorem IsGappedVacua.hasLowWindow [Fintype ι] {v : ι → EuclideanSpace ℂ n}
    (h : IsGappedVacua H v (e - δ) (2 * δ) (g + δ)) (hδ : δ < g) :
    HasLowWindow h.isHermitian (Fintype.card ι) δ g := by
  classical
  let b := h.isHermitian.eigenvectorBasis
  let S := univ.filter fun i ↦ h.isHermitian.eigenvalues i ≤ e + δ
  let W := Submodule.span ℂ (Set.range v)
  have h1 (i) (hi : i ∈ S) : b i ∈ W ∧ |h.isHermitian.eigenvalues i - e| ≤ δ := by
    have hle := (mem_filter.1 hi).2
    rcases h.eigenvector_cases (by linarith) i with ⟨hm, hlo, _⟩ | ⟨_, hhi⟩
    · exact ⟨hm, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · linarith
  have h2 (i) (hi : i ∉ S) : b i ∈ Wᗮ ∧ e + g ≤ h.isHermitian.eigenvalues i := by
    have hgt : e + δ < h.isHermitian.eigenvalues i :=
      lt_of_not_ge fun hle ↦ hi (mem_filter.2 ⟨mem_univ _, hle⟩)
    rcases h.eigenvector_cases (by linarith) i with ⟨_, _, hhi⟩ | ⟨hm, hlo⟩
    · linarith
    · exact ⟨hm, by linarith⟩
  refine ⟨S, e, ?_, fun i hi ↦ (h1 i hi).2, fun i hi ↦ (h2 i hi).2⟩
  let u : S → EuclideanSpace ℂ n := fun i ↦ b i
  have hu := b.orthonormal.comp (fun i : S ↦ (i : n)) Subtype.val_injective
  have heq : Submodule.span ℂ (Set.range u) = W := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (h1 _ i.property).1
    · intro x hx
      rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have ho := (Submodule.mem_orthogonal W _).1 (h2 i hi).1 x hx
        rw [b.repr_apply_apply, ← inner_conj_symm, ho, map_zero, zero_smul]
        exact zero_mem _
  have he := congrArg (fun Z ↦ Module.finrank ℂ (Z : Submodule ℂ (EuclideanSpace ℂ n))) heq
  change Orthonormal ℂ u at hu
  unfold W at he
  rwa [finrank_span_eq_card hu.linearIndependent, Fintype.card_coe,
    finrank_span_eq_card h.orthonormal.linearIndependent] at he

/-- The window expands by at most the operator norm of a perturbation at each end. -/
theorem HasLowWindow.perturb {hH : H.IsHermitian} (h : HasLowWindow hH d δ g)
    (hB : B.IsHermitian) (hle : ‖B - H‖ ≤ r) : HasLowWindow hB d (δ + r) (g - r) := by
  obtain ⟨S, e, hS, hlo, hhi⟩ := h
  have h1 (i) : |hB.eigenvalues i - hH.eigenvalues i| ≤ r :=
    (hB.abs_eigenvalues₀_sub_le hH _).trans hle
  refine ⟨S, e, hS, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [abs_le]
    constructor <;> linarith [abs_le.1 (h1 i), abs_le.1 (hlo i hi)]
  · linarith [(abs_le.1 (h1 i)).1, hhi i hi]

/-- **No loss at the limiting point.** A frequent window with `d > 0` suffices. -/
theorem HasLowWindow.of_tendsto {α : Type*} {l : Filter α}
    {M : α → Matrix n n ℂ} (hM : ∀ t, (M t).IsHermitian) (hH : H.IsHermitian)
    (ht : Tendsto M l (nhds H)) (hd : 0 < d)
    (hw : ∃ᶠ t in l, HasLowWindow (hM t) d δ g) : HasLowWindow hH d δ g := by
  classical
  unfold HasLowWindow at hw
  obtain ⟨S, hS⟩ := frequently_exists.1 hw
  obtain ⟨_, _, hcard, -⟩ := hS.exists
  obtain ⟨j, hj, hj'⟩ := exists_max_image S hH.eigenvalues (card_pos.1 (hcard.trans_gt hd))
  have h1 (i) : Tendsto (fun t ↦ (hM t).eigenvalues i) l (nhds (hH.eigenvalues i)) :=
    Matrix.IsHermitian.eigenvalues₀_tendsto hM hH ht _
  refine ⟨S, hH.eigenvalues j - δ, hcard, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h2 : hH.eigenvalues j ≤ hH.eigenvalues i + 2 * δ := by
      refine le_of_tendsto_of_tendsto_of_frequently (h1 j) ((h1 i).add_const _) (hS.mono ?_)
      rintro t ⟨e, _, h, _⟩
      linarith [(abs_le.1 (h j hj)).2, (abs_le.1 (h i hi)).1]
    exact abs_le.2 ⟨by linarith, by linarith [hj' i hi]⟩
  · refine le_of_tendsto_of_tendsto_of_frequently (((h1 j).sub_const δ).add_const g) (h1 i)
      (hS.mono ?_)
    rintro t ⟨e, _, hlo, hhi⟩
    linarith [(abs_le.1 (hlo j hj)).2, hhi i hi]

end LGT

end
