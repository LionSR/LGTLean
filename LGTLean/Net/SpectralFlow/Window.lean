/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Eigenfunctions
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Groups of low eigenvalues under perturbations and limits

Let `H` be a Hermitian matrix with the eigenvalues `λ_i`, counted with multiplicity. We say that `H`
has a low window with the parameters `d`, `δ`, `g` (`LGT.HasLowWindow`) if for some real number `e`
exactly `d` of the indices `i` belong to a set `S` with `|λ_i - e| ≤ δ` on `S` and `λ_i ≥ e + g`
outside `S`. The centre `e` is not part of the data.

* A Hermitian matrix `B` with `‖B - H‖ ≤ r` then has a window with the parameters `d`, `δ + r`,
  `g - r`.
* If Hermitian matrices `M_t` converge to `H` and infinitely often have a window with the parameters
  `d > 0`, `δ`, `g`, then `H` has one with the same parameters.

In the second statement the centres need not converge. The proof passes to a fixed index set `S`, of
which there are finitely many, and compares pairs of eigenvalues, which converge by Weyl's
inequality.

## Main definitions

* `LGT.HasLowWindow`: the property above.

## Main results

* `LGT.IsGappedVacua.hasLowWindow`: a gapped band defined by quadratic forms gives a window.
* `LGT.HasLowWindow.perturb`, `LGT.HasLowWindow.of_tendsto`: perturbations and limits.
-/

open Filter Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT

variable {n ι : Type*} [Fintype n] [DecidableEq n] {H B : Matrix n n ℂ}
  {e δ g r : ℝ} {d : ℕ}

/-- For some `e`, exactly `d` eigenvalues, counted with multiplicity, belong to a set of eigenvalues
within `δ` of `e`, and all others are at least `e + g`. -/
def HasLowWindow (hH : H.IsHermitian) (d : ℕ) (δ g : ℝ) : Prop :=
  ∃ (S : Finset n) (e : ℝ), S.card = d ∧ (∀ i ∈ S, |hH.eigenvalues i - e| ≤ δ) ∧
    ∀ i ∉ S, e + g ≤ hH.eigenvalues i

/-- Let the vectors `v i`, `i ∈ ι`, be orthonormal with a span invariant under `H`, with energies in
`[e - δ, e + δ]` on the span and at least `e + g` on its orthogonal complement. If `δ < g`, then `H`
has a low window of `|ι|` eigenvalues with the parameters `δ` and `g`. -/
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

/-- If `H` has a low window with the parameters `d`, `δ`, `g` and `‖B - H‖ ≤ r`, then the Hermitian
matrix `B` has one with the parameters `d`, `δ + r`, `g - r`. -/
theorem HasLowWindow.perturb {hH : H.IsHermitian} (h : HasLowWindow hH d δ g)
    (hB : B.IsHermitian) (hle : ‖B - H‖ ≤ r) : HasLowWindow hB d (δ + r) (g - r) := by
  obtain ⟨S, e, hS, hlo, hhi⟩ := h
  have h1 (i) : |hB.eigenvalues i - hH.eigenvalues i| ≤ r :=
    (hB.abs_eigenvalues₀_sub_le hH _).trans hle
  refine ⟨S, e, hS, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [abs_le]
    constructor <;> linarith [abs_le.1 (h1 i), abs_le.1 (hlo i hi)]
  · linarith [(abs_le.1 (h1 i)).1, hhi i hi]

/-- **Limits keep the parameters of a window.** Let Hermitian matrices `M t` converge to the
Hermitian matrix `H` along a filter, and let `M t` have a low window with the parameters `d > 0`,
`δ`, `g` frequently along the filter. Then `H` has a low window with the same parameters. -/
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
