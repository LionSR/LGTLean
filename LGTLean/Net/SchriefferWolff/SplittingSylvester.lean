/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.SplittingBlocks
import LGTLean.Net.SchriefferWolff.Sylvester

/-!
# The Schrieffer–Wolff transformation for separated parts of a spectrum, in a Banach algebra

Let `𝔸` be a complete normed algebra over `ℂ`, without star, `H₀ ∈ 𝔸`, and `p_i` a finite family
of orthogonal idempotents with sum `1` that commute with `H₀`. Assume that `H₀` agrees on `p_i` with
an element `a_i` and that the spectra of the `a_i` are pairwise disjoint. For the Riesz projections
`p_i` of the parts `σ_i` of a decomposition of the spectrum of `H₀` into closed sets, this holds
with `a_i = H₀ p_i + α_i (1 - p_i)` for any `α_i ∈ σ_i`. Then `[H₀, ·]` has a reduced splitting
(`ManyBody.BlockSplitting`) with the block-diagonal part `𝒟(X) = Σ_i p_i X p_i`
(`ManyBody.exists_blockSplitting_of_disjoint_spectrum`), and for every small `V` there is a small
`S` with `e^S (H₀ + V) e^{-S} = H₀ + K`, where `K` commutes with every `p_i`
(`ManyBody.exists_conj_commute_of_disjoint_spectrum`). No resolvent bound is available from the
spectrum alone, and the radius is not explicit. The parts of the spectrum may have Jordan blocks,
or be infinite.

Mathlib has no holomorphic functional calculus, so that the Riesz projections are a hypothesis.

The file states no gauge theory and belongs in QICLean. The sources, arXiv:1105.0675 for two blocks
of a self-adjoint `H₀` and arXiv:1205.5440 for the kernel of a diagonalizable generator, do not
contain the statement.

## Main results

* `ManyBody.exists_blockSplitting_of_disjoint_spectrum` — the splitting.
* `ManyBody.exists_conj_commute_of_disjoint_spectrum` — the transformation.
-/

open Finset

namespace ManyBody

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {ι : Type*} [Fintype ι]
  {p a : ι → 𝔸} {H₀ : 𝔸}

/-- **The splitting for separated parts of a spectrum**, in a Banach algebra. -/
theorem exists_blockSplitting_of_disjoint_spectrum (hp : CompleteOrthogonalIdempotents p)
    (hc : ∀ i, Commute (p i) H₀) (ha : ∀ i, H₀ * p i = a i * p i)
    (ha' : ∀ i, p i * H₀ = p i * a i)
    (h : Pairwise fun i j ↦ Disjoint (spectrum ℂ (a i)) (spectrum ℂ (a j))) :
    ∃ P : BlockSplitting (innerDerivation H₀), P.IsReduced ∧ P.diag = pinching p := by
  classical
  have hT : ∀ i j, ∃ T : 𝔸 →L[ℂ] 𝔸, i ≠ j →
      (∀ Y, a i * T Y - T Y * a j = Y) ∧ ∀ X, T (a i * X - X * a j) = X := fun i j ↦ by
    by_cases hij : i = j
    · exact ⟨0, fun h1 ↦ absurd hij h1⟩
    · obtain ⟨T, hT⟩ := exists_sylvester_inverse (h hij)
      exact ⟨T, fun _ ↦ hT⟩
  choose T hT using hT
  have hca : ∀ i, p i * a i = a i * p i := fun i ↦ by rw [← ha', ← ha, (hc i).eq]
  set L : 𝔸 →L[ℂ] 𝔸 := ∑ i, ∑ j ∈ univ.erase i,
    (ContinuousLinearMap.mulLeftRight ℂ 𝔸 (p i) (p j)).comp (T i j) with hL
  have hLa : ∀ X, L X = ∑ i, ∑ j ∈ univ.erase i, p i * T i j X * p j := fun X ↦ by simp [hL]
  -- the off-diagonal part
  have hoff : ∀ X, ∑ i, ∑ j ∈ univ.erase i, p i * X * p j = X - pinching p X := fun X ↦ by
    have h1 : ∑ i, ∑ j, p i * X * p j = X := by
      simp only [← mul_sum, hp.complete, mul_one, ← sum_mul, one_mul]
    rw [eq_sub_iff_add_eq, pinching_apply, ← sum_add_distrib]
    refine (sum_congr rfl fun i _ ↦ ?_).trans h1
    exact sum_erase_add _ _ (mem_univ i)
  have hlie : ∀ X, ⁅H₀, L X⁆ = X - pinching p X := fun X ↦ by
    rw [hLa, ← hoff, Ring.lie_def, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have h1 := (hT i j (ne_of_mem_erase hj).symm).1 X
    calc H₀ * (p i * T i j X * p j) - p i * T i j X * p j * H₀
        = (H₀ * p i) * T i j X * p j - p i * T i j X * (p j * H₀) := by noncomm_ring
      _ = p i * (a i * T i j X - T i j X * a j) * p j := by
          rw [ha, ← hca i, ha' j, hca j]
          noncomm_ring
      _ = p i * X * p j := by rw [h1]
  have hprim : ∀ X, L ⁅H₀, X⁆ = X - pinching p X := fun X ↦ by
    rw [hLa, ← hoff]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
    obtain ⟨h1, h2⟩ := hT i j (ne_of_mem_erase hj).symm
    -- `T` commutes with the projections onto the blocks
    have h3 : ∀ Y, p i * T i j Y * p j = T i j (p i * Y * p j) := fun Y ↦ by
      refine (h2 _).symm.trans (congrArg _ ?_)
      calc a i * (p i * T i j Y * p j) - p i * T i j Y * p j * a j
          = (a i * p i) * T i j Y * p j - p i * T i j Y * (p j * a j) := by noncomm_ring
        _ = p i * (a i * T i j Y - T i j Y * a j) * p j := by
            rw [← hca, hca j]
            noncomm_ring
        _ = p i * Y * p j := by rw [h1]
    rw [h3]
    refine Eq.trans (congrArg _ ?_) (h2 _)
    calc p i * ⁅H₀, X⁆ * p j = (p i * H₀) * X * p j - p i * X * (H₀ * p j) := by
          rw [Ring.lie_def]
          noncomm_ring
      _ = a i * (p i * X * p j) - p i * X * p j * a j := by
          rw [ha', ha, hca, ← hca j]
          noncomm_ring
  refine ⟨⟨pinching p, L, fun X ↦ mem_graph_innerDerivation.mpr (hlie X)⟩, ⟨fun X ↦ ?_,
    fun {X Y} hXY ↦ ?_⟩, rfl⟩
  · change pinching p (L X) = 0
    rw [hLa, map_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [map_sum]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [pinching_apply]
    refine sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i
    · rw [hk, mul_assoc, mul_assoc (p i * _), hp.ortho (ne_of_mem_erase hj), mul_zero, mul_zero]
    · rw [← mul_assoc, ← mul_assoc, hp.ortho hk, zero_mul, zero_mul, zero_mul]
  · rw [← mem_graph_innerDerivation.mp hXY]
    exact hprim X

/-- **The Schrieffer–Wolff transformation for separated parts of a spectrum**, in a Banach algebra:
there are `r > 0` and `C` such that for every `V` with `‖V‖ ≤ r` there are `S` and `K` with
`e^S (H₀ + V) e^{-S} = H₀ + K`, where `K` commutes with every `p_i`, `𝒟(S) = 0`, and `S` and `K` are
bounded by `C ‖V‖`. -/
theorem exists_conj_commute_of_disjoint_spectrum (hp : CompleteOrthogonalIdempotents p)
    (hc : ∀ i, Commute (p i) H₀) (ha : ∀ i, H₀ * p i = a i * p i)
    (ha' : ∀ i, p i * H₀ = p i * a i)
    (h : Pairwise fun i j ↦ Disjoint (spectrum ℂ (a i)) (spectrum ℂ (a j))) :
    ∃ r C : ℝ, 0 < r ∧ ∀ V : 𝔸, ‖V‖ ≤ r → ∃ S K : 𝔸, ‖S‖ ≤ C * ‖V‖ ∧ ‖K‖ ≤ C * ‖V‖ ∧
      pinching p S = 0 ∧ (∀ i, Commute (p i) K) ∧
      NormedSpace.exp S * (H₀ + V) * NormedSpace.exp (-S) = H₀ + K := by
  obtain ⟨P, hr, hd⟩ := exists_blockSplitting_of_disjoint_spectrum hp hc ha ha' h
  set c := 5 * (1 + (1 + ‖P.diag‖)) * ‖P.prim‖ with hcdef
  have hc0 : 0 ≤ c := by positivity
  refine ⟨1 / (c + 1), max (2 * ‖P.prim‖) (2 * ‖P.diag‖), by positivity, fun V hV ↦ ?_⟩
  have h1 : c * ‖V‖ * ‖(1 : ℂ)‖ ≤ 1 := by
    rw [norm_one, mul_one]
    refine (mul_le_mul_of_nonneg_left hV hc0).trans ?_
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h2 := P.norm_generator_smul_le P.hasBounds_opNorm h1
  have h3 := P.norm_effective_smul_le P.hasBounds_opNorm h1 (norm_nonneg _) P.diag.le_opNorm
  have h4 := BlockSplitting.exp_generator_conj h1 P P.hasBounds_opNorm
  rw [norm_one, mul_one] at h2 h3
  rw [one_smul] at h4
  refine ⟨_, _, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg V)),
    h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg V)), ?_, ?_, h4⟩
  · rw [← hd]
    exact hr.diag_prim _
  · exact (mem_range_pinching hp).mp ⟨P.series (Pi.single 1 V) 1, by rw [← hd]; rfl⟩

end ManyBody
