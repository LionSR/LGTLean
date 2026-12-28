/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.Readout
import QICLean.Spectral.LowEnergy.Basis.SpectralSplit
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Amplifying local distinctions

Write `W` for a subspace, `P` for its orthogonal projection. Suppose a
Hermitian `A` admits a Hermitian representative `F` in a larger algebra
with `‖(F - P A) P‖ ≤ ε`. If states in `W` can be distinguished by `A`
with half the difference of the means equal to `d`, a contraction in
the larger algebra distinguishes some states with half the difference
at least `1 - ε²/d²`.

The proof first finds the two extreme states of the compression. They
are approximate eigenvectors of `F`, so the readout of `F` suffices.
The conclusion applies to arbitrary finite-dimensional subspaces. This
module can move to QICLean with the readout estimate.
-/

open Matrix LowEnergyBasis Metric
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every pair of unit vectors in `W` gives means within `2 η` of one
another for every Hermitian contraction of `S`. Interchanging the
vectors supplies the opposite inequality. -/
def HasDistinguishabilityLE (W : Submodule ℂ (EuclideanSpace ℂ n))
    (S : StarSubalgebra ℂ (Matrix n n ℂ)) (η : ℝ) : Prop :=
  ∀ B ∈ S, B.IsHermitian → ‖B‖ ≤ 1 →
    ∀ x ∈ W, ‖x‖ = 1 → ∀ y ∈ W, ‖y‖ = 1 →
      (⟪x, toEuclideanLin B x⟫_ℂ).re - (⟪y, toEuclideanLin B y⟫_ℂ).re ≤ 2 * η

private theorem compression_extreme (W : Submodule ℂ (EuclideanSpace ℂ n))
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {x : EuclideanSpace ℂ n} (hx : x ∈ W) (hx₁ : ‖x‖ = 1) :
    ∃ a : ℝ, (⟪x, toEuclideanLin A x⟫_ℂ).re ≤ a ∧
      ∃ u ∈ W, ‖u‖ = 1 ∧ W.starProjection (toEuclideanLin A u) = (a : ℂ) • u := by
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let D := subspaceCompression W T
  have hD : IsSelfAdjoint D := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_subspaceCompression W T (isSymmetric_toEuclideanLin_iff.mpr hA))
  let z : W := ⟨x, hx⟩
  have hz : z ∈ sphere (0 : W) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact hx₁
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : W) 1).exists_isMaxOn
    ⟨z, hz⟩ D.reApplyInnerSelf_continuous.continuousOn
  have hu₁ : ‖u‖ = 1 := by simpa using hu
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁]; norm_num)
  have he := (hD.hasEigenvector_of_isMaxOn hu₀ (by rwa [hu₁])).apply_eq_smul
  let a := ⨆ w : {w : W // w ≠ 0}, D.rayleighQuotient w
  change D u = (a : ℂ) • u at he
  refine ⟨a, ?_, u, u.property, hu₁, ?_⟩
  · have hle : D.reApplyInnerSelf z ≤ D.reApplyInnerSelf u := hmax hz
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm,
      ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm (D u), he,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hu₁] at hle
    simp only [D, inner_subspaceCompression_right, RCLike.re_to_complex,
      RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re] at hle
    exact hle
  · exact congrArg (fun w : W ↦ (w : EuclideanSpace ℂ n)) he

/-- **Distinguishability trade-off.** A signal of size `2 d` and an
error of at most `ε` in representing the compression require
`d² (1 - η) ≤ ε²`. This remains informative when `η` is a fixed
number less than one. -/
theorem HasDistinguishabilityLE.tradeoff {W : Submodule ℂ (EuclideanSpace ℂ n)}
    {S : StarSubalgebra ℂ (Matrix n n ℂ)} {η : ℝ}
    (hS : HasDistinguishabilityLE W S η) (hη : η ≤ 1)
    {A F : Matrix n n ℂ} (hA : A.IsHermitian) (hF : F.IsHermitian) (hFS : F ∈ S)
    {ε : ℝ} (hε : ∀ z ∈ W, ‖z‖ = 1 →
      ‖toEuclideanLin F z - W.starProjection (toEuclideanLin A z)‖ ≤ ε)
    {x y : EuclideanSpace ℂ n} (hx : x ∈ W) (hx₁ : ‖x‖ = 1)
    (hy : y ∈ W) (hy₁ : ‖y‖ = 1) {d : ℝ} (hd : 0 ≤ d)
    (hdiff : 2 * d ≤ (⟪x, toEuclideanLin A x⟫_ℂ).re - (⟪y, toEuclideanLin A y⟫_ℂ).re) :
    d ^ 2 * (1 - η) ≤ ε ^ 2 := by
  rcases hd.eq_or_lt with rfl | hd
  · simpa using sq_nonneg ε
  obtain ⟨a, ha, u, hu, hu₁, hua⟩ := compression_extreme W hA hx hx₁
  obtain ⟨b, hb, w, hw, hw₁, hwb⟩ := compression_extreme W hA.neg hy hy₁
  rw [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re] at hb
  rw [map_neg, LinearMap.neg_apply, map_neg, neg_eq_iff_eq_neg] at hwb
  let r := (a + b) / 2
  let m := (a - b) / 2
  have hdr : d ≤ r := by dsimp [r]; linarith
  obtain ⟨B, hB, hBh, hBn, h₁, h₂⟩ := exists_readout S hF hFS (m := m) (ε := ε)
    (hd.trans_le hdr) hu₁ hw₁ (by
      have hh := hε u hu hu₁
      rw [hua] at hh
      rwa [show m + r = a by unfold m r; ring]) (by
      have hh := hε w hw hw₁
      rw [hwb] at hh
      rwa [show m - r = -b by unfold m r; ring, Complex.ofReal_neg, neg_smul])
  have he := hS B hB hBh hBn u hu hu₁ w hw hw₁
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hdr 2) (sub_nonneg.mpr hη)).trans ?_
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

end ManyBody
