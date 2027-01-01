/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Batteries.Tactic.OpenPrivate
import QICLean.Entropy.Conditional.ConditionalEntropy
import QICLean.Entropy.Typical.PureState
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# The entropy of a pure state under a local restriction

For a positive matrix `B` let `G(B) = S(B) - η(tr B)`, `η t = -t log t`. For `B = p ρ` with a
density matrix `ρ` this is `p S(ρ)`. Let `M` be the matrix of the coefficients of a vector of a
tensor product of two spaces, so that `M Mᴴ` is its marginal. Then `G` does not increase when `M` is
restricted to some of its rows and columns
(`LGT.SiteEntropy.entropy_submatrix_le`). In words: if the restriction of a unit vector to a product
of two subspaces has weight `p`, then `p` times the entropy of the normalized restriction is at most
the entropy of the vector. It is the statement that a local measurement does not increase the
entanglement on average, for one of the outcomes.

The bound contains no error that grows with the dimension, and is used to remove a cutoff.

The statements mention no gauge theory and belong in QICLean.

## Main results

* `LGT.SiteEntropy.entropy_submatrix_le` — **a local restriction does not increase the entropy**.
-/

open Matrix
open scoped ComplexOrder

open private entropy_sub_negMulLog_trace_nonneg from QICLean.Entropy.Typical.PureState

noncomputable section

namespace LGT

namespace SiteEntropy

variable {m n m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- `S(M Mᴴ) - η(tr M Mᴴ)`, which is `p S(ρ)` for `M Mᴴ = p ρ` with a density matrix `ρ`. -/
def weightedEntropy (M : Matrix m n ℂ) : ℝ :=
  vonNeumannEntropy (M * Mᴴ) (isHermitian_mul_conjTranspose_self M) -
    Real.negMulLog (M * Mᴴ).trace.re

theorem weightedEntropy_conjTranspose (M : Matrix m n ℂ) :
    weightedEntropy Mᴴ = weightedEntropy M := by
  unfold weightedEntropy
  have h1 : vonNeumannEntropy (Mᴴ * Mᴴᴴ) (isHermitian_mul_conjTranspose_self Mᴴ) =
      vonNeumannEntropy (M * Mᴴ) (isHermitian_mul_conjTranspose_self M) := by
    rw [vonNeumannEntropy_congr (by rw [conjTranspose_conjTranspose]) _
      (isHermitian_conjTranspose_mul_self M)]
    exact vonNeumannEntropy_mul_comm _ _ _ _
  rw [h1, conjTranspose_conjTranspose, trace_mul_comm]

/-- Fewer columns. -/
theorem weightedEntropy_submatrix_right_le (M : Matrix m n ℂ) {g : n' → n}
    (hg : Function.Injective g) : weightedEntropy (M.submatrix id g) ≤ weightedEntropy M := by
  classical
  -- the remaining columns
  set R : Matrix m n ℂ := Matrix.of fun a b ↦ if b ∈ Set.range g then 0 else M a b with hR
  set N := M.submatrix id g with hN
  have hsum : N * Nᴴ + R * Rᴴ = M * Mᴴ := by
    ext a a'
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, hN, hR, submatrix_apply,
      id_eq, of_apply]
    have h1 : ∑ b, M a (g b) * star (M a' (g b)) =
        ∑ b, if b ∈ Set.range g then M a b * star (M a' b) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_image (s := Finset.univ) (g := g)
        (f := fun b ↦ M a b * star (M a' b)) fun _ _ _ _ h ↦ hg h]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∈ Set.range g <;> simp [hb]
  let B : Bool → Matrix m m ℂ := fun i ↦ if i then N * Nᴴ else R * Rᴴ
  have hB : ∀ i, (B i).PosSemidef := fun i ↦ by
    cases i
    · exact posSemidef_self_mul_conjTranspose R
    · exact posSemidef_self_mul_conjTranspose N
  have hBsum : ∑ i, B i = M * Mᴴ := by
    rw [Fintype.sum_bool]
    exact hsum
  have key := Entropy.sum_vonNeumannEntropy_sub_negMulLog_le B hB
  rw [Fintype.sum_bool, vonNeumannEntropy_congr hBsum _
    (isHermitian_mul_conjTranspose_self M), congrArg (fun X : Matrix m m ℂ ↦ X.trace.re) hBsum]
    at key
  have h0 := entropy_sub_negMulLog_trace_nonneg (hB false)
  unfold weightedEntropy
  change vonNeumannEntropy (B true) _ - Real.negMulLog (B true).trace.re ≤ _
  linarith

/-- **A local restriction does not increase the entropy**: for a matrix `M` of coefficients and
injective maps `f` and `g` that choose rows and columns,
`S(N Nᴴ) - η(tr N Nᴴ) ≤ S(M Mᴴ) - η(tr M Mᴴ)` for `N = M.submatrix f g`. -/
theorem entropy_submatrix_le (M : Matrix m n ℂ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    weightedEntropy (M.submatrix f g) ≤ weightedEntropy M := by
  have h1 : (M.submatrix f g)ᴴ = ((M.submatrix id g)ᴴ).submatrix id f := rfl
  rw [← weightedEntropy_conjTranspose (M.submatrix f g), h1]
  refine (weightedEntropy_submatrix_right_le _ hf).trans ?_
  rw [weightedEntropy_conjTranspose]
  exact weightedEntropy_submatrix_right_le M hg

/-- For a vector of weight `p > 0`, `S(M Mᴴ) - η(p)` is `p` times the entropy of the normalized
vector. -/
theorem weightedEntropy_smul {M : Matrix m n ℂ} (hM : (M * Mᴴ).trace = 1) (r : ℝ) :
    weightedEntropy ((r : ℂ) • M) =
      r ^ 2 * vonNeumannEntropy (M * Mᴴ) (isHermitian_mul_conjTranspose_self M) := by
  have h1 : ((r : ℂ) • M) * ((r : ℂ) • M)ᴴ = ((r ^ 2 : ℝ) : ℂ) • (M * Mᴴ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [sq]
  unfold weightedEntropy
  rw [vonNeumannEntropy_congr h1 _ ((isHermitian_mul_conjTranspose_self M).smul
    (k := ((r ^ 2 : ℝ) : ℂ))
    (isSelfAdjoint_iff.mpr (by rw [RCLike.star_def, Complex.conj_ofReal]))),
    vonNeumannEntropy_smul (posSemidef_self_mul_conjTranspose M) hM, h1, trace_smul, hM,
    smul_eq_mul, mul_one, Complex.ofReal_re]
  ring

end SiteEntropy

end LGT

end
