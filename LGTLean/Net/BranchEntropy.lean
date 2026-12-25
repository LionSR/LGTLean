/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EntanglementEntropy
import LGTLean.Net.SchmidtEntropy

/-!
# The entanglement entropy and local measurements

Let two registers with finitely many values `a` and `b` be added to the two sides of a vector with
coefficients `M x y`, and let the enlarged vector be, on the values `a`, `b`, the original one up to
a number `z_{ab}` and local phases,

`M' (f_a x) (g_b y) = z_{ab} u_{ab}(x) v_{ab}(y) M x y`, `Σ_{ab} |z_{ab}|² = 1`.

So every outcome of a measurement of the two registers leaves the original vector, up to a product
of unitary operators of the two sides. **Then the entropy of the original vector is at most that of
the enlarged one** (`LGT.SiteEntropy.entanglementEntropy_le_of_branches`): local measurements do not
increase the mean entanglement entropy of a pure state.

*Proof.* The weighted entropy `G(N) = S(N Nᴴ) - η(tr N Nᴴ)` of a finite section is at least the sum
of those of its blocks (`LGT.SiteEntropy.sum_weightedEntropy_block_le`), it is not increased by a
contraction, and `G(z N) = |z|² G(N)`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SiteEntropy

variable {m n α β : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype α]
  [Fintype β]

omit [DecidableEq n] in
/-- The weighted entropy is at least the sum of those of the blocks of columns. -/
theorem sum_weightedEntropy_columns_le (N : Matrix m (β × n) ℂ) :
    ∑ b, weightedEntropy (Matrix.of fun i j ↦ N i (b, j)) ≤ weightedEntropy N := by
  set B : β → Matrix m m ℂ := fun b ↦
    (Matrix.of fun i j ↦ N i (b, j)) * (Matrix.of fun i j ↦ N i (b, j))ᴴ with hB
  have hsum : ∑ b, B b = N * Nᴴ := by
    ext i i'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  have key := Entropy.sum_vonNeumannEntropy_sub_negMulLog_le B
    fun b ↦ posSemidef_self_mul_conjTranspose _
  rwa [vonNeumannEntropy_congr hsum _ (isHermitian_mul_conjTranspose_self N),
    congrArg (fun X : Matrix m m ℂ ↦ X.trace.re) hsum] at key

/-- **The weighted entropy is at least the sum of those of the blocks.** -/
theorem sum_weightedEntropy_block_le [DecidableEq α] [DecidableEq β]
    (N : Matrix (α × m) (β × n) ℂ) :
    ∑ a, ∑ b, weightedEntropy (Matrix.of fun i j ↦ N (a, i) (b, j)) ≤ weightedEntropy N := by
  have h1 : ∀ a, ∑ b, weightedEntropy (Matrix.of fun i j ↦ N (a, i) (b, j)) ≤
      weightedEntropy (Matrix.of fun i j ↦ N (a, i) j) := fun a ↦
    sum_weightedEntropy_columns_le (Matrix.of fun i j ↦ N (a, i) j)
  refine (Finset.sum_le_sum fun a _ ↦ h1 a).trans ?_
  rw [← weightedEntropy_conjTranspose N]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ ↦ ?_) (sum_weightedEntropy_columns_le Nᴴ)
  rw [← weightedEntropy_conjTranspose]
  rfl

/-- The weighted entropy is homogeneous of degree two. -/
theorem weightedEntropy_smul_complex (z : ℂ) (M : Matrix m n ℂ) :
    weightedEntropy (z • M) = ‖z‖ ^ 2 * weightedEntropy M := by
  have hzero : weightedEntropy (0 : Matrix m n ℂ) = 0 := by
    have h1 : (0 : Matrix m n ℂ) * (0 : Matrix m n ℂ)ᴴ = 0 := Matrix.zero_mul _
    unfold weightedEntropy
    rw [vonNeumannEntropy_congr h1 _ isHermitian_zero, h1]
    simp
  -- positive numbers
  have hreal : ∀ (r : ℝ) (M : Matrix m n ℂ),
      weightedEntropy ((r : ℂ) • M) = r ^ 2 * weightedEntropy M := fun r M ↦ by
    by_cases hM : M = 0
    · rw [hM, smul_zero, hzero, mul_zero]
    have hpos := posSemidef_self_mul_conjTranspose M
    have ht : 0 ≤ (M * Mᴴ).trace.re := (RCLike.nonneg_iff.1 hpos.trace_nonneg).1
    have him : (M * Mᴴ).trace = ((M * Mᴴ).trace.re : ℂ) :=
      Complex.ext rfl (by simpa using (RCLike.nonneg_iff.1 hpos.trace_nonneg).2)
    have ht0 : (M * Mᴴ).trace.re ≠ 0 := fun h0 ↦ hM (by
      rw [h0, Complex.ofReal_zero] at him
      exact trace_mul_conjTranspose_self_eq_zero_iff.1 him)
    set s := √(M * Mᴴ).trace.re with hs
    have hs2 : s ^ 2 = (M * Mᴴ).trace.re := Real.sq_sqrt ht
    have hs0 : s ≠ 0 := fun h0 ↦ ht0 (by rw [← hs2, h0]; ring)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    set M₀ := (s : ℂ)⁻¹ • M with hM₀
    have h1 : (M₀ * M₀ᴴ).trace = 1 := by
      rw [hM₀, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, him,
        ← hs2, star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      push_cast
      field_simp
    have h2 : M = (s : ℂ) • M₀ := by rw [hM₀, smul_smul, mul_inv_cancel₀ hsc, one_smul]
    rw [h2, smul_smul, ← Complex.ofReal_mul, weightedEntropy_smul h1, weightedEntropy_smul h1]
    ring
  -- phases
  have hphase : ∀ (w : ℂ) (M : Matrix m n ℂ), ‖w‖ ≤ 1 →
      weightedEntropy (w • M) ≤ weightedEntropy M := by
    intro w M hw
    have h1 : w • M = (diagonal fun _ : m ↦ w) * M := by
      ext i j
      rw [diagonal_mul]
      rfl
    rw [h1]
    refine weightedEntropy_mul_left_le _ ?_
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ hw
  by_cases hz : z = 0
  · rw [hz, zero_smul, hzero]
    simp
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [← hreal]
  refine le_antisymm ?_ ?_
  · have h1 : z • M = (z / ‖z‖) • (‖z‖ : ℂ) • M := by rw [smul_smul, div_mul_cancel₀ _ hn]
    rw [h1]
    refine hphase _ _ ?_
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  · have h1 : (‖z‖ : ℂ) • M = (‖z‖ / z) • z • M := by rw [smul_smul, div_mul_cancel₀ _ hz]
    rw [h1]
    refine hphase _ _ ?_
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _

/-- Phases on the two sides do not change the weighted entropy: one inequality. -/
theorem weightedEntropy_le_of_phases {M N : Matrix m n ℂ} {z : ℂ} {u : m → ℂ} {v : n → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (h : ∀ i j, N i j = z * (u i * v j * M i j)) :
    ‖z‖ ^ 2 * weightedEntropy M ≤ weightedEntropy N := by
  have hs : ∀ {w : ℂ}, ‖w‖ = 1 → star w * w = 1 := fun {w} hw ↦ by
    rw [Complex.star_def, Complex.conj_mul', hw]
    norm_num
  have h1 : z • M = (diagonal fun i ↦ star (u i)) * (N * diagonal fun j ↦ star (v j)) := by
    ext i j
    rw [diagonal_mul, mul_diagonal, h, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(z * M i j) * (star (v j) * v j)) * hs (hu i) - z * M i j * hs (hv j)
  rw [← weightedEntropy_smul_complex, h1]
  refine (weightedEntropy_mul_left_le _ ?_).trans (weightedEntropy_mul_le _ ?_)
  · rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by rw [norm_star, hu]
  · rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by rw [norm_star, hv]

/-- **Local measurements do not increase the entanglement entropy.** Let `M'` be a vector on
enlarged sides whose components on the values `a`, `b` of two registers with finitely many values,
one on each side, are `z_{ab}` times `M`, up to phases that are functions of one side each, with
`Σ_{ab} |z_{ab}|² = 1`. Then the entropy of `M` is at most that of `M'`. -/
theorem entanglementEntropy_le_of_branches {X Y X' Y' : Type*} {M : X → Y → ℂ} {M' : X' → Y' → ℂ}
    {f : α → X → X'} {g : β → Y → Y'} (hf : Function.Injective fun p : α × X ↦ f p.1 p.2)
    (hg : Function.Injective fun p : β × Y ↦ g p.1 p.2) {z : α → β → ℂ}
    (hz : ∑ a, ∑ b, ‖z a b‖ ^ 2 = 1) {u : α → β → X → ℂ} {v : α → β → Y → ℂ}
    (hu : ∀ a b x, ‖u a b x‖ = 1) (hv : ∀ a b y, ‖v a b y‖ = 1)
    (h : ∀ a b x y, M' (f a x) (g b y) = z a b * (u a b x * v a b y * M x y)) :
    entanglementEntropy M ≤ entanglementEntropy M' := by
  classical
  refine entanglementEntropy_le fun k l i j ↦ ?_
  let N : Matrix (α × Fin k) (β × Fin l) ℂ :=
    Matrix.of fun p q ↦ M' (f p.1 (i p.2)) (g q.1 (j q.2))
  have h1 : weightedEntropy (Matrix.of fun a b ↦ M (i a) (j b)) ≤ weightedEntropy N := by
    refine le_trans ?_ (sum_weightedEntropy_block_le N)
    rw [← one_mul (weightedEntropy _), ← hz, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ ↦ weightedEntropy_le_of_phases (u := fun x ↦ u a b (i x))
      (v := fun y ↦ v a b (j y)) (fun _ ↦ hu _ _ _) (fun _ ↦ hv _ _ _) fun x y ↦ h a b _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  exact ofReal_weightedEntropy_le M' (f := fun p : α × Fin k ↦ f p.1 (i p.2))
    (g := fun q : β × Fin l ↦ g q.1 (j q.2))
    (fun p q hpq ↦ by
      have h2 := Prod.ext_iff.1 (@hf (p.1, i p.2) (q.1, i q.2) hpq)
      exact Prod.ext h2.1 (i.injective h2.2))
    fun p q hpq ↦ by
      have h2 := Prod.ext_iff.1 (@hg (p.1, j p.2) (q.1, j q.2) hpq)
      exact Prod.ext h2.1 (j.injective h2.2)

end SiteEntropy

end LGT

end
