/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchmidtEntropy
import QICLean.Entropy.Classical.ProbabilityEntropyConcentration

/-!
# The entanglement entropy after a diagonal operation controlled by the other side

Let `M x y` be the coefficients of a vector in `ℓ²(X) ⊗ ℓ²(Y)`, and let `β : Y → B` be a function
with finitely many values. Multiply `M x y` by a number `u(x, β(y))` of modulus at most one: a
diagonal contraction on the first side that is controlled by the value of `β` on the second. The
entanglement entropy grows by at most `log |B|`
(`LGT.SiteEntropy.entanglementEntropy_controlled_le`). The bound is stated for entropies in
`[0, ∞]`.

*Proof.* Let `M_b` be the part of `M` on the columns with `β = b`. With the weighted entropy
`G(N) = S(N Nᴴ) - η(tr N Nᴴ)` of a finite section, `Σ_b G(M_b) ≤ G(M)`, a contraction does not
increase `G(M_b)`, and `S` is subadditive, so that the entropy of the new matrix is at most
`Σ_b G(M_b)` plus the entropy `Σ_b η(p_b) - η(Σ_b p_b) ≤ log |B|` of the weights.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SiteEntropy

variable {m n B : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype B]

/-- **A diagonal contraction on the rows, controlled by a function of the columns with values in
`B`**, increases the weighted entropy by at most `log |B|`. -/
theorem weightedEntropy_controlled_le [Nonempty B] (M : Matrix m n ℂ) (β : n → B) {u : m → B → ℂ}
    (hu : ∀ i b, ‖u i b‖ ≤ 1) (hM : (M * Mᴴ).trace.re ≤ 1) :
    weightedEntropy (Matrix.of fun i j ↦ u i (β j) * M i j) ≤
      weightedEntropy M + Real.log (Fintype.card B) := by
  classical
  set M' : Matrix m n ℂ := Matrix.of fun i j ↦ u i (β j) * M i j with hM'
  -- the columns with `β = b`
  let N : B → Matrix m n ℂ := fun b ↦ Matrix.of fun i j ↦ if β j = b then M i j else 0
  let N' : B → Matrix m n ℂ := fun b ↦ diagonal (fun i ↦ u i b) * N b
  have hN' : ∀ b i j, N' b i j = if β j = b then M' i j else 0 := fun b i j ↦ by
    change (diagonal (fun i ↦ u i b) * N b) i j = _
    rw [diagonal_mul]
    change u i b * (if β j = b then M i j else 0) = _
    split_ifs with h
    · rw [← h]; rfl
    · rw [mul_zero]
  have hsplit : ∀ (Q : Matrix m n ℂ) (R : B → Matrix m n ℂ),
      (∀ b i j, R b i j = if β j = b then Q i j else 0) → ∑ b, R b * (R b)ᴴ = Q * Qᴴ := by
    intro Q R hR
    ext i i'
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (β j) (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  have h1 := hsplit M N fun b i j ↦ rfl
  have h2 := hsplit M' N' hN'
  have hpos : ∀ Q : Matrix m n ℂ, (Q * Qᴴ).PosSemidef := posSemidef_self_mul_conjTranspose
  have hcontr : ∀ b, weightedEntropy (N' b) ≤ weightedEntropy (N b) := fun b ↦
    weightedEntropy_mul_left_le _ (by
      rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ hu i b)
  -- the weights
  let p : B → ℝ := fun b ↦ (N' b * (N' b)ᴴ).trace.re
  have hp : ∀ b, 0 ≤ p b := fun b ↦ (RCLike.nonneg_iff.1 (hpos (N' b)).trace_nonneg).1
  have hpsum : ∑ b, p b = (M' * M'ᴴ).trace.re := by
    rw [← h2, trace_sum, Complex.re_sum]
  have hp1 : ∑ b, p b ≤ 1 := by
    refine le_trans ?_ hM
    rw [hpsum]
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h3 : ∀ x : ℂ, (x * star x).re = ‖x‖ ^ 2 := fun x ↦ by
      rw [Complex.star_def, Complex.mul_conj']
      exact_mod_cast rfl
    rw [h3, h3]
    change ‖u i (β j) * M i j‖ ^ 2 ≤ _
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hu i (β j))) 2
  have h3 := Entropy.sum_vonNeumannEntropy_sub_negMulLog_le (fun b ↦ N b * (N b)ᴴ)
    fun b ↦ hpos (N b)
  have h4 := vonNeumannEntropy_sum_le Finset.univ (fun b ↦ N' b * (N' b)ᴴ) fun b ↦ hpos (N' b)
  rw [vonNeumannEntropy_congr h1 _ (isHermitian_mul_conjTranspose_self M),
    congrArg (fun X : Matrix m m ℂ ↦ X.trace.re) h1] at h3
  rw [vonNeumannEntropy_congr h2 _ (isHermitian_mul_conjTranspose_self M')] at h4
  have h5 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hcontr b
  have h6 := Entropy.sum_negMulLog_le_mass_log_card Finset.univ p fun b _ ↦ hp b
  have h7 : 0 ≤ Real.log (Fintype.card B) := Real.log_natCast_nonneg _
  have h8 := mul_le_mul_of_nonneg_right hp1 h7
  have h9 : ∑ b, weightedEntropy (N' b) = ∑ b, vonNeumannEntropy (N' b * (N' b)ᴴ)
      (hpos (N' b)).isHermitian - ∑ b, Real.negMulLog (p b) := by
    rw [← Finset.sum_sub_distrib]
    rfl
  have h10 : ∑ b, weightedEntropy (N b) ≤ weightedEntropy M := h3
  rw [h9] at h5
  rw [Finset.card_univ, hpsum] at h6
  rw [hpsum] at h8
  change vonNeumannEntropy (M' * M'ᴴ) _ - Real.negMulLog (M' * M'ᴴ).trace.re ≤ _
  linarith

/-- The same with the roles of the rows and the columns exchanged. -/
theorem weightedEntropy_controlled_left_le [Nonempty B] (M : Matrix m n ℂ) (α : m → B)
    {v : n → B → ℂ} (hv : ∀ j b, ‖v j b‖ ≤ 1) (hM : (M * Mᴴ).trace.re ≤ 1) :
    weightedEntropy (Matrix.of fun i j ↦ v j (α i) * M i j) ≤
      weightedEntropy M + Real.log (Fintype.card B) := by
  classical
  have h1 := weightedEntropy_controlled_le Mᴴ α (u := fun j b ↦ star (v j b))
    (fun j b ↦ by rw [norm_star]; exact hv j b) (by
      rwa [conjTranspose_conjTranspose, Matrix.trace_mul_comm])
  have h2 : (Matrix.of fun j i ↦ star (v j (α i)) * Mᴴ j i) =
      (Matrix.of fun i j ↦ v j (α i) * M i j)ᴴ := by
    ext j i
    simp [conjTranspose_apply]
  rwa [h2, weightedEntropy_conjTranspose, weightedEntropy_conjTranspose] at h1

/-- **The entanglement entropy after diagonal operations controlled by the other side.** Let the
finite sections of the coefficients `M x y` have norm at most one, let `β : Y → B` and `α : X → A`
have finitely many values, and let `|u|, |v| ≤ 1`. Then the entropy of
`u(x, β(y)) v(y, α(x)) M x y` is at most that of `M` plus `log |B| + log |A|`, as numbers in
`[0, ∞]`. -/
theorem entanglementEntropy_controlled_le {X Y A : Type*} [Fintype A] [Nonempty A] [Nonempty B]
    {M : X → Y → ℂ}
    (hM : ∀ (s : Finset X) (t : Finset Y), ∑ x ∈ s, ∑ y ∈ t, ‖M x y‖ ^ 2 ≤ 1) (β : Y → B)
    (α : X → A) {u : X → B → ℂ} {v : Y → A → ℂ} (hu : ∀ x b, ‖u x b‖ ≤ 1)
    (hv : ∀ y a, ‖v y a‖ ≤ 1) :
    entanglementEntropy (fun x y ↦ u x (β y) * (v y (α x) * M x y)) ≤ entanglementEntropy M +
      ENNReal.ofReal (Real.log (Fintype.card B) + Real.log (Fintype.card A)) := by
  classical
  refine entanglementEntropy_le fun k l f g ↦ ?_
  have h3 : ∀ x : ℂ, (x * star x).re = ‖x‖ ^ 2 := fun x ↦ by
    rw [Complex.star_def, Complex.mul_conj']
    exact_mod_cast rfl
  have htr : ∀ Q : Matrix (Fin k) (Fin l) ℂ, (Q * Qᴴ).trace.re = ∑ i, ∑ j, ‖Q i j‖ ^ 2 := fun Q ↦ by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, h3]
  set Q : Matrix (Fin k) (Fin l) ℂ := Matrix.of fun i j ↦ M (f i) (g j)
  set Q' : Matrix (Fin k) (Fin l) ℂ := Matrix.of fun i j ↦ v (g j) (α (f i)) * Q i j
  have hQ : (Q * Qᴴ).trace.re ≤ 1 := by
    rw [htr]
    refine le_of_eq_of_le ?_ (hM (Finset.univ.map f) (Finset.univ.map g))
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_map]; rfl
  have hQ' : (Q' * Q'ᴴ).trace.re ≤ 1 := by
    refine le_trans ?_ hQ
    rw [htr, htr]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    change ‖v (g j) (α (f i)) * Q i j‖ ^ 2 ≤ _
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hv _ _)) 2
  have h1 := weightedEntropy_controlled_left_le Q (fun i ↦ α (f i)) (v := fun j ↦ v (g j))
    (fun j ↦ hv (g j)) hQ
  have h2 := weightedEntropy_controlled_le Q' (fun j ↦ β (g j)) (u := fun i ↦ u (f i))
    (fun i ↦ hu (f i)) hQ'
  have h4 : 0 ≤ Real.log (Fintype.card B) + Real.log (Fintype.card A) :=
    add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  refine (ENNReal.ofReal_le_ofReal (q := weightedEntropy Q +
    (Real.log (Fintype.card B) + Real.log (Fintype.card A))) ?_).trans
      (ENNReal.ofReal_add_le.trans (add_le_add_left (ofReal_weightedEntropy_le M f.injective
        g.injective) _))
  exact h2.trans (by linarith)

end SiteEntropy

end LGT

end
