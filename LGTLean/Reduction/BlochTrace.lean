/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochNearest

/-!
# Traces of translated blocks in a particle band

In a basis obtained by perturbation theory, the second order matrix
contains a commutator with the first order matrix. If the first order
acts by the same matrix at every site, each block of this commutator has
trace zero, even between different sites.

For real hopping amplitudes one can use this cancellation to estimate
the sum of the energies at a momentum relative to the sum at rest.
No choice of eigenvectors at crossings is required.
-/

open Matrix

noncomputable section

namespace LGT

section Block

variable {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q]

/-- Every block of a commutator with a repeated local operator has trace zero. -/
theorem sum_block_commutator (A : Matrix Q Q ℂ) (V : Matrix (X × Q) (X × Q) ℂ)
    (x y : X) :
    let B : Matrix (X × Q) (X × Q) ℂ :=
      .of fun i j ↦ if i.1 = j.1 then A i.2 j.2 else 0
    ∑ q, (B * V - V * B) (x, q) (y, q) = 0 := by
  dsimp only
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, zero_mul, mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- An entrywise approximation modulo the commutator controls the trace
of every block, with loss at most its internal dimension. -/
theorem norm_sum_block_sub_le (A : Matrix Q Q ℂ) (V : Matrix (X × Q) (X × Q) ℂ)
    (x y : X) (t s : Q → ℂ) {δ : ℝ}
    (h : let B : Matrix (X × Q) (X × Q) ℂ :=
           .of fun i j ↦ if i.1 = j.1 then A i.2 j.2 else 0
         ∀ q, ‖t q - s q - (B * V - V * B) (x, q) (y, q)‖ ≤ δ) :
    ‖∑ q, t q - ∑ q, s q‖ ≤ Fintype.card Q * δ := by
  have he := sum_block_commutator A V x y
  dsimp only at h he
  rw [← sub_zero (∑ q, t q - ∑ q, s q), ← he, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ h q).trans
    (by simp [nsmul_eq_mul]))

end Block

section Trace

variable {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]

open Classical in
/-- **Nearest-neighbour law for the trace.** The on-site matrix drops
out of the difference, and the error has a quadratic zero at rest.
Only traces of the blocks at different sites need to be estimated. -/
theorem abs_trace_blochMatrix_sub_zero_le (hL : 3 ≤ L)
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
    {h M c : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (htr : ∀ i j, (t i j).im = 0)
    (ht : ∀ x y, x ≠ y →
      ‖(∑ q, t (x, q) (y, q)) - (if ∃ μ : Fin D,
        x = y + Pi.single μ 1 ∨ y = x + Pi.single μ 1 then (h : ℂ) else 0)‖ ≤
        M * Real.exp (-(c * (hypercubicNeighbours L D).dist x y))) (k : Fin D → ℝ) :
    |(blochMatrix t (fun μ ↦ (k μ : ℂ))).trace.re - (blochMatrix t 0).trace.re +
        2 * h * ∑ μ, (1 - Real.cos (k μ))| ≤
      8 / c ^ 2 * D * M * distanceSum D (c / 2) * ∑ μ, (1 - Real.cos (k μ)) := by
  let T : Matrix ((Fin D → ZMod L) × Unit) ((Fin D → ZMod L) × Unit) ℂ :=
    .of fun i j ↦ if i.1 = j.1 then 0 else ∑ q, t (i.1, q) (j.1, q)
  have he (z : Fin D → ℂ) :
      (blochMatrix t z).trace = blochMatrix T z () () + ∑ q, t (0, q) (0, q) := by
    simp only [Matrix.trace, Matrix.diag_apply, blochMatrix, Matrix.of_apply, T]
    rw [Finset.sum_comm]
    have hzero : blochPhase z (0 : Fin D → ZMod L) = 1 := by
      simp [blochPhase, momentumPairing]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin D → ZMod L)),
      ← Finset.add_sum_erase _ (fun x ↦ blochPhase z x * _) (Finset.mem_univ 0)]
    simp only [hzero, ite_true, mul_zero, zero_add, one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.1 hx).1, Finset.mul_sum]
  have hre : ∀ i j, (T i j).im = 0 := by
    intro i j
    simp only [T, Matrix.of_apply]
    split_ifs <;> simp [Complex.im_sum, htr]
  rw [he, he, Complex.add_re, Complex.add_re, add_sub_add_right_eq_sub]
  refine abs_blochMatrix_sub_zero_le (m := 0) hL hc hre (fun i j ↦ ?_) k ()
  obtain ⟨x, ⟨⟩⟩ := i
  obtain ⟨y, ⟨⟩⟩ := j
  by_cases hxy : x = y
  · subst y
    simp [T, hM]
  simpa [T, hxy] using ht x y hxy

end Trace

end LGT
