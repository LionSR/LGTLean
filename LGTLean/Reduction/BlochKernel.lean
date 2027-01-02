/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.AnalyticLattice

/-!
# The limit of hopping matrices on growing tori

Let `t i` be matrix-valued functions on the tori `(ℤ/P i)^D`, `P i → ∞`, with
`|t i q q' z| ≤ C e^{-|z|/4}`, where `|z|` is the distance from `0` in the graph
`hypercubicNeighbours`. By Tychonoff's theorem there are an ultrafilter and a function `s` on `ℤ^D`
with the same bound such that `t i q q' z → s q q' z` for every fixed `z`. Its Fourier series
`kernelSymbol s k = ∑_z e^{ik·z} s · · z` is analytic for `∑_μ |Im k_μ| < 1/4`, and the Fourier sums
of `t i` at momenta `k' i → k` converge to it. The ultrafilter does not depend on the momentum.

## Main definitions

* `LGT.IsBlochKernel`, `LGT.kernelSymbol`, `LGT.periodLift`.

## Main results

* `LGT.exists_kernel_limit`, `LGT.tendsto_kernelSymbol`.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ} {Q : Type*} {I : Type*} {P : I → ℕ} {C : ℝ}
  {s : Q → Q → (Fin D → ℤ) → ℂ}

/-- The matrix-valued function `s` on `ℤ^D` satisfies `‖s i j z‖ ≤ C e^{-|z|/4}` in the maximum
norm, with `C ≥ 0`. -/
def IsBlochKernel (s : Q → Q → (Fin D → ℤ) → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ i j z, ‖s i j z‖ ≤ C * Real.exp (-(1 / 4 * intNorm z))

/-- The matrix of the Fourier series `∑_z e^{ik·z} s i j z`. -/
def kernelSymbol (s : Q → Q → (Fin D → ℤ) → ℂ) (k : Fin D → ℂ) : Matrix Q Q ℂ :=
  .of fun i j ↦ latticeSum (s i j) k

/-- The entries of the Fourier series are analytic for `∑_μ |Im k_μ| < 1/4`. -/
theorem IsBlochKernel.analytic (h : IsBlochKernel s C) (i j : Q) :
    AnalyticOnNhd ℂ (fun k ↦ kernelSymbol s k i j) (momentumStrip (1 / 4)) :=
  analyticOnNhd_latticeSum h.1 (h.2 i j)

theorem kernelSymbol_periodic (s : Q → Q → (Fin D → ℤ) → ℂ) (k : Fin D → ℂ) (n : Fin D → ℤ) :
    kernelSymbol s (fun μ ↦ k μ + 2 * Real.pi * n μ) = kernelSymbol s k :=
  Matrix.ext fun i j ↦ latticeSum_add_two_pi (s i j) k n

/-- The periodic function on `ℤ^D` given by a function on the torus `(ℤ/L)^D`. -/
def periodLift {L : ℕ} (t : Q → Q → (Fin D → ZMod L) → ℂ)
    (i j : Q) (z : Fin D → ℤ) := t i j fun μ ↦ z μ

theorem periodLift_minRep {L : ℕ} (t : Q → Q → (Fin D → ZMod L) → ℂ)
    (i j : Q) (z : Fin D → ZMod L) : periodLift t i j (minRep z) = t i j z := by
  simp [periodLift, minRep]

variable {l : Filter I} [∀ i, NeZero (P i)] [∀ i, Fact (1 < P i)]
  {t : ∀ i, Q → Q → (Fin D → ZMod (P i)) → ℂ}

/-- **Convergence at every displacement.** From uniformly bounded functions `t i` with
`‖t i q q' z‖ ≤ C e^{-|z|/4}` one can choose an ultrafilter along which they converge at every
`z ∈ ℤ^D`, and the limit satisfies the same bound. -/
theorem exists_kernel_limit [l.NeBot] (hP : Tendsto P l atTop) (hC : 0 ≤ C)
    (h : ∀ i q q' z, ‖t i q q' z‖ ≤
      C * Real.exp (-(1 / 4 * (hypercubicNeighbours (P i) D).dist z 0))) :
    ∃ (U : Ultrafilter I) (s : Q → Q → (Fin D → ℤ) → ℂ), ↑U ≤ l ∧ IsBlochKernel s C ∧
      ∀ q q' z, Tendsto (fun i ↦ periodLift (t i) q q' z) U (𝓝 (s q q' z)) := by
  let U := Ultrafilter.of l
  have hU : ↑U ≤ l := Ultrafilter.of_le l
  have h₀ (q q' : Q) (z : Fin D → ℤ) : ∃ x, Tendsto
      (fun i ↦ periodLift (t i) q q' z) U (𝓝 x) := by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (U.map fun i ↦ periodLift (t i) q q' z) (le_principal_iff.mpr
        (Filter.mem_map.mpr (Filter.univ_mem' fun i ↦ by
          rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          refine (h i q q' _).trans (mul_le_of_le_one_right hC ?_)
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
    exact ⟨x, hx⟩
  choose s hs using h₀
  refine ⟨U, s, hU, ⟨hC, fun q q' z ↦ ?_⟩, hs⟩
  refine le_of_tendsto (hs q q' z).norm ?_
  filter_upwards [eventually_mem_range_minRep (hP.mono_left hU) z] with i hi
  obtain ⟨w, rfl⟩ := hi
  rw [periodLift_minRep]
  exact (h i q q' w).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [intNorm_minRep_le w])) hC)

/-- **Convergence of the Fourier sums.** If the functions `t i` converge to `s` at every
displacement, their Fourier sums on the tori at real momenta `k' i → k` converge to
`kernelSymbol s k`. -/
theorem tendsto_kernelSymbol [l.NeBot] (hP : Tendsto P l atTop)
    (h : ∀ i q q' z, ‖t i q q' z‖ ≤
      C * Real.exp (-(1 / 4 * (hypercubicNeighbours (P i) D).dist z 0)))
    (hs : IsBlochKernel s C) (hlim : ∀ q q' z, Tendsto (fun i ↦ periodLift (t i) q q' z)
      l (𝓝 (s q q' z))) {k : Fin D → ℝ} {k' : I → Fin D → ℝ} (hk' : Tendsto k' l (𝓝 k)) :
    Tendsto (fun i ↦ Matrix.of fun q q' ↦
      torusSum (P := P i) (periodLift (t i) q q') fun μ ↦ k' i μ)
      l (𝓝 (kernelSymbol s fun μ ↦ k μ)) := by
  refine tendsto_pi_nhds.mpr fun q ↦ tendsto_pi_nhds.mpr fun q' ↦ ?_
  have h1 (i) (w : Fin D → ZMod (P i)) :
      ‖periodLift (t i) q q' (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w))) := by
    rw [periodLift_minRep]
    exact (h i q q' w).trans (mul_le_mul_of_nonneg_left (exp_neg_dist_le w) hs.1)
  have h2 : Tendsto (fun i ↦ torusSum (P := P i) (periodLift (t i) q q') (fun μ ↦ k' i μ) -
      kernelSymbol s (fun μ ↦ k' i μ) q q') l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    filter_upwards [eventually_norm_torusSum_sub_le hP h1 (hlim q q') (half_pos hδ)] with i hi
    rw [dist_zero_right]
    exact (hi _ (ofReal_mem_momentumStrip _).le).trans_lt (half_lt_self hδ)
  have hk : (fun μ ↦ (k μ : ℂ)) ∈ momentumStrip (1 / 4) := by simp [momentumStrip]
  have hc : Continuous fun (k : Fin D → ℝ) (μ : Fin D) ↦ (k μ : ℂ) := by fun_prop
  have h3 := (hs.analytic q q' _ hk).continuousAt.tendsto.comp ((hc.tendsto k).comp hk')
  simpa only [Function.comp_apply, zero_add, sub_add_cancel, Matrix.of_apply] using h2.add h3

end LGT

end
