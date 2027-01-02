/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochGram
import LGTLean.Net.MomentumShift
import LGTLean.Reduction.BlochMatrixLimit

/-!
# The Gram equation at all real momenta from the equation on tori

Let `P i → ∞`, and let `s i`, `h i` be matrix-valued functions of the displacement on the torus of
period `P i`, bounded by `C e^{-|z|/8}`, that converge at every fixed displacement to functions
`s₀`, `h₀` on `ℤ^D` (`IsKernelLimit`). Write `ŝ_i(k)` for the Fourier sum on the torus and `ŝ₀(k)`
for the Fourier series. In the application `s i` and `h i` are the tables of the scalar products of
a basis of translates with itself and with its image under the Hamiltonian. Suppose that the matrix
`ŝ_i(k)` is invertible at every real `k`, that `N_i(k)` solves `ŝ_i(k) N_i(k) = ĥ_i(k)` at the torus
momenta, and that `N_i - F → 0` uniformly with `F` continuous. Then

    ŝ₀(k) F(k) = ĥ₀(k)

at every real `k`. One chooses torus momenta converging to `k`; the uniform decay gives the
convergence of the Fourier sums.

## Main definitions

* `LGT.IsKernelLimit`, `LGT.torusSeries`.

## Main results

* `LGT.series_mul_eq_of_torus`.
-/

open Filter ManyBody Matrix Topology UnitAddTorus

noncomputable section

namespace LGT

variable {D : ℕ} {Q I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)]

/-- The character `z` of the torus `𝕋^D` at the point `t` is `e^{i k·z}` with the momentum
`k = physicalMomentum t`. -/
theorem mFourier_eq_exp_intPairing (t : UnitAddTorus (Fin D)) (z : Fin D → ℤ) :
    mFourier z t = Complex.exp (Complex.I * intPairing (fun j ↦ physicalMomentum t j) z) := by
  rw [mFourier, ContinuousMap.coe_mk, intPairing, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← AddCircle.coe_equivIco (a := 0) (y := t j)]
  rw [AddCircle.fourier_coe_apply, physicalMomentum]
  push_cast
  congr 1
  ring

/-- The Fourier series `BlochSpace.series` on `𝕋^D` is the sum `latticeSum` at the momentum
`physicalMomentum t`. -/
theorem series_eq_latticeSum (s : Q → Q → (Fin D → ℤ) → ℂ)
    (t : UnitAddTorus (Fin D)) : BlochSpace.series s t =
      Matrix.of fun i j ↦ latticeSum (s i j) (fun μ ↦ physicalMomentum t μ) := by
  ext i j
  exact tsum_congr fun z ↦ congrArg (· * s i j z) (mFourier_eq_exp_intPairing t z)

/-- The functions `s i` on the tori of period `P i` are bounded by `C e^{-|z|/8}`, uniformly in `i`,
where `z` is the representative of the least absolute value, and converge to `s₀` at every fixed
`z ∈ ℤ^D`. -/
structure IsKernelLimit (l : Filter I) (P : I → ℕ) (s : I → Q → Q → (Fin D → ℤ) → ℂ)
    (s₀ : Q → Q → (Fin D → ℤ) → ℂ) : Prop where
  /-- The uniform exponential bound. -/
  decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ i r q (w : Fin D → ZMod (P i)),
    ‖s i r q (minRep w)‖ ≤ C * Real.exp (-(1 / 8 * intNorm (minRep w)))
  /-- The convergence at every fixed displacement. -/
  limit : ∀ r q z, Tendsto (fun i ↦ s i r q z) l (𝓝 (s₀ r q z))

variable {s h : I → Q → Q → (Fin D → ℤ) → ℂ} {s₀ h₀ : Q → Q → (Fin D → ℤ) → ℂ}

omit [∀ i, NeZero (P i)] in
/-- The limiting function is summable. -/
theorem IsKernelLimit.summable (hs : IsKernelLimit l P s s₀) (hP : Tendsto P l atTop) (r q : Q) :
    Summable (s₀ r q) := by
  obtain ⟨C, -, hC⟩ := hs.decay
  exact Summable.of_norm_bounded
    ((summable_exp_neg_intNorm (by norm_num : (0 : ℝ) < 1 / 8)).mul_left C)
    (norm_le_of_tendsto_decay hP (fun i ↦ hC i r q) (hs.limit r q))

/-- The matrix of the Fourier sums on the torus of period `P` at a real momentum. -/
def torusSeries (P : ℕ) [NeZero P] (s : Q → Q → (Fin D → ℤ) → ℂ) (k : Fin D → ℝ) :
    Matrix Q Q ℂ := Matrix.of fun i j ↦ torusSum (P := P) (s i j) fun μ ↦ k μ

/-- The Fourier sums on the tori converge to the Fourier series of the limit along converging
momenta. -/
theorem IsKernelLimit.tendsto (hs : IsKernelLimit l P s s₀) (hP : Tendsto P l atTop)
    {t : UnitAddTorus (Fin D)} {k : I → Fin D → ℝ} (hk : Tendsto k l (𝓝 (physicalMomentum t))) :
    Tendsto (fun i ↦ torusSeries (P i) (s i) (k i)) l (𝓝 (BlochSpace.series s₀ t)) := by
  obtain ⟨C, hC, hd⟩ := hs.decay
  rw [series_eq_latticeSum]
  refine tendsto_pi_nhds.2 fun r ↦ tendsto_pi_nhds.2 fun q ↦ ?_
  have hc := differentiableOn_latticeSum hC
    (norm_le_of_tendsto_decay hP (fun i ↦ hd i r q) (hs.limit r q))
  have he : Continuous fun (u : Fin D → ℝ) (μ : Fin D) ↦ (u μ : ℂ) := by fun_prop
  have ht := (hc.continuousOn.comp_continuous he ofReal_mem_momentumStrip).tendsto
    (physicalMomentum t)
  have h₁ : Tendsto (fun i ↦ torusSeries (P i) (s i) (k i) r q -
      latticeSum (s₀ r q) (fun μ ↦ k i μ)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [eventually_norm_torusSum_sub_le hP (fun i ↦ hd i r q)
      (hs.limit r q) (half_pos hε)] with i hi
    rw [dist_zero_right]
    exact (hi _ (ofReal_mem_momentumStrip (k i)).le).trans_lt (half_lt_self hε)
  simpa only [Matrix.of_apply, Function.comp_def, sub_add_cancel, zero_add] using
    h₁.add (ht.comp hk)

variable [Fintype Q] [DecidableEq Q]

/-- **The Gram equation at every real momentum.** Let `s i → s₀` and `h i → h₀` in the sense of
`IsKernelLimit`, and let `ŝ_i(k)` be invertible at every real `k`. If `N_i(k)` solves
`ŝ_i(k) N_i(k) = ĥ_i(k)` at the torus momenta and differs from a continuous `F` by an error that
tends to zero uniformly, then `ŝ₀(k) F(k) = ĥ₀(k)` at every real momentum. -/
theorem series_mul_eq_of_torus (hP : Tendsto P l atTop) (hs : IsKernelLimit l P s s₀)
    (hh : IsKernelLimit l P h h₀) {F : (Fin D → ℝ) → Matrix Q Q ℂ} (hF : Continuous F)
    (hu : ∀ i k, IsUnit (torusSeries (P i) (s i) k).det)
    (he : ∀ ε > 0, ∀ᶠ i in l, ∀ k : Fin D → ℝ, IsTorusMomentum (P i) (fun μ ↦ k μ) →
      ∃ N : Matrix Q Q ℂ, torusSeries (P i) (s i) k * N = torusSeries (P i) (h i) k ∧
        ∀ r q, ‖(N - F k) r q‖ ≤ ε) (t : UnitAddTorus (Fin D)) :
    BlochSpace.series s₀ t * F (physicalMomentum t) = BlochSpace.series h₀ t := by
  obtain ⟨k, hgrid, hk⟩ := exists_tendsto_isTorusMomentum hP (physicalMomentum t)
  let S := fun i ↦ torusSeries (P i) (s i) (k i)
  let Y := fun i ↦ torusSeries (P i) (h i) (k i)
  let N := fun i ↦ (S i)⁻¹ * Y i
  have hN (i) : S i * N i = Y i := by
    unfold N
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu i _), one_mul]
  have h₁ : Tendsto (fun i ↦ N i - F (k i)) l (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun r ↦ tendsto_pi_nhds.2 fun q ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [he (ε / 2) (half_pos hε)] with i hi
    obtain ⟨A, hA, ha⟩ := hi _ (hgrid i)
    have heq : N i = A :=
      ((Matrix.isUnit_iff_isUnit_det _).2 (hu i (k i))).mul_left_cancel ((hN i).trans hA.symm)
    rw [heq, Matrix.zero_apply, dist_zero_right]
    exact (ha r q).trans_lt (half_lt_self hε)
  have h₂ : Tendsto N l (𝓝 (F (physicalMomentum t))) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      h₁.add ((hF.tendsto _).comp hk)
  exact tendsto_nhds_unique (((hs.tendsto hP hk).mul h₂).congr hN) (hh.tendsto hP hk)

end LGT

end
