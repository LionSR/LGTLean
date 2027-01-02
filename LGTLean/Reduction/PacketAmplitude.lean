/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketMeasure
import LGTLean.Reduction.BandEvolution
import LGTLean.Net.ReturnAmplitude

/-!
# The return amplitude of a packet as a Fourier transform

Let `H t = e^{-ith}` be a unitary group on a Hilbert space `K`, and
`R : LGT.OneParticleBand H M s e δ γ c C F` an isolated spectral subspace `R.space` of `h` in the
sector `M ⊆ K` (`LGTLean/Reduction/OneParticleBand.lean`). The unitary `R.fourier` maps `R.space`
onto `L²(𝕋^D; ℂ^Q)`, where `h` is multiplication by a Hermitian matrix `R.matrix t`, similar to
`F t` for almost every `t`. A packet is a vector of `R.space`. Here `F = A ∘ physicalMomentum`, with
`t ∈ 𝕋^D` read as a momentum in `[0, 2π)^D`, and `IsOrderedBlochSpectrum A E` says that the
continuous functions `E k 0 ≥ E k 1 ≥ …` list the eigenvalues of `A k` with their multiplicities.

Let `μ = R.packetMeasure E x` be the energy distribution of a packet `x`
(`LGTLean/Reduction/PacketMeasure.lean`). This file proves `⟪x, H u x⟫ = ∫ e^{-iuz} dμ(z)` for every
real `u`. At almost every momentum the scalar product of the Fourier transforms of `x` and `H u x`
is `∑_i w_i e^{-iu E_i}`, where `w_i` is the weight of `x` at the level `i`.

## Main results

* `LGT.OneParticleBand.packetWeight_evolve`, `LGT.OneParticleBand.charFun_packetMeasure`.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.OneParticleBand

private theorem ae_inner_of_hasSum {T V : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {f : ℕ → Lp V 2 μ} {F : Lp V 2 μ}
    {v : T → V} {g : T → ℕ → ℂ} {G : T → ℂ} (hf : HasSum f F)
    (hg : ∀ t, HasSum (g t) (G t)) (he : ∀ n, ∀ᵐ t ∂μ, ⟪v t, f n t⟫_ℂ = g t n) :
    ∀ᵐ t ∂μ, ⟪v t, F t⟫_ℂ = G t := by
  obtain ⟨σ, hσ, h⟩ := (tendstoInMeasure_of_tendsto_Lp hf.tendsto_sum_nat).exists_seq_tendsto_ae
  have hs := ae_all_iff.2 fun n ↦ Lp.coeFn_finsetSum (Finset.range n) f
  filter_upwards [h, hs, ae_all_iff.2 he] with t ht hsum heq
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) ht)
    (((hg t).tendsto_sum_nat.comp hσ.tendsto_atTop).congr fun n ↦ ?_)
  simp only [Function.comp_apply, hsum, Finset.sum_apply, inner_sum, heq]

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ} [CompleteSpace K]

/-- For fixed `u` and almost every momentum `t`, the scalar product of the Fourier transforms of `x`
and of its evolution is `∑_i w_i(t) e^{-iu E_i}`, with the weights
`w_i(t) = R.packetWeight E x t i`. -/
theorem packetWeight_evolve (hE : IsOrderedBlochSpectrum A E) (x : R.space) (u : ℝ) :
    ∀ᵐ t ∂momentumMeasure D, ⟪R.fourier x t, R.fourier (R.evolve u x) t⟫_ℂ =
      ∑ i, (R.packetWeight E x t i : ℂ) *
        Complex.exp (-Complex.I * u * E (physicalMomentum t) i) := by
  have : CompleteSpace R.space := R.frame.isolated.closed.completeSpace_coe
  let z := -Complex.I * u
  let V := R.fourier.toLinearIsometry.toContinuousLinearMap
  have h := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • R.energy)).mapL
    (ContinuousLinearMap.apply ℂ R.space x)).mapL V
  have h' (t : UnitAddTorus (Fin D)) (i) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z * E (physicalMomentum t) i)).mul_left
      (R.packetWeight E x t i : ℂ)
  simp only [← Complex.exp_eq_exp_ℂ] at h'
  refine ae_inner_of_hasSum (v := fun t ↦ R.fourier x t) h
    (fun t ↦ hasSum_sum (s := Finset.univ) (fun i _ ↦ h' t i)) fun n ↦ ?_
  let a := (n.factorial : ℂ)⁻¹
  change ∀ᵐ t ∂momentumMeasure D,
    ⟪R.fourier x t, V (a • ((z • R.energy) ^ n) x) t⟫_ℂ =
      ∑ i, (R.packetWeight E x t i : ℂ) * (a * (z * E (physicalMomentum t) i) ^ n)
  rw [smul_pow, smul_apply, smul_smul, map_smul]
  filter_upwards [Lp.coeFn_smul (a * z ^ n) (V ((R.energy ^ n) x)),
    R.packetWeight_moment hE x n] with t ht hp
  rw [ht, Pi.smul_apply, inner_smul_right]
  change _ * ⟪R.fourier x t, R.fourier ((R.energy ^ n) x) t⟫_ℂ = _
  rw [← hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring

/-- **The return amplitude.** `⟪x, H u x⟫ = ∫ e^{-iuz} dμ(z)` for the energy distribution `μ` of
`x`. -/
theorem charFun_packetMeasure (hE : IsOrderedBlochSpectrum A E) (x : R.space) (u : ℝ) :
    charFun (R.packetMeasure E x) (-u) = ⟪(x : K), H u x⟫_ℂ := by
  rw [← R.evolve_eq, charFun_apply_real]
  have hc : Continuous (fun v : ℝ ↦ Complex.exp (((-u : ℝ) : ℂ) * v * Complex.I)) := by
    fun_prop
  change _ = ⟪x, R.evolve u x⟫_ℂ
  rw [R.integral_packetMeasure hE x hc.measurable (R.integrable_packetMeasure hE x hc),
    ← R.fourier.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [R.packetWeight_evolve hE x u] with t ht
  rw [ht]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_neg, show -(u : ℂ) * E (physicalMomentum t) i * Complex.I =
    -Complex.I * u * E (physicalMomentum t) i by ring]

end LGT.OneParticleBand
