/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.DuhamelStep
import QICLean.ManyBody.Hamiltonian.GaussianFilterTruncation

/-!
# A generator of transport with a finite time cutoff

The first variation of the filtered relative evolution is an average of
the primitive of a Heisenberg evolution. Truncating the primitive at time
`T` gives a generator that is linear in the perturbation. Each summand
can use its own local Hamiltonian. This is the finite-step counterpart of
the generator in Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, (2.5) and Proposition 2.4.
-/

open Matrix ManyBody MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {n ι : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {s T : ℝ}

/-- Integrate a curve up to time `t`, clipped to the interval `[-T,T]`. -/
def clippedIntegral (T : ℝ) (F : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ∫ u in (0 : ℝ)..(min T (max (-T) t)), F u

/-- Average the clipped primitive with a spectral filter. -/
def transportAverage (p : ℕ) (s T : ℝ) (F : ℝ → Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, spectralKernel p s t • clippedIntegral T F t

variable {F : ℝ → Matrix n n ℂ} {M : ℝ}

theorem continuous_clippedIntegral (hF : Continuous F) (T : ℝ) :
    Continuous (clippedIntegral T F) := by
  exact (intervalIntegral.continuous_primitive (fun a b ↦ hF.intervalIntegrable a b) 0).comp
    (continuous_const.min (continuous_const.max continuous_id))

theorem clippedIntegral_of_le {t : ℝ} (ht : |t| ≤ T) :
    clippedIntegral T F t = ∫ u in (0 : ℝ)..t, F u := by
  rw [clippedIntegral, max_eq_right (abs_le.mp ht).1, min_eq_right (abs_le.mp ht).2]

theorem norm_clippedIntegral_le (hT : 0 ≤ T) (hM : 0 ≤ M) (hF : ∀ t, ‖F t‖ ≤ M)
    (t : ℝ) : ‖clippedIntegral T F t‖ ≤ M * T := by
  unfold clippedIntegral
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ hF t)).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),
    min_le_left _ _⟩) hM

theorem integrable_transportAverage (hp : 1 ≤ p) (hs : 0 < s) (hT : 0 ≤ T)
    (hF : Continuous F) (hM : 0 ≤ M) (hf : ∀ t, ‖F t‖ ≤ M) :
    Integrable fun t ↦ spectralKernel p s t • clippedIntegral T F t := by
  refine ((integrable_spectralKernel hp hs).abs.mul_const (M * T)).mono'
    ((continuous_spectralKernel hp hs).smul (continuous_clippedIntegral hF T)).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_clippedIntegral_le hT hM hf t) (abs_nonneg _)

theorem norm_transportAverage_le (hp : 1 ≤ p) (hs : 0 < s) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hf : ∀ t, ‖F t‖ ≤ M) :
    ‖transportAverage p s T F‖ ≤ filterL1 p s * (M * T) := by
  rw [transportAverage, filterL1, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_spectralKernel hp hs).abs.mul_const (M * T))
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_clippedIntegral_le hT hM hf t) (abs_nonneg _)

private theorem integral_mem_realSpace {μ : Measure ℝ} (W : Submodule ℝ (Matrix n n ℂ))
    (hf : ∀ t, F t ∈ W) : (∫ t, F t ∂μ) ∈ W := by
  by_cases h : Integrable F μ
  · have : IsClosed (W : Set (Matrix n n ℂ)) := W.isClosed_of_finiteDimensional
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQL (∫ t, F t ∂μ) = 0
    rw [← W.mkQL.integral_comp_comm h]
    simp only [Submodule.mkQL_apply, Submodule.mkQ_apply, fun t ↦
      (Submodule.Quotient.mk_eq_zero W).mpr (hf t), integral_zero]
  · rw [integral_undef h]
    exact zero_mem _

/-- Real linear constraints, in particular support and Hermiticity,
pass to the generator. -/
theorem transportAverage_mem (W : Submodule ℝ (Matrix n n ℂ)) (hf : ∀ t, F t ∈ W) :
    transportAverage p s T F ∈ W := by
  apply integral_mem_realSpace
  intro t
  apply W.smul_mem
  unfold clippedIntegral intervalIntegral
  exact W.sub_mem (integral_mem_realSpace W hf) (integral_mem_realSpace W hf)

theorem transportAverage_sum [Fintype ι] (hp : 1 ≤ p) (hs : 0 < s) (hT : 0 ≤ T)
    {f : ι → ℝ → Matrix n n ℂ} (hc : ∀ i, Continuous (f i))
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hf : ∀ i t, ‖f i t‖ ≤ m i) :
    transportAverage p s T (fun t ↦ ∑ i, f i t) = ∑ i, transportAverage p s T (f i) := by
  have he (t : ℝ) :
      clippedIntegral T (fun u ↦ ∑ i, f i u) t = ∑ i, clippedIntegral T (f i) t := by
    exact intervalIntegral.integral_finsetSum (fun i _ ↦ (hc i).intervalIntegrable _ _)
  simp only [transportAverage, he, Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ ↦ integrable_transportAverage hp hs hT (hc i) (hm i) (hf i))

/-- The contribution of one local perturbation to the generator. -/
def transportTerm (p : ℕ) (s T : ℝ) (K B : Matrix n n ℂ) : Matrix n n ℂ :=
  transportAverage p s T (fun t ↦ heisenbergEvolution K t B)

theorem isHermitian_transportTerm {K B : Matrix n n ℂ}
    (hK : K.IsHermitian) (hB : B.IsHermitian) :
    (transportTerm p s T K B).IsHermitian := by
  refine transportAverage_mem (selfAdjoint.submodule ℝ (Matrix n n ℂ)) (fun t ↦ ?_)
  change (heisenbergEvolution K t B)ᴴ = _
  rw [heisenbergEvolution, conjTranspose_mul, conjTranspose_mul,
    hermitianUnitaryPath_conjTranspose hK, hermitianUnitaryPath_conjTranspose hK,
    neg_neg, hB.eq, mul_assoc]

theorem norm_transportTerm_le (hp : 1 ≤ p) (hs : 0 < s) (hT : 0 ≤ T)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) (B : Matrix n n ℂ) :
    ‖transportTerm p s T K B‖ ≤ filterL1 p s * (‖B‖ * T) :=
  norm_transportAverage_le hp hs hT (norm_nonneg B) (fun t ↦ (norm_heisenbergEvolution hK t B).le)

theorem transportTerm_mem_supportedOperators {V : Type*} [Fintype V] [DecidableEq V]
    {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] {X : Finset V}
    {K B : Matrix (Config σ) (Config σ) ℂ}
    (hK : K ∈ supportedOperators σ X) (hB : B ∈ supportedOperators σ X) :
    transportTerm p s T K B ∈ supportedOperators σ X :=
  transportAverage_mem ((supportedOperators σ X).toSubalgebra.toSubmodule.restrictScalars ℝ)
    (hermitianUnitaryPath_conj_mem_supportedOperators hK hB)

end LGT
