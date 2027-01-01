/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LevelWeights
import LGTLean.Net.MomentumShift
import LGTLean.Reduction.BlochLevels
import LGTLean.Reduction.OneParticleBand
import QICLean.Analysis.FunctionalCalculus.SpectralQuadraticForm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Resolving a wave packet into its energy levels

Use the Hermitian matrix of the orthonormal representation, and
order its eigenvalues by the spectrum of the given Bloch matrix.
The squared projections onto each energy space are measurable
up to a null set, even where the multiplicity changes. Each copy of a repeated
level gets an equal share.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

private def basisWeights (B : Matrix Q Q ℂ) (v : Q → ℂ) (i : Fin (Fintype.card Q)) : ℝ := by
  classical
  exact if h : B.IsHermitian then
    h.spectralWeight v (Fintype.equivOfCardEq (Fintype.card_fin _) i) else 0

private theorem sum_basisWeights {B : Matrix Q Q ℂ} (hB : B.IsHermitian) (v : Q → ℂ)
    (n : ℕ) :
    ∑ i, (basisWeights B v i : ℂ) * (hB.eigenvalues₀ i : ℂ) ^ n =
      star v ⬝ᵥ (B ^ n *ᵥ v) := by
  classical
  let U : Matrix Q Q ℂ := hB.eigenvectorUnitary
  let w := Uᴴ *ᵥ v
  have he : star v ᵥ* U = star w := by
    rw [show w = Uᴴ *ᵥ v from rfl, star_mulVec, conjTranspose_conjTranspose]
  have hp : B ^ n = U * diagonal (fun i ↦ (hB.eigenvalues i : ℂ) ^ n) * Uᴴ := by
    calc
      _ = ((Unitary.conjStarAlgAut ℂ (Matrix Q Q ℂ)) hB.eigenvectorUnitary)
          ((diagonal (RCLike.ofReal ∘ hB.eigenvalues)) ^ n) := by
        rw [map_pow, ← hB.spectral_theorem]
      _ = _ := by rw [diagonal_pow]; rfl
  rw [hp, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, he]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  refine Eq.trans ?_ (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)) _)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [basisWeights, dite_eq_left hB, IsHermitian.eigenvalues, Equiv.symm_apply_apply,
    IsHermitian.spectralWeight, Complex.normSq_eq_conj_mul_self, Complex.star_def, U, w]
  ring

/-- Weight at a level at a given momentum, normalized by multiplicity. -/
def packetWeight (E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ) (x : R.space)
    (t : UnitAddTorus (Fin D)) (i : Fin (Fintype.card Q)) : ℝ :=
  levelWeight (E (physicalMomentum t)) (basisWeights (R.matrix t) (R.fourier x t).ofLp) i

theorem packetWeight_nonneg (x : R.space) (t : UnitAddTorus (Fin D)) (i) :
    0 ≤ R.packetWeight E x t i := by
  apply levelWeight_nonneg
  intro j
  unfold basisWeights
  split
  · exact IsHermitian.spectralWeight_nonneg _ _ _
  exact le_rfl

theorem matrix_energy_pow (x : R.space) (n : ℕ) : ∀ᵐ t ∂momentumMeasure D,
    (R.fourier ((R.energy ^ n) x) t).ofLp = R.matrix t ^ n *ᵥ (R.fourier x t).ofLp := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    filter_upwards [ih, R.multiply ((R.energy ^ n) x)] with t ht he
    rw [he, ht, mulVec_mulVec, pow_succ']

private theorem basisWeights_moment (hE : IsOrderedBlochSpectrum A E) (x : R.space) (n : ℕ) :
    ∀ᵐ t ∂momentumMeasure D,
      ∑ i, (basisWeights (R.matrix t) (R.fourier x t).ofLp i : ℂ) *
        (E (physicalMomentum t) i : ℂ) ^ n =
          ⟪R.fourier x t, R.fourier ((R.energy ^ n) x) t⟫_ℂ := by
  filter_upwards [R.matrix_energy_pow x n, R.similar, R.hermitian] with t hp hs ht
  have hc : (R.matrix t).charpoly = (A (physicalMomentum t)).charpoly := by
    rw [← charpoly_inv_mul_mul (N := R.matrix t) hs.1, Matrix.mul_assoc, hs.2,
      ← Matrix.mul_assoc, nonsing_inv_mul _ hs.1, one_mul]
    rfl
  rw [hE.eq_eigenvalues₀ ht hc, sum_basisWeights, EuclideanSpace.inner_eq_star_dotProduct, hp,
    dotProduct_comm]

/-- Every energy moment in momentum space is a weighted sum over the ordered levels. -/
theorem packetWeight_moment (hE : IsOrderedBlochSpectrum A E) (x : R.space) (n : ℕ) :
    ∀ᵐ t ∂momentumMeasure D, ∑ i, (R.packetWeight E x t i : ℂ) *
      (E (physicalMomentum t) i : ℂ) ^ n =
        ⟪R.fourier x t, R.fourier ((R.energy ^ n) x) t⟫_ℂ := by
  filter_upwards [R.basisWeights_moment hE x n] with t ht
  exact (sum_levelWeight _ _ (fun u ↦ (u : ℂ) ^ n)).trans ht

theorem aemeasurable_packetWeight (hE : IsOrderedBlochSpectrum A E) (x : R.space) (i) :
    AEMeasurable (fun t ↦ R.packetWeight E x t i) (momentumMeasure D) := by
  apply aemeasurable_levelWeight (E := E ∘ physicalMomentum) (w := fun t ↦
    basisWeights (R.matrix t) (R.fourier x t).ofLp)
  · exact fun j ↦ ((continuous_apply j).comp hE.continuous).measurable.comp
      measurable_physicalMomentum
  intro n _
  have hm := (Lp.stronglyMeasurable (R.fourier x)).measurable.inner (𝕜 := ℂ)
    (Lp.stronglyMeasurable (R.fourier ((R.energy ^ n) x))).measurable
  refine (Complex.continuous_re.measurable.comp hm).aemeasurable.congr ?_
  filter_upwards [R.basisWeights_moment hE x n] with t ht
  simp only [Function.comp_apply, ← ht, Complex.re_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem sum_packetWeight (hE : IsOrderedBlochSpectrum A E) (x : R.space) :
    ∀ᵐ t ∂momentumMeasure D, ∑ i, R.packetWeight E x t i = ‖R.fourier x t‖ ^ 2 := by
  filter_upwards [R.packetWeight_moment hE x 0] with t ht
  simp only [pow_zero, mul_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_pow]
  exact ht

/-- The state in the reference cell in the orthonormal band coordinates.
These states need not be the original projected local excitations. -/
def cellPacket (q : Q) : R.space :=
  R.fourier.symm (BlochSpace.wave (0, q))

theorem norm_cellPacket (q : Q) : ‖R.cellPacket q‖ = 1 := by
  rw [cellPacket, LinearIsometryEquiv.norm_map]
  exact BlochSpace.orthonormal_wave.norm_eq_one _

private theorem sum_basisWeights_single {B : Matrix Q Q ℂ} (hB : B.IsHermitian)
    (j : Fin (Fintype.card Q)) : ∑ q, basisWeights B (Pi.single q 1) j = 1 := by
  let i := Fintype.equivOfCardEq (Fintype.card_fin _) j
  let U : Matrix Q Q ℂ := hB.eigenvectorUnitary
  have he : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.prop
  have hi := congrArg (fun M ↦ M i i) he
  simp only [Matrix.mul_apply, one_apply_eq] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  refine Eq.trans ?_ hi
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [basisWeights, dite_eq_left hB, IsHermitian.spectralWeight, mulVec_single_one,
    col_apply, Complex.normSq_eq_conj_mul_self, i, U, conjTranspose_apply, Complex.star_def,
    starRingEnd_self_apply]
  exact mul_comm _ _

/-- At each level the sum of the weights over one orthonormal cell
is one, including for repeated indices. -/
theorem sum_cellPacket_weight (i : Fin (Fintype.card Q)) :
    ∀ᵐ t ∂momentumMeasure D, ∑ q, R.packetWeight E (R.cellPacket q) t i = 1 := by
  filter_upwards [R.hermitian,
    ae_all_iff.2 (fun q : Q ↦ BlochSpace.wave_ae (D := D) (0, q))] with t ht he
  have hv (q) : (R.fourier (R.cellPacket q) t).ofLp = Pi.single q (1 : ℂ) := by
    simp [cellPacket, he, mFourier_zero, EuclideanSpace.single]
  let L := E (physicalMomentum t)
  let d := ∑ j, if L j = L i then (1 : ℝ) else 0
  have hd : 0 < d := Finset.sum_pos' (fun j _ ↦ by split <;> simp)
    ⟨i, Finset.mem_univ _, by simp⟩
  simp only [packetWeight, levelWeight, hv]
  rw [← Finset.sum_div, Finset.sum_comm, div_eq_iff hd.ne', one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : E (physicalMomentum t) j = E (physicalMomentum t) i
  · simp only [L, hj, ↓reduceIte]
    exact sum_basisWeights_single ht j
  simp [L, hj]

end LGT.OneParticleBand
