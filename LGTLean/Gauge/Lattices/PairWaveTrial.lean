/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.WaveVariance
import LGTLean.Net.GramTrial

/-!
# A variational band edge from a single direction vector

For the matrix P of unsigned pair amplitudes the right trial vector
is the vector of endpoint amplitudes u. Its image P u gives a trial
wave on the planes. The excess of the trial quotient over the lower
bound is of second order in the lattice Laplacian.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D : ℕ}

theorem waveDeficit_two (k : Fin 2 → ℝ) (v : PairIndex (Fin 2) → ℂ) :
    waveDeficit k v = laplaceWave k * normSqSum v := by
  let q : PairIndex (Fin 2) := ⟨(0, 1), by decide⟩
  have hq : (univ : Finset (PairIndex (Fin 2))) = {q} := by decide
  have h := normSqSum_plusWave k
  simp only [normSqSum, Fin.sum_univ_two, Nat.cast_ofNat] at h
  simp [waveDeficit, normSqSum, hq, mulVec, dotProduct, pairFactor, Fin.sum_univ_two,
    mul_pow, q]
  linarith [congrArg (fun x ↦ x * ‖v q‖ ^ 2) h]

private theorem trial_identity (hD : 2 ≤ D) (hD' : D ≠ 2) (k : Fin D → ℝ) :
    (8 * (D - 1 : ℝ) - (waveSlope D * laplaceWave k + wavePenalty k)) *
      normSqSum (plusWave k) ≤
    normSqSum (pairFactor 1 (plusWave k) *ᵥ plusWave k) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  rcases (normSqSum_nonneg (plusWave k)).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact normSqSum_nonneg _
  rw [normSqSum_plusWave] at he
  rw [pairFactor_normSqSum, normSqSum_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    normSqSum_plusWave_sq (by omega), normSqSum_plusWave, waveSlope, wavePenalty, ite_eq_right hD']
  rw [sub_mul, add_mul, div_mul_cancel₀ _ he.ne']
  apply le_of_eq
  field_simp
  ring

/-- **The matching upper bound**, via one trial on the smaller space.
No choice of phases for square roots of the amplitudes is needed. -/
theorem exists_waveDeficit_le (hD : 2 ≤ D) (k : Fin D → ℝ) :
    ∃ v : PairIndex (Fin D) → ℂ, v ≠ 0 ∧
      waveDeficit k v ≤ (waveSlope D * laplaceWave k + wavePenalty k) * normSqSum v := by
  let q : PairIndex (Fin D) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr zero_lt_one⟩
  have : Nonempty (PairIndex (Fin D)) := ⟨q⟩
  by_cases hD' : D = 2
  · subst D
    refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h q), ?_⟩
    rw [waveDeficit_two, wavePenalty_two, waveSlope]
    norm_num
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hpos (hc : 0 < 8 * (D - 1 : ℝ) - (waveSlope D * laplaceWave k + wavePenalty k)) :
      0 < normSqSum (plusWave k) := by
    rw [normSqSum_plusWave]
    refine sub_pos.mpr ((laplaceWave_le k).lt_of_ne fun he ↦ ?_)
    have hs : waveSlope D * (4 * D) = 8 * (D - 1 : ℝ) := by
      rw [waveSlope]
      field_simp
      ring
    rw [he, hs] at hc
    linarith [wavePenalty_nonneg k]
  obtain ⟨v, hv, h⟩ := exists_adjoint_trial _ _ hpos (trial_identity hD hD' k)
  exact ⟨v, hv, by unfold waveDeficit; linarith⟩

theorem waveSlope_add_penalty_le (hD : 2 ≤ D) (k : Fin D → ℝ) :
    waveSlope D * laplaceWave k + wavePenalty k ≤ 2 * laplaceWave k := by
  rw [waveSlope, sub_mul, div_mul_eq_mul_div]
  linarith [wavePenalty_linear (by omega : 0 < D) k]

end LGT

end
