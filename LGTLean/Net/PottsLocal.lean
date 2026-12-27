/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LevelBlocks
import LGTLean.Net.PottsLevels
import LGTLean.Net.PottsSlit
import LGTLean.Net.SimpleTopEigenvalue

/-!
# The lowest states of the Potts model with different twists look alike locally

The quantum Potts model of a finite abelian group on the torus `(ℤ/M)^d` with the twists `γ`, where
the random clusters decay exponentially (`LGT.SpaceTime.HasDecay`), and its lowest states `v_γ`, the
eigenvectors of `LGT.SpaceTime.pottsMatrix` for the largest eigenvalue.

* `LGT.SpaceTime.HasDecay.exists_local`: **the means in `v_γ` of the operators that multiply with a
  function `F` of the spins, `0 ≤ F ≤ 1`, and then multiply the spins by any `t`, do not depend on
  `γ`, up to `e^{-c' M}`**, if `F` depends only on the spins away from the seam
  (`LGT.SpaceTime.IsBulk`): no coordinate is in the `M/8 + 1` first or the `M/8` last rows. The
  bound is uniform in `F` and `t`.

*Proof.* The mean of an operator of norm one in the state `e^{M X_γ}` is that in `v_γ` up to the
weight of the other levels, and the traces with these operators are compared in
`LGT.SpaceTime.HasDecay.abs_trace_shiftOperator_sub_le`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Matrix LGT.PottsTrace
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace Matrix.IsHermitian

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {A : Matrix Y Y ℝ} (hA : A.IsHermitian)

/-- The mean of a matrix in an eigenvector as a double sum. -/
theorem element_self_eq (O : Matrix Y Y ℝ) (i : Y) : hA.element O i i =
    ∑ s, ∑ s', hA.eigenfunction i s * O s s' * hA.eigenfunction i s' := by
  simp only [element, mulVec, dotProduct, mul_sum, mul_assoc]

/-- The trace in the eigenbasis. -/
theorem trace_mul_exp_smul (O : Matrix Y Y ℝ) (k : ℝ) : (O * NormedSpace.exp (k • A)).trace =
    ∑ i, Real.exp (k * hA.eigenvalues i) * hA.element O i i := by
  have h1 : ∀ s s', NormedSpace.exp (k • A) s s' =
      ∑ i, Real.exp (k * hA.eigenvalues i) * (hA.eigenfunction i s * hA.eigenfunction i s') :=
    fun s s' ↦ by
      rw [hA.exp_smul_eq_conj, Matrix.mul_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_diagonal, star_apply, star_trivial]
      change hA.eigenfunction i s * _ * hA.eigenfunction i s' = _
      ring
  simp only [trace, diag_apply, Matrix.mul_apply, h1, element_self_eq, mul_sum]
  calc _ = ∑ s, ∑ i, ∑ s', O s s' * (Real.exp (k * hA.eigenvalues i) *
        (hA.eigenfunction i s' * hA.eigenfunction i s)) := sum_congr rfl fun s _ ↦ sum_comm
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun s' _ ↦ by ring

/-- **The mean in the state `e^{kA}` and in the top eigenvector.** -/
theorem abs_trace_div_sub_element_le {O : Matrix Y Y ℝ} (hO : ∀ i, |hA.element O i i| ≤ 1)
    (k : ℝ) (i₀ : Y) :
    |(O * NormedSpace.exp (k • A)).trace / (NormedSpace.exp (k • A)).trace - hA.element O i₀ i₀| ≤
      2 * ∑ i ∈ univ.erase i₀, Real.exp (k * (hA.eigenvalues i - hA.eigenvalues i₀)) := by
  set x : Y → ℝ := fun i ↦ Real.exp (k * (hA.eigenvalues i - hA.eigenvalues i₀)) with hx
  have hx0 : ∀ i, 0 < x i := fun i ↦ Real.exp_pos _
  have hxi : x i₀ = 1 := by simp [hx]
  set e := Real.exp (k * hA.eigenvalues i₀) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : ∀ i, Real.exp (k * hA.eigenvalues i) = e * x i := fun i ↦ by
    rw [he, hx, ← Real.exp_add]
    congr 1
    ring
  have h2 : (O * NormedSpace.exp (k • A)).trace = e * ∑ i, x i * hA.element O i i := by
    rw [hA.trace_mul_exp_smul, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [h1]; ring
  have h3 : (NormedSpace.exp (k • A)).trace = e * ∑ i, x i := by
    rw [hA.trace_exp_smul, mul_sum]
    exact sum_congr rfl fun i _ ↦ h1 i
  have hS : 0 < ∑ i, x i := sum_pos (fun i _ ↦ hx0 i) ⟨i₀, mem_univ _⟩
  have hS1 : 1 ≤ ∑ i, x i := hxi ▸ single_le_sum (fun i _ ↦ (hx0 i).le) (mem_univ i₀)
  rw [h2, h3, mul_div_mul_left _ _ he0.ne', div_sub' hS.ne', abs_div, abs_of_pos hS,
    div_le_iff₀ hS]
  have h4 : ∑ i, x i * hA.element O i i - (∑ i, x i) * hA.element O i₀ i₀ =
      ∑ i ∈ univ.erase i₀, x i * (hA.element O i i - hA.element O i₀ i₀) := by
    rw [sum_mul, ← sum_sub_distrib, ← add_sum_erase univ _ (mem_univ i₀), sub_self, zero_add]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h4]
  have h5 : |∑ i ∈ univ.erase i₀, x i * (hA.element O i i - hA.element O i₀ i₀)| ≤
      2 * ∑ i ∈ univ.erase i₀, x i := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_pos (hx0 i), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hx0 i).le
    have h6 := abs_le.1 (hO i)
    have h7 := abs_le.1 (hO i₀)
    rw [abs_le]
    constructor <;> linarith
  exact h5.trans (le_mul_of_one_le_right
    (mul_nonneg two_pos.le (sum_nonneg fun i _ ↦ (hx0 i).le)) hS1)

end Matrix.IsHermitian

namespace LGT.PottsTrace

variable {X K : Type*} [Fintype X] [DecidableEq X] [CommGroup K] [Fintype K] [DecidableEq K]

/-- The mean of the operator in an eigenvector. -/
theorem element_shiftOperator {A : Matrix (X → K) (X → K) ℝ} (hA : A.IsHermitian)
    (F : (X → K) → ℝ) (t : X → K) (i : X → K) : hA.element (shiftOperator F t) i i =
      ∑ s, F s * (hA.eigenfunction i (s * t) * hA.eigenfunction i s) := by
  rw [Matrix.IsHermitian.element_self_eq, sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [shiftOperator, of_apply]
  rw [sum_eq_single (s * t) (fun s' _ hs ↦ by rw [ite_eq_right hs, mul_zero, zero_mul])
    fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl]
  ring

/-- The operators have norm at most one if `0 ≤ F ≤ 1`. -/
theorem abs_element_shiftOperator_le {A : Matrix (X → K) (X → K) ℝ} (hA : A.IsHermitian)
    {F : (X → K) → ℝ} (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1) (t : X → K) (i : X → K) :
    |hA.element (shiftOperator F t) i i| ≤ 1 := by
  set v := hA.eigenfunction i with hv
  have hv1 : ∑ s, v s ^ 2 = 1 := by
    have := hA.sum_eigenfunction_mul i i
    rw [ite_eq_left rfl] at this
    rw [← this]
    exact sum_congr rfl fun s _ ↦ sq _
  have h3 : ∑ s, v (s * t) ^ 2 = 1 :=
    (Fintype.sum_equiv (Equiv.mulRight t) _ (fun s ↦ v s ^ 2) fun _ ↦ rfl).trans hv1
  rw [element_shiftOperator]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∑ s, |F s * (v (s * t) * v s)| ≤ ∑ s, (v (s * t) ^ 2 + v s ^ 2) / 2 :=
    sum_le_sum fun s _ ↦ by
      rw [abs_mul, abs_of_nonneg (hF0 s)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hF1 s)).trans ?_
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v (s * t) + v s), sq_nonneg (v (s * t) - v s)]
  rw [← sum_div, sum_add_distrib, h3, hv1] at h4
  linarith

end LGT.PottsTrace

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {d : ℕ} {α β c : ℝ}

/-- No coordinate is in the `M/8 + 1` first or the `M/8` last rows. -/
def IsBulk {M : ℕ} (v : Fin d → ZMod M) : Prop :=
  ∀ i, M / 8 + 1 ≤ (v i).val ∧ (v i).val + (M / 8 + 1) ≤ M

/-- **The lowest states look alike locally.** For every twist one eigenvector is chosen as in
`LGT.SpaceTime.HasDecay.exists_levels`; its means are also those of the state `e^{M X_γ}`. -/
theorem HasDecay.exists_local (H : HasDecay K d α β c) (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) :
    ∃ Δ c' : ℝ, 0 < Δ ∧ 0 < c' ∧ ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∃ (E : ℝ) (i₀ : (Fin d → K) → (Fin d → ZMod M) → K), ∀ γ : Fin d → K,
        |(isHermitian_pottsMatrix (M := M) γ α β).eigenvalues (i₀ γ) - E| ≤ Real.exp (-(c' * M)) ∧
        (∀ i ≠ i₀ γ, (isHermitian_pottsMatrix (M := M) γ α β).eigenvalues i ≤ E - Δ) ∧
        (∀ (F : ((Fin d → ZMod M) → K) → ℝ) (t : (Fin d → ZMod M) → K), (∀ s, 0 ≤ F s) →
          (∀ s, F s ≤ 1) →
          |(shiftOperator F t * NormedSpace.exp ((M : ℝ) • pottsMatrix γ α β)).trace /
              (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) γ α β)).trace -
            (isHermitian_pottsMatrix (M := M) γ α β).element (shiftOperator F t) (i₀ γ) (i₀ γ)| ≤
              Real.exp (-(c' * M))) ∧
        ∀ (F : ((Fin d → ZMod M) → K) → ℝ) (t : (Fin d → ZMod M) → K), (∀ s, 0 ≤ F s) →
          (∀ s, F s ≤ 1) → (∀ s s', (∀ v, IsBulk v → s v = s' v) → F s = F s') →
          |(isHermitian_pottsMatrix (M := M) γ α β).element (shiftOperator F t) (i₀ γ) (i₀ γ) -
            (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β).element (shiftOperator F t)
              (i₀ 1) (i₀ 1)| ≤ Real.exp (-(c' * M)) := by
  obtain ⟨Δ, c₁, hΔ, hc₁, M₁, h⟩ := H.exists_levels hc hβ
  set b := min (c / 8) c₁ / 2 with hb
  have hm : 0 < min (c / 8) c₁ := lt_min (by positivity) hc₁
  have hb0 : 0 < b := by positivity
  have hb1 : b < c / 8 := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hb2 : b < c₁ := lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
  have e1 := eventually_mul_pow_le hb1 (8 * Real.exp β * Real.exp c) (d + 1)
  have e2 := eventually_mul_pow_le hb2 8 0
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨Δ, b, hΔ, hb0, max M₁ (max M₂ 8), fun M _ hM ↦ ?_⟩
  obtain ⟨E, hE⟩ := h M ((le_max_left _ _).trans hM) α ⟨hα, le_rfl⟩
  choose i₀ h1 h2 h3 using hE
  obtain ⟨h4, h5⟩ := hM₂ M ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  have hM8 : 8 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  simp only [pow_zero, mul_one] at h5
  have hexp := Real.exp_pos (-(c₁ * M))
  refine ⟨E, i₀, fun γ ↦ ⟨(h1 γ).trans (by linarith), h2 γ, fun F t hF0 hF1 ↦ ?_,
    fun F t hF0 hF1 hF ↦ ?_⟩⟩
  · refine ((isHermitian_pottsMatrix (M := M) γ α β).abs_trace_div_sub_element_le
      (fun i ↦ abs_element_shiftOperator_le _ hF0 hF1 t i) M (i₀ γ)).trans ?_
    have := h3 γ
    have a4 : Real.exp (-(0 * M : ℝ)) = 1 := by simp
    linarith
  -- the two sums of the clusters
  set Z : (Fin d → K) → ℝ := fun γ ↦
    (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) γ α β)).trace with hZ
  set P : (Fin d → K) → ℝ := fun γ ↦
    (shiftOperator F t * NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) γ α β)).trace with hP
  have hZ0 : ∀ γ, 0 < Z γ := fun γ ↦ trace_exp_pottsMatrix_pos γ α β M
  set ρ : ℝ := M ^ d * M * (Real.exp β * Real.exp (-(c * (M / 8 : ℕ)))) with hρ
  have h6 : ∀ γ, |P γ / Z γ - (isHermitian_pottsMatrix (M := M) γ α β).element
      (shiftOperator F t) (i₀ γ) (i₀ γ)| ≤ 2 * Real.exp (-(c₁ * M)) := fun γ ↦
    ((isHermitian_pottsMatrix (M := M) γ α β).abs_trace_div_sub_element_le
      (fun i ↦ abs_element_shiftOperator_le _ hF0 hF1 t i) M (i₀ γ)).trans
        (mul_le_mul_of_nonneg_left (h3 γ) two_pos.le)
  have h7 : |P γ - P 1| ≤ Z 1 * ρ := by
    classical
    exact H.abs_trace_shiftOperator_sub_le hα hβ γ (B := univ.filter IsBulk) hF0 hF1
      (fun s s' h ↦ hF s s' fun v hv ↦ h v (mem_filter.2 ⟨mem_univ v, hv⟩))
      (n := M / 8) (k := M) (by omega) (by omega) fun v hv ↦ (mem_filter.1 hv).2
  obtain ⟨h8, h9⟩ := H.trace_ratio (M := M) hα hβ γ (n := M / 8) (k := M) (by omega) (by omega)
  change 1 - ρ ≤ Z γ / Z 1 at h8
  change Z γ / Z 1 ≤ 1 at h9
  -- the ratio
  have h10 : |P γ| ≤ Z γ := by
    have h11 := (isHermitian_pottsMatrix (M := M) γ α β).trace_mul_exp_smul (shiftOperator F t) M
    change P γ = _ at h11
    have h12 := (isHermitian_pottsMatrix (M := M) γ α β).trace_exp_smul M
    change Z γ = _ at h12
    rw [h11, h12]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_element_shiftOperator_le _ hF0 hF1 t i)
  have h11 : |P γ / Z γ - P 1 / Z 1| ≤ 2 * ρ := by
    have h12 : P γ / Z γ - P 1 / Z 1 = P γ / Z γ * (1 - Z γ / Z 1) + (P γ - P 1) / Z 1 := by
      have := (hZ0 γ).ne'
      have := (hZ0 1).ne'
      field_simp
      ring
    rw [h12]
    refine (abs_add_le _ _).trans ?_
    have h13 : |P γ / Z γ| ≤ 1 := by
      rw [abs_div, abs_of_pos (hZ0 γ), div_le_one (hZ0 γ)]
      exact h10
    have h14 : |P γ / Z γ * (1 - Z γ / Z 1)| ≤ ρ := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h9)]
      refine (mul_le_of_le_one_left (sub_nonneg.2 h9) h13).trans (by linarith)
    have h15 : |(P γ - P 1) / Z 1| ≤ ρ := by
      rw [abs_div, abs_of_pos (hZ0 1), div_le_iff₀ (hZ0 1), mul_comm]
      exact h7
    linarith
  have hρ1 : 8 * ρ ≤ Real.exp (-(b * M)) := by
    refine le_trans ?_ h4
    have h12 : Real.exp (-(c * (M / 8 : ℕ))) ≤ Real.exp c * Real.exp (-(c / 8 * M)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h13 : (M : ℝ) ≤ 8 * (M / 8 : ℕ) + 8 := by
        exact_mod_cast (by omega : M ≤ 8 * (M / 8) + 8)
      nlinarith
    calc 8 * ρ ≤ 8 * (M ^ d * M * (Real.exp β * (Real.exp c * Real.exp (-(c / 8 * M))))) := by
          rw [hρ]
          gcongr
      _ = _ := by ring
  have a1 := abs_le.1 (h6 γ)
  have a2 := abs_le.1 (h6 1)
  have a3 := abs_le.1 h11
  have a4 : Real.exp (-(0 * M : ℝ)) = 1 := by simp
  have a5 : 8 * Real.exp (-(c₁ * M)) ≤ Real.exp (-(b * M)) := by linarith
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end LGT.SpaceTime

end
