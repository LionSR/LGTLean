/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldBound
import LGTLean.Examples.IsingBoundary.FieldTop

/-!
# Vanishing of residual magnetization in the finite-criterion region

The external-field convention follows Björnberg, arXiv:1405.6946v2,
(1)–(3), with λ = a, δ = b and γ = u, on periodic squares. The
transverse spin is written as a flip. Additive constants in the Ising
matrix do not affect its top eigenvector. The result here is an
estimate at positive field, uniform in all sufficiently large squares.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b β u : ℝ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal

/-- Longitudinal magnetization per site in a real eigenvector. -/
def fieldDensity (L : ℕ) [NeZero L] (a b u : ℝ)
    (i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)) : ℝ :=
  (∑ U, spinTotal U *
    ((isHermitian_addField (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b)
      spinTotal u).eigenfunction i U) ^ 2) / L ^ 2

theorem top_zero_le_field (hb : 0 < b) {i j : 𝕌}
    (hi : ∀ k, (𝕄).eigenvalues k ≤ (𝕄).eigenvalues i)
    (hj : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues j) :
    (𝕄).eigenvalues i ≤ (ℍ u).eigenvalues j := by
  let v := (𝕄).eigenfunction i
  have hv : ∀ U, v (flipAll U) = v U := (twistedMatrix_top _ a hb hi).2
  have hz : ∑ U, spinTotal U * v U ^ 2 = 0 := by
    have h := sum_flipAll fun U ↦ spinTotal U * v U ^ 2
    simp only [spinTotal_flipAll, hv, neg_mul, sum_neg_distrib] at h
    linarith
  have h := form_le_max _ hj v
  have hn : ∑ U, v U ^ 2 = 1 := sum_eigenfunction_sq a b i
  have hv' : form (periodicMatrix L a b) v = (𝕄).eigenvalues i := top_form _ _
  rw [hn, mul_one, form_addField, hz, mul_zero, add_zero] at h
  exact hv'.ge.trans h

theorem exists_field_top_bound (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    (hb : b = -(2 * β)) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (L : ℕ) [NeZero L], M ≤ L →
      let A := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
      ∀ u : ℝ, 0 < u → ∀ i, (∀ k, A.eigenvalues k ≤ A.eigenvalues i) →
        ∀ j, (isHermitian_addField A spinTotal u).eigenvalues j ≤
          A.eigenvalues i + C * L ^ 2 * u ^ 2 := by
  obtain ⟨C, hc, M, R, hc'⟩ := exists_field_bound ha hβ h hb
  refine ⟨C, hc, M, ?_⟩
  intro L _ hl A u hu i hi
  refine top_le_of_traces A (isHermitian_addField A spinTotal u) hi ?_
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with T ht ht'
  have : NeZero T := ⟨ht'.ne'⟩
  exact hc' L T hl ht u hu

theorem exists_density_bound (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    (hb : b = -(2 * β)) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (L : ℕ) [NeZero L], M ≤ L →
      let A := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
      ∀ u : ℝ, 0 < u → ∀ j, (∀ k, (isHermitian_addField A spinTotal u).eigenvalues k ≤
        (isHermitian_addField A spinTotal u).eigenvalues j) → fieldDensity L a b u j ≤ C * u := by
  obtain ⟨C, hc, M, hc'⟩ := exists_field_top_bound ha hβ h hb
  refine ⟨4 * C, by positivity, M, ?_⟩
  intro L _ hl A u hu j hj
  obtain ⟨i, hi⟩ := Finite.exists_max A.eigenvalues
  obtain ⟨k, hk⟩ := Finite.exists_max (isHermitian_addField A spinTotal (2 * u)).eigenvalues
  have hd := field_secant A spinTotal u (2 * u) hk j
  have he := hc' L hl (2 * u) (by positivity) i hi k
  have hf := top_zero_le_field (by linarith : 0 < b) hi hj
  have hp := NeZero.pos L
  rw [fieldDensity, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hu
  linarith only [hd, he, hf]

end LGT.Ising.Boundary
