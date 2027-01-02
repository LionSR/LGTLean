/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BlockColumn

/-!
# Coordinates in the signed kets, and injectivity of the creation operators

The naive kets of a trivalent `SU(3)` vertex are the harmonic polynomials representing the products
`∏_{I ≠ J} N_IJ ^ n_IJ * T_s ^ t`, where `N_IJ` pairs a boson of species `a` on the leg `I` with one
of species `b` on the leg `J` (a directed link `I → J`), and `T_s` is a determinant of three bosons
of species `s`, one on each leg (an unpaired determinant). For `x y : Fin 3 → ℕ` let `|x, y; t⟩` be
the ket `ket (triangle x y) false t` with `t` unpaired determinants of species `a` and, on the edge
opposite the leg `i`, `x i` links of the forward circuit `0 → 1 → 2 → 0` and `y i` links of the
reverse circuit. A `LoopChain` `Q` consists of two triples `x`, `y` of natural numbers, each with a
vanishing entry. The kets `|x + j, y + n - j; t⟩`, `0 ≤ j ≤ n` (`Q.state n t j`), which have `j`
forward and `n - j` reverse circuits more than the residual counts `x`, `y`, form a basis of a
sector of dimension `n + 1`. The signed kets are `e_j = (-1) ^ j |x + j, y + n - j; t⟩`.

The map `Q.synth n t : ℂ^(n+1) → Fock` sends coefficients `v` to the vector `∑_j v_j e_j`. It is
injective, with values in the harmonic polynomials. Let `T_s†` be the determinant of the irreducible
creation operators of species `s`. In these coordinates `T_A†` is the identity, from `t` to `t + 1`
unpaired determinants, and `T_s T_s†` (`block s`) is the five-diagonal matrix `Q.mat s n t` divided
by the number `Q.scale s n t`, on the kets with `t` unpaired determinants for `s = false` and
`t + 1` for `s = true` (`height s t`).

The file also proves that `T_A†` and `T_B†` are injective on the harmonic polynomials of the form
`T_a ^ t * F(N)`, where `T_a` is the determinant of the variables of species `a` and `F(N)` a
polynomial in the pairings. In the six link variables (`chart`) they are multiplications by nonzero
polynomials.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.synth`: the vector with given coefficients.

## Main results

* `LGT.SU3Vertex.LoopChart.create_ne_zero`: the creation operators are injective.
* `LGT.SU3Vertex.LoopChart.LoopChain.synth_create`,
  `LGT.SU3Vertex.LoopChart.LoopChain.synth_action`: the operators in coordinates.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

/-- In the link variables `T_s†` is multiplication by the image of the determinant of species `s`.
-/
theorem chart_create (s : Bool) (p : Fock) :
    chart (tripleCreate s p) = chart (triple s) * chart p := by
  rw [← map_mul, ← sub_eq_zero, ← map_sub]
  exact chart_zero (tripleCreate_sub_mem _ _)

theorem chart_triple_ne_zero (s : Bool) : chart (triple s) ≠ 0 := by
  cases s
  · rw [chart_triple]
    exact one_ne_zero
  · rw [chart_triple_other]
    intro he
    have hh := congrArg (eval (fun _ ↦ (1 : ℂ))) he
    simp [boundaryDet] at hh

/-- The operators `T_A†` and `T_B†` are injective on the harmonic polynomials of the form
`T_a ^ t * F(N)`. -/
theorem create_ne_zero (s : Bool) {p : Fock} {t : ℕ} (hp : p ∈ pairFunctions false t)
    (hh : p ∈ harmonic) (hne : p ≠ 0) : tripleCreate s p ≠ 0 := by
  intro hz
  have he := chart_create s p
  rw [hz, map_zero] at he
  exact hne (chart_injective hp (zero_mem _) hh (zero_mem _) (by
    rw [map_zero]
    exact (mul_eq_zero.mp he.symm).resolve_left (chart_triple_ne_zero s)))

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The linear map that sends the coefficients `v` to the vector `∑_j (-1) ^ j v_j Q.state n t j`.
-/
def synth : (Fin (n + 1) → ℂ) →ₗ[ℂ] Fock :=
  Fintype.linearCombination ℂ fun i : Fin (n + 1) ↦ alt ℂ (Q.state n t) i.val

theorem synth_apply (v : Fin (n + 1) → ℂ) :
    Q.synth n t v = ∑ i : Fin (n + 1), v i • alt ℂ (Q.state n t) i.val :=
  Fintype.linearCombination_apply _ _ _

/-- The signed kets are linearly independent. -/
theorem synth_injective : Function.Injective (Q.synth n t) := by
  apply LinearIndependent.fintypeLinearCombination_injective
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  simp only [alt, smul_smul] at hc
  have he := Fintype.linearIndependent_iff.mp (Q.independent n t)
    (fun i ↦ c i * (-1) ^ i.val) hc j
  exact (mul_eq_zero.mp he).resolve_right (by simp)

/-- A combination of the kets of the chain has the form `T_a ^ t * F(N)`. -/
theorem synth_pair (v : Fin (n + 1) → ℂ) : Q.synth n t v ∈ pairFunctions false t := by
  rw [synth_apply]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ket_pair _ _ _))

/-- A combination of the kets of the chain is harmonic. -/
theorem synth_harmonic (v : Fin (n + 1) → ℂ) : Q.synth n t v ∈ harmonic := by
  rw [synth_apply]
  exact sum_mem fun i _ ↦ harmonic.smul_mem _ (harmonic.smul_mem _ (ket_mem_harmonic _ _ _))

/-- `T_A†` keeps the coefficients in the signed kets and raises the number of unpaired determinants
by one. -/
theorem synth_create (v : Fin (n + 1) → ℂ) :
    tripleCreate false (Q.synth n t v) = Q.synth n (t + 1) v := by
  simp only [synth_apply, map_sum, alt, map_smul, state, create_same]

/-- The matrix `Q.mat s n t` is `Q.scale s n t` times `T_s T_s†` in the coordinates of the signed
kets with `t` unpaired determinants for `s = false` and `t + 1` for `s = true`. -/
theorem synth_action (v : Fin (n + 1) → ℂ) :
    Q.synth n (height s t) (Q.mat s n t *ᵥ v) =
      (Q.scale s n t : ℂ) • block s (Q.synth n (height s t) v) := by
  rw [synth_apply, synth_apply, map_sum]
  simp only [mulVec, dotProduct, Finset.sum_smul, map_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm (Q.scale s n t : ℂ), ← column_action, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul]

end LoopChain

end LGT.SU3Vertex.LoopChart

end
