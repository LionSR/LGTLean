/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TerminalKet

/-!
# Coordinates on the whole sector, including the zero eigenvector

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`. The Boolean `s` selects the species with the excess: for `s = true` the map
`exchange s` interchanges the bosons `A` and `B`, and the sector has the excess in `T_B†`.

Let `C_T = (T_A T_B)† T_A T_B` be the seventh Casimir operator. On the sector with `n + 2` kets,
`D = Q.lift s n t : ℂ^{n+1} → sector` is the map `v ↦ Σ_i v_i (e_i - e_{i+1})`, up to the exchange
of species; its range has codimension one. The last signed ket is `e_{n+1}` (`Q.tip n t`).

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.assemble`: the map `Φ(v) = D(v_0, …, v_n) + v_{n+1} e_{n+1}`
  from `ℂ^{n+2}` to the sector, again up to the exchange.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.assemble_injective`: `Φ` is injective, hence an isomorphism
  onto the sector by comparison of dimensions.
* `LGT.SU3Vertex.LoopChart.LoopChain.tip_action`: `H C_T e_{n+1} = D(M_A c)`, with
  `H = Q.totalScale n t`, the matrix `M_A = Q.mat false n t` and the column `c = Q.edgeColumn n t`,
  the coordinates of `T_B e_{n+1}` with cleared denominator.

For injectivity, the kets are written as polynomials in the six link variables (`chart`). All
states in the range of `D` are divisible there by `N_{01} N_{12} N_{20} + N_{10} N_{21} N_{02}`,
which vanishes at the point `N_{01} = -1` with all others one. The last ket is a monomial and does
not vanish there.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- `H C_T e_{n+1} = D(M_A c)`, where `c = Q.edgeColumn n t` are the coordinates of `T_B e_{n+1}`
with cleared denominator, and both sides contain the exchange of species for `s = true`. -/
theorem tip_action :
    Q.lift s n t (Q.mat false n t *ᵥ Q.edgeColumn n t) =
      (Q.totalScale n t : ℂ) • seventhCasimir (exchange s (Q.tip n t)) := by
  have hh : Q.tip n t ∈ harmonic :=
    harmonic.smul_mem _ (ket_mem_harmonic _ _ _)
  have he := Q.synth_action false n t (Q.edgeColumn n t)
  simp only [height, Bool.false_eq_true, ite_false, block, LinearMap.comp_apply] at he
  rw [lift_apply, ← synth_create, he, synth_create, tip_edge, ← exchange_casimir s hh]
  simp only [seventhCasimir, mul_apply_eq_comp, map_smul, totalScale, mul_smul]

/-- The map `Φ(v) = D(v_0, …, v_n) + v_{n+1} e_{n+1}` from `ℂ^{n+2}` to the Fock space: coordinates
with respect to the differences `e_i - e_{i+1}` and the last signed ket. -/
def assemble : (Fin (n + 2) → ℂ) →ₗ[ℂ] Fock :=
  (Q.lift s n t).comp (LinearMap.funLeft ℂ ℂ Fin.castSucc) +
    (LinearMap.proj (Fin.last (n + 1)) : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ).smulRight
      (exchange s (Q.tip n t))

/-- `Φ(v) = D(v_0, …, v_n) + v_{n+1} e_{n+1}`. -/
theorem assemble_apply (v : Fin (n + 2) → ℂ) :
    Q.assemble s n t v = Q.lift s n t (v ∘ Fin.castSucc) +
      v (Fin.last (n + 1)) • exchange s (Q.tip n t) := rfl

/-- The states `Φ(v)` lie in the sector. -/
theorem assemble_mem (v : Fin (n + 2) → ℂ) :
    Q.assemble s n t v ∈ sector (Q.weight (n + 1) t s) :=
  add_mem (Q.lift_mem _ _ _ _) (Submodule.smul_mem _ _ (Q.tip_mem _ _ _))

/-- The point in the space of link variables with `N_{01} = -1` and all others equal to one. -/
private def cancellationPoint (j : Fin 3 × Fin 3) : ℂ :=
  if j = (0, 1) then -1 else 1

/-- The polynomial `N_{01} N_{12} N_{20} + N_{10} N_{21} N_{02}` vanishes at this point. -/
private theorem cancellation : eval cancellationPoint boundaryDet = 0 := by
  simp [boundaryDet, cancellationPoint]

/-- The last signed ket does not vanish at this point. -/
private theorem eval_tip_ne : eval cancellationPoint (chart (Q.tip n t)) ≠ 0 := by
  rw [tip, alt, state, chart_smul, chart_word, word_eq]
  simp [cancellationPoint]

/-- If `D(v) + a e_{n+1} = 0` then `a = 0`: the last signed ket is not in the range of `D`. -/
theorem tip_independent (v : Fin (n + 1) → ℂ) (a : ℂ)
    (h : Q.lift s n t v + a • exchange s (Q.tip n t) = 0) : a = 0 := by
  rw [lift_apply, ← map_smul, ← map_add] at h
  have he := congrArg (exchange s) h
  rw [exchange_twice, map_zero] at he
  have hz := congrArg (eval cancellationPoint ∘ chart) he
  simp only [Function.comp_apply, map_zero, map_add, chart_create, chart_triple_other,
    chart_smul, map_mul, cancellation, zero_mul, zero_add, eval_C] at hz
  exact (mul_eq_zero.mp hz).resolve_right (Q.eval_tip_ne n t)

/-- **Independence.** The map `Φ` is injective: the differences `e_i - e_{i+1}` and the last signed
ket are linearly independent. -/
theorem assemble_injective : Function.Injective (Q.assemble s n t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hh : v (Fin.last (n + 1)) = 0 := Q.tip_independent s n t (v ∘ Fin.castSucc) _ hv
  rw [assemble_apply, hh, zero_smul, add_zero] at hv
  have he := Q.lift_injective s n t (hv.trans (map_zero _).symm)
  funext i
  cases i using Fin.lastCases with
  | last => exact hh
  | cast i => exact congrFun he i

end LGT.SU3Vertex.LoopChart.LoopChain

end
