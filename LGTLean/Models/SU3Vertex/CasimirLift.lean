/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PositiveBlocks
import LGTLean.Models.SU3Vertex.ChainExchange

/-!
# The seventh Casimir operator as a product of two five-diagonal matrices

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

Let `T_A`, `T_B` be the determinants of the irreducible annihilation operators of the two species.
Let `A = Q.mat false n t` be the matrix of `T_A T_A†` in the signed kets with `t` unpaired
determinants, and `B = Q.mat true n t` that of `T_B T_B†` in those with `t + 1`, multiplied by the
positive integers `Q.scale false n t` and `Q.scale true n t` that clear the denominators. They are
five-diagonal integer matrices of order `n + 1`; `Q.product n t = A * B`, and `Q.totalScale n t` is
the product of the two integers.

Let `D v = T_B† T_A† ∑_j v_j e_j` (`Q.lift false n t v`), a linear map from `ℂ^(n+1)` to the sector
with `n + 1` circuits, `t` unpaired determinants and dimension `n + 2`. It maps `e_j` to the
difference `e_j - e_{j+1}` of two signed kets of this sector, and is injective. The seventh Casimir
operator is `C_T = T_B† T_A† T_A T_B` on harmonic polynomials, so that
`C_T D = T_B† T_A† (T_A T_B T_B† T_A†)`, and the operators in the bracket are given by the matrices:

  `D (A B v) = Q.totalScale n t • C_T (D v)`.

For sectors with unpaired determinants of species `b`, `D` is followed by the exchange of the two
species (`Q.lift true n t`).

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.lift`: the map `D`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.lift_product`: the formula above.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The map `v ↦ T_B† T_A† ∑_j v_j e_j`, with `e_j` the signed kets of the chain with `n` circuits
and `t` unpaired determinants, followed by the exchange of the species if `s = true`. It is defined
by `T_B†` on the kets with `t + 1` unpaired determinants. Its values lie in the sector with `n + 1`
circuits. -/
def lift : (Fin (n + 1) → ℂ) →ₗ[ℂ] Fock :=
  (exchange s).comp ((tripleCreate true).comp (Q.synth n (t + 1)))

theorem lift_apply (v : Fin (n + 1) → ℂ) :
    Q.lift s n t v = exchange s (tripleCreate true (Q.synth n (t + 1) v)) := by
  rw [lift, LinearMap.comp_apply, LinearMap.comp_apply]

/-- The map `lift` as the product `T_B† T_A†` applied to a combination of the signed kets. -/
theorem lift_create (v : Fin (n + 1) → ℂ) :
    Q.lift s n t v = tripleCreate true (tripleCreate false (exchange s (Q.synth n t v))) := by
  rw [lift_apply, ← synth_create, exchange_creation _ (Q.synth_harmonic _ _ _)]

/-- The map `lift` is injective. -/
theorem lift_injective : Function.Injective (Q.lift s n t) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, lift_apply] at hv
  have he := congrArg (exchange s) hv
  rw [exchange_twice, map_zero] at he
  by_contra hn
  have hz : Q.synth n (t + 1) v ≠ 0 :=
    fun h ↦ hn ((Q.synth_injective _ _) (h.trans (map_zero _).symm))
  exact create_ne_zero true (Q.synth_pair _ _ _) (Q.synth_harmonic _ _ _) hz he

/-- `T_B†` maps the `i`-th ket of the chain with `n` circuits and `t + 1` unpaired determinants to
the sum of the kets `i` and `i + 1` of the chain with `n + 1` circuits and `t` unpaired
determinants. -/
theorem state_create {i : ℕ} (hi : i ≤ n) :
    tripleCreate true (Q.state n (t + 1) i) =
      Q.state (n + 1) t (i + 1) + Q.state (n + 1) t i := by
  rw [state, create_other, state, state, rise_succ, Nat.add_sub_add_right,
    show n + 1 - i = n - i + 1 by omega, rise_succ]

/-- The values of `lift` lie in the sector with `n + 1` circuits and `t` unpaired determinants of
species `s`. -/
theorem lift_mem (v : Fin (n + 1) → ℂ) : Q.lift s n t v ∈ sector (Q.weight (n + 1) t s) := by
  simp only [lift_apply, synth_apply, alt, map_sum, map_smul]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  rw [state_create Q n t (Nat.le_of_lt_succ i.isLt), map_add]
  exact add_mem (Q.exchange_mem _ _ _ (by omega)) (Q.exchange_mem _ _ _ (by omega))

/-- **The intertwining relation** `D (A B v) = totalScale • C_T (D v)`, where `D` is the map `lift`,
`A B` the product of the two five-diagonal matrices, and `C_T` the seventh Casimir operator. -/
theorem lift_product (v : Fin (n + 1) → ℂ) :
    Q.lift s n t (Q.product n t *ᵥ v) =
      (Q.totalScale n t : ℂ) • seventhCasimir (Q.lift s n t v) := by
  have ha := Q.synth_action false n t (Q.mat true n t *ᵥ v)
  have hb := Q.synth_action true n t v
  simp only [height, Bool.false_eq_true, ite_true, ite_false, block, LinearMap.comp_apply] at ha hb
  rw [lift_apply, product, ← mulVec_mulVec, ← synth_create, ha, synth_create, hb,
    totalScale, mul_smul, lift_apply, ← exchange_casimir s
      (tripleCreate_mem_harmonic true (Q.synth_harmonic n (t + 1) v))]
  simp only [map_smul, seventhCasimir, mul_apply_eq_comp]

end LoopChain

end LGT.SU3Vertex.LoopChart

end
