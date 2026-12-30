/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.PositiveBlocks
import LGTLean.Models.SU3Vertex.ChainExchange

/-!
# Intertwining a shorter-chain product with the seventh Casimir

The lift creates a triple of each species. Its image misses only
one dimension of the sector, and the Casimir acts on this image
by the product of the two five-diagonal matrices, divided by a
single positive integer.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- Lift from the shorter chain to the sector at excess `t`. -/
def lift : (Fin (n + 1) → ℂ) →ₗ[ℂ] Fock :=
  (exchange s).comp ((tripleCreate true).comp (Q.synth n (t + 1)))

theorem lift_apply (v : Fin (n + 1) → ℂ) :
    Q.lift s n t v = exchange s (tripleCreate true (Q.synth n (t + 1) v)) := by
  rw [lift, LinearMap.comp_apply, LinearMap.comp_apply]

theorem lift_create (v : Fin (n + 1) → ℂ) :
    Q.lift s n t v = tripleCreate true (tripleCreate false (exchange s (Q.synth n t v))) := by
  rw [lift_apply, ← synth_create, exchange_creation _ (Q.synth_harmonic _ _ _)]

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

theorem state_create {i : ℕ} (hi : i ≤ n) :
    tripleCreate true (Q.state n (t + 1) i) =
      Q.state (n + 1) t (i + 1) + Q.state (n + 1) t i := by
  rw [state, create_other, state, state, rise_succ, Nat.add_sub_add_right,
    show n + 1 - i = n - i + 1 by omega, rise_succ]

theorem lift_mem (v : Fin (n + 1) → ℂ) : Q.lift s n t v ∈ sector (Q.weight (n + 1) t s) := by
  simp only [lift_apply, synth_apply, alt, map_sum, map_smul]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  rw [state_create Q n t (Nat.le_of_lt_succ i.isLt), map_add]
  exact add_mem (Q.exchange_mem _ _ _ (by omega)) (Q.exchange_mem _ _ _ (by omega))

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
