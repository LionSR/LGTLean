/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BlockColumn

/-!
# The signed basis map and the two creation operators

On each chart the creators are injective. This gives strict positivity
of the two blocks in their own inner products, without computing those
inner products in coordinates.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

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

/-- Synthesize a state from coefficients in the alternating basis. -/
def synth : (Fin (n + 1) → ℂ) →ₗ[ℂ] Fock :=
  Fintype.linearCombination ℂ fun i : Fin (n + 1) ↦ alt ℂ (Q.state n t) i.val

theorem synth_apply (v : Fin (n + 1) → ℂ) :
    Q.synth n t v = ∑ i : Fin (n + 1), v i • alt ℂ (Q.state n t) i.val :=
  Fintype.linearCombination_apply _ _ _

theorem synth_injective : Function.Injective (Q.synth n t) := by
  apply LinearIndependent.fintypeLinearCombination_injective
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  simp only [alt, smul_smul] at hc
  have he := Fintype.linearIndependent_iff.mp (Q.independent n t)
    (fun i ↦ c i * (-1) ^ i.val) hc j
  exact (mul_eq_zero.mp he).resolve_right (by simp)

theorem synth_pair (v : Fin (n + 1) → ℂ) : Q.synth n t v ∈ pairFunctions false t := by
  rw [synth_apply]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ket_pair _ _ _))

theorem synth_harmonic (v : Fin (n + 1) → ℂ) : Q.synth n t v ∈ harmonic := by
  rw [synth_apply]
  exact sum_mem fun i _ ↦ harmonic.smul_mem _ (harmonic.smul_mem _ (ket_mem_harmonic _ _ _))

theorem synth_create (v : Fin (n + 1) → ℂ) :
    tripleCreate false (Q.synth n t v) = Q.synth n (t + 1) v := by
  simp only [synth_apply, map_sum, alt, map_smul, state, create_same]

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
