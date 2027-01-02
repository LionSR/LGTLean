/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TerminalKet

/-!
# A full set of coordinates using the final ket

On the hypersurface where the two oriented triangle monomials
cancel, every lifted state vanishes in the loop chart. The last
ket stays nonzero. Thus one evaluation separates the additional
basis vector, with no Gram determinant.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem tip_action :
    Q.lift s n t (Q.mat false n t *ᵥ Q.edgeColumn n t) =
      (Q.totalScale n t : ℂ) • seventhCasimir (exchange s (Q.tip n t)) := by
  have hh : Q.tip n t ∈ harmonic :=
    harmonic.smul_mem _ (ket_mem_harmonic _ _ _)
  have he := Q.synth_action false n t (Q.edgeColumn n t)
  simp only [height, Bool.false_eq_true, ite_false, block, LinearMap.comp_apply] at he
  rw [lift_apply, ← synth_create, he, synth_create, tip_edge, ← exchange_casimir s hh]
  simp only [seventhCasimir, mul_apply_eq_comp, map_smul, totalScale, mul_smul]

/-- Before the diagonal change of variables, the first coordinates
give a signed difference and the last multiplies the last ket. -/
def assemble : (Fin (n + 2) → ℂ) →ₗ[ℂ] Fock :=
  (Q.lift s n t).comp (LinearMap.funLeft ℂ ℂ Fin.castSucc) +
    (LinearMap.proj (Fin.last (n + 1)) : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ).smulRight
      (exchange s (Q.tip n t))

theorem assemble_apply (v : Fin (n + 2) → ℂ) :
    Q.assemble s n t v = Q.lift s n t (v ∘ Fin.castSucc) +
      v (Fin.last (n + 1)) • exchange s (Q.tip n t) := rfl

theorem assemble_mem (v : Fin (n + 2) → ℂ) :
    Q.assemble s n t v ∈ sector (Q.weight (n + 1) t s) :=
  add_mem (Q.lift_mem _ _ _ _) (Submodule.smul_mem _ _ (Q.tip_mem _ _ _))

private def cancellationPoint (j : Fin 3 × Fin 3) : ℂ :=
  if j = (0, 1) then -1 else 1

private theorem cancellation : eval cancellationPoint boundaryDet = 0 := by
  simp [boundaryDet, cancellationPoint]

private theorem eval_tip_ne : eval cancellationPoint (chart (Q.tip n t)) ≠ 0 := by
  rw [tip, alt, state, chart_smul, chart_word, word_eq]
  simp [cancellationPoint]

theorem tip_independent (v : Fin (n + 1) → ℂ) (a : ℂ)
    (h : Q.lift s n t v + a • exchange s (Q.tip n t) = 0) : a = 0 := by
  rw [lift_apply, ← map_smul, ← map_add] at h
  have he := congrArg (exchange s) h
  rw [exchange_twice, map_zero] at he
  have hz := congrArg (eval cancellationPoint ∘ chart) he
  simp only [Function.comp_apply, map_zero, map_add, chart_create, chart_triple_other,
    chart_smul, map_mul, cancellation, zero_mul, zero_add, eval_C] at hz
  exact (mul_eq_zero.mp hz).resolve_right (Q.eval_tip_ne n t)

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
