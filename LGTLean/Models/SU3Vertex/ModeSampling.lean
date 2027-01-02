/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ThirdLevel
import LGTLean.Net.InversePositive.Reconstruction

/-!
# Recovery from three signed loop coordinates

Once representatives of the first three positive modes are known,
three coordinates suffice to recover any complex superposition in
their span. This is exact algebraic reconstruction. It gives no
uniform lower bound on the conditioning of the sample matrix.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The portion of the sector carried by the indicated eigenvalue. -/
def level (a : ℝ) :=
  sector (Q.weight (n + 1) t s) ⊓ Module.End.eigenspace seventhCasimir (a : ℂ)

/-- Three arbitrary samples determine the state in the low positive
spectral subspace. The sample sites need only be in increasing order. -/
theorem three_samples [Nonempty (Fin n)]
    (pf : ∀ k : ℕ, [Nonempty (Fin k)] → PerronFor (Fin k)) :
    ∃ (a b c : ℝ) (v x y : Fin (n + 2) → ℝ),
      Q.Mode s (n + 1) t 0 a v ∧ Q.Mode s (n + 1) t a b x ∧ Q.Mode s (n + 1) t b c y ∧
      ∀ i j k, i < j → j < k → 0 < (samples v x y i j k).det ∧
        ∀ p ∈ Q.level s (n + 1) t a ⊔ Q.level s (n + 1) t b ⊔ Q.level s (n + 1) t c,
          ∃ u, Q.lift s (n + 1) t u = p ∧
            combine v x y (reconstruction v x y i j k ![u i, u j, u k]) = u := by
  obtain ⟨a, b, c, v, x, y, hv, hx, hy, h₁, h₂, h₃⟩ := Q.three_levels s n t pf
  refine ⟨a, b, c, v, x, y, hv, hx, hy, fun i j k hij hjk ↦
    ⟨det_samples_pos h₁ h₂ h₃ i j k hij hjk, ?_⟩⟩
  intro p hp
  rw [level, level, level, hv.2, hx.2, hy.2] at hp
  obtain ⟨z, hz, r, hr, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨d, hd, e, he, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hd
  obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.mp he
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hr
  let α := ![u, w, q]
  exact ⟨combine v x y α, by simp [combine, α],
    congrArg (combine v x y) (reconstruction_eq h₁ h₂ h₃ i j k hij hjk α)⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
