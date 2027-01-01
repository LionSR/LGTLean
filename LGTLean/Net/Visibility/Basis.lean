/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Cover
import LGTLean.Net.Visibility.Product

/-!
# The readout obstruction for product-state preparation

No restriction on the local dimensions, dilation factor in the
input amplitudes, or the number of logical labels. The bound is
for the squared norm of the entire code projection.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow
open QuantumCircuit QuantumCircuit.UnitaryCircuit
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ} {a : Config X}
  {v w : EuclideanSpace ℂ (Config X)} {m d : ℕ} {ε : ℝ}

local notation "𝒳" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable [∀ i, Nonempty (X i)] {Γ : QuantumCircuit.Geometry V}
  {A : I → Finset V} {δ : I → ℝ}

omit [∀ v, DecidableEq (X v)] in
private theorem best (W : Submodule ℂ ℋ) (hd : 1 < Module.finrank ℂ W) (v : ℋ) :
    ∃ w ∈ W, ‖w‖ = 1 ∧ ‖⟪v, w⟫_ℂ‖ = ‖W.starProjection v‖ := by
  classical
  let x := W.starProjection v
  have he (w) (hw : w ∈ W) : ⟪v, w⟫_ℂ = ⟪x, w⟫_ℂ :=
    sub_eq_zero.1 (by rw [← inner_sub_left]; exact W.starProjection_inner_eq_zero v w hw)
  by_cases hx : x = 0
  · obtain ⟨w, hw, hn, _⟩ := zero_coordinate hd 1 (Classical.arbitrary _)
    exact ⟨w, hw, hn, by rw [he _ hw, ← show x = W.starProjection v from rfl, hx]; simp⟩
  let a : ℂ := (‖x‖ : ℂ)⁻¹
  have hw := W.smul_mem a (W.starProjection_apply_mem v)
  refine ⟨a • x, hw, by simp [a, norm_smul, hx], ?_⟩
  rw [he _ hw, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul]
  change ‖a‖ * ‖(‖x‖ : ℂ) ^ 2‖ = _
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]

/-- **Readout coverage bound.** Every input cone must miss at least
`m` possible readouts. Then squared infidelity is at least the
missed fraction, less twice the mean compression error. -/
theorem Family.projection (h : Family X W A δ) (hW : 1 < Module.finrank ℂ W)
    (c : UnitaryCircuit Γ X)
    (hc : ∀ d : UnitaryCircuit Γ X, d.depth = c.depth →
      ∀ i, m ≤ (missed A (cone d.adjoint.layers {i})).card)
    (p : ∀ i, X i → ℂ) (α : ℂ)
    (he : v.ofLp = α • (c.op *ᵥ productVector p)) (nv : ‖v‖ = 1) :
    (m : ℝ) ≤ Fintype.card I * (1 - ‖W.starProjection v‖ ^ 2) + 2 * ∑ j, δ j := by
  obtain ⟨w, hw, nw, hproj⟩ := best W hW v
  obtain ⟨d, a, hd, ha⟩ := realize_unit c p α he nv
  rw [← hproj, ha]
  exact h.column hW d (hc d hd) hw nw _

end ManyBody.Visibility

end
