/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkPotential

/-!
# Short steps in time

Constant-rate specialization `z = fun _ ↦ a` of the short-step evolution in
`LGTLean/Net/VariableRates.lean`.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.LinkStep

open LinkPotential

variable {G E : Type*} [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E]

/-- A step in time, specialized from `LGT.VariableRates.step`. -/
abbrev step (a : ℝ) (U : (E → G) → ℝ) (s : ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  VariableRates.step (fun _ ↦ a) U s f h

/-- Expanded formula for a constant-rate step. -/
theorem step_eq (a : ℝ) (U : (E → G) → ℝ) (s : ℝ) (f : (E → G) → ℝ) (h : E → G) :
    step a U s f h = Real.exp (s * U h) * ∑ h',
      (∏ e, (s * (a / Fintype.card G) + if h' e = h e then 1 else 0)) * f h' :=
  rfl

theorem step_zero (a : ℝ) (U f : (E → G) → ℝ) : step a U 0 f = f :=
  VariableRates.step_zero (fun _ ↦ a) U f

/-- The configurations that differ from `h` only at one link. -/
theorem sum_erase (e : E) (f : (E → G) → ℝ) (h : E → G) :
    ∑ h', (∏ e' ∈ univ.erase e, if h' e' = h e' then (1 : ℝ) else 0) * f h' =
      ∑ g, f (update h e g) :=
  VariableRates.sum_erase e f h

/-- **The derivative of a step.** -/
theorem hasDerivAt_step (a : ℝ) (U f : (E → G) → ℝ) (h : E → G) :
    HasDerivAt (fun s ↦ step a U s f h) (op a U f h) 0 :=
  VariableRates.hasDerivAt_step (fun _ ↦ a) U f h

/-- A function with a positive derivative at a zero is positive after it. -/
theorem eventually_pos {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0 = 0) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] 0, 0 < f s :=
  VariableRates.eventually_pos hf h0 hd

/-- **Short steps act on the positive eigenvector nearly as exponentials.** -/
theorem eventually_step {a l ε : ℝ} {U φ : (E → G) → ℝ} (hφ : IsTop a U l φ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ h, Real.exp (s * (l - ε)) * φ h ≤ step a U s φ h ∧
      step a U s φ h ≤ Real.exp (s * (l + ε)) * φ h :=
  VariableRates.eventually_step hφ hε

end LGT.LinkStep

end
