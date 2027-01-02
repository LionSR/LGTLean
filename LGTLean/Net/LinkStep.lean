/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkPotential

/-!
# Short time steps on group-valued link configurations

Let `G` be a finite group and `E` a finite set of links. On the functions of the configurations
`h : E → G` consider the operator `a ∑_e P_e + U` (`LGT.LinkPotential.op a U`), where `P_e` averages
over the value at the link `e`, `a` is a real number and `U` a real function. A step of length `s`
replaces its exponential `e^{s (a ∑_e P_e + U)}` by `e^{sU} ∏_e (1 + s a P_e)`.

The derivative of the step at `s = 0` is the operator. If `φ > 0` is an eigenvector with the
eigenvalue `l` (`LGT.LinkPotential.IsTop a U l φ`), then for every `ε > 0` and all small `s > 0` the
step lies between `e^{s(l - ε)} φ` and `e^{s(l + ε)} φ`. These are the cases of a constant rate
`z e = a` of the statements in `LGTLean/Net/VariableRates.lean`.

## Main definitions

* `LGT.LinkStep.step`: the step.

## Main results

* `LGT.LinkStep.hasDerivAt_step`: the derivative at `s = 0`.
* `LGT.LinkStep.eventually_step`: the action on a positive eigenvector.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.LinkStep

open LinkPotential

variable {G E : Type*} [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E]

/-- The step of length `s`: the operator `e^{sU} ∏_e (1 + s a P_e)` applied to the function `f`,
where `P_e` averages over the value at the link `e`. -/
abbrev step (a : ℝ) (U : (E → G) → ℝ) (s : ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  VariableRates.step (fun _ ↦ a) U s f h

/-- The step as a sum over configurations: `e^{s U(h)} ∑_{h'} ∏_e (s a / |G| + [h' e = h e]) f(h')`.
-/
theorem step_eq (a : ℝ) (U : (E → G) → ℝ) (s : ℝ) (f : (E → G) → ℝ) (h : E → G) :
    step a U s f h = Real.exp (s * U h) * ∑ h',
      (∏ e, (s * (a / Fintype.card G) + if h' e = h e then 1 else 0)) * f h' :=
  rfl

/-- The step of length zero is the identity. -/
theorem step_zero (a : ℝ) (U f : (E → G) → ℝ) : step a U 0 f = f :=
  VariableRates.step_zero (fun _ ↦ a) U f

/-- The sum of `f h'` over the configurations `h'` that agree with `h` outside the link `e` is the
sum of `f` over the values `g` at `e`. -/
theorem sum_erase (e : E) (f : (E → G) → ℝ) (h : E → G) :
    ∑ h', (∏ e' ∈ univ.erase e, if h' e' = h e' then (1 : ℝ) else 0) * f h' =
      ∑ g, f (update h e g) :=
  VariableRates.sum_erase e f h

/-- The derivative of `s ↦ step a U s f h` at `s = 0` is `((a ∑_e P_e + U) f)(h)`. -/
theorem hasDerivAt_step (a : ℝ) (U f : (E → G) → ℝ) (h : E → G) :
    HasDerivAt (fun s ↦ step a U s f h) (op a U f h) 0 :=
  VariableRates.hasDerivAt_step (fun _ ↦ a) U f h

/-- Let `φ > 0` satisfy `(a ∑_e P_e + U) φ = l φ`, and let `ε > 0`. For all sufficiently small
`s > 0`, `e^{s(l - ε)} φ ≤ step a U s φ ≤ e^{s(l + ε)} φ` at every configuration. -/
theorem eventually_step {a l ε : ℝ} {U φ : (E → G) → ℝ} (hφ : IsTop a U l φ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ h, Real.exp (s * (l - ε)) * φ h ≤ step a U s φ h ∧
      step a U s φ h ≤ Real.exp (s * (l + ε)) * φ h :=
  VariableRates.eventually_step hφ hε

end LGT.LinkStep

end
