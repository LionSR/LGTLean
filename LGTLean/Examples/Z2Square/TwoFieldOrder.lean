/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.FieldInterval
import LGTLean.Examples.Z2Square.RareShells

/-!
# The toric code in two fields: four levels and a gap up to the critical point

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the space of all states of the links
of the `L × L` torus, `b = 2 |β|`: the toric code in fields along two axes. For `h ≠ 0` neither the
Gauss law nor the 't Hooft loops are conserved. Let `l` be the critical value of the `ℤ₂` gauge
theory of `LGT.Z2.exists_topologicalOrder_iff`.

* `LGT.Z2.exists_uniformTwoFieldOrder`: **for all `0 < κ < l |β|` and `J > 0` there is `h₀ > 0`
  such that for all real `h` with `|h| ≤ h₀` and all large `L` the Hamiltonian has four linearly
  independent eigenvectors with energies within `C e^{-c L}` of each other, and every eigenvector
  outside of their span has an energy that is higher by at least `g > 0`.** The constants `C`, `c`,
  `g` and the smallest `L` are the same for all these `h`.

*Proof.* The levels at `h = 0` are those of the gauge theory. They are carried to `h` by an
estimate for the mean of one link in the middle of a box (`LGT.Z2.HasBoxDecay`). This estimate
follows by induction on the size of the box: a shell around the middle decouples it from the outside
if no chain of clusters of links and of plaquettes connects the two sides of the shell, and such
chains are rare (`LGT.Z2.exists_hasRareBadShells`), since the correlations of the dual Ising model
decay (`LGT.Z2.hasDualDecay`) and links in space are open with small probability. The induction
starts at one scale (`LGT.Z2.hasSmallOscillation`).

**Limits.** `h₀` depends on `κ`, `β` and `J`; no value is given, and it may tend to zero as `κ`
tends to `l |β|` or `J` to zero. Nothing is said about `|h| > h₀`, about `κ ≥ l |β|` for this
Hamiltonian, or about `J = 0`. The theorem is about the levels and the gap; the matrix elements of
local operators between the four states are in `LGT.Z2.exists_stableLocalOrder`
(`LGTLean/Examples/Z2Square/StableLocalOrder.lean`). That topological order
holds only for `κ < l |β|` is a statement on the gauge theory, `J = h = 0` with the Gauss law.
The group is `ℤ₂` and the lattice a square lattice with periodic boundary conditions.

## Main results

* `LGT.Z2.exists_hasBoxDecay_of_criterion`, `LGT.Z2.exists_uniformTwoFieldOrder`.
-/

open Finset Filter

noncomputable section

namespace LGT.Z2

open GroupElement

/-- **The estimate in one box**, for every `κ` at which the finite criterion holds. -/
theorem exists_hasBoxDecay_of_criterion {κ β J : ℝ} (hκ : 0 ≤ κ) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ β) : ∃ h₀ > 0, HasBoxDecay κ (-(2 * β)) J h₀ := by
  obtain ⟨M, R, hM⟩ := hasFiniteCriterion_iff.1 h
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨h₁, hh₁, hbad⟩ := exists_hasRareBadShells hκ hb hJ (hasDualDecay hκ hβ M R)
  obtain ⟨h₀, hh₀, -, H⟩ := exists_hasBoxDecay hM hκ hb.le hJ.le hh₁ hbad
    (hasSmallOscillation hκ hβ hJ h₁ M R)
  exact ⟨h₀, hh₀, H⟩

/-- **The four levels and the gap of the toric code are stable in a second field, up to the critical
point.** Let `a > 0` and `β < 0`. The number `l` is the critical value of the `ℤ₂` gauge theory: on
its gauge-invariant states, without the terms `A_v` and `Z_e`, topological order holds if and only
if `a < l |β|`. If this holds, then for every `J > 0` there is `h₀ > 0` such that the toric code
with the second field `h Σ_e Z_e`, on the space of all states, has four levels within `C e^{-c L}`
and a gap `g > 0` above them, for all `|h| ≤ h₀` and with the same constants. -/
theorem exists_uniformTwoFieldOrder : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, HasUniformTwoFieldOrder a (2 * |β|) J h₀) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J hJ ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨h₀, hh₀, hbox⟩ := exists_hasBoxDecay_of_criterion ha.le hβ hJ hcrit
  rw [abs_of_neg hβ, mul_neg]
  exact ⟨h₀, hh₀, hasUniformTwoFieldOrder_of_boxDecay ha.le hβ hJ hh₀.le hcrit hbox⟩

end LGT.Z2
