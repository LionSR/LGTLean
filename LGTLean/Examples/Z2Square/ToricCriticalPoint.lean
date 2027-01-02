/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.InfraredUpperBound
import LGTLean.Examples.Z2Square.ToricChargeEnergy

/-!
# The critical ratio of the toric code in a field on the whole Hilbert space

Consider `H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v` on all states of the links of the `L × L`
torus, where `A_v` is the product of the `X_e` at the vertex `v`. The gauge theory is the
restriction to the states with `A_v = 1` for all `v`. Topological order on the whole space
(`LGT.Z2.HasToricCodeOrder`) and in the gauge theory (`LGT.Z2.HasTopologicalOrder`) mean that
there are four nearly equal lowest levels, one for each pair of values of the two 't Hooft loops,
with a gap above them that does not depend on `L`. For `κ > 0`, `b ≥ 0` and

`J > -J_*`, `J_* = (κ / 8) (κ / (κ + 4 b))³`,

the two properties are equivalent. Therefore there is one number `l`, `0.5504 ≤ l ≤ 0.8`, such
that for `b = 2|β|` and all these `J`, in particular for `J = 0`, the toric code in a field has
topological order on the whole space if and only if `κ < l |β|`.

*Proof.* Every eigenvector with energy below `E₀ - J L² + 4 (J + J_*)`, `E₀` the lowest energy of
the gauge theory, satisfies `A_v = 1` for all `v` (`LGT.Z2.physical_of_lt_starThreshold`). So a
gap `g` of the gauge theory gives the gap `min(g, 4 (J + J_*))` on the whole space. The converse
holds for every `J`, since the four levels lie in the gauge theory.

See §1 of `docs/conjectures/toric_code_critical_point.md` for the corollary for `J > 0`. The
definition of topological order contains the condition that the four states have `A_v = 1` and
given values of the 't Hooft loops. It is not claimed that every four-dimensional space of low
energy has this form.

## Main results

* `LGT.Z2.toricCodeOrder_iff_topologicalOrder`: the equivalence.
* `LGT.Z2.exists_toricCodeOrder_iff`: the common critical ratio.
-/

noncomputable section

namespace LGT.Z2

open GroupElement

variable {κ b J : ℝ}

/-- **Restriction to the gauge theory.** If the toric code in a field has topological order on the
whole space, for some `J` of either sign, then so has the gauge theory. -/
theorem HasToricCodeOrder.hasTopologicalOrder (h : HasToricCodeOrder κ b J) :
    HasTopologicalOrder κ b := by
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := h
  refine ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, E, ψ, hli, h1, hψ, hlo⟩ := h L hL
  have hp (s) := (physical_iff_stars _).mpr (hψ s).1
  refine ⟨E₀ + J * L ^ 2, fun s ↦ E s + J * L ^ 2, ψ, hli,
    congrArg (· + J * (L : ℝ) ^ 2) h1, fun s ↦ ⟨hp s, ?_, (hψ s).2.2.1,
      by linarith [(hψ s).2.2.2.1], by linarith [(hψ s).2.2.2.2]⟩, ?_⟩
  · have he := (hψ s).2.1
    rw [toricCodeFieldHamiltonian_physical κ b J (hp s), sub_eq_iff_eq_add] at he
    rw [he, Complex.ofReal_add, add_smul]
  · intro φ hφ hn μ hμ
    obtain ⟨x, hx, hle, hspan⟩ := hlo φ hn (μ - ((J * L ^ 2 : ℝ) : ℂ)) (by
      rw [toricCodeFieldHamiltonian_physical κ b J hφ, hμ]
      module)
    exact ⟨x + J * L ^ 2, by rw [Complex.ofReal_add, ← hx, sub_add_cancel], by linarith,
      fun hlt ↦ hspan (by linarith)⟩

/-- **From the gauge theory to all states.** For `κ > 0`, `b ≥ 0` and `J > -J_*`, topological
order of the gauge theory implies that of the toric code in a field on the whole space. If the
gauge theory has the gap `g`, the proof gives the smaller one of `g` and
`4 (J + starThreshold κ b)`. -/
theorem HasTopologicalOrder.hasToricCodeOrder (h : HasTopologicalOrder κ b)
    (hκ : 0 < κ) (hb : 0 ≤ b) (hJ : -starThreshold κ b < J) :
    HasToricCodeOrder κ b J := by
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := h
  refine ⟨C, c, min g (4 * (J + starThreshold κ b)), hc, lt_min hg (by linarith),
    max 2 L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨hL, hL₀⟩ := max_le_iff.mp hL
  obtain ⟨E₀, E, ψ, hli, h1, hψ, hlo⟩ := h L hL₀
  have h₀ := isGroundState_signs (κ := κ) (b := b) (E₀ := E₀) (hψ 1).1 (hli.ne_zero 1)
    (by rw [(hψ 1).2.1, h1]) (fun φ hp hf μ he ↦ by
      obtain ⟨x, hx, hle, -⟩ := hlo φ hp hf μ he
      exact ⟨x, hx, hle⟩)
  refine ⟨E₀ - J * L ^ 2, fun s ↦ E s - J * L ^ 2, ψ, hli,
    congrArg (· - J * (L : ℝ) ^ 2) h1, fun s ↦
      ⟨(physical_iff_stars _).mp (hψ s).1, ?_, (hψ s).2.2.1,
      by linarith [(hψ s).2.2.2.1], by linarith [(hψ s).2.2.2.2]⟩, ?_⟩
  · rw [toricCodeFieldHamiltonian_physical κ b J (hψ s).1, (hψ s).2.1, Complex.ofReal_sub]
    module
  · intro φ hf μ hμ
    obtain ⟨x, rfl⟩ := toricCode_eigenvalue_real hf hμ
    refine ⟨x, rfl, ?_, ?_⟩
    · simpa using toricCode_energy_of_stars hL hκ hb hJ.le h₀ hf hμ ∅ (by simp)
    · intro hlt
      rw [← min_add_add_left, lt_min_iff] at hlt
      have hp := physical_of_lt_starThreshold hL hκ hb hJ.le h₀ hμ hlt.2
      rw [toricCodeFieldHamiltonian_physical κ b J hp, sub_eq_iff_eq_add, ← add_smul,
        ← Complex.ofReal_add] at hμ
      obtain ⟨y, hy, -, hspan⟩ := hlo φ hp hf _ hμ
      have he := Complex.ofReal_injective hy
      exact hspan (by linarith [hlt.1])

/-- For `κ > 0`, `b ≥ 0` and `J > -J_*` the toric code in a field has topological order on the
whole Hilbert space if and only if the gauge theory has. -/
theorem toricCodeOrder_iff_topologicalOrder (hκ : 0 < κ) (hb : 0 ≤ b)
    (hJ : -starThreshold κ b < J) : HasToricCodeOrder κ b J ↔ HasTopologicalOrder κ b :=
  ⟨HasToricCodeOrder.hasTopologicalOrder, fun h ↦ h.hasToricCodeOrder hκ hb hJ⟩

/-- **A common critical point.** There is `l` with `344/625 ≤ l ≤ 4/5` such that for `a > 0`,
`β < 0` and `b = 2|β|` the gauge theory has topological order if and only if `a < l |β|`, and the
same holds for the toric code in a field on the whole space for every `J > -J_*`, in particular
for `J = 0`. See §1 of `docs/conjectures/toric_code_critical_point.md`. -/
theorem exists_toricCodeOrder_iff :
    ∃ l : ℝ, 344 / 625 ≤ l ∧ l ≤ 4 / 5 ∧
      ∀ {a β : ℝ}, 0 < a → β < 0 →
        (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
        ∀ J : ℝ, -starThreshold a (2 * |β|) < J →
          (HasToricCodeOrder a (2 * |β|) J ↔ a < l * |β|) := by
  obtain ⟨l, hl, hu, h⟩ := exists_topologicalOrder_iff_infrared
  refine ⟨l, hl, hu, fun ha hβ ↦ ⟨(h ha hβ).1, fun J hJ ↦ ?_⟩⟩
  exact (toricCodeOrder_iff_topologicalOrder ha (by positivity) hJ).trans (h ha hβ).1

end LGT.Z2

end
