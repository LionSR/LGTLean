/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.InfraredUpperBound
import LGTLean.Examples.Z2Square.ToricChargeEnergy

/-!
# The critical ratio on the full toric-code Hilbert space

The corollary in §1 of `docs/conjectures/toric_code_critical_point.md`
gives four low levels at positive star coupling on one side of the
critical point. Here we prove the converse for every star coupling and
extend the forward implication to a range containing zero. In particular
one obtains the same critical ratio with or without a Gauss-law penalty.

Topological order here includes the star and winding labels in
`HasToricCodeOrder`. We make no claim that a general four-dimensional
low-energy space must carry these labels.
-/

noncomputable section

namespace LGT.Z2

open GroupElement

variable {κ b J : ℝ}

/-- **Restriction to the physical space.** The four star-invariant levels
and the gap above them survive the restriction, for every sign of `J`. -/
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

/-- **Lifting to all link states.** If the physical levels have a gap `g`
above them, the proof gives the smaller of `g` and `4 (J + starThreshold κ b)`
as a gap on the full space. -/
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

/-- The order on the whole Hilbert space is equivalent to the physical
order when the charge reward is sufficiently small. -/
theorem toricCodeOrder_iff_topologicalOrder (hκ : 0 < κ) (hb : 0 ≤ b)
    (hJ : -starThreshold κ b < J) : HasToricCodeOrder κ b J ↔ HasTopologicalOrder κ b :=
  ⟨HasToricCodeOrder.hasTopologicalOrder, fun h ↦ h.hasToricCodeOrder hκ hb hJ⟩

/-- **A common critical point**, including the unpenalized Hamiltonian.
The critical ratio and its enclosure are those of the gauge theory.
See §1 of `docs/conjectures/toric_code_critical_point.md`. -/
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
