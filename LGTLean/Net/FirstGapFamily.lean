/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FirstGap

/-!
# The distance of the two lowest energies below a family of levels

Let `T` be a linear map on a complex vector space whose two lowest eigenvalues, counted with
multiplicity, have the distance `δ` (`LGT.HasFirstGap ⊤ T δ`). Let `ψ i` be a finite family of at
least two linearly independent eigenvectors with eigenvalues within `ε` of a real number `E₀`, and
let every eigenvector outside of their span have a real eigenvalue of at least `E₀`. Then `δ ≤ 2 ε`
(`LGT.HasFirstGap.le_of_family`).
-/

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- **Several low levels**: if at least two linearly independent eigenvectors `ψ i` have eigenvalues
within `ε` of `E₀`, and every eigenvector outside of their span has a real eigenvalue of at least
`E₀ + g` with `g ≥ 0`, then the distance of the two lowest eigenvalues of `T` is at most `2 ε`. -/
theorem HasFirstGap.le_of_family {T : Module.End ℂ A} {δ : ℝ} (H : HasFirstGap ⊤ T δ) {ι : Type*}
    [Fintype ι] {ψ : ι → A} (hli : LinearIndependent ℂ ψ) {E : ι → ℝ} {E₀ ε g : ℝ}
    (hψ : ∀ i, T (ψ i) = (E i : ℂ) • ψ i ∧ |E i - E₀| ≤ ε) (hg : 0 ≤ g)
    (hgap : ∀ φ, φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range ψ) ∨ E₀ + g ≤ x)) {i j : ι} (hij : i ≠ j) :
    δ ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hψ i).2
  refine H.le_of_levels (E := E₀) (ψ₀ := ψ i) (ψ₁ := ψ j) trivial trivial (hli.ne_zero i)
    (fun h1 ↦ ?_) (hψ i).1 (hψ j).1 (by linarith [(abs_le.1 (hψ i).2).2])
    (by linarith [(abs_le.1 (hψ j).2).2]) fun φ _ hφ x hx ↦ ?_
  · refine hli.notMem_span_image (s := {i}) (x := j) (by simpa using hij.symm) ?_
    rwa [Set.image_singleton]
  · obtain ⟨y, hy, h1⟩ := hgap φ hφ _ hx
    have hy' : x = y := by exact_mod_cast hy
    rcases h1 with h1 | h1
    · -- the energy is one of the levels
      obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
      have h2 : ∑ i, (z i * ((E i : ℂ) - x)) • ψ i = 0 := by
        have h3 : T (∑ i, z i • ψ i) = (x : ℂ) • ∑ i, z i • ψ i := by rw [hz, hx]
        rw [map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, (hψ i).1, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      have h3 := Fintype.linearIndependent_iff.1 hli _ h2
      obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hφ (by rw [← hz]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcon i, zero_smul])
      have h4 : (E k : ℂ) = x := sub_eq_zero.1 ((mul_eq_zero.1 (h3 k)).resolve_left hk)
      have h5 : E k = x := by exact_mod_cast h4
      linarith [(abs_le.1 (hψ k).2).1]
    · linarith

end LGT

end
