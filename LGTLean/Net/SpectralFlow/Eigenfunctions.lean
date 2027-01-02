/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Bands

/-!
# Spectral bands in the configuration representation

A list of orthonormal eigenfunctions, a splitting estimate and a bound on all other
eigenvalues imply the quadratic-form gap used by spectral transport. The energy window
may straddle the reference energy.

This belongs with the low-energy spectral theory in QICLean once its interface settles.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.IsGappedVacua

variable {n ι : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {ψ : ι → n → ℂ}

omit [Fintype n] [DecidableEq n] in
/-- The linear span in the Euclidean norm agrees with the configuration-space span. -/
theorem ofLp_mem_span_iff {x : EuclideanSpace ℂ n} :
    x.ofLp ∈ Submodule.span ℂ (Set.range ψ) ↔
      x ∈ Submodule.span ℂ (Set.range (fun i ↦ WithLp.toLp 2 (ψ i))) := by
  let e := (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm
  change _ ↔ x ∈ Submodule.span ℂ (Set.range (e.toLinearMap ∘ ψ))
  rw [Set.range_comp, ← Submodule.map_span, Submodule.mem_map]
  exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨u, hu, he⟩ ↦ he ▸ hu⟩

/-- An interval of radius `δ` about `e`, with all other energies at least `e+g`,
gives a band of width `s` above `e-δ` and a threshold of `Δ` whenever
`2δ ≤ s` and `Δ ≤ g+δ`. -/
theorem of_eigenfunctions [Finite ι] [DecidableEq ι] {e δ s g Δ : ℝ} {E : ι → ℝ}
    (hH : H.IsHermitian)
    (ho : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hE : ∀ i, H *ᵥ ψ i = (E i : ℂ) • ψ i ∧ |E i - e| ≤ δ)
    (hgap : ∀ f : n → ℂ, f ≠ 0 → ∀ r : ℝ, H *ᵥ f = (r : ℂ) • f →
      f ∈ Submodule.span ℂ (Set.range ψ) ∨ e + g ≤ r)
    (hw : 2 * δ ≤ s) (hg : Δ ≤ g + δ) :
    IsGappedVacua H (fun i ↦ WithLp.toLp 2 (ψ i)) (e - δ) s Δ := by
  refine of_eigenvectors (E := E) hH (orthonormal_iff_ite.2 ?_) ?_ ?_ ?_ ?_
  · intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact ho i j
  · exact fun i ↦ WithLp.ofLp_injective 2 (hE i).1
  · intro i
    linarith [(abs_le.1 (hE i).2).1]
  · intro i
    linarith [(abs_le.1 (hE i).2).2]
  · intro y hy r hr
    have hne : y.ofLp ≠ 0 := fun h ↦ hy (by rw [(WithLp.ofLp_eq_zero 2).1 h]; exact zero_mem _)
    have h := (hgap y.ofLp hne r (congrArg WithLp.ofLp hr)).resolve_left
      (mt ofLp_mem_span_iff.mp hy)
    linarith

end LGT.IsGappedVacua

end
