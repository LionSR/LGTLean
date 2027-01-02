/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Bands

/-!
# A gapped band described by eigenfunctions

Let `H` be a Hermitian matrix indexed by a finite set `n` of configurations. Here functions
`ψ i : n → ℂ` with the scalar product `star (ψ i) ⬝ᵥ ψ j` are compared with vectors of the Euclidean
space `EuclideanSpace ℂ n`.

`LGT.IsGappedVacua H v E₀ s Δ` says that the vectors `v i` are orthonormal, that their span is
invariant under `H`, that the energies on the span lie in `[E₀, E₀ + s]`, and that the energies on
the orthogonal complement are at least `E₀ + Δ`. We derive it from a statement about eigenfunctions:
the `ψ i` are orthonormal eigenfunctions with eigenvalues within `δ` of `e`, and every eigenfunction
outside their span has an eigenvalue at least `e + g`. Then the property holds with `E₀ = e - δ`,
whenever `2 δ ≤ s` and `Δ ≤ g + δ`.

## Main results

* `LGT.IsGappedVacua.of_eigenfunctions`: the statement above.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.IsGappedVacua

variable {n ι : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {ψ : ι → n → ℂ}

omit [Fintype n] [DecidableEq n] in
/-- A vector of `EuclideanSpace ℂ n` lies in the span of the vectors with the coordinates `ψ i` if
and only if its coordinate function lies in the span of the functions `ψ i`. -/
theorem ofLp_mem_span_iff {x : EuclideanSpace ℂ n} :
    x.ofLp ∈ Submodule.span ℂ (Set.range ψ) ↔
      x ∈ Submodule.span ℂ (Set.range (fun i ↦ WithLp.toLp 2 (ψ i))) := by
  let e := (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm
  change _ ↔ x ∈ Submodule.span ℂ (Set.range (e.toLinearMap ∘ ψ))
  rw [Set.range_comp, ← Submodule.map_span, Submodule.mem_map]
  exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨u, hu, he⟩ ↦ he ▸ hu⟩

/-- Let `H` be Hermitian, let the `ψ i` be orthonormal eigenfunctions with eigenvalues within `δ` of
`e`, and let every eigenfunction outside their span have an eigenvalue at least `e + g`. If
`2 δ ≤ s` and `Δ ≤ g + δ`, then the `ψ i` span a band with energies in `[e - δ, e - δ + s]`, and all
energies on the orthogonal complement are at least `e - δ + Δ`. -/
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
