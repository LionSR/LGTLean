/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointStationary

/-!
# An eigenvector in a set that is stable under small steps

Let `M = ∑_i w_i G_i`, with `w_i ≥ 0`, be a symmetric operator on real functions on a finite set.
Let `S` be a nonempty set of vectors whose closure is compact and does not contain zero. Suppose
that for every `i`, every `0 < s < 1` and every `x ∈ S` the vector `x + s G_i x` is a multiple of an
element of `S`. Then the closure of `S` contains an eigenvector of `M`.

The Rayleigh quotient has a maximizer `h` in the closure. Its derivatives in the directions `G_i h`
are nonpositive, and their sum with the coefficients `w_i` is a positive multiple of the energy
variance, which therefore vanishes.

## Main results

* `LGT.Ising.Boundary.exists_stationary`: the existence of an eigenvector.
-/

open Filter Finset Topology

noncomputable section

namespace LGT.Ising.Boundary

variable {α I : Type*} [Fintype α] [Fintype I]

/-- Let `M = ∑_i w_i G_i` be symmetric with `w_i ≥ 0`, and let `S` be a nonempty set of vectors with
a compact closure that does not contain zero. If for `x ∈ S`, `0 < s < 1` and every `i` the vector
`x + s G_i x` is a multiple of an element of `S`, then the closure of `S` contains an eigenvector of
`M`. -/
theorem exists_stationary (S : Set (α → ℝ)) (hS : IsCompact (closure S))
    (hne : S.Nonempty) (h₀ : ∀ x ∈ closure S, x ≠ 0)
    (M : Module.End ℝ (α → ℝ)) (hs : ∀ x y, x ⬝ᵥ M y = M x ⬝ᵥ y)
    (G : I → Module.End ℝ (α → ℝ)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ x, M x = ∑ i, w i • G i x)
    (hg : ∀ i x, x ∈ S → ∀ s : ℝ, 0 < s → s < 1 →
      ∃ y ∈ S, ∃ c : ℝ, x + s • G i x = c • y) :
    ∃ h ∈ closure S, ∃ r : ℝ, M h = r • h := by
  have hc : IsCompact (closure (S ×ˢ S)) := by
    rw [closure_prod_eq]
    exact hS.prod hS
  have hz (z) (h : z ∈ closure (S ×ˢ S)) : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    rw [closure_prod_eq] at h
    exact ⟨h₀ _ h.1, h₀ _ h.2⟩
  have hd (i) (z) (h : z ∈ S ×ˢ S) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      ∃ v ∈ S ×ˢ S, ∃ c d : ℝ, z.1 + s • G i z.1 = c • v.1 ∧ z.2 + s • G i z.2 = d • v.2 := by
    obtain ⟨x, hx, c, hc⟩ := hg i z.1 h.1 s hs hs'
    obtain ⟨y, hy, d, hd⟩ := hg i z.2 h.2 s hs hs'
    exact ⟨(x, y), ⟨hx, hy⟩, c, d, hc, hd⟩
  obtain ⟨z, hz, r, _, hr, _⟩ := exists_joint_stationary (S ×ˢ S) hc
    (hne.prod hne) hz M hs G w hw he hd
  rw [closure_prod_eq] at hz
  exact ⟨z.1, hz.1, r, hr⟩

end LGT.Ising.Boundary
