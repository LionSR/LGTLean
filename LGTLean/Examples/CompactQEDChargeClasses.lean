/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDIntegralGradient
import LGTLean.Gauge.BinaryFlux

/-!
# A finite family of spectra for all integer charges

Consider the untruncated Hamiltonian of arXiv:1503.02312v2, line 726,
with static charges as in lines 749–752. Modulo a common additive
constant, the spectrum depends only on the class of the charges modulo
integer Laplacians. Every class has a representative of the form
`div z` with `z` taking only the values zero and one.

This is a deduction from the electric translation law and the graph
case of arXiv:1701.01051v3, Theorems 1.2.1 and 4.3.1. On a given
finite graph it suffices to study at most `2 ^ |E|` charge patterns,
irrespective of the sizes of the original charges. Each sector still
has all its integer electric fluxes. The bound counts representatives
with repetitions. It gives no estimate uniform in the size of the graph.
-/

open scoped lp

noncomputable section

namespace LGT.CompactQED

open Compression ZNLimit FluxTail

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype P] (Λ : Lattice V E) (pl : P → Σ v, Λ.Path v v) (g : ℝ) {q : V → ℤ}

/-- One binary representative and one electric shift suffice for the
static energy and the entire sequence of min–max bounds at once. -/
theorem exists_binary_spectrum (hq : ∃ u : E → ℤ, Λ.divergence u = q) :
    ∃ (z : E → ℤ) (φ : V → ℤ), (∀ e, z e = 0 ∨ z e = 1) ∧
      Λ.divergence (z + Λ.intGradient φ) = q ∧
      let c := (hopData Λ pl g).diag (z + Λ.intGradient φ) - (hopData Λ pl g).diag z
      staticPotential Λ pl g q = staticPotential Λ pl g (Λ.divergence z) + c ∧
      ∀ (k : ℕ) (a : ℝ),
        a + c ∈ minMaxBounds (hamiltonianKS Λ pl g) {x | ∀ v, Λ.divergence x v = q v} k ↔
          a ∈ minMaxBounds (hamiltonianKS Λ pl g)
            {x | ∀ v, Λ.divergence x v = Λ.divergence z v} k := by
  obtain ⟨u, rfl⟩ := hq
  obtain ⟨z, φ, hz, hd⟩ := Λ.exists_binary_flux u
  refine ⟨z, φ, hz, (funext hd).symm, ?_⟩
  rw [funext hd]
  have hw (e : E) : Λ.intGradient φ e = φ (Λ.src e) - φ (Λ.dst e) := rfl
  exact ⟨staticPotential_add_gradient hw, fun k a ↦ mem_minMaxBounds_add_gradient_iff hw a⟩

omit [Fintype V] in
/-- All realized charge sectors have the same lower bound on the gap
above a single ground vector if and only if the sectors represented by
binary fluxes do. The gap here is the quadratic form bound on the
finite-support core. The binary list includes the zero field. -/
theorem all_gaps_iff_binary [Finite V] (Δ : ℝ) :
    (∀ q : V → ℤ, (∃ u : E → ℤ, Λ.divergence u = q) →
      ∃ (Ω : ℓ²(E → ℤ, ℂ)) (a : ℝ), (hopData Λ pl g).IsGappedGroundStateOn
        {x | ∀ v, Λ.divergence x v = q v} Ω a Δ) ↔
    (∀ z : E → ℤ, (∀ e, z e = 0 ∨ z e = 1) →
      ∃ (Ω : ℓ²(E → ℤ, ℂ)) (a : ℝ), (hopData Λ pl g).IsGappedGroundStateOn
        {x | ∀ v, Λ.divergence x v = Λ.divergence z v} Ω a Δ) := by
  refine ⟨fun h z _ ↦ h _ ⟨z, rfl⟩, ?_⟩
  rintro h _ ⟨u, rfl⟩
  obtain ⟨z, φ, hz, hd⟩ := Λ.exists_binary_flux u
  obtain ⟨Ω, a, hΩ⟩ := h z hz
  rw [funext hd]
  exact ⟨_, _, gap_translate (w := Λ.intGradient φ) (φ := φ) (fun _ ↦ rfl) hΩ⟩

end LGT.CompactQED
