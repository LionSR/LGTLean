/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Scan

/-!
# The cost of a map that is a difference map along chains

Let `a i 0, …, a i (m i)`, for `i` in a finite type `I`, be disjoint chains of sites of length
`m i ≤ n`, in a system with a finite set `G` of labels at each site. Let pairs at distance at most
`2 ^ k` along a chain be cells of cost at most one of the circuit geometry. Let `D : Difference G`
be a difference operation, such as `x⁻¹ y` in a group, and let `D.edge B i j x y` be the
difference of `x` and `y`, with `x` replaced by `B i x` at the first edge `j = 0`.

Suppose that a given map `F` of configurations satisfies

    F x (a i (j + 1)) = D.edge B i j (x (a i j)) (x (a i (j + 1)))   for j < m i,

and keeps the labels at all other sites. These conditions determine `F`, so the circuit for the
difference map realizes `F`, in depth `n / 2 ^ k + 2 k` and with at most
`∑ i, (2 m i - m i / 2 ^ k)` gates.

## Main results

* `ManyBody.Reversible.Chain.Segments.refine_cost`: chains of different lengths.
* `ManyBody.Reversible.Chain.Fits.cost`: chains of equal length.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.Routing
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible.Chain

variable {V G I : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop} {d n k : ℕ}

local notation "𝕏" => (fun _ : V ↦ G)

variable {a : I → ℕ → V} {m : I → ℕ} {T : I → Finset ℕ}
  {F H K : Config (fun _ : V ↦ G) →
  Config (fun _ : V ↦ G)} {f : I → ℕ → G → G → G}

/-- Let the disjoint chains `a i 0, …, a i (m i)` have length at most `n` and pairs at distance at
most `2 ^ k` be cells of cost at most one. If `F` replaces the label at every `a i (j + 1)` with
`j < m i` by its difference from the label at `a i j`, with the boundary map `B i` at the first
edge, and keeps all other labels, then `F` is realized in depth `n / 2 ^ k + 2 k` with at most
`∑ i, (2 m i - m i / 2 ^ k)` gates. -/
theorem Segments.refine_cost (hfit : Segments a m k A) (hn : ∀ i, m i ≤ n)
    (hΓ : HasBlocks Γ (Pair A))
    (D : Difference G) (B : I → G → G)
    (hs : ∀ x i j, j < m i →
      F x (a i (j + 1)) = D.edge B i j (x (a i j)) (x (a i (j + 1))))
    (hk : ∀ x v, (∀ i j, j < m i → v ≠ a i (j + 1)) → F x v = x v) :
    Costed Γ (depth n k) (∑ i, work (m i) k) F := by
  obtain ⟨H, hc, he⟩ := hfit.parallel hn hΓ D B
  suffices h : H = F by rwa [h] at hc
  funext x v
  by_cases h : ∀ i j, j < m i → v ≠ a i (j + 1)
  · rw [he.keep x v (fun i j hj ↦ h i j (mem_range.1 hj)), hk x v h]
  push Not at h
  obtain ⟨i, j, hj, rfl⟩ := h
  rw [he.set _ _ _ (mem_range.2 hj), hs _ _ _ hj]

/-- For disjoint chains `a i 0, …, a i n` of equal length, a map that replaces the label at every
`a i (j + 1)` with `j < n` by its difference from the label at `a i j`, with the boundary map `B i`
at the first edge, and keeps all other labels is realized in depth `n / 2 ^ k + 2 k` with at most
`|I| (2 n - n / 2 ^ k)` gates, if pairs at distance at most `2 ^ k` along a chain are cells of cost
at most one. -/
theorem Fits.cost (hfit : Fits a n k A) (hΓ : HasBlocks Γ (Pair A))
    (D : Difference G) (B : I → G → G)
    (hs : ∀ x i j, j < n →
      F x (a i (j + 1)) = D.edge B i j (x (a i j)) (x (a i (j + 1))))
    (hk : ∀ x v, (∀ i j, j < n → v ≠ a i (j + 1)) → F x v = x v) :
    Costed Γ (depth n k) (Fintype.card I * work n k) F := by
  simpa only [sum_const, card_univ, smul_eq_mul] using
    hfit.refine_cost (n := n) (fun _ ↦ le_rfl) hΓ D B (F := F) hs hk

end ManyBody.Reversible.Chain

end
