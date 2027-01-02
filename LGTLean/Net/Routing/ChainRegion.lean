/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Supported
import LGTLean.Net.Routing.Scan

/-!
# Simultaneous updates and difference maps supported on a region

Let `V` be a finite set of sites, each with the finite set `G` of basis labels, and let every pair
allowed by a relation `A` be a cell of cost at most one of the circuit geometry `Γ`
(`HasBlocks Γ (Pair A)`). `Localized Γ S d n F` says that a unitary circuit of depth at most `d`
and gate count at most `n` maps each basis state `|x⟩` to `|F x⟩`, and that its matrix acts only
on the sites in `S`.

* Let finitely many operations `i ∈ T` replace the label at a target `t i` by
  `f i (x (s i)) (x (t i))`, where every `f i g` is injective, `A (t i) (s i)` holds, the sources
  `s i` are pairwise distinct, the targets are pairwise distinct, and no source is a target. If all
  sources and targets lie in `S`, then the combined map is localized on `S`, in depth one with at
  most `|T|` gates.
* Let `a i 0, …, a i n` be disjoint chains of sites in `S`, one for each `i` in a finite type `I`,
  on which sites at distance at most `2 ^ k` along the chain are allowed pairs
  (`Chain.Fits a n k A`). The map that replaces the label at `a i (j + 1)` by the difference of the
  labels at `a i j` and `a i (j + 1)`, with a boundary map `B i` applied to the label at `a i 0`, is
  localized on `S`, in depth `n / 2 ^ k + 2 k` with at most `|I| (2 n - n / 2 ^ k)` gates.

Both circuits are those obtained without the condition on the support, which is then read off from
the map.

## Main results

* `ManyBody.Reversible.local_stream`, `ManyBody.Reversible.Chain.Fits.localized`.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.Routing
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

variable {V G I : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop} {d n k : ℕ}

local notation "𝕏" => (fun _ : V ↦ G)

variable {S : Finset V}

/-- Let the operations `i ∈ T` have pairwise distinct sources `s i ∈ S` and pairwise distinct
targets `t i ∈ S`, with no source equal to a target and with `A (t i) (s i)`, and let every
`f i g` be injective. The map that replaces the label at each `t i` by `f i (x (s i)) (x (t i))`
and keeps all others is realized in depth one with at most `|T|` gates by a unitary supported on
`S`. -/
theorem local_stream {J : Type} (hΓ : HasBlocks Γ (Pair A)) (T : Finset J) (s t : J → V)
    (f : J → G → G → G) (hs : Set.InjOn s T) (ht : Set.InjOn t T)
    (ha : ∀ i ∈ T, A (t i) (s i))
    (ho : ∀ i ∈ T, ∀ j ∈ T, s i ≠ t j)
    (hf : ∀ i ∈ T, ∀ x, Function.Injective (f i x))
    (hR : ∀ i ∈ T, s i ∈ S ∧ t i ∈ S) :
    ∃ F : Config 𝕏 → Config 𝕏, Localized Γ S 1 T.card F ∧
      (∀ x i, i ∈ T → F x (t i) = f i (x (s i)) (x (t i))) ∧
      ∀ x v, (∀ i ∈ T, v ≠ t i) → F x v = x v := by
  obtain ⟨F, hc, he, hk⟩ := stream (d := 1) hΓ T s t (fun _ ↦ 0) f hs ht ha
    (fun _ _ ↦ by decide) (fun i hi j hj h ↦ (ho i hi j hj h).elim) hf
  refine ⟨F, hc.localize ?_ ?_, he, hk⟩
  · exact fun v hv x ↦ hk x v fun i hi h ↦ hv (h.symm ▸ (hR i hi).2)
  intro v hv x y eq
  by_cases hh : ∀ i ∈ T, v ≠ t i
  · rw [hk x _ hh, hk y _ hh, eq v hv]
  push Not at hh
  obtain ⟨i, hi, rfl⟩ := hh
  rw [he x i hi, he y i hi, eq _ hv, eq _ (hR i hi).1]

/-- Let `a i 0, …, a i n` be disjoint chains of sites in `S`, with sites at distance at most
`2 ^ k` along a chain allowed as pairs. The map that replaces the label at every `a i (j + 1)` by
its difference `D` from the label at `a i j`, with the boundary map `B i` applied to the label at
`a i 0`, is realized in depth `n / 2 ^ k + 2 k` with at most `|I| (2 n - n / 2 ^ k)` gates by a
unitary supported on `S`. -/
theorem Chain.Fits.localized {a : I → ℕ → V} (hfit : Chain.Fits a n k A)
    (hΓ : HasBlocks Γ (Pair A)) (D : Chain.Difference G) (B : I → G → G)
    (hR : ∀ i j, j ≤ n → a i j ∈ S) :
    ∃ F : Config 𝕏 → Config 𝕏,
      Localized Γ S (Chain.depth n k) (Fintype.card I * Chain.work n k) F ∧
      Chain.Writes a (range n) (D.edge B) F := by
  obtain ⟨F, hc, he⟩ := hfit.scan hΓ D B
  refine ⟨F, hc.localize ?_ ?_, he⟩
  · exact fun v hv x ↦ he.keep x v fun i j hj h ↦ hv (h.symm ▸ hR i _ (mem_range.1 hj))
  intro v hv x y eq
  by_cases hh : ∀ i j, j ∈ range n → v ≠ a i (j + 1)
  · rw [he.keep x _ hh, he.keep y _ hh, eq v hv]
  push Not at hh
  obtain ⟨i, j, hj, rfl⟩ := hh
  rw [he.set x i j hj, he.set y i j hj, eq _ hv, eq _ (hR _ _ (mem_range.1 hj).le)]

end ManyBody.Reversible

end
