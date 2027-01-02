/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Halving

/-!
# Depth and number of gates of difference maps along chains

Let `V` be a finite set of sites with a finite set `G` of labels at each site, and let
`a i 0, …, a i (m i)`, for `i` in a finite type `I`, be disjoint chains of sites of length
`m i ≤ n`. Let pairs of sites at distance at most `2 ^ k` along a chain be cells of cost at most
one of the circuit geometry `Γ`. Let `D : Difference G` consist of operations `sub` and `cut`,
injective in the second argument, with `cut (sub x y) (sub x z) = sub y z`, such as `x⁻¹ y` in a
group. The map

    x (a i (j + 1)) ↦ sub (x (a i j)) (x (a i (j + 1)))   for all edges j < m i,

with the left argument replaced by its image under `B i` at `j = 0`, is realized by a unitary
circuit with

    depth ≤ n / 2 ^ k + 2 k,   number of gates ≤ ∑ i, (2 m i - m i / 2 ^ k),

where the quotients are those of natural numbers. So gates of longer range reduce the depth, and
the number of gates is at most twice the number of edges. No additional sites are used. The
inverse map computes partial products along the chains, with the same depth and number of gates.

The proof is an induction on `k`. For `k = 0` the edges are updated one after the other from the
end of the chain. One halving step adds a layer before and a layer after the difference map on the
even positions.

## Main definitions

* `ManyBody.Reversible.Chain.depth`, `ManyBody.Reversible.Chain.work`: the two bounds.

## Main results

* `ManyBody.Reversible.Chain.Segments.parallel`: chains of different lengths.
* `ManyBody.Reversible.Chain.Fits.scan`: chains of equal length.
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

/-- The bound `n / 2 ^ k + 2 k` on the depth for chains with `n` edges and `k` halving steps, with
the quotient of natural numbers. -/
def depth (n k : ℕ) : ℕ := n / 2 ^ k + 2 * k

/-- The bound `2 n - n / 2 ^ k` on the number of gates for one chain with `n` edges and `k`
halving steps, with the quotient of natural numbers. -/
def work (n k : ℕ) : ℕ := 2 * n - n / 2 ^ k

@[simp] theorem depth_zero (n : ℕ) : depth n 0 = n := by simp [depth]

@[simp] theorem work_zero (n : ℕ) : work n 0 = n := by
  simp only [work, pow_zero, Nat.div_one]
  omega

/-- The bound on the number of gates is at most twice the number of edges. -/
theorem work_le (n k : ℕ) : work n k ≤ 2 * n := Nat.sub_le _ _

private theorem sum_work (n k : ℕ) :
    (first n).card + (work (n / 2) k + (last n).card) ≤ work n (k + 1) := by
  have hh : (first n).card + (last n).card = n := by
    rw [first, last, card_filter_add_card_filter_not, card_range]
  simp only [work, pow_succ', ← Nat.div_div_eq_div_mul]
  have := Nat.div_le_self (n / 2) (2 ^ k)
  omega

/-- **Difference maps on chains of different lengths.** Let the disjoint chains
`a i 0, …, a i (m i)` have length at most `n`, and let pairs at distance at most `2 ^ k` along a
chain be cells of cost at most one. Then the map that replaces the label at every `a i (j + 1)`
with `j < m i` by its difference from the label at `a i j`, with the boundary map `B i` at the
first edge, is realized in depth `n / 2 ^ k + 2 k` with at most `∑ i, (2 m i - m i / 2 ^ k)`
gates. -/
theorem Segments.parallel (hfit : Segments a m k A) (hn : ∀ i, m i ≤ n)
    (hΓ : HasBlocks Γ (Pair A)) (D : Difference G) (B : I → G → G) :
    ∃ F : Config 𝕏 → Config 𝕏, Costed Γ (depth n k) (∑ i, work (m i) k) F ∧
      Edits a (fun i ↦ range (m i)) (D.edge B) F := by
  induction k generalizing a m n with
  | zero =>
    simpa only [depth_zero, work_zero, card_range] using
      hfit.pass (d := n) (f := D.edge B) hΓ (T := fun i ↦ range (m i))
        (fun _ ↦ Subset.refl _) (fun _ t ↦ n - (t + 1))
        (fun i _ h ↦ Nat.sub_lt (Nat.zero_lt_of_lt ((mem_range.1 h).trans_le (hn i)))
          (Nat.succ_pos _))
        (fun i _ _ h ↦ by have := (mem_range.1 h).trans_le (hn i); omega)
        (fun _ _ _ _ ↦ D.sub_inj _)
  | succ k ih =>
    obtain ⟨F, hc, hF⟩ := hfit.pass (d := 1) (f := D.edge B) hΓ (T := fun i ↦ first (m i))
      (fun _ ↦ filter_subset ..) (fun _ _ ↦ 0) (fun _ _ _ ↦ by decide) (fun _ _ h h' ↦ by
        have := (mem_filter.1 h).2
        have := (mem_filter.1 h').2
        omega) (fun _ _ _ _ ↦ D.sub_inj _)
    obtain ⟨H, hd, hH⟩ := ih (n := n / 2) hfit.halve (fun i ↦ Nat.div_le_div_right (hn i))
    obtain ⟨K, he, hK⟩ := hfit.pass (d := 1) (f := fun _ _ ↦ D.cut) hΓ
      (T := fun i ↦ last (m i)) (fun _ ↦ filter_subset ..) (fun _ _ ↦ 0)
      (fun _ _ _ ↦ by decide) (fun _ _ h h' ↦ by
        have := (mem_filter.1 h).2
        have := (mem_filter.1 h').2
        omega) (fun _ _ _ _ ↦ D.cut_inj _)
    refine ⟨_, (hc.then_do (hd.then_do he)).mono ?_ ?_,
      merge (F := F) (K := K) (H := H) hfit hF hH hK⟩
    · simp only [depth, pow_succ', ← Nat.div_div_eq_div_mul]
      omega
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ sum_work _ _

/-- For disjoint chains `a i 0, …, a i n` of equal length, on which pairs at distance at most
`2 ^ k` are cells of cost at most one, the difference map with the boundary maps `B i` at the first
edges is realized in depth `n / 2 ^ k + 2 k` with at most `|I| (2 n - n / 2 ^ k)` gates. -/
theorem Fits.scan (hfit : Fits a n k A) (hΓ : HasBlocks Γ (Pair A))
    (D : Difference G) (B : I → G → G) :
    ∃ F : Config 𝕏 → Config 𝕏,
      Costed Γ (depth n k) (Fintype.card I * work n k) F ∧
      Writes a (range n) (D.edge B) F := by
  simpa only [sum_const, card_univ, smul_eq_mul] using
    hfit.parallel (n := n) (fun _ ↦ le_rfl) hΓ D B

end ManyBody.Reversible.Chain

end
