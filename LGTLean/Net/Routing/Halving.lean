/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Difference

/-!
# One halving step for difference maps along chains

Let `a i 0, …, a i (m i)` be disjoint chains of sites, each site with a label in `G`. Let `sub`
and `cut` be operations on `G` with `cut (sub x y) (sub x z) = sub y z` (`Difference G`); in a
group one may take `x⁻¹ y` for both. The aim is the map that replaces the label `x (j + 1)` by
`sub (x j) (x (j + 1))` for every edge `j` of every chain, where at the first edge the left
argument is replaced by its image under a boundary map `B i`. It is the composition of three
simpler maps:

* `F` computes the differences on the even edges `j = 2 t`, whose ends are the odd positions;
* `H` computes the differences on the coarse chain of the even positions `a i (2 t)`, so the
  position `2 t + 2` receives `sub (x (2 t)) (x (2 t + 2))`;
* `K` applies `cut` on the odd edges `j = 2 t + 1`, which turns this label and
  `sub (x (2 t)) (x (2 t + 1))` at the position `2 t + 1` into `sub (x (2 t + 1)) (x (2 t + 2))`.

The sequence uses no additional sites, and no commutativity. If pairs of positions at distance at
most `2 ^ (k + 1)` are allowed on the chains, then pairs at distance at most `2 ^ k` are allowed
on the coarse chains.

## Main definitions

* `ManyBody.Reversible.Chain.first`, `ManyBody.Reversible.Chain.last`: the even and the odd edges.
* `ManyBody.Reversible.Chain.halve`: the coarse chain.

## Main results

* `ManyBody.Reversible.Chain.merge`: the composition `K ∘ H ∘ F` is the difference map on all
  edges.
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

variable {B : I → G → G} {D : Difference G}

/-- The even numbers smaller than `n`: the edges updated in the first pass. -/
def first (n : ℕ) := (range n).filter fun j ↦ j % 2 = 0

/-- The odd numbers smaller than `n`: the edges updated in the last pass. -/
def last (n : ℕ) := (range n).filter fun j ↦ ¬ j % 2 = 0

/-- The chain of the even positions `a i (2 j)`. -/
def halve (a : I → ℕ → V) (i : I) (j : ℕ) : V := a i (2 * j)

omit [Fintype V] [DecidableEq V] [Fintype I] in
/-- If pairs of positions at distance at most `2 ^ (k + 1)` are allowed on disjoint chains of
lengths `m i`, then the chains of the even positions are disjoint, have lengths `m i / 2`, and
allow pairs at distance at most `2 ^ k`. -/
theorem Segments.halve (h : Segments a m (k + 1) A) :
    Segments (halve a) (fun i ↦ m i / 2) k A where
  inj {i j u v} hu hv eq := by
    have hh := h.inj (i := i) (j := j) (u := 2 * u) (v := 2 * v) (by omega) (by omega) eq
    exact ⟨hh.1, by simpa using hh.2⟩
  near i u v hv hu hk := by
    apply h.near i (2 * u) (2 * v) (by omega) (by omega)
    rw [pow_succ]
    omega

omit [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] in
/-- Let `F` write the differences on the even edges, `H` the differences on the chains of even
positions, and let `K` apply `cut` on the odd edges. Then `K ∘ H ∘ F` writes the differences on
all edges, with the boundary map `B i` at the first edge of each chain. -/
theorem merge (hfit : Segments a m (k + 1) A)
    (hF : Edits a (fun i ↦ first (m i)) (D.edge B) F)
    (hH : Edits (halve a) (fun i ↦ range (m i / 2)) (D.edge B) H)
    (hK : Edits a (fun i ↦ last (m i)) (fun _ _ ↦ D.cut) K) :
    Edits a (fun i ↦ range (m i)) (D.edge B) (K ∘ H ∘ F) := by
  have even (x) (i : I) (j : ℕ) (hj : j ≤ m i) (he : j % 2 = 0) :
      F x (a i j) = x (a i j) := by
    refine hF.other hfit (fun _ ↦ filter_subset ..) x i j hj ?_
    intro t ht
    have := (mem_filter.1 ht).2
    omega
  have odd (x) (i : I) (j : ℕ) (hj : j < m i) (he : j % 2 = 0) :
      H x (a i (j + 1)) = x (a i (j + 1)) := by
    apply hH.keep
    intro u v hv eq
    have := mem_range.1 hv
    have h' : 2 * (v + 1) ≤ m u := by omega
    have := (hfit.inj hj h' eq).2
    omega
  constructor
  · intro x i j hj
    dsimp only [Function.comp_apply]
    have hl := mem_range.1 hj
    by_cases he : j % 2 = 0
    · rw [hK.other hfit (fun _ ↦ filter_subset ..) _ i _ hl (by
        intro t ht
        have := (mem_filter.1 ht).2
        omega), odd _ _ _ hl he, hF.set _ _ _ (mem_filter.2 ⟨hj, he⟩)]
    have hx : j = 2 * (j / 2) + 1 := by omega
    let t := j / 2
    have hm : 2 * t < m i := by omega
    have h2 : t < m i / 2 := by omega
    rw [hK.set _ _ _ (mem_filter.2 ⟨hj, he⟩), hx,
      odd _ _ _ hm (by omega), hF.set _ _ _ (mem_filter.2 ⟨mem_range.2 hm, by omega⟩)]
    change D.cut (D.edge B i (2 * t) _ _) (H (F x) (a i (2 * t + 1 + 1))) = _
    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega]
    have hs := hH.set (F x) i t (mem_range.2 h2)
    simp only [halve, even _ i (2 * t) hm.le (by omega),
      even _ i (2 * (t + 1)) (by omega) (by omega)] at hs
    rw [hs]
    simp only [Difference.edge, operand, Nat.mul_eq_zero, Nat.succ_ne_zero,
      OfNat.ofNat_ne_zero, false_or, ↓reduceIte]
    exact D.cancel _ _ _
  intro x v hv
  dsimp only [Function.comp_apply]
  rw [hK.keep _ _ (fun i j hj ↦ hv i j (mem_filter.1 hj).1), hH.keep,
    hF.keep _ _ (fun i j hj ↦ hv i j (mem_filter.1 hj).1)]
  intro i j hj
  have := mem_range.1 hj
  unfold halve
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
  exact hv _ _ (mem_range.2 (by omega))

end ManyBody.Reversible.Chain

end
