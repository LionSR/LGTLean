/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FundamentalGroup
import LGTLean.Models.Schwinger.Defs
import LGTLean.Realization.HolonomyDerivative

/-!
# The open chain as a rooted tree

The open chain with the sites `0, …, L` is a tree. With the root at the site `0`, the path to the
site `n` follows the links `0, …, n - 1`, and the parallel transport to `n` in the configuration
`u` is the product `u_0 u_1 ⋯ u_{n-1}` of the link variables to the left of `n`.

Source: arXiv:1805.05190, `tranf`, line 627, and `thetamod`, line 227.

## Main definitions

* `LGT.Schwinger.chainTree` — the open chain with the root `0`.

## Main results

* `LGT.Schwinger.transport_chainTree` — the transport is the ordered partial product.
* `LGT.Schwinger.flow_chainTree` — the path to `n` follows the link `e` exactly when `e < n`.
-/

noncomputable section

namespace LGT

namespace Schwinger

variable {L : ℕ}

variable (L) in
/-- The path from the site `0` to the site `n` of the open chain. -/
def chainPath (n : Fin (L + 1)) : (chain L).Path 0 n :=
  Fin.induction (motive := fun n ↦ (chain L).Path 0 n) (.nil 0)
    (fun e p ↦ p.append (.forward (Λ := chain L) e (.nil _))) n

@[simp]
theorem chainPath_zero : chainPath L 0 = .nil 0 :=
  rfl

theorem chainPath_succ (e : Fin L) :
    chainPath L e.succ = (chainPath L e.castSucc).append (.forward (Λ := chain L) e (.nil _)) :=
  Fin.induction_succ _ _ _

variable (L) in
/-- **The open chain as a tree with the root `0`.** -/
def chainTree : (chain L).SpanningTree where
  root := 0
  links := Set.univ
  path := chainPath L
  word_path_mem v := by
    rw [Set.image_univ, FreeGroup.closure_range_of]
    exact Subgroup.mem_top _
  word_path_mul e _ := by
    rw [chainPath_succ, Lattice.Path.word_append, Lattice.Path.word_forward, Lattice.Path.word_nil,
      mul_one]

theorem mem_links_chainTree (e : Fin L) : e ∈ (chainTree L).links :=
  Set.mem_univ e

/-- **The parallel transport to the site `n`** is the product of the link variables to the left of
`n`. Source: arXiv:1805.05190, `tranf`, line 627. -/
theorem transport_chainTree {G : Type*} [Group G] (u : Fin L → G) :
    (chainTree L).transport u = Fin.partialProd u := by
  funext n
  induction n using Fin.induction with
  | zero => exact (Fin.partialProd_zero u).symm
  | succ e ih =>
    rw [Fin.partialProd_succ, ← ih]
    exact (chainTree L).transport_dst u (mem_links_chainTree e)

/-- The path to the site `n` follows the link `e` once if `e` is to the left of `n`, and does not
follow it otherwise. -/
theorem flow_chainTree (n : Fin (L + 1)) (e : Fin L) :
    ((chainTree L).path n).flow e = if e.castSucc < n then 1 else 0 := by
  induction n using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have h := (chainTree L).flow_path_dst (mem_links_chainTree i) e
    refine h.trans ?_
    rw [ih, Pi.single_apply]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    split_ifs <;> omega

end Schwinger

end LGT

end
