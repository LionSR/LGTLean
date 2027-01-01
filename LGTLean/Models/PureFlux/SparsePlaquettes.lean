/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Reduction.UniformTrotter.CommutingUnitaries

/-!
# The flows of the plaquettes of a lattice are sparse

A plaquette `p` is a closed path of a lattice; its flow `w_p : E → ℤ` counts how often it follows
every link, with sign. If every link lies in at most `n` plaquettes, each passing it at most once,
and the plaquettes have at most `q` links, the family `(w_p)` is sparse in the sense of
`LGT.UniformTrotter.IsSparse`, the only property of the lattice that the bounds of the product
formula for `U(1)` gauge theory use, with and without matter.
-/

namespace LGT

namespace PureFlux

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {n q : ℕ}

/-- The flows of the plaquettes are sparse: at most `n` plaquettes at a link, at most `q` links in
a plaquette. -/
theorem isSparse_flow (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq : ∀ p, (plaq p).2.length ≤ q) :
    UniformTrotter.IsSparse (fun p ↦ (plaq p).2.flow) n q where
  abs_le_one := hflow
  sum_left_le e := by
    calc ∑ p, |(plaq p).2.flow e| ≤ ∑ p, if (plaq p).2.flow e ≠ 0 then 1 else 0 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs with h
          · exact hflow p e
          · rw [not_not] at h
            simp [h]
      _ = ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℤ) := by
          rw [Finset.sum_boole]
      _ ≤ n := by exact_mod_cast hn e
  sum_right_le p := ((plaq p).2.sum_abs_flow_le_length).trans (by exact_mod_cast hq p)

end PureFlux

end LGT
