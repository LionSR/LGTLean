/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Example: the sum Gauss law of the atomic simulator and its staggered sign change

In the first cold-atom proposal for compact QED the atomic interactions produce a Gauss law with
a sum instead of a divergence: at the vertex `(m, n)` of the square lattice the constraint is
`G = δ¹_{m,n} + δ²_{m,n} + δ¹_{m-1,n} + δ²_{m,n-1} - Δ_{m,n}`, all four incident links with the
same sign. The canonical transformation `E^k_{m,n} = (-1)^{m+n} δ^k_{m,n}`,
`q_{m,n} = (-1)^{m+n} Δ_{m,n}` turns it into the Gauss law of compact QED: `G` becomes
`(-1)^{m+n}` times `div E - q`.

The argument uses only that the sign `σ(v) = (-1)^{m+n}` changes along every link, so it holds on
every bipartite lattice: for a sign `σ : V → ℤ` with `σ(v)² = 1` and `σ(dst e) = -σ(src e)`, and
the field `E_e = σ(src e) δ_e` read from the source of every link, the sum Gauss law is
`σ(v) (div E (v) - q(v))` with `q = σ Δ`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1838–1850 (`eq:modgauss`,
`eq:cantrans`).

## Main results

* `LGT.SumGaussLaw.sumGauss_eq` — the sum Gauss law is `σ (div E - q)`.
* `LGT.SumGaussLaw.sumGauss_eq_zero_iff` — the two constraints have the same solutions.
-/

namespace LGT

namespace SumGaussLaw

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E)

/-- The sum Gauss law at `v`: the sum of `δ` over all links at `v`, minus `Δ(v)`. A link with
both ends at `v` is counted twice. Source: arXiv:1503.02312v2, `eq:modgauss`. -/
def sumGauss (δ : E → ℤ) (Δ : V → ℤ) (v : V) : ℤ :=
  (∑ e, if Λ.src e = v then δ e else 0) + (∑ e, if Λ.dst e = v then δ e else 0) - Δ v

/-- The divergence Gauss law at `v`: outgoing minus incoming flux, minus the charge. -/
def divGauss (Eflux : E → ℤ) (q : V → ℤ) (v : V) : ℤ :=
  (∑ e, if Λ.src e = v then Eflux e else 0) - (∑ e, if Λ.dst e = v then Eflux e else 0) - q v

variable {Λ} {σ : V → ℤ} (hσ : ∀ v, σ v * σ v = 1) (hlink : ∀ e, σ (Λ.dst e) = -σ (Λ.src e))
include hσ hlink

/-- **The canonical transformation of the source**: with `E_e = σ(src e) δ_e` and `q = σ Δ`, the
sum Gauss law is `σ (div E - q)`. Source: arXiv:1503.02312v2, `eq:cantrans`. -/
theorem sumGauss_eq (δ : E → ℤ) (Δ : V → ℤ) (v : V) :
    sumGauss Λ δ Δ v = σ v * divGauss Λ (fun e ↦ σ (Λ.src e) * δ e) (fun w ↦ σ w * Δ w) v := by
  have hsrc : ∀ e, (if Λ.src e = v then δ e else 0) =
      σ v * (if Λ.src e = v then σ (Λ.src e) * δ e else 0) := by
    intro e
    split_ifs with h
    · rw [h, ← mul_assoc, hσ, one_mul]
    · rw [mul_zero]
  have hdst : ∀ e, (if Λ.dst e = v then δ e else 0) =
      -(σ v * (if Λ.dst e = v then σ (Λ.src e) * δ e else 0)) := by
    intro e
    split_ifs with h
    · have hs : σ (Λ.src e) = -σ v := by rw [← h, hlink, neg_neg]
      rw [hs]
      linear_combination (-δ e) * hσ v
    · rw [mul_zero, neg_zero]
  simp only [sumGauss, divGauss]
  rw [Finset.sum_congr rfl fun e _ ↦ hsrc e, Finset.sum_congr rfl fun e _ ↦ hdst e,
    ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  linear_combination (Δ v) * hσ v

/-- The sum Gauss law and the divergence Gauss law have the same solutions. -/
theorem sumGauss_eq_zero_iff (δ : E → ℤ) (Δ : V → ℤ) (v : V) :
    sumGauss Λ δ Δ v = 0 ↔
      divGauss Λ (fun e ↦ σ (Λ.src e) * δ e) (fun w ↦ σ w * Δ w) v = 0 := by
  rw [sumGauss_eq hσ hlink]
  constructor
  · intro h
    have := congrArg (σ v * ·) h
    simp only [mul_zero, ← mul_assoc, hσ, one_mul] at this
    exact this
  · intro h
    rw [h, mul_zero]

end SumGaussLaw

end LGT
