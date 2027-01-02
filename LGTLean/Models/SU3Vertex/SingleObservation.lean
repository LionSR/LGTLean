/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BandReversal
import LGTLean.Models.SU3Vertex.LoopShooting
import LGTLean.Models.SU3Vertex.TwoBoundaryValues

/-!
# One coordinate determines every eigenvector with positive eigenvalue

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`. In the sector with
`n + 2` kets, `Q.lift s n t ξ = ∑ j, ξ_j (e_j - e_{j+1})` maps `ℂ^(n+1)` bijectively onto the
orthogonal complement of the one-dimensional kernel of `C_T`, and
`N • C_T (Q.lift s n t ξ) = Q.lift s n t (A B ξ)`. Here `A = Q.mat false n t` and
`B = Q.mat true n t` are the real five-diagonal matrices of `T_A T_A†` and `T_B T_B†`, with
denominators cleared, in chains of `n + 1` signed kets, which have `t` unpaired determinants for `A`
and `t + 1` for `B`. Their off-diagonal entries are nonpositive, and `N = Q.totalScale n t > 0`.

Main result: let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). If
`v ∈ ℂ^(n+1)` satisfies `A B v = r v` with a real `r > 0` and `v_k = 0`, then `v = 0`. So every
eigenspace of `A B` for a positive eigenvalue has dimension at most one. The coordinate `k`
depends neither on the eigenvalue nor on `t`.

The proof. By permuting the three counts of each triple and reversing the chain one may assume that
both triples are nondecreasing and `∑ Q.x ≤ ∑ Q.y` (`Q.Arranged`). Put `σ = √r` and
`T = Q.stepScale n t`. The bound for the absolute column sums gives `σ ≤ T²`. The shooting criterion
for pairs of five-diagonal matrices (`Net/InversePositive/ShootingCriterion.lean`), whose hypotheses
are verified in `LoopShooting.lean`, then excludes a nonzero solution with vanishing first
coordinate.

In the statements, `PerronFor (Fin (n + 1))` is the Perron–Frobenius theorem for nonnegative
matrices of this order, proved as `perronFor`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.sampleEnd` — the index `k`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.sample_zero` — an eigenvector with `v_k = 0` vanishes.
* `LGT.SU3Vertex.LoopChart.LoopChain.rank_realLevel_le_one` — the eigenspaces have dimension at
  most one.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

variable {r : ℝ} {v : Fin (n + 1) → ℂ}

/-- If `A B v = r v` with `v ≠ 0` and `r` real, then `√r ≤ T²`, where `T = Q.stepScale n t`. -/
theorem level_bound (pf : PerronFor (Fin (n + 1))) (hv : v ≠ 0)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) :
    √r ≤ Q.stepScale n t ^ 2 := by
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, (le_abs_self _).trans ?_⟩
  obtain ⟨hu, hz⟩ := split_eigen he
  by_cases h : (fun i ↦ (v i).re) = 0
  · apply Q.product_bound n t pf _ hz
    intro h'
    exact hv (funext fun i ↦ Complex.ext (congrFun h i) (congrFun h' i))
  exact Q.product_bound n t pf h hu

/-- Let both triples be nondecreasing and `∑ Q.x ≤ ∑ Q.y` (`Q.Arranged`). If `A B v = r v`, `r > 0`
and `v_0 = 0`, then `v = 0`. -/
theorem arranged_zero (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged) (hr : 0 < r)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v)
    (hb : v 0 = 0) : v = 0 := by
  by_contra hv
  have hs := Real.sqrt_pos_of_pos hr
  have hu := Q.level_bound n t pf hv he
  have hl : ColumnLimit (Q.mat false n t) (Q.mat true n t) (√r ^ 2) := by
    rw [Real.sq_sqrt hr.le]
    exact complex_column_limit hv he
  have h := (Q.shooting_pair n t pf).complex_endpoint hs hu
    (Q.stops false n t pf hq hs hu hl) (Q.stops true n t pf hq hs hu hl)
    (Q.start_endpoint n t pf hq hl) (u := v)
  rw [Real.sq_sqrt hr.le] at h
  exact hv (h he hb)

/-- If `∑ Q.x ≤ ∑ Q.y`, `A B v = r v`, `r > 0` and `v_0 = 0`, then `v = 0`. -/
theorem forward_zero (pf : PerronFor (Fin (n + 1)))
    (hq : ∑ i, Q.x i ≤ ∑ i, Q.y i) (hr : 0 < r)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v)
    (hb : v 0 = 0) : v = 0 := by
  obtain ⟨R, hx, hy, h₁, h₂, hm⟩ := Q.sorted_version
  refine R.arranged_zero n t pf ⟨hx, hy, by rwa [h₁, h₂]⟩ hr ?_ ?_
  · rw [product, hm, hm]
    exact he
  · exact hb

/-- The index `k` of a coordinate that is nonzero on all eigenvectors of `A B` with positive
eigenvalue: `0` if `∑ Q.x ≤ ∑ Q.y`, and `n` otherwise. -/
def sampleEnd : Fin (n + 1) := if ∑ i, Q.x i ≤ ∑ i, Q.y i then 0 else Fin.last n

/-- If `A B v = r v` with a real `r > 0` and `v_k = 0` at `k = Q.sampleEnd n`, then `v = 0`. -/
theorem sample_zero (pf : PerronFor (Fin (n + 1))) (hr : 0 < r)
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v)
    (hb : v (Q.sampleEnd n) = 0) : v = 0 := by
  unfold sampleEnd at hb
  split_ifs at hb with h
  · exact Q.forward_zero n t pf h hr he hb
  · have hh := Q.reverse.forward_zero n t pf (le_of_not_ge h) hr
      (Q.reverse_eigen n t he) (by rwa [Function.comp_apply, Fin.rev_zero])
    funext i
    simpa using congrFun hh i.rev

/-- The coordinate `v ↦ v_k` at `k = Q.sampleEnd n`, as a linear functional on `ℂ^(n+1)`. -/
def observation : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (Q.sampleEnd n)

/-- The coordinate `v ↦ v_k` is injective on the eigenspace of `A B` for a real eigenvalue
`r > 0`. -/
theorem observation_injective (pf : PerronFor (Fin (n + 1))) (hr : 0 < r) :
    Function.Injective ((Q.observation n).comp (Q.realLevel n t r).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  exact Subtype.ext (Q.sample_zero n t pf hr (Module.End.mem_eigenspace_iff.mp z.property)
    (LinearMap.mem_ker.mp hz))

/-- The eigenspace of `A B` for a real eigenvalue `r > 0` has dimension at most one. -/
theorem rank_realLevel_le_one (pf : PerronFor (Fin (n + 1))) (hr : 0 < r) :
    Module.finrank ℂ (Q.realLevel n t r) ≤ 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (Q.observation_injective n t pf hr)

end LGT.SU3Vertex.LoopChart.LoopChain

end
