/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldBulk
import LGTLean.Examples.IsingBoundary.FieldThermal

/-!
# The residual magnetization and its vanishing at the onset, as a hypothesis

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`).

Let `m_{L,T}(u)` be the thermal expectation of the spin at the origin in the field `u` at inverse
temperature `T` (`siteThermal`). The residual magnetization at `(a, b)` is obtained by taking the
limits `T → ∞`, then `L → ∞` along odd widths `L = 2n + 1`, then `u ↓ 0`.
`IsResidualMagnetization a b M` says that these limits exist and give `M`. If they exist, then
`M > 0` holds exactly if there is residual order, a lower bound on finite squares that is uniform in
small fields (`ResidualOrder a b`).

`VanishingAtOnset b` is the statement that the limits exist for all `a ≥ 0` and that the residual
magnetization is zero at the infimum of the couplings `a` for which it is positive. This is a result
of the literature. Here it is only used as a hypothesis, and no Lean proof of it is asserted. The
consequence drawn from it is that residual order at `a` implies residual order at some smaller
coupling.

The source is Björnberg, arXiv:1405.6946v2, equations (1)–(3) and Theorem 1.1 at inverse temperature
infinity in dimension two. For the positive-field limit on periodic squares see also Björnberg and
Grimmett, arXiv:0901.0328v2, §6, equation (6.1). The notation in the first source is λ = a, δ = b, γ
= u. The spin basis interchanges the diagonal and transverse Pauli matrices. The additive scalar in
the Hamiltonian cancels in the ratio of traces.

## Main definitions

* `LGT.Ising.Boundary.IsResidualMagnetization`: the residual magnetization as an iterated limit.
* `LGT.Ising.Boundary.VanishingAtOnset`: the hypothesis that it vanishes at its onset.

## Main results

* `LGT.Ising.Boundary.IsResidualMagnetization.order_iff`: residual order means `M > 0`.
* `LGT.Ising.Boundary.VanishingAtOnset.smaller`: residual order at a smaller coupling.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

/-- The number `M` is the residual magnetization at the bond coupling `a` and the transverse field
`b`: the iterated limit of the thermal expectation of the spin at the origin on periodic squares of
width `2n + 1`, as first the inverse temperature tends to infinity, then `n → ∞`, and then the
longitudinal field `u` decreases to zero. -/
def IsResidualMagnetization (a b M : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, Tendsto m (𝓝[>] 0) (𝓝 M) ∧ ∀ u > 0, ∃ d : ℕ → ℝ,
    Tendsto d atTop (𝓝 (m u)) ∧ ∀ n : ℕ,
      Tendsto (siteThermal (2 * n + 1) a b u) atTop (𝓝 (d n))

/-- The hypothesis that for every `a ≥ 0` the residual magnetization `M a` exists and that `M`
vanishes at the infimum of `{a ≥ 0 | M a > 0}`. This is the input from arXiv:1405.6946v2, Theorem
1.1 with (3), and arXiv:0901.0328v2, equation (6.1). It is not proved here. -/
def VanishingAtOnset (b : ℝ) : Prop :=
  ∃ M : ℝ → ℝ, (∀ a ≥ 0, IsResidualMagnetization a b (M a)) ∧
    M (sInf {a | 0 ≤ a ∧ 0 < M a}) = 0

variable {a b M : ℝ}

/-- If the residual magnetization `M` at `(a, b)` exists and `b > 0`, then there is residual order
if and only if `M > 0`. -/
theorem IsResidualMagnetization.order_iff (h : IsResidualMagnetization a b M)
    (hb : 0 < b) : ResidualOrder a b ↔ 0 < M := by
  obtain ⟨m, hm, hl⟩ := h
  constructor
  · rintro ⟨ε, hε, he⟩
    refine hε.trans_le (ge_of_tendsto hm ?_)
    filter_upwards [he, self_mem_nhdsWithin] with u hu hu'
    obtain ⟨d, hd, hd'⟩ := hl u hu'
    refine ge_of_tendsto_of_frequently hd (hu.mono ?_)
    rintro n ⟨j, hj, hj'⟩
    exact hj'.trans_eq (tendsto_nhds_unique (tendsto_siteThermal hb hj) (hd' n))
  intro hp
  refine ⟨M / 2, by positivity, ?_⟩
  filter_upwards [hm.eventually_const_lt (show M / 2 < M by linarith), self_mem_nhdsWithin]
    with u hu hu'
  obtain ⟨d, hd, hd'⟩ := hl u hu'
  refine (hd.eventually_const_lt hu).frequently.mono fun n hn ↦ ?_
  let A := isHermitian_addField
    (isHermitian_twistedMatrix (l := 2 * n + 1) (fun _ ↦ 1) a b) spinTotal u
  obtain ⟨j, hj⟩ := Finite.exists_max A.eigenvalues
  exact ⟨j, hj, hn.le.trans_eq (tendsto_nhds_unique (hd' n) (tendsto_siteThermal hb hj))⟩

/-- Suppose that the residual magnetization vanishes at its onset and `b > 0`. If there is residual
order at `a ≥ 0`, then there is residual order at some `c` with `0 ≤ c < a`. -/
theorem VanishingAtOnset.smaller (h : VanishingAtOnset b) (hb : 0 < b)
    (ha : 0 ≤ a) (ho : ResidualOrder a b) : ∃ c, 0 ≤ c ∧ c < a ∧ ResidualOrder c b := by
  obtain ⟨M, hM, hcrit⟩ := h
  let S := {c | 0 ≤ c ∧ 0 < M c}
  have hm := ((hM a ha).order_iff hb).mp ho
  have haS : a ∈ S := ⟨ha, hm⟩
  by_contra! hno
  have he : sInf S = a := by
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ haS)
      (le_csInf ⟨a, haS⟩ (fun c hc ↦ ?_))
    exact le_of_not_gt fun hlt ↦ hno c hc.1 hlt (((hM c hc.1).order_iff hb).mpr hc.2)
  change M (sInf S) = 0 at hcrit
  rw [he] at hcrit
  exact hm.ne' hcrit

end LGT.Ising.Boundary
