/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldSize
import LGTLean.Examples.IsingBoundary.FieldTrial

/-!
# Long-range order implies a residual magnetization on odd squares

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`). `fieldDensity L a b u j = L⁻² ⟨v_j, S v_j⟩` is the magnetization per
site in the normalized eigenvector `v_j` of `M_u`.

Suppose that on arbitrarily large squares the ground state `v` at zero field satisfies
`‖S v‖² ≥ ε L⁴`, which is long-range order. Then for all sufficiently small `u > 0` there are
arbitrarily large squares of odd width on which the magnetization per site in the field `u` is at
least `ε/32`. This conclusion is called residual order (`ResidualOrder a b`). To obtain an odd width
one passes, if necessary, from width `L` to width `L + 1`, which changes the lowest energies by
`O(L)` only.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations. If the criterion holds, the
magnetization per site is at most `C u` on all large squares, so there is no residual order.

## Main definitions

* `LGT.Ising.Boundary.ResidualOrder`: a uniform lower bound on the magnetization for small fields.

## Main results

* `LGT.Ising.Boundary.density_of_order`: the lower bound on the magnetization on one square.
* `LGT.Ising.Boundary.residual_of_order`: long-range order implies residual order.
* `LGT.Ising.Boundary.no_residual_of_criterion`: the finite criterion excludes residual order.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L N : ℕ} [NeZero L] [NeZero N] {a b ε u : ℝ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕐" => (Fin 2 → ZMod N) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal
local notation "𝕄'" => isHermitian_twistedMatrix (l := N) (fun _ ↦ 1) a b
local notation "ℍ'" => isHermitian_addField (𝕄') spinTotal

/-- Let `a ≥ 0`, `b, u, ε > 0` and `L ≤ N ≤ L + 1`. If the ground state `v` at zero field on the
square of width `L` satisfies `‖S v‖² ≥ ε L⁴`, and if `2b ≤ ε u L⁴` and `96 (4a + u) ≤ ε u L`, then
the magnetization per site in the field `u` on the square of width `N` is at least `ε/32`. -/
theorem density_of_order (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hε : 0 < ε)
    (h : L ≤ N) (hn : N ≤ L + 1) {i : 𝕌} {j : 𝕐}
    (hi : ∀ k, (𝕄).eigenvalues k ≤ (𝕄).eigenvalues i)
    (hj : ∀ k, (ℍ' u).eigenvalues k ≤ (ℍ' u).eigenvalues j)
    (hp : ε * ((L : ℝ) ^ 2) ^ 2 ≤ ∑ U, (spinTotal U * (𝕄).eigenfunction i U) ^ 2)
    (hc : 2 * b ≤ ε * u * ((L : ℝ) ^ 2) ^ 2)
    (hl : 96 * (4 * a + u) ≤ ε * u * L) :
    ε / 32 ≤ fieldDensity N a b u j := by
  obtain ⟨i', hi'⟩ := Finite.exists_max (𝕄').eigenvalues
  obtain ⟨j', hj'⟩ := Finite.exists_max (ℍ u).eigenvalues
  have hn' : (N : ℝ) ≤ 2 * L := by
    have := NeZero.pos L
    exact_mod_cast show N ≤ 2 * L by omega
  have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg L)
  have he := (abs_le.mp (zero_top_distance ha hb h hn hi hi')).2
  have he' := (abs_le.mp (field_top_distance ha hb hu.le h hn hj' hj)).1
  have hr := field_rise hb hu hi hj' hp hc
  have hx := field_excess (𝕄') spinTotal u hi' j
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hn' 2)
    (mul_pos hε hu).le
  have := NeZero.pos N
  rw [fieldDensity, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hu
  linarith only [he, he', hr, hx, hs, hl', mul_pos hu (show (0 : ℝ) < L by
    exact_mod_cast NeZero.pos L)]

/-- There is `ε > 0` such that for all sufficiently small `u > 0` there are infinitely many odd
widths `2n + 1` for which the magnetization per site in some ground state in the field `u` is at
least `ε`. Here `a` is the bond coupling and `b` the transverse field. -/
def ResidualOrder (a b : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ᶠ n : ℕ in atTop,
    let A := isHermitian_addField
      (isHermitian_twistedMatrix (l := 2 * n + 1) (fun _ ↦ 1) a b) spinTotal u
    ∃ j, (∀ k, A.eigenvalues k ≤ A.eigenvalues j) ∧ ε ≤ fieldDensity (2 * n + 1) a b u j

/-- For `a ≥ 0` and `b = −2β > 0`, the finite criterion `HasFiniteCriterion a β` excludes residual
order. -/
theorem no_residual_of_criterion (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β)
    (hb : b = -(2 * β)) : ¬ ResidualOrder a b := by
  obtain ⟨C, hc, M, hm⟩ := exists_density_bound ha hβ h hb
  rintro ⟨ε, hε, he⟩
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, u < ε / C :=
    (gt_mem_nhds (div_pos hε hc) : Set.Iio (ε / C) ∈ 𝓝 (0 : ℝ)) |>
      fun h ↦ nhdsWithin_le_nhds h
  obtain ⟨u, hfreq, hsmall, hu⟩ := (he.and (hs.and self_mem_nhdsWithin)).exists
  obtain ⟨n, ⟨j, hj, hv⟩, hn⟩ := (hfreq.and_eventually (eventually_ge_atTop M)).exists
  have hh := hv.trans (hm (2 * n + 1) (by omega) u hu j hj)
  exact ((lt_div_iff₀ hc).mp hsmall).not_ge (by rwa [mul_comm])

/-- Let `a ≥ 0` and `b, ε > 0`. If for infinitely many `L` a normalized ground state `v` at zero
field satisfies `‖S v‖² ≥ ε L⁴`, then there is residual order. -/
theorem residual_of_order (ha : 0 ≤ a) (hb : 0 < b) (hε : 0 < ε)
    (ho : ∃ᶠ L : ℕ in atTop, ∀ [NeZero L],
      let A := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
      ∃ i, (∀ k, A.eigenvalues k ≤ A.eigenvalues i) ∧
        ε * ((L : ℝ) ^ 2) ^ 2 ≤ ∑ U, (spinTotal U * A.eigenfunction i U) ^ 2) :
    ResidualOrder a b := by
  refine ⟨ε / 32, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  rw [frequently_atTop]
  intro n
  obtain ⟨K, hk⟩ := exists_nat_gt ((2 * b + 96 * (4 * a + u)) / (ε * u))
  obtain ⟨L, hL, h₁, h₂⟩ := (ho.and_eventually
    ((eventually_ge_atTop (2 * n + 1)).and (eventually_ge_atTop K))).exists
  have hl : 0 < L := by omega
  have : NeZero L := ⟨hl.ne'⟩
  obtain ⟨i, hi, hp⟩ := hL
  let m := L / 2
  have hm : L ≤ 2 * m + 1 := by unfold m; omega
  have hm' : 2 * m + 1 ≤ L + 1 := by unfold m; omega
  have he := (div_lt_iff₀ (mul_pos hε hu)).mp (hk.trans_le (Nat.cast_le.mpr h₂))
  have hl' : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have hc : 2 * b ≤ ε * u * ((L : ℝ) ^ 2) ^ 2 := by
    have hpow : (L : ℝ) ≤ ((L : ℝ) ^ 2) ^ 2 := by
      rw [← pow_mul]
      exact le_self_pow₀ hl' (by norm_num)
    linarith only [he, ha, hu, mul_le_mul_of_nonneg_left hpow (mul_pos hε hu).le]
  let A := isHermitian_addField
    (isHermitian_twistedMatrix (l := 2 * m + 1) (fun _ ↦ 1) a b) spinTotal u
  obtain ⟨j, hj⟩ := Finite.exists_max A.eigenvalues
  exact ⟨m, by unfold m; omega, j, hj, density_of_order ha hb hu hε hm hm' hi hj hp hc
    (by linarith only [he, hb])⟩

end LGT.Ising.Boundary
