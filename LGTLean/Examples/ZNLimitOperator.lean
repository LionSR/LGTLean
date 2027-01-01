/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNLimit

/-!
# The `ℤ_N` Hamiltonian tends to the Kogut–Susskind Hamiltonian, as operators

Reduction modulo `N` carries a finitely supported wave function `x` of the integer fluxes to the
wave function `x mod N` of the `ℤ_N` theory, `|l⟩ ↦ |l mod N⟩`; it is isometric on `x` once `N` is
large (`LGT.ZNLimit.injOn_reduce`). With the scaling `λ = g² / δ²` and the plaquette coupling
`1 / g²` of `LGTLean.Models.PureFlux.ZNLimit`, for every such `x`

  `‖(H_N + λ |E|) (x mod N) - (H_KS x) mod N‖ → 0` as `N → ∞`,

in the norm of `ℓ²(ℤ_N^E)`: the `ℤ_N` Hamiltonians converge to `H_KS` on its domain of finitely
supported wave functions, with no cutoff on the flux. The plaquette terms agree exactly for every
`N`, since they shift the flux by an integer flow; only the electric terms differ.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 856–866 (the
Hamiltonian of the `ℤ_N` theory, whose terms "tend to the Abelian Kogut–Susskind Hamiltonian as
`N → ∞`"), and `eq:abKS` (line 726). The source leaves the scaling of the couplings unstated; see
`docs/paper-gaps/zcr16_zn_large_n_limit.tex`.

## Main results

* `LGT.ZNLimit.hamiltonianZN_mapDomain` — the two Hamiltonians for a fixed `N`.
* `LGT.ZNLimit.tendsto_hamiltonianZN` — the limit `N → ∞`.
-/

namespace LGT

namespace ZNLimit

open AbelianFlux Real Filter Topology

variable {E : Type*} [Fintype E] [DecidableEq E] {V : Type*} [Fintype V] [DecidableEq V]
  (Λ : Lattice V E) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

/-- **The two Hamiltonians for a fixed `N`**: on the reduction of an integer wave function modulo
`N`, `H_N + λ |E|` acts as `H_KS` minus the electric error. -/
theorem hamiltonianZN_mapDomain (N : ℕ) [NeZero N] (g lam : ℝ) (x : (E → ℤ) →₀ ℂ) :
    (hamiltonianZN Λ plaq N lam (g ^ 2)⁻¹ + ((lam * Fintype.card E : ℝ) : ℂ) • 1)
        (x.mapDomain (reduce E N)) =
      (hamiltonianKS Λ plaq g x -
        diagEnd (fun l ↦ (electricError N g lam l : ℂ)) x).mapDomain (reduce E N) := by
  rw [← LinearMap.sub_apply, hamiltonianKS_sub_diagEnd, hamiltonianZN_eq, add_right_comm,
    electricZN_add_smul_one]
  rw [← Finsupp.lmapDomain_apply ℂ ℂ, ← Finsupp.lmapDomain_apply ℂ ℂ, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply]
  congr 1
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, diagEnd_single, raise_single,
    lower_single, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum,
    map_add, map_sub, Function.comp_apply]

/-- **The `ℤ_N` Hamiltonian tends to the Kogut–Susskind Hamiltonian** as `N → ∞`, on every finitely
supported wave function of the integer fluxes, in the norm of `ℓ²`. Source: arXiv:1503.02312,
lines 856–866. -/
theorem tendsto_hamiltonianZN (g : ℝ) (x : (E → ℤ) →₀ ℂ) :
    Tendsto (fun N : ℕ ↦ ‖WithLp.toLp 2 ⇑((hamiltonianZN Λ plaq (N + 1) (coupling (N + 1) g)
          (g ^ 2)⁻¹ + ((coupling (N + 1) g * Fintype.card E : ℝ) : ℂ) • 1)
        (x.mapDomain (reduce E (N + 1))) -
      (hamiltonianKS Λ plaq g x).mapDomain (reduce E (N + 1)))‖) atTop (𝓝 0) := by
  have key (N : ℕ) : ‖WithLp.toLp 2 ⇑((hamiltonianZN Λ plaq (N + 1) (coupling (N + 1) g)
          (g ^ 2)⁻¹ + ((coupling (N + 1) g * Fintype.card E : ℝ) : ℂ) • 1)
        (x.mapDomain (reduce E (N + 1))) -
      (hamiltonianKS Λ plaq g x).mapDomain (reduce E (N + 1)))‖ ≤
      ∑ l ∈ x.support, |electricError (N + 1) g (coupling (N + 1) g) l| * ‖x l‖ := by
    have h1 : (hamiltonianZN Λ plaq (N + 1) (coupling (N + 1) g)
          (g ^ 2)⁻¹ + ((coupling (N + 1) g * Fintype.card E : ℝ) : ℂ) • 1)
        (x.mapDomain (reduce E (N + 1))) -
      (hamiltonianKS Λ plaq g x).mapDomain (reduce E (N + 1)) =
        -∑ l ∈ x.support, Finsupp.single (reduce E (N + 1) l)
          ((electricError (N + 1) g (coupling (N + 1) g) l : ℂ) * x l) := by
      rw [hamiltonianZN_mapDomain, ← Finsupp.lmapDomain_apply ℂ ℂ, map_sub,
        Finsupp.lmapDomain_apply, sub_sub_cancel_left]
      congr 1
      conv_lhs => rw [← x.sum_single, Finsupp.sum]
      simp only [map_sum, diagEnd_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [h1, Finsupp.coe_neg, WithLp.toLp_neg, norm_neg, Finsupp.coe_finsetSum, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [Finsupp.single_eq_pi_single]
    change ‖EuclideanSpace.single _ _‖ ≤ _
    rw [PiLp.norm_single, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) key ?_
  rw [← Finset.sum_const_zero (s := x.support)]
  refine tendsto_finsetSum _ fun l _ ↦ ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ e, |l e| ≤ M :=
    ⟨∑ e, (l e).natAbs, fun e ↦ by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun e ↦ (l e).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ e)⟩
  have h2 : Tendsto (fun N : ℕ ↦
      Fintype.card E * g ^ 2 * (2 * π / ((N + 1 : ℕ) : ℝ)) ^ 2 * M ^ 4 / 24) atTop (𝓝 0) := by
    have h3 := (tendsto_const_div_atTop_nhds_zero_nat (2 * π)).comp (tendsto_add_atTop_nat 1)
    simpa using (((h3.pow 2).const_mul (Fintype.card E * g ^ 2)).mul_const ((M : ℝ) ^ 4)).div_const
      24
  rw [← zero_mul ‖x l‖]
  exact (squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun N ↦ abs_electricError_le N.succ_ne_zero g hM) h2).mul_const _

end ZNLimit

end LGT
