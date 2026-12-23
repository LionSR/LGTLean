/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodConverse
import LGTLean.Examples.LoopMethodElectric
import LGTLean.Reduction.FeshbachFourthDiagonalConverse

/-!
# The loop method with the electric term: the spectrum with multiplicities

`LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_electric` shows that every eigenvalue of
`H₀ + D + V` in the window `2 |e| ≤ Δ` is close to an eigenvalue of the effective Hamiltonian
`c₀ + P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` of the loop method with the electric term `D`
(arXiv:1303.5040v3, lines 1031–1139). This file proves the comparison in both directions, with
multiplicities, from `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le`: with
both spectra sorted decreasingly, the `(n - m + j)`-th eigenvalue of `H₀ + D + V` is within

  `512 v⁶ / Δ⁵ + 32 d v⁴ / Δ⁴ + 64 c v / Δ²`,   `v = 2 Σᵢ |εᵢ|`,

of `c₀ + ν_j`, with `c₀ = -2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³` and `ν_j` the `j`-th eigenvalue of
`P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` (`abs_eigenvalues_sub_electric_le`), and exactly the
lowest `dim K` eigenvalues of `H₀ + D + V` lie in the window
(`two_mul_abs_eigenvalues_electric_le_iff`). The words of fifth order that the variational
comparison needs vanish by the parity of the ancillas (`LGT.LoopMethodLattice.Lattice`,
`fifthOrder_eq_zero` and `thirdOrder_resolvent_eq_zero`).

In the regime of the Kogut–Susskind Hamiltonian, `d ~ v⁴ / Δ³`, and with `c ≤ 2 d v` the error
is `O(v⁶ / Δ⁵)`, below the plaquette term `v⁴ / Δ³` and the electric term.

**Scope restriction (bounded electric term, abstract ancillas, first-order electric term):** as
in `LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_electric`, the electric term is a bounded
operator on a finite-dimensional space, `4 (v + d) ≤ Δ`, the ancillas are abstract and
independent with global bounds, and the effective Hamiltonian is `P D P + H_eff`, without the
mixed terms `δH_E` and the third-order divergence term of the source, which are bounded by the
error rather than derived. See `docs/paper-gaps/zcr13_loop_electric_term.tex`.

Sources: arXiv:1303.5040v3, lines 1031–1139; arXiv:1503.02312, lines 2367–2379;
Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main results

* `LGT.LoopMethodLattice.Lattice.two_mul_abs_eigenvalues_electric_le_iff`: exactly `dim K`
  eigenvalues of `H₀ + D + V` lie in the window `2 |e| ≤ Δ`.
* `LGT.LoopMethodLattice.Lattice.abs_eigenvalues_sub_electric_le`: the sorted eigenvalues in
  the window are those of the effective Hamiltonian, with multiplicities.
* `LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_of_hasEigenvalue_electric`: every
  eigenvalue of the effective Hamiltonian is close to one of `H₀ + D + V` in the window.
-/

namespace LGT

namespace LoopMethodLattice

namespace Lattice

open Feshbach Module.End

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Lattice ι E)
  {D : Module.End ℂ E} [Fintype ι]

/-- The effective Hamiltonian of the electric and plaquette terms,
`P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K`, is symmetric. -/
theorem isSymmetric_electricOn_sub_plaquette (Δ : ℝ) (ε : ι → ℝ) (hD : D.IsSymmetric)
    (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) :
    (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε).IsSymmetric :=
  (hD.restrict_invariant _).sub ((M.isSymmetric_plaquette ε).smul
    (by rw [map_inv₀, map_pow, Complex.conj_ofReal]))

variable [FiniteDimensional ℂ E]

/-- **Exactly `dim K` eigenvalues of `H₀ + D + V` lie in the window `2 |λ| ≤ Δ`**: the `i`-th
eigenvalue (sorted decreasingly) is in the window if and only if `i ≥ n - dim K`. Source:
arXiv:1303.5040v3, lines 1075–1080; arXiv:1503.02312, lines 2367–2379. -/
theorem two_mul_abs_eigenvalues_electric_le_iff {Δ d : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (hD : D.IsSymmetric) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hvd : 4 * (2 * ∑ i, |ε i| + d) ≤ Δ)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ M.lowSpace = m)
    (i : Fin n) :
    2 * |(((M.isSymmetric_penalty Δ).add hD).add (M.isSymmetric_hopping ε)).eigenvalues hn i|
        ≤ Δ ↔ n - m ≤ i :=
  Feshbach.two_mul_abs_eigenvalues_add_le_iff (M.isSymmetric_penalty Δ)
    (fun _ hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
    (M.isSymmetric_hopping ε) (M.norm_hopping_apply_le ε) hD hd hvd
    (fun _ hx ↦ M.starProjection_hopping hx ε) hn hm i

/-- **The loop method with the electric term, both directions, with multiplicities.** Let `D` be
symmetric and commute with the projections of the ancillas, with `‖D x‖ ≤ d ‖x‖`,
`‖D V x - V D x‖ ≤ c ‖x‖` and `4 (v + d) ≤ Δ`, `v = 2 Σᵢ |εᵢ|`. With both spectra sorted
decreasingly, the `(n - m + j)`-th eigenvalue of `H₀ + D + V` lies within
`512 v⁶ / Δ⁵ + 32 d v⁴ / Δ⁴ + 64 c v / Δ²` of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + ν_j`, with
`ν_j` the `j`-th eigenvalue of `P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space.
Source: arXiv:1303.5040v3, lines 1075–1139 (`H_eff = H_E + δH_E + H_B`, here without `δH_E`,
which is bounded by the error); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_sub_electric_le {Δ d c : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (hD : D.IsSymmetric) (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) (hd0 : 0 ≤ d)
    (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hc : ∀ x, ‖D (M.hopping ε x) - M.hopping ε (D x)‖ ≤ c * ‖x‖)
    (hvd : 4 * (2 * ∑ i, |ε i| + d) ≤ Δ) {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ M.lowSpace = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j) :
    |(((M.isSymmetric_penalty Δ).add hD).add (M.isSymmetric_hopping ε)).eigenvalues hn i -
        (-(2 * ∑ k, ε k ^ 2) / Δ + 2 * (∑ k, ε k ^ 4) / Δ ^ 3 +
          (M.isSymmetric_electricOn_sub_plaquette Δ ε hD hDp).eigenvalues hm j)| ≤
      512 * (2 * ∑ k, |ε k|) ^ 6 / Δ ^ 5 + 32 * d * (2 * ∑ k, |ε k|) ^ 4 / Δ ^ 4 +
        64 * c * (2 * ∑ k, |ε k|) / Δ ^ 2 := by
  obtain ⟨R, hR⟩ := exists_resolvent (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
  have hS : 0 ≤ ∑ k, |ε k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have h1 : ∀ x ∈ M.lowSpace, M.lowSpace.starProjection (M.hopping ε x) = 0 :=
    fun x hx ↦ M.starProjection_hopping hx ε
  set T := fourthOrderOn M.lowSpace (M.hopping ε) R + M.electricOn D hDp with hT
  have hTs : T.IsSymmetric :=
    (isSymmetric_fourthOrderOn (M.isSymmetric_penalty Δ) (M.isSymmetric_hopping ε) hR h1).add
      (hD.restrict_invariant _)
  have h := abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le) (M.isSymmetric_hopping ε)
    (by positivity) (M.norm_hopping_apply_le ε) hD (M.penalty_apply_of_commute hDp Δ) hd0 hd hc
    hvd hR h1
    (fun x hx ↦ by
      rw [M.starProjection_hopping_resolvent hΔ hR, M.resolvent_hopping hΔ hR ε hx]
      simp only [map_smul, M.starProjection_hopping_three hx, smul_zero])
    (M.thirdOrder_resolvent_eq_zero hΔ hR ε) (M.fifthOrder_eq_zero hΔ hR ε) hTs (fun _ ↦ rfl)
    hn hm hij
  have hshift := eigenvalues_eq_add_eigenvalues hTs
    (M.isSymmetric_electricOn_sub_plaquette Δ ε hD hDp)
    (c := -(2 * ∑ k, ε k ^ 2) / Δ + 2 * (∑ k, ε k ^ 4) / Δ ^ 3)
    (by rw [hT, M.fourthOrderOn_eq hΔ hR]; push_cast; abel) hm j
  rwa [hshift] at h

/-- **Every eigenvalue of the effective Hamiltonian with the electric term is close to one of
`H₀ + D + V` in the window**: the converse of `exists_hasEigenvalue_electric`. For every
eigenvalue `ν` of `P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` there is an eigenvalue `e` of
`H₀ + D + V` with `2 |e| ≤ Δ` within `512 v⁶ / Δ⁵ + 32 d v⁴ / Δ⁴ + 64 c v / Δ²` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + ν`, `v = 2 Σᵢ |εᵢ|`. Source: arXiv:1303.5040v3,
lines 1075–1139; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_electric {Δ d c : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (hD : D.IsSymmetric) (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) (hd0 : 0 ≤ d)
    (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hc : ∀ x, ‖D (M.hopping ε x) - M.hopping ε (D x)‖ ≤ c * ‖x‖)
    (hvd : 4 * (2 * ∑ i, |ε i| + d) ≤ Δ) {ν : ℝ}
    (hν : HasEigenvalue (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε) ν) :
    ∃ e : ℝ, HasEigenvalue (M.penalty Δ + D + M.hopping ε) e ∧ 2 * |e| ≤ Δ ∧
      |e - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 + ν)| ≤
        512 * (2 * ∑ i, |ε i|) ^ 6 / Δ ^ 5 + 32 * d * (2 * ∑ i, |ε i|) ^ 4 / Δ ^ 4 +
          64 * c * (2 * ∑ i, |ε i|) / Δ ^ 2 := by
  have hS := M.isSymmetric_electricOn_sub_plaquette Δ ε hD hDp
  obtain ⟨j, hj⟩ := hS.exists_eigenvalues_eq rfl hν
  have hmn : Module.finrank ℂ M.lowSpace ≤ Module.finrank ℂ E := M.lowSpace.finrank_le
  set i : Fin (Module.finrank ℂ E) :=
    ⟨Module.finrank ℂ E - Module.finrank ℂ M.lowSpace + j, by have := j.isLt; omega⟩
  refine ⟨(((M.isSymmetric_penalty Δ).add hD).add (M.isSymmetric_hopping ε)).eigenvalues rfl i,
    (((M.isSymmetric_penalty Δ).add hD).add (M.isSymmetric_hopping ε)).hasEigenvalue_eigenvalues
      rfl i,
    (M.two_mul_abs_eigenvalues_electric_le_iff hΔ ε hD hd hvd rfl rfl i).mpr
      (Nat.le_add_right _ _), ?_⟩
  have h := M.abs_eigenvalues_sub_electric_le hΔ ε hD hDp hd0 hd hc hvd rfl rfl (i := i)
    (j := j) rfl
  have hj' : hS.eigenvalues rfl j = ν := RCLike.ofReal_injective hj
  rwa [hj'] at h

end Lattice

end LoopMethodLattice

end LGT
