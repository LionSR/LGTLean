/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodLattice
import LGTLean.Reduction.FeshbachFourthDiagonal

/-!
# The loop method with the electric term

In [AngMom] (Zohar, Cirac and Reznik, Phys. Rev. A 88, 023617 (2013), arXiv:1303.5040v3,
lines 1031–1139) the plaquette interaction of compact QED is obtained from the hopping
`H_int` of ancillary fermions around the plaquettes, with the constraint `H_C` of strength
`λ` confining them to their rest vertices, in the presence of the electric energy
`H_E = (g² / 2) Σ E²` (line 1037). The perturbation is `H₁ = H_E + H_int` (line 1075), and
the effective Hamiltonian is `H_E + δH_E + H_B` (line 1134), with `H_B` the plaquette term of
fourth order in `ε`.

This file adds the electric term to the ancillas of `LGT.LoopMethodLattice`: on the
Hilbert space `E` of a `Lattice`, let `D` be a symmetric operator commuting with the
projections `p₀ⁱ` of the ancillas, as the electric energy does, which acts on the links and
not on the ancillas. Then `D` commutes with the penalty `H₀`, preserves the low-energy space
`K`, and its first order `P D P` is `D` restricted to `K` (`electricOn`). With
`v = 2 Σᵢ |εᵢ|`, `‖D‖ ≤ d`, `‖D V - V D‖ ≤ c` and `4 (v + d) ≤ Δ`, every eigenvalue `e` of
`H₀ + D + V` with `2 |e| ≤ Δ` lies within

  `32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²`

of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + ν`, for an eigenvalue `ν` of
`P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` (`exists_hasEigenvalue_electric`): the electric
term and the plaquette term of `LGT.LoopMethodLattice` side by side, the coefficient
`-εᵢ⁴ / Δ³` of each plaquette unchanged by `D`. From the norms alone, `c = 2 d v`
(`exists_hasEigenvalue_electric_of_norm_le`).

## What the source asserts and what is proved

* First order: `P₀ H₁ P₀ = H_E` (line 1080). Here `P D P = electricOn D`, exactly.
* Second order: a constant (lines 1081–1083). Here `-2 Σᵢ εᵢ² / Δ`, as in
  `LGT.LoopMethodLattice`; the second order of `D` vanishes since `D` commutes with `H₀`.
* Third order (lines 1094–1115): the anticommutator term is `-N (ε² / λ²) H_E`, and the
  connected term is `(ε² / λ²) U H_E U†` on positive and `(ε² / λ²) U† H_E U` on negative
  links; the `H_E` parts cancel, and what remains is `-(2 μ ε² / λ²) div_n E`, constant on the
  gauge-invariant states by the Gauss law. Here the third-order mixed term
  `P V R D R V P - ½ {P V R² V P, P D P}` is not computed: it is a commutator of `D` with `V`,
  and is bounded by the term `4 c v / Δ²` of the error. The Gauss law is not used, and the
  statement holds on all of `K`, not only on its gauge-invariant part.
* Fourth order (lines 1117–1134): the renormalization `δH_E = (μ² ε² / λ³) Σ E²`, the reason
  for the second species `χ`, and the plaquette term `H_B`. Here `H_B` is that of
  `LGT.LoopMethodLattice`; the mixed terms of order four, `δH_E` among them, are not
  computed, and enter the error through `c v / Δ²` and `v² (v + d)³ / Δ⁴`.

In the regime of the Kogut–Susskind Hamiltonian the electric and the plaquette terms are of
the same size, `d ~ v⁴ / Δ³`, and then `c ≤ 2 d v` makes the error `O(v⁵ / Δ⁴)`, below the
plaquette term `v⁴ / Δ³`: the mixed terms, `δH_E` and the third-order divergence term among
them, are of order `v⁶ / Δ⁵` there and are not needed.

**Scope restriction (bounded electric term, abstract ancillas, first-order electric term):**
the electric term is a bounded operator, `‖D‖ ≤ d` with `4 (v + d) ≤ Δ`, on a finite-dimensional
space, so the link spaces are finite (a finite group such as `ℤ_N`, or a truncation), while
[AngMom] has `U(1)` with unitary link operators (`N₀ → ∞`, line 1043) and treats `H_E`
perturbatively alongside `H_int`. The ancillas are those of `LGT.LoopMethodLattice`:
abstract and independent, one for each plaquette, with global bounds. The effective Hamiltonian
is `P D P + H_eff`, without the mixed terms `δH_E` and the third-order divergence term, which
the source computes and which here are bounded by `4 c v / Δ² + 32 v² (v + d)³ / Δ⁴` rather
than derived; the Gauss law that makes the third order constant in the source is not used.
This file proves the direction from eigenvalues of `H₀ + D + V` to eigenvalues of the effective
Hamiltonian; the converse, with multiplicities, is in `LGT.LoopMethodLattice.Lattice`
(`abs_eigenvalues_sub_electric_le`, in `LGTLean/Examples/LoopMethodElectricConverse.lean`). See
`docs/paper-gaps/zcr13_loop_electric_term.tex`.

Sources: arXiv:1303.5040v3, lines 1031–1139; arXiv:1503.02312, lines 2367–2379; the
fourth-order Schrieffer–Wolff effective Hamiltonian, Bravyi, DiVincenzo and Loss, Ann. Phys. 326
(2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.LoopMethodLattice.Lattice.electricOn`: `P D P`, the electric term on `K`.

## Main results

* `LGT.LoopMethodLattice.Lattice.penalty_apply_of_commute`: `D` commutes with `H₀`.
* `LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_electric`: the eigenvalues of
  `H₀ + D + V` near `0` are those of the electric term plus the plaquette term, up to
  `32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²`.
* `LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_electric_of_norm_le`: the same with
  `c = 2 d v`.
-/

namespace LGT

namespace LoopMethodLattice

namespace Lattice

open Feshbach Module.End

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Lattice ι E)
  {D : Module.End ℂ E}

/-- An operator commuting with the projections `p₀ⁱ` of the ancillas preserves the low-energy
space. -/
theorem apply_mem_lowSpace_of_commute (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) {u : E}
    (hu : u ∈ M.lowSpace) : D u ∈ M.lowSpace := by
  refine M.mem_lowSpace.mpr fun i ↦ ?_
  change ((M.plaq i).proj 0 * D) u = D u
  rw [← (hDp i).eq, Module.End.mul_apply, M.mem_lowSpace.mp hu i]

/-- **The electric term on the low-energy space**, `P D P`, for an operator `D` commuting with
the projections of the ancillas. Source: arXiv:1303.5040v3, line 1080 (the first order
`P₀ H₁ P₀ = H_E`). -/
def electricOn (D : Module.End ℂ E) (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) :
    M.lowSpace →ₗ[ℂ] M.lowSpace :=
  D.restrict fun _ hu ↦ M.apply_mem_lowSpace_of_commute hDp hu

/-- **An operator commuting with the projections of the ancillas commutes with the penalty.**
Source: arXiv:1303.5040v3, lines 1037 and 1053 (`H_E` acts on the links, `H_C` on the
fermions). -/
theorem penalty_apply_of_commute [Fintype ι] (hDp : ∀ i, Commute D ((M.plaq i).proj 0))
    (Δ : ℝ) (u : E) : D (M.penalty Δ u) = M.penalty Δ (D u) := by
  simp only [penalty_apply, map_sum, map_smul, map_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Module.End.mul_apply D ((M.plaq i).proj 0), (hDp i).eq, Module.End.mul_apply]

/-- **The loop method with the electric term.** Let `D` be symmetric and commute with the
projections of the ancillas, with `‖D x‖ ≤ d ‖x‖`, `‖D V x - V D x‖ ≤ c ‖x‖` and
`4 (2 Σᵢ |εᵢ| + d) ≤ Δ`. Every eigenvalue `e` of `H₀ + D + V` with `2 |e| ≤ Δ` lies within
`32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²`, `v = 2 Σᵢ |εᵢ|`, of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + ν` for an eigenvalue `ν` of
`P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space. Source: arXiv:1303.5040v3,
lines 1075–1139 (`H_eff = H_E + δH_E + H_B`, here without `δH_E`, which is bounded by the
error); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_electric [Fintype ι] [FiniteDimensional ℂ E] {Δ d c : ℝ}
    (hΔ : 0 < Δ) (ε : ι → ℝ) (hD : D.IsSymmetric) (hDp : ∀ i, Commute D ((M.plaq i).proj 0))
    (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖)
    (hc : ∀ x, ‖D (M.hopping ε x) - M.hopping ε (D x)‖ ≤ c * ‖x‖)
    (hvd : 4 * (2 * ∑ i, |ε i| + d) ≤ Δ) {e : ℝ} (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (M.penalty Δ + D + M.hopping ε) ψ = (e : ℂ) • ψ) :
    ∃ ν : ℝ, HasEigenvalue (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε) ν ∧
      |e - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 + ν)| ≤
        32 * (2 * ∑ i, |ε i|) ^ 2 * (2 * ∑ i, |ε i| + d) ^ 3 / Δ ^ 4 +
          4 * c * (2 * ∑ i, |ε i|) / Δ ^ 2 := by
  obtain ⟨R, hR⟩ := exists_resolvent (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
  have hS : 0 ≤ ∑ i, |ε i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have h1 : ∀ x ∈ M.lowSpace, M.lowSpace.starProjection (M.hopping ε x) = 0 :=
    fun x hx ↦ M.starProjection_hopping hx ε
  set T := fourthOrderOn M.lowSpace (M.hopping ε) R + M.electricOn D hDp with hT
  have hTs : T.IsSymmetric :=
    (isSymmetric_fourthOrderOn (M.isSymmetric_penalty Δ) (M.isSymmetric_hopping ε) hR h1).add
      (hD.restrict_invariant _)
  obtain ⟨μ, hμ, hle⟩ := exists_hasEigenvalue_fourthOrder_add (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le) (by positivity)
    (M.norm_hopping_apply_le ε) hD (M.penalty_apply_of_commute hDp Δ) hd0 hd hc hvd hR h1
    (fun x hx ↦ by
      rw [M.starProjection_hopping_resolvent hΔ hR, M.resolvent_hopping hΔ hR ε hx]
      simp only [map_smul, M.starProjection_hopping_three hx, smul_zero])
    hTs (fun _ ↦ rfl) he hψ0 hψ
  set c₀ : ℝ := -(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 with hc₀
  have hcC : ((c₀ : ℝ) : ℂ) =
      -(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ + 2 * (∑ i, (ε i : ℂ) ^ 4) / Δ ^ 3 := by
    rw [hc₀]
    push_cast
    ring
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe := mem_eigenspace_iff.mp hx.1
  rw [hT, LinearMap.add_apply, M.fourthOrderOn_eq hΔ hR, ← hcC] at hxe
  refine ⟨μ - c₀, hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr ?_, hx.2⟩, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hxe ⊢
    push_cast
    rw [sub_smul, ← hxe]
    abel
  · rw [show c₀ + (μ - c₀) = μ by ring]
    exact hle

/-- **The loop method with the electric term, from the norms alone**: as
`exists_hasEigenvalue_electric` with the commutator bounded by `c = 2 d v`, the error is
`32 v² (v + d)³ / Δ⁴ + 8 d v² / Δ²`, `v = 2 Σᵢ |εᵢ|`. For an electric term of the size of the
plaquette term, `d ~ v⁴ / Δ³`, the second part is `O(v⁶ / Δ⁵)`. Source: arXiv:1303.5040v3,
lines 1075–1139. -/
theorem exists_hasEigenvalue_electric_of_norm_le [Fintype ι] [FiniteDimensional ℂ E] {Δ d : ℝ}
    (hΔ : 0 < Δ) (ε : ι → ℝ) (hD : D.IsSymmetric) (hDp : ∀ i, Commute D ((M.plaq i).proj 0))
    (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hvd : 4 * (2 * ∑ i, |ε i| + d) ≤ Δ) {e : ℝ}
    (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (M.penalty Δ + D + M.hopping ε) ψ = (e : ℂ) • ψ) :
    ∃ ν : ℝ, HasEigenvalue (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε) ν ∧
      |e - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 + ν)| ≤
        32 * (2 * ∑ i, |ε i|) ^ 2 * (2 * ∑ i, |ε i| + d) ^ 3 / Δ ^ 4 +
          8 * d * (2 * ∑ i, |ε i|) ^ 2 / Δ ^ 2 := by
  have hS : 0 ≤ ∑ i, |ε i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨ν, hν, hle⟩ := M.exists_hasEigenvalue_electric hΔ ε hD hDp hd0 hd
    (fun x ↦ norm_commutator_apply_le hd0 hd (by positivity) (M.norm_hopping_apply_le ε) x)
    hvd he hψ0 hψ
  exact ⟨ν, hν, hle.trans_eq (by ring)⟩

end Lattice

end LoopMethodLattice

end LGT
