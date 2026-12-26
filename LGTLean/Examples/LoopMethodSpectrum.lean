/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodEffective
import LGTLean.Net.Feshbach.FourthOrderEigenvalues

/-!
# The loop method: the low spectrum, with the electric term

`LGTLean.Examples.LoopMethodEffective` computes the fourth-order effective Hamiltonian of the loop
method of Zohar, Cirac and Reznik for a finite family of plaquettes with independent ancillas. This
file compares the low spectrum of the full Hamiltonian with it, in both directions, with
multiplicities and with explicit constants.

The electric Hamiltonian `H_E` acts on the links and not on the ancillas. It is an arbitrary
symmetric operator `D` which commutes with the projections `p₀ⁱ` of the ancillas onto their
special vertices, hence with the penalty `H₀`; the bounds use `‖D‖ ≤ d` and the size `c` of the
commutator `[D, V]`, for which `c = 2 d v` is always possible
(`LGT.Feshbach.norm_commutator_apply_le`). With
```
H = H₀ + D + V,   v = 2 Σᵢ |εᵢ|,   4 (v + d) ≤ Δ,
H_eff = -2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)  on  K,
```
the levels of `H` in the window `2 |λ| ≤ Δ` are those of `H_eff`, with multiplicity, up to
```
32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ².
```
All odd orders in the hopping vanish, so without electric term the error is of the sixth order. For
the levels defined by the min–max principle this holds on a Hilbert space of any dimension
(`abs_level_sub_level_electric_le`), as on the unbounded link spaces of `U(1)`; the other
statements are about the eigenvalues of a finite-dimensional space, sorted decreasingly.

The source has for `H_E` also the correction `δH_E` of the second order in the hopping
(arXiv:1303.5040v3, lines 1080–1139); here it is part of the error `4 c v / Δ²`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412), who print neither coefficients nor an error; the electric term is that of Zohar,
Cirac and Reznik, arXiv:1303.5040v3, lines 1031–1139. The comparison of the spectra is the
Feshbach–Schur argument of `LGTLean.Net.Feshbach.FourthOrder`.

## Main results

* `LGT.LoopMethodLattice.Lattice.abs_level_sub_level_electric_le`: the levels, in every dimension.
* `LGT.LoopMethodLattice.Lattice.two_mul_abs_eigenvalues_electric_le_iff`: exactly `dim K`
  eigenvalues lie in the window.
* `LGT.LoopMethodLattice.Lattice.abs_eigenvalues_sub_electric_le`,
  `exists_hasEigenvalue_electric`, `exists_hasEigenvalue_of_hasEigenvalue_electric`: the eigenvalues
  with the electric term.
* `LGT.LoopMethodLattice.Lattice.two_mul_abs_eigenvalues_le_iff`,
  `abs_eigenvalues_sub_plaquette_le`, `exists_hasEigenvalue_plaquette`: the same for `D = 0`,
  with the eigenvalues of the plaquette operator.
* `LGT.LoopMethodLattice.Lattice.abs_sub_secondOrder_le`: the second order is a constant.

**Scope restriction (independent ancillas):** see `LGTLean.Examples.LoopMethodLattice` and
`docs/paper-gaps/zcr16_penalty_second_order.tex`; for the electric term also
`docs/paper-gaps/zcr13_loop_electric_term.tex`.
-/

namespace LGT

namespace LoopMethodLattice

open Feshbach Module.End LoopMethodBound

namespace Lattice

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Lattice ι E)
  {D : Module.End ℂ E}

/-- **The electric term on the low-energy space**, `P D P`, for an operator `D` commuting with
the projections of the ancillas. Source: arXiv:1303.5040v3, line 1080 (the first order
`P₀ H₁ P₀ = H_E`). -/
def electricOn (D : Module.End ℂ E) (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) :
    M.lowSpace →ₗ[ℂ] M.lowSpace :=
  D.restrict fun _ hu ↦ M.apply_mem_lowSpace_of_commute hDp hu

variable [Fintype ι]

/-- **An operator commuting with the projections of the ancillas commutes with the penalty.**
Source: arXiv:1303.5040v3, lines 1037 and 1053 (`H_E` acts on the links, `H_C` on the
fermions). -/
theorem commute_penalty (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) (Δ : ℝ) :
    Commute D (M.penalty Δ) :=
  Commute.sum_right _ _ _ fun i _ ↦ ((Commute.one_right D).sub_right (hDp i)).smul_right _

/-- The effective Hamiltonian of the electric and plaquette terms,
`P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K`, is symmetric. -/
theorem isSymmetric_electricOn_sub_plaquette (Δ : ℝ) (ε : ι → ℝ) (hD : D.IsSymmetric)
    (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) :
    (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε).IsSymmetric :=
  (hD.restrict_invariant _).sub ((M.isSymmetric_plaquette ε).smul
    (by rw [map_inv₀, map_pow, Complex.conj_ofReal]))

/-! ### The low spectrum with the electric term -/

section Electric

variable {Δ d c : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ) (hD : D.IsSymmetric)
  (hDp : ∀ i, Commute D ((M.plaq i).proj 0)) (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖)
  (hc : ∀ x, ‖D (M.hopping ε x) - M.hopping ε (D x)‖ ≤ c * ‖x‖)
  (hvd : 4 * (2 * ∑ i, |ε i| + d) ≤ Δ)
include hΔ hD hd hvd

include hd0 hc in
/-- **The loop method with the electric term, in every dimension.** Let `D` be symmetric and commute
with the projections of the ancillas, with `‖D x‖ ≤ d ‖x‖`, `‖D V x - V D x‖ ≤ c ‖x‖` and
`4 (v + d) ≤ Δ`, `v = 2 Σᵢ |εᵢ|`. The levels of `H₀ + D + V` below the dimension of the
low-energy space are those of the effective Hamiltonian
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)`, up to
`32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²`. Source: arXiv:1303.5040v3, lines 1075–1139
(`H_eff = H_E + δH_E + H_B`, here with `δH_E` in the error). -/
theorem abs_level_sub_level_electric_le [CompleteSpace E] {k : ℕ}
    (hk : ∃ W : Submodule ℂ M.lowSpace, k < Module.finrank ℂ W) :
    |level (M.penalty Δ + D + M.hopping ε) k -
        level (((-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 : ℝ) : ℂ) • 1 +
          (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε)) k| ≤
      32 * (2 * ∑ i, |ε i|) ^ 6 / Δ ^ 5 + 16 * d * (2 * ∑ i, |ε i|) ^ 4 / Δ ^ 4 +
        4 * c * (2 * ∑ i, |ε i|) / Δ ^ 2 := by
  obtain ⟨R, hR⟩ := exists_resolvent (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
  refine abs_level_sub_level_fourthOrder_add_le_of_fifth (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le) (M.isSymmetric_hopping ε)
    (by positivity) (M.norm_hopping_apply_le ε) hD (comm_apply (M.commute_penalty hDp Δ)) hd0 hd
    hc hvd hR (fun x hx ↦ M.starProjection_hopping hx ε) (M.thirdOrder_eq_zero hΔ hR ε)
    (fun φ ↦ ?_) (M.thirdOrder_resolvent_eq_zero hΔ hR ε) (M.fifthOrder_eq_zero hΔ hR ε) hk
  have h := congrArg (fun T ↦ ((T φ : M.lowSpace) : E)) (M.fourthOrderOn_eq hΔ hR ε)
  change fourthOrder M.lowSpace (M.hopping ε) R φ = _ at h
  rw [h]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    Submodule.coe_add, Submodule.coe_sub, electricOn, LinearMap.coe_restrict_apply]
  push_cast
  abel

variable [FiniteDimensional ℂ E]

/-- **Exactly `dim K` eigenvalues of `H₀ + D + V` lie in the window `2 |λ| ≤ Δ`**: the `i`-th
eigenvalue (sorted decreasingly) is in the window if and only if `i ≥ n - dim K`. Source:
arXiv:1303.5040v3, lines 1075–1080; arXiv:1503.02312, lines 2367–2379. -/
theorem two_mul_abs_eigenvalues_electric_le_iff {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ M.lowSpace = m) (i : Fin n) :
    2 * |(((M.isSymmetric_penalty Δ).add hD).add (M.isSymmetric_hopping ε)).eigenvalues hn i|
        ≤ Δ ↔ n - m ≤ i :=
  Feshbach.two_mul_abs_eigenvalues_add_le_iff (M.isSymmetric_penalty Δ)
    (fun _ hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
    (M.isSymmetric_hopping ε) (M.norm_hopping_apply_le ε) hD hd hvd
    (fun _ hx ↦ M.starProjection_hopping hx ε) hn hm i

include hd0 hc

/-- **The loop method with the electric term, both directions, with multiplicities.** Let `D` be
symmetric and commute with the projections of the ancillas, with `‖D x‖ ≤ d ‖x‖`,
`‖D V x - V D x‖ ≤ c ‖x‖` and `4 (v + d) ≤ Δ`, `v = 2 Σᵢ |εᵢ|`. With both spectra sorted
decreasingly, the `(n - m + j)`-th eigenvalue of `H₀ + D + V` lies within
`32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²` of `-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + ν_j`, with
`ν_j` the `j`-th eigenvalue of `P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space.
Source: arXiv:1303.5040v3, lines 1075–1139. -/
theorem abs_eigenvalues_sub_electric_le {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ M.lowSpace = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j) :
    |(((M.isSymmetric_penalty Δ).add hD).add (M.isSymmetric_hopping ε)).eigenvalues hn i -
        (-(2 * ∑ k, ε k ^ 2) / Δ + 2 * (∑ k, ε k ^ 4) / Δ ^ 3 +
          (M.isSymmetric_electricOn_sub_plaquette Δ ε hD hDp).eigenvalues hm j)| ≤
      32 * (2 * ∑ k, |ε k|) ^ 6 / Δ ^ 5 + 16 * d * (2 * ∑ k, |ε k|) ^ 4 / Δ ^ 4 +
        4 * c * (2 * ∑ k, |ε k|) / Δ ^ 2 := by
  have := j.isLt
  have := FiniteDimensional.completeSpace ℂ E
  have hS := M.isSymmetric_electricOn_sub_plaquette Δ ε hD hDp
  have hT := (LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal
    (-(2 * ∑ k, ε k ^ 2) / Δ + 2 * (∑ k, ε k ^ 4) / Δ ^ 3))).add hS
  rw [← eigenvalues_eq_add_eigenvalues hT hS rfl hm j, eigenvalues_eq_level hT hm le_rfl (i := j)
    (j := j) (by omega), eigenvalues_eq_level _ hn (hm ▸ hn ▸ M.lowSpace.finrank_le) hij]
  exact M.abs_level_sub_level_electric_le hΔ ε hD hDp hd0 hd hc hvd (exists_lt_finrank (by omega))

/-- **Eigenvalues of `H₀ + D + V` in the window are close to those of the effective Hamiltonian**:
every eigenvalue `e` with `2 |e| ≤ Δ` lies within
`32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²`, `v = 2 Σᵢ |εᵢ|`, of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + ν` for an eigenvalue `ν` of
`P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space. Source: arXiv:1303.5040v3,
lines 1075–1139. -/
theorem exists_hasEigenvalue_electric {e : ℝ} (he : 2 * |e| ≤ Δ)
    (hψ : HasEigenvalue (M.penalty Δ + D + M.hopping ε) e) :
    ∃ ν : ℝ, HasEigenvalue (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε) ν ∧
      |e - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 + ν)| ≤
        32 * (2 * ∑ i, |ε i|) ^ 6 / Δ ^ 5 + 16 * d * (2 * ∑ i, |ε i|) ^ 4 / Δ ^ 4 +
          4 * c * (2 * ∑ i, |ε i|) / Δ ^ 2 := by
  obtain ⟨i, hi⟩ := (((M.isSymmetric_penalty Δ).add hD).add
    (M.isSymmetric_hopping ε)).exists_eigenvalues_eq rfl hψ
  obtain rfl := RCLike.ofReal_injective hi
  have hle := (M.two_mul_abs_eigenvalues_electric_le_iff hΔ ε hD hd hvd rfl rfl i).mp he
  have hn := i.isLt
  have := M.lowSpace.finrank_le
  exact ⟨_, LinearMap.IsSymmetric.hasEigenvalue_eigenvalues _ rfl
    ⟨i - (Module.finrank ℂ E - Module.finrank ℂ M.lowSpace), by omega⟩,
    M.abs_eigenvalues_sub_electric_le hΔ ε hD hDp hd0 hd hc hvd rfl rfl
      (Nat.add_sub_cancel' hle).symm⟩

/-- **Every eigenvalue of the effective Hamiltonian with the electric term is close to one of
`H₀ + D + V` in the window**: the converse of `exists_hasEigenvalue_electric`. For every
eigenvalue `ν` of `P D P - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` there is an eigenvalue `e` of
`H₀ + D + V` with `2 |e| ≤ Δ` within `32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ + ν`, `v = 2 Σᵢ |εᵢ|`. Source: arXiv:1303.5040v3,
lines 1075–1139. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_electric {ν : ℝ}
    (hν : HasEigenvalue (M.electricOn D hDp - ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε) ν) :
    ∃ e : ℝ, HasEigenvalue (M.penalty Δ + D + M.hopping ε) e ∧ 2 * |e| ≤ Δ ∧
      |e - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 + ν)| ≤
        32 * (2 * ∑ i, |ε i|) ^ 6 / Δ ^ 5 + 16 * d * (2 * ∑ i, |ε i|) ^ 4 / Δ ^ 4 +
          4 * c * (2 * ∑ i, |ε i|) / Δ ^ 2 := by
  obtain ⟨j, hj⟩ :=
    (M.isSymmetric_electricOn_sub_plaquette Δ ε hD hDp).exists_eigenvalues_eq rfl hν
  obtain rfl := RCLike.ofReal_injective hj
  have hle := M.lowSpace.finrank_le
  have hj' := j.isLt
  let i : Fin (Module.finrank ℂ E) :=
    ⟨Module.finrank ℂ E - Module.finrank ℂ M.lowSpace + j, by omega⟩
  exact ⟨_, LinearMap.IsSymmetric.hasEigenvalue_eigenvalues _ rfl i,
    (M.two_mul_abs_eigenvalues_electric_le_iff hΔ ε hD hd hvd rfl rfl i).mpr
      (Nat.le_add_right _ _),
    M.abs_eigenvalues_sub_electric_le hΔ ε hD hDp hd0 hd hc hvd rfl rfl rfl⟩

end Electric

/-! ### The low spectrum without electric term -/

section Plaquette

variable [FiniteDimensional ℂ E] {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ) (h8 : 8 * ∑ i, |ε i| ≤ Δ)
include hΔ h8

/-- **Exactly `dim K` eigenvalues of `H` lie in the window `2 |λ| ≤ Δ`**: the `i`-th eigenvalue
of `H₀ + V` (sorted decreasingly) is in the window if and only if `i ≥ n - dim K`. Source:
arXiv:1503.02312, lines 2367–2379. -/
theorem two_mul_abs_eigenvalues_le_iff {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ M.lowSpace = m) (i : Fin n) :
    2 * |((M.isSymmetric_penalty Δ).add (M.isSymmetric_hopping ε)).eigenvalues hn i| ≤ Δ ↔
      n - m ≤ i := by
  simpa using M.two_mul_abs_eigenvalues_electric_le_iff hΔ ε (d := 0) LinearMap.IsSymmetric.zero
    (by simp) (by linarith) hn hm i

/-- **The plaquettes at fourth order, both directions, with multiplicities.** If
`8 Σᵢ |εᵢ| ≤ Δ`, sort the eigenvalues of `H₀ + V` decreasingly, `λ₀ ≥ ⋯ ≥ λ_{n-1}`, and those of
`Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space decreasingly, `ν₀ ≥ ⋯ ≥ ν_{m-1}`. Then the
`k`-th lowest eigenvalue `λ_{n-1-k}` of `H₀ + V` lies within `2048 (Σᵢ |εᵢ|)⁶ / Δ⁵` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν_k / Δ³`. With `two_mul_abs_eigenvalues_le_iff`, the
eigenvalues of `H₀ + V` in the window `2 |λ| ≤ Δ` are, with multiplicity, those of the
effective plaquette Hamiltonian up to `O(v⁶ / Δ⁵)`. Source: arXiv:1503.02312,
lines 2367–2379 (the plaquette interactions as fourth-order processes, the odd orders
vanishing). -/
theorem abs_eigenvalues_sub_plaquette_le {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ M.lowSpace = m) {i : Fin n} {k : Fin m}
    (hik : (i : ℕ) + k + 1 = n) :
    |((M.isSymmetric_penalty Δ).add (M.isSymmetric_hopping ε)).eigenvalues hn i -
        (-(2 * ∑ j, ε j ^ 2) / Δ + 2 * (∑ j, ε j ^ 4) / Δ ^ 3 -
          (M.isSymmetric_plaquette ε).eigenvalues hm k / Δ ^ 3)| ≤
      2048 * (∑ j, |ε j|) ^ 6 / Δ ^ 5 := by
  have hk := k.isLt
  have hmn : m ≤ n := hm ▸ hn ▸ M.lowSpace.finrank_le
  have h := M.abs_eigenvalues_sub_electric_le hΔ ε (d := 0) (c := 0) LinearMap.IsSymmetric.zero
    (fun _ ↦ Commute.zero_left _) le_rfl (by simp) (by simp) (by linarith) hn hm (i := i)
    (j := k.rev) (by rw [Fin.val_rev]; omega)
  have h0 : M.electricOn 0 (fun _ ↦ Commute.zero_left _) = 0 := rfl
  rw [eigenvalues_eq_sub_mul_eigenvalues_rev _ (M.isSymmetric_plaquette ε) (c := 0)
    (b := (Δ ^ 3)⁻¹) (by positivity) (by rw [h0]; push_cast; rw [zero_smul]) hm, Fin.rev_rev] at h
  simp only [add_zero, mul_zero, zero_mul, zero_div] at h
  convert h using 1
  · congr 2; ring
  · ring

/-- **The plaquettes at fourth order.** If `8 Σᵢ |εᵢ| ≤ Δ`, every eigenvalue `e` of `H₀ + V` with
`2 |e| ≤ Δ` lies within `2048 (Σᵢ |εᵢ|)⁶ / Δ⁵` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν / Δ³` for an eigenvalue `ν` of
`Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space. Source: arXiv:1503.02312, lines 2367–2379
(the plaquette interactions as fourth-order processes, the odd orders vanishing). -/
theorem exists_hasEigenvalue_plaquette {e : ℝ} (he : 2 * |e| ≤ Δ)
    (hψ : HasEigenvalue (M.penalty Δ + M.hopping ε) e) :
    ∃ ν : ℝ, HasEigenvalue (M.plaquette ε) ν ∧
      |e - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3)| ≤
        2048 * (∑ i, |ε i|) ^ 6 / Δ ^ 5 := by
  obtain ⟨i, hi⟩ :=
    ((M.isSymmetric_penalty Δ).add (M.isSymmetric_hopping ε)).exists_eigenvalues_eq rfl hψ
  obtain rfl := RCLike.ofReal_injective hi
  have hle := (M.two_mul_abs_eigenvalues_le_iff hΔ ε h8 rfl rfl i).mp he
  have hn := i.isLt
  exact ⟨_, LinearMap.IsSymmetric.hasEigenvalue_eigenvalues _ rfl
    ⟨Module.finrank ℂ E - 1 - i, by omega⟩,
    M.abs_eigenvalues_sub_plaquette_le hΔ ε h8 rfl rfl
      (show (i : ℕ) + (Module.finrank ℂ E - 1 - i) + 1 = _ by omega)⟩

/-- **The second order of the loop method is a constant**: if `8 Σᵢ |εᵢ| ≤ Δ`, every
eigenvalue `e` of `H₀ + V` with `2 |e| ≤ Δ` is within `36 (Σᵢ |εᵢ|)⁴ / Δ³` of
`-2 Σᵢ εᵢ² / Δ`. Source: arXiv:1503.02312, lines 2373–2379 (the fourth order is the
second-leading one). -/
theorem abs_sub_secondOrder_le {e : ℝ} (he : 2 * |e| ≤ Δ)
    (hψ : HasEigenvalue (M.penalty Δ + M.hopping ε) e) :
    |e - -(2 * ∑ i, ε i ^ 2) / Δ| ≤ 36 * (∑ i, |ε i|) ^ 4 / Δ ^ 3 := by
  obtain ⟨ν, hν, hle⟩ := M.exists_hasEigenvalue_plaquette hΔ ε h8 he hψ
  have hS : 0 ≤ ∑ i, |ε i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hq : ∑ i, ε i ^ 4 ≤ (∑ i, |ε i|) ^ 4 := by
    calc ∑ i, ε i ^ 4 = ∑ i, |ε i| * |ε i| ^ 3 := Finset.sum_congr rfl fun i _ ↦ by
          rw [← (show Even 4 by decide).pow_abs]; ring
      _ ≤ ∑ i, |ε i| * (∑ j, |ε j|) ^ 3 := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ε j)) hi) 3) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hν' : |ν| ≤ 2 * ∑ i, ε i ^ 4 := by
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    refine le_of_mul_le_mul_right ?_ hx0
    calc |ν| * ‖x‖ = ‖M.plaquette ε x‖ := by
          rw [mem_eigenspace_iff.mp hx.1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i, ‖(ε i : ℂ) ^ 4 • M.plaquetteOp i (x : E)‖ := by
          rw [← Submodule.norm_coe, coe_plaquette_apply]
          exact norm_sum_le _ _
      _ ≤ ∑ i, ε i ^ 4 * (2 * ‖x‖) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            (show Even 4 by decide).pow_abs]
          exact mul_le_mul_of_nonneg_left ((M.plaq i).norm_plaquetteOp_apply_le _)
            (by positivity)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have h6 : 2048 * (∑ i, |ε i|) ^ 6 / Δ ^ 5 ≤ 32 * (∑ i, |ε i|) ^ 4 / Δ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2048 * (∑ i, |ε i|) ^ 6 * Δ ^ 3 =
          32 * (∑ i, |ε i|) ^ 4 * Δ ^ 3 * (8 * ∑ i, |ε i|) ^ 2 := by ring
      _ ≤ 32 * (∑ i, |ε i|) ^ 4 * Δ ^ 3 * Δ ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : |2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3| ≤ 4 * (∑ i, |ε i|) ^ 4 / Δ ^ 3 := by
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hΔ 3)]
    gcongr
    rw [abs_le] at hν' ⊢
    constructor <;> linarith
  calc |e - -(2 * ∑ i, ε i ^ 2) / Δ| = |(e - (-(2 * ∑ i, ε i ^ 2) / Δ +
        2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3)) +
          (2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (hle.trans h6) h4).trans_eq (by ring))

end Plaquette

end Lattice

end LoopMethodLattice

end LGT
