/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodLattice
import LGTLean.Net.Feshbach.FourthOrderTerms

/-!
# The loop method on several plaquettes: the effective Hamiltonian

This file computes the fourth-order effective Hamiltonian of the loop method for the ancillas of
`LGTLean.Examples.LoopMethodLattice`, on a Hilbert space of any dimension.

With `s = Σᵢ εᵢ²` and `q = Σᵢ εᵢ⁴`, every term of the fourth-order effective Hamiltonian
`LGT.Feshbach.fourthOrder` is computed exactly on `K`:
```
P V R V P = (2 s / Δ) P,        P V R² V P = (2 s / Δ²) P,
P V R V R V R V P = Δ⁻³ (Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†) + 4 s² - 2 q) P.
```
The last term contains the disconnected products `4 Δ⁻³ Σ_{i ≠ j} εᵢ² εⱼ²`, and these cancel
exactly against `½ (P V R² V P · P V R V P + P V R V P · P V R² V P) = (4 s² / Δ³) P`. The
effective Hamiltonian is the sum of the effective Hamiltonians of the single plaquettes
(`fourthOrderOn_eq`):
```
H_eff = -2 s / Δ + 2 q / Δ³ - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†).
```
So the cross terms between plaquettes cancel, and each plaquette receives the coefficient
`-εᵢ⁴ / Δ³`. The source prints no coefficient. The bounds on the spectrum are in
`LGTLean.Examples.LoopMethodSpectrum`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412). The fourth-order effective Hamiltonian is that of
`LGTLean.Net.Feshbach.FourthOrderTerms`, where its source is discussed.

## Main results

* `LGT.LoopMethodLattice.Lattice.thirdOrder_eq_zero`,
  `LGT.LoopMethodLattice.Lattice.fifthOrder_eq_zero`: the odd orders vanish.
* `LGT.LoopMethodLattice.Lattice.connectedFourth_apply_of_mem`: the fourth order before the
  subtraction, with the disconnected processes of two ancillas.
* `LGT.LoopMethodLattice.Lattice.fourthOrderOn_eq`: the fourth-order effective Hamiltonian on
  `K`, with the cross terms cancelled.
-/

namespace LGT

namespace LoopMethodLattice

open Feshbach Module.End LoopMethodBound

namespace Lattice

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Lattice ι E)

section Model

variable [Fintype ι]

/-! ### The penalty on few excitations -/

section Excitations

variable {u : E} (hu : u ∈ M.lowSpace)
include hu

/-- One hop excites one ancilla: `H₀ Wᵢ u = Δ Wᵢ u`. -/
theorem penalty_hops (Δ : ℝ) (i : ι) : M.penalty Δ (M.hops i u) = (Δ : ℂ) • M.hops i u := by
  classical
  have hk : ∀ k, M.hops i u - (M.plaq k).proj 0 (M.hops i u) =
      if k = i then M.hops i u else 0 := by
    intro k
    by_cases h : k = i
    · subst h
      rw [ite_eq_left rfl, M.proj_hops_self_of (M.mem_lowSpace.mp hu k), sub_zero]
    · rw [ite_eq_right h, M.proj_hops (Ne.symm h), M.mem_lowSpace.mp hu k, sub_self]
  rw [penalty_apply]
  simp only [hk, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two hops: `H₀ Wⱼ Wᵢ u = 2 Δ Wⱼ Wᵢ u` for `j ≠ i` (two ancillas excited), and
`H₀ Wᵢ² u = Δ (Wᵢ² u - 2 u)`. -/
theorem penalty_hops_hops [DecidableEq ι] (Δ : ℝ) (i j : ι) :
    M.penalty Δ (M.hops j (M.hops i u)) = (Δ : ℂ) • ((2 : ℂ) • M.hops j (M.hops i u) -
      if j = i then M.hops i (M.hops i u) + (2 : ℂ) • u else 0) := by
  have hp := M.mem_lowSpace.mp hu
  by_cases hji : j = i
  · subst j
    have hk : ∀ k, M.hops i (M.hops i u) - (M.plaq k).proj 0 (M.hops i (M.hops i u)) =
        if k = i then M.hops i (M.hops i u) - (2 : ℂ) • u else 0 := by
      intro k
      by_cases h : k = i
      · subst h
        rw [ite_eq_left rfl, M.proj_hops_hops_self_of (hp k)]
      · rw [ite_eq_right h, M.proj_hops (Ne.symm h), M.proj_hops (Ne.symm h), hp k, sub_self]
    rw [penalty_apply]
    simp only [hk, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    module
  · have hk : ∀ k, M.hops j (M.hops i u) - (M.plaq k).proj 0 (M.hops j (M.hops i u)) =
        (if k = i then M.hops j (M.hops i u) else 0) +
          (if k = j then M.hops j (M.hops i u) else 0) := by
      intro k
      by_cases hki : k = i
      · subst k
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hji), M.proj_hops hji,
          M.proj_hops_self_of (hp i), map_zero, sub_zero, add_zero]
      · by_cases hkj : k = j
        · subst k
          have hi : (M.plaq j).proj 0 (M.hops i u) = M.hops i u := by
            rw [M.proj_hops (Ne.symm hji), hp j]
          rw [ite_eq_right hki, ite_eq_left rfl, M.proj_hops_self_of hi, sub_zero, zero_add]
        · rw [ite_eq_right hki, ite_eq_right hkj, M.proj_hops (Ne.symm hkj),
            M.proj_hops (Ne.symm hki), hp k, sub_self, add_zero]
    rw [penalty_apply]
    simp only [hk, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hji, ite_false]
    module

omit hu in
/-- `V² u = Σᵢ Σⱼ εᵢ εⱼ Wⱼ Wᵢ u`. -/
theorem hopping_hopping_apply (ε : ι → ℝ) (u : E) :
    M.hopping ε (M.hopping ε u) = ∑ i, ∑ j, ((ε i : ℂ) * ε j) • M.hops j (M.hops i u) := by
  simp only [hopping_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]

end Excitations

/-! ### The orders up to four -/

section Orders

variable [M.lowSpace.HasOrthogonalProjection] {u : E} (hu : u ∈ M.lowSpace)
include hu

/-- The first order vanishes: `P V u = 0`. -/
theorem starProjection_hopping (ε : ι → ℝ) :
    M.lowSpace.starProjection (M.hopping ε u) = 0 := by
  have h : ∀ i, M.lowSpace.starProjection (M.hops i u) = 0 :=
    M.starProjection_word_eq_zero (R := LinearMap.id) (l := []) (fun _ _ ↦ rfl) hu ⟨0, rfl⟩
  simp only [hopping_apply, map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

/-- The second order: `P V² u = 2 (Σᵢ εᵢ²) u`. -/
theorem starProjection_hopping_hopping (ε : ι → ℝ) :
    M.lowSpace.starProjection (M.hopping ε (M.hopping ε u)) =
      (2 * ∑ i, (ε i : ℂ) ^ 2) • u := by
  classical
  simp only [hopping_hopping_apply, map_sum, map_smul, M.starProjection_hops_hops hu, smul_ite,
    smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul, Finset.mul_sum,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

/-- **Four hops through two given hops**: `P V² Wⱼ Wᵢ u`. -/
theorem starProjection_hopping_hopping_hops_hops [DecidableEq ι] (ε : ι → ℝ) (i j : ι) :
    M.lowSpace.starProjection (M.hopping ε (M.hopping ε (M.hops j (M.hops i u)))) =
      (if j = i then (ε i : ℂ) ^ 2 • M.plaquetteOp i u +
        (4 * ∑ k, (ε k : ℂ) ^ 2 - 6 * (ε i : ℂ) ^ 2) • u else 0) +
          (8 * (ε i : ℂ) * ε j) • u := by
  rw [hopping_hopping_apply]
  simp only [map_sum, map_smul, M.starProjection_hops_four hu]
  by_cases hji : j = i
  · subst j
    simp only [ite_and, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hs : ∑ k, ((ε k : ℂ) * ε k) • (4 : ℂ) • u = (4 * ∑ k, (ε k : ℂ) ^ 2) • u := by
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
    rw [hs]
    module
  · simp [hji, ite_and, smul_add, smul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq']
    module

/-- **The fourth power**: `P V⁴ u = Σᵢ εᵢ⁴ U_□ᵢ u + (12 s² - 6 q) u`, `s = Σᵢ εᵢ²`,
`q = Σᵢ εᵢ⁴`. -/
theorem starProjection_hopping_four (ε : ι → ℝ) :
    M.lowSpace.starProjection
        (M.hopping ε (M.hopping ε (M.hopping ε (M.hopping ε u)))) =
      ∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (12 * (∑ i, (ε i : ℂ) ^ 2) ^ 2 - 6 * ∑ i, (ε i : ℂ) ^ 4) • u := by
  classical
  set s := ∑ i, (ε i : ℂ) ^ 2
  rw [M.hopping_hopping_apply ε u]
  simp only [map_sum, map_smul, M.starProjection_hopping_hopping_hops_hops hu]
  have hi : ∀ i, ∑ j, ((ε i : ℂ) * ε j) • ((if j = i then (ε i : ℂ) ^ 2 • M.plaquetteOp i u +
      (4 * s - 6 * (ε i : ℂ) ^ 2) • u else 0) + (8 * (ε i : ℂ) * ε j) • u) =
      (ε i : ℂ) ^ 4 • M.plaquetteOp i u + (12 * (ε i : ℂ) ^ 2 * s - 6 * (ε i : ℂ) ^ 4) • u := by
    intro i
    simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, smul_smul]
    have hs : ∑ j, ((ε i : ℂ) * ε j * (8 * ε i * ε j)) • u = (8 * (ε i : ℂ) ^ 2 * s) • u := by
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
    rw [hs]
    module
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- `P V² Σᵢ εᵢ² Wᵢ² u = Σᵢ εᵢ⁴ U_□ᵢ u + (4 s² + 2 q) u`. -/
theorem starProjection_hopping_hopping_sum (ε : ι → ℝ) :
    M.lowSpace.starProjection (M.hopping ε (M.hopping ε
        (∑ i, (ε i : ℂ) ^ 2 • M.hops i (M.hops i u)))) =
      ∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (4 * (∑ i, (ε i : ℂ) ^ 2) ^ 2 + 2 * ∑ i, (ε i : ℂ) ^ 4) • u := by
  classical
  simp only [map_sum, map_smul, M.starProjection_hopping_hopping_hops_hops hu, ite_true]
  have hi : ∀ i, (ε i : ℂ) ^ 2 • ((ε i : ℂ) ^ 2 • M.plaquetteOp i u +
      (4 * ∑ k, (ε k : ℂ) ^ 2 - 6 * (ε i : ℂ) ^ 2) • u + (8 * (ε i : ℂ) * ε i) • u) =
      (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (4 * (ε i : ℂ) ^ 2 * ∑ k, (ε k : ℂ) ^ 2 + 2 * (ε i : ℂ) ^ 4) • u := fun i ↦ by
    module
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Orders

/-! ### The reduced resolvent -/

section Resolvent

variable [M.lowSpace.HasOrthogonalProjection] {Δ : ℝ} (hΔ : 0 < Δ) {R : E →ₗ[ℂ] E}
  (hR : ∀ x, R x ∈ M.lowSpaceᗮ ∧ M.penalty Δ (R x) = x - M.lowSpace.starProjection x)
include hΔ hR

/-- `R V u = Δ⁻¹ V u`: one ancilla is excited. -/
theorem resolvent_hopping (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    R (M.hopping ε u) = (Δ : ℂ)⁻¹ • M.hopping ε u := by
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  refine resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR ?_ ?_
  · rw [← Submodule.starProjection_apply_eq_zero_iff, map_smul, M.starProjection_hopping hu,
      smul_zero]
  · rw [map_smul, M.starProjection_hopping hu, sub_zero, hopping_apply, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, M.penalty_hops hu, smul_comm, inv_smul_smul₀ hΔc]

/-- `R Wⱼ Wᵢ u`: one ancilla excited (`j = i`, after removing the return to `K`) or two. -/
theorem resolvent_hops_hops [DecidableEq ι] {u : E} (hu : u ∈ M.lowSpace) (i j : ι) :
    R (M.hops j (M.hops i u)) = if j = i then (Δ : ℂ)⁻¹ • (M.hops i (M.hops i u) - (2 : ℂ) • u)
      else (2 * (Δ : ℂ))⁻¹ • M.hops j (M.hops i u) := by
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR ?_ ?_
    · rw [← Submodule.starProjection_apply_eq_zero_iff, map_smul, map_sub, map_smul,
        M.starProjection_hops_hops hu, ite_eq_left rfl, M.starProjection_of_mem hu, sub_self,
        smul_zero]
    · rw [map_smul, map_sub, map_smul, M.penalty_hops_hops hu, ite_eq_left rfl,
        M.penalty_apply_of_mem _ hu, M.starProjection_hops_hops hu, ite_eq_left rfl,
        ← inv_smul_smul₀ hΔc (M.hops i (M.hops i u) - (2 : ℂ) • u)]
      congr 1
      module
  · rw [ite_eq_right hji]
    refine resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR ?_ ?_
    · rw [← Submodule.starProjection_apply_eq_zero_iff, map_smul, M.starProjection_hops_hops hu,
        ite_eq_right (Ne.symm hji), smul_zero]
    · rw [map_smul, M.penalty_hops_hops hu, ite_eq_right hji, sub_zero,
        M.starProjection_hops_hops hu, ite_eq_right (Ne.symm hji), sub_zero, smul_smul,
        smul_smul, show (2 * (Δ : ℂ))⁻¹ * Δ * 2 = 1 by field_simp, one_smul]

/-- **`R V² u` in closed form**: `R V² u = (2 Δ)⁻¹ (V² u + Σᵢ εᵢ² Wᵢ² u - 4 s u)`. The two
ancillas excited cost `2 Δ`; one ancilla excited costs `Δ`. -/
theorem resolvent_hopping_hopping (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    R (M.hopping ε (M.hopping ε u)) = (2 * (Δ : ℂ))⁻¹ • (M.hopping ε (M.hopping ε u) +
      ∑ i, (ε i : ℂ) ^ 2 • M.hops i (M.hops i u) - (4 * ∑ i, (ε i : ℂ) ^ 2) • u) := by
  classical
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [M.hopping_hopping_apply, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj : ∀ j, ((ε i : ℂ) * ε j) • R (M.hops j (M.hops i u)) =
      ((ε i : ℂ) * ε j) • ((2 * (Δ : ℂ))⁻¹ • M.hops j (M.hops i u)) +
        if j = i then (ε i : ℂ) ^ 2 • ((2 * (Δ : ℂ))⁻¹ • M.hops i (M.hops i u) -
          (Δ : ℂ)⁻¹ • (2 : ℂ) • u) else 0 := by
    intro j
    rw [M.resolvent_hops_hops hΔ hR hu]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      field_simp
      module
    · rw [ite_eq_right hji, ite_eq_right hji, add_zero]
  simp only [map_sum, map_smul, hj, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_comm _ (2 * (Δ : ℂ))⁻¹, ← Finset.smul_sum]
  module

/-- **`P V R` from `R V P`**: `P V R y = Δ⁻¹ P V y`. -/
theorem starProjection_hopping_resolvent (ε : ι → ℝ) (y : E) :
    M.lowSpace.starProjection (M.hopping ε (R y)) =
      (Δ : ℂ)⁻¹ • M.lowSpace.starProjection (M.hopping ε y) := by
  have h := starProjection_apply_resolvent (M.isSymmetric_penalty Δ) (M.isSymmetric_hopping ε)
    hR (c := Δ⁻¹) (fun x hx ↦ by rw [Complex.ofReal_inv]; exact M.resolvent_hopping hΔ hR ε hx) y
  rwa [Complex.ofReal_inv] at h

/-- The reduced resolvent commutes with the parity of each ancilla, so the parity argument applies
to the words of perturbation theory. -/
theorem parity_resolvent (a : ι) (x : E) :
    (M.plaq a).parity (R x) = R ((M.plaq a).parity x) := by
  have hc : Commute (M.plaq a).parity (M.penalty Δ) := Commute.sum_right _ _ _ fun i _ ↦ by
    by_cases h : a = i
    · subst h
      exact ((Commute.one_right _).sub_right ((M.plaq a).parity_mul_proj.trans
        (M.plaq a).proj_mul_parity.symm)).smul_right _
    · exact M.commute_of_mem h (M.plaq a).parity_mem ((M.plaq i).penalty_mem Δ)
  refine (resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR
    ((Submodule.mem_orthogonal _ _).mpr fun k hk ↦ ?_) ?_).symm
  · rw [← (M.plaq a).isSymmetric_parity, M.parity_apply_of_mem hk a]
    exact Submodule.inner_right_of_mem_orthogonal hk (hR x).1
  · rw [← comm_apply hc, (hR x).2, map_sub, M.starProjection_parity,
      M.parity_apply_of_mem (Submodule.starProjection_apply_mem _ _) a]

/-- **The third order vanishes**: `P V R V R V P = 0`. Source: arXiv:1503.02312,
lines 2373–2379. -/
theorem thirdOrder_eq_zero (ε : ι → ℝ) : ∀ u ∈ M.lowSpace,
    M.lowSpace.starProjection (M.hopping ε (R (M.hopping ε (R (M.hopping ε u))))) = 0 := by
  intro u hu
  have hz : ∀ i j k, M.lowSpace.starProjection (M.hops k (R (M.hops j (R (M.hops i u))))) = 0 :=
    fun i j ↦ M.starProjection_word_eq_zero (M.parity_resolvent hΔ hR) hu (l := [j, i]) ⟨1, rfl⟩
  simp only [hopping_apply, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

/-- The fifth-order word with a squared resolvent vanishes: `P V R² V R V P = 0`. -/
theorem thirdOrder_resolvent_eq_zero (ε : ι → ℝ) : ∀ u ∈ M.lowSpace,
    M.lowSpace.starProjection (M.hopping ε (R (R (M.hopping ε (R (M.hopping ε u)))))) = 0 := by
  intro u hu
  rw [M.starProjection_hopping_resolvent hΔ hR, M.thirdOrder_eq_zero hΔ hR ε u hu, smul_zero]

/-- **The fifth order vanishes**: `P V R V R V R V R V P = 0`. Source: arXiv:1503.02312,
lines 2373–2379. -/
theorem fifthOrder_eq_zero (ε : ι → ℝ) : ∀ u ∈ M.lowSpace,
    M.lowSpace.starProjection (M.hopping ε (R (M.hopping ε (R (M.hopping ε (R (M.hopping ε
      (R (M.hopping ε u))))))))) = 0 := by
  intro u hu
  have hz : ∀ i j k l m, M.lowSpace.starProjection (M.hops m (R (M.hops l
      (R (M.hops k (R (M.hops j (R (M.hops i u))))))))) = 0 := fun i j k l ↦
    M.starProjection_word_eq_zero (M.parity_resolvent hΔ hR) hu (l := [l, k, j, i]) ⟨2, rfl⟩
  simp only [hopping_apply, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

/-! ### The effective Hamiltonian -/

/-- **The second order is a constant**: `-P V R V P = -(2 s / Δ) P` on `K`, `s = Σᵢ εᵢ²`.
Source: arXiv:1503.02312, lines 2373–2379. -/
theorem effective_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    effective M.lowSpace (M.hopping ε) R u = (-(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ) • u := by
  rw [effective_apply, M.starProjection_of_mem hu, M.resolvent_hopping hΔ hR ε hu, map_smul,
    map_smul, M.starProjection_hopping_hopping hu, smul_smul]
  module

/-- `P V R² V P = (2 s / Δ²) P` on `K`. -/
theorem admixture_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    admixture M.lowSpace (M.hopping ε) R u = (2 * (∑ i, (ε i : ℂ) ^ 2) / Δ ^ 2) • u := by
  rw [admixture_apply, M.starProjection_of_mem hu, M.resolvent_hopping hΔ hR ε hu, map_smul,
    M.resolvent_hopping hΔ hR ε hu]
  simp only [map_smul, M.starProjection_hopping_hopping hu, smul_smul]
  module

/-- **The connected fourth order**:
`-P V R V R V R V P = -Δ⁻³ (Σᵢ εᵢ⁴ U_□ᵢ + (4 s² - 2 q))` on `K`, `s = Σᵢ εᵢ²`,
`q = Σᵢ εᵢ⁴`. Besides the loops of every ancilla around its plaquette, it contains the
disconnected processes of two ancillas, `-4 Δ⁻³ Σ_{i ≠ j} εᵢ² εⱼ²`. Source: arXiv:1503.02312,
lines 2367–2379 and the figure `loopfig`. -/
theorem connectedFourth_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    connectedFourth M.lowSpace (M.hopping ε) R u =
      -(((Δ : ℂ) ^ 3)⁻¹ • (∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (4 * (∑ i, (ε i : ℂ) ^ 2) ^ 2 - 2 * ∑ i, (ε i : ℂ) ^ 4) • u)) := by
  rw [connectedFourth_apply, M.starProjection_of_mem hu, M.resolvent_hopping hΔ hR ε hu,
    map_smul, map_smul, M.resolvent_hopping_hopping hΔ hR ε hu,
    M.starProjection_hopping_resolvent hΔ hR ε]
  simp only [map_smul, map_add, map_sub, M.starProjection_hopping_four hu,
    M.starProjection_hopping_hopping_sum hu, M.starProjection_hopping_hopping hu]
  module

/-- **The fourth-order effective Hamiltonian of the loop method on several plaquettes**:
`H_eff = (-2 s / Δ + 2 q / Δ³) - Δ⁻³ Σᵢ εᵢ⁴ U_□ᵢ` on `K`, that is
`Σᵢ [-2 εᵢ² / Δ + 2 εᵢ⁴ / Δ³ - (εᵢ⁴ / Δ³) (U_□ᵢ + U_□ᵢ†)]`, the sum of the effective
Hamiltonians of the single plaquettes: the disconnected processes of two ancillas in
`-P V R V R V R V P` cancel against `½ (A B + B A)`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem fourthOrder_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    fourthOrder M.lowSpace (M.hopping ε) R u =
      (-(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ + 2 * (∑ i, (ε i : ℂ) ^ 4) / Δ ^ 3) • u -
        ((Δ : ℂ) ^ 3)⁻¹ • ∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u := by
  rw [fourthOrder_apply, M.effective_apply_of_mem hΔ hR ε hu,
    M.connectedFourth_apply_of_mem hΔ hR ε hu, M.admixture_apply_of_mem hΔ hR ε hu, map_smul,
    map_smul, M.effective_apply_of_mem hΔ hR ε hu, M.admixture_apply_of_mem hΔ hR ε hu]
  module

/-- **On the low-energy space, `H_eff = c - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)`** with
`c = -2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem fourthOrderOn_eq (ε : ι → ℝ) :
    fourthOrderOn M.lowSpace (M.hopping ε) R =
      (-(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ + 2 * (∑ i, (ε i : ℂ) ^ 4) / Δ ^ 3) • 1 -
        ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε := by
  ext φ
  change fourthOrder M.lowSpace (M.hopping ε) R φ = _
  rw [M.fourthOrder_apply_of_mem hΔ hR ε φ.property]
  simp [M.coe_plaquette_apply]

end Resolvent

end Model

end Lattice

end LoopMethodLattice

end LGT
