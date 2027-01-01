/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDHypercubicLimit
import LGTLean.Examples.CompactQEDLocalEnergy
import LGTLean.Examples.CompactQEDThermodynamicLimit
import LGTLean.Gauge.Lattices.HypercubicCube

/-!
# Compact QED on `ℤ^d`: the energy per site in infinite volume

Let `e(g)` be the ground state energy density of compact QED,
`e(g) = lim E(L)/L^d` for the ground state energies `E(L)` of the finite cubes `{0, …, L - 1}^d`
(`LGT.CompactQED.energyDensity`). This file proves that it is the energy per site of the ground
states in infinite volume, at every coupling `g ≠ 0` and in every dimension, with no truncation of
the fluxes.

* Let `ω` be a limit of ground states of finite sets of plaquettes that exhaust `ℤ^d`, and let
  `E_ω(L)` be the energy of the links and plaquettes of the cube `{0, …, L - 1}^d` in the state `ω`
  (`LGT.CompactQED.cubeLocalEnergy`). Then

  `e ≤ E_ω(L)/L^d ≤ e + d (d - 1)/(g² L) + (d (d - 1)/g²) ((1 + 1/L)^d - (1 - 1/L)^d)`

  (`LGT.CompactQED.cubeLocalEnergy_bounds`), so that `E_ω(L)/L^d → e`
  (`LGT.CompactQED.tendsto_cubeLocalEnergy`).
* If `ω` is invariant under the translations of `ℤ^d`, the energy per site

  `Σ_μ (g²/2) ω(l_{(0,μ)}²) + Σ_{μ<ν} ω(h_{(0,μν)})`

  (`LGT.CompactQED.energyPerSite`) is `e` (`LGT.CompactQED.energyPerSite_eq_energyDensity`). For
  `d ≥ 2` and `g⁴ > 48 e (d - 1)`, `e = 2.718…`, this holds for the unique limit of infinite volume
  (`LGT.CompactQED.existsUnique_isInfiniteVolumeLimit_hypercubic`,
  `LGT.CompactQED.IsInfiniteVolumeLimit.energyPerSite_eq`).

The proof is the comparison of a region with its boundary of
`LGTLean/Examples/CompactQEDLocalEnergy.lean` for the cubes. It uses no gap; at weak coupling the
statement does not say in which phase the state `ω` is, or that it is unique. That the energy
density is attained by the ground states in infinite volume is standard in quantum spin systems; the
statement for the unbounded electric energies and the constants are the library's own. Energies are
per vertex, for a fixed lattice spacing.

## Main definitions

* `LGT.CompactQED.cubeLocalEnergy` — the energy of a cube in a state of infinite volume.
* `LGT.CompactQED.energyPerSite` — **the energy per site**.

## Main results

* `LGT.CompactQED.cubeLocalEnergy_bounds`, `LGT.CompactQED.tendsto_cubeLocalEnergy`.
* `LGT.CompactQED.energyPerSite_eq_energyDensity`,
  `LGT.CompactQED.IsInfiniteVolumeLimit.energyPerSite_eq` — **the energy per site is the energy
  density**.
-/

open Filter Finset ManyBody Topology
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail

variable {d : ℕ} {g : ℝ}

/-- **The energy of the cube `{0, …, L - 1}^d`** in a state `ω` of the local observables of
`ℤ^d`. -/
def cubeLocalEnergy (g : ℝ) (ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ) (L : ℕ) : ℝ :=
  localEnergy (hypercubicTorus 0 d) hypercubicSquare g ω (univ.map (cubeLink (L := L)))
    (univ.map (cubeSquare (L := L)))

/-- **The energy per site** of a state `ω` of the local observables of `ℤ^d`: the electric energy of
the `d` links and the magnetic energy of the `d (d - 1)/2` plaquettes at the origin. It is meant for
states that are invariant under translations. -/
def energyPerSite (g : ℝ) (ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ) : ℝ :=
  g ^ 2 / 2 * ∑ μ, meanSquareFlux ω (0, μ) +
    ∑ q, (ω (plaquetteTerm (hypercubicTorus 0 d) hypercubicSquare g (0, q))).re

/-! ### The cube as a region of `ℤ^d` -/

private theorem support_cubeSquare_subset (L : ℕ) :
    ∀ p ∈ univ.map (cubeSquare (L := L) (d := d)),
      (hypercubicSquare p).2.finsuppFlow.support ⊆ univ.map (cubeLink (L := L)) := by
  intro p hp e he
  obtain ⟨p, -, rfl⟩ := mem_map.1 hp
  by_contra h
  rw [Finsupp.mem_support_iff, Lattice.Path.coe_finsuppFlow] at he
  exact he (flow_cubeSquare_of_notMem p fun ⟨e', h'⟩ ↦ h (h' ▸ mem_map_of_mem _ (mem_univ e')))

/-- **The least energy of the cube as a region of `ℤ^d`** is the ground state energy of the open
hypercubic lattice, also without static charges. -/
theorem leastEnergy_cube (hg : g ≠ 0) (L : ℕ) :
    leastEnergy hypercubicSquare g (univ.map (cubeLink (L := L) (d := d)))
      (univ.map (cubeSquare (L := L))) = cubeEnergy d g L := by
  rw [cubeEnergy, groundEnergy_gauss hg]
  refine groundEnergy_volumeSystem_map
    (isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g))
      (by positivity) (fun z ↦ by positivity) (by simp) cubeLink cubeSquare (fun p e ↦ ?_)
        fun p e he ↦ ?_
  · rw [Lattice.Path.coe_finsuppFlow]
    exact flow_cubeSquare p e
  · rw [Lattice.Path.coe_finsuppFlow]
    exact flow_cubeSquare_of_notMem p he

private theorem encard_le (e : (Fin d → ZMod 0) × Fin d) :
    {p | e ∈ (hypercubicSquare p).2.finsuppFlow.support}.encard ≤ (2 * (d - 1) + 1 : ℕ) :=
  (encard_setOf_mem_hypercubicSquare_le e).trans (by exact_mod_cast Nat.le_succ _)

section Limit

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {F : ι → Finset ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2})}
  {ψ : ι → ℓ²((Fin d → ZMod 0) × Fin d →₀ ℤ, ℂ)}
  {ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ}

/-- **The energy of a cube in infinite volume.** Let `ω` be a limit of ground states of compact QED
in finite sets of plaquettes that exhaust `ℤ^d`, at any coupling `g ≠ 0`. The energy of the cube
`{0, …, L - 1}^d` in the state `ω`, per site, lies between the ground state energy density `e` and
`e + d (d - 1)/(g² L) + (d (d - 1)/g²) ((1 + 1/L)^d - (1 - 1/L)^d)`. -/
theorem cubeLocalEnergy_bounds (hg : g ≠ 0) (hF : Tendsto F l atTop)
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables _) (ψ i) A) l (𝓝 (ω A)))
    (hψ : ∀ i, IsVolumeGroundState (Λ := hypercubicTorus 0 d) hypercubicSquare g (F i) (ψ i))
    {L : ℕ} (hL : 0 < L) :
    energyDensity d g ≤ cubeLocalEnergy g ω L / (L : ℝ) ^ d ∧
      cubeLocalEnergy g ω L / (L : ℝ) ^ d ≤ energyDensity d g + d * (d - 1) / (g ^ 2 * L) +
        d * (d - 1) / g ^ 2 * ((1 + 1 / (L : ℝ)) ^ d - (1 - 1 / (L : ℝ)) ^ d) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := groundEnergy_le_localEnergy hlim hψ hg abs_finsuppFlow_hypercubicSquare_le encard_le
    (Nat.succ_pos _) (support_cubeSquare_subset L)
  obtain ⟨D, hDc, hD⟩ := exists_cubeBoundary (d := d) hL
  have h2 := localEnergy_le hlim hψ hg abs_finsuppFlow_hypercubicSquare_le encard_le
    (Nat.succ_pos _) (support_cubeSquare_subset L) hF (D := D) fun p hp hdis ↦ by
      obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 hdis
      obtain ⟨e, -, rfl⟩ := mem_map.1 he'
      rw [Finsupp.mem_support_iff, Lattice.Path.coe_finsuppFlow] at he
      exact hD p hp e he
  rw [leastEnergy_cube hg] at h1 h2
  rw [hDc] at h2
  refine ⟨(energyDensity_le hg hL).trans (div_le_div_of_nonneg_right h1 (by positivity)), ?_⟩
  refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
  rw [add_div]
  refine add_le_add (cubeEnergy_div_le hg hL) (le_of_eq ?_)
  have h3 : (1 + 1 / (L : ℝ)) ^ d = (L + 1) ^ d / (L : ℝ) ^ d := by
    rw [← div_pow]
    congr 1
    field_simp
  have h4 : (1 - 1 / (L : ℝ)) ^ d = (L - 1) ^ d / (L : ℝ) ^ d := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [h3, h4, ← sub_div]
  field_simp

/-- **The energy density of a ground state in infinite volume is the ground state energy density**:
`E_ω(L)/L^d → e` for every limit `ω` of ground states of compact QED in finite sets of plaquettes
that exhaust `ℤ^d`, at any coupling `g ≠ 0`. -/
theorem tendsto_cubeLocalEnergy (hg : g ≠ 0) (hF : Tendsto F l atTop)
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables _) (ψ i) A) l (𝓝 (ω A)))
    (hψ : ∀ i, IsVolumeGroundState (Λ := hypercubicTorus 0 d) hypercubicSquare g (F i) (ψ i)) :
    Tendsto (fun L : ℕ ↦ cubeLocalEnergy g ω L / (L : ℝ) ^ d) atTop (𝓝 (energyDensity d g)) := by
  have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun L : ℕ ↦ energyDensity d g + d * (d - 1) / g ^ 2 * (1 / (L : ℝ)) +
      d * (d - 1) / g ^ 2 * ((1 + 1 / (L : ℝ)) ^ d - (1 - 1 / (L : ℝ)) ^ d)) atTop
        (𝓝 (energyDensity d g)) := by
    have h2 := ((h0.const_mul ((d : ℝ) * (d - 1) / g ^ 2)).const_add (energyDensity d g)).add
      ((((h0.const_add 1).pow d).sub ((h0.const_sub 1).pow d)).const_mul
        ((d : ℝ) * (d - 1) / g ^ 2))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    ((eventually_gt_atTop 0).mono fun L hL ↦ (cubeLocalEnergy_bounds hg hF hlim hψ hL).1)
      ((eventually_gt_atTop 0).mono fun L hL ↦
        (cubeLocalEnergy_bounds hg hF hlim hψ hL).2.trans (le_of_eq ?_))
  rw [mul_one_div, div_div]

/-! ### States that are invariant under translations -/

omit [l.NeBot] in
private theorem meanSquareFlux_eq (hω : ∀ a A, ω (translate a A) = ω A)
    (e : (Fin d → ZMod 0) × Fin d) : meanSquareFlux ω e = meanSquareFlux ω (0, e.2) := by
  have h1 := meanSquareFlux_eq_of_relabelLinks (σ := translateLink e.1) (hω e.1) (0, e.2)
  rwa [show translateLink e.1 (0, e.2) = e from Prod.ext (zero_add _) rfl] at h1

private theorem plaquetteTerm_eq (hω : ∀ a A, ω (translate a A) = ω A)
    (p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    ω (plaquetteTerm (hypercubicTorus 0 d) hypercubicSquare g p) =
      ω (plaquetteTerm (hypercubicTorus 0 d) hypercubicSquare g (0, p.2)) := by
  have h1 := (isLatticeSymmetry_translate p.1).relabelLinks_plaquetteTerm (g := g) (0, p.2)
  rw [show translatePlaq p.1 (0, p.2) = p from Prod.ext (zero_add _) rfl] at h1
  rw [← h1]
  exact hω p.1 _

/-- The energy of a cube in a state that is invariant under translations. -/
theorem cubeLocalEnergy_eq (hω : ∀ a A, ω (translate a A) = ω A) {L : ℕ} (hL : 0 < L) :
    cubeLocalEnergy g ω L = ((1 - 1 / (L : ℝ)) * (g ^ 2 / 2 * ∑ μ, meanSquareFlux ω (0, μ)) +
      (1 - 1 / (L : ℝ)) ^ 2 *
        ∑ q, (ω (plaquetteTerm (hypercubicTorus 0 d) hypercubicSquare g (0, q))).re) *
          (L : ℝ) ^ d := by
  have h1 : ∑ e ∈ univ.map (cubeLink (L := L) (d := d)), meanSquareFlux ω e =
      (1 - 1 / (L : ℝ)) * (L : ℝ) ^ d * ∑ μ, meanSquareFlux ω (0, μ) :=
    (sum_congr rfl fun e _ ↦ meanSquareFlux_eq hω e).trans
      (sum_cubeLink hL fun μ ↦ meanSquareFlux ω (0, μ))
  have h2 : ∑ p ∈ univ.map (cubeSquare (L := L) (d := d)),
      (ω (plaquetteTerm (hypercubicTorus 0 d) hypercubicSquare g p)).re =
        (1 - 1 / (L : ℝ)) ^ 2 * (L : ℝ) ^ d *
          ∑ q, (ω (plaquetteTerm (hypercubicTorus 0 d) hypercubicSquare g (0, q))).re :=
    (sum_congr rfl fun p _ ↦ congrArg Complex.re (plaquetteTerm_eq hω p)).trans
      (sum_cubeSquare hL fun q ↦
        (ω (plaquetteTerm (hypercubicTorus 0 d) hypercubicSquare g (0, q))).re)
  rw [cubeLocalEnergy, localEnergy, h1, h2]
  ring

private theorem tendsto_weights (a b : ℝ) :
    Tendsto (fun L : ℕ ↦ (1 - 1 / (L : ℝ)) * a + (1 - 1 / (L : ℝ)) ^ 2 * b) atTop (𝓝 (a + b)) := by
  have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  simpa using (h0.mul_const a).add ((h0.pow 2).mul_const b)

/-- **The energy per site is the ground state energy density.** Let `ω` be a limit of ground states
of compact QED in finite sets of plaquettes that exhaust `ℤ^d`, at any coupling `g ≠ 0`, and let `ω`
be invariant under translations. Then
`Σ_μ (g²/2) ω(l_{(0,μ)}²) + Σ_{μ<ν} ω(h_{(0,μν)}) = lim E(L)/L^d`. -/
theorem energyPerSite_eq_energyDensity (hg : g ≠ 0) (hF : Tendsto F l atTop)
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables _) (ψ i) A) l (𝓝 (ω A)))
    (hψ : ∀ i, IsVolumeGroundState (Λ := hypercubicTorus 0 d) hypercubicSquare g (F i) (ψ i))
    (hω : ∀ a A, ω (translate a A) = ω A) : energyPerSite g ω = energyDensity d g := by
  have h1 := tendsto_cubeLocalEnergy hg hF hlim hψ
  have h2 : Tendsto (fun L : ℕ ↦ cubeLocalEnergy g ω L / (L : ℝ) ^ d) atTop
      (𝓝 (energyPerSite g ω)) := by
    rw [energyPerSite]
    refine (tendsto_weights _ _).congr' ((eventually_gt_atTop 0).mono fun L hL ↦ ?_)
    have hL' : (L : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL.ne')
    beta_reduce
    rw [cubeLocalEnergy_eq hω hL, mul_div_cancel_right₀ _ hL']
  exact tendsto_nhds_unique h2 h1

end Limit

/-- **The energy per site of the state of infinite volume is the ground state energy density**, at
every coupling at which the limit of infinite volume exists. At strong coupling, `d ≥ 2` and
`g⁴ > 48 e (d - 1)`, it exists and is unique
(`LGT.CompactQED.existsUnique_isInfiniteVolumeLimit_hypercubic`). -/
theorem IsInfiniteVolumeLimit.energyPerSite_eq (hg : g ≠ 0)
    {ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit (Λ := hypercubicTorus 0 d) hypercubicSquare g ω) :
    energyPerSite g ω = energyDensity d g := by
  choose ψ hψ _ using fun F ↦ exists_isVolumeGroundState (Λ := hypercubicTorus 0 d)
    (plaq := hypercubicSquare) hg F
  exact energyPerSite_eq_energyDensity hg tendsto_id (hω ψ hψ) hψ (hω.translate hg)

end CompactQED

end LGT
