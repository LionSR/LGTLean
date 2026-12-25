/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPhysicalEnergy
import LGTLean.Reduction.HypercubicEnergyDensity

/-!
# The ground state energy density of compact QED in infinite volume

Let `E(L)` be the ground state energy of compact QED

`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)`

without static charges on the open hypercubic lattice `{0, …, L - 1}^d`
(`LGT.CompactQED.cubeEnergy`), and `E_N(L)` that of the `ℤ_N` theory
(`LGT.ZNLimit.cubeEnergy`). For every dimension `d` and every coupling `g ≠ 0`:

* `E(L)/L^d` converges to the energy density `e(g)` of infinite volume, and
  `e ≤ E(L)/L^d ≤ e + d (d - 1)/(g² L)` for every `L ≥ 1`
  (`LGT.CompactQED.energyDensity_le`, `LGT.CompactQED.cubeEnergy_div_le`); the same holds for the
  energy density `e_N(g)` of the `ℤ_N` theory;
* `|e_N - e| ≤ d ε` for the `N` of `LGT.ZNLimit.abs_groundEnergy_gauss_sub_le`
  (`LGT.ZNLimit.abs_energyDensity_sub_le`), so that `e_N → e`
  (`LGT.ZNLimit.tendsto_energyDensity`);
* `E_N(L)/L^d → e` when `N → ∞` and `L → ∞` jointly, in any order and at any relative rate
  (`LGT.ZNLimit.tendsto_cubeEnergy`): **the limit of the continuous gauge group and that of infinite
  volume commute**.

**The energy density is computed by finite matrices with a known error.** For the `ℤ_N` theory on
the lattice of side `L`, a matrix of size `N^{d(L-1)L^{d-1}}`,

`|E_N(L)/L^d - e| ≤ d ε + d (d - 1)/(g² L)`,

(`LGT.ZNLimit.abs_cubeEnergy_div_sub_le`), and the least eigenvalue of the theory with the fluxes
`|l_e| ≤ M`, divided by `L^d`, lies between `e` and `e + d (d - 1)/(g² L) + d ε` for
`M ≥ √(8 e n)/g² + log(1 + 4n/(g² ε))`, `n = 4d` (`LGT.CompactQED.energyDensity_le_of_register`,
`LGT.CompactQED.register_le_energyDensity`). There is no hypothesis on a gap, a phase or an order of
limits. The first error is that of the truncation of the links, the second that of the boundary.

The Hamiltonians are those of arXiv:1503.02312, `eq:abKS` (line 726) and lines 856–866, which states
that the `ℤ_N` theory "will correspond" to compact QED. The bounds are the library's own, and their
constants are not optimized. Energies are per vertex, for a fixed lattice spacing; the continuum
limit is not considered.

## Main definitions

* `LGT.CompactQED.cubeEnergy`, `LGT.ZNLimit.cubeEnergy` — the energies of finite lattices.
* `LGT.CompactQED.energyDensity`, `LGT.ZNLimit.energyDensity` — those of infinite volume.

## Main results

* `LGT.CompactQED.tendsto_cubeEnergy`, `LGT.CompactQED.cubeEnergy_div_le` — the infinite volume
  limit and the error of a finite lattice.
* `LGT.ZNLimit.abs_energyDensity_sub_le`, `LGT.ZNLimit.tendsto_energyDensity` — `ℤ_N` against `U(1)`
  in infinite volume.
* `LGT.ZNLimit.tendsto_cubeEnergy` — **the joint limit**.
* `LGT.ZNLimit.abs_cubeEnergy_div_sub_le`, `LGT.CompactQED.register_le_energyDensity` — **finite
  matrices**.
-/

noncomputable section

namespace LGT

open Finset FluxTail Real Filter Topology

variable {g : ℝ} {d : ℕ}

/-! ### The Hamiltonians as flux systems -/

section Flux

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x}

omit [Fintype P] in
theorem CompactQED.isFluxSystem : IsFluxSystem (CompactQED.hopData Λ plaq g)
    (fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) ((g ^ 2)⁻¹ / 2) fun p ↦ (plaq p).2.flow where
  diag _ := mul_sum _ _ _
  perm _ _ := rfl
  coeff _ _ := rfl

omit [Fintype P] in
theorem ZNLimit.isFluxSystem (N : ℕ) : IsFluxSystem (hopDataZN Λ plaq N g)
    (fun z : ZMod N ↦ coupling N g * (1 - cos (2 * π / N * z.val))) ((g ^ 2)⁻¹ / 2)
    fun p ↦ reduce E N (plaq p).2.flow where
  diag _ := mul_sum _ _ _
  perm _ _ := rfl
  coeff _ _ := rfl

end Flux

/-- The number of links is at most `d L^d`. -/
theorem card_hypercubicOpenLink_le (L d : ℕ) :
    (Fintype.card (HypercubicOpenLink L d) : ℝ) ≤ d * (L : ℝ) ^ d := by
  rw [card_hypercubicOpenLink]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 : (L - 1) * L ^ (d - 1) ≤ L ^ d := by
      calc _ ≤ L * L ^ (d - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = L ^ d := mul_pow_sub_one hd.ne' L
    exact_mod_cast Nat.mul_le_mul_left d h1

/-! ### Compact QED -/

namespace CompactQED

/-- **The ground state energy of compact QED without static charges** on the open hypercubic lattice
`{0, …, L - 1}^d`. -/
def cubeEnergy (d : ℕ) (g : ℝ) (L : ℕ) : ℝ :=
  (hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy
    {l | ∀ v, (hypercubicOpen L d).divergence l v = 0}

/-- **The ground state energy density of compact QED in infinite volume**, the energy per vertex. -/
def energyDensity (d : ℕ) (g : ℝ) : ℝ :=
  limUnder atTop fun L : ℕ ↦ cubeEnergy d g L / (L : ℝ) ^ d

theorem exists_energyDensity (hg : g ≠ 0) (d : ℕ) :
    ∃ e, Tendsto (fun L : ℕ ↦ cubeEnergy d g L / (L : ℝ) ^ d) atTop (𝓝 e) ∧
      ∀ L : ℕ, 0 < L → e ≤ cubeEnergy d g L / (L : ℝ) ^ d ∧
        cubeEnergy d g L / (L : ℝ) ^ d ≤ e + d * (d - 1) / (g ^ 2 * L) := by
  obtain ⟨e, h1, h2⟩ := FluxTail.exists_energyDensity (d := d) (χ := AddMonoidHom.id ℤ)
    (𝓗 := fun L ↦ hopData (hypercubicOpen L d) hypercubicOpenSquare g) (fun L ↦ isFluxSystem)
    (by positivity) (fun z ↦ by positivity) (by simp)
  simp only [← groundEnergy_gauss hg] at h1 h2
  refine ⟨e, h1, fun L hL ↦ ⟨(h2 L hL).1, (h2 L hL).2.trans (le_of_eq ?_)⟩⟩
  field_simp

/-- **The energy density converges** in infinite volume, in any dimension and at any coupling. -/
theorem tendsto_cubeEnergy (hg : g ≠ 0) (d : ℕ) :
    Tendsto (fun L : ℕ ↦ cubeEnergy d g L / (L : ℝ) ^ d) atTop (𝓝 (energyDensity d g)) :=
  tendsto_nhds_limUnder ((exists_energyDensity hg d).imp fun _ h ↦ h.1)

/-- **A finite lattice gives an upper bound** of the energy density. -/
theorem energyDensity_le (hg : g ≠ 0) {L : ℕ} (hL : 0 < L) :
    energyDensity d g ≤ cubeEnergy d g L / (L : ℝ) ^ d := by
  obtain ⟨e, h1, h2⟩ := exists_energyDensity hg d
  rw [tendsto_nhds_unique (tendsto_cubeEnergy hg d) h1]
  exact (h2 L hL).1

/-- **The error of a finite lattice** is at most `d (d - 1)/(g² L)`. -/
theorem cubeEnergy_div_le (hg : g ≠ 0) {L : ℕ} (hL : 0 < L) :
    cubeEnergy d g L / (L : ℝ) ^ d ≤ energyDensity d g + d * (d - 1) / (g ^ 2 * L) := by
  obtain ⟨e, h1, h2⟩ := exists_energyDensity hg d
  rw [tendsto_nhds_unique (tendsto_cubeEnergy hg d) h1]
  exact (h2 L hL).2

theorem card_filter_flow_le (hd : 0 < d) {L : ℕ} (e : HypercubicOpenLink L d) :
    (univ.filter fun p : HypercubicOpenSquare L d ↦
      (hypercubicOpenSquare p).2.flow e ≠ 0).card ≤ 4 * d :=
  (card_filter_flow_hypercubicOpenSquare_le e).trans (by omega)

/-- **Truncated fluxes on a finite lattice give an upper bound** of the energy density. -/
theorem energyDensity_le_of_register (hg : g ≠ 0) {L : ℕ} (hL : 0 < L) (M : ℕ) :
    energyDensity d g ≤ (hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy
      {l | ∀ e, (l e).natAbs ≤ M} / (L : ℝ) ^ d := by
  refine (energyDensity_le hg hL).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [cubeEnergy, groundEnergy_gauss hg]
  exact groundEnergy_anti (d₀ := 0) (isFluxSystem.zero_le_diag fun z ↦ by positivity) _
    ⟨0, fun e ↦ by simp⟩ (Set.subset_univ _)

/-- **The energy density from a finite matrix.** The least energy of the theory with the fluxes
`|l_e| ≤ M` on the lattice of side `L`, divided by `L^d`, exceeds the energy density of infinite
volume by at most `d (d - 1)/(g² L) + d ε`, for `M ≥ √(32 e d)/g² + log(1 + 16 d/(g² ε))`. -/
theorem register_le_energyDensity (hg : g ≠ 0) (hd : 0 < d) {L : ℕ} (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) {M : ℕ}
    (hM : √(32 * Real.exp 1 * d) / g ^ 2 + Real.log (1 + 16 * d / (g ^ 2 * ε)) ≤ M) :
    (hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy
      {l | ∀ e, (l e).natAbs ≤ M} / (L : ℝ) ^ d ≤
        energyDensity d g + d * (d - 1) / (g ^ 2 * L) + d * ε := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
  have h1 := groundEnergy_gauss_le_of_register (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (n := 4 * d) hg
    (fun p e ↦ abs_flow_hypercubicOpenPlaquette_le p.1 e) (by omega) (card_filter_flow_le hd) hε
    (M := M) (by
      refine le_trans (le_of_eq ?_) hM
      push_cast
      ring_nf)
  have h2 := cubeEnergy_div_le (d := d) hg hL
  have h3 : (Fintype.card (HypercubicOpenLink L d) : ℝ) * ε ≤ d * ε * (L : ℝ) ^ d := by
    calc _ ≤ d * (L : ℝ) ^ d * ε :=
          mul_le_mul_of_nonneg_right (card_hypercubicOpenLink_le L d) hε.le
      _ = _ := by ring
  rw [div_le_iff₀ hL'] at h2 ⊢
  rw [cubeEnergy] at h2
  linarith

end CompactQED

/-! ### The `ℤ_N` theory -/

namespace ZNLimit

variable {N : ℕ}

/-- **The ground state energy of the `ℤ_N` theory without static charges** on the open hypercubic
lattice `{0, …, L - 1}^d`, with the electric energy `λ Σ_e (1 - cos(2πl_e/N))`,
`λ = g² N² / (4π²)`. -/
def cubeEnergy (d : ℕ) (g : ℝ) (N L : ℕ) : ℝ :=
  (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).groundEnergy
    {l | ∀ v, (hypercubicOpen L d).divergence l v = 0}

/-- **The ground state energy density of the `ℤ_N` theory in infinite volume.** -/
def energyDensity (d : ℕ) (g : ℝ) (N : ℕ) : ℝ :=
  limUnder atTop fun L : ℕ ↦ cubeEnergy d g N L / (L : ℝ) ^ d

variable [NeZero N]

theorem exists_energyDensity (hg : g ≠ 0) (d N : ℕ) [NeZero N] :
    ∃ e, Tendsto (fun L : ℕ ↦ cubeEnergy d g N L / (L : ℝ) ^ d) atTop (𝓝 e) ∧
      ∀ L : ℕ, 0 < L → e ≤ cubeEnergy d g N L / (L : ℝ) ^ d ∧
        cubeEnergy d g N L / (L : ℝ) ^ d ≤ e + d * (d - 1) / (g ^ 2 * L) := by
  obtain ⟨e, h1, h2⟩ := FluxTail.exists_energyDensity (d := d) (χ := Int.castAddHom (ZMod N))
    (𝓗 := fun L ↦ hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g)
    (fun L ↦ isFluxSystem N) (by positivity)
    (fun z ↦ mul_nonneg (by unfold coupling; positivity) (sub_nonneg.2 (cos_le_one _))) (by simp)
  simp only [← groundEnergy_gauss] at h1 h2
  refine ⟨e, h1, fun L hL ↦ ⟨(h2 L hL).1, (h2 L hL).2.trans (le_of_eq ?_)⟩⟩
  field_simp

/-- The energy density of the `ℤ_N` theory converges in infinite volume. -/
theorem tendsto_cubeEnergy_volume (hg : g ≠ 0) (d N : ℕ) [NeZero N] :
    Tendsto (fun L : ℕ ↦ cubeEnergy d g N L / (L : ℝ) ^ d) atTop (𝓝 (energyDensity d g N)) :=
  tendsto_nhds_limUnder ((exists_energyDensity hg d N).imp fun _ h ↦ h.1)

theorem energyDensity_le (hg : g ≠ 0) {L : ℕ} (hL : 0 < L) :
    energyDensity d g N ≤ cubeEnergy d g N L / (L : ℝ) ^ d := by
  obtain ⟨e, h1, h2⟩ := exists_energyDensity hg d N
  rw [tendsto_nhds_unique (tendsto_cubeEnergy_volume hg d N) h1]
  exact (h2 L hL).1

/-- The error of a finite lattice for the `ℤ_N` theory, uniform in `N`. -/
theorem cubeEnergy_div_le (hg : g ≠ 0) {L : ℕ} (hL : 0 < L) :
    cubeEnergy d g N L / (L : ℝ) ^ d ≤ energyDensity d g N + d * (d - 1) / (g ^ 2 * L) := by
  obtain ⟨e, h1, h2⟩ := exists_energyDensity hg d N
  rw [tendsto_nhds_unique (tendsto_cubeEnergy_volume hg d N) h1]
  exact (h2 L hL).2

omit [NeZero N] in
/-- A bound of the energies on all finite lattices gives one for the densities. -/
theorem abs_cubeEnergy_div_sub_div_le {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : |cubeEnergy d g N L - CompactQED.cubeEnergy d g L| ≤
      Fintype.card (HypercubicOpenLink L d) * ε) (hL : 0 < L) :
    |cubeEnergy d g N L / (L : ℝ) ^ d - CompactQED.cubeEnergy d g L / (L : ℝ) ^ d| ≤ d * ε := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
  rw [← sub_div, abs_div, abs_of_pos hL', div_le_iff₀ hL']
  refine h.trans ?_
  calc _ ≤ d * (L : ℝ) ^ d * ε :=
        mul_le_mul_of_nonneg_right (card_hypercubicOpenLink_le L d) hε.le
    _ = _ := by ring

theorem abs_energyDensity_sub_le_of_forall (hg : g ≠ 0) {δ : ℝ}
    (h : ∀ L : ℕ, 0 < L →
      |cubeEnergy d g N L / (L : ℝ) ^ d - CompactQED.cubeEnergy d g L / (L : ℝ) ^ d| ≤ δ) :
    |energyDensity d g N - CompactQED.energyDensity d g| ≤ δ := by
  refine le_of_tendsto ((tendsto_cubeEnergy_volume hg d N).sub
    (CompactQED.tendsto_cubeEnergy hg d)).abs ?_
  filter_upwards [eventually_gt_atTop 0] with L hL using h L hL

/-- **The energy densities of the `ℤ_N` theory and of compact QED on a finite lattice**, uniformly
in its size. -/
theorem abs_cubeEnergy_div_sub_cubeEnergy_div_le (hg : g ≠ 0) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {M : ℕ}
    (hM : √(8 * Real.exp 1 * π ^ 2 * d) / g ^ 2 + Real.log (1 + 32 * d / (g ^ 2 * ε)) ≤ M)
    (hN : 2 * (M + 1) ≤ N) (hN2 : π ^ 2 / 3 * g ^ 2 * M ^ 4 ≤ ε * N ^ 2) {L : ℕ} (hL : 0 < L) :
    |cubeEnergy d g N L / (L : ℝ) ^ d - CompactQED.cubeEnergy d g L / (L : ℝ) ^ d| ≤ d * ε :=
  abs_cubeEnergy_div_sub_div_le hε (abs_groundEnergy_gauss_sub_le (n := 4 * d) hg
    (fun p e ↦ abs_flow_hypercubicOpenPlaquette_le p.1 e) (by omega)
    (CompactQED.card_filter_flow_le hd) hε (by
      refine le_trans (le_of_eq ?_) hM
      push_cast
      ring_nf) hN hN2) hL

/-- **`ℤ_N` against `U(1)` in infinite volume**: the energy densities differ by at most `d ε` if
`M ≥ √(8 e π² d)/g² + log(1 + 32 d/(g² ε))`, `N ≥ 2 (M + 1)` and `N² ≥ (π²/3) g² M⁴/ε`. -/
theorem abs_energyDensity_sub_le (hg : g ≠ 0) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : √(8 * Real.exp 1 * π ^ 2 * d) / g ^ 2 + Real.log (1 + 32 * d / (g ^ 2 * ε)) ≤ M)
    (hN : 2 * (M + 1) ≤ N) (hN2 : π ^ 2 / 3 * g ^ 2 * M ^ 4 ≤ ε * N ^ 2) :
    |energyDensity d g N - CompactQED.energyDensity d g| ≤ d * ε :=
  abs_energyDensity_sub_le_of_forall hg fun _ hL ↦
    abs_cubeEnergy_div_sub_cubeEnergy_div_le hg hd hε hM hN hN2 hL

/-- **The energy density of compact QED from a finite matrix**: the ground state energy of the `ℤ_N`
theory on the lattice of side `L`, divided by `L^d`, differs from the energy density of compact QED
in infinite volume by at most `d ε + d (d - 1)/(g² L)`. -/
theorem abs_cubeEnergy_div_sub_le (hg : g ≠ 0) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : √(8 * Real.exp 1 * π ^ 2 * d) / g ^ 2 + Real.log (1 + 32 * d / (g ^ 2 * ε)) ≤ M)
    (hN : 2 * (M + 1) ≤ N) (hN2 : π ^ 2 / 3 * g ^ 2 * M ^ 4 ≤ ε * N ^ 2) {L : ℕ} (hL : 0 < L) :
    |cubeEnergy d g N L / (L : ℝ) ^ d - CompactQED.energyDensity d g| ≤
      d * ε + d * (d - 1) / (g ^ 2 * L) := by
  have h1 := abs_le.1 (abs_cubeEnergy_div_sub_cubeEnergy_div_le (d := d) hg hd hε hM hN hN2 hL)
  have h2 := CompactQED.energyDensity_le (d := d) hg hL
  have h3 := CompactQED.cubeEnergy_div_le (d := d) hg hL
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

omit [NeZero N] in
/-- One `N₀` for all lattices, for the densities. -/
theorem exists_forall_abs_cubeEnergy_div_sub_le (hg : g ≠ 0) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ L : ℕ, 0 < L →
      |cubeEnergy d g N L / (L : ℝ) ^ d - CompactQED.cubeEnergy d g L / (L : ℝ) ^ d| ≤ d * ε := by
  obtain ⟨N₀, h⟩ := exists_forall_abs_groundEnergy_gauss_sub_le (n := 4 * d + 1) hg (by omega) hε
  exact ⟨N₀, fun N _ hN L hL ↦ abs_cubeEnergy_div_sub_div_le hε (h N hN _ _
    (fun p e ↦ abs_flow_hypercubicOpenPlaquette_le p.1 e) fun e ↦
      (card_filter_flow_hypercubicOpenSquare_le e).trans (by omega)) hL⟩

omit [NeZero N] in
/-- **The energy density of the `ℤ_N` theory in infinite volume tends to that of compact QED.** -/
theorem tendsto_energyDensity (hg : g ≠ 0) (d : ℕ) :
    Tendsto (energyDensity d g) atTop (𝓝 (CompactQED.energyDensity d g)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₀, h⟩ := exists_forall_abs_cubeEnergy_div_sub_le hg d (ε := δ / (d + 1)) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨by have := (le_max_right N₀ 1).trans hN; omega⟩
  rw [Real.dist_eq]
  refine (abs_energyDensity_sub_le_of_forall hg fun L hL ↦
    h N ((le_max_left _ _).trans hN) L hL).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

omit [NeZero N] in
/-- **The limit of the continuous gauge group and that of infinite volume commute**: the ground
state energy of the `ℤ_N` theory on the lattice of side `L`, divided by `L^d`, tends to the energy
density of compact QED in infinite volume when `N` and `L` tend to infinity in any way. -/
theorem tendsto_cubeEnergy (hg : g ≠ 0) (d : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦ cubeEnergy d g p.1 p.2 / (p.2 : ℝ) ^ d) (atTop ×ˢ atTop)
      (𝓝 (CompactQED.energyDensity d g)) := by
  have h1 : Tendsto (fun p : ℕ × ℕ ↦ CompactQED.cubeEnergy d g p.2 / (p.2 : ℝ) ^ d)
      (atTop ×ˢ atTop) (𝓝 (CompactQED.energyDensity d g)) :=
    (CompactQED.tendsto_cubeEnergy hg d).comp tendsto_snd
  have h2 : Tendsto (fun p : ℕ × ℕ ↦ cubeEnergy d g p.1 p.2 / (p.2 : ℝ) ^ d -
      CompactQED.cubeEnergy d g p.2 / (p.2 : ℝ) ^ d) (atTop ×ˢ atTop) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N₀, h⟩ := exists_forall_abs_cubeEnergy_div_sub_le hg d (ε := δ / (d + 1))
      (by positivity)
    filter_upwards [(eventually_ge_atTop (max N₀ 1)).prod_mk (eventually_gt_atTop 0)] with p hp
    have : NeZero p.1 := ⟨by have := (le_max_right N₀ 1).trans hp.1; omega⟩
    rw [Real.dist_eq, sub_zero]
    refine (h p.1 ((le_max_left _ _).trans hp.1) p.2 hp.2).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  simpa using h2.add h1

end ZNLimit

end LGT
