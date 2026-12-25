/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPhysicalRegister
import LGTLean.Examples.CompactQEDThermodynamicLimit

/-!
# The energy density of compact QED on a register with Gauss' law

Let `E(L)` be the ground state energy of compact QED without static charges on the open hypercubic
lattice `{0, …, L - 1}^d`, and `E_M(L)` the least energy of the states with `div l = 0` and
`|l_e| ≤ M` on every link. For every `ε > 0` there is a number `M` of levels, independent of the
size of the lattice and of the order of `√d/g² + d log(d/(g² ε))` for small `ε`, with

`E(L) ≤ E_M(L) ≤ E(L) + ε L^d` for all `L ≥ 1`

(`LGT.CompactQED.registerCubeEnergy_le_add`): **the hard truncation of the fluxes inside the space
of physical states changes the energy density by at most `ε`, uniformly in the volume.**

*The argument.* On a cube of side at most `ℓ²` the ground state itself, restricted to the register,
is a trial state (`LGTLean/Examples/CompactQEDPhysicalRegister.lean`); it takes a register that
grows with the logarithm of the volume. A larger lattice is filled with cubes of side `ℓ`. The
product of the restricted ground states of the cubes, with `l_e = 0` on the links between them,
obeys Gauss' law (`LGT.divergence_eq_zero_of_blocks`), and the links between the cubes cost an
energy of the order `L^d/ℓ`.

In `LGTLean/Examples/CompactQEDEnergyDensity.lean` the trial states of the truncated theory carry
static charges; the bounds there hold on every graph and need fewer levels.

The Hamiltonian is that of arXiv:1503.02312, `eq:abKS` (line 726). The bounds are the library's own.

## Main definitions

* `LGT.CompactQED.registerCubeEnergy` — the energy `E_M(L)`.

## Main results

* `LGT.CompactQED.registerCubeEnergy_le_pow_mul` — the energy of a lattice filled with cubes.
* `LGT.CompactQED.registerCubeEnergy_le_add` — **the energy density of the truncated theory with
  Gauss' law, uniformly in the volume**.
* `LGT.CompactQED.exists_forall_registerCubeEnergy_le` — one register for all lattices.
-/

noncomputable section

namespace LGT

namespace CompactQED

open Finset FluxTail Real Filter Topology

variable {g : ℝ} {d : ℕ}

/-- **The least energy of the truncated theory with Gauss' law** on the open hypercubic lattice
`{0, …, L - 1}^d`: the states with `div l = 0` and `|l_e| ≤ M`. -/
def registerCubeEnergy (d : ℕ) (g : ℝ) (M L : ℕ) : ℝ :=
  (hopData (hypercubicOpen L d) hypercubicOpenSquare g).groundEnergy
    (physicalRegister (hypercubicOpen L d) M)

theorem zero_mem_physicalRegister (M L : ℕ) :
    (0 : HypercubicOpenLink L d → ℤ) ∈ physicalRegister (hypercubicOpen L d) M :=
  ⟨fun v ↦ (hypercubicOpen L d).divergence_zero v, fun e ↦ by simp⟩

/-- The truncation raises the energy. -/
theorem cubeEnergy_le_registerCubeEnergy (d : ℕ) (g : ℝ) (M L : ℕ) :
    cubeEnergy d g L ≤ registerCubeEnergy d g M L :=
  groundEnergy_anti (d₀ := 0) (isFluxSystem.zero_le_diag fun z ↦ by positivity) _
    ⟨0, zero_mem_physicalRegister M L⟩ fun _ hl ↦ hl.1

/-- **A lattice filled with cubes**: for `k L ≤ L'` the energy of the truncated theory with Gauss'
law on the lattice of side `L'` is at most `k^d` times that on the lattice of side `L`. -/
theorem registerCubeEnergy_le_pow_mul (d : ℕ) (g : ℝ) (M : ℕ) {k L L' : ℕ} (h : k * L ≤ L') :
    registerCubeEnergy d g M L' ≤ (k : ℝ) ^ d * registerCubeEnergy d g M L := by
  have h1 := (isFluxSystem (Λ := hypercubicOpen L' d) (plaq := hypercubicOpenSquare)
    (g := g)).groundEnergy_le_card_mul_of_mem
      (isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (g := g))
      (isBlockSystem_hypercubic (AddMonoidHom.id ℤ) h) (by positivity) (fun z ↦ by positivity)
      (by simp) (S := physicalRegister (hypercubicOpen L' d) M)
      ⟨0, zero_mem_physicalRegister (d := d) M L⟩ fun l hl h0 ↦
        ⟨divergence_eq_zero_of_blocks h h0 fun i ↦ (hl i).1, fun e ↦ by
          by_cases he : e ∈ Set.range (hypercubicOpenBlockLink (d := d) h)
          · obtain ⟨⟨i, e⟩, rfl⟩ := he
            exact (hl i).2 e
          · rw [h0 e he]
            simp⟩
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at h1

/-- **The energy of a cube on a register that grows with the logarithm of its volume.** -/
theorem registerCubeEnergy_le_of_log (hg : g ≠ 0) (hd : 0 < d) {L : ℕ} (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) {M : ℕ}
    (hM : 2 * Real.exp 2 * √d / g ^ 2 +
      Real.log (d * (L : ℝ) ^ d * (4 + 8 * d / (g ^ 2 * ε))) / 4 ≤ M) :
    registerCubeEnergy d g M L ≤ cubeEnergy d g L + ε := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hL)
  refine groundEnergy_physicalRegister_le_of_log (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (n := 4 * d) hg
    (fun p e ↦ abs_flow_hypercubicOpenPlaquette_le p.1 e) (by omega) (card_filter_flow_le hd) hε
    (le_trans (add_le_add (le_of_eq ?_) (div_le_div_of_nonneg_right ?_ (by norm_num))) hM)
  · push_cast
    rw [show (4 : ℝ) * d = 2 ^ 2 * d by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
    ring
  · have h1 : (2 : ℝ) * (4 * d : ℕ) / (g ^ 2 * ε) = 8 * d / (g ^ 2 * ε) := by
      push_cast
      ring
    rw [h1]
    have h2 : (4 : ℝ) ≤ 4 + 8 * d / (g ^ 2 * ε) := le_add_of_nonneg_right (by positivity)
    rcases Nat.eq_zero_or_pos (Fintype.card (HypercubicOpenLink L d)) with h | h
    · rw [h, Nat.cast_zero, zero_mul, Real.log_zero]
      refine Real.log_nonneg ?_
      nlinarith [mul_le_mul hd1 hL1 zero_le_one (by positivity)]
    · have h3 : (0 : ℝ) < Fintype.card (HypercubicOpenLink L d) := Nat.cast_pos.2 h
      refine Real.log_le_log (by positivity) ?_
      gcongr
      exact card_hypercubicOpenLink_le L d

/-- The energy density of compact QED is between `-d(d-1)/(2g²)` and zero. -/
theorem energyDensity_mem_Icc (hg : g ≠ 0) (d : ℕ) :
    energyDensity d g ∈ Set.Icc (-(d * (d - 1) / (2 * g ^ 2))) 0 := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hφ : ∀ z : ℤ, 0 ≤ g ^ 2 / 2 * (z : ℝ) ^ 2 := fun z ↦ by positivity
  constructor
  · refine ge_of_tendsto (tendsto_cubeEnergy hg d) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL' : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
    have h1 := (isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare)
      (g := g)).neg_le_groundEnergy (by positivity) hφ
    rw [cubeEnergy, groundEnergy_gauss hg, le_div_iff₀ hL']
    refine le_trans ?_ h1
    have h2 := mul_le_mul_of_nonneg_left (card_hypercubicOpenSquare_le L d)
      (show 0 ≤ 2 * ((g ^ 2)⁻¹ / 2) by positivity)
    rw [neg_mul]
    refine neg_le_neg (h2.trans (le_of_eq ?_))
    field_simp
  · refine le_of_tendsto (tendsto_cubeEnergy hg d) ?_
    filter_upwards with L
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rw [cubeEnergy, groundEnergy_gauss hg]
    exact (isFluxSystem (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare)
      (g := g)).groundEnergy_nonpos (by positivity) hφ (by simp)

/-- **The hard truncation inside the space of physical states, uniformly in the volume.** Let
`ℓ ≥ d (d - 1) (d + 2) / (g² ε)` and
`M ≥ 2 e² √d / g² + ¼ log(d ℓ^{2d} (4 + 16 d/(g² ε)))`. On the open hypercubic lattice of any side
`L` the least energy of the states with `div l = 0` and `|l_e| ≤ M` lies above the ground state
energy without static charges by at most `ε L^d`. -/
theorem registerCubeEnergy_le_add (hg : g ≠ 0) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {ℓ M : ℕ}
    (hℓ0 : 0 < ℓ) (hℓ : d * (d - 1) * (d + 2) / (g ^ 2 * ε) ≤ ℓ)
    (hM : 2 * Real.exp 2 * √d / g ^ 2 +
      Real.log (d * (ℓ : ℝ) ^ (2 * d) * (4 + 16 * d / (g ^ 2 * ε))) / 4 ≤ M)
    {L : ℕ} (hL : 0 < L) :
    registerCubeEnergy d g M L ≤ cubeEnergy d g L + ε * (L : ℝ) ^ d := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ0
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hL)
  -- the cubes of side at most `ℓ²`
  have key : ∀ K : ℕ, 0 < K → K ≤ ℓ ^ 2 →
      registerCubeEnergy d g M K ≤ cubeEnergy d g K + ε / 2 := fun K hK hKℓ ↦ by
    refine registerCubeEnergy_le_of_log hg hd hK (half_pos hε) (le_trans ?_ hM)
    have h1 : (8 : ℝ) * d / (g ^ 2 * (ε / 2)) = 16 * d / (g ^ 2 * ε) := by
      field_simp
      ring
    rw [h1]
    have hK1 : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have h2 : (K : ℝ) ^ d ≤ (ℓ : ℝ) ^ (2 * d) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hK1.le (by exact_mod_cast hKℓ) d
    have h3 : (0 : ℝ) < d := by linarith
    gcongr
  rcases le_total L (ℓ ^ 2) with hLℓ | hLℓ
  · refine (key L hL hLℓ).trans ((add_le_add_iff_left _).2 ?_)
    nlinarith
  -- the lattice filled with cubes of side `ℓ`
  set k := L / ℓ with hk
  have hkL : k * ℓ ≤ L := Nat.div_mul_le_self L ℓ
  have hkL' : L < k * ℓ + ℓ := by
    have h1 := Nat.lt_div_mul_add (a := L) hℓ0
    exact h1
  have h1 := registerCubeEnergy_le_pow_mul d g M hkL
  have h2 := key ℓ hℓ0 (by nlinarith)
  have h3 := cubeEnergy_div_le (d := d) hg hℓ0
  have h4 := energyDensity_le (d := d) hg hL
  obtain ⟨h5, h6⟩ := energyDensity_mem_Icc hg d
  set e := energyDensity d g with he
  have hℓd : (0 : ℝ) < (ℓ : ℝ) ^ d := by positivity
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  rw [div_le_iff₀ hℓd] at h3
  rw [le_div_iff₀ hLd] at h4
  set a : ℝ := d * (d - 1) / g ^ 2 with ha
  have ha0 : 0 ≤ a := div_nonneg (zero_le_mul_pred d) hg2.le
  have h7 : (d : ℝ) * (d - 1) / (g ^ 2 * ℓ) = a / ℓ := by rw [ha, div_div]
  have h8 : -(a / 2) ≤ e := by
    refine le_trans (le_of_eq ?_) h5
    rw [ha]
    field_simp
  rw [h7] at h3
  -- the size of `ℓ`
  have h9 : a * (d + 2) / ℓ ≤ ε := by
    rw [div_le_iff₀ (by positivity)] at hℓ ⊢
    rw [ha, div_mul_eq_mul_div, div_le_iff₀ hg2]
    linarith
  -- the number of cubes
  have hkℓ : ((k : ℝ) * ℓ) ^ d ≤ (L : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkL) d
  have hk1 : (k : ℝ) ^ d ≤ (L : ℝ) ^ d := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ d) hkℓ
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h10 : (1 - d / ℓ) * (L : ℝ) ^ d ≤ ((k : ℝ) * ℓ) ^ d := by
    have h11 : (1 - 1 / (ℓ : ℝ)) * L ≤ k * ℓ := by
      have h12 : (L : ℝ) ≤ k * ℓ + ℓ := by exact_mod_cast hkL'.le
      have h13 : (ℓ : ℝ) ≤ 1 / ℓ * L := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        have : (ℓ : ℝ) ^ 2 ≤ L := by exact_mod_cast hLℓ
        nlinarith
      linarith
    have h12 : 0 ≤ 1 - 1 / (ℓ : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hℓ1
    calc (1 - d / ℓ) * (L : ℝ) ^ d ≤ (1 - 1 / (ℓ : ℝ)) ^ d * (L : ℝ) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ hLd.le
          have h13 := one_add_mul_le_pow (a := -(1 / (ℓ : ℝ))) (by linarith) d
          rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg, mul_one_div] at h13
          exact h13
      _ = ((1 - 1 / (ℓ : ℝ)) * L) ^ d := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg h12 hLpos.le) h11 d
  calc registerCubeEnergy d g M L ≤ (k : ℝ) ^ d * ((e + a / ℓ) * (ℓ : ℝ) ^ d + ε / 2) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))
        linarith
    _ = ((k : ℝ) * ℓ) ^ d * e + ((k : ℝ) * ℓ) ^ d * (a / ℓ) + (k : ℝ) ^ d * (ε / 2) := by
        rw [mul_pow]
        ring
    _ ≤ (1 - d / ℓ) * (L : ℝ) ^ d * e + (L : ℝ) ^ d * (a / ℓ) + (L : ℝ) ^ d * (ε / 2) := by
        have h11 := mul_le_mul_of_nonpos_right h10 h6
        have h12 : 0 ≤ a / ℓ := by positivity
        gcongr
    _ = e * (L : ℝ) ^ d + (L : ℝ) ^ d * (d / ℓ * -e + a / ℓ + ε / 2) := by ring
    _ ≤ cubeEnergy d g L + ε * (L : ℝ) ^ d := by
        have h11 : d / ℓ * -e ≤ d / ℓ * (a / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h12 : d / ℓ * (a / 2) + a / ℓ = a * (d + 2) / ℓ / 2 := by ring
        have h13 : d / ℓ * -e + a / ℓ + ε / 2 ≤ ε := by linarith
        have h14 := mul_le_mul_of_nonneg_left h13 hLd.le
        linarith

/-- **One register for all lattices.** For every coupling and every `ε > 0` there is a cutoff `M`
such that on every open hypercubic lattice the states with `div l = 0` and `|l_e| ≤ M` reach the
ground state energy without static charges up to `ε` for each vertex. -/
theorem exists_forall_registerCubeEnergy_le (hg : g ≠ 0) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ L > 0, cubeEnergy d g L ≤ registerCubeEnergy d g M L ∧
      registerCubeEnergy d g M L ≤ cubeEnergy d g L + ε * (L : ℝ) ^ d := by
  obtain ⟨ℓ, hℓ⟩ := exists_nat_ge (d * (d - 1) * (d + 2) / (g ^ 2 * ε) : ℝ)
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * Real.exp 2 * √d / g ^ 2 +
    Real.log (d * ((ℓ + 1 : ℕ) : ℝ) ^ (2 * d) * (4 + 16 * d / (g ^ 2 * ε))) / 4)
  exact ⟨M₀, fun M hM L hL ↦ ⟨cubeEnergy_le_registerCubeEnergy d g M L,
    registerCubeEnergy_le_add hg hd hε (Nat.succ_pos ℓ) (hℓ.trans (by push_cast; linarith))
      (hM₀.trans (by exact_mod_cast hM)) hL⟩⟩

end CompactQED

end LGT
