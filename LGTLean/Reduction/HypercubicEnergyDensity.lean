/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks
import LGTLean.Reduction.BlockEnergy

/-!
# The energy density of an abelian lattice gauge theory in infinite volume

On the hypercubic lattice `{0, …, L - 1}^d` with open boundary conditions let

`H_L = Σ_e φ(l_e) - c Σ_p (U_p + U_p†)`, `φ ≥ 0`, `φ(0) = 0`, `c ≥ 0`,

`l_e` in a commutative group, `ℤ` for `U(1)` and `ℤ_N` for `ℤ_N`, the sum over the squares `p` of
the lattice, and `E(L)` the ground state energy. Then `E(L)/L^d` converges to a number `e` for
`L → ∞`, and for every `L ≥ 1`

`e ≤ E(L)/L^d ≤ e + 2 c d (d - 1)/L`

(`LGT.FluxTail.exists_energyDensity`). The electric energy `φ` is unbounded in general and does not
enter the bound.

*The argument.* The lattice of side `k L` contains `k^d` translates of that of side `L`. By
`LGT.FluxTail.IsFluxSystem.groundEnergy_le_card_mul` the energy is at most the sum of the energies
of these blocks, because the ground state of a block may be chosen nonnegative, and by
`LGT.FluxTail.IsFluxSystem.le_groundEnergy_of_blocks` at least this sum minus `2c` for each of the
at most `d (d - 1) (k L)^d / L` squares that lie in no block.

That the energy density has an infinite volume limit is a standard property of lattice systems with
interactions of finite range; the bound with the unbounded electric energy is the library's own.

## Main results

* `LGT.FluxTail.isBlockSystem_hypercubic` — the blocks of the hypercubic lattice.
* `LGT.FluxTail.exists_energyDensity` — **the energy density in infinite volume, with the error of a
  finite lattice**.
-/

noncomputable section

namespace LGT

namespace FluxTail

open Finset Filter Topology

variable {B : Type*} [AddCommGroup B] {d : ℕ}

/-- **The blocks of the hypercubic lattice**, for the fluxes of the squares in a group `B`. -/
theorem isBlockSystem_hypercubic (χ : ℤ →+ B) {k L M : ℕ} (h : k * L ≤ M) :
    IsBlockSystem (fun (p : HypercubicOpenSquare M d) e ↦ χ ((hypercubicOpenSquare p).2.flow e))
      (fun (p : HypercubicOpenSquare L d) e ↦ χ ((hypercubicOpenSquare p).2.flow e))
      (hypercubicOpenBlockLink h) (hypercubicOpenBlockSquare h) where
  injective_index := injective_hypercubicOpenBlockLink h
  injective_term := injective_hypercubicOpenBlockSquare h
  shift i p i' e := by
    rw [flow_hypercubicOpenBlockSquare]
    split_ifs
    · rfl
    · exact map_zero χ
  shift_eq_zero i p e he := by
    rw [flow_hypercubicOpenBlockSquare_eq_zero h i p he, map_zero]

/-- The number of pairs of directions is not negative. -/
theorem zero_le_mul_pred (d : ℕ) : (0 : ℝ) ≤ d * (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.one_le_cast.2 hd))

theorem card_hypercubicOpenSquare_le (L d : ℕ) :
    (Fintype.card (HypercubicOpenSquare L d) : ℝ) ≤ d * (d - 1) / 2 * (L : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : IsEmpty (HypercubicOpenSquare 0 d) := ⟨fun p ↦ absurd p.1.2.1 (Nat.not_lt_zero _)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (zero_le_mul_pred d) zero_le_two) (by positivity)
  · have h1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    have h2 : (1 - 1 / (L : ℝ)) ^ 2 ≤ 1 := by
      have h3 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      have h4 : 0 ≤ 1 / (L : ℝ) := by positivity
      nlinarith
    rw [card_hypercubicOpenSquare hL]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_right (div_nonneg (zero_le_mul_pred d) zero_le_two) h2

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

/-- The squares of the lattice of side `k L` in no block of side `L` are at most
`d (d - 1) (k L)^d / L`. -/
theorem card_hypercubicOpenSquare_sub_le {k L : ℕ} (hL : 0 < L) (hk : 0 < k) :
    (Fintype.card (HypercubicOpenSquare (k * L) d) : ℝ) -
        (k : ℝ) ^ d * Fintype.card (HypercubicOpenSquare L d) ≤
      d * (d - 1) / L * ((k * L : ℕ) : ℝ) ^ d := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hkL : (0 : ℝ) < ((k * L : ℕ) : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.mul_pos hk hL)) d
  rw [card_hypercubicOpenSquare hL]
  refine (sub_le_sub_right (card_hypercubicOpenSquare_le (k * L) d) _).trans ?_
  have h5 : (0 : ℝ) ≤ d * (d - 1) / 2 * (1 / (L : ℝ)) ^ 2 * ((k * L : ℕ) : ℝ) ^ d :=
    mul_nonneg (mul_nonneg (div_nonneg (zero_le_mul_pred d) zero_le_two) (by positivity))
      hkL.le
  have h6 : ((k * L : ℕ) : ℝ) ^ d = (k : ℝ) ^ d * (L : ℝ) ^ d := by rw [Nat.cast_mul, mul_pow]
  rw [h6] at h5 ⊢
  have h7 : (d * (d - 1) / 2 * ((k : ℝ) ^ d * (L : ℝ) ^ d) -
      (k : ℝ) ^ d * (d * (d - 1) / 2 * (1 - 1 / L) ^ 2 * (L : ℝ) ^ d)) =
        d * (d - 1) / L * ((k : ℝ) ^ d * (L : ℝ) ^ d) -
          d * (d - 1) / 2 * (1 / (L : ℝ)) ^ 2 * ((k : ℝ) ^ d * (L : ℝ) ^ d) := by ring
  rw [h7]
  exact sub_le_self _ h5

variable {φ : B → ℝ} {c : ℝ} {χ : ℤ →+ B}
  {𝓗 : ∀ L, HopData (HypercubicOpenLink L d → B) (HypercubicOpenSquare L d)}

/-- **The energy density in infinite volume.** Let `H_L` be the Hamiltonian
`Σ_e φ(l_e) - c Σ_p (U_p + U_p†)` on the open hypercubic lattice of side `L`, with `φ ≥ 0`,
`φ(0) = 0` and `c ≥ 0`. The ground state energies divided by `L^d` converge, and the limit `e`
satisfies `e ≤ E(L)/L^d ≤ e + 2 c d (d - 1)/L` for every `L ≥ 1`. -/
theorem exists_energyDensity
    (h : ∀ L, IsFluxSystem (𝓗 L) φ c fun p e ↦ χ ((hypercubicOpenSquare p).2.flow e))
    (hc : 0 ≤ c) (hφ : ∀ b, 0 ≤ φ b) (hφ0 : φ 0 = 0) :
    ∃ e, Tendsto (fun L : ℕ ↦ (𝓗 L).groundEnergy Set.univ / (L : ℝ) ^ d) atTop (𝓝 e) ∧
      ∀ L : ℕ, 0 < L → e ≤ (𝓗 L).groundEnergy Set.univ / (L : ℝ) ^ d ∧
        (𝓗 L).groundEnergy Set.univ / (L : ℝ) ^ d ≤ e + 2 * c * (d * (d - 1)) / L := by
  obtain ⟨e, he, hle⟩ := exists_tendsto_div_pow (a := fun L ↦ (𝓗 L).groundEnergy Set.univ) (d := d)
    (C := 2 * c * (d * (d - 1) / 2)) (fun L ↦ by
      refine le_trans (neg_le_neg ?_) ((h L).neg_le_groundEnergy hc hφ)
      rw [mul_assoc (2 * c)]
      exact mul_le_mul_of_nonneg_left (card_hypercubicOpenSquare_le L d) (by positivity))
    fun k L M hk ↦ by
      have h1 := (h M).groundEnergy_le_card_mul (h L) (isBlockSystem_hypercubic χ hk) hc hφ hφ0
      rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at h1
  refine ⟨e, he, fun L hL ↦ ⟨hle L hL, ?_⟩⟩
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have h1 : Tendsto (fun k : ℕ ↦ (𝓗 (k * L)).groundEnergy Set.univ / ((k * L : ℕ) : ℝ) ^ d) atTop
      (𝓝 e) := he.comp (tendsto_id.atTop_mul_const' hL)
  rw [← sub_le_iff_le_add]
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkL : (0 : ℝ) < ((k * L : ℕ) : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.mul_pos hk hL)) d
  have h2 := (h (k * L)).le_groundEnergy_of_blocks (h L) (isBlockSystem_hypercubic χ le_rfl) hc hφ
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at h2
  have h4 := card_hypercubicOpenSquare_sub_le (d := d) hL hk
  rw [le_div_iff₀ hkL]
  refine le_trans (le_of_eq ?_) ((sub_le_sub_left (mul_le_mul_of_nonneg_left h4
    (show 0 ≤ 2 * c by positivity)) _).trans h2)
  rw [Nat.cast_mul, mul_pow]
  field_simp

end FluxTail

end LGT
