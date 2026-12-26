/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FixedProjection
import LGTLean.Reduction.ThermalMeanEnergy
import LGTLean.Reduction.ThermalNetworkCutoff
import LGTLean.Reduction.ThermalState

/-!
# The bond dimension for Gibbs states of sites with infinitely many states

Let `H = ∑_e u_e + ∑_k T_k` on `ℓ²(𝔼 → κ)`, with functions `u_e ≥ 0` of the state of the site `e`,
not bounded, and bounded local terms `T_k`, and let `ρ` be its Gibbs state on the vectors fixed by
commuting local projections. `LGT.exists_network_thermal_bound`: at every inverse temperature
`β > 0` and for every accuracy `0 < ε ≤ 1` there is a tensor network within `ε` of `ρ` in trace
norm, with bond dimensions at most

`exp (C (1 + β) Λ²)`, `Λ = log (N (1 + β + 1/β)/ε)`,

`N` a bound of the numbers of the sites and of the terms. `C` does not depend on the size of the
lattice, on `β` or on `ε`. There are two assumptions on the energies: the partition function of a
site grows at most like a power of the temperature, and there is an allowed state with a mean energy
of the order `N`. **It is not assumed that a term `T_k` changes the energy of a site by a bounded
amount.**

*Proof.* The mean of `∑_e u_e` in `ρ` is at most a power of `N (1 + β + 1/β)`
(`LGT.IsThermalFamily.mean_potential_le`). So the states of the sites with an energy above a power
of `X = N (1 + β + 1/β)/ε` have a weight that is small enough for `LGT.exists_network_thermal`
(`LGT.IsThermalFamily.tail_le`), and the number of the other states of a site is at most a power of
`X` (`LGT.exists_finset_energy_le`). `LGT.ThermalNetwork.exists_parameters` collects the powers.

The bound grows with `β`; nothing is said about ground states. This file mentions no gauge theory.
-/

open Finset ManyBody Matrix SimpleGraph
open scoped InnerProductSpace lp ComplexOrder Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace LGT

namespace ThermalNetwork

/-- The bond dimension in terms of the exponents. -/
private theorem bond_le_exp {q r Δ D₀ n l : ℕ} (hD₀ : 1 ≤ D₀) :
    (((1 + D₀ ^ (2 * q)) ^ r *
      (1 + (Δ + 1) * (l * max 1 (Δ ^ 2) ^ l) * D₀ ^ (2 * (q * l))) ^ n : ℕ) : ℝ) ≤
      Real.exp (r * (1 + 2 * q * Real.log D₀) + n * (Real.log (2 * (Δ + 1)) +
        l * (1 + Real.log (max 1 (Δ ^ 2) : ℕ) + 2 * q * Real.log D₀))) := by
  have hD : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀
  have hD0 : (0 : ℝ) < D₀ := by linarith
  set x : ℕ := max 1 (Δ ^ 2) with hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_max_left 1 (Δ ^ 2)
  have hDpow : ∀ m : ℕ, (D₀ : ℝ) ^ m = Real.exp (m * Real.log D₀) := fun m ↦ by
    rw [Real.exp_natCast_mul, Real.exp_log hD0]
  have hxpow : ∀ m : ℕ, (x : ℝ) ^ m = Real.exp (m * Real.log x) := fun m ↦ by
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have h1 : (1 : ℝ) + D₀ ^ (2 * q) ≤ Real.exp (1 + 2 * q * Real.log D₀) := by
    have h2 : (1 : ℝ) ≤ D₀ ^ (2 * q) := one_le_pow₀ hD
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (1 : ℝ) + D₀ ^ (2 * q) ≤ 2 * D₀ ^ (2 * q) := by linarith
      _ ≤ Real.exp 1 * D₀ ^ (2 * q) := by gcongr
      _ = _ := by rw [hDpow, ← Real.exp_add]; push_cast; ring_nf
  have h4 : (1 : ℝ) + (Δ + 1) * (l * x ^ l) * D₀ ^ (2 * (q * l)) ≤
      Real.exp (Real.log (2 * (Δ + 1)) + l * (1 + Real.log x + 2 * q * Real.log D₀)) := by
    have h5 : (l : ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp (l : ℝ)]
    have h6 : (1 : ℝ) ≤ Real.exp l := Real.one_le_exp (Nat.cast_nonneg l)
    have h7 : (1 : ℝ) ≤ x ^ l := one_le_pow₀ hx1
    have h8 : (1 : ℝ) ≤ D₀ ^ (2 * (q * l)) := one_le_pow₀ hD
    have h9 : (1 : ℝ) ≤ (Δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
    have h10 : (1 : ℝ) ≤ (Δ + 1) * (Real.exp l * x ^ l) * D₀ ^ (2 * (q * l)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h9
        (one_le_mul_of_one_le_of_one_le h6 h7)) h8
    calc (1 : ℝ) + (Δ + 1) * (l * x ^ l) * D₀ ^ (2 * (q * l))
        ≤ (Δ + 1) * (Real.exp l * x ^ l) * D₀ ^ (2 * (q * l)) +
          (Δ + 1) * (Real.exp l * x ^ l) * D₀ ^ (2 * (q * l)) := by gcongr
      _ = 2 * (Δ + 1) * (Real.exp l * x ^ l * D₀ ^ (2 * (q * l))) := by ring
      _ = _ := by
        rw [Real.exp_add, Real.exp_log (by positivity), hDpow, hxpow, ← Real.exp_add,
          ← Real.exp_add]
        push_cast
        ring_nf
  push_cast
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
  gcongr

/-- The number that measures everything, `X = N (1 + β + 1/β)/ε`. -/
private theorem scale_bounds {β ε N : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 1 ≤ N) :
    let X := N * (1 + β + 1 / β) / ε
    3 ≤ X ∧ 1 ≤ Real.log X ∧ N ≤ X ∧ β * N ≤ X ∧ 1 / β ≤ X ∧ 1 / ε ≤ X ∧ (1 + β) * N / ε ≤ X := by
  intro X
  have hβi : 0 < 1 / β := by positivity
  have hN0 : 0 < N := by linarith
  have h0 : 0 < N * (1 + β + 1 / β) := by positivity
  have hNX : N * (1 + β + 1 / β) ≤ X := by
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right h0.le hε1
  have h2 : 2 ≤ β + 1 / β := by
    have h3 : β + 1 / β - 2 = (β - 1) ^ 2 / β := by field_simp; ring
    have h4 : 0 ≤ (β - 1) ^ 2 / β := by positivity
    linarith
  have h1 : 1 * (1 + β + 1 / β) ≤ N * (1 + β + 1 / β) := by gcongr
  have hX3 : 3 ≤ X := by linarith
  have e1 : N * (1 + β + 1 / β) = N + β * N + N * (1 / β) := by ring
  have hNβ : 0 < N * (1 / β) := by positivity
  have hβN : 0 < β * N := by positivity
  refine ⟨hX3, ?_, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · exact (div_le_div_iff_of_pos_right hε).2 (by linarith)
  · exact (div_le_div_iff_of_pos_right hε).2 (by linarith [e1, (by ring : (1 + β) * N = N + β * N)])

/-- The mean energy is a polynomial in `X`. -/
private theorem mean_le {β N X lz a e₀ J : ℝ} (hN : 0 < N) (hX : 3 ≤ X) (hNX : N ≤ X)
    (hβ : 0 < 1 / β) (hβX : 1 / β ≤ X) (hlz : 0 ≤ lz) (ha : 0 ≤ a) (he₀ : 0 ≤ e₀) (hJ : 0 ≤ J) :
    2 / β * (N * (lz + a * (2 / β))) + 2 * (e₀ * N) + 4 * (J * N) ≤
      (2 * lz + 4 * a + 2 * e₀ + 4 * J + 1) * X ^ 3 := by
  have hX0 : 0 < X := by linarith
  have hXX : X ≤ X ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h2 : 2 / β * (N * (lz + a * (2 / β))) =
      2 * lz * (1 / β * N) + 4 * a * (1 / β * (1 / β) * N) := by ring
  have h3 : 1 / β * N ≤ X ^ 3 := by
    calc 1 / β * N ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
      _ ≤ X ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 1 / β * (1 / β) * N ≤ X ^ 3 := by
    calc 1 / β * (1 / β) * N ≤ X * X * X := by gcongr
      _ = X ^ 3 := by ring
  have h5 : N ≤ X ^ 3 := hNX.trans hXX
  rw [h2]
  calc _ ≤ 2 * lz * X ^ 3 + 4 * a * X ^ 3 + 2 * (e₀ * X ^ 3) + 4 * (J * X ^ 3) := by gcongr
    _ ≤ _ := by linarith [pow_pos hX0 3]

/-- The weight outside the cutoff. -/
private theorem exists_weight {J K₁ : ℝ} (hJ : 0 ≤ J) (hK₁ : 1 ≤ K₁) {ε X b : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hX : 3 ≤ X) (hεX : 1 / ε ≤ X) (hb : b ≤ X) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ K₁ * X ^ 3 ≤ δ ^ 2 * (256 * K₁ * (2 + J) ^ 2 * X ^ 9) ∧
      2 * √(2 * δ ^ 2 + J * b * δ) ≤ ε / 2 := by
  have hJX : 0 ≤ J * X := by positivity
  set δ : ℝ := ε ^ 2 / (16 * (2 + J * X)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδeq : δ * (2 + J * X) = ε ^ 2 / 16 := by
    rw [hδ]
    field_simp
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hδ1 : δ < 1 := by
    have := mul_nonneg hδ0.le hJX
    linarith
  have hδX : 1 ≤ δ * (16 * (2 + J) * X ^ 3) := by
    have h1 : 1 ≤ ε * X := by rwa [div_le_iff₀ hε, mul_comm] at hεX
    have h2 : 1 ≤ (ε * X) ^ 2 := one_le_pow₀ h1
    have h3 : 2 + J * X ≤ (2 + J) * X := by linarith
    rw [hδ, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    calc 16 * (2 + J * X) ≤ 16 * ((2 + J) * X) * 1 := by linarith
      _ ≤ 16 * ((2 + J) * X) * (ε * X) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨δ, hδ0, hδ1, ?_, ?_⟩
  · have h6 : 1 ≤ (δ * (16 * (2 + J) * X ^ 3)) ^ 2 := one_le_pow₀ hδX
    calc K₁ * X ^ 3 = K₁ * X ^ 3 * 1 := (mul_one _).symm
      _ ≤ K₁ * X ^ 3 * (δ * (16 * (2 + J) * X ^ 3)) ^ 2 := by gcongr
      _ = _ := by ring
  · have h1 : 2 * δ ^ 2 + J * b * δ ≤ (ε / 4) ^ 2 := by
      have h2 : δ ^ 2 ≤ δ := by
        rw [sq]
        exact mul_le_of_le_one_right hδ0.le hδ1.le
      have h3 : J * b * δ ≤ J * X * δ := by gcongr
      calc _ ≤ 2 * δ + J * X * δ := by linarith
        _ = δ * (2 + J * X) := by ring
        _ = _ := by rw [hδeq]; ring
    calc _ ≤ 2 * √((ε / 4) ^ 2) := by gcongr
      _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring

/-- The number of the states that are kept. -/
private theorem exists_dimension (a : ℕ) {z₀ K₂ : ℝ} (hz₀ : 1 ≤ z₀) (hK₂ : 1 ≤ K₂) :
    ∃ K₄ : ℝ, 0 ≤ K₄ ∧ ∀ {X : ℝ}, 3 ≤ X → 1 ≤ Real.log X → ∃ D₀ : ℕ,
      Real.exp 1 * (z₀ * (1 + K₂ * X ^ 9) ^ a) ≤ D₀ ∧ 1 ≤ D₀ ∧
        Real.log D₀ ≤ K₄ * Real.log X := by
  set K₃ : ℝ := Real.exp 1 * (z₀ * (2 * K₂) ^ a) + 1 with hK₃
  have hK₃1 : 1 ≤ K₃ := by
    have : 0 ≤ Real.exp 1 * (z₀ * (2 * K₂) ^ a) := by positivity
    linarith
  refine ⟨Real.log K₃ + 9 * a, add_nonneg (Real.log_nonneg hK₃1) (by positivity), ?_⟩
  intro X hX hL
  have hX0 : 0 < X := by linarith
  set E : ℝ := K₂ * X ^ 9 with hE
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le hK₂ (one_le_pow₀ (by linarith))
  set Dr : ℝ := Real.exp 1 * (z₀ * (1 + E) ^ a) with hDr
  have hDr0 : 0 ≤ Dr := by positivity
  have hDrle : Dr ≤ ⌈Dr⌉₊ := Nat.le_ceil _
  have hDr1 : 1 ≤ Dr := one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
    (one_le_mul_of_one_le_of_one_le hz₀ (one_le_pow₀ (by linarith)))
  have hD₀1 : (1 : ℝ) ≤ ⌈Dr⌉₊ := hDr1.trans hDrle
  have hXa : (1 : ℝ) ≤ X ^ (9 * a) := one_le_pow₀ (by linarith)
  have hD₀le : (⌈Dr⌉₊ : ℝ) ≤ K₃ * X ^ (9 * a) := by
    have h1 : Dr ≤ Real.exp 1 * (z₀ * (2 * K₂) ^ a) * X ^ (9 * a) := by
      calc Dr ≤ Real.exp 1 * (z₀ * (2 * E) ^ a) := by
            rw [hDr]
            gcongr
            linarith
        _ = _ := by rw [hE, pow_mul]; simp only [mul_pow]; ring
    have h2 := (Nat.ceil_lt_add_one hDr0).le
    calc (⌈Dr⌉₊ : ℝ) ≤ Real.exp 1 * (z₀ * (2 * K₂) ^ a) * X ^ (9 * a) + 1 * X ^ (9 * a) := by
          linarith
      _ = _ := by rw [hK₃]; ring
  refine ⟨⌈Dr⌉₊, hDrle, by exact_mod_cast hD₀1, ?_⟩
  have h1 := Real.log_le_log (by linarith) hD₀le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have h2 := le_mul_of_one_le_right (Real.log_nonneg hK₃1) hL
  push_cast at h1
  linarith

/-- The number of the factors and the size of the clusters. -/
private theorem exists_factors {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ K₅ K₆ : ℝ, 0 ≤ K₅ ∧ 0 ≤ K₆ ∧ ∀ {β ε N X : ℝ}, 0 < β → 0 < ε → ε ≤ 1 → 1 ≤ N → 3 ≤ X →
      1 ≤ Real.log X → (1 + β) * N / ε ≤ X → ∃ n l : ℕ, 0 < n ∧ Even n ∧ β / n ≤ τ₀ ∧
        4 * (n * (N * (1 / 2) ^ l)) ≤ ε / 2 ∧ (n : ℝ) ≤ K₅ * (1 + β) ∧
          (l : ℝ) ≤ K₆ * Real.log X := by
  have hτi : 0 < 2 / τ₀ := by positivity
  set K₅ : ℝ := 2 / τ₀ + 4 with hK₅
  have h4 : 0 ≤ Real.log (8 * K₅) := Real.log_nonneg (by linarith)
  refine ⟨K₅, 2 * Real.log (8 * K₅) + 3, by linarith, by linarith, ?_⟩
  intro β ε N X hβ hε hε1 hN hX hL hNX
  have hX0 : 0 < X := by linarith
  set n : ℕ := 2 * (⌈β / τ₀⌉₊ + 1) with hn
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) = 2 * (⌈β / τ₀⌉₊ + 1) := by rw [hn]; push_cast; ring
  have hc := Nat.le_ceil (β / τ₀)
  have hc0 : 0 ≤ β / τ₀ := by positivity
  have hβn : β / n ≤ τ₀ := by
    have h1 : β = β / τ₀ * τ₀ := by field_simp
    rw [div_le_iff₀ (by exact_mod_cast hn0), hnR]
    have h2 : β / τ₀ * τ₀ ≤ ⌈β / τ₀⌉₊ * τ₀ := by gcongr
    have h3 : 0 ≤ (⌈β / τ₀⌉₊ : ℝ) * τ₀ := by positivity
    linarith
  have hnle : (n : ℝ) ≤ K₅ * (1 + β) := by
    have h1 := (Nat.ceil_lt_add_one hc0).le
    calc (n : ℝ) ≤ 2 * (β / τ₀ + 1 + 1) := by rw [hnR]; linarith
      _ = 2 / τ₀ * β + 4 := by ring
      _ ≤ 2 / τ₀ * β + 4 + (2 / τ₀ + 4 * β) := by linarith
      _ = _ := by rw [hK₅]; ring
  set y : ℝ := 8 * n * N / ε with hy
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnN : 1 ≤ n * N := one_le_mul_of_one_le_of_one_le hn1 hN
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hε]
    linarith
  have hly := Real.log_nonneg hy1
  have hl1 : 2 * Real.log y ≤ ⌈2 * Real.log y⌉₊ := Nat.le_ceil _
  set l : ℕ := ⌈2 * Real.log y⌉₊ with hl
  have hl2 : y ≤ 2 ^ l := by
    have h2 : Real.log y ≤ l * Real.log 2 := by
      have h3 : (l : ℝ) * (1 / 2) ≤ l * Real.log 2 := by
        gcongr
        linarith [Real.log_two_gt_d9]
      linarith
    calc y = Real.exp (Real.log y) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (l * Real.log 2) := Real.exp_le_exp.2 h2
      _ = 2 ^ l := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  refine ⟨n, l, hn0, ⟨⌈β / τ₀⌉₊ + 1, by rw [hn]; ring⟩, hβn, ?_, hnle, ?_⟩
  · have h1 : (n : ℝ) * N * 8 / ε ≤ 2 ^ l := le_trans (le_of_eq (by rw [hy]; ring)) hl2
    rw [div_le_iff₀ hε] at h1
    have h2 : (0 : ℝ) < 2 ^ l := by positivity
    rw [one_div, inv_pow]
    calc 4 * ((n : ℝ) * (N * (2 ^ l)⁻¹)) = n * N * 8 * (2 ^ l)⁻¹ / 2 := by ring
      _ ≤ 2 ^ l * ε * (2 ^ l)⁻¹ / 2 := by gcongr
      _ = ε / 2 := by field_simp
  · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log y by positivity)).le
    have h2 : y ≤ 8 * K₅ * X := by
      calc y ≤ 8 * (K₅ * (1 + β)) * N / ε := by rw [hy]; gcongr
        _ = 8 * K₅ * ((1 + β) * N / ε) := by ring
        _ ≤ _ := by gcongr
    have h3 := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by positivity) (by positivity)] at h3
    have h5 := le_mul_of_one_le_right h4 hL
    calc (l : ℝ) ≤ 2 * Real.log y + 1 := h1
      _ ≤ _ := by linarith

/-- The exponent of the bond dimension. -/
private theorem exponent_le {r q lΔ lx lD n l K₄ K₅ K₆ β L : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hlΔ : 0 ≤ lΔ) (hlx : 0 ≤ lx) (hlD : 0 ≤ lD) (hl : 0 ≤ l) (hK₄ : 0 ≤ K₄)
    (hK₅ : 0 ≤ K₅) (hK₆ : 0 ≤ K₆) (hβ : 0 < β) (hL : 1 ≤ L) (hD : lD ≤ K₄ * L)
    (hnK : n ≤ K₅ * (1 + β)) (hlK : l ≤ K₆ * L) :
    r * (1 + 2 * q * lD) + n * (lΔ + l * (1 + lx + 2 * q * lD)) ≤
      (r * (1 + 2 * q * K₄) + K₅ * (lΔ + K₆ * (1 + lx + 2 * q * K₄))) * (1 + β) * L ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have h0 : 2 * q * lD ≤ 2 * q * (K₄ * L) := by gcongr
  have h1 : 1 + 2 * q * lD ≤ (1 + 2 * q * K₄) * L := by linarith
  have h2 : lΔ + l * (1 + lx + 2 * q * lD) ≤ (lΔ + K₆ * (1 + lx + 2 * q * K₄)) * L ^ 2 := by
    have h3 : 1 + lx + 2 * q * lD ≤ (1 + lx + 2 * q * K₄) * L := by
      have := le_mul_of_one_le_right hlx hL
      linarith
    have h4 : l * (1 + lx + 2 * q * lD) ≤ K₆ * L * ((1 + lx + 2 * q * K₄) * L) := by gcongr
    have h5 := le_mul_of_one_le_right hlΔ hL2
    calc _ ≤ lΔ * L ^ 2 + K₆ * L * ((1 + lx + 2 * q * K₄) * L) := add_le_add h5 h4
      _ = _ := by ring
  have h6 : L ≤ (1 + β) * L ^ 2 := by
    calc L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
      _ ≤ (1 + β) * L ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
  calc r * (1 + 2 * q * lD) + n * (lΔ + l * (1 + lx + 2 * q * lD))
      ≤ r * ((1 + 2 * q * K₄) * ((1 + β) * L ^ 2)) +
        K₅ * (1 + β) * ((lΔ + K₆ * (1 + lx + 2 * q * K₄)) * L ^ 2) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

/-- **The choice of the parameters**: the cutoff `E` of the energies, the square `t` of `δ` as the
weight outside, the number `D₀` of the states that are kept, the number `n` of the factors and the
size `l` of the clusters. -/
theorem exists_parameters (q r Δ a : ℕ) {J z₀ e₀ τ₀ : ℝ} (hJ : 0 ≤ J) (hz₀ : 1 ≤ z₀) (he₀ : 0 ≤ e₀)
    (hτ₀ : 0 < τ₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {β ε N : ℝ}, 0 < β → 0 < ε → ε ≤ 1 → 1 ≤ N →
      ∃ (E t : ℝ) (D₀ n l : ℕ), 0 < E ∧ 0 < t ∧ t < 1 ∧
        2 / β * (N * (Real.log z₀ + a * (2 / β))) + 2 * (e₀ * N) + 4 * (J * N) ≤ t * E ∧
        Real.exp 1 * (z₀ * (1 + E) ^ a) ≤ D₀ ∧ 1 ≤ D₀ ∧ 0 < n ∧ Even n ∧ β / n ≤ τ₀ ∧
        4 * (n * (N * (1 / 2) ^ l)) ≤ ε / 2 ∧ 2 * √(2 * t + β * (J * N) * √t) ≤ ε / 2 ∧
        (((1 + D₀ ^ (2 * q)) ^ r *
          (1 + (Δ + 1) * (l * max 1 (Δ ^ 2) ^ l) * D₀ ^ (2 * (q * l))) ^ n : ℕ) : ℝ) ≤
          Real.exp (C * (1 + β) * Real.log (N * (1 + β + 1 / β) / ε) ^ 2) := by
  have hlz := Real.log_nonneg hz₀
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set K₁ : ℝ := 2 * Real.log z₀ + 4 * a + 2 * e₀ + 4 * J + 1 with hK₁
  have hK₁1 : 1 ≤ K₁ := by linarith
  have hK₂1 : 1 ≤ 256 * K₁ * (2 + J) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  obtain ⟨K₄, hK₄, hdim⟩ := exists_dimension a hz₀ hK₂1
  obtain ⟨K₅, K₆, hK₅, hK₆, hfac⟩ := exists_factors hτ₀
  have hlx : 0 ≤ Real.log (max 1 (Δ ^ 2) : ℕ) :=
    Real.log_nonneg (by exact_mod_cast le_max_left 1 (Δ ^ 2))
  have hlΔ : 0 ≤ Real.log (2 * ((Δ : ℝ) + 1)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Δ])
  refine ⟨r * (1 + 2 * q * K₄) + K₅ * (Real.log (2 * ((Δ : ℝ) + 1)) +
    K₆ * (1 + Real.log (max 1 (Δ ^ 2) : ℕ) + 2 * q * K₄)), by positivity, ?_⟩
  intro β ε N hβ hε hε1 hN
  obtain ⟨hX3, hL, hNX, hβN, hβX, hεX, hfX⟩ := scale_bounds hβ hε hε1 hN
  set X : ℝ := N * (1 + β + 1 / β) / ε
  obtain ⟨δ, hδ0, hδ1, hδE, hδε⟩ := exists_weight hJ hK₁1 (b := β * N) hε hε1 hX3 hεX
    hβN
  obtain ⟨D₀, hD, hD1, hDl⟩ := hdim hX3 hL
  obtain ⟨n, l, hn, heven, hβn, herr, hnK, hlK⟩ := hfac hβ hε hε1 hN hX3 hL hfX
  have hX0 : 0 < X := by linarith
  refine ⟨256 * K₁ * (2 + J) ^ 2 * X ^ 9, δ ^ 2, D₀, n, l, by positivity, by positivity,
    pow_lt_one₀ hδ0.le hδ1 (by norm_num), ?_, hD, hD1, hn, heven, hβn, herr, ?_, ?_⟩
  · exact (mean_le (by linarith) hX3 hNX (by positivity) hβX hlz ha he₀ hJ).trans hδE
  · rw [Real.sqrt_sq hδ0.le, show β * (J * N) = J * (β * N) by ring]
    exact hδε
  · refine (bond_le_exp hD1).trans (Real.exp_le_exp.2 ?_)
    exact exponent_le (Nat.cast_nonneg r) (Nat.cast_nonneg q) hlΔ hlx
      (Real.log_nonneg (by exact_mod_cast hD1)) (Nat.cast_nonneg l) hK₄ hK₅ hK₆ hβ hL hDl hnK hlK

end ThermalNetwork

/-- **The weight of a Gibbs state outside a set of basis states** where the energy `u` is at least
`E`, from the mean of `u`. -/
theorem IsThermalFamily.tail_le {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ}
    {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ} {z : ℝ} (h : IsThermalFamily u T β ψ lam p z)
    (hu : ∀ x, 0 ≤ u x) {A : Type*} [Fintype A] (j : A ↪ Z) {E M : ℝ} (hE : 0 < E) (hM0 : 0 ≤ M)
    (hjE : ∀ x, (∀ a, j a ≠ x) → E ≤ u x)
    (hM : ∑' k, ENNReal.ofReal (p k) * potentialEnergy u (ψ k) ≤ ENNReal.ofReal M) :
    ∑' k, p k * (1 - ∑ a, ‖ψ k (j a)‖ ^ 2) ≤ M / E := by
  classical
  have hp0 := fun k ↦ (h.weight_pos k).le
  set U : η → ℝ := fun k ↦ lam k - (⟪ψ k, T (ψ k)⟫_ℂ).re with hU
  have hU0 : ∀ k, 0 ≤ U k := fun k ↦
    (h.hasSum_potential k).nonneg fun x ↦ mul_nonneg (hu x) (sq_nonneg _)
  have hUe : ∀ k, potentialEnergy u (ψ k) = ENNReal.ofReal (U k) := fun k ↦ by
    rw [potentialEnergy, hU]
    simp only
    rw [← (h.hasSum_potential k).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun x ↦ mul_nonneg (hu x) (sq_nonneg _)) (h.hasSum_potential k).summable]
  have hpU : ∀ k, 0 ≤ p k * U k := fun k ↦ mul_nonneg (hp0 k) (hU0 k)
  have hM' : ∑' k, ENNReal.ofReal (p k * U k) ≤ ENNReal.ofReal M := by
    refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hM
    rw [hUe, ENNReal.ofReal_mul (hp0 k)]
  have hS : Summable fun k ↦ p k * U k :=
    (ENNReal.summable_toReal (hM'.trans_lt ENNReal.ofReal_lt_top).ne).congr fun k ↦
      ENNReal.toReal_ofReal (hpU k)
  rw [← ENNReal.ofReal_tsum_of_nonneg hpU hS, ENNReal.ofReal_le_ofReal_iff hM0] at hM'
  -- one eigenvector
  have h1 : ∀ k, 1 - ∑ a, ‖ψ k (j a)‖ ^ 2 ≤ U k / E ∧ 0 ≤ 1 - ∑ a, ‖ψ k (j a)‖ ^ 2 := fun k ↦ by
    have h2 : HasSum (fun x ↦ ‖ψ k x‖ ^ 2) 1 := by
      simpa [h.orthonormal.1] using FluxTail.hasSum_norm_sq (ψ k)
    have h4 : HasSum (fun x ↦ if x ∈ univ.map j then ‖ψ k x‖ ^ 2 else 0)
        (∑ a, ‖ψ k (j a)‖ ^ 2) := by
      have h5 : HasSum (fun x ↦ if x ∈ univ.map j then ‖ψ k x‖ ^ 2 else 0)
          (∑ x ∈ univ.map j, if x ∈ univ.map j then ‖ψ k x‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun x hx ↦ ite_eq_right hx
      rw [sum_congr rfl fun x hx ↦ ite_eq_left hx, sum_map] at h5
      exact h5
    refine ⟨hasSum_le (fun x ↦ ?_) (h2.sub h4) ((h.hasSum_potential k).div_const E),
      (h2.sub h4).nonneg fun x ↦ ?_⟩
    · split_ifs with hx
      · rw [sub_self]
        exact div_nonneg (mul_nonneg (hu x) (sq_nonneg _)) hE.le
      · rw [sub_zero, mul_div_right_comm]
        refine le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hE).2 (hjE x fun a ha ↦ hx ?_))
        exact mem_map.2 ⟨a, mem_univ a, ha⟩
    · split_ifs
      · rw [sub_self]
      · rw [sub_zero]
        exact sq_nonneg _
  have h2 : ∀ k, p k * (1 - ∑ a, ‖ψ k (j a)‖ ^ 2) ≤ p k * U k / E := fun k ↦ by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1 k).1 (hp0 k)
  have h3 : Summable fun k ↦ p k * (1 - ∑ a, ‖ψ k (j a)‖ ^ 2) :=
    (hS.div_const E).of_nonneg_of_le (fun k ↦ mul_nonneg (hp0 k) (h1 k).2) h2
  refine (h3.tsum_le_tsum h2 (hS.div_const E)).trans ?_
  rw [tsum_div_const]
  gcongr

/-- **The states of a site with a bounded energy** are finitely many, and their number is bounded by
the partition function of the site. -/
theorem exists_finset_energy_le {κ : Type*} {u : κ → ℝ} {E Z₁ : ℝ} (hE : 0 < E)
    (hs : Summable fun x ↦ Real.exp (-(1 / E * u x)))
    (hZ : ∑' x, Real.exp (-(1 / E * u x)) ≤ Z₁) :
    ∃ s : Finset κ, (∀ x, x ∈ s ↔ u x ≤ E) ∧ (#s : ℝ) ≤ Real.exp 1 * Z₁ := by
  have h1 : ∀ x, u x ≤ E → Real.exp (-1) ≤ Real.exp (-(1 / E * u x)) := fun x hx ↦ by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [one_div_mul_eq_div]
    exact (div_le_one hE).2 hx
  have h2 : {x | u x ≤ E}.Finite := by
    have h3 := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-1)))
    refine (Filter.eventually_cofinite.1 h3).subset fun x hx ↦ ?_
    exact not_lt.2 (h1 x hx)
  refine ⟨h2.toFinset, fun x ↦ by simp, ?_⟩
  have h3 : #h2.toFinset * Real.exp (-1) ≤ Z₁ := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun x hx ↦ h1 x (by simpa using hx)).trans ?_
    exact (hs.sum_le_tsum _ fun x _ ↦ (Real.exp_pos _).le).trans hZ
  calc (#h2.toFinset : ℝ) = Real.exp 1 * (#h2.toFinset * Real.exp (-1)) := by
        rw [mul_left_comm, ← Real.exp_add]
        simp
    _ ≤ _ := by gcongr

/-- **Gibbs states of sites with infinitely many states are tensor networks, with a quasi-polynomial
bond dimension.** Given numbers `J`, `Δ`, `q`, `r`, `a`, `z₀ ≥ 1` and `e₀` there is `C` with the
following property. Let `H = ∑_e u_e + ∑_k T_k` on `ℓ²(𝔼 → κ)`, with functions `u_e ≥ 0` of the
state of the site `e`, not bounded, and self-adjoint `T_k`, `‖T_k‖ ≤ J`, each on at most `q` sites
and overlapping with at most `Δ` others. Let `P_i` be commuting projections, each on at most `q`
sites, at most `r` of them at a site, that commute with the `T_k` and do not change any `u_e`. Let
`N` bound the numbers of the sites and of the terms. Assume

* `∑_x e^{-b u_e(x)} ≤ z₀ (1 + 1/b)^a` for all sites `e` and all `b > 0`;
* there is a unit vector `χ`, fixed by all `P_i`, with the mean energy `⟨χ, ∑_e u_e χ⟩ ≤ e₀ N`.

Let `ρ` be the Gibbs state of `H` at the inverse temperature `β > 0` on the vectors fixed by all
`P_i`, and `0 < ε ≤ 1`. Then there is a density matrix `σ` on finitely many states of every site, a
union of level sets of `u_e`, fixed by the `P_i`, with `|tr (ρ O) - tr (σ O)| ≤ ε ‖O‖` for all
bounded operators `O`, that is a tensor network with bond dimensions at most

`exp (C (1 + β) Λ²)`, `Λ = log (N (1 + β + 1/β)/ε)`.

This is the form in which only the `P_i` with `i ∈ loc` act on few sites; the other projections can
be any that commute with everything. `σ` is a positive network fixed by the `P_i` with `i ∈ loc`,
and the density matrix near `ρ` is `Q σ`, with the projection `Q` onto the kept functions that all
`P_i` fix. For the case that all `P_i` are local see `LGT.exists_network_thermal_bound`. -/
theorem exists_network_thermal_bound_of_loc (Δ q r a : ℕ) {J z₀ e₀ : ℝ} (hJ0 : 0 ≤ J) (hz₀ : 1 ≤ z₀)
    (he₀ : 0 ≤ e₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ ι ν η B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Nonempty 𝔼]
      [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype B] [DecidableEq B]
      {inc : 𝔼 → B → Prop} {u : 𝔼 → κ → ℝ} {T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : ι → Finset 𝔼} {P : ν → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {R : ν → Finset 𝔼} {β z : ℝ}
      {ψ : η → ConfigL2 𝔼 κ} {lam p : η → ℝ} {χ : ConfigL2 𝔼 κ} {c N : ℝ} {loc : Finset ν},
      (∀ b, ∃ e, inc e b) → (∀ e x, 0 ≤ u e x) →
      (∀ k, T k ∈ (configNet 𝔼 κ).region (S k)) → (∀ k, IsSelfAdjoint (T k)) →
      (∀ k, ‖T k‖ ≤ J) → (∀ k, (S k).Nonempty) → (∀ k, IsBondConnected inc (S k)) →
      (∀ k, #(S k) ≤ q) → (∀ k, (overlapGraph S).degree k ≤ Δ) →
      (∀ i ∈ loc, P i ∈ (configNet 𝔼 κ).region (R i)) → (∀ i, IsStarProjection (P i)) →
      (∀ i ∈ loc, (R i).Nonempty) → (∀ i ∈ loc, IsBondConnected inc (R i)) →
      (∀ i ∈ loc, #(R i) ≤ q) → (∀ e, #{i ∈ loc | e ∈ R i} ≤ r) → (∀ i i', Commute (P i) (P i')) →
      (∀ i k, Commute (P i) (T k)) →
      (∀ i x y, P i (ketL2 y) x ≠ 0 → ∀ e, u e (x e) = u e (y e)) →
      (∀ e b, 0 < b → (Summable fun x ↦ Real.exp (-(b * u e x))) ∧
        ∑' x, Real.exp (-(b * u e x)) ≤ z₀ * (1 + 1 / b) ^ a) →
      (Fintype.card 𝔼 : ℝ) ≤ N → (Fintype.card ι : ℝ) ≤ N → ‖χ‖ = 1 → (∀ i, P i χ = χ) →
      HasSum (fun x ↦ (∑ e, u e (x e)) * ‖χ x‖ ^ 2) c → c ≤ e₀ * N → 0 < β →
      IsThermalFamily (fun x : 𝔼 → κ ↦ ∑ e, u e (x e)) (∑ k, T k) β ψ lam p z →
      (∀ k i, P i (ψ k) = ψ k) →
      (∀ x, (∀ i, P i x = x) → HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (s : 𝔼 → Finset κ) (σ Q : Matrix (∀ e, s e) (∀ e, s e) ℂ) (d : B → ℕ),
        (∀ e, ∀ x ∈ s e, ∀ y, u e y ≤ u e x → y ∈ s e) ∧ σ.PosSemidef ∧
        (Q * σ).trace = 1 ∧ Commute Q σ ∧
        IsFixedProjectionOf (fun i ↦ compressMatrix (boxConfig s) (P i)) Q ∧
        (∀ i ∈ loc, compressMatrix (boxConfig s) (P i) * σ = σ) ∧ HasOperatorNetwork inc d σ ∧
        (∀ b, (d b : ℝ) ≤
          Real.exp (C * (1 + β) * Real.log (N * (1 + β + 1 / β) / ε) ^ 2)) ∧
        ∀ (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) {x : ℂ},
          HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
          ‖x - (Q * σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖ := by
  obtain ⟨τ₀, hτ₀, key⟩ := exists_network_thermal J hJ0 Δ
  obtain ⟨C, hC, hpar⟩ := ThermalNetwork.exists_parameters q r Δ a hJ0 hz₀ he₀ hτ₀
  refine ⟨C, hC, ?_⟩
  intro 𝔼 κ ι ν η B _ _ _ _ _ _ _ _ _ inc u T S P R β z ψ lam p χ c N loc hinc hu hTS hTs hTJ hS hSc
    hSq hΔ hPR hPp hR hRc hRq hr hPP hPT hPu hz hN hNι hχ1 hχ hc hce hβ h hPψ hcomp ε hε hε1
  have hN1 : 1 ≤ N := le_trans (by exact_mod_cast Fintype.card_pos) hN
  obtain ⟨E, t, D₀, n, l, hE, ht0, ht1, hmean, hD, hD1, hn, heven, hβn, herr, hcut, hbond⟩ :=
    hpar hβ hε hε1 hN1
  have hu' : ∀ x : 𝔼 → κ, 0 ≤ ∑ e, u e (x e) := fun x ↦ sum_nonneg fun e _ ↦ hu e _
  have hTn : ‖∑ k, T k‖ ≤ J * N := by
    refine (norm_sum_le_of_le _ fun k _ ↦ hTJ k).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    gcongr
  have hTs' : IsSelfAdjoint (∑ k, T k) := isSelfAdjoint_sum _ fun k _ ↦ hTs k
  -- the mean energy
  have hβ2 : 0 < β / 2 := half_pos hβ
  set Z₀ : ℝ := (z₀ * (1 + 2 / β) ^ a) ^ Fintype.card 𝔼 with hZ₀
  have hb1 : 1 ≤ z₀ * (1 + 2 / β) ^ a := one_le_mul_of_one_le_of_one_le hz₀
    (one_le_pow₀ (by linarith [show 0 < 2 / β by positivity]))
  have hZ₀1 : 1 ≤ Z₀ := one_le_pow₀ hb1
  have hsum := fun e ↦ (hz e (β / 2) hβ2).1
  have hZ₀' : ∑' x : 𝔼 → κ, Real.exp (-(β / 2 * ∑ e, u e (x e))) ≤ Z₀ := by
    refine (tsum_exp_neg_sum_le hsum).trans ?_
    calc _ ≤ ∏ _e : 𝔼, z₀ * (1 + 2 / β) ^ a := prod_le_prod₀
            (fun e _ ↦ tsum_nonneg fun x ↦ (Real.exp_pos _).le) fun e _ ↦ by
            have h1 := (hz e (β / 2) hβ2).2
            rwa [one_div_div] at h1
      _ = _ := by rw [prod_const, card_univ]
  have hlogZ : Real.log Z₀ ≤ N * (Real.log z₀ + a * (2 / β)) := by
    have h1 : Real.log (1 + 2 / β) ≤ 2 / β := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / β by positivity)
      linarith
    have h0 := Real.log_nonneg hz₀
    rw [hZ₀, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h2 : 0 ≤ Real.log (1 + 2 / β) :=
      Real.log_nonneg (by linarith [show 0 < 2 / β by positivity])
    exact mul_le_mul hN (by gcongr) (by positivity) (by linarith)
  have hc0 : 0 ≤ c := hc.nonneg fun x ↦ mul_nonneg (hu' x) (sq_nonneg _)
  have hM := h.mean_potential_le hu' hTs' hβ (summable_exp_neg_sum hsum) hZ₀' hZ₀1 hχ1
    (by simpa [hχ1] using hcomp χ hχ) hc
  have hM1 : 2 / β * Real.log Z₀ + 2 * c + 4 * ‖∑ k, T k‖ ≤ t * E := by
    refine le_trans ?_ hmean
    gcongr
  -- the states that are kept
  have hst := fun e ↦ exists_finset_energy_le (u := u e) hE (hz e (1 / E) (by positivity)).1
    (hz e (1 / E) (by positivity)).2
  choose s hs hsD using hst
  have hsD' : ∀ e, #(s e) ≤ D₀ := fun e ↦ by
    have h1 := hsD e
    rw [one_div_one_div] at h1
    exact_mod_cast h1.trans hD
  have htail : ∑' k, p k * (1 - ∑ x : ∀ e, s e, ‖ψ k fun e ↦ x e‖ ^ 2) ≤ t := by
    refine (h.tail_le hu' (boxConfig s) hE (by positivity) (fun x hx ↦ ?_)
      (hM.trans (ENNReal.ofReal_le_ofReal hM1))).trans_eq (mul_div_cancel_right₀ t hE.ne')
    have h1 : ∃ e, x e ∉ s e := by
      by_contra hn
      push Not at hn
      exact hx (fun e ↦ ⟨x e, hn e⟩) rfl
    obtain ⟨e, he⟩ := h1
    rw [hs, not_le] at he
    exact he.le.trans (single_le_sum (f := fun e ↦ u e (x e)) (fun e _ ↦ hu e _) (mem_univ e))
  have hlevel : ∀ e, ∀ x ∈ s e, ∀ y, u e x = u e y → y ∈ s e := fun e x hx y hxy ↦
    (hs e y).2 (hxy ▸ (hs e x).1 hx)
  obtain ⟨σ, Q, d, hσ, hσ1, hQσ, hQ, hPσ, hnet, hd, hO⟩ := key hinc hu hTS hTs hTJ hS hSc
    hSq hΔ hPR hPp hR hRc
    hRq hr hPP hPT hPu hβ h hPψ hcomp (s := s)
    hlevel hD1 hsD' ht0 ht1 htail (half_pos hε)
    (by linarith) hn heven hβn (le_trans (by gcongr) herr)
  refine ⟨s, σ, Q, d, fun e x hx y hxy ↦ (hs e y).2 (hxy.trans ((hs e x).1 hx)), hσ, hσ1, hQσ, hQ,
    hPσ, hnet,
    fun b ↦ le_trans (by exact_mod_cast hd b) hbond,
    fun O x hx ↦ (hO O hx).trans ?_⟩
  have h1 : 2 * √(2 * t + β * ‖∑ k, T k‖ * √t) ≤ ε / 2 := le_trans (by gcongr) hcut
  calc _ ≤ ‖O‖ * (ε / 2 + ε / 2) := by gcongr
    _ = _ := by ring

/-- **Gibbs states of sites with infinitely many states are tensor networks, with a quasi-polynomial
bond dimension.** Given numbers `J`, `Δ`, `q`, `r`, `a`, `z₀ ≥ 1` and `e₀` there is `C` with the
following property. Let `H = ∑_e u_e + ∑_k T_k` on `ℓ²(𝔼 → κ)`, with functions `u_e ≥ 0` of the
state of the site `e`, not bounded, and self-adjoint `T_k`, `‖T_k‖ ≤ J`, each on at most `q` sites
and overlapping with at most `Δ` others. Let `P_i` be commuting projections, each on at most `q`
sites, at most `r` of them at a site, that commute with the `T_k` and do not change any `u_e`. Let
`N` bound the numbers of the sites and of the terms. Assume

* `∑_x e^{-b u_e(x)} ≤ z₀ (1 + 1/b)^a` for all sites `e` and all `b > 0`;
* there is a unit vector `χ`, fixed by all `P_i`, with the mean energy `⟨χ, ∑_e u_e χ⟩ ≤ e₀ N`.

Let `ρ` be the Gibbs state of `H` at the inverse temperature `β > 0` on the vectors fixed by all
`P_i`, and `0 < ε ≤ 1`. Then there is a density matrix `σ` on finitely many states of every site, a
union of level sets of `u_e`, fixed by the `P_i`, with `|tr (ρ O) - tr (σ O)| ≤ ε ‖O‖` for all
bounded operators `O`, that is a tensor network with bond dimensions at most

`exp (C (1 + β) Λ²)`, `Λ = log (N (1 + β + 1/β)/ε)`. -/
theorem exists_network_thermal_bound (Δ q r a : ℕ) {J z₀ e₀ : ℝ} (hJ0 : 0 ≤ J) (hz₀ : 1 ≤ z₀)
    (he₀ : 0 ≤ e₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ ι ν η B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Nonempty 𝔼]
      [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype B] [DecidableEq B]
      {inc : 𝔼 → B → Prop} {u : 𝔼 → κ → ℝ} {T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : ι → Finset 𝔼} {P : ν → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {R : ν → Finset 𝔼} {β z : ℝ}
      {ψ : η → ConfigL2 𝔼 κ} {lam p : η → ℝ} {χ : ConfigL2 𝔼 κ} {c N : ℝ},
      (∀ b, ∃ e, inc e b) → (∀ e x, 0 ≤ u e x) →
      (∀ k, T k ∈ (configNet 𝔼 κ).region (S k)) → (∀ k, IsSelfAdjoint (T k)) →
      (∀ k, ‖T k‖ ≤ J) → (∀ k, (S k).Nonempty) → (∀ k, IsBondConnected inc (S k)) →
      (∀ k, #(S k) ≤ q) → (∀ k, (overlapGraph S).degree k ≤ Δ) →
      (∀ i, P i ∈ (configNet 𝔼 κ).region (R i)) → (∀ i, IsStarProjection (P i)) →
      (∀ i, (R i).Nonempty) → (∀ i, IsBondConnected inc (R i)) → (∀ i, #(R i) ≤ q) →
      (∀ e, #{i | e ∈ R i} ≤ r) → (∀ i i', Commute (P i) (P i')) →
      (∀ i k, Commute (P i) (T k)) →
      (∀ i x y, P i (ketL2 y) x ≠ 0 → ∀ e, u e (x e) = u e (y e)) →
      (∀ e b, 0 < b → (Summable fun x ↦ Real.exp (-(b * u e x))) ∧
        ∑' x, Real.exp (-(b * u e x)) ≤ z₀ * (1 + 1 / b) ^ a) →
      (Fintype.card 𝔼 : ℝ) ≤ N → (Fintype.card ι : ℝ) ≤ N → ‖χ‖ = 1 → (∀ i, P i χ = χ) →
      HasSum (fun x ↦ (∑ e, u e (x e)) * ‖χ x‖ ^ 2) c → c ≤ e₀ * N → 0 < β →
      IsThermalFamily (fun x : 𝔼 → κ ↦ ∑ e, u e (x e)) (∑ k, T k) β ψ lam p z →
      (∀ k i, P i (ψ k) = ψ k) →
      (∀ x, (∀ i, P i x = x) → HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (s : 𝔼 → Finset κ) (σ : Matrix (∀ e, s e) (∀ e, s e) ℂ) (d : B → ℕ),
        (∀ e, ∀ x ∈ s e, ∀ y, u e x = u e y → y ∈ s e) ∧ σ.PosSemidef ∧ σ.trace = 1 ∧
        (∀ i, compressMatrix (boxConfig s) (P i) * σ = σ) ∧ HasOperatorNetwork inc d σ ∧
        (∀ b, (d b : ℝ) ≤
          Real.exp (C * (1 + β) * Real.log (N * (1 + β + 1 / β) / ε) ^ 2)) ∧
        ∀ (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) {x : ℂ},
          HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
          ‖x - (σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖ := by
  obtain ⟨C, hC, key⟩ := exists_network_thermal_bound_of_loc Δ q r a hJ0 hz₀ he₀
  refine ⟨C, hC, ?_⟩
  intro 𝔼 κ ι ν η B _ _ _ _ _ _ _ _ _ inc u T S P R β z ψ lam p χ c N hinc hu hTS hTs hTJ hS hSc
    hSq hΔ hPR hPp hR hRc hRq hr hPP hPT hPu hz hN hNι hχ1 hχ hc hce hβ h hPψ hcomp ε hε hε1
  obtain ⟨s, σ, Q, d, hlevel, hσ, hσ1, -, hQ, hPσ, hnet, hd, hO⟩ := key (loc := univ) hinc hu hTS
    hTs hTJ hS hSc hSq hΔ (fun i _ ↦ hPR i) hPp (fun i _ ↦ hR i) (fun i _ ↦ hRc i)
    (fun i _ ↦ hRq i) hr
    hPP hPT hPu hz hN hNι hχ1 hχ hc hce hβ h hPψ hcomp hε hε1
  have h1 : Q * σ = σ := hQ.mul_of_forall fun i ↦ hPσ i (mem_univ i)
  rw [h1] at hσ1
  simp only [h1] at hO
  exact ⟨s, σ, d, fun e x hx y hxy ↦ hlevel e x hx y hxy.ge, hσ, hσ1, fun i ↦ hPσ i (mem_univ i),
    hnet, hd, hO⟩

/-! ### Approximation by a network -/

/-- **A tensor network near a state** `ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` in trace norm: a density matrix `σ`
between finitely many states `s` of every site, invariant under the symmetries `𝒰`, with
`|tr (ρ O) - tr (σ O)| ≤ ε ‖O‖` for all bounded operators `O`, that is a tensor network with the
bonds `inc`, of bond dimension at most `χ`. -/
def HasNetworkApproximation {𝔼 X B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] [DecidableEq B]
    (inc : 𝔼 → B → Prop) (𝒰 : Set (ConfigL2 𝔼 X →L[ℂ] ConfigL2 𝔼 X)) {η : Type*}
    (ψ : η → ConfigL2 𝔼 X) (p : η → ℝ) (ε χ : ℝ) : Prop :=
  ∃ (s : 𝔼 → Finset X) (σ : Matrix (∀ e, s e) (∀ e, s e) ℂ) (d : B → ℕ),
    σ.PosSemidef ∧ σ.trace = 1 ∧ (∀ U ∈ 𝒰, compressMatrix (boxConfig s) U * σ = σ) ∧
    HasOperatorNetwork inc d σ ∧ (∀ b, (d b : ℝ) ≤ χ) ∧
    ∀ (O : ConfigL2 𝔼 X →L[ℂ] ConfigL2 𝔼 X) {x : ℂ},
      HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
      ‖x - (σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖

/-- A matrix that the projection onto the functions fixed by `𝒰` fixes is fixed by the elements of
`𝒰`, on a box of level sets of energies that they do not change. -/
theorem compressMatrix_fixedProjection_mul {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
    {u : 𝔼 → κ → ℝ} {s : 𝔼 → Finset κ} (hs : ∀ e, ∀ x ∈ s e, ∀ y, u e x = u e y → y ∈ s e)
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : ∀ x y e, u e (x e) ≠ u e (y e) → U (ketL2 y) x = 0)
    {𝒰 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} (hU𝒰 : U ∈ 𝒰)
    {σ : Matrix (∀ e, s e) (∀ e, s e) ℂ}
    (hσ : compressMatrix (boxConfig s) (fixedProjection 𝒰) * σ = σ) :
    compressMatrix (boxConfig s) U * σ = σ := by
  classical
  have h4 : U * fixedProjection 𝒰 = fixedProjection 𝒰 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine fixedProjection_apply_eq_self_iff.1 ?_ U hU𝒰
    exact congrArg (fun X : ConfigL2 𝔼 κ →L[ℂ] _ ↦ X x)
      (isStarProjection_fixedProjection 𝒰).isIdempotentElem.eq
  have h5 : ∀ a, ∀ x, (∀ b, boxConfig s b ≠ x) → U (ketL2 x) (boxConfig s a) = 0 := fun a x hx ↦ by
    by_contra h0
    have h6 : ∀ e, u e (boxConfig s a e) = u e (x e) := fun e ↦ by
      by_contra h7
      exact h0 (hU _ _ e h7)
    exact hx (fun e ↦ ⟨x e, hs e _ (a e).property _ (h6 e)⟩) rfl
  rw [← hσ, ← Matrix.mul_assoc, ← compressMatrix_mul_of_conserve _ h5, h4]

end LGT

end
