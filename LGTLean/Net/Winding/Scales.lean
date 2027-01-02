/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Tower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The number of low levels as a power of the circumference

Consider a finite spin system with the hypotheses of `LGT.Winding.exists_tower_of_square`: a
Hamiltonian with simple ground state `ψ` and energy `E`, a translation whose `L`-th power is the
global spin flip `U`, and the averages of the spins over squares of side `n`, with second moment
at least `d` in the state `ψ`. We choose `n = ⌊L^α⌋`. Let `α > 0`, `γ > 0`, `α + 3γ ≤ 1`, and let
either `γ ≤ α`, or `L` be a prime or a power of two. Then, for all `L` beyond a threshold that
depends only on `α`, `γ` and `d`, there are at least

`(d/256) L^γ` orthonormal excited eigenstates invariant under `U`, with energies at most
`E + (128 b r / d²) L^{-2α}`.

For `α ≤ 1/4` one may take `γ = α`. For primes and powers of two the restriction `γ ≤ α` is
absent, and for small `α` the exponent `γ` can be taken close to `1/3`. The Hamiltonian, the
configuration space and the constants `b`, `r` may vary with `L`.

## Main results

* `LGT.Winding.eventually_tower_of_square`: the statement above.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace LGT.Winding

private theorem floor_bounds {x : ℝ} (hx : 2 ≤ x) :
    0 < ⌊x⌋₊ ∧ x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x :=
  ⟨Nat.floor_pos.mpr (by linarith), by linarith [Nat.lt_floor_add_one x],
    Nat.floor_le (by linarith)⟩

private theorem eventually_sizes {α γ d : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hα' : α + 3 * γ ≤ 1) (hd : 0 < d) :
    ∀ᶠ L : ℕ in atTop,
      let n := ⌊(L : ℝ) ^ α⌋₊
      0 < n ∧ n ≤ L ∧ (L : ℝ) ^ α / 2 ≤ n ∧
        ∃ M : ℕ, 0 < M ∧
          (d ≤ 1 → (γ ≤ α ∨ Nat.Prime L ∨ ∃ t : ℕ, L = 2 ^ t) →
            ∀ k : ℕ, k ∣ L → Odd (L / k) → d * n / 2 < k → M ≤ k) ∧
          (d ≤ 1 → 2 * n * (M : ℝ) ^ 3 ≤ L) ∧
          d / 256 * (L : ℝ) ^ γ + 1 ≤ (M : ℝ) / 4 := by
  have hx : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hx.eventually (eventually_ge_atTop 2),
    hy.eventually (eventually_ge_atTop (256 / d)),
    hx.eventually (eventually_ge_atTop (4 / d))] with L hL hx' hy' hx''
  let x := (L : ℝ) ^ α
  let y := (L : ℝ) ^ γ
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have h₀ : 0 < (L : ℝ) := by positivity
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have hy₀ : 0 ≤ y := by unfold y; positivity
  have hy₁ : 256 ≤ y * d := (div_le_iff₀ hd).mp hy'
  obtain ⟨hn, hn₁, hn₂⟩ := floor_bounds (show 2 ≤ x from hx')
  obtain ⟨hm, hm₁, hm₂⟩ := floor_bounds (show 2 ≤ d * y / 16 by linarith)
  refine ⟨hn, ?_, hn₁, ⌊d * y / 16⌋₊, hm, ?_, ?_, ?_⟩
  · exact_mod_cast hn₂.trans (Real.rpow_le_self_of_one_le hL' (by linarith))
  · intro hd' hcases k hk ho hk'
    change d * (⌊x⌋₊ : ℝ) / 2 < k at hk'
    rcases hcases with hγα | harith
    · have hyx : y ≤ x := Real.rpow_le_rpow_of_exponent_le hL' hγα
      have hh := mul_le_mul_of_nonneg_left (hyx.trans (show x ≤ 2 * ⌊x⌋₊ by
        linarith only [hn₁])) hd.le
      exact_mod_cast (show (⌊d * y / 16⌋₊ : ℝ) ≤ k by
        linarith only [hm₂, hh, hk', mul_nonneg hd.le hy₀])
    have hx₁ : 4 ≤ x * d := (div_le_iff₀ hd).mp hx''
    have hk₁ : (1 : ℝ) < k := by
      linarith only [hx₁, hk', mul_le_mul_of_nonneg_left hn₁ hd.le]
    have hkL := eq_of_odd_cofactor harith hk ho (by exact_mod_cast hk₁)
    have hyL : y ≤ L := Real.rpow_le_self_of_one_le hL' (by linarith)
    rw [hkL]
    exact_mod_cast (show (⌊d * y / 16⌋₊ : ℝ) ≤ L by
      linarith only [hm₂, hyL, hy₀, mul_le_of_le_one_left hy₀ hd'])
  · intro hd'
    have hxy : x * y ^ 3 ≤ L := by
      unfold x y
      rw [← Real.rpow_mul_natCast h₀.le, ← Real.rpow_add h₀]
      exact Real.rpow_le_self_of_one_le hL' (by push_cast; linarith)
    calc
      _ ≤ 2 * x * (1 * y / 16) ^ 3 := by
        have hmy := hm₂.trans (show d * y / 16 ≤ 1 * y / 16 by gcongr)
        gcongr
      _ ≤ x * y ^ 3 := by linarith only [show 0 ≤ x * y ^ 3 by positivity]
      _ ≤ _ := hxy
  · change d / 256 * y + 1 ≤ _
    linarith only [hm₁, hy₁]

/-- Let `α, γ, d > 0` with `α + 3γ ≤ 1`. For all sufficiently large `L`, with `n = ⌊L^α⌋`: every
Hamiltonian with the properties `IsFlipHamiltonian` and every twisted orbit with the bounds of an
average over a square of side `n` has at least `(d/256) L^γ` orthonormal excited eigenstates
invariant under the global flip, with energies at most `E + (128 b r / d²) L^{-2α}`, provided
`γ ≤ α` or `L` is a prime or a power of two. The threshold for `L` depends only on `α`, `γ` and
`d`. -/
theorem eventually_tower_of_square {α γ d : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hα' : α + 3 * γ ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ L : ℕ in atTop,
      let n := ⌊(L : ℝ) ^ α⌋₊
      0 < n ∧ n ≤ L ∧ ∀ {N : ℕ} [NeZero N] {Ω ι : Type*} [Fintype Ω] [Fintype ι]
        {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
        {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {T : Equiv.Perm Ω}
        {B : ZMod N → Ω → ℂ} {E b r : ℝ},
        0 < b → 0 < r → IsFlipHamiltonian H ψ U τ b E →
        TwistedOrbit ψ T U B τ L r (4 / (n : ℝ) ^ 2) (4 / ((L : ℝ) * n)) (2 / n) d →
        (γ ≤ α ∨ Nat.Prime L ∨ ∃ t : ℕ, L = 2 ^ t) →
        ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ),
          d / 256 * (L : ℝ) ^ γ ≤ m ∧ Orthonormal ℂ v ∧
          ∀ i, (∀ x, v i (U x) = v i x) ∧ E < e i ∧
            e i ≤ E + 128 * b * r / d ^ 2 * (L : ℝ) ^ (-(2 * α)) ∧
            H (v i) = (e i : ℂ) • v i := by
  filter_upwards [eventually_sizes hγ hα hα' hd] with L h
  obtain ⟨hn, hnl, hn', M, hm, hs, hL, hc⟩ := h
  refine ⟨hn, hnl, ?_⟩
  intro N _ Ω ι _ _ ψ U τ H T B E b r hb hr A P hcases
  let n := ⌊(L : ℝ) ^ α⌋₊
  have hd' : d ≤ 1 := by
    refine P.ordered.trans ?_
    rw [norm_trial_sq]
    calc
      _ ≤ ∑ x, ‖ψ x‖ ^ 2 := sum_le_sum fun x _ ↦ mul_le_of_le_one_right
        (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (P.bounded _ _))
      _ = _ := by rw [← EuclideanSpace.norm_sq_eq, P.unit, one_pow]
  obtain ⟨m, v, e, hc', ho, he⟩ := exists_tower_of_square A P hb hr hd
    (by exact_mod_cast hn) hm (hs hd' hcases) (hL hd')
  refine ⟨m, v, e, by linarith only [hc, hc'], ho, fun i ↦
    ⟨(he i).1, (he i).2.1, (he i).2.2.1.trans (add_le_add_right ?_ _), (he i).2.2.2⟩⟩
  have hL' := lt_of_lt_of_le hn hnl
  have heq : (L : ℝ) ^ (2 * α) = ((L : ℝ) ^ α) ^ 2 := by
    rw [mul_comm, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [Real.rpow_neg (Nat.cast_nonneg _), heq]
  calc
    _ ≤ 32 * b * r / (d ^ 2 * ((L : ℝ) ^ α / 2) ^ 2) := by gcongr
    _ = _ := by field_simp; ring

end LGT.Winding
