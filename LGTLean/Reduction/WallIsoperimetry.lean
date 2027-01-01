/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.Lattices.TorusIsoperimetry
import LGTLean.Reduction.SecondOrderHopping

/-!
# The energy of the walls of a region with the other filling

Let `m_v ∈ {0, …, N}` be the numbers of fermions at the vertices of the torus `(ℤ/L)^D` with a
two-colouring `s`, and let `q_v` be `N` at the vertices of one colour and `0` at the others. If `m`
differs from `q` at most at `ℓ^D / 2` vertices, `ℓ ≤ L`, then

`∑_v |m_v - q_v| ≤ 2 ℓ N ∑_e w(m_{src e}, m_{dst e})`

with the energy `w` of a wall (`LGT.wallEnergy`): `LGT.sum_abs_sub_le_mul_sum_wallEnergy`. So in a
region of `n` vertices the energy of the walls outweighs the energy that a small staggered mass `μ`
gains as long as `n` is at most of the order of `μ^{-D}`, and not only of the order of `μ^{-1}`.
-/

open Finset

namespace LGT

/-- **The energy of a wall and the numbers of fermions**: `|N - k - l| ≤ N w(k, l)`. -/
theorem abs_sub_le_mul_wallEnergy {N k l : ℕ} (hN : 0 < N) (hk : k ≤ N) (hl : l ≤ N) :
    |(N : ℝ) - k - l| ≤ N * wallEnergy N k l := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hk1 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hl1 : (l : ℝ) ≤ N := by exact_mod_cast hl
  have h1 : (N : ℝ) * wallEnergy N k l = ((N - k) * (N - l) + k * l) / N := by
    rw [wallEnergy]
    field_simp
    ring
  rw [h1, le_div_iff₀ hN0]
  rcases abs_cases ((N : ℝ) - k - l) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · nlinarith [mul_nonneg hk0 hl0]
  · nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hl1)]

/-- **The change of the filling is bounded by the energy of the walls**, if at most `ℓ^D / 2`
vertices change. -/
theorem sum_abs_sub_le_mul_sum_wallEnergy {D L N ℓ : ℕ} [NeZero L] (hN : 0 < N) (hℓ : ℓ ≤ L)
    {s : (Fin D → ZMod L) → Bool}
    (hs : ∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e))
    {m : (Fin D → ZMod L) → ℕ} (hm : ∀ v, m v ≤ N)
    (hc : 2 * #{v | m v ≠ if s v then N else 0} ≤ ℓ ^ D) :
    ∑ v, |(m v : ℝ) - if s v then (N : ℝ) else 0| ≤
      2 * ℓ * (N * ∑ e, wallEnergy N (m ((hypercubicTorus L D).src e))
        (m ((hypercubicTorus L D).dst e))) := by
  set g : (Fin D → ZMod L) → ℝ := fun v ↦ |(m v : ℝ) - if s v then (N : ℝ) else 0| with hg
  have hg0 : ∀ v, g v ≠ 0 ↔ m v ≠ if s v then N else 0 := fun v ↦ by
    rw [hg]
    dsimp only
    rw [abs_ne_zero, sub_ne_zero]
    split_ifs <;> exact_mod_cast Iff.rfl
  have h1 := sum_le_mul_sum_abs_sub (g := g) (fun v ↦ abs_nonneg _) hℓ
    (by simpa only [hg0] using hc)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_sum, Fintype.sum_prod_type, sum_comm]
  refine sum_le_sum fun v _ ↦ sum_le_sum fun i _ ↦ ?_
  have h2 : s (v + Pi.single i 1) = !s v := hs (v, i)
  refine le_trans ?_ (abs_sub_le_mul_wallEnergy hN (hm _) (hm _))
  change |g (v + Pi.single i 1) - g v| ≤ |(N : ℝ) - m v - m (v + Pi.single i 1)|
  have h3 : ∀ w, (0 : ℝ) ≤ m w ∧ (m w : ℝ) ≤ N := fun w ↦
    ⟨Nat.cast_nonneg _, by exact_mod_cast hm w⟩
  have hf : ∀ w, s w = true → g w = N - m w := fun w hw ↦ by
    rw [hg]
    dsimp only
    rw [if_pos hw, abs_sub_comm, abs_of_nonneg (by linarith [(h3 w).2])]
  have he : ∀ w, s w = false → g w = m w := fun w hw ↦ by
    rw [hg]
    dsimp only
    rw [if_neg (by simp [hw]), sub_zero, abs_of_nonneg (h3 w).1]
  cases h4 : s v
  · rw [he v h4, hf _ (by rw [h2, h4]; rfl)]
    exact le_of_eq (by congr 1; ring)
  · rw [hf v h4, he _ (by rw [h2, h4]; rfl), abs_sub_comm]

end LGT
